import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s34924 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211535) (lf 1153043562209460272) (lf 90117)) (node (lf 3288670247) (lf 1135009369605242938) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 8855364995867386429492) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 6493920523659648335884) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1187973) (lf 3227973) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 11543085084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1974479) (lf 9372063008604333998182) (lf 1974479) (lf 1974479)) (node (lf 7584211047) (lf 8191147080333092323342) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 3424633) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579237) (lf 1144052852273938460) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571222) (lf 1022438071759241238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1728691) (lf 1153018271696814102) (lf 1728691) (lf 1728691))) (node (node (lf 10404368996933625331722) (lf 16107217008) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9224218816401005428890) (lf 125358687682646) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832836769) (lf 1022418282294476848) (lf 14832836769) (lf 14832836769)) (node (lf 1007675) (lf 846777895753285664) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1138823) (lf 3162395) (lf 1153043562746331192) (lf 1138823)) (node (lf 12416589993) (lf 963883579015348302) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 9298185936127558189114) (lf 15638143177) (lf 15638143177)) (node (lf 9150634525732254580904) (lf 8117261023746805940236) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2885902347) (lf 3211609) (lf 2885902347) (lf 2885902347)) (node (lf 105015105872015) (lf 1026916379263352860) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 124807187365900) (lf 1728707) (lf 1728707)) (node (lf 16040911023) (lf 7010456383720266088468) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 112161863598126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 1022435873004388378) (lf 14564384921) (lf 14564384921)) (node (lf 2007269) (lf 846764701210902554) (lf 2007269) (lf 2007269))) (node (node (lf 51129505521685) (lf 963864887183458348) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819325103) (lf 139653278580836) (lf 12819325103) (lf 12819325103)) (node (lf 1859779) (lf 1044959920468590648) (lf 1859779) (lf 1859779)) (node (lf 9335178535360133824700) (lf 8117459193125526880288) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1220741) (lf 3260711) (lf 1153030369411907652) (lf 1220741)) (node (lf 11745452171) (lf 125353251864666) (lf 11745452171) (lf 11745452171)) (node (lf 59929625468941) (lf 963883575995449422) (lf 59929625468941) (lf 59929625468941)) (node (lf 2056429) (lf 6789194529629104635916) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136196747268) (lf 3375461) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583703085) (lf 1135019264605519900) (lf 7583703085) (lf 7583703085)) (node (lf 14832672917) (lf 1022418280012775438) (lf 14832672917) (lf 14832672917)) (node (lf 16175177905) (lf 7231916391796985692180) (lf 16175177905) (lf 16175177905))) (node (node (lf 1252013892092182534) (lf 125353251864604) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1107989974287270038) (lf 126455917625396) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 68725718605853) (lf 138001327063072) (lf 68725718605853) (lf 68725718605853)) (node (lf 2089207) (lf 8117396139432208695322) (lf 2089207) (lf 2089207))) (node (node (lf 55528357404707) (lf 95666437832750) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161584323) (lf 9371783753541599313964) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 17181728956) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9445881521099197104318) (lf 1153022670682914852) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 139269) (lf 3309881) (lf 1153049062854688862) (lf 139269)) (node (lf 95119232770189) (lf 1144039658738401380) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 9150621006130030886998) (lf 13893198023) (lf 13893198023)) (node (lf 7584194605) (lf 1153040261258608652) (lf 7584194605) (lf 7584194605))) (node (node (lf 927820697673220230) (lf 3539307) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466419) (lf 126450683035676) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 124807187431444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 1153043560330412052) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 12483338298) (lf 5972959257) (lf 5972959257)) (node (lf 136901614280857) (lf 117661435084876) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967038159) (lf 1022439172210409508) (lf 14967038159) (lf 14967038159)) (node (lf 141303956283577) (lf 8560289133987883630618) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8412526040113556504708) (lf 1026919677798285319) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 8855355985369596788782) (lf 47834058006599) (lf 47834058006599)) (node (lf 8781695141208057757862) (lf 1022439175700070488) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3514795) (lf 972880885416919088) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 90119) (lf 3178773) (lf 999902483718062136) (lf 90119)) (node (lf 3825541157) (lf 963882479503720524) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 9150611980239078457396) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803303) (lf 7231790286609372577804) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1253521) (lf 3162439) (lf 1253521) (lf 1253521)) (node (lf 34637904994319) (lf 13690830876) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174915785) (lf 16845865059) (lf 16174915785) (lf 16174915785)) (node (lf 8523735143) (lf 140750105985038) (lf 8523735143) (lf 8523735143))) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (node (lf 11363716797751741415444) (lf 112161729380396) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777753) (lf 140752723296278) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 8191183113528157863958) (lf 8121131109) (lf 8121131109))) (node (node (lf 102264984453258) (lf 16912449541) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021037) (lf 138552827412566) (lf 139100906021037) (lf 139100906021037)) (node (lf 2105561) (lf 1022438073504071728) (lf 2105561) (lf 2105561)) (node (lf 2072701) (lf 8191183119025716002848) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3178785) (lf 140750240579646) (lf 1335435)) (node (lf 1400875) (lf 1080977169192976462) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 9372026955618059157562) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 6789122472035066576908) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3342681) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 1026919677798285340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836819) (lf 1022438071088152588) (lf 14832836819) (lf 14832836819)) (node (lf 1974385) (lf 6493974571253223391252) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 126452763508743) (lf 14161240211) (lf 14161240211)) (node (lf 12819308695) (lf 125356003328046) (lf 12819308695) (lf 12819308695)) (node (lf 16711885001) (lf 1130525562596212762) (lf 16711885001) (lf 16711885001)) (node (lf 8523817079) (lf 8560009910810986151962) (lf 8523817079) (lf 8523817079))) (node (node (lf 1318945) (lf 1035922481221517356) (lf 1318945) (lf 1318945)) (node (lf 139650796044462) (lf 139653412798566) (lf 139650796044462) (lf 139650796044462)) (node (lf 59930162274341) (lf 108864268427334) (lf 59930162274341) (lf 59930162274341)) (node (lf 69826438225983) (lf 8191327234213792120864) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 122887) (lf 3391789) (lf 1153043563551637572) (lf 122887)) (node (lf 1417261) (lf 138547391594586) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 9150548944137946316878) (lf 15906480325) (lf 15906480325)) (node (lf 2056431) (lf 8117360102938608271372) (lf 2056431) (lf 2056431))) (node (node (lf 774698310208405636) (lf 3539301) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524526761) (lf 1026933971449659420) (lf 97318524526761) (lf 97318524526761)) (node (lf 990910679371776148) (lf 1022438071222370318) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17248952497) (lf 1153018271562596372) (lf 17248952497) (lf 17248952497))) (node (node (lf 14429659287) (lf 131950321729564) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 139650057355316) (lf 1515577) (lf 1515577)) (node (lf 1810637) (lf 1022438072430329888) (lf 1810637) (lf 1810637)) (node (lf 2039929) (lf 8117423161029972967450) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414891845003001860) (lf 1035923580867362862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 1080958476085837868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 140752723623998) (lf 1892455) (lf 1892455)) (node (lf 17249067257) (lf 1153042461892509732) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 204817) (lf 3440955) (lf 204817) (lf 204817)) (node (lf 130304007577765) (lf 1135033558861054054) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893165199) (lf 1135043453861691482) (lf 13893165199) (lf 13893165199)) (node (lf 8389500973) (lf 1153043559793541132) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 1035953265466703900) (lf 3959840803) (lf 3959840803)) (node (lf 135804653084887) (lf 1022438071625023508) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007267) (lf 1153006177068728342) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 13825515598) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957909034) (lf 136353133035596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 139652943757518) (lf 1022413883576811558) (lf 139652943757518) (lf 139652943757518)) (node (lf 141303956054201) (lf 7231862355198526914592) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10847144904496058220550) (lf 1116991671687872519) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 1116988373153300526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1022439175968505948) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211529) (lf 140750106263600) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548875) (lf 3293461) (lf 8191210153817619808312) (lf 548875)) (node (lf 7046897705) (lf 1035940073407561804) (lf 7046897705) (lf 7046897705)) (node (lf 1646791) (lf 9371981916323250487348) (lf 1646791) (lf 1646791)) (node (lf 136905372803301) (lf 1153002877862707212) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1646745) (lf 3375437) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 15301640220) (lf 97318524510351) (lf 97318524510351)) (node (lf 1974473) (lf 1022399588180606988) (lf 1974473) (lf 1974473)) (node (lf 8523735087) (lf 8191327224318187470862) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 125355869110316) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691900403601495359512) (lf 1022408385213284378) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7852564533) (lf 8191237156723686408214) (lf 7852564533) (lf 7852564533))) (node (node (lf 102264984453258) (lf 17046683653) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150198964) (lf 16107044954) (lf 138551150198964) (lf 138551150198964)) (node (lf 1153043565163249824) (lf 140749300326448) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 1711436586065690716) (lf 990895282852692000) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1597603) (lf 3178789) (lf 999920076172542044) (lf 1597603)) (node (lf 3959775267) (lf 117656804606038) (lf 3959775267) (lf 3959775267)) (node (lf 13758980291) (lf 1144026463994593356) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 8191075021639542636556) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 918836583665713180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832787605) (lf 140752723214348) (lf 14832787605) (lf 14832787605)) (node (lf 1657386792662138928) (lf 8117288049742616723476) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 83417800140907063963435012) (lf 1105948) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577405079) (lf 138550143057966) (lf 16577405079) (lf 16577405079)) (node (lf 104576584825608357357961290) (lf 1022407286104293408) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800663) (lf 1153011674895384602) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805772432) (lf 1144008872278605868) (lf 10805772432) (lf 10805772432)) (node (lf 3825606689) (lf 138555109113976) (lf 3825606689) (lf 3825606689)) (node (lf 107598382910851810972958756) (lf 120958896332892) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 14093884496544365527102) (lf 1153042461624074272) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1171591) (lf 3359023) (lf 1153042464174211142) (lf 1171591)) (node (lf 11068262641749675245580) (lf 1080989263820882020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 1080977167783510094) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 8117396131735627300876) (lf 1859755) (lf 1859755))) (node (node (lf 918828891648401540) (lf 3457383) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030833321) (lf 1144027563506122780) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098999269854576788) (lf 1022399588717477908) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 958547) (lf 1153022669609173012) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 138547391594524) (lf 1677910037) (lf 1677910037)) (node (lf 8120639529) (lf 12482986042) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 1044959918857977888) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164312) (lf 8191237158922709663770) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125906229436579) (lf 1135002772535476270) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940561512800755716) (lf 9371981911925203976236) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108202919607636519910162470) (lf 140754334285892) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 17249050865) (lf 140750106181670) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 598041) (lf 3350935) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 1135039056419192944) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 9298194966416557129828) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177933) (lf 8191029986742780477454) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 3359091) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 1080990361923141660) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 140754333892628) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 8117288050842128351254) (lf 2023651) (lf 2023651))) (node (node (lf 14563877013) (lf 14362386518) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 13825163342) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967087265) (lf 1022424878693253158) (lf 14967087265) (lf 14967087265)) (node (lf 9445854497302812229816) (lf 8117315077937450762272) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15503532199) (lf 918836587491065914) (lf 15503532199) (lf 15503532199)) (node (lf 127007486189767) (lf 9298185929530488422446) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500754985) (lf 140754334482524) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326217) (lf 8117450194722365145136) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3227927) (lf 8191246182614638837816) (lf 1138821)) (node (lf 15637749927) (lf 1117004866834595916) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 9298086856935755857978) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803241) (lf 5903651734897633214476) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1006739467) (lf 3490127) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 16912449564) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 1022408384273760268) (lf 6107619411) (lf 6107619411)) (node (lf 16175194319) (lf 1153049057485979662) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 138550008840236) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 124807187480602) (lf 14564384969) (lf 14564384969)) (node (lf 16712114357) (lf 8560289131788860375062) (lf 16712114357) (lf 16712114357))) (node (node (lf 15944730714125) (lf 810742499852582956) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341807) (lf 126459138850916) (lf 4228341807) (lf 4228341807)) (node (lf 811075) (lf 1022435875017654328) (lf 811075) (lf 811075)) (node (lf 141304224522429) (lf 8117423164328507850784) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 172037) (lf 3326245) (lf 140753059151976) (lf 172037)) (node (lf 12550774955) (lf 1080981567239487574) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 9371972922318135263308) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 846766899294666764) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 3342685) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719401) (lf 112156226453532) (lf 3288719401) (lf 3288719401)) (node (lf 14832836757) (lf 1022405085873045518) (lf 14832836757) (lf 14832836757)) (node (lf 16175194289) (lf 1153011674492731412) (lf 16175194289) (lf 16175194289))) (node (node (lf 12147925139) (lf 98965106622492) (lf 12147925139) (lf 12147925139)) (node (lf 16577454231) (lf 113261777895476) (lf 16577454231) (lf 16577454231)) (node (lf 104576584825607806998102042) (lf 1022418281220735008) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130775) (lf 8117360110635189665818) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476967587) (lf 918829990421299246) (lf 11476967587) (lf 11476967587)) (node (lf 175925618933792) (lf 9297942734051098345516) (lf 175925618933792) (lf 175925618933792)) (node (lf 134705812644005) (lf 124809469460574) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358756543) (lf 6789194542823244169252) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 139271) (lf 3424565) (lf 1153042465382170712) (lf 139271)) (node (lf 11068532859376786243596) (lf 1135032459349426276) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232104501263) (lf 1117010363385856086) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 8117423153333391573004) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 3359083) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8855234388183685070992) (lf 1080981565829988380) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232775720983) (lf 1022408384810631188) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 8117423157731438084116) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 11678031918) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 136351925076026) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418639) (lf 1022413883442593828) (lf 69825364418639) (lf 69825364418639)) (node (lf 141303956299961) (lf 8117540254620284813338) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 125906229502117) (lf 918833288956182580) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758963909) (lf 810743596478529582) (lf 13758963909) (lf 13758963909)) (node (lf 131407143297191) (lf 1044959921408114758) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195139) (lf 8117396151526836600880) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187975) (lf 3522881) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 1144050653250650119) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695949) (lf 9372063007504822370404) (lf 1695949) (lf 1695949)) (node (lf 15906676909) (lf 6789122473134578204686) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715087) (lf 3539315) (lf 10805715087) (lf 10805715087)) (node (lf 1466515) (lf 1135039055815114780) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 1022408384944848918) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 8191102048734865047574) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 15301910628) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 136353267253326) (lf 103916399583387) (lf 103916399583387)) (node (lf 2105567) (lf 1022439172344627238) (lf 2105567) (lf 2105567)) (node (lf 2056315) (lf 8117360113933724549152) (lf 2056315) (lf 2056315))) (node (node (lf 15503581351) (lf 1035930177802911802) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 9371981913024715604014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 140754334580840) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260685) (lf 1153040263674527792) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 1153049059767681072) (lf 155653)) (node (lf 3825541159) (lf 1144016568860000314) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 9298086853637220974644) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404901) (lf 6789068428839538032652) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1253509) (lf 3260741) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 11677319196) (lf 1433647) (lf 1433647)) (node (lf 1695889) (lf 9372081023002843512934) (lf 1695889) (lf 1695889)) (node (lf 8523751535) (lf 1153018271159943182) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187981) (lf 3449251) (lf 1187981) (lf 1187981)) (node (lf 31339638464533) (lf 95669054717996) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 1022439171270885398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056518695862450) (lf 846777895082197014) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404369013426366930962) (lf 16107233392) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9224227823600260169882) (lf 126458199326806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2105565) (lf 103365904982064) (lf 2105565) (lf 2105565)) (node (lf 2072827) (lf 7010591498306157215776) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1204359) (lf 3195163) (lf 1153049060304551992) (lf 1204359)) (node (lf 15637815465) (lf 113258623877198) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 9371972912422530613306) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 8191048000041778364428) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5033385995) (lf 3227993) (lf 5033385995) (lf 5033385995)) (node (lf 131403384938639) (lf 1035923578652311580) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728659) (lf 1022421578413490188) (lf 1728659) (lf 1728659)) (node (lf 17114718415) (lf 8117261028144852451348) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 12819308723) (lf 113261375242286) (lf 12819308723) (lf 12819308723)) (node (lf 1777865) (lf 1022438072027676698) (lf 1777865) (lf 1777865)) (node (lf 16443547829) (lf 7010483408616565243930) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521677) (lf 94566926204972) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325179) (lf 131956831289446) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 140752723574840) (lf 1859747) (lf 1859747)) (node (lf 2089087) (lf 8191246169420499304480) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3309863) (lf 1153040265016705092) (lf 1351813)) (node (lf 12550758563) (lf 126452763508826) (lf 12550758563) (lf 12550758563)) (node (lf 12249124504285601153092) (lf 8412679181188222074958) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941707) (lf 846773496364531724) (lf 1941707) (lf 1941707))) (node (node (lf 81000834017453136398098436) (lf 3391845) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 62125695672337) (lf 1144026463994478620) (lf 62125695672337) (lf 62125695672337)) (node (lf 16443482261) (lf 103363623280654) (lf 16443482261) (lf 16443482261)) (node (lf 17248952553) (lf 8117360107336654782484) (lf 17248952553) (lf 17248952553))) (node (node (lf 10256777027746147745798) (lf 125351036682247) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107986675349635222) (lf 131953475846196) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 68725718491165) (lf 1022421579755667488) (lf 68725718491165) (lf 68725718491165)) (node (lf 16577781975) (lf 990895282450038810) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528894341157) (lf 95666572050478) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 8855355984270085161004) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 17181409403) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 9408965512754617893054) (lf 140750106165284) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 204805) (lf 3326265) (lf 204805) (lf 204805)) (node (lf 103915460059277) (lf 1080990363332509798) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197967) (lf 9372062999808240975958) (lf 13893197967) (lf 13893197967)) (node (lf 8389501029) (lf 8191345237617185357836) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 131948912263196) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1022421578950361108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 1153049057888632852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 12483354682) (lf 5973155865) (lf 5973155865)) (node (lf 1116994424494424216) (lf 13690945612) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114587351) (lf 1044959919126413348) (lf 17114587351) (lf 17114587351)) (node (lf 136905641238713) (lf 1153043560733065242) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368103) (lf 1035926879268028468) (lf 1368103) (lf 1368103)) (node (lf 47834057990211) (lf 8486430111093989425198) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076843046387410583718) (lf 1044959922616074328) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 990895283926433840) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 1044938479991849016) (lf 155655)) (node (lf 7046766629) (lf 112159112249420) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 9371972909123995729972) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 8117234002149041668108) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1384593) (lf 3260743) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 13825064988) (lf 34637770711055) (lf 34637770711055)) (node (lf 1974477) (lf 127558583541864) (lf 1974477) (lf 1974477)) (node (lf 7449927759) (lf 1153025967741452302) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 113261241024556) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882121) (lf 140754333909014) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131061) (lf 1153022669743390742) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403070090) (lf 16912523388) (lf 10403070090) (lf 10403070090)) (node (lf 139100905971885) (lf 139652339056726) (lf 139100905971885) (lf 139100905971885)) (node (lf 1777825) (lf 1130524464560963632) (lf 1777825) (lf 1777825)) (node (lf 14020088513050675347548) (lf 8560118000500578123808) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597579) (lf 3211553) (lf 140750643232836) (lf 1597579)) (node (lf 3154485291) (lf 1117005966212005966) (lf 3154485291) (lf 3154485291)) (node (lf 6107521091) (lf 927853679464792140) (lf 6107521091) (lf 6107521091)) (node (lf 893003) (lf 846764700271378444) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 1035926877187244060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 1130524462145044492) (lf 14564352197) (lf 14564352197)) (node (lf 1657386792662171752) (lf 6789122476433113088020) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7748434236364146507923) (lf 138547391594503) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454265) (lf 126455514972206) (lf 16577454265) (lf 16577454265)) (node (lf 16711884953) (lf 1044959918455324698) (lf 16711884953) (lf 16711884953)) (node (lf 8121147495) (lf 1153009475872096282) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214830105) (lf 1080958477495304236) (lf 2214830105) (lf 2214830105)) (node (lf 4228325425) (lf 136355548954736) (lf 4228325425) (lf 4228325425)) (node (lf 64328208785445) (lf 124807858847814) (lf 64328208785445) (lf 64328208785445)) (node (lf 14093884496544902529118) (lf 1153040262600785952) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 188423) (lf 3440941) (lf 1153049061109858372) (lf 188423)) (node (lf 24741897609229) (lf 139646903238746) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758931085) (lf 9298122896727891165262) (lf 13758931085) (lf 13758931085)) (node (lf 1958091) (lf 8191147079233580695564) (lf 1958091) (lf 1958091))) (node (node (lf 918813498284261508) (lf 3359079) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030849709) (lf 1035941170838618140) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269854691476) (lf 1044959917650018318) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 9445818464107210014896) (lf 846777894947979284) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14429642899) (lf 131948911755271) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 112162668904506) (lf 3825639465) (lf 3825639465)) (node (lf 2072797) (lf 1130524463487221792) (lf 2072797) (lf 2072797)) (node (lf 66528440295513) (lf 8191210137324945391642) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88255274414894044227608580) (lf 1080959577006932014) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 1144008871808548908) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 140754334236734) (lf 57731273252903) (lf 57731273252903)) (node (lf 17249067249) (lf 1153043561404153892) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 335889) (lf 3473723) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 1135033558995271782) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972559) (lf 1144050653250650202) (lf 14966972559) (lf 14966972559)) (node (lf 7315497005) (lf 1153049057351761932) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 3457393) (lf 1140973581) (lf 1140973581)) (node (lf 3959840787) (lf 1080989262411497500) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881943) (lf 1130524462681915412) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007251) (lf 6789122477532624715798) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 13825064967) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751532957909018) (lf 138552156323916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967087321) (lf 1022418281623388198) (lf 14967087321) (lf 14967087321)) (node (lf 136904835801273) (lf 8117306070738196004896) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10847144907794660253702) (lf 1135006071070359604) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98531217821732469624815622) (lf 8486529190285791756334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1130525567025397852) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227913) (lf 8117423173124600873008) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3326229) (lf 1153025970560024632) (lf 286739)) (node (lf 11342766245) (lf 1035940073541779532) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 9150666023434607001652) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899593) (lf 8117243009348296425484) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1646761) (lf 3457357) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 15435874332) (lf 105015240155303) (lf 105015240155303)) (node (lf 1974417) (lf 1022401787203895308) (lf 1974417) (lf 1974417)) (node (lf 7449731119) (lf 1153040261392826382) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422740499) (lf 3473789) (lf 3422740499) (lf 3422740499)) (node (lf 103916265447573) (lf 126455380754476) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900403601495359512) (lf 1022413882771505178) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980582645) (lf 8191246163922941165590) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888236565) (lf 17046741118) (lf 18143888236565) (lf 18143888236565)) (node (lf 138551150198956) (lf 16643981402) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859683) (lf 140752723509296) (lf 1859683) (lf 1859683)) (node (lf 14020088513050675347548) (lf 999902482107449376) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 1044956072446328924) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 1026938371710943318) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 8486529206778466173004) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 8560009903114404757516) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3490139) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 963872580610506780) (lf 1450033) (lf 1450033)) (node (lf 14161584277) (lf 140754333827084) (lf 14161584277) (lf 14161584277)) (node (lf 1657386792527921200) (lf 8191075026037589147668) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10182728842672787832836) (lf 95666437472284) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819259543) (lf 139649654702126) (lf 12819259543) (lf 12819259543)) (node (lf 104576584825608357357961242) (lf 1022408385615937568) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798679) (lf 8117315074638915878938) (lf 7986798679) (lf 7986798679))) (node (node (lf 1335331) (lf 1144008872412823596) (lf 1335331) (lf 1335331)) (node (lf 175926021652528) (lf 139654620758136) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076771388835266596) (lf 124809335242844) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 115457101795695841518534718) (lf 8560289137286418513952) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1237127) (lf 3457327) (lf 1153043563685855302) (lf 1237127)) (node (lf 11068532859376786292772) (lf 1117018059967332357) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854107422429315212) (lf 1117005965339344974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056363) (lf 8560117989505461846028) (lf 2056363) (lf 2056363))) (node (node (lf 1171471) (lf 3211625) (lf 1171471) (lf 1171471)) (node (lf 132503030833297) (lf 117653784674332) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1022401787740766228) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 990895282047385620) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 139646903238684) (lf 2214797335) (lf 2214797335)) (node (lf 8120639513) (lf 125356808634426) (lf 8120639513) (lf 8120639513)) (node (lf 52232909938767) (lf 140752723378208) (lf 52232909938767) (lf 52232909938767)) (node (lf 13872496543863466164280) (lf 1153029267081691162) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99517413531813) (lf 1144009971790233646) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758931139) (lf 9372026947921477763116) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563297027211302) (lf 1022435875957178438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 17249018097) (lf 1153025969352065062) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 598057) (lf 3375425) (lf 598057) (lf 598057)) (node (lf 130303739076749) (lf 1144046255673950320) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439662223) (lf 9371981942711529554020) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177901) (lf 1153003977508569102) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 3391859) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 1117019159478976540) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 1022401787874983958) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 8191075027137100775446) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 14362402902) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 125358150811726) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827033) (lf 1022425978204897318) (lf 1827033) (lf 1827033)) (node (lf 9187586568371679461560) (lf 8191102054232423186464) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11745419427) (lf 963872583764852794) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 9371972905825460846638) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 1044959923018727518) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178765) (lf 8191237171017337569328) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 8191327247407931654200) (lf 1204357)) (node (lf 11879653541) (lf 1135019265209892940) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 9298122885732774887482) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 6493947545257412608012) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1812045835) (lf 3359063) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221903) (lf 17046683676) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586627) (lf 1022413881831981068) (lf 6107586627) (lf 6107586627)) (node (lf 16175194287) (lf 5903651739295679725588) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 139649520484396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885015) (lf 138001327013914) (lf 16711885015) (lf 16711885015)) (node (lf 16980549861) (lf 1153043560464629782) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237069845) (lf 837764097616855084) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341883) (lf 131956697071716) (lf 8523341883) (lf 8523341883)) (node (lf 811043) (lf 1022438074040942648) (lf 811043) (lf 811043)) (node (lf 9445872513900345131228) (lf 8191210140623480274976) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 303109) (lf 3162407) (lf 1153029269497610302) (lf 303109)) (node (lf 11611234443) (lf 1117010364258517078) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 8855473095452583051340) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 8117306059743079727116) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719377) (lf 1026932871938015260) (lf 3288719377) (lf 3288719377)) (node (lf 16443449541) (lf 1022407284896333838) (lf 16443449541) (lf 16443449541)) (node (lf 16175177961) (lf 6789194534027151147028) (lf 16175177961) (lf 16175177961))) (node (node (lf 12147957909) (lf 112159112134684) (lf 12147957909) (lf 12147957909)) (node (lf 16577257623) (lf 117659824472116) (lf 16577257623) (lf 16577257623)) (node (lf 1810525) (lf 828750300621242400) (lf 1810525) (lf 1810525)) (node (lf 2040055) (lf 8191147086930162090010) (lf 2040055) (lf 2040055))) (node (node (lf 11476983971) (lf 927837189676056622) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 9371729710346070769708) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 127555966140515) (lf 128108474179749) (lf 128108474179749)) (node (lf 9445881521099734106334) (lf 846773497975144484) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 204807) (lf 3473717) (lf 1153043564893814872) (lf 204807)) (node (lf 97318390292645) (lf 1144039658134208517) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920488879339946054) (lf 1135024762163773526) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584194661) (lf 1153025967607234572) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723237347941498886) (lf 3391851) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1080961229026328720) (lf 1117010363385823260) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 1022413882368851988) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 1153025968144105492) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 11678048302) (lf 3825410069) (lf 3825410069)) (node (lf 16711622837) (lf 138550948364346) (lf 16711622837) (lf 16711622837)) (node (lf 1576312102422495310) (lf 103365099675684) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 136905775456441) (lf 1153040262198132762) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6641602578041397330052) (lf 963869285229969460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369609413) (lf 9371756733043346669614) (lf 15369609413) (lf 15369609413)) (node (lf 135805189808295) (lf 140752723689542) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227907) (lf 8191183127821809025072) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253511) (lf 3547567) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 1144050653854679160) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174932173) (lf 9372081021903331885156) (lf 16174932173) (lf 16174932173)) (node (lf 16980484301) (lf 8191075022739054264334) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 3252619) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 1144046255204073500) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 103364160151574) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056371) (lf 6789194535126662774806) (lf 2056371) (lf 2056371))) (node (node (lf 32437539397643) (lf 15301927012) (lf 32437539397643) (lf 32437539397643)) (node (lf 9224227824150620029098) (lf 138552290541646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826977) (lf 1044959919260631078) (lf 1826977) (lf 1826977)) (node (lf 1024123) (lf 8191147090228696973344) (lf 1024123) (lf 1024123))) (node (node (lf 8486285992611741450374) (lf 1035930177937129530) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 9372026949020989390894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 5682263784414951669772) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293453) (lf 8191345257408394657840) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3260687) (lf 972880885953790008) (lf 286725)) (node (lf 7046766631) (lf 927853682350473292) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 8486529193584326639668) (lf 5973286983) (lf 5973286983)) (node (lf 136904835916005) (lf 846758103201513484) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1384581) (lf 3293509) (lf 1384581) (lf 1384581)) (node (lf 34637904994343) (lf 12080021532) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174932113) (lf 9298276037806919712880) (lf 16174932113) (lf 16174932113)) (node (lf 7584211023) (lf 8560117990604973473806) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 3473785) (lf 11879587985) (lf 11879587985)) (node (lf 11363716797751741530148) (lf 98967589650476) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798002144061472918) (lf 1130525562327777302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 7305739397988488773654) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426366930954) (lf 16644087928) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 103916399665325) (lf 131955757547606) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810593) (lf 1022425978875985968) (lf 1810593) (lf 1810593)) (node (lf 2089211) (lf 7969822190140798730272) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597575) (lf 3244315) (lf 882809993186279486) (lf 1597575)) (node (lf 15637881001) (lf 1026933973664432206) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 9150620990736868098106) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052578913616040) (lf 1153006176397639692) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9597722763) (lf 3277145) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 1080959575597105180) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134467) (lf 1022425976460066828) (lf 14430134467) (lf 14430134467)) (node (lf 17114718383) (lf 8191048004439824875540) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 12416606359) (lf 117659421818926) (lf 12416606359) (lf 12416606359)) (node (lf 2040025) (lf 1130524463084568602) (lf 2040025) (lf 2040025)) (node (lf 2007221) (lf 8117288053041151606810) (lf 2007221) (lf 2007221))) (node (node (lf 51129237020685) (lf 1026915281966759980) (lf 51129237020685) (lf 51129237020685)) (node (lf 140200551866543) (lf 136354877866086) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 104466221916222) (lf 1876069) (lf 1876069)) (node (lf 69826975227999) (lf 1153030366995988512) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1613957) (lf 3326247) (lf 8191345268403510935620) (lf 1613957)) (node (lf 12550758539) (lf 131950321729626) (lf 12550758539) (lf 12550758539)) (node (lf 13758980237) (lf 8486466157483194499150) (lf 13758980237) (lf 13758980237)) (node (lf 1941675) (lf 7231916387398939181068) (lf 1941675) (lf 1941675))) (node (node (lf 112711552835723) (lf 3424613) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703081) (lf 963883575726948380) (lf 7583703081) (lf 7583703081)) (node (lf 16443285653) (lf 1022425976594284558) (lf 16443285653) (lf 16443285653)) (node (lf 141303419314353) (lf 8191147083631627206676) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1252047977019793414) (lf 126452763508764) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1107989974287171734) (lf 136351522422836) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1567303803656044572) (lf 1022425977802244128) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 2023655) (lf 999902481704796186) (lf 2023655) (lf 2023655))) (node (node (lf 88253503491431971867082756) (lf 1026916381478387758) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 9371864818334892130348) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 17181925564) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17249067261) (lf 1153025969217847332) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 335877) (lf 3359035) (lf 335877) (lf 335877)) (node (lf 103915728511141) (lf 1117019159478976517) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 1035953265466703962) (lf 14966972615) (lf 14966972615)) (node (lf 7315693613) (lf 8560280119092047478796) (lf 7315693613) (lf 7315693613))) (node (node (lf 927837190414786694) (lf 3375473) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3557187619) (lf 136347495645212) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038389123694614) (lf 1022425976996937748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023669) (lf 8117261029244364079126) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 13691314252) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 126457528238156) (lf 1531963) (lf 1531963)) (node (lf 17114587343) (lf 140752723410980) (lf 17114587343) (lf 17114587343)) (node (lf 141303956185305) (lf 1153049058291286042) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10846892702916925472774) (lf 1080962875541815348) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630687948871) (lf 1026916379263713326) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 140752723837016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 999902483181191216) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 140750106329144) (lf 155659)) (node (lf 3825606697) (lf 1026932874152804428) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 8855473082258443518004) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 8191020978444014092300) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1646737) (lf 3293511) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 14362001436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679505) (lf 1022395190134030348) (lf 1679505) (lf 1679505)) (node (lf 7449927727) (lf 1153029266276384782) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 117659287601196) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882073) (lf 1022405086678351898) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389566565) (lf 140750106050582) (lf 8389566565) (lf 8389566565))) (node (node (lf 12483518610) (lf 16912449543) (lf 12483518610) (lf 12483518610)) (node (lf 103916332548268) (lf 15301640282) (lf 103916332548268) (lf 103916332548268)) (node (lf 17248755873) (lf 1022439173015715888) (lf 17248755873) (lf 17248755873)) (node (lf 1711436586065756268) (lf 1153022670414479392) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335443) (lf 3244321) (lf 140750777450566) (lf 1335443)) (node (lf 3959791659) (lf 1144027563976278094) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 9298086866831360507980) (lf 6107521035) (lf 6107521035)) (node (lf 892971) (lf 7010483400919983849484) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 3391835) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 1080962874132037660) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564352149) (lf 1022439170599796748) (lf 14564352149) (lf 14564352149)) (node (lf 13577312605488510992432) (lf 846764700808249364) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 139646903238663) (lf 1220629) (lf 1220629)) (node (lf 12416508055) (lf 131953073193006) (lf 12416508055) (lf 12416508055)) (node (lf 52233044189211) (lf 140752723329050) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147479) (lf 8117306067439661121562) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214830097) (lf 1116987274514333740) (lf 2214830097) (lf 2214830097)) (node (lf 4228325409) (lf 138554572243056) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076773038304280644) (lf 118759873077336) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14093884496544902529086) (lf 8191345248612301635616) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 319495) (lf 3457325) (lf 1153040265150922822) (lf 319495)) (node (lf 26941055082509) (lf 1035953267547095140) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738445) (lf 1026933971449757774) (lf 14832738445) (lf 14832738445)) (node (lf 1958059) (lf 8560081960708442816524) (lf 1958059) (lf 1958059))) (node (node (lf 7527046280383705464964) (lf 3408231) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849705) (lf 1080977167783411740) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098997070428668052) (lf 140752723230734) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 974965) (lf 7010591491709087449108) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 136348368306204) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120639541) (lf 113262180548666) (lf 8120639541) (lf 8120639541)) (node (lf 16980353229) (lf 1022439171941974048) (lf 16980353229) (lf 16980353229)) (node (lf 66528306077785) (lf 1153025968546758682) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99517413499043) (lf 1116988374025961518) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 8855464070661142249516) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 1022425980218163268) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304224751857) (lf 1153049058962374692) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 598033) (lf 3506491) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 1144040758115811430) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040714383) (lf 8855473108646722584676) (lf 16040714383) (lf 16040714383)) (node (lf 16175177957) (lf 1153002877996924942) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 3482023) (lf 2214731791) (lf 2214731791)) (node (lf 1482931) (lf 1117018059967332380) (lf 1482931) (lf 1482931)) (node (lf 119311441649815) (lf 1044959918052671508) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007219) (lf 846764700942467094) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 13825531982) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957843482) (lf 139651667968076) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827037) (lf 103365233893414) (lf 1827037) (lf 1827037)) (node (lf 9445854497302812360920) (lf 8191093047033168429088) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10847144907794593103878) (lf 1144013270325116980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768226848774) (lf 8855464071760653877294) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642343) (lf 1044959922884509788) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260681) (lf 8191210149419573297200) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548883) (lf 3162391) (lf 1153029269094957112) (lf 548883)) (node (lf 11879653543) (lf 1080976069681348684) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 9372062981116543303732) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899561) (lf 8191029985643268849676) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454317793767374980) (lf 3440975) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 16107044892) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080977173958426768) (lf 1022405085738827788) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16175194343) (lf 8191345238716696985614) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570224147) (lf 3506557) (lf 5570224147) (lf 5570224147)) (node (lf 101716973625493) (lf 131952938975276) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549304248486395928) (lf 1022418280818081818) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16712114405) (lf 8191345243114743496726) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888236557) (lf 17046757502) (lf 18143888236557) (lf 18143888236557)) (node (lf 138551150149804) (lf 16912449626) (lf 138551150149804) (lf 138551150149804)) (node (lf 827491) (lf 140754334122032) (lf 827491) (lf 827491)) (node (lf 141304224719037) (lf 1044938478381236256) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3260709) (lf 140752253845596) (lf 1089541)) (node (lf 11745468587) (lf 1035945570965700694) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 8855464088253328293964) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 1153009474932572172) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3539291) (lf 13624369291) (lf 13624369291)) (node (lf 3288719405) (lf 927853678659469340) (lf 3288719405) (lf 3288719405)) (node (lf 14832836805) (lf 1022398488803180558) (lf 14832836805) (lf 14832836805)) (node (lf 16175194345) (lf 1153009475469443092) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182836929063844724740) (lf 95666571690012) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12013854871) (lf 102266661453876) (lf 12013854871) (lf 12013854871)) (node (lf 104576584825608357357895706) (lf 1022413883174158368) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114800375) (lf 8191102050933888303130) (lf 17114800375) (lf 17114800375))) (node (node (lf 2617548835) (lf 810743599364210734) (lf 2617548835) (lf 2617548835)) (node (lf 175926021652512) (lf 139654889193596) (lf 175926021652512) (lf 175926021652512)) (node (lf 130307766132933) (lf 138003474776156) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358953183) (lf 1153043561135718432) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1368199) (lf 3375413) (lf 1153049061244076102) (lf 1368199)) (node (lf 11068532859376786292748) (lf 1117018060839911524) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 1135020364117262414) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 990895281510514700) (lf 1663147) (lf 1663147))) (node (node (lf 43433863553039) (lf 3309929) (lf 43433863553039) (lf 43433863553039)) (node (lf 797232803100295312) (lf 1026938369496236060) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106587207) (lf 1022405086275698708) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007735) (lf 1044938477575929876) (lf 1007735) (lf 1007735))) (node (node (lf 3825410071) (lf 11543814188) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 126456320278586) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364451415) (lf 140754333990944) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466033208) (lf 8117459189826991996954) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125905692598437) (lf 1144009971924451374) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311491) (lf 9372062976718496792620) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 1022438074980466758) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157564759124410608) (lf 1153042462026727462) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 79791760605869320014184452) (lf 3408193) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 1135043454465704056) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 9298240002412830916708) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 8191048001141289992206) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288604689) (lf 3424627) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 1144040757645852700) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 1022405086409916438) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023603) (lf 1153009475603660822) (lf 2023603) (lf 2023603))) (node (node (lf 14563942553) (lf 1089626) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 126457662455886) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248805081) (lf 1022435873809694758) (lf 17248805081) (lf 17248805081)) (node (lf 9445854497302006923448) (lf 6789194540624220913696) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 127005338427555) (lf 102263507599418) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 8855473078959908634670) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738633) (lf 140752723886174) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195149) (lf 1153029268558086192) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3293463) (lf 8560280143281303289912) (lf 1335429)) (node (lf 12416524453) (lf 1144026464464650316) (lf 12416524453) (lf 12416524453)) (node (lf 1777865) (lf 1026922976333479994) (lf 1777865) (lf 1777865)) (node (lf 9150666052579048063144) (lf 6789095450437302304780) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812062219) (lf 3424599) (lf 1812062219) (lf 1812062219)) (node (lf 96218744414351) (lf 1035922479140667420) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107586579) (lf 1022418279878557708) (lf 6107586579) (lf 6107586579)) (node (lf 17114718439) (lf 6493947549655459119124) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 98967723868206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 1022421579353014298) (lf 14564384921) (lf 14564384921)) (node (lf 2072821) (lf 6493974574551758274586) (lf 2072821) (lf 2072821))) (node (node (lf 51129237069837) (lf 918828890909671468) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341871) (lf 136354743648356) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 1130524465097834552) (lf 1876195) (lf 1876195)) (node (lf 9445872513900345131196) (lf 1153025968949411872) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 565253) (lf 3211559) (lf 1153042463637340222) (lf 565253)) (node (lf 11745452195) (lf 1135024762768031830) (lf 11745452195) (lf 11745452195)) (node (lf 51132458688525) (lf 9150621000632472748108) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958125) (lf 1153011673955860492) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 3342687) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703087) (lf 1080976068271767580) (lf 7583703087) (lf 7583703087)) (node (lf 14564237461) (lf 1022408384407977998) (lf 14564237461) (lf 14564237461)) (node (lf 132507057856689) (lf 846773496901402644) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 810731505810817156) (lf 117656670355484) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855785096216887446) (lf 12080332852) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 68725718605901) (lf 103364831240224) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114783975) (lf 8560081968405024210970) (lf 17114783975) (lf 17114783975))) (node (node (lf 8338730055520019054755) (lf 963865986695086126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 8855247897879028072492) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 127558584074344) (lf 130307497435301) (lf 130307497435301)) (node (lf 9445881521099734106302) (lf 7010555471708161441828) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 335879) (lf 3178809) (lf 1153043565162250332) (lf 335879)) (node (lf 103915728511147) (lf 1144039658604183652) (lf 103915728511147) (lf 103915728511147)) (node (lf 12322920488879339945998) (lf 8486529212276024311894) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389533805) (lf 8117459182130410602508) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198697611) (lf 3457387) (lf 113811198697611) (lf 113811198697611)) (node (lf 1080961229026295952) (lf 1135024762163740700) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232641470535) (lf 1022418280415428628) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 8191345242015231868948) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 12080685108) (lf 5972893717) (lf 5972893717)) (node (lf 16711622825) (lf 139650460008506) (lf 16711622825) (lf 16711622825)) (node (lf 1576329145188302934) (lf 124807187562532) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 136905775325369) (lf 8191345245313766752282) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8412490009117514285188) (lf 98964972716084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 8855274920576303972398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 140754334302278) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293443) (lf 1153022671488221232) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384583) (lf 3178821) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 1144052852743716988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695945) (lf 9298240003512342544486) (lf 1695945) (lf 1695945)) (node (lf 16980484269) (lf 1153011674090078222) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187983) (lf 3375481) (lf 1187983) (lf 1187983)) (node (lf 12550824083) (lf 1135043453861691420) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 1022425977131155478) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859795) (lf 846773497035620374) (lf 1859795) (lf 1859795))) (node (node (lf 50029725442059) (lf 15436128358) (lf 50029725442059) (lf 50029725442059)) (node (lf 9224227824150620029082) (lf 139651802185806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248805025) (lf 140752723427366) (lf 17248805025) (lf 17248805025)) (node (lf 1040507) (lf 8560081971703559094304) (lf 1040507) (lf 1040507))) (node (node (lf 1384489) (lf 1080966174076698682) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 9372062977818008420398) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807456308923179341512744) (lf 5903624713299868942348) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326221) (lf 8560280138883256778800) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548869) (lf 3293455) (lf 990895284463304760) (lf 548869)) (node (lf 3288670245) (lf 963882479369502796) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 8855464075059188760628) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659657) (lf 7010429357724455305228) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1646725) (lf 3342661) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 12482723868) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679561) (lf 9372081032898448162936) (lf 1679561) (lf 1679561)) (node (lf 7584210991) (lf 1153022669206519822) (lf 7584210991) (lf 7584210991))) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 11363716797751741530132) (lf 102266124582956) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798001593970114710) (lf 1044959918186889238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 7969822184643240591382) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426299748362) (lf 16644104312) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 139100906021045) (lf 136353804124246) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248788641) (lf 1022435874480783408) (lf 17248788641) (lf 17248788641)) (node (lf 2056379) (lf 8117396142730743578656) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1204363) (lf 3490077) (lf 1044939579771912254) (lf 1204363)) (node (lf 8560118009301034123428) (lf 1035941172919189582) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107537483) (lf 9150666026733141884986) (lf 6107537483) (lf 6107537483)) (node (lf 909421) (lf 6493974566855176880140) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3293529) (lf 10403029131) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 918833285130780700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 1022435872064864268) (lf 14430134419) (lf 14430134419)) (node (lf 16040714415) (lf 1153006176934510612) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 98964972404743) (lf 12013756563) (lf 12013756563)) (node (lf 12819308711) (lf 11677679662) (lf 12819308711) (lf 12819308711)) (node (lf 1777817) (lf 1022439171539320858) (lf 1777817) (lf 1777817)) (node (lf 2023543) (lf 8191075029336124031002) (lf 2023543) (lf 2023543))) (node (node (lf 10478164980977407000588) (lf 1026915279751708679) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325167) (lf 138553901154406) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 107764756799556) (lf 57731139018789) (lf 57731139018789)) (node (lf 69826975096895) (lf 8117540257918819696672) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1105927) (lf 3375405) (lf 1153042464039993412) (lf 1105927)) (node (lf 6862972516324592599178) (lf 136348368306266) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832738501) (lf 8855401038958056620110) (lf 14832738501) (lf 14832738501)) (node (lf 1958115) (lf 7969786150348663422988) (lf 1958115) (lf 1958115))) (node (node (lf 112711552868493) (lf 3457381) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 113255738097692) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269854691524) (lf 1022435872199081998) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16175145137) (lf 8560081965106489327636) (lf 16175145137) (lf 16175145137))) (node (node (lf 118207768879251) (lf 126450682527751) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989973884518550) (lf 138550545711156) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1567320846287601692) (lf 1022435873407041568) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 2023639) (lf 140750106083354) (lf 2023639) (lf 2023639))) (node (node (lf 88255274378863047984037892) (lf 1035923580733145134) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 1035922479141044268) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1044959920871243838) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304358969585) (lf 8117450188125295378468) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 598021) (lf 3391803) (lf 598021) (lf 598021)) (node (lf 97318390243469) (lf 1117019160351539302) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1117019159478976602) (lf 16040714439) (lf 16040714439)) (node (lf 8389501005) (lf 1153042460281896972) (lf 8389501005) (lf 8389501005))) (node (node (lf 927837190347636870) (lf 3408241) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3557187603) (lf 139646433181724) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 1022435872601735188) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056437) (lf 8191048005539336503318) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 13825064965) (lf 10805780631) (lf 10805780631)) (node (lf 34638576115739) (lf 131955086458956) (lf 34638576115739) (lf 34638576115739)) (node (lf 140202699579599) (lf 140754334023716) (lf 140202699579599) (lf 140202699579599)) (node (lf 141303956185273) (lf 846766900636844064) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88859811084653856798556166) (lf 1116991672560844852) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 1080959575597465646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 140754334449752) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 1044938479454978096) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286731) (lf 3277077) (lf 8117423177522647384120) (lf 286731)) (node (lf 7046832169) (lf 1026932874287022156) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 9150620987438333214772) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915945) (lf 8559955859918876213260) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1384601) (lf 3342663) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 737308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174915729) (lf 1022398488668962828) (lf 16174915729) (lf 16174915729)) (node (lf 8523735119) (lf 1153030365788028942) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 11543461932) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549287205854838808) (lf 1022407285701640218) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8389566517) (lf 8191210135125922136086) (lf 8389566517) (lf 8389566517))) (node (node (lf 12483518602) (lf 16912539772) (lf 12483518602) (lf 12483518602)) (node (lf 1135011022429913260) (lf 15435874394) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2105505) (lf 1044959919931719728) (lf 2105505) (lf 2105505)) (node (lf 1711436586065756252) (lf 972880884343177248) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1597587) (lf 3277089) (lf 140751985410136) (lf 1597587)) (node (lf 3959808043) (lf 117656670388310) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 1117004865827717196) (lf 13893214411) (lf 13893214411)) (node (lf 909411) (lf 8117288045344570212364) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 3440987) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 1144013269854748700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832787653) (lf 1044959917515800588) (lf 14832787653) (lf 14832787653)) (node (lf 1657386792662171696) (lf 7010483405318030360596) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 29139004465171) (lf 1089564) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577405095) (lf 136351119769646) (lf 16577405095) (lf 16577405095)) (node (lf 52232909840411) (lf 140754333941786) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523800679) (lf 8191093043734633545754) (lf 8523800679) (lf 8523800679))) (node (node (lf 1297054836503805968) (lf 1135001673023848492) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4228259873) (lf 139654083887216) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076773038304280612) (lf 124809066807384) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 14093884496544902398014) (lf 8560280130087163756576) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 581639) (lf 3522861) (lf 8191345269503022563398) (lf 581639)) (node (lf 59926403915789) (lf 1035953267681312868) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 1035941170838716494) (lf 15906480269) (lf 15906480269)) (node (lf 1859787) (lf 1153018271025725452) (lf 1859787) (lf 1859787))) (node (node (lf 918828891447050372) (lf 3424615) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030849681) (lf 1117005965339246620) (lf 132503030849681) (lf 132503030849681)) (node (lf 1098999269451923604) (lf 140754333843470) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 958563) (lf 8117396136133673811988) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 136347495137287) (lf 1253401) (lf 1253401)) (node (lf 66524279119913) (lf 117660227125306) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353229) (lf 1130525562998865952) (lf 16980353229) (lf 16980353229)) (node (lf 66527500640313) (lf 8117450182627737239578) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125905692565667) (lf 1116988373152940039) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 9371972904725949218860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 140752723673156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17249050873) (lf 1153018272770555942) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 335897) (lf 3522875) (lf 335897) (lf 335897)) (node (lf 130304007577741) (lf 1144040758250029158) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439695047) (lf 9150621013826612281444) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980517101) (lf 5903633721598635327502) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473615) (lf 3539313) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 1144039658134208540) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 140752723279892) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056439) (lf 7969714098252183502870) (lf 2056439) (lf 2056439))) (node (node (lf 12416393365) (lf 14362001413) (lf 12416393365) (lf 12416393365)) (node (lf 11585104749883086422042) (lf 117661569302606) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17248805085) (lf 124807187578918) (lf 17248805085) (lf 17248805085)) (node (lf 9445854497302812360888) (lf 1153011675298037792) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11745435815) (lf 1144013270459334708) (lf 11745435815) (lf 11745435815)) (node (lf 118211393167559) (lf 9150611976940543574062) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755017) (lf 140752723869788) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293449) (lf 1153025970023153712) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 7969885253729721565240) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1117004866700378188) (lf 12416524455) (lf 12416524455)) (node (lf 1646789) (lf 9372080995515052818484) (lf 1646789) (lf 1646789)) (node (lf 136905372803273) (lf 1153003977374351372) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1138699) (lf 3457359) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 16643981340) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 1022407284762116108) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 1153042460416114702) (lf 17114734831) (lf 17114734831))) (node (node (lf 3422773267) (lf 3539325) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025301) (lf 136350985551916) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777879) (lf 103364428587034) (lf 1777879) (lf 1777879)) (node (lf 2040053) (lf 1153042460952985622) (lf 2040053) (lf 2040053))) (node (node (lf 51129505521691) (lf 783720902088310828) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564735) (lf 17046683738) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 103366441852984) (lf 843875) (lf 843875)) (node (lf 141304224653501) (lf 140750106132512) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 106501) (lf 3309861) (lf 140752388063326) (lf 106501)) (node (lf 11611234467) (lf 1035945571099918422) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 9150611993433217990732) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 6493992581253686394892) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3244381) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 963882476215304220) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443482329) (lf 1022399588314824718) (lf 16443482329) (lf 16443482329)) (node (lf 17248952559) (lf 846766899831537684) (lf 17248952559) (lf 17248952559))) (node (node (lf 10182836931263069331460) (lf 98964972404764) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12819161239) (lf 112162266251316) (lf 12819161239) (lf 12819161239)) (node (lf 104576584816600607743361050) (lf 828750299010629664) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712130791) (lf 846773497304055834) (lf 16712130791) (lf 16712130791))) (node (node (lf 11208532131) (lf 837765197128482862) (lf 11208532131) (lf 11208532131)) (node (lf 175926021586976) (lf 783720899202629676) (lf 175926021586976) (lf 175926021586976)) (node (lf 134705812644037) (lf 122058407960670) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304358887647) (lf 1153049058693939232) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1630343) (lf 3391797) (lf 8191345279398627213400) (lf 1630343)) (node (lf 11068532857727317475340) (lf 1117018059967332359) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232104534031) (lf 9372062995410194464846) (lf 52232104534031) (lf 52232104534031)) (node (lf 9224444023323630321834) (lf 140750105968652) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961448974183116652550) (lf 3342697) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1080961229026328744) (lf 1035945568885194780) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232775721031) (lf 1022407285298987028) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 140750106034196) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 11543830572) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 131953878499386) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451407) (lf 1022408385884373028) (lf 69825364451407) (lf 69825364451407)) (node (lf 141303956299993) (lf 1153030366593335322) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 125906229469349) (lf 837768495663366196) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369543875) (lf 9372080991117006307372) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 1022439174492110918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162371) (lf 7969822198936891752496) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 1144050653720461432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 9298276031209849946212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 1153006176531857422) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 3473779) (lf 9731956877) (lf 9731956877)) (node (lf 1466531) (lf 1117024657037197340) (lf 1466531) (lf 1466531)) (node (lf 135804653068487) (lf 1022407285433204758) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056419) (lf 8191093041535610290198) (lf 2056419) (lf 2056419))) (node (node (lf 14564139161) (lf 1106010) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 131955220676686) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967054497) (lf 1022438072832983078) (lf 14967054497) (lf 14967054497)) (node (lf 9445854496202495295672) (lf 846773497706709024) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 15503515811) (lf 1026922978548154426) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 9150620984139798331438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 140753059471464) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244301) (lf 1153030368069730352) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 1153042463234687032) (lf 1597573)) (node (lf 15637749925) (lf 963883578881130574) (lf 15637749925) (lf 15637749925)) (node (lf 1908937) (lf 9150611983537613340730) (lf 1908937) (lf 1908937)) (node (lf 8855486620552901755048) (lf 846761401736445964) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5033287691) (lf 3178841) (lf 5033287691) (lf 5033287691)) (node (lf 105015105904783) (lf 1144008871808172060) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761491) (lf 103363489062924) (lf 1761491) (lf 1761491)) (node (lf 16040911055) (lf 846761402273316884) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 102266258800686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885015) (lf 1022425977399590938) (lf 16711885015) (lf 16711885015)) (node (lf 16980549813) (lf 6789122479731647971354) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888187405) (lf 927836090164428844) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705583) (lf 138553766936676) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 1022439173552586808) (lf 1892579) (lf 1892579)) (node (lf 9445872513900345000124) (lf 8191237162221244547104) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1155205) (lf 3227943) (lf 1153049060707205182) (lf 1155205)) (node (lf 12550791339) (lf 1144031962022789206) (lf 12550791339) (lf 12550791339)) (node (lf 51132458639373) (lf 9298276018015710412876) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941731) (lf 8117315066942334484492) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 1117004865827602460) (lf 3288702993) (lf 3288702993)) (node (lf 16443449493) (lf 1022413881966198798) (lf 16443449493) (lf 16443449493)) (node (lf 17248952557) (lf 7010555462912068419604) (lf 17248952557) (lf 17248952557))) (node (node (lf 1237015) (lf 8926216220) (lf 1237015) (lf 1237015)) (node (lf 1107989974287270054) (lf 125356405981236) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 51133398229021) (lf 124807187529760) (lf 51133398229021) (lf 51133398229021)) (node (lf 17114783959) (lf 1153018271965249562) (lf 17114783959) (lf 17114783959))) (node (node (lf 1351717) (lf 963865986829303854) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9371756731943835041836) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 17181409379) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 9445881521099733975230) (lf 1153018272636338212) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 598023) (lf 3277113) (lf 1153049062720471132) (lf 598023)) (node (lf 97318390292621) (lf 1144039658134208519) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644899552838074382) (lf 8855473100950141190230) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194637) (lf 8117540246923703418892) (lf 7584194637) (lf 7584194637))) (node (node (lf 783705509597364358) (lf 3506539) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1080961228892078224) (lf 1144031961552699420) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232641372183) (lf 103364025933844) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 1153042460818767892) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 12080701492) (lf 3825475609) (lf 3825475609)) (node (lf 16711622809) (lf 113263388508236) (lf 16711622809) (lf 16711622809)) (node (lf 1576329145188270158) (lf 1022425978070679588) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 141303956283609) (lf 1153042461221421082) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 8412526037914533249156) (lf 1026919680013271092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 918829987535618094) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1022438076188426328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3416479) (lf 882808892869345328) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646727) (lf 3195205) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 1144052852877934716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174932169) (lf 9298276032309361573990) (lf 16174932169) (lf 16174932169)) (node (lf 15906480301) (lf 1153012773601722382) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 3408249) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 1144050653250650140) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1022435872735952918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859763) (lf 8191147084731138834454) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 15436144742) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 14362034262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810649) (lf 140754334040102) (lf 1810649) (lf 1810649)) (node (lf 1007707) (lf 1153018272367902752) (lf 1007707) (lf 1007707))) (node (node (lf 2751782949) (lf 1116994971095728186) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 9372080992216517935150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 6051198665889813790732) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162383) (lf 1153042462697816112) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p34924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c616980948fdb01d43f688e31b97229428a4833a3461e1437786490dce1aa43a486cb0eda0884084841d02ee46bc6fc91b104920b2c13582651966359c01b820b2366180446989091066071c0da8d7f064e432c6e5839d138946ce203840b1bba374402b8045012946c63c38392a35f29745308094a3471bdc32487870dce18448d186cb0b8209941c751ad81fa02528d5d06b076546a60bb8094831f146c280418d831e009c0c651a78aae312a8d2c26b0725468e37b86ef0e3218443b783110b814686165919f8d360ab2268c347067e04840b4814c8993132437584d0a33b0f141df84c6a33719a43c8514d8f0a1a948a651998f0a1cf434e87bca1ff1e0c87f489d9206227244cc8bf1131465e82485a71f9546560bb82212327042404a50a58f0205fc29f90a490df21ec43751718c8218f48b848d191da2342881c63b220621aa8c8c2b5051d463e2c484fea31b0fd42ee518b923221943d6c77d0f5a1b6c1b45189a13e242a8c3c6ad05660aa2883c597220d461639786890f55460e07d80e0a3030f942e6512ba14e44aa8bfc5e90d593a860cb81a11d4145f630e917b84420d8a8bcc2b5076d45de20d8094a2eb20a4410c907104145ce879807490c322ec43044e38932138a8b1c51722c545c63a087ba8f831e1c1d287c08fcb1f9442348ab8d0622aa456c8ad0f5545be34187aa91bb237431d516d8d2e1eea8b5c69b055145a639f87baa2030f94829490d8ef61cc43d747df8fbe2432456c5410efe246448e87e50fbe242c45691010c561e428b3c197076d44763bf84270cce44728b2c23f0cad22ae3bf90a7115644aa8b1c49f0a0142ae3c3823f074a1a941bd86f50f8522ae45587ab0fca1b348555161923622aa895c77f0a6a14cc318912a8f631df43d8515f87ea41928aec90d121e21d2853c77b123224743f287df121622b4853507b8f0e41ea8adc71d099541ce1ce907285b71284251803285af0b6c04582d6a2b31e1c1d19062a2af1e1c1d187c2a2ab145c27f45058e8e0d1a27fc5050de613fa21ac437086a00ca3c5c77d0f16454e88791518efa1cbc34487ac8ba7165c2e9514f8b3e1a7c1fa87430bc945361d287bca2970e9c3de51498432084c2e051478b3e168c0fd48d98fca236431d51458f2622ce31d890b123623623f0c7e11165450e2a0913ea283199c29e913f8aae1df489e878b12161f944558919212544f62ab84290d1e1df436686d10f564274298513b921e22b289cc433086200ca84ed09d115944de017818a878f02d41e38129006544d61c4867d04f144ce14982dca2630b04356512f8bd2173a896d10b123d44ae36c87aaa25316842d18032a24f1cc42ac87aa912723b444951258d5a448e486890f11cd448683488e4a23f19fc867511d923a1f7c45689190fca242c29e878b0da214c288dc68322331df43d6511785821aba88ac59d0e3619d42e04e5b9f3a3b6c0cf8e5aa22708fc15651118b3a19e4867510fa1f22462886c7e512161e32882c77d2209442e48188cea21308ac15b828c91b7236c31d510787ca174a882c22b073a0ad43d990f50519440e47688dca2031dfc2a085310da21e3a3d5c77d0f5543fe2a5871d0f3543f611782bd051943ee45590f99236242a87bc8ed10a543d642988ed124143ce47187eca1e30be43818125068143be1df83f8a1db010c10981b703bd032601f826b019143ae4058185921220aa0c1c185001a060a874c11f023a1c0a873c2ef06f543963a3814ca1c70bb41a050e180820bb417c813ca0cb1d1483250df8822119c24a50dda1ba3dd41088f7ca1bb08341078f8aa1b701040b78094a1b3167c2ec8656a1af06dc0ee81db0e460c7286ac1b703b9434e392831ca1a3015c1e1842f07ed11be23783c307ed433e3c382390cad433634f842f0cad09ce01f8273089e0332865c055042e0252864c11b027913de08d816f027913c627b84f10e05431e0b981b0a18b015c20a8094a18709ac16f50c18252062a85fc59f0f0a1cf438150bd84e242c285dc11b062a04f285cd0b1019642de33f8278a16b03fc0d850b3883e1d9c3618622a16300fc06450af921220ca000c00f0002071433281c89113241c44450ad890e0252854c77b215214d41b588ab0da61f94855c90b0f2542a63bd886510da1f943f0890b1166429e29985350da218ac3c950a586de1b8429b50a38f0619d438d879ca143107c04a46298c521e4c48587e510ca23c41b486370dc518a6314862d0dc60da447a890310d1427e48d8864a13b1f7c48e50798b2a1c443329078a1370bbc19050998b3a16fa84bc81911f6200a84ac7470e05424e3be868f08521eac36c8530a12308b41b64879924a0edc3f1c7e310f1423e20c876ca11b0bd4381508b8f2218b41b4508983b2421e2ce83db0b8d421638786690f19420e3c382f506f542063be87af0f621b34313878ca0ef0dac3699076a0ff2474433c90f10cd41f61718368a0f70bd411f837aa0f3070c2d9507786da18b43c650758efa22ac45687e50fbe242c48e878b0c4e1eaa839c77d0f5e24743ef88ad084e19ac83886dd0a6141c63be869104561eb431d891d11b7243c46d506f8e160d343aa506d856a1a441ce83b30f5a41ae439906992362462833c71d0f4141962cf86a103f21792831c7410f851876044808f05bd186e30d80930c39) (ReplayFast.packedGroup 6 0x230442a85af060a179c1a4876e93db1c34331878d8ef61e3248cc59f1e61214e39a90228527396c02291cd0526479c4ef429393161dec331870d0f1a242c48d91e7123227b442991f11ece396c4eb838f073640a439d829293db214c72d865323ce27b287cd2031d3d27b634d89ed0e6a452a7b3d1e70e76262c32988531cb63d9c87c823f0ef601148e689df0e1a198c3c6890b123624648f8829305ea47d2149c39722a2278c2cf8292a1f3479c4f64f678e6a453272dc2ff10a647c472d90f9071e370272dc98b05fe214c8f8865321f20e3c8f8869b008a473439d914b1cb63d9c52e89f7073640a27b3c0431ece3f0c81481c30736266a426c8ed1099396e38791f1008a47341cb82931cb61c3c02186631ece454c7e181c313513d9e0218f671361396e52e8e5b13490a4e34d86090bbe0a4c75b51039f863b5c181900ca1f3214c11f82ff23e2194c8fb507d8a4a1322429c8530dfa1ba48e4502783323432429c853204d40fe386866322a540ee78e8ea90332389a813d1e712b9409683583b48f1f1dec3c74fc5845e41f2798c6090e6e4052463c25d0cad214e4638045239a214c4bc4e5b8cd2454c52649f99d6a38d40cc8f2a90a71cec4c5870f05fe020404286530cc6214c16a8eb713f20e3c79886630b2a010c72d8f6783863f0a72dc01d0032091c3bd89b11336265c4d48697045e0b8c1cc868d0cae0da4211910293f3020404282d50cc61c3c4fc8e5b1e633cc40e180431ede3efc15a83af22a6271a798c70f132e26a41ce91529d6f182434a86ca9cb7020404282d50086274c4d882b503863efa4fcc3a32045214e329885313f20bfc020803f00360064021818b07223d9c75b9201125d27e639d803f008608e413f89f92416010401f80431ede3f1475c8e3d073a067c49949f986ea010401f80431d7238f48fd8f3090a7262c32991d310a5251624c85550a65214e39d90230cc61c3c3bd9207128a214c3048a6d138e27e41ce8691045e280e3c690f92315214e3bd804510a6482481d48539c1e0acc811804513a6280c1cc885304ba409481349458e76408c020803f207e182453689c7128a0e7472d503f8472198c022920b20760e744e389330d2a177480a90d908c227048a189baa07740fc2d3903aa417408c4c9489791da225a903c73b20461c3c9035209873a0e6c4db50258b4e4092903c6631326454c902c39d12b147fe2aa87aaa3a7474c8ff860912f947fe1cb898b0cc61c3c17f915323fe0e44020803f003600640c492051d3e3ab47028195125d481600d8019031200fc4979203a40238ac0cc8f20a403064c0cf8e1ea3ff0e8c4c9510da21a21928fec9170fc60eca429ca0314da274c11782e306d21a542ee901521b221ac23081e311da28b44298693051947ee0cc892ea2a71dec8a9878ca3df070c8f751f985c60c12463c083010206c242dc305118e23b442d51f785ea0e848fac39506f547ce1c98320a3e300fc02182cb046a09ea8f7c7110b2a199415a822b0b5e094c4628903109547b64f591e78e32479a8edc2b523b547ae38084cca3d30e4413f51e78082010c17691e690a3246c42851e786b60c7a8f2c1ff1af547168e28074a3a71c5c8e951e380ea471406151e18d3608fc1d082b0a3bf020404282d4a0471a5c3de4e0f807e010c365864d04f53826020803f008a383c2d38e08a02b1a542ef4fc1a0463f042d39014a3bb427c43951db84560a328ecc73923af147c3b651d58a4a1db28e9c5250e761db28e6c59d2399233e46789031129474617a833ea39b1c5430885be8ca7473432951cf8a3613f28e6c041008a1be437391c0a39723b446351c9808201148e0c5250999036602480d8a3731a242e647eb91f61fac03a4de78e1a198c2ca831f037e16bc3c68ddd918a240c48848a391f6228c28a4d7f82d202526b3c29303f5227e44f8815920e2052479c8d111611de648788f30dc5194e3bc91b909261bbc37391c10ee21b1c30c86531a170d7c04a49bf835e359c40c46539bce365437c86ef0ca61924029805100aa015c6858ccf1afe0aac6ee8503050e136c4df51c79142202e484880aa38b29ac3f451c189261dac30c91c0a387137c22c8a20a38314ac04a805500a61bbc37d83428feb04340a14185830a1fd28dfc3fb08ed46f60298055068d46ee38888f5920623d437151a78926025242bc90f10ad468e47d88a29bf320a43ffc9070ffd37464518d6791f620b262dcd67234e316a6b3c5550ab23152535c9090fe927ee1cb833e9067014c02a83428ef320cc8dc86f70dde192437386cb0ede468c11081090ef227ec04a90cb00ae177c8dd8a6a8ef31de44fdc043008a37e46b385a71ba11de608486e70dde1dbc11082b32346025486586490dee1bbc2ef80570e1a198c373876f06921e143bc8787237627ec537839b076645743c651bb9bf235fc2e58ddca3731bbc3738617236f10743b651b3820e0252419c8331b89468e37786e70eda05dc3b7483390661bbc37385250ee133c62aa8557188520ce41991a319e246cc3638d94a36708041038d7f1ace0c448764cf190661dac30b91a30f0e1d248d98cf11aaa46d42c286f90dce132a678cd9501ea379c0b08787236a33c401c86f90dce13340228de709160f741df8ddd009e10143f650f380ea43cc45251b586260e428d9c6c71065)) (q (ReplayFast.packedGroup 6 0x4392939d13b0a6149c61e6888700e949be33a871b0f353e9644d88fc9deb3eac7d284db1de916fe30985bea4db0d2418d526b815a037a294c7170a521dc2934c7df11fd45162129144a4cf089430f52658e1217ac3a952638a96132a930c16f0279497e11f837aa4bb0b8c1b5525b815a039a91cc67724714966874813ca4af408483052558e320c72929c14324a320543ee524f8e424262926c54907b6127c28b8721098d492e33d879aa49302b407052478d4a491639a87baa48714943ba524184320aa291fc6a522d148f63338792a47719dc390923987b6426291bd0fb0f1d48b6117922ca46b19d487f52338e0e48c6333853d23ea48be87d8792a45b1e4c915d18906d948a607e80e4a44f1a8c8b4521b8cf6153c3cd51f5893214f48f1c4270a61472635191bf8aca1eea8a2c77b045e45128dcc2230c3d466e214853086e308bc1b8518b8446188a8c0c73522971a8c3dd4895912a138644e84e0a21303ec072510584562372810d0210e9e416a86bc3bf07f521563888854a18700dc8f14de78ef6379a314c77b0c51422e3bd908aa177014491350b98b3a462a852c021237d424e17c91c8a123109c85244d1a37a134283bc04321ad41b601f90b89f8b1dec83b4d678efa41b22dfc59d0b7d25163999180923715848c7490f8d224412484c5572125241e2cb921a91831bcc46049038f0a452a480c1a123e923ee3c08fc48feb012c3fa48f98b2e46e247bc0551acd23c63be894491db1e0484848eb8ef6466a471c687221123860b790ba9197029c86048c38202430a2e8c5970ba10db63c0836c8b5b16542d64131807204c22e6c5970b99071e01d81c6839300ec0e441c5807607121e6c03d07990f3e01e83ce817f00dc05f40c1806e030205dc037017502f601b80bc818700dc06141438096050a0a2c04b028905060258140826b00e409a40d78092035a06dc04901b5079e02681e683d301340f441e5809a07920f6c04d03d904de01c813687a300f41e841cb8076072a0f5c04d03d504ce01c813287d3013c1f443eb809e0faa1f3c04f07cd0fb602783ec8f5f1df43d745cf8b2e173a424c90f109122fe48788c28fe3246c3f8489b9236232a445c91b1135220e47188829083238c420483591c620d23fcc8e30ff1201647188049103238c44547db91f61f6a43dc8fb110120fe47d883e903323ec40c480d91f62032427c87b109d209e45f882691bb23b446e48d791da23aa462c903120121664818858917b240c462487190e222f245cc8711171221e438888691ab21c446b48a990e222a2447c871111d22ee45d88d4908722ec4214837917620da3ecc9090fb121fe484887e9047242441147d7920e1f5a41dc90710751b8e47c86e291bf23dc37147f191e21b8a31dc8e10c751fbe46f863a80eb1fc403a47e98fde01d23f3c7e900e91f763f38074802f1f7400b47db8fb6005a3ecc7d9002d44be3408597225d0da63c0836886e31e041b8436b8f020daa1b7c78106dd1e4e3bd87928f231dec3c847b38efa1eca29ac77f0a6914e63bf85388a631dfc29845338efe14ca29bc77f0a6d16be2ca85ae8b6316542d845b38b2a16ca90bc057242d484e028921290a71e1442950238f0a408a8c1c051230540562cf90148ca71e0c32951a1846a46828b6c78522d91f0635287c0a2d31e148b450e580a64392064c1010191419e3c19066a29316748a450ef80ae43ba89ac2392269449e3479126a1cf1e1c873446f80ae11ba86ac21321a913de02084f6a19301048644273820609ca859c225216507ee02a81fa87f7015c1fd43ff80ae0ffa1fcc05707f10fde02b83f687fb015c1fe47bf8f0a1efa3dec7850f791eee3c287ba8f871e143e150638f0a418a0eec04303b90e0e3c383828f3f1e0c3cf40cf807e033a065c03f019506f62d181bc879316841e4413d808204f2071c05101c5039e02880e68bcb167c2f2414d80a60532072c05101c9037e02880de81c3014407040cd807e0332068c03f01a117062ce85c08b8b16742e245e38b3e178a2f0c59f0bc1177e2cf85de8bbb167c2ee41db8086076a0efc04303bd078602181e087bb01141ee437b8f0e0dea1bec78706f90dfe3c3837e87031e1c1c050858ef642122e1c59d0b85171e2ce85c68f431e0c3d0479d8f061e723cdc7830f3548660289218a39b19b48e651f18ce647c28a3c055228d1f5e3eb8016a44f037c05792258162195a5dcc2bd05822ee2911c3fb0b420f1438152218ca209141218703094f12942538032a43f194432780b7225148767cb900d07623fa290dc6890b9d486607e84632425485e23083c307f1485637486f10ed9484e05880e0a42308fc1d082aca41f014402a82aa9e63167c0fc8f30a41b1c54308876ca41719940e18252a31b1ce434c859f0c124632903c05709fd462e2d1865103be09ea7e9ce8b050e3f4a847c35f231516fe38a908f0b7d47ee39c87170a361dc28dfc02b086e46fa8e0c49f09991dde38b91c08eeb1dd43728776a3ef396476c819f1f3147d60c9819f1c41474e0b581690ee147268de802d024207ec1a3518b86ba02528a6c73b0c320d743b74e2d9c5a3abc0d28f98a2870084011818aa21b1dec886507d845e396e1cf8e5a9ecf14ec4324e5b8d22280e3bd8a0290cb0104022907c8fcb1f9443248c18dd6139c3b848558b2a) (ReplayFast.packedGroup 6 0x21bc4929118a10f1c8484354338e4a0c6aa18c6970f964be29f7c665069a070c9f7542f8bd21a04898542d8ea23e942e6542b85ae0b047f4542982120b52a13d1190c660da2a12c7532847231447454218582094a898c6612261507e2a587a0a83b19bc87f541b8e8245b2a0cc69722d1505e46c8846a82b15949495413869a0b8c3bc88ff0ea5504626384c90de6128c9308770a81f1bcc250876d08360f72a06c7d12435502e3e890fea81318143b9540787ca449c2ac94059242500e44b845aa3bb47741d954018f0a1d049c453ff85820eca9fec22d06d14fee2f382b30d594fe61ed91cca7ef179c91d53e98f8a43fa94cc6830e5217cc9f19118a4db1c049eb92990701422633f90888c2727b43094be99242247c8e588c50b5e1d4c0df926c97bf1bd418d4bd9a7d224824e1c3190991184e32e93f50a7615042a1878d0e0a1c1c3878bd917ca2f7c1ed86770b8e010c0e889c317d2149426384c9094604ec89c8612a7eb19743c853f3917e239a9a4d349123d4fc62f993ef8b5e4fac3a953ed8be616b29f5c8bf11fd184e33b84532132040c30a861301294fa646b86aca1c71cec1ad90e2a7cf41a43d553e587b6133a962c67925894b6e3c392daa7c74484355531b8c320a4c04a41c586060712868c3fb07ee434498d475d8ed61d7419685de824704940918702a7c3029407b90b101964d9c06f93df885e1a9c9d853dd82ca04f439290e521c21c0a9edc6a105514e0e0b59382a7b3043409a52cb8c3e4b2c31253d785f6090c1c053d585464ec29e9c5cb03cd4f4633c85c0a79f20ec0f2828301bd4f362da844907b94f2e0cf80c28d6b1aec35a8656a793067c09953c7821e064c09953c58e46171a9e1c88f103d3c4e027804b1e254f0634e87c2a7274e4c41847fd879a221c3fe53bf89b22e1a985c08f26154ef60a0801303c94eee16e822104461dd29dcc7410f7d4ede20a83fca76b1b9437984caa7671d048a553b18cfe4b829d7c44709954eb643983b4a6ab19749aa53ab880e1faa9d4c65d274f1c3c3c653a585da4d429d1c7450d4207e42ef53a187721ab446b8876a73f19f438f87a0a73b11142278656a73701540b281ef01290d16104803b009605548b9433d868a1bd419e539989b6050a9cbc4ab09761c0a9cac46901c54e4e41d81e6824f049c38153918a2e4a0a9c7c69f0e8a177a9c6c10d02654e2e099931d0fe94e261768702a70f0c3c09e538588d20ff29c1c4ed02994e0619883250e054dfe19a8702a6fb043c0cc8132a6f7119427c83f6a6f3029c06553778166062a9bac83b1061204641b8810a6e7026406c80bd100329ac400537182624c740a1536f85f200ca9b6c09901b52096088818102862064412536b903a4da642181eaa6cf029407b80e08f5b41a484f87aca6cb21d4439886720d21eb29b1c6ff0de20d0a9b0c78126be237443589210f594d7e36b86df26bb44649add07f06d14d66054810301954d5e10d81dea6ab44943c95353886a4c6a9a8c73b067d4d3e0a9933b0222200c40c8142a69b06d40e481e90b4a17243105177808a45da9a5d17300ea206c4478143002a0f9a9a4c8c50ea54d1e2aa92a0a68b189c88c53439bba16b29a0c6db06d14cfe0888140a67b05bc1898362a677027406c53398e8a179299bc691045e280a99ac1b503d118063f488bb0c014cce2af8871103d4cc63979151225a23e286bc40f21ad4cbe932932d918a247a995c1b503894ca613381dca45b05fc916532784724c9498050958f0e0bd484a53258dda0e02984c2f526114c8e887878ea64303fc068531f82624c764058816a6371a7c32b5319814e062a98bc0ad03154c5607b80d0a6270bd41a05311841645ca987c7070f1d4bde17a83a325ee4be2986c7f9101d4c2e04482dca6130e84983c23f07054c0e8b99302a60b227c2885303914a1442980c67d07121e7297fc1f9068d4bf63338790a5f704840a65093a12607ec014818aa4ab0d6c92a52f98e820e8c3de52f78c9a0e0a972c7250e764b9297ac72925a94bce3928702a5e31a7c3a183f50bb94bbe0e187110b5d4bb634887b0a4ab0bb492a52eb8e3e1e72481c7410d4a240a974c72b11e94b9e17b81faa5cb0d6c3b852e3846a0ab2970c2350cad4b7e0e18304a587199c9614bcd8cc619a45e651d58e6a475296ec6a5074a1f0a96dc2ef2442439a96cc4290d26117a96bc4350cad4b563c9910f0f5d4b4e9108380a5a31c8c84c52cf8e6a1efa966c6690f254b2e39b85e4a5931a445fa52c78e1e1e4a917c667245d41d683a912aa58b07642e052c38cd22f0a882c69322094b062f385dea1131c8484452bf8e1e1e3a95ec7f112154aee2f385c0a573132c264872107b94ade24f84caa56b0f4c26352b385de0c72958c37503192436887890ca55f163c2c48fa8a55b0764955c6790b8d4aa61c387a0a54f1a9c32b52a5918a21a2951c2ef0e054a86394870725194a7e331870d0f254a7611c90e6a537090c94cc24505b54a5e05490b0a52b073413c52398c0a48e2949c73d0d3a1eea948c17907054a3e334878ca51b41d4298862b0c621e4c88787aaa51741a429886310f554a262848750a50f443c3c6528581fa0ab2941c3bf07ed4a063c6918906d549fe34e873d0bca177493ec2190c4949ee24f84c6a4f30f742635277a1d20c2c09e52758242))) (q (q (ReplayFast.packedGroup 6 0x33d40aa804b00820844864811b295e01ec0b89129192a351c0568037081a1d3c28a8cb9114a03ac8b943458716017c554821102be52ac3cc87cf0fa22ab455794b1076206b4a5991b7068a00dc0d18d011bbe012c20687ec868b52cc02f8ca71922326c2068265192e0d146e554b384d652bc68954b1a94e1d3ca5785891a4152be864807b14ad2abe0cb8195195209ac9624aada946520a555c19515592aa6a568df7295a35440af838b0cfa1e643e887c515520104a3b8aab155e09ac9824aaf8ca2092413d8aaf195d017e0b2805e955f03c40208aad1a56432408d807b261644a41418097015a02ec66587f30ffe035a556c0f1013602ec0c2c185035d2aae2ce85a321da077c047805f26c52aa66f68d510b3a168c67681a1155252140ef821b26092aa62ce859f155a2aac5548aaf07620eb434091510cb62f62a56c59d0b3e52ac3e787d10c3552ae33e90fea95316742cf82250c4202441b14e8b8b3a168c745548d8dd219f4a46879aa94f06a48db94a70346329c3a78c9ca94f366c3a78ddea94b1bf437484c6a9470d34a4054a182a6050aa4fc04f009633f2a4ec0270279526e0b494998de21bf42cf85a10a06140423283f8a92f37dc6f2874f1b4552562ce859f29272bc42f58aeaa92316742d1821f03bd523e2359366a173126429949398102022c0818109217124de49b8939012924d6499893501295236323859d0b421b2c6fb82651aca169c6e7948b888e522620b83dca90f0b4411286ca90671bc437f883294af010452b54859ac633b41818da0a90716742cf8af795da2bdc2f48af287a301d444383d0a90316742cf8aad155617a4554547d923a219c1b5547b8b3a167c03f807d0c3d51de6f68d51032e068453c8d2b19da01ec86454758c3e106c2635397a72e32a40cf8ce8a72f06840d18c8ea60b36841d88d8ea58b35246cd83b11b1146de8db8d491952067c0ca8ce928ce348a8dbd1b7192a065c0d08c9328ce323a8dbc1a3033a0694686946719a943ce0cb81a11a4213dc6734a799bda065c53c4e9982ee02541108e93843a09ea747c3270edd3a3637886e9083e46da745c21d03bd3a1e69c8d31060633526c9cd531b460ec46c94e7d9bae378426d8d029ce70b2c36542e7825e0b9c1834ccf8dfa1ba42654a799a5637b40d081a319da32bc52bc11b014e44a24f4c59d0b3e2786048808f0c3d273e045810501fe42e23aec0a50195176e38d87a08bb31a0c39491188a531c8c96244fb86c61d24982814280bb012c02e8e72861743cc287405d809e01347478e7f0616175c2ec85db09f601743b6875d0edd01766668ccf009a39fc0278e8f0616176c27d85d700ba14a44e78e93066a07c49cb90990b8a19e4a3949cf809a39fc1968e8706160cdc7459199139d14a602e804d1cfe0cb47438ccd199e013c747830b0bb613ec09185d71d3243b473e85291d261d3c4f49475060604f47364529809a39fc02e90ed1cfa3334667804f1d1e0c2c2ed84fb0bae3a6419a8703272e12b429444fb809e3a3c0268e7f0616175c74c85db00ba333c66686ed0e420cb48768e871cfa13ec7499397097e14a6746947d1cd90c2e02e804d1cfe013c7478053199e333419d8335065a3a1c18584ed09ea47ec749872121da295c73e84fb1d310c2e743804d1cfe013c74790d71d1a14a438b872121da39f452b8e9909f6169c74989e1097e0c2a52bc21914f114a60278e8f21ae3a1c0268e7f199e488c0498413082a14a47498a5721da51cc9bfc6792131295e74c8e8d1cfa171452b4a79882a188227dc7210e2e295c3a78e8d13d21314185c3031cd9017e08c813c80bb013473f804f1d1e333c666872526fe1c940268e7f009e3a3c6678ccd00ba017c0b4816b28ee3a1c74985d70e9e3a6202fc725009a39fc6678ccd066e0cec19690f10299017602f805d0e4a013473f804f1d1e014c667833706760cd4745922303f2466427d405f80ba1c9417f804d1cfe013c747800b00b6333c6668749061639b409a8813115251ec0278e8f00b6017c26984ed0a223a4a185c72528f61c9427a830b23f501760268e7f14f2013c74784151d32104c74982ff00b6017c02e874f06aa218c454851494af1d3c2d38a56a8ff220c452547d8606169c4f0547b80a60cec19a832d0ede175c9114a79865a3a1a4e7c04d1cfe013c74785d703f23a643a784fb94f20e744e744f589ea13ec381537f89ea13ec9bf54799056202c098547781220fec1e2833b26fd51d60b281691cda0c0c7435473836e076aa38c71d243551be08090b0a8db0bd43a28340a8d70bec121837aa8d3171c10f9098a8cf05c486453ed8e124fb23acc7590ec21c0aa14c4990a714f9e9f388fc9d6f246475b8215285151962cf874325e51146266845109954bae337838725d54bce24f92f2a8c71cec1a054618cde1c743ce545f8e3a1e6a4a2c5971289517634b92f8a8b7059c0a65459a1f614daa2bc79321f6466aa2ad28f224644c2a29c79328a349a43a851578d4615948ab51bf8d461f248df544f8e824232a26c5cd0ea20f7c28484fc9137226c485544b9226235c355544987ea1d0c27e51ff8e6247faa23c73b211951162f386aaa8874a1c3d554418fbe1e32a1fc5f30ea150f633d854f20cd50ee38b9439893e4252866c59f219942363c3908ca86f247c4628750a86b) (ReplayFast.packedGroup 6 0xd54a60814082530fdca7d83fa824f04a4093554981325522aa5c61b210f19dc843475f85161d7aaa4c0eb0179551e0da81e4aa8b4e74065554381da54aaaa0c185017954fe3a78514aa7b104423483f6aa77112c06554a78206529aa9cc46b01fa03823afc5cb03d51d5e3af87570245123e24783dc850311a4070427784ee191414055378e8a1882a9ac5bb0c4151fea3f850ea8f351e40d75533882211941fb553182ee543aa97c0ff019554b604d80bcaa3b0564a8e552b82a626fc0a15529844a0252a60c861103930260a894c11811549e04c80eb01b15496308866d0d95548e091814caa4305dc865433386660ce438148538f8e214aa8fc41307ed547608690eaaa37029407b80ca865704640a6432386560c8c381551982364c62a8bc21f21895436535887f2a19545625684bf2701544e296819d151d54464ca89930129543e1128362aa1b10fc0d183cd002202f2836c0a720d9542e02793aaaa13006c0118094aa0f006401080948ffb0054006843f0ffa02f2a82c43f0179540e00680bcaa03013c1de9270a9ff187411a930aa9fb089431054fb8d3e177aa7cc31324c14f1e0ac93c6a9ef04a40c854f5862613da055c0a90156195aa79c4eb29d153c62dd83dca8e7084ca3954af807252baa77c3bd0b960fa2a76c54b29d71c743cf54e982d64beaa73ca8b151e155c54d54e581ee42c2a71c03f01fe0252a70c46308da195aa6fc6a30f8553761cc88faa9b71c1c3c65227873608b43d645678ace489a9cfc38b273d11c623884750cad0a46148829b0cad536608783030261096612680be84a309443168258a9af06846e8c1af1ba2143a2dcc5b921d953560b584eb0299534e02684070b961fa4a68c84303d14c4601d81570096103498854cf82a604444df8140a38f057409991c70a1d13ce27981250299533601580e288e711cc1fb54cb83f600a406f54c983fe06d40e454c7844a08742e054c5893e146c38b84cca9870544086819b2715530698e8132800f22048b9800707cd43ae0d08761835e43ac0994317862e1d841b150a182124282a5fc29503f600a407154bd807a10248b954bb813a035a900d2011c0952e613c827f0202032a9e5c0f1279552de0569128a69f03b49a754b58ca209fc607827ca9670d6c74554a38dfa1ba41e584cc987b0544604c10d0281301e2f48c3c980b16742cf8c05181217b460351e5a94647946b154b18d8a186aa57d173101e04caa56c0f7014a037a9abc043007e09fa607c59d0b464d5a557caaf181d529e22680caa947082c1028d56a92b03ec14c82dca91b32840cf8ce0a907008403c80caa8ef0c5474543458cfa0d14374941ea65f1bf437484cca53301340248cbca36f029407150f3a1e6363c1008d7aa1e7083c1028d68868b0d142c494aa99cf45cc41781ae999f206c0a143458cfa0d1487f4ab395d237da4e7c08b01120d8a1a2c9cf068a0e241c586f10dfa167c2d087990f9e1f44a548ab318ba0fec1fc8561199e140262ec09101260d8a559c38b068a273c3cc87cf0fa252a43e283890de21bf4559855118ba140c667c13f00be06348db8c5f99aa34346a48d5103362ba262ed4a919ce1bf43748ccf1aa2351462f8d330b96317426d940b19e9317e37e86e918bd333ea548ce7069216742cf91b728ee136c6678adb15ae2b5456f872b265e4612667d4a919ce46dc26d8ccf025a4cf427b90f3042e4a6462e85cb1aed51de6ea8dd915d251dc0d084f719c946dea5486fd0dd246dc5748d072817017c26551b7a36e13dc9cb803f014e502c02981212251502e66881a11a0146de8db8d231a02064c02f8ce8a36f06840cb8cd300be33ca559c38b068a273c3cc87cf0fa252a467387c507121bc437e84fd156606348db94771a4e135ca054d279bd2065c69354779baa065c68f540ba816065c94c8d1ea81737b462e8b870bda2e1294cc405009e058474581a30342065c64990f319a6343ca59803b041603d418551b79a9235146a68d0d09ae14b45bf4c5f842e4cf42654c5d8b3a167c62e8c610be6317a879d477008233b2559c59d15d237cc6ec84d715b62b545598adf15b20e6c6e5c65b25312ba62ce859f15d1339e2ce859f1a8e377c6f190f315d1309e0a9815919fe017c67349cf868a0e2c33e8173139e06c2576c15706150d16374867d068a2bb42c685810f3530962c785850f352bb633e8aed21fd307e0b381b0939f02044e74aed868a0e2c37e86e90cfa1e645764c138a5a3402576c4c7008a273c37e86e909962aa60b681b0913f050c44f850e868b19f4a0583451a720e2c6d1859d0b3e1e643e78d9b0c3636845548ae9a9065254556c5ed0be62ba2554c1a30342065c64e8cdd295e34521a2c38b0cfa52b4554834518262ab457694a329561e64a53826b184e0ec466d4aed8dd21f443cd857f292d2ab66098345295a1bc4323859d0dd219f455687d10d9652343b78cef04d6307c5764aad98260d1455494ad07160ec461287990f9e2ab49cb826b19b6309e0d092c4984b1bc4374876f19de364c556826b183f067c6584c13868a2aa41c5859d0b3e354c66a87990f9e1f446a48aad034a32541388e87184a303c6048aaf8bd2304a1a2caa907120e2c1a28d530f9e1f445578c1f184b1d3c2c48d46983f3434556859d0b3e2e4c0bf8c25183e17a46134aaf80be)) (q (ReplayFast.packedGroup 6 0x88416a5639834a3e42b1bcbad057a2cc2b1ac23905de0e141c0529d870a4a72b19c4290a7158c634286aeac5f17b43564c858d46456263acc8518ea17ac63e562d8be631fab15c3a307064c1e3269158874b0e9498356299e823e1c0ca8e50ac4f4c2cb0253f18cb64fc2b12c4270a6d588e05580caa97352e4053827eac43196c2f993ed27e61ab2b0fc10101a1580e83d82d6aabf41ec5e951f7aabe0e025fdcbfb2c0606848fb561d8d0e1ab2b0dc6052c331cdc2ef507b874241ea89bc02b226d585e2118656ac2b023404881b0a3ef580c0cd8f1c9c5b2ecc1a68b489c0f47dc71681a10346381ab01ce9d032e3aa25fdcf791d86064c79c4bd397f6580c5e9561380ae0fcc0195611842e07eab07c1032ab5583686a82a9056257be10d95eeac17196c2f4942f27e64bbab04c16b0299581e30e9605820a06c29edc1f927b54bfe11182de97f70b0415a8bfaa0371d1497f5017a0363c1c26f901698d717b46394c6382120b7a62bcc6b18ae154c6315603857a2eeaa0bc0b9282d58061549183056157fe17d95bd0705170631185c0abfb51a43119098abf757b4049841b03b61702afcd0830c9a418a7d2c72b0d0217b42e78fa50ea557de2f39130abeb198412a55f38cf209942e085c70836462aaf8d4230ea157be07d82deabdb171ca3481da8c77109c31d88dd10de22c48485273a3fe12642aa9273123957ae05380ceabd317cc32d88d70d65579e11284150c492f7e3728bdea52b08dc94a55e585da0734aea55e383f257041a3833f005e57860b4814cabbf07e43a293a3067e179c1a48752a7f71a8415493fb0bbd57762f386acabb708fc87355d9857a2f6291fc563247d575e2f99558abab08f40f981bcaba727b4485909f20d21c34331928106da1b6c3199118aba3198c38685aeab9f199415a82552b9b06541db55598d0e5562856c48d2159572e9a485d897b31a0c32d85d90be62f62ae4c2b50456482aae3c6a1274607e42f39186ab67242c31995b2ab8b08e484155c3846a19cc32b55c1a0ca4e8cadfc41507ed45fe15e917eab7b00a4016818a90f31a4415e88790f61505e15b822b282e0952a12d4250d5938e605c8e38ab774cb42ec55b984560adc84295aba416568e4278916a50f4a1c88c51a78922469aac6d3a7231223ea9fec2e327f94d360ff934ca637185c98d53538b3e4d4a969c78725a5001e2028006879b10241e6476182b21d82a6bc16129ad54062019500a9830554a6054d3840a534a875c15921d5503e255940ea7df1c449f752218f0e4882911c05724455606206958caae703acac0556f8cba55caaacc65d2add550e0889542aa570444a95475f840a1d7aa86c7292ab1501e078950ca7bb04649ee53918d1e501a9afc417272118be317935ea73701049cd5077842641daad0c1572b4556262069588ab0b056cac24025882e00928d9c053236553660ad94d884b303cc12c54ef881653ba9ccc15727310c5e0b78316984f05846134aab82a62aaaa5fc0fb297d521e3399486a79305649e4537381d64dca9e9c20527a5071610481c4a55f15e495752658e5649928eac7c923a9565608095aa898b087c262559188d648a2abec4152b2955b610f9590a79b107c9e65561883e55f2a78c3872ac10cae0b2832aa9cb106ca78532b83fe4caa49cc63f12714fb632d93eca96b18fca5a53a586b64e924a2c68b12894dee208937aa64f0e24993536d81d64db2994c21b26514b0e32e92c2a4731c5491c4bcd8cba2f32483c72f120d1fd60a887f491f31cbc47c48f7842a23da470c04111c1230e11088c281ef03dcad0541d8f9e55b29e0c7d128394ab605294e480bb012402e51b781ee46da941c73d27811c8e39192aca42f103c94146538822485a320c6410ca543be20790eea1ab010c86a55b7857a4772adac2bd23fa4ea2178c2f305e147761cc91dd29b955e639a9578ab67427c1b455b18aae14d2a1ac39b02fe50d41b655af8c4e18b49ae51a9844246a2ad6c3dd00560332ad5c21b04ce0b7aad4c10301a1569e39085c4ab4b21fc4695535882211941fe44c5883654d2259c4b3098a1c0aad1c4db0222050aad0c0a526ce1a9c06f534b8e86178a003c04f09b64d2c0038003199d567e049808d05b9567602581570fd54b460ed92d103b9566e10285a72b3306d40e355978e2a1702912c24105464892acac5d707f1564e07e846b249156462dd81deab1f043c0ae819b02655636108958b82c61faaac4c1632a7d561e080955aab0b0c0c09b5583820611349bc5581887e4dca781c3b11e05009602281030896025401283dcaa9b040caa650a184464282abfc0b50166195aabec6c7231554ee081953a85e30bc4019557b8d3210bc3388656a8ff199c213853d088546ce0b391b2879b51fc1e655798f8e45b2951c787254555de1a689ed24d24992abac425088555ce160928f2ae3448c357556f857a1ab2ab6c713243555ae37586f30ee155a62d0859f0dfa1bc427e956788220fe2ab2cb8b16fa154c5cb42af8992131c39290c8854f0abc32682a6851f1a1c14746d58dae1b5431d55638c0a4e8a2edc6750bb55586873871f2abf19143d0555d81f24922aadc0a7216155663839442aaaf1a542ee555583863eea604c10d1811554e0a8938caaa313e40a6554f8e2e048aaa6c44b019953ee9b4888ca983) (q (ReplayFast.packedGroup 6 0x1322a94c41f2a515d8629f9272aebf0d343858752aebb1a3c939575b8d0649cabacc2c12c615d5e398916e90f30e7443c57558e761dcaba9c5412e695d462aa9230ae9f1f4c906574d8e521eaa0c7c49f031d06260148188a77b4cb48ff4819903220fc9de574b8132035aba4c26b2b0d5d1e1329472ae8b1c4c3cd57438832011402880fb23515d061c49728ae7f05b48645013875e404ab9ec0cf01a257acb0f9321004e022409e8bfa9d5738a40d28eaaae77033caf5824507015ce6013808902795cde488878ca54f08fc95357358932154c8cd4dddaba2377494f547f881251fa4e1d08707b6270a001d70f00060c2ab99c55324615cc626484a107b95cbe08694aeae5b109c46e539383fe4e4ab6cc59d2db159c63bf9670a2cb1e1c8b25639833e58e21eac67707a957fe12195feabb30e74aec56f98ac25be22e9c72f0ba54b863c192e0a5df199497751d58e2e475227dc15709f52fa63848be8ae57022c31257298cfa419ab5bc60324754fae9f59264a2d3158c8b4524b8e7a5ada31bc8af116a23d4437863706dd1c7e38f924aae430244b9057278cea5abab92c6030b855c8e2f6944aae43022424a571f8d021aaab8dc7cb2e355c765d385ed17595c6e2b19418a6e304349b85719845e0da2b18c65f2c615c5e206830aae2b0efc1ee537f8e424dfa739c6730d3639cab89c6830d555c469788b809577199c3318abaa68b23fc47e87df20d24d12944c72124760f6c2f39289098d4b5e34c92d6ae1f055c44f57078e4a131c26583d92e0d16ce1e585b2ae1b1e04348822f11b95c2e38f879eadd35ba443453eda7da50fc1e58509098d50fe384943eae13231437156ef8f065bbab2ad655038d5c1e09d8094a5c71a9c9715705846a1a6c16582a88f6721bc492886d0fc212642aa87b32e0718c429c57018a021d0c87756ffa1de1332b7ec23507195bee2f68944a72706d49c981c8adf3127c28b9448adef05fcb12c53f2c4930063478c0084d31d0c35085de84b7096c1348656adeb1a0c3478b76ade72d349788b54ade356bc94356ef8d4e4b82b76c6950e86180c2ee56eb86d246243c953f38be64fcab74c8590609584eb0985e4adcf19743c956e58442436ab71c17f0a6506260168188adc348f4b6fd10f224d4fee11e93faadbb17b42e656db8e5245ba478c8f1213b42748ff52db8e3e0e1c96d56d98b3e186c6fb552f814e54ba9aec39f0d2208bc9ae43018bd6499418085aeadaf034c1585657acae59eaafac4292be95b563a0902289c3138448f50998cda4262b69c6692a194d169a28792a84f41a484f9426ada317ac48355fb8ce609f22e9c6890ba5396e11686691cb548ae915878ea57b0b8c95e93a68b83076cafd85c0a97f0854a5f536f842a0b6217bc2f726dd5b3e1a687291acd5b3639496c8ad97010c0208320ad930e74b63462f8efa18ba88bc661222d5b1e3489118a02b1d1480a56c58d06197494356c38f323b0a371c8692d8518be31786e311ea21bcb61c91f284d18be31b862ead831ca4991c691073a4c8c88c51658d364592ae1c69b2b85129628084ff094a0fe2b38c597085259c2b5fc7850d4a4592b5ecfb11dbe067c73355b5869a56d2b4cd69907055aee1c495c4a63f04340a8931ead7317ac5d1485b869a216ab5bc69d0bb94b8633e834525c15ad615e961cabe31a042f6872b2be15ace38d86750b8d5ac615e96b0ab6f0d34adb56b18d0e1abab57c0450086171ab56c73f09f95aae2a89644ad531d3c7ca5479832651e2b53c39916655a960db827aa7e319a494782b504564fc448956a38b2e1a2c21488dcad43180c9d152e98b2e4ba2b4fc16922f55a7611582b52c7d5a5e84f9696ad371034981569984720e52b4bc6370dbe0da2b4ac5e70e314fee0fa93fa8e331cec38c835b0ee50dfe1c1837f05de0e52b49cfeb1fb15a468e29548ad1f0664717568d979e17a45e8568b8dda1bd43b95689907e07a28a2c6670d264512afac69311b9573611682c111da5734afa568780aa015c2f2484183ca210440d562f8d0258bab42c09303f559d639f856325b92f9e58a82b516592f265e482b517cd3faeb3a8feaad0706dc0fd53ff8d0217b439585cea2bb4a3c8ae93fead0319e42e1567f9bf206baaa0c09b01e20654aa0567d87560ec47cc531fa63e0502a3cc10f02b251e2b3dc5ed0e561d4ab3cc6770b8558ae17a962aabf30e8cafc40179086005aaeac2f72ba959de0bf9672aceb0eb47bc5673873208bc1b656718d1623621eac03107aa57b2af8d5f12261178e3a285e2acdf14dcb36c63906d959ae34286aaacd31cb43a95201832a4802b33c74503f20d0a464c5f3119159969d195e720c9598e048808f0c49232633085af119222f442788e904a618cc35653f1909a095242dc661038617cc9f885af0db6216ab30cfe32c3e3952b2fc5f30d554fce9f693f30d55597611688ed058221ac84f884d10e657d40d183b6acb705fc5cb5659a1ee235c14686ad2583078c96051878d0217cc32d92651f4a24140f188d7230d595e0f18349067d595641b8016aca7179c29456518d3a1cf42ef564f8e7a59362b294deac97190c32a827eac9308f40fa81bcac8f010c01f8276ac8b1a941d39062ac872d6c1cc8b30ac83273c863563f817219ac12a42d5811e022416a563d9da639540cf8f90ac77) (ReplayFast.packedGroup 6 0x1ab447484c7117a442c1e585ad0b621b3438882090b9e0d5442f932a90c71a046c0859f0b3a186c3b28d870bce197435688e911ce442c3ef97ab0d9a173420281630b3e167430d87650e921bf437493a90a2a229c430835503fa51d242ec59f0b3a070420f91b883832ebc37886e903821dbc3d0d6d90ba3167cbfb41c1975e5f7cbfc859f2ffa1e84bf881c11b1e0b0458d41c1975e5fe42a582b3175e5f7cbfc97fd0b121e8437e859f0dd207045e889fb17a90706bfe97df05ae0a0c2cf8baf18be5fe42c487a12fe236846f181631ac608240e181c1181632041aa8681285e217443188e9107622a488581e50a2a10142e84c0b8b3e2ebcbfe97df2ff21e84bf882b31066302c5368af514f2163c6a84c0baffa2ebcbef97f90dd216243d086fd13f71a048ca96208f431bc437f859d0c7e167c3748bcf18f231cc63586811b4244c41a688e911ce23bc2a58c0b2216219c42487e30f420e1c9ff8aef1846078c4fd95ccad1b16742cf968caffb2ebc3e797f8aff74c146a857f9aff21bc42cf86e90ede37dcbfbcc6b2fe317cc2f48c8098d716742cf8c6b18f15f7e37886e92fe2167c1a287d52fbe37dabeec0ff1551317e2ce85a318be303c0ef81e10116023c1a297f70faa5f72bfcd7f70fa9507e37886ff05320a5419f4c5f8dd2317c31f8dc12fee507a62fcc5f2fe716742d182652fc7086c0ee4c5f8de21ba462f876f063216742cf85a32fe607741388d931bee33bc65897e3034a16146f757f38116023cbeec1b11b25317e18c97f30de21bfc2ce85a32fee1f541a2879903ba435410d833f011e022c2cf81b107520634bf58c5f255a4e5cbee9304afef1bc437497f0afeb0cdc15657f38de216742d186e92fe60e141c381dd0116023c10d81b11b265fc43ea57f39b821ba437897f10c7e1ba4a0fd41f0fa9114627b921108a2546abf8c5250ee55cde331870d2ba222f4b9b57ef8832132a9e4c00d279152de09094b6afdb332c6e3828b1af55fae323865103de0aaabf4c74707465f82becc59d2fb15f9e20f97acafcb127c28b92638e3a498abf1caff15de17ac57a57e18ac61efabefcbb3175e17b45d457dd95ea2bfc2f68afaafb71a6c9084e359db63cac0ce8e349db7065c0d18e249cdb3b6c76482891cd95f4ebe98eb503463842be9c1a12fa55f6624f8721212946b620e91acafaf197489f45d3a30a44b42e957d58e0e4c8abe9c1a51c695a6633494da9edf3ffc75cceb920790df6b4c837c9d730ebc7d84e3d808200fc0218eb91c7a067c7b757d1833e0ee2be7c2b50582272abe6c49f22b55f2e3e790fea68f12649a357c98cce1c1c2f6944b24795f1e30b86190129514e3839452af8b1a8c2178476a72310949c8574d8d1e5d32b43c69d0e7a5a1abe1cfb30b963e8abc8c65d0e0e5e44a6d43c38d4207e41e192e0aa2f010ca8b57c1826a004c0e4519184564642bdfc713288d141e02980570a0d5ef63a091c8885710ac29c4f1b89ae136c78d57bb8196034433980aaaf73055c41250df875e40a2230c41121be12542308656af6f19f43d056d783c65b5a479c8f3220d5e960b492fa8fcb53743f295c8839b0734bd257b5845a5ece1cf97b18d22280a992c67d071208e499287a0af5f14f491e5633893258cabc3d151225a241ab75c41107f55a5e171870f2dd5441e3999106acdb247cb6447b387361554398849902fe14e43d9966ca21b1e043c6891312165a5cbc348b38b2a198c45989ec8dbf44341b746298dba1b3c36b86df0c515eb62cf859d0c414d6e1cd8a0394065eb4369935aaf5b44643668a02af5719743c649238fc2248c45a886f2b7f0e6c9a043c38bca177c1e195be87af1c842ce87410f0a191411a824105b6500438195ed07ae0bdab74c2e311f61c3cb7442fb843e0772121c2fb04860e0aa1cc71d28715c0e834916109321554b8191fea20f1a2c88352bb8f2e4aec35657a989321554398928cab6310a4ad852c78a86199c96356f18dc21b6436895b3873656bead796f12b661e32bd3c7250086010418f57a583a25dce86a85e52ee6177abd1c2c116054b063a097a091c71a1c32e8793122643dc15b88e325824d52bd0c7cb22d942de11c8385216d5e7e2f58944af3b1b8429c542d8e5a0f94345942cacbf1a14b2f51058b2a4412a26c72b28995e6e7fa85a71f7d5e6693494daaf2f4e8c5aa55bb8e5256eabcac3df11f317ac47c579387364a1aaddd5bb287d50b62f5942caf231a0c39489131222242c46b88c520d21ab43a983ab0bb15e3e2c4858b1f694a2e8b0928aa20b1994882532d8e525b6c996943ea5db0e74976578d8e622b6abc5d10f0f615e262ab8b78a6831ec43d7863326815e1e11795f4a1531504854534d908620dc9a6485f906a217abc2c5e917495e0e1cd95d2af031a0c3d8428f856e0a3abbfc5e912895df6bb4923ca28b150c8a2559fab3e5dee0848494ae3f17a4b8f57798cb65da44f6577791ae5ac2bbad6732312536abb9c415043e1892bb8d5a32c7d5dbe3389164a8a71cac32e85ed28a55db632e93ff11361e4abb5c68f0aae1eaabaec4292eb94d2639493492db5549648988d72ab131de2f685e918ed483629287170ee116fe38a86970e6a16fa8cac3cb098d16fe33686112a4a48342df91950edd5da689196b0aecf0d341d957658cce150c3c857638896))))) (q (q (q (ReplayFast.packedGroup 6 0x167c0ee8249104e02345e894fd06b60e540838d3e97a3041c6a84827849258ec41383950622431c53ccc951a6a09346984827a18e34fa0eec1a70ca2167431f85a3104e2f4453c8e8b043a0774188827c97a305ccb024a798ca218fc13d8b1a904f069c2f786510b3a18fc2d18d511a7e08944138385295229e40ef827a94f3069c1af85ef1aa2070431f82d30d8a0a4c4ca97c6904f069c1a485ef0b3a167c1ca8bcf17a22f5c1ad86630e1a2f5439597990ea5146620d8c10834f17bc63981a72ff6364c36181c088ff1cacabb42cd843207ea125d2ef117a244484241a78bde070463c8bcd18d617bc0e081a704960e1402f82cd16910b468138cd4859b1b1ca42424b8382069c63582d0834f0e4c5e68c7318d620cc2f781c10de21bfc37481a7072a0c7c1258375067e08548a3424ba3be092c3638d5114f22a6a125c11904961524b0f424ba3be487c2409108834f4c245e681790382507c8f082cf059a31ac41985ef0dfe1ba41ca97a7063e04b4195939b0a3211fc54d8bb50dfa092c0d38b1a849714ec2a185412e0e30c20d3c59f0f4219a438687931226242c48a91cb104e57440d3824b17522df463dd671172d31e66de86c51b8131ce6398bcd02ce5812639c58f1066070437886ff020e31cc60f834298e718fc32386cb083e1bc42ce859f0dd231cc10c81750ee21882639c6470b3a18fc2cf86cb083e041c10c931b0c4131ae0df85ef0b3a2ed4b9b8ba09823108426649e98de21ba43b986c30ee117be0e086f10dd2179c2f789e90fa61dba605c44b07b929ee37e86e9099d29be2ce85a30086086c8d881dc94c3167c2d084ed07f5297e6ab85a71ae127a63d0859f175217ac5d942d18de21bfc16582d104d6451c4f4833e891f01142474a5b8dfa1ba429d84c6891f16742d08417091e423a2f7c5e70c7e070432385ef0d961bf42ce85a10dd2122c24885830b1249e22f7cc1114f617bc2cf8a6f1b82042411086fd0b3a168437497f3267a35942d38dcf008a105c1ee91a9275d17be0e085e714f6304411082b3181616742cf85a314b6297c6398c790bde17c43838a611bb6172c6be832d03f60a546848e73199a2f3c94789170fc60d246e0933d19de04340a88141103645cc07683b894c316745308a5d0212088437886ff0dee167c3748411235e46a4a4d922294f71b240e04a6f94de17ac53d4c1185660d2460581c10dfa18fc3748c2318220114020829318bf1da42664c238de21bfc2ce8a61237a0e5c60bd1fd13d930460e087d31821305694795a32b9130467468109211d302e2f381c10de2191c2ce863f0b3e1ba463d8a7f14fa320c2f58c8718161b2c8a6876f1d1a04246854c0b8382167463d859f190617ac3e98c86979b1bc437f859f0b460d0447b936293d3194431f827b05960ea22e8c6510c7e09ec16582d1228d13ee54f81c315dd114637e86e90b12131a1aac541172d07062ce859f03820d5430d89e924ce1dac112876706b6100420a841b0dfa1ba4266805f027a042c6f28ddb1a12136c27d4355838217445d7859f0f420d542f48ba886ab1ba437887a106aa1db43e7865b06b61bf42cf84511822320c38893a9127236f4489955923962fe42d683cb099a13dc98491b494db017c28044518d021ba437887a106aa1db43e7865b06b61bf422886ad11d222f449c8c170e2216b41e589fb8b06131a49cc8e70fbe23a445e86fd0dd21c3494f85ad0a764652228d4b30dd21bc43d083550eda1f3c1ad86510c7e0acc15e82c113f624e45df845117b527eea59835b0ca218fc5eb8bff08a309e4228827a92731a0432d8863a8964ea21aac76906aa37da228c6470dfa1ba41c8845126111e862ce8ba08ba307041a48baf0b3a167c2e887a10faa0d144318a5d14c231cc5e786810a96198416093a114f22bba431c8630e122ebc3d087d5068a17440e083490c8e194431f859f0a96419c49c917d1b1e0b045e98bd1230e0e841c649398c7e152c83386fd0dd20c4c2c484ca90c72ebc3d087d5068a17440e083490b3a18fc2cf8c7919022f5432d960b0d02152c83382c1182a363c1ab831315fe4e8416f8101272d217e0e18d6286ab1744a598d6506b6167c2f485a714de29b46088dcf03861064b468939211d07060e0835510bd21866b28da3060633ba42fc59f0b3a186c378920c86ab160c1aa485d8432451a1aac1c106aa167c2ce87cf0c3516c62ce859f011a022c30f4355838221742d88bb50b3e167430d87650dfa1ba4263859d179a168c17d859f0c361d943a485e710662ebc37886fd0dfe1684374804508360f74265861f03fa08641a1811922520d545e997eb01ba0cac2bc956886ab361c6c08d591ad2058c0da885f0a2a229c421886103ca0d54b5a91232751217e2cf84051b0a173e23c90ee8b63167c2ce81c10c361d9442e8833175e1bc437e86510dfe18fc2d185a10dd2217c2d885cf14fa0af44318bfe8b9f2ebc0e0885d10be16c42cf859d0382186c3b2885d10662ebc37886fd0ca21bfc31f85a30b421ba415e85cf14ba2fcc431c4cb098e106c30f821f04325fac13d8343014a046401945cf8cba179c37e86e90b9d217e2cf859d0c361d942f386fd0dd231cc641865b0b9f1c3426383cb0b5a22f448889ec8b6336042cf859d0c361d946c3816304921d242f386fd0dd21a044318c7b0cb6) (ReplayFast.packedGroup 6 0x308a620cc0b17fd30b6b8383d98dfa1ba41ec84cb02da542409e4c2b988230b42a08c2a988314fc2a18c54981716742d08417181502fe05f8c47188131460ba90b4989f37a46ea84df1a01311e37e86e9188e31362c584ca988f14645ff4c459cfa311426b84d919f931166e984df19fd310e0b392fa988302fc5ff8cd5127316742d084170a320f746a4844b127130c62b984ca9273069464a45b18eca186a05fcbff127212f4024859d0b3e168420b83dd0872112c61890ef188237846568d4d1bae00dc04c80eb02da10146dc90c929ea0c646cf8d6102c608243f580750fee22a412c80bf1b1a0924245858f0a2a16c492b4c418af615e46a94c318b3a168420b8c2388f20f7249ccbff098224e46a48c118b1e37ba49cc55117fe12f42ce859f0b42105c1ee8479091643bcab489391a8e351422c84d71882310c6228c470a82196c3408c4b27e6507462449398aa255a437886470b3a18fc2cf86e90b1e30943dd802518b615046088c51189e313432d86810bd224e43554c1188b2376a400c80101752ffe5ff85891b9d2ffea5285831b9d2ff602980570a052fe613d839497e704648944bdb94c2131a5ebc1a302a606ba413c051104d2f562cf85a12dd52f4610a8295228d2f3e04c80ba97830a649354bbf844a1dacbf34bbb809a08143f3431d8dfe1ba4bf9831d181d2c0613582d695eb080c0f24a7f8c8e1944bfa885c94b703b407a8cbe93f70864bf349ef8bd617a45d549d58d5a448cbd549b3811e06c242fc0f91551209e02085a30b4202b408d80328f43596c54d45b18b624bfa310ccf91a0e172c67e46178a4a485227dc4fb1a8917be22a90ee8ba3101c2028de28a3316742d0948a89f734cc2e58d50891312246fb44c59b9a169c6af44899afa172c6ed44518442318a168cdf71b9e169c6b241dd88420772167c2d1033e0654669427f8c8e18fc3658d93044a5f9a0eec2232f5907062ce85a32fc5069e1a691dc81271f443654025804a4f040e04025834e024c012859d04fe070453f81dd0b420b3c62e848b0b060f7422842cf807e0d5c1ac91a684ff13ec2f78df6804b024c53f81dd034e070431f802502062f42012c1a706b60d7c1ae81dd0bde070432386fd0b3a18fc374827f1b7a0b3c365802518bd09fe0d3835f06ba07742f781c11b7a53e4013827f0206542213fc08d0912032a049c1dd034e17bc0e0827f01260d6c27d8519082e107452d84c51bd914661ad835d02de070432386fd0b3a18fc37484c50a321b2c0128769098d146601f834905660404611908e89f7069c0e085ef03ba09fc049835b06ba05bc37e859d0dd21dac2628025098d13169308027294d024e2ce859f01260894a54862105a64cf418a808d0842146437e86510c7e1ba413c84c70a920342049c6470dfa18fc3748093098a0884365858913f5024e04984c5a67a36f2049c59d0b42024c262427f84fe105c13f81c10b3a1684262c48b07b90b4e2ce859f044a13ea167c10104d65d24167838e84ff09fc30b81dd034e0704169810104d65d24b1d930907250b4e32386fd0c7e1ba43658589099909fe0d3827f0ed64cba167d3092c7509fe0d382250ba107760d3859f03ba0b3c169835704fe0c543d084c50ba11e860d381dd059e0b4c13f83110c2f17bc6de45d18dfa16742cf86e91822188213fc1a703ba0b3c16983570bde09fc99e97e71b791466a588dc084ff09fc0ee82cf05a61bfc37491f289f7106c310427f834e077416782d306ae1bf4328859d0c7e167c374827f062614640e086510c7e09ec16581dd059e0b4c0d385d104920bfc2f78d631af6479499581b5106220ec0f284fb0652371c1cc8b5c89f71bc437f83a9068d0b4e0d385ef0ca218fc74594a923d20e3c6de42cf83ba069c2f781c10b3a18fca59835d06b60d7c16782d304920e3c6de8d5d0c2e2f448d781c313dd0b4e0ee81a706b618fc32894b3038217bc16791e9034e0d6c2f781c10c7e26cc1c78bd11b790b3e1a486510c7e209c167827b0f410b3e2ce8105059e0b4c1c78bbb179e2f5c5df8bc1073208bc33196972dd2328469f81a309f5209e12487a1871e36f43b38dc083bb070424987a1034e0d242f7859d0b3e0774124963b10be275415a882717e527562ce859f1b1e089420f8620904f19945ff8bf9104e2ff242fc1a7049258ec2f781c10b3a52cc1ad835f15ea274c4ea8bf317b65f1c42f4af5834e0d7c1ae85ef0382167415a8af51b1e185c8d74af5834e0d6c2f781c10c7e47bc15a89ef17a2363a0eec1a70382194431f81dd0086020c4d8827f04f60e148bd8aab8fa60a4a0eecb1b03ba069c1a485ef0ca2167431f859f15560d6c1c2827f037e0c54a468b0115de2bd457f93eb2ba12aae0d381dd0f422f5419485ef0382194431f8e8b296a09ec1ba8221155652a430b835f2a212aae6578d07155634aa5eac1a70bde070437886510dfe18fc8de8383253a49ac745827b0ba208841a38169012a45ec30b97ed16651e860d381c10ca218fc83d87a116360b2c1c28e8b04f51e86124907b034e0d242cf839506b61e843328bb517522ecc413d4db24d249920eec1a703821bc437f81dd07424c2483d91bd29ea209c86381a70bde070437e859d0c7e167c3748d51044a2f4428cc5190c412f461af87672635209e16780fd2fb507760d385ef0b3a)) (q (ReplayFast.packedGroup 6 0x378c55785d11aea1fe45dd4ad7817a552404d8cc7104e34823fccc270ff20c4c6d74aaf9882329c56a85d11bc6374c02780bf01e200dc2ce85a117fe105c1ee84390dfa1ba4265804500aa2b7466380fd104e2f446908d870136083c05e8aaf0fee017c56b970695bb03c401b859f0b4655243fb87f30ffe2b5c0fd82832e952b5e0fe82170ff2542a56ac59d0b422ffc20b83dd0872167c877851108aa4dcc6634acb8c8e19442cf85a3042e07ec865832702124a12564cac91a46064c6744ac9832e0684669448f80a62fca169c41b0b3a167c933848f05a529fe53f83b11b3129fe2cf90b31bc913ee0da968887b302fc076859f17fe105ca4c90d70ba229fca4f8c0b09f60f646578ca71922329464b84db04160c2a1eccbff181613ec05f80ed0b3a168420b83dd08720264aa487f70fe61fac3ff83d90506035a53cc59f17fe105ca4c90d70ba2527c37e86e90996302c05f947709f629e402880fd21b607f41108aaf156703d40788c9a955f29fc67345d18ba2374c2068dd894ff05840a98cfe94f313eca4f8ccb198e32ec6468cb7198a10340b0820b01e230b249cc04f009a35ca3fcc1610c2f057c6cc44fb807600dc64b43d983fa451c8f242fbacfe52ea0f0cd07080e33f206dc59f180a0f644f785f3181902fe06d80bf0b0e31cc37e86e90b1a132a061c1112e1d02fe06d80bf17fe1bf43748cb90186078428c8617099507862d0859d018613046a488271a1a12f46a3841b07ba10e42cf8c0b0d861444859885d192a187c6a28d391a6a0bec0ce81fd009e10140b18a7e8187014420b80fd01860784b728c0b192a14646a488271a1a067425e8d470b3e14440618bd109f6354437886e91a721dcc3a78af283c3078406186c91aa2146437e86ff0dd2335426589392e863a1c18f94808187105c07e8c0b0a32078469886fd0dd229e43fc8cd5099624e406147f99816325469a80f30ca218fc0f0827b14f235442cf85110b3a168420b83dd087214646a480fd1a62082c02284bd104e1fe46868d39033a026c0b780bd21961fdc69984fb107e06d40f38bc7050614b4ac88d4c83c3354402880450dfa16742d084170a3203f41ee81e1043a3a2c04a81772e0d07862cf85111a8a101c6058c95006e16742d18d39155e09240e081e121aa34d417f8d3301e634fc18c8cd51272056c09b880b17752abe69c82110b3e14446a28407009e16742d0841707ba10e46058c950ff212f466a831d1272056c69a8a7f81e6430a3fcc59d0b42105c1ee84391816325428c8d490dfa1ba46a384cb104e34340ce809b01821fdc8d1958881b702fc06d8d52818712f466a859d0b420f7421c8c95008a29fc40787f9106a030c06080f3001e34d40e297431a7129fe66a80510ca218fc2cf95532b0a33d469c8a6102d63a6486584fb15391d7e11290da8c2f302c20b885d05f6325469a80f30b3a16841ee8439097a2efc66a8d391272056c06187f7101a04dc17f94911d0d0bee2ce85a304920bec53c40db97fe1bf406d858b0dd214642658c0b199a209c6f78cb1033a34b2288c46921dd0f662cf8aaf1809036e5ff859d0b42105c1ee858b184648542458ab2817f2ffc05f80db07b22ffc28886fd0a321ba462645f182a24dc2288cbff1816167c22a90ef01a6011428880530232317c90f451197fe12f42cf845521de1bf437885030b3a168420b83dd0c8e18fc374857b188a163c612848b1822185c3dd80250d1e2b5456e8ad915b6198c9f943d98b3e115487786f10dfa16742d08d4508b2353420b851918160f7464a8439006e03acaa487f723462b2425e8d47080a0f6467a850309b656740ab8ad703fa14442f887492f5a35421ecc83f192a03ac01b804901a60f646a8885d14fe34d46998287040207943af81b51a7251dc6984ac98dfa1ba461840db817e2ffc06d8ac90b3a16846408d4495932ffc2ce859f0b42105c1ee8c8308f2163c2458c1115962b2430b89ef1bb1320e2ce85a11903105c1ee8c798b3e173a06dc0bf17fe036c37e86e90a323134639c16d18d7041c0d84c5f98861bc437e84bd0af613f262ac1512e5d201e4218806984716742d0841b07ba3046378859d0b3e1ba42c7848b0b16186c933877090bb16742cf8c108ebf1014ac540db8b3a167c2d084170a32302c1ee8c95087200dc04c80eb017a1fdc3f987ff01b60a0c3af885d1a660a1c69a8c118d8e46e23afc80d0092354420383d91a8e12f466a955319ea1d7c69c815b04221faa3afc32d1a660a2c1948d4287b3101c41f80490dfa1ba42849581099634e4a3b8d310416567467a8329065a350c3af8d32859f1bf42ce85a10dd25fbc1ee40bf97fe02fc1ec8c0b1a1a3254167819d098235221ecc0bf18822ffc28c84170b16167c61190ef0dfa012406980450dd2132c1ec807d03fa487c0858119182234846498d1f19e6101401b80eb188f055c616c4db06153046608819d1922329465384db080a5c3a608c0491baa32a46ef8d01006e03ac202815724a24e621ecc6fd0dd2132c2ce85a107ba041c616859f184643bc02291b307b202546238c11033a32841898832988f01246908c931a3e33cc202803701d6055c26d8d1906260c6468a8d0f04120c2a616c0450dfa16742d08091011e01ec0448175185a0f72611c64f0c8e034c611857b08ed308e2ce85a1081e) (q (ReplayFast.packedGroup 6 0x33b408487ed0872542c3fb83ad2a920c6c6718cb51782334a06dc0bf18822ffc0c284bd0012323c0788037083212d4167885d19da04243f68439008a5d0c8d48cb500a6011c02b954919a233943fb8153275500265ff8185083212d425e82cf1882217405f86ff0dd2002407880ed195e3234ba1831d063e327464b83030916149406d40098fda00243fb880d017e056409b82ff181e2ffc0c284bd0b12149c292917b10c107065ff8185096a12f463c82ce80132ffc0c284b5097a0b3c620859f11ee20cc00485cf1949002647b8833038202fc0ac85d117fe061420c84b5097a0b3c42e87ed087201144139549017a025c004800d295e54740f0805314c244a40908d1e83c3167c0f08511196d23de2e88bff030a106425a84bd059e310442e87ed087202fc0228caf104e55246958ccb00a252dca8e8d069067013c05f815900722ffc0c284b5097a0b3c62081090fda10e420c8045080e070462a87e7295e202c0068137017a0bfc6488c0f00a6325c8d49585193907065ff81851882042420c80450422082c10281c1193a548464c41c197fe061420c84b5097a0b3c42e87ed087202fcaa493cb049207048f28bd1197517465ff8185083212d425e82cf188221743f68439017e33a46548ded106605640788dd5009e101c2e89549017a4f2c664800d04922f44a5781c123c917465ff8185096a106425e8c4110ba37b44198dd5080e02fc65480f119d2056401c87ed0fee29ac406950b1776554c1088d010ba2366a419cbff030a12d46208ca9097a0b3c3f684390b3e43bc288845526e63322413c0f1278e4c3418d47f9821e1d823f9c10d0ec11fb65ff8185096a12f405f93970fda5d246708bff030a12d405f81a11b651fb65ff8185096a12f456480be8bdf16742d190f3265247922e8c32d23ca5fcc6b7451981f62f021ecd3c901790c6e0ca952c85a724e4196949e830b2ffc28c81850dfa1ba426580bf05a600dc07881a3032a377c6918db302c2209ca7a8cc91b36012418d8ded081a1d3c10887ec863702fc0c281a30dfa1ba45ff8417099606546918db329ea06a442e92c485a7061437e86e917fe105c265859d0b420f7462080bf194e32a40b081971926328441394f5191a327402480ed05a621741d88c9a85a7327465386f10b3a167c3748caf0ee610343a782110fda122c53289ef14a5061637e86e917fe105c265859d0b420f7462080bf008a1bc437f859f0b46061416983d9091a17bc55080f10636174447b821521b602540b283408ba327ec6c7431b97fe011420b859d0b420f740c2894707b202fc3fc81611882167c2f78aa1006e1744288894b12860c6c8e245d1817e31042ce85a117fe105c1ee87f9030a01141ec85ef154200dc4a381610ba224e43f987eb0fee250a1ecc1850dfa1ba42658053106629e4a3b83d89287061405f87f902c216742d08bff082e0f7421c8c41008a167c2f78aa1128602f486b80972932052c89449478dfa1ba4265859d0b4607f48f290f328ee077c5e6805302125c1a4a1c037017a55240078ccb197a534c66247f3830a02fc3fc81610b3a16845ff841707ba10e437e86e90996310402285a300a203f42f78aa101e2250c0fe91e52e0e077a2f7c6f10dd2251a169c185017e1fe40b0859d0b422ffc20b83dd08721bf437484cb18820114378859f01ea17bc169805101fa14442e887f31272250c5508947a11e1dca4a1c827006e1fac3ee87f7017a025c007809b279e34423f9c1850b3e2ffc16985110ba21bf437484170996209c2f780bf01ea1fe40b0859d0b420f7421c8c41008a27a455087f3009e250c4a3894f0bd637623f9c0370b3a430c3f58249049a1fdc86a952d1a1d0b4e37e86e917fe105c26581850bde02fc07a87f902c216742d083dd0872310402282d3129627a4550831b0fe52a8665789fb89162ba24f4c6f10dd21dcc1af8aca929716742d0841707ba167c02780491286251c6628ccb0bd243bc23d894a8637103418d8cca8fe700dc2ce87eb21861fdc124824d2a92435465d45ef841e081c1068d6328ee368218dc59d0b422ffc20b83dd0872167c2e890ef08aa4dca169c0bf01ea0acc0c287f902c216742d08bff082e0f7421c8c4121e64a641698037063635ec65e840d2d210c6e05f8c410b3a16845ff841707ba1fe40c282d3006e4a6415990f301ea058421c831b199610345dd90c30fba29ac15a883b017a003c0f2431b806e167caa482870fee1fcc3f587ff0ba217bc9b642d38ca2191c15982ab0b3a167c6578c8d19320a1c5508aa30bd2122c5524185817e1fe45ff84171882191c328885d156627a416982ab030a32646468ad5193506165ff841710ba02fc0b0859d0b420f7421c89fb197e0614aa442d393d2105c42e86fd0dd2132c2ce85a107ba011437886510dfe18fc2cf805101fa144441382d30686017c195970709fa087cac8827b06364c241c985790f3527a602a89e893f702fc2ce85a117fe105c1ee8aaf13f60b4c1d88d6a955f19443238bff082e21741558aaf15ab0a1c5414aaf8b3a16845ff841707ba02fc4fd82d3076233024fdc48b28f51fe64fd87f894ff08948bb49fb97fe105c42e8d8714fe02fa4f4c4170b3a167c4fd821905a627a430f47f98dfa1ba45ff8417099616742d083dd0872310465380bf01e22b5c5358ad5006e) (ReplayFast.packedGroup 6 0x25cc2aa897687b354440f7c9750aaa25c2023c04d00923c4c77c8e7108e2011c2628e1507b21374338867721aa07bc77b8f190a223bfc12689a70b4e1124788451181f64dba26ec04d1df20f6423884dd0cda435477b84c51c2a3c4c20886c10d765c5477f8f191e2209342d389a689bb01247388f13083303f420c43d99e26104423886730cfe01247388f1301fa0f62262c047009239c47898469236d07be10c84150bae187a023c04d1df207bc0fc9645009239c41508f0f052a3bfc7898047075e0eac7798f0901f205cc262841101291316026804f125a174c4944475881e5c52238c0491ce211c407c8ef301f63bfc0268ef908ea0c9c1d88f0888eb0124738847101f23bcc07d8eff075e3c3a238c0491ce2013477c8f131a0a340c23884c508ea42ea262c0e3005600a405780b121b25a141fc4471809239c40268ef91e263414681829d244a11c4070448f852a0b7220cc41107b311a424a434581fa104423494cd07f107160e2881129b10c76045808f293a42c218dd14b25260ff2169c7830f0e0e42167c4ad097e1c0a0e5c6830cc654320a3c009079629ea069c0090796529205fc4d90185028ea5180088143161400483cb0dfa1ba42c584c6800300040788ca1000203c405f80ed191a2f4464c8185195e028465285cb001216742cf97f3192e169c5cc40018b4602fc2ce932901da002437886e9030a00046658cbb0b4e034c0518cc7028e072c196877319821d3c5ce41cb998e331437886fd0b3a32dc28184db1701051e07680010146034c6628009017e061466585a30b3a4ca465d85a700da01ac07486f10b3e1ba465e85cb028e072c63785ff0eda234c36490af08a20924acd41cb8442191c3288749199a1b2422882dd068a0ac41d387d4828f331c66586f10b3a167c374877319821d3c63740a381da00040698cc5001202fc0c28ccb0b4616749948cbb0b4e00fc074859f083a072c0a38cbd0b96293c05141cb883a0024076800101a633141de80bf030a332c2d1859d265232ec2d3803f00da03a4029816b012a085465e85cb039622141e741cb836a01aca68414780aa028a069c0bf01d21bc437e8bd50822016423280d3028e15fc280414781d203b405f80010012061466585a30b3a4ca465d85a717aa104402c846501a61134269806900da01ac1e586fd0dd2298466384cd0a1e059408c813d114e56a417f88370492072a069c05700120f2c37e86e917b600fc37886fd0a02028e8d48bcc814311a402c400180021ba4ac180090796014452b86fd099d000605280bf0002460a02cc59f0b42559a000c0d300a200fc0529129021602fc5e881850b461674994805900d201b403580e9001200f437886470b2611542358469059e051c6ec8d071af634ac6b18c8b077a123c18d81b519da1f0c6e38193004a1e9c3d48df70d920b4c0988809101e222441087d7106a0f9c05180a10002532426e855511ba16ac0c1836711bd0b4e2d1859d265252144618dbc828f168c05f859d2652029422a846b08d203a40a38bd100121bc432386510dfe167c6888d0f1a3e53bc0da831b0b9622343e183831a3a2d544218025073e4f4a0a3c5a3017e16749948185014a034c22a846b08d20b3c3788bd100d603a400483cb0c8e0b4c18d87c3004a037c141814714be1314a7785cb29f5051e234846b00a200fc05291290de21bf42ce8b8d0aaa2e0427e814708f246b4164931486370a6406f42d3801216742cf8cf70c42529c2d38c1318c90b3e05f8bd1001216742cf8d791ac2375c6f985a70b962e620c2c41f10b9034e05f80a500a200fc89480c902162f44034806d01d200240c280e308aa11ac23482cf1af235cc1de84df01a6050a167c10b00d2050405f806d103622046d5813f00120ef41f394ef09be31146f9841d10b907861de83e6830b0294028803f2252061408581c180d205020c2c0bf050602940648bd10b461674994806b103a210c6b795471ab9036e420814081a7206c44083e6817f03d452d8ab3014a02fca538d88817f03d45598a5b00a202fc29d800907961bf437484cf098e295c68985731b1a14b454740bf8342065c66d8a571a25002605f8bff030a12f425a8c0b272e002455980d3059e10e40e0880b01b6554c64d831b19220ebc1948ca2838302fc069815917fe06146058009156607040f085e700721064022831d02ee2b2c87982d30fce101c2c48dda863b061405f81a9001216246c9431b801202fc64d83b11939078605f8185001206a42ce859f03c20c6c6c986c30b610c6e0f080bf00124c120f0c185177e16246fb40db94d6202c1ec40d397fe06142cf80d30a2e435a069cbff030a12f467280bf00122ffc0c284bd19b6034c6768bbf07623372069cbff030a12f425a82cf01b6337424680d281b700245ff8185097a336c1d880be81a700245ff8185097a336c6058c8f017e12d49cb8419008a194431f859f02ee432c66c85cb01a632d402891ad1d32087466b824d1539034e5ff8185097a10640bb8045219633642e58c8f017e12d49cb800919b60b3c21c86470ca2167c0699549050e0aac3fb89c9107e02549e9821d036a335a004cbff030a12f420c8045021221740048ced0382339406d8211040a3374a908cd881b702fc0048bff030a12f406d8cdd02be310464780f1006e106425a82cf10ba)))) (q (q (ReplayFast.packedGroup 6 0x1a0cbab978113420e5c11a95c69393007cae0801b1e6202140418081010e0f644308a390e621ebc1cb839b13d227f24d3c861135228d48f8975714c5092e00d8045008253148f380850106020404383d910c2092c4e49185146a278c39891272eae1c3c3d58a2714c611ec5089231134d2726022801b0082531412591e710c2010c490891d11ae1f7c84289e30d1227b44ef95a7239a179c89889e48497006c8f380850106020404383d910c23cc4ab193a30bce092c48e87df210a27b44ef424b9392092c4f2975713b5272652897571465269e00d88610d061a245228f311485268e00d899f8a962192494c04514b2473453844cd8036010c02284cd239a171c33c89aa924f006c4308041008a531443287770a7615242a586f3253e292451e8a1b084e49cc341868914e229a430487f18e2e14943e9876c8b8719b42e144e38d061974a2144cd9252269200dc927099a006c4fd87210fe229640e187250492138c01f804312a2253e1ca8e388037006c4308985099a1c9438284e3124e19ac12487f1010602141b1838f0f1a242c84f894f134616ac4cf834d12b9267e2c1900c929f27d44ee839b27f9006e26687250dda249c12487f1072a08fc00d801903160e02266c861130a1ca4271893d129e267c38384cd0a7a5ebc9a38911118a268c3a98349069a0bd4bd389da93472184383872901060204042808707b2268a266c985133e1c1c49384cd251d268e29e9231251a5bc44f9499f8fe2262a266c94f124e21844c28729010602040208045010a021c48989111216472c46290690ea21d4c2848349099a1c04bd389dd25de0f6452096db128629124a7c0450086179cad3893d130a253c5118a40929f011402185e72b4e1fc4430898509c6253c2aa92331391253e02280430bce569c4c28a330bd64e8c51a493d8082011424f85170999249e3f8898509c621843d18085010e268c4d3895523e21f543128927127a28148a0853d268e267a49ec041007e01148258e6b1dc610fc82f856d0afe161483084cd1f6e155424f819f1279249e042808710c226143f889a709c6268c4aa91f10c4a1e8c3ea8705124e29c44fd8a05069a253a493c70510c21ca48a0853d2f5e4d1c48888c5124e267e51285eb0be6298c51c92f1133d28965288a25146617b4b7c8a4c924f1c943828041007e00d40218045209639ac7e68ee320be1d443a9858508120824181815d1f6e249c078830a934f010c02295a70e42171c4a185e70cf226acbc889ae9347010c02289a70e42171c33c89a2934f1fc44c28861134647c44d38a452f222922502ca590be629c23f8ca3f008201142a584c90a124f0426e898510c21fc45208a4513465d04add839b13e91fc602080450a9613242848085010e13749e086252fca26142718861084e28145288a330d061fc251fc041008a152c2648509010a021c26e93c10c4a5f94430898509c619ac51f8a0514a2174c34196db05822484529c8d70d5d281643087290e12281451c85552746298c2f59437230928164308083010202140438a04947f21840418081010a021c5208a45140b0f6499647f1aec225022d8c4270a7a49ca271c8610082010c0228085010e138c50b90870a921fc452a44e390c2010c0228085010e138c2d88a0d09ba569c39089431436179c31188f7142a1c1c341888b0a76282c9a3913f140e5be4502488b8e52010402284c90b5614245038751277a282a2d8c7a301060204020803f006a007c0218045010a021c84385490992122c2d585890ae611e43128a5114660fdc2d88e692f1e4184770904920a6056407885fb2a01138e43080410086011404280870b4a138c2a487f18992122c2d585890ae611e431284c5232e4182262c7a30989138e384859510c21ca451485090a2e138c47e890b287e1d5450a834923e24f044ce8a1b0cca1e4c842853b11b22762271ca0710c21df4834888b1416174424c84e30f5e46143f8813f072e2844170901a94531c240208045099214ec2a58a0b14364d1c3318793140e44fc489849f140a234426696f90ac21b94508979509f9288e2f593a3148518861a48620943f070c6ee49fb8e4a1c744f549e9a6120bd48af81f90e8a13424cfca2923e2267a4e4ca590bd64e8c53449a7948a17cc520494f90c2020c0408085010e0f649a4494b869a50924a3c48b1439250e02180450e4219b42e3492d8b2a46ea430c861132524a68f88a5091ef1964331865d2d5e294246fc041007e43e2430c8612c8a15bc481486190c2591246cc041008a1c94bd38701099d21860208045099215d4481485d80820114419c6e50de6133a413c2e3250120460bf896090033ac4b478f248fdb1c5495547e79c0a3ab40ca8e9e8f530e4c23846bb93ee1374500462185da5e9a30fc09901d62004ba545d39466155452045d1940e155450545938b2a2364423920a898b13142c945cf8f9a5d122d8d1af0ab228922c9ca2f0ab2288a262c4c50aaa154c51644c5947e155c50f44498f9e5d121ecc4c50aa25914224809512ea0f64a8885570b2625a22d5c041008a145c2644593a2be25f44c5874700820114a628517093e261426684fd0e420f7c4bc88f9113627b2262c5512c8a112404a83d90892131404a44dd8e365c9a262c0412fc911c639282ed2d9511262a896452a22015c029855122aa) (ReplayFast.packedGroup 6 0x10401f8043008a0e7c117935d0f5a4d94b6386d305c20b8c47e891d13d6219c39197a706da29644a8834907660ed43a982bb032a51e44fd438b808206a41d88e3d06063b22049c34d2d92247c462875324ca179c4d48695012508a60f7801b13a208a4238838b1266265a3cec7cd0f3924ce499893d00361a3c24089ba927b006c11491e7139a1ca40f789d1070e26dc1168081010e02140418935286a2702499c229003607bc4e884dd138a272c445899712660e1c4db839b2f9e2f648f389cc926711c4114488b80360204042838b05ba591a114c01b0452272c0f7801b27822742114c01b136a07bc4e884dd138a1df40418081007e010c04280870d521a0c32d89d91382222c0e189970cfa24d4114838905ba24ca114c01b0102021c0428083126a19f44e084dd138a1654a1e9357137208a411c863b136d222e00d86a90102021416e801b03de27444e089d90d06020c040803f00860214043888b132e19f489a8935126709ec4db82292869222e00d84dd138a1c4402182c110b63efc3e789cc8ba3196c02080450d5a169c76045ab80860114b3c42778cfe197401f8043008a09dcb2582b308a614ecab896e6898b006c040803f0086021433f823905ba09ea12bc39f142107be12b86a9008200fc01a801f00860114042808703de16ac49e85d109922194262888b210e189423c85890ae65e3c1fb90611f9639a4770904902b2414c10580f12a01222e02080450ba2132428481ef0b5624f4262886504ae1a0c0218a170e0e222c99685e70ba7569c50645d18b5624f40f782570d06152449d8a0b140e174439888ac8b5707bc38b87210b56152425b8a17145228322d5c7210e2e1c1412b8041008a13242d585090ba65eaa262c5d108f213122e9c2571222242c462906912661ca4a1f85d32db524ce12b8683147647fc52341ef84ae07bc49987052dce5ebc49f493383de095c32e8683126616c44a796e7127f150c49f494f8e0e276c5234933927a28bc29e879083df07bc499801b12b2095c34185b12282253c39086eb0dca07bc48988d711a225d428b89692df2158427e83df130a25e447c897c92eb28ecaeb8a32929f07bc485906904ae1a0c00d893d126616c44de96cd147524ce485906900362704b668a4683df242c834801b00820114a62877710ca125c29d81ef138228bc39896c883df242c8b0842703de14c212bc257129e2794387801b139601040228933147253142d58bab0a765b02499c01b04ae272c34889331339253e00d825713961a444ce8725127a28e4499c5b11489095e4a189a112ea267400d8257136a265c4e281c30036265c3c4803f0086253c499425792ea25544d0897904561a444ce877d01060204042808713da22cc48991cb04ae02e421d9079126d095e4f68913109a267411586910efa22cc213866704ae070c4ee49a192ea250c4d087890f51268600d895905de5e9c1a4899d134226944a08d6701721b349f849a1873a1a4417797a706921e1c4ce86670e1a40fc60b9287056a1cc44d49465134125d6020804312ea1c944d183852135268e4ba80450e462674333801b134626dc4fb8691073a1c34943872923ce27fa4d1c0450e462674333801b241228444e289332ba605fc4e0497593ea280c34889a30ce6267433387890f1a4a1c48587290e6225d45558a3a92eb41a44ba898493eb1c3438789f49407268c4ce8667003626d43878943138a27b48a9890b138e41a44ec91190d1e26ec4e097512df226f24ecc01b008201143948731139a53144de49a3803648124cec01b133a268c24589b913b20e744a18a0d0cc61c3c00d89b90d2227b4943890b0e521cc48348a0512ea281a4d1c99d0082010c0228a1513ca421c52886631406268c39487311756531451c4a0380360e744e549a38e1e006c4e58691250d26764d1801b0086011450189f3278a122c4dc8a0d133a0e74386866308e20e1499b89f0942308bcbd84a039346006c0408085142a26ac16e8043210e2944386872511ee006c4e590b720fa27f24d1c01b0086284450189cb142a421c528870d1cb627f417797a7056a0e744d14a039286006c50182ef2f4e0d2424589b9141a0ad41ce8c169407280c24589f0940719a411697b3003626e4904847b14061a3c4dd4a119422288c24589d89447006c511848b1371288e3878943091630545064a118036010c4e58a1513ca08ac8439085056a56ac5284a058916285a4fac94313bd19b633689f493f7179c7048dfe92eb25d439796c892eb1a444be839d231a1ec44b4855712e923ee1cf88fa93eb010c022972493e719c4339899c934f26bc26e89a493470d2460b45c78086011433b85c6924f1a0c35645cf8cde173a46fc23f07424f6a430c0451fe21e647ef47ed8d0644c2266c043008a1fb2125c041007e237c9018ead008200fc900401b803621840208045134653141258a3d0e62133448e87df124e269a4e4d1e704920e524d3c24b10c2011400d8041298a28f439884cd1242235c38b804314b224a4ad385c70d06179c32c86790d5a0b044d744cd810a020c040808707b2006c43091850f5629a43418f3114e1092e4e4804500360104a62824b0e2e133432e89a713b73d9c3c849c98496006c0228041298a198c49389a7810a020c040808707b22184489890b11ae41a48c289a71392)) (q (ReplayFast.packedGroup 6 0x1f1c74788528453067c0c98e1a83df1e6c33e838c813f1c4496f401f933e4f0400f40938e4a500200fc4dd003e00d404280830102021c8d7809f0126152c42e91c90929024e04f9470803f027c26e801b010602040428087003e273449a93c10c4a024ca3889b88127006c9e089cb0be6270401f853f21fe152c33e8e650172265a00fd3c1003e16545d5865b0d0e291c3bf894d013e51c487f8a170cfa109ca0b89ac803f006c0408085003e4f0416e401f803e0af415a93c10125069e3bf863a8127027ca5589aa803f152c04f84dd278200d400f8085010e18940d38a731292024c2f58a6324965054949856307ed024e020803f1c9a024c76341a78be6400a04fc4dd006a006c0408041007e021404387c50fa2274c52e8a7712a629cc16e8625057a17cc7268ec70a96024e0d28ffc806b024c4cf8034812700d426e80930452069c394824f12422474492884d10ce1f8c1ce81ef14a2091c04f89fd111608bc4d588ed2b9e2522123c1ef034e006c040808501260b7401a8229008644d44d596cf048e27920f7c1a700360204042809305ba00d426e822903de010caec828d0d7644d44d296cf048e277a146c229034e57641ce8729049e24943f1891d10ce2484426803509ba024cadb89df11162694ae68940849f5b2411441a7810a024c043803509ba18941148bab14aa0e7405e8a67034e5b24bc0873114764bc45158557148d069e01a84dd14aa006c040808501260b741148043124221340d389ff226a26b4ae489e7048f0e1c23841a781262eac11482bd006a137452a801b0102021416e8043008a196c49088d72d6a5e6c49287e3123a219c4268595073a08bca6e970d13ce222c23889ad0f2e0954ae6838a817b196c1ce869122fe44848a8409f8e52024c11489fd013e279201ac0350126006c040803f008602140d382dd1f7e02f471b41a783de024c53882bd045100d60f7809314e208a415e803503de024c5388229003602040208043008a021412382dd073a3b248f389eb034e0c0c4d783b3099a21dc52c88d70cb65e6c49341a7848e00d40f7809314e208a4348877d0036020401f8045010a0924115866103860b6452c8ff51c9e364438a81a70b8e239c50d843b11b5091e01a81ef14ea091c12789af0e5207bc0498a7104521a44aec96cf2d9229644f589210e4a235c0d3424f83de29d404180852c8e24cc500838513d60d8c1a68fdc848f024c00d8081010a0b7201ac0bd0069069e02180452d5e171432c95dc817b07bc0498a7104521e8c00d80810082011404282dd0faa0af405e94c510ca28f4524856f0aaa3b1205ec1ef012629c411482bd073a1e8c3ea8041008a02f40cf83b710e641a488d8731298a28f205ec1ef12a100d60f78951017a07bc0498a71125608a43d1801b010200fc01a8045010a0b743ea839d057a1d2472281a7139226bc2668a590b52169cb5a8e4d11ca23bc3b3876520d21f8c7208e4722360edc104815b08121cc40d69302834f00fc72140bd83de024c538822900360204020803f010a0b7415e8e00813f0b8c9ae4093812608a40f781a7048e1ca404f89eb0c42359a04fc229073a1a4404982470e525b2449090f7232224943f1891d10ce069c124801b23be0ad40f78041007e137404f89df08e20e1c4a086bb076e093c47680ed28f2380204fc229073a1a4404982470e525b2449090f7232216543329071013e19bc11582b5051a24943f1884d0e92069c124801b23be020c0408041010a021c1db825504a603b405e8ebd08e2067c49b40bd8082010c0228085010e093c1c58ff52f3610ec80180bd269a1fea1c5c423007e01143cc8453127610f421d8860849f067c0d196c31d91091e0d3822901260e7411581ef048e5b24490891d124a213443387e3071613741278a5513ce11c41c3894d13fe573c476424f83de08a40d3839d01261a4415a82472d92248487b838b232224943f182490036477c020803f008601143e68fbf1d923fd47278d911ace0edc12780eb0132056c0cf9071087602f43fb880d026d091e0d381ef048e0e2e8f68a74848f1cbc0d380930492006c33782470f9a3adc8f389e2848f19bc26e8783034e08a41ce809304560924348801b0032007452a8a6713ce19942cf869508e20e1c4ff82472c2e4d820d3c0930492006c8ef8229056a0e74115869103de1df402196cf034e1cbc1c5878309ba19bc4948a5514ce19943f281c30b3e1a542c989ff1f763ef421183730cad24a633784dd0492006c8ef80430f9a3adc7df81c314990e2e3548a7514d224a448c95c903c6211c42891da834f08a404996cf0492006c8ef82b5073a1aa40f78d672d922484492884d0fc657241db81a7125229d20d3c4dd14aa1f341c58940812708a40f7893d127e069c3378471129e024cb239357056608e44ff89d70e520e741a691ab2d91024e49e81ef045224fc0d384710cde006c4d38999135a1c2439491df0125253e49e8229127e11c44a78999135a0b8c394935c929f24f4b2386c9127a08a40f7893f28c2069e4d78a752c8e19cc159935708e208e44f581a7140124fe49e81ef0f3a26bcb2386730d920a4a3cec66f0e261e7249ec1ef278226bc339893d155629d249ec673045207bc01f80430e5224cc5008239070a09ec4f5839d2d920acc1a691aa92671ca4114869103de) (q (ReplayFast.packedGroup 6 0x1cfcbf0442b893610aa494c0eb2e9523de39292b291b31c9495143218e4a0c82023c04b008d233e3928be886031b4c18048c9aafe062a445c709119121ce340917e90d31d14af148658e4a379a430c77f2be9216e385885a90bb1984a104855acfa3faa429c7292b95001e0ab8006902300f4a8047fb8dd6503a3fcc3192e8d04c608681308fcb16e42eb92228b731c942dc47cd84ce561a008c151021a137c0088cce8f533e5c1d6900c86d31f7c43382e3274e18b41b447938e724bca362c01907b6128c16d9139018a114a35dc7312b651a5e1a3833f024a5782338c71325ca0e1c92a84b90f3d19b61c3907a8ccb19ec866463ba1c20b3a310c49f0a360b822e9c543247917461c385da8b8f05840af8754838b06d40e245c387260e541bb831f8e4a0c7a279c16909e64e022d4c2ed0b5116ae00c95288b531d1c97943e781da1fe217dc0ed05f5007600e8afd18d214fc61f401d803a150c29e8ae48023201444080d900220f9a2c9c3bd08060f3a2b7c1b5299217ac0f44537ab52032c13780aa89bb127c39c91ce899b1e1c1779464898b0234045862288e31cb434283e50bda1734467845a887b0cf497383408877006485086c70c39108e2ac8b7e85c31c5c26542938932154c2a0945684971094342845a81bb1ce438b91d6816f198411582b704a5021e76b819f1cad02160428f9d07563e32042c3b12025020e07e9394810319fc11d80c504f5011639d933c8087055c0a140418482037405b403f90da21bc3f089170a6e18ac3c84035847e0aa200fc01900a635fa00ecabf0a8230ba00dc56507ed006600d8959003200d44b04019807e006400f8041008a1c8c1cc822f12f2006417697a70692092c383801d0ce627b460b891112160acc462909f06d21b6c3a985e70f96383a01fc019003e00740208673007e01143918399045e29544a6824b006a27b4485909f06da204452340418496006439288f723ce010c0208bab2eea25240bf8a4480830104021c01923ce092c39288f7008600d4022899b13fa27fc39194db13ee244c46b95d680830af41cc824b045e006439288f700821e443c6853b0da65c6484f887307660d2446c40438492007e01a8019003e1ea2020c0191216245c84f87e306d20ecc17083492f4d00d6125877b00321c9401a801b010602040208043010a021c177909b2f4e0e141a491df0526274c4d889530cd20ad41158a4b0a82108c50e85c7235e165438687931226245c42688d72bea1f8c12a8253145a11ec53986872fa21742211c0190e4a0104021909b006a0a4c4a9824b149615041c289b10036274cb4e884d12264bf2149c0190e4a0104021909b070a092ca1891e7003625644aa898513021c1c343956e8497007c4c5403f803e1f1c1494019803e262c12585e70846010c022803f0ba6108c01f8019142a006c4dc82bd0496020404282dd003a010c02285f32f361f2450b403f8496179c00d8081010a006416e801d008601142d5803f087626ac4cb89a5057a17ccbcd87c9135910ee12585e70b56006c040808500320b7400e8043008a10ec4e589c52f9e17ccbcd87c9139910ee12585e70b56257421d95b912f110ee01f824b0bce16ac00d8081010a006416e895d003e010c52897cf072a5552125c01908462574021824b0876285401f89ab23de421c528443b8496108c4ae801f008609dc50d803f135e47bc8438a58807f006c040808500320b7400f84c5007d09dea9293a88497006c00c84230496257400f89d1139626ec4dc870f0d0a51544cb84c5072209da211c081010e0064125843909290e3e38796e6849700d44c9838f04960af400d8958871f00644c0438b8e825932125c01f1316092c127c735237d092e4ae801b00321a8c1258bab13960d348ee89fd0aca4562125c95d0e1e006c9d48911122e23143f1824b139a0d34b3d83b3138e0e5cb27424b92ba4ea448988d70cba5ac203bc74122ad00fe1c896468033257400c801d806a264a00cc043008a00fc2e18019010a020c1b18077049600fc127801d003607ec4e68a550cc60a344ff83992b190a363a083a323a1093e00d89cd0d2e021c2cf866d0e7a177452a89ed1226242c426909f2b9253744d689ff0ce6433c1d1915905ea11bc27c8340807f006400d808501060d8c03b824b139a00fc02185e7128629548f789ed135a242c339909f29ba27fc11c945d0d8a09ea125c70f069a092c4f68911118a093c2f387530e5a5c6c4b8424f84960d3402180450f963f02125c94312f101de00f80771286296203bc019003e29d41a6801b13a20214041836300ee26bc339943114021f2c1258e0f05664772125c019003e29d400d89d128622804a6e88690bce092cb8d8a3c84972314385834d2cd101de00d804304920ad40e191df1f71006600f8035003601148e6801914fa274452c87c710a60a4c33989af0fca0e8c5004019808a473400f801b003201dc3e38853052619c44f98a0d13721f941d189f080ef00d44a340198cce1c5c02291cd003e00d400d873b0032274c4e287c710a60a4ca2e83970ce626dc4cb82e327fa070c84f88548033007c03b87c705265174339838f2af2010400c80450eee2194a7b8571049624ba03bc73b008a473400f80350106020403b8085010e46bc3f887d30bce4c6c8f786731361091e48c86090e76) (ReplayFast.packedGroup 6 0xa7c90c8656942b1c94177838723ed2846394975e941b1504bd4476f8e4a0d6c3b74a0b87464ee2503c703098e0f2c0044a058fa24baa501c2ed06b60c7a26ac72d2216231497485cd09aa1d42500c709117a23142d78753037e0d24a1949ff8d060b044fed2270d5f239435749fb8a7e3d7a158c6a1047e0e840fc93091266580405682b093ef08b49ad49f588120f3a496c2e3125927ce1cd911920fe49724f8c6890d064b224d0c31103b52606189805e92fb02acaa24955809656842029250915f05841e647a78cbe294a3d2c2c1056a2f823cec7cf24dd1b562ce87150e05027e397879d26122cac34886d5174e027c3668a930e622e0c457878f121641a43d885511226235c3948ba50e4e50ec28f82f50dd2194437e83830a020ca43b887730fa6179caac8ba28dab1cbc3ce930916561a443988b8312fe1ca45d282f50e4e1c4c4c0838915262c4c5c7866b283a2d92335c22b084e5a74335884f0da91e763978a930e621cbc5c1809f0e522e9439386cd0f4a1e745d387a717461a0c4a98551287647ec0c783291b911e9e3978729174a05e43d2879d174e1e9c5c786cd0f1e242c83491610e5e1b644f2890916ca11ec5ba479d8e5e1ca43988ba50f4a027c389930116262e0c4aa83a106ea25f43ce8ba292fb1aa4a1549559b9250e23d3c53b115e2e9cba2867b171e14fc5b247a58e5e1ca45d287a50f4e22be2a08b8e8f4b05e4398872f17061ca45d286cd12aa2d045c788af0f4a1f3c28f87d3174e1c645d185e728aa4d5458982bd253a0e84595495582f21cc43978b830e522e9439386cd0db20bfc4aa85510e2e2e3c3e7851f174e27945b2849f031e1524a05495582f21cbc3948ba5171e22be39789550f4f1f3c5d3409f8e521cc43978ba505ea1c9c36d86d9072e1e9c8de89f10e262e0c4d0897d16820e0c5498179171e1f3c1cb96bb1626027c29d853f2e8a19ec5b2409f970614cc45788592fb247ec5cc8349013d27c63d3872f174e0e74595930902f22a4c5c789558d9a1b642a08954915b1e443c786270d9a22b24f5c12d099527a633c959690330bb4a1940db8402206440180d7001a003c06d49e381d659fc4944827843650ca1b5c6e106d50fd62a883f5104e2e9c3a089dd8f8a4fa431e87ba904f0fd42a896450e822cacbd08ba30cba209c5d287c9049e4b3c5ba83970746154c5aa8b832b1a147c9728b40904f0fd42a8882716ea154c5c187412f422e8c383865d2c8a2cac4718b552f56244cbec88d72bae2e62471c3992219209e1fa85510e825e845d1865d2c8a2cac351915916aa5dd429689d087eb154441389e325060e5c949869d22b259143a083f5163e1f243e58b5916ae1c1c32e8687057a2a1c2a089bd11c64d5448b8b070bce17cc3f18b53076614a41a68b3487eb0fd494192932c8a27724f3c17f0a8248aa4eec499072e1f243e589dd165a2cbc32e94db1216458484f8a8302fe1504b3749dd872e1a743a089dc87eb4a0c1cb92930d3a4564b2287410f960fd45928b4f13b62e124f2c4272f5e14f4a2c43f5a29e0fd419b918e93c7209c2a89283072e4a4c34e91592c8a1d043e287cb16622d6c5d69637045e1a1c54c817f2ce621acb2c865f13bf11e45b548278aa21a748ac92930b3e59143c288270f8a1f243e58b3116f62d6c5d88bad0aa656dc5c489d78b522d1a413c55125060e5c949869d22b259143a0882713ae154c5918b4d0f96276c5bb48278aa24a0c1cb92930d3a4564b22869d0b3e1d043c287c90f96209c5ab8b1f16b216a4ada8b34904f167c4ee8b2d165e2a0c32e87070b5205fc4138b1c93bb276c54a817f112b150444a49db845e1a1c15e865d2cb221ac489971913b31b4cbd549d7964a2dbc5a787c90f962e1c5c287070cba4432109c2132d052256b39886f007e245c44a49d39ffa1e647f3460d83e2183480a4017809a005c49749d18cba5da43c849cd856e5872218c77f2e590f2621883c893970b6c1e449c9884e49ca4e3c7390a3e5d3a4e2c68923fd27060e786c5098d26f62a0879093771c5c29287c90e6a1dc24dcc6110a5126de0818494936b105c24a49b18736446448e88670fbe1e3c369908a935f2514896912685b3040416c49ad8a964e7a4d5c6752f9526a62a0879121f65cd20ecc67904720e14b1a81d9211252e244ac6d10f1d070608887ff102a0704a5d47338e660f9434585530852126444a845a803300648d643d780320f5a2dfc0190b7d269e00c9706934b006496b49a38032584a17bc01905ed268600c92da933f0064856499d8032469a4cdc01923650bc600c82f0933300648d44997803242824c9c0192535262e00c926c930b00649a9498180324b4a253c019094d25f600c9220878f00641e349798032423a21ac019086925d600c913885b7006416d49718032432a4b4c019218900ce00c8032812b006404a49618f0e06324aec5592ac9256672b824d1f85255691b853292a75e2cbd549518d4a1a740fd494f803210748c9494d82aa05024a4cc43128f127c9ee494382fe42a24a0c6672ef924fe0788bd687871d141e148b38ef622ca49ec65b2cbd24ee384942c90e7196c43943e783260f9a49bc787254d24d638791f8886f1c1cbb6413182a204c2140c0fd0501078620181e0808310dc0204511852a1442499c3a113d124be0ff95469257)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3052267c4212bfa186a18dc41d18f1089e22589b4802315fc2c489030ae600442c48733099e4ee4a74816b029a089c19b80270d522c04a37824904ce0ca418d44cf844e0044399810102d606c218dca591f863f448068ed7038a3d1a113c01102d6014c39985890ae64a4c35484cf0636315420e858b0206112c04a88330f7e05340138329066e089c85e921c899f1ccc2c486a9083a5ef44db431b802205ac2c485730f0a1cd4922814d0c8e553a008c57f0e6616242b984cf22960c6c399801102021e142b98589099e452c37886a30a6d133e2928733002232042c485732526142435484cf18aa27e422597490202556c6138bbe93f3133c64085250b1215cc354929318aa142463444cf93f2004218dc44b106500462bf85890ae64a4c20e8011179a0c6a008c5890ae61ccc08192930f0a1074008914b0d461bc49f097c5214a032a008c41d0b1215cc39985251902040c94985090d524d9c24a8c550896113c634818d2ab608e400884cf06ea20cc3df44cfaab6029c354840720da133c49d4c69a52629646344c8198a21cca637c393072209c418f401180223b7a203ced703423e5a008d05f1f623ffc74b8f1720ba414420380f500211cce28485890ae6149439986a9252631542c58c6f08f24a4c6344c6f8afe30bebe996bc8e6715cc2c493b30e6627e635485232ef51cce39987c18b1215cc9d947338afe162c2c485730a124a4c4fc87c125261cca3e0cae9185e2abc3e0818c985f4a4c0c6974118dd27e652c8732810f021c7cb445993f211646178ea698f303f424a4c7783de1c741c841ef83de0e42560c65d0cbe2b02638c65d2ae25eaa203c40b080e41020cccf5f1dbe06647334c6f8e662ffcb5e4c69a47624ea62fd23b182a2b2c7b281971f6d31562108623043e552a618cc0f03363c8252ccc3114b23b7c0cb8ea6989b064c7a34c478cfe098c32b4229845240ea616cc2d200531067bf83ad1fb930fe3408687165530ce4808801032e068c6fd4c3194b2064c0d08f5e94b329647954c2f833e3892616cfcf0b963fda06dc0ef01b530160778c04984f099cb404c258e261e7a5ffcbff0a862ffc29f8b9498470a648844c1797ae3e4260acacb20bd304e25f8b648e672a2c5478a8d0e662a4a5f0c26b2c3d06068ba818090032f844004c1186fe0e4a607c1a1032e3a7a606ca812c162a4a605cfe31eee068c7214c0582aa036a5dfcacb177d3006177973a97af2f5c72a81951e852ffe5b5854116c52f6e0d18fe295d32ba45ff81a303423802114cbdb045206547004bff9c92067c76149cb8c7e193c22948dd92ea23744e54bf386ea0e4a5f4c2ed21a52f8e1d7900e918f09b44634be192023a8c0ca8e0a97b708a474e481182be20425ebc1a3032e387a5b2c2cf061a2d925e6d0d7106528b61118a2c978f48c45444ae99ef22ba47544bbf977e24ea137c25f04de195a5e0c17121d24e1c16741918236064249dca9315222a34545893b152d2efe7ca903303423b525ddcbbb2c7a06840d18e04977738acb1c8eac95ef17cc2f68c32955b1aa45568af6976f104c1fe4b6582e2496257ecacb1c663ebc7d995131e512bce176831e95d306947134add95ba0eac1d88f9a95bb3fb41d68f7a954b0e8c98949cb939600ca551caa515452b5e80583b11fcd218e32e886295ab31dcb168c70899f1c84afe81cf099e5a1c16d4acb95962e742f68b98959717ccbc2443d8e8210f2564cb3d069a2e4a559d47326fe43b2557c2bd2f4511fe5bd8b7516f22ce423f8b7295570a4416b4aa587620ebc7664aa39d7e0eb475d4aa1874e0cf21e8c03b0b4e102c1e84a79809629e254ec055042a02520ebca6903ae11d253ed2fb1e7d29ee322823d046a4b4253cc0491cdd28b60288a2c8a8b14b42a2476f8e761dba532c15313c51ace20b8a648d631acc31386b093ab197438389d494ef0b0415e8bb694cb040c5324a7588360efc23a860507f129ce4f6870d268529c622594e494d3015c2078094878b485c1fb83c5099d299e0258c4694cb541caa64a63813a06023abc75702991fd63fa931d2aa5298601e927094bf059c0ba8500819b4e7406643ed89b64e649e183ec94bb2a5c05c8b168fcf480c3f340db850e036a22cc19503263842008c45900211af635e867d05bd296e1d1838c92b325647f448dd87a600ca36ec66904561dec21486930dba2374458891323361b4496646dd8dba1b3ca2b4a599f62066c75a45bf8f8e16fa52ac7250b3e1d149c44a5392ea447a528c173020e16aa526c59d0cf2195a525c6a125c1144e33497b483b7055c26d85128033014400c41b98372076a156c6ed0e02131a059c02701bd02b605680b3055929260ad83032f81251e4a3832a83ab112c081841702da54ecad49483012a00ac0ea9488948f05846e84a4581fa01440bb85aa94870424363841f092929063bd92bc8d770b8c38786ba947f1c9495448ada516242c45647b392461eca51ec49f0e3a145c5034a3b9f323b640c98f48947305fc5ab4a358f422d72519c19703263b72517c7130a961494a084a2d81f60252515c683180128a65148e631c1a066c7114a2994523d740d28ea4945306640ce8edc944f015410c8094944b1a1c342868117c5288e241847d012928762aa85571589063e39c818e8c03169c2058600943714c42138b4a942f) (ReplayFast.packedGroup 6 0x56a2346c5970d1a10c2183c193060d0ffe8ce83fe9acb1a142f686aa88bf0f9444b88d108be5b5c8834d63873a45e24e0c7170a4a152484383db1381340638b8d009abf0b04116963f108e458484f90908f6715543d94d13985e519c39942b78cc20adc1158254984b19bc3e8879a8e271c4c6124637893218dc68947b18d1e10a42ab817f0f611276396849c9abb3e5c72b81951e8d356662382232ca1355e985899698eb12043ea4ad595aa31d2607c2bd0cbe303a6a8c7070ea122b639885410aaa126445641a78b2e069a491c1e327491ec6491979d0f61184630887f09a9315046a2c17f2de20e6c01f8fc521f60daa24dc73b2419073e8439289039e126a6a1c68f136134feba6910f261d34d639496c69a6721ac6484d318a8618a2695c7150ed934a620883fc9a4f0af44e891672ee9226eb7d889b2f55345632e87070bda512cbd549db9226235cb89468b87ca1a2c2a984290d8a500c45848578a8224220fac6a103ea1792362c5531a29127624c817f0aa618dc68a449b8cfe1b12119c2c1190d08c61cc89da802f17b439585970f021c2c1a682e32ebe349c7d288ff09361274433885706de0c141198231002d349e38594128a9f153c9cf494b8e16252a36fc541246e1b7a690c72121310dae1b5966e8dbf05fc2a086df0c5614d24f5c6771a411b8624b89eb060d1b7e3c6890b22c205fc2a085350a6618e437086de825704e40954d2389424ad2690c3db0e4257b21a3d611068d347e8178f0d09b240da68ec8e711de219c42487e32b9914e629881970a7134662f396b48c6f0b8c38587810c6d34560bf96329a271264b7b4c2583de3092503c6f1140d344615e8d0f8bda2752520c70f1481343639b8715281118a631491449a171c1ca28930e989b3b5c6268f968cd719ac29f9072939314fc4e44d0987125eda3d8c39b28fa1ec2682c7e1122a4fd2670ce5719c240d267fccff1f25340e1d88d9c880f101c81a4cfd9e8e3e5c62681971dae12e481a4bd58c8e2f5423b46ff99fa194467e86ff0705340616d944699ff40241d88fe499fb1c5ca238cf985ea264c1c14cf7ae62456a503c6e90dfe1bf4503412992e204a267ac4c9082e4ae2666c73b199933ce20d8a268ec70a04015953c8eb71d8c3ad870299df437c7f44ced821a5c3a675c5f3119d33a66fc933a99cb38ac0ce8f2099c7179c6604ce183463e5a137c10904dd336e0ab8cda99bb0f04a444cd582063354ad44cdb82c63baa66cc03d00763da266bc15f02a63c1a137c53704de335694b939c99a7416478b84db20a1334637984c686e30e7c1b84ccf82064de2046c08d2e552f765ee8bae999b1c949c44cc982aa3bba4f8c9f10f61331e38392f499831ca49f38752997f1c243a94cbd884e14fcbad4cbb8d06427429c4cb988f6038a496c781125927de32e868313ed32de3319442996b1a24657c66913ed18061058600846f08dc0194cada7025d5264eca91152e17ac54946b78d6e3272655cee11cd2067c7da4ca99a96065465548dd818a2372653cf6320ba065c7da4ca5873a4094b644be390aa2f8c7c34ca38e520e6c171970920dd32860bb917a993b1afc32b4c9b820603325f1c85517c65a4a64cc47b262a1a6423b4c9781ea03c47254c95992a3de40798e2e992b03d40788e4899270e6c1ce8b1e99230e64b8c4909a27a1e3c485916120d224225eec39b073a2f72527c489149d069e11781a6991f196ca124c8da4260a42645c65d224a4fd2455c65d1155321e32e957127e9320e376833e99031a0c3408ba898f33f4c14282891cfd31a684b892898bf16a41c84c59877a100c1f54c57ae3a2ec262ac8291056205453595030285314e08894a098a3048498c4c4981da06ba4a9c68312a5257622a895c8d2f1c0434b43d7847a0f5a56ec6ed15b9311e10a91328eff1dfcb514a738cc629ca35ec2230d79076e20281da939b19844e649ff8cbe27fa211c557084507fe0ff9334988305449ec4aa58e822a923b5c76b2a6130de0ff9598934308744d04c0f8d0e5962576c04b15d92d9638d92ba8007055c001456f840a15ba4d1c6812f911d0e3a189a295ef33ac6078d4a95cf02ac5734085810a31047f74ae7988e42c256ec6fb0dfe2d92569c72127c92b4656e8fdb20220ebc7c44a1d95a22874563855915a52b4656f8ae70aa62b42267caf7099d07167938f891d663db40e28f7298674d9ca56951b255a10bcb774c3198ae30c42ab8555189130c6629855918b12bf688d9121124d27e657e89b513f24f82613c63d0c8a0aa260ac1590265303e0d081931a4926d64da8c0f032e068c7114c0f9e4e06747184c0781ea03b47404bcd9f263d140cb9030977f2efc7568c0f1da52efe6188f9103263d0a519cbbf14663c9c0cd8eb2946728cc0d08ea4977f3d7476e81931f592bf66938d4c93f3353c6f581971a5126d67318f5d032a3eb249dcdb5032e346a400c801186624ec70c81a51d3524ee0ce819b1bf920ce32d866116211f0687083408e6738d47d88e67032a3d7a008c7c10021133e6038c368023133c00895191066149400886a90b1215cc9498c5509721ccc284923b18be24ea419c4cf0d5210744db473398a2133a0c8c0a70321133e2c4857322e2162c00884b9097e12f429285890ae64a4c28486a9099e493c3998a0b03191cce57e893b1db6)) (q (ReplayFast.packedGroup 6 0x41a685a9169127065a78d4516fd26665c58bb517662e5c5b684990e0e28d44f24971971215545ca46f18de22ed24aec2ed068525565c782b1164d1bc63788b9692731944a624811a30a2e3a3f2cac3268e2ada3b8c17f06d5193e38396e71222231448988d115122b0454d864f0d0644fc0ee849f15161544a24877115251eee341978b27e9185e39586168ee317b43a3944c8eb72da45d98cbd170d18fe5da86830c7d1bf6b718a1a8de32ecc5b6923317151ba608d93168db32d9c9638b428d9722b45c24697a27e077455a4651800205bc93b875a8c9f2a3c5448a99151a2a6c2aa81dc8c8f442400080fb191918fe5ca8b8913922daa30bc6812db918060008cac8bdf26bc54945cb8e525e322d1c7290e622e1a2d0c1e32f0d167e1cd8a8686670004199459d8002511a298cde923f5141e0458d58891b155465d420b84163602244c67f138111de3488d6a87db1b1c6ab40098d0e0022168c4d312b909fe379869683bb14f488e916f0d9a109c36c922f0a61061626c8aec828f055c4aa40d3882a1f92050c40514cd016620283ec80931f3c517402584122922004c39921f9000605080490dd200241e5802500aa015c70580d30b12051c02c84391396354c2f7800128ee1dc202cc02501a615cc13f81dd0b12002402c843f1962009406985890dd2382c31f864700f2015c32780510ae611dc03f8495030a1b2a13fc64700ae193c02884770dfa1bc428386e91c16014c6838ccb1bb2470c6f941dd8dfa1bc428386e91c16015c02a80530092167c6f68d771baa313c2e540598dd216742cf8a19142617ac507402581a616246a981dd0b46191c06985890ae6107431f827f0926120436580590a2e149c5378a9d0c8e1bc43dd802500120f2c2ce859f1bea12241688cf118c909fe2cf85a104fe11e4ab3827f091a00241e58049139610e42c48573083a16742cf81470a4e295c4cf81fd000251dc4b88df5091234b4168860084ff16242b9864f083a002428b827f087e32c44db951b17a909fe37486172db10776374859f0b3a186c069858903ba09fa000c0010012376c4088da28b47034c2c485a28c2f1ba42cf859d099e30d44f78c3a8c0314b463245a3809237ba069c04901a5061602a859d0b464ca43b840a3821210744cc40498b0637042a58651030a160c2bf86e901461ddca4b85850c2e5fcc15986470de215b43dd853b001200f449c86a909020164ab48049186235346f98d610002180249cc0250dd216742cf8bab0d0637dc6438ad48ca3028c2c18dc10b0a160c49c854b0ca2364a49ccdc1294e009ca7c8d92814715fc051477784424cf2328c3130ca11dc600483cb0b3a167c1688a4e809301245e889388def08843648c628ca3194431f8e8b17f1185e69c86171a8d01260278049198911362268103290616aa374c5250dee281c3bb8d410de2191c2ce859f0dd2160c922876d0ee23a34012822502de152c93384810926122c4ce956900b2007c622898f141228848a08a309a73058c0b08d389c2b2dfc708d14116c1268613889a09c1f4c241c84d418a4a3502706c549290535062b680d28eef00241e586fd0eed24ee49d8d40946f06349bb90e68b97172c51b4e0b80fe01f4bd64be7955e2f9a650cca11f5538260ca8e3e9c0f0b6c2654d559a5e35540cb8df095bb1bd456e41fb939e07ea702cbd3155e2eac58a8e0396865b3c5964e01896242326ffcbab175a2ebc59683478e525f521a0c347068102d605a818a9bfb432461741fb867a51b40fd4a1f97562e6cb5c8b4317362c5450f8bac9bf705fc5ac4cd7a8e2335a6e8c0e72e72039266dcdd11f4d335e38e926f24f1332666d8cd719923e126fccdf916b1297652e8b689bf305fc5c9443d887a023c3e04deb8a823d0a6f4c18f01ba137420a801e9bcf531453a84dc8987130c92c4de5841208447e64de3999e30ba6efcddf2069378611c92969bbf395c0d28ed69bbb3d1c76b819b2069375eac180869ba73b247bf81a11ffd37366e68d5498f331e47f78fcf05163a0a6e8c1951cbd373e77481951c2d37366978195196537262028409208132867ad81951cc10346a3880d08ed31da46504d9b893e366a6e3c50308ea131a6dec03d00763f1a0ddc1bb2d490b362eb82cc87a3082c1e84db9982e4ada4bec10312f936d602f818e99cb098c13a8656982f1b9437585008007012c0014bd7982e2f5c6724db39e46066c7574daf8cfa19ecaf54aa395462f8a6d5c74f2d35336e0b08cda9b43152c3ea41bdab2a311c0de4d9fa00e3e040d08eca97d717b42f98bea9b3b127cb7f96ac9b37017c25c8500831351ac0c44d99a98a43bc26e4d91857a321a6c7c16d24b132961a6872919493636394834d05c60e6ca1393ac9b130e24a1e4d87873a358c83596c69b0b31dca754d818b4e17fa1ffcbb707fd35fea22923a9afb4c840688a589af71c441a68cc09977126465d40d1819e5ce40684d799af235ec0d181971c3535ee79c81951c9135e678e8f79033a389a5ded629177a068c0cb8e1c977b2ef478f4d759eea068475d4aa383422a8a6b9cecd03423e0a5e1cbc31d9e3e1c0cf8e5097873aac0d081a31c052ef60ce8e288f4b1e945e143b7ad9224943f1839d194a0edc6b182bd17560d345de4d7190020dd47034d6f8a965ca26b5c39d2d8e43d48ed4d6988f6) (q (ReplayFast.packedGroup 6 0xe5c485862922c25d4c32744b1831a1e143a08459098612c404945b18b622eaa168cb61170e0b445c2444d8a62160c16486d9031a4b941c885490ada55e439a87852e4247544dd84c3089a1f9a36cc56d0b06282c164462996e22d8c5a88629164d193e5af8b4d1646199c91645b1965e30fc6c845318b065ef416442d193462e0a164c2d105922e52168c2c9151e14c424082c90a7616c4168864f17261ca455e42d185a214c43c38481092215b42c1849f0e8e16a48b18d9b09fa05244ce860d07f200ac89b94a708b10b463278531059212045cb853b05a11ad62118b7085a32dfc5c98b7105a234fa34bd229054a285a327c5310b06248a298c5490a6118fe4bc87748a6314c41648a8e8a6318fc164856d0b06127c298864f0d2e1d1c27e8d9b082212544db977b139e116404392b10109193eb7c864e8d2f127c3a385a909fa258420889b71b99193e5c8853b17262d8c4d18b8e8a6314c424186968c7f1524164853b0b6218fc2d18b9316c62e4438397910bda199c3419793128225545a8463f8b620b2429d86f116e22e445bf96df27e916c65cb82c985922a64164856d0b0614ec31f84930922120424585b1093e14c454d8a1b0f16539c38387290a7641d40bc93092fb22a0c55d8a0e8b632a6c2d88ad5143518fe2a4863f059215b42c1853b0d6a1a5c32746b58ada160c24185310a76193a298c0dd23f608942984697831e03746f392e500bd18fe16485830a76152454d8a6f14ae1a5c36c8a128b6328743f2914114310b262a482c887cf155c5bd42c987ce0b242b6818d191a18fc24f8bb50e8e16c427e83df15821204b7c86b507362d6a31fc2c907ce32340c6856d0b062ed431f8c5b1ec518fe240863e991b05fc5ad46b5974e315c998400180021ad24bec00112f9130e00084c298fb00046724c658002363a62fc00124b1313e0008d008c77000431d4c4580023332137c00104dd30c60008cd48d6f000435b475980021d62609c0012f7d2fe60008c9a97ab00046094ae780022b9a5e8c0012a452f060009622918f00044634aab80022aaa57cc0011781294e0008a52819b0004066475780021d5a50bc001142d251e000894689e7000427945a9800216a229bc0010a6d25260008948926f000449b4aed80025dba12dc00104b52b9600093808f2700043c942cf80020b3a571c0012f752b86000951488c300042304adb800250e24d2c00113492b36000916495730004abf4ab580025afa533c00127bd292600095c2896700042594a1f800255ea46cc00111b102ae00080aa94130004a70429180020a42093c001024d0c8e000832289eb000427a4a0780024bca091c0010245275e000908c939700049f049c1800243424ccc00127a9260600093b081270004049493d80024252499c0012739232600090ba8eb700048744703800243c2278c00109e11b2e00088c88caf000432b46ab80021c0a1f3c6cb0f0e0b242b685830a761aac3ad893316d62ec45bd84270e52155c347974d1f6a248448f891d112e231489d845d08b62824ad883e707be408477084ff130240da499cb892eba2dea3adc5830eb6248e249849115a91d6e1648acf0c7d1aae00086cb0f0e0b2424086f10c7e5be455a8b6b175a2ec404f8c570cbe1aac47488c513ad1bc62c186d988fa120c56a46cb976a0b262a4853b05921b2c36c8a49268e2ae44e084812df235145a58a6716ad1b660c685830e2e4b9439d8391241a1db41af844d1ab91b2e000818d0b0628d42d889991a5e317c7a345b18002160c38b92e50e760e44906876d1a360d7c22684c30fcd0b262c1853b06ca0b2436c85b112461ca4383934710ae4c8c5668b230562281a2d8c00128761cec906835d06be26742d886ca8db30b243c3856d0a761bc45d98b7d0db2272c98787472fb2244c48891631742235c462814924ca24f45d48baf0c1a2672378c001059215b42c1871728761cec7009565241a1db41af844d19551b66ab286f0859300043c3856d0b0614ec23e848109062b6c56a875b093e1d1ca2497d90b52458c27e86d9029211a423389131446235c164865d15965c4a164cdff143e0b24908475b8d961d6c383934716c225044d18b2512662e0a56dc483090211f42c1853b15aa2db45d98baf0e0e268c4a08ad997520ac45994ad592f2126a567c00128752b367088b6e8b631974341913f16be16c45b74ac785622a0a562d30f27ea2eaa560cb7b0f622d6a55ecb711a862d4255cc8571a8a2d32491c85716f1241e485906912262344b4a9151120e0e5c4914ab7acae10da55ac6830d1231f254ec001289d29be32e866715791e2e29d8a970b3e1c1c5378ab90cce331c3c594e728922b82537c7070b3e2a1c53794e715125124333878b152529beb7892a094cf268c5aa4a138b96299c509891d22dd1a5e89f86971599299e5718bab15f24d1c56c4a138fbe44ec50987e50e0e48f2327c64f1529295e5108a9a8c9f2a3c54c864f152d293e30e808494932d646a28b928db34fd436c463f8c7e2eb2281c0010ac21ce48fd80dd09e629d42814a31951a449c5454a2f8d1217aca264a21951a155454747e58fca2ae250dcabf15ca45045674a19958e2b149198ab494272afc57291f515b5283e1ce92d4941300044ebd75f13ad281e000849f169a1d1cbec88d908fd27961588b4c9397) (ReplayFast.packedGroup 6 0x4cac2d28ff50492112cad6431b8306393c0078f0101ce3ffc40988a911722024410806d0a1e134c6218f3f0336043c0738fff0af6400429685450872546c5318e828307204c454880b1056060c03680f101d6143c7bf8e8309a615ec3b1900109ae3fda0c1c0e71ffe06940078f01035e3dfc0b38c6a8303134c53e40e781ce15fc7fc40e7801e3c0402985090b0a0b22066c00f15be3c02007c0cd001e15b42bf90011ff21364164864912e503362bd81070b1640047fc80e71fea102406640e78af640042c58ff909b216147ff8c731d92530c79f80e71c9e06944c240e7889654ba066c0cd15523b22066c4d919d9003e7bf800f0ae603347fc8ff50b5613ca066c00f1efe2bfc2b98ff90812033474180ed0262533c79f40cd801e15cc7fc8f7f1b2a564c2358f3f06c6030c72784d309b646dc7fb953508221a842378019aa362604956400f9efe16440988f3f02223dfc57f8fff0ae64004296800f1c9e24fc04d8180801f3ffc79f8573200214b47bf8aff001e006424584791722004421140199efe2bfc79f94cf1efe03b4a8d8e82801f040c2b9900102a6365426985212a56314caa188250032207440b881f1d06025c0078843104621c40c1855b0aba11541cd80e71fde0a0c14f82a1054a3f3c49980cd15ea0c6ca438fdc8be314b40ce809b2f7116ae2b084d30af63dfc57f85ab00da271c780952b078916ae2bd8f7f0be216ac72745f18af63dfc57f86d88b572bfc9b3876a89e704c479f84ef1fee101426d80c2878b04c479f43639ffe058457f80f1035e20ac1b18ff5101620a440a958f1d920f1478081112a564e642698ff709df119490b43c5938e0cac2698a4686c71024a034131928213cc1b18aff1b2a2a1439283c502623b24256832282632bfc1b184f3150a15cc0989000878b2a1467794f51d9213bca74931f1e0104c60ac812d09e610741b18aff0e4a13bca748f010be204c426f880b1fee20ac6248e8308d20f12277c7251b2a134c2f88f0109ce13bc17686aa89e713cc7808ff902c20d8c4a08aff035224c42c895931d0603b40d7882b105e29ac40581311d9205bca7a88e11f7e4c4480185ab0206393c4ac8bce89e70d8c4a08aff03523654542872509e616423b5ce8301da291a00cc0ed00323a0a1b1c2ff12822bfc57d8f0106c653a43b584ed065a30b49a58a9286c7250457d8f0102d213dc7648159007206a47fc97a509a6188419683632a1e3f3c0fe9003009a5c5c577859095f7250427b8ec915fe30224a0c94115f52bfe0d48dd31ffe065c79f8fe929ea068c7278afb06ea064257dc1a901092bbe07880ed1c9e523c7414adf9b2a251a56ac10f238d271e20484051fea3fdc1df937a928306a4958921c927336540b0815f02a605647fc8fdd1e022b8476448af844a25a228ec1490e8e147428047d39282405a375c3bd115d18fe07880eb1cf5140e28f87390fa6140c8ec86eb17fa18fa320cb5502fe2a4a281c9c70e72147c24587d30c821c5c906849f127211d428184dc9273127c38b873912712b0e03d807903612b0639d87d3241925ee4ca903f12f52afe36482dc957b1a9c35090ee9577147c0084aa78592164200dc5630035171e8e98bd086a7171c1a983b48ad74a94baf41a78ae215ac0d348e38e8e0cfa324c053240d161e24f85170e2e161c30089471bcd161e24f84dd0a2e014c32488e30592161c97248e38a2e238a324c6490e2e4674263840f21de0f74686832d2c35238e029805f0c42379c06e85870591218684f90690aae56fa367c22f11c61b3c36988611a652a7e33082c11433213446b8a1894ef197cb354a6f81da1172340c6811a1d29261608b088dc71e1c2d446e18d06445a317cca30a120b8c37188590e160d34370862e944b179c2f69796943b1c1c39496c493b3219c3ef89d91921286e39c8717093e1aaa403c8071251284e5588abf154e328c56144e18e6247fc2aa849909c1172e2e5871d0a9616243cf8a13070e1e6ca388a1b0b16344a50dc67d1b5e35f2509c54b0e3a16243cd867d28e256a42e5818d0a9616242c5873293f705fc4fd45cba782145c2e580111529172e2928a970b96145c2c492352782142452b8a95265a2a422e5c5170a4a172c2a5871d0b121e6c33e92352782142457f8afb153e2bbc1608a128b97172c56f872d15fd286642e81bf16c927f616086610d0627f2509d43f2bd22412507c16d02ce36e2505ca0b13de2fd42f98bf694172fbc5f58bec936f05fc6f54237847608da4c2c157021a4e2a4a0c4db09b24062491cb33057a2eba3f8c56b05911f962aa8b3a8f172e142aa8b908d6b182439b87f08c7f124c248863e8847559421186b48eeb084c1a14423aaca108c2aa8b6e8de32dc45bf8945171d1b660788a468daf292490c91a0886310c4489464f873e5c3436b911a8c53179c5b99711159516c653b8bc88593152c1644531a3561762258c12713091136b018e4285a3375c62642c9859215b496081a70b0615b4164853b25260b4454c8a93152a2a5c98786810cba5c8a168d24715322a544e88a82834f14c4164856d05a24b042a485830ada4a4c5058903172a2eb45b58b3116b62e9c512865f034d0b4629882c9089a1b642a4856d2582160c2b692930a765c8448185b1096226dc20882d10987127cb5642d18e0e4a4c16893b9261e)))) (q (q (ReplayFast.packedGroup 6 0xb6a019c02100650156010809480a705fc32e8541137a242c8b0909f06d501463a0964500a23214a6f839700a62cc458f865d00a9014e02985c900a2321402b8b5b0cba1f245ac94db2df2242c5a88b4f22c215041fa849908f21bf202bc74129be0e5c351805700f221acb3b8b9480f308bc60789de80af1d04351823080a70144642964500a62cac5d3882516a9014eb228c3f00a232140298b5b166208bc5ca967710d611e43468b6a80a70144642874129be0e5cb22865d00a62c7c02ac7c9165e536c23c890b164e2ffc8b0909f0ee1014e64282bd104a343c3e48b5880a359145bd8b2300a62dd402887c916f1014eb228b230e824a0c34e83a304622d32028c6871a21008e16884068043450c03d8079036224c402b802100a6008ca53856d0b0615fc27f897319422b6477a84d91b9d008e011822900a224c403d807900fa01fc02a8495049e258c4c789772a222ffc6a2424f80a224c4b43824f130e260c4c7897f12ca2ffc4d14055926211e41ec968712c6263c4bb861100aa05fc3e48f5e8c2301444c1898f12da25fc4c384598d0a34521ecc93100f601e403e807f131e25dca88885712d9008e011854b00a2260c4988079004201f49cf90b105be255c1608d7880470144498807b00f2008c010807d00fe04f4308898308b220040648bfb057a256c1ec8a330af2296222cc61112620084a53879908b1184649887e71c1a2efa114c05100f601e4011807d0c2204f44af89390452250416f4229845225069938583264924e60288983131e4ea432e891311ae5ac4984895a845301444c1893100f200848588957058208a2308c051130624c403c802100fa58d4858895705be0b046bc8583001d0146561914300a1015649c893080a32504308805100aa478453e8aef126201ec03c807d00fe54444ad8987068e24e62a089768c23250439d89ab072e24e453e8aef12fe18444bd494195de1e244a08af5153d25064a08a9f927229f4577807b00f201f403f951112fe258c4c386890e0e2bec4ad8a9f07b25b4c4ab4afb92620e7c11789e712ed2506498807b0046250409e87e70916520a53ed2c12d0e24c402b80230042158c2b287cb031629f44bf897312da258c4bb83e502fe3d5a57ac94107212bbe9e0898e95bf196cb8f4ad980ae014c82d8f1b20a518be38e862e95531ca4ad74a9f846a0b2c34d920e94fb1d041d189aa94c753244e3d375125d26ae17a91bc932b489c47287ec930b0af457e495d8bce55624acc4db1d21250602a80530e760d6c4ae493980ae0154480c6952671228e3478cae90c34ed495b84c909fa1c8423a484b964e2e445c995d9171920d65418a91152a576454b482f96e62de459195d916ed20b616b8bd3001d15ae2b594dc904b1974bb4878d0da63244bbb886a8d1b197c346476d8cbe5d7ca11966a8b6716e43554571976e4edc3b644b18ae21fc21bcc4ff182e127cb80927a83872c6c35482551356070c5d0425597662ebc58d81c317420b043308b49069a1c2c12a924d08f248ec5c58b7d0bce1cb4342942484ab2ebc54d8b1b16da02e45a4870b069a070c5d086750e360b0433087830b96152c833973d071a0de40df91150bce12c412a8633284a1cb456d8b8a89631c2c1a6884b109e2314477967b139a2b621bcca9b01721c2c1a682c1132a0944425884d109e2164462887711de0c24b3d83b92eb204b44808ba916fa4ed4ade83790961070e160866116922a6c388885b03862ecca0e8b6d017209444258049117a16ca410c90315050c1e1cd8b9317221ca488d8921123e247449288d710b2219c3f186e1161e4e7c5648b3d076a0b8c385830724b91dae0bf87b116f22ddc3948683286a27cc1168b39273e2c2a3abd09f06ca1e8c547859f10c256fc8a88a8b14ae457c54945778e3a15dc2bc921a8aef15dc2bc92348aef1e0cbf289470a961c742e587470aed1d0e2a5871d184a2a5236cca91181a2a12324ca97069a2a12020c0ab008116ae4a3833c8aef127c6e3455d85ae003a2adc49f0e8e1aaa295cdb50c4114861158a9e8a0b14ac3ab44f5a526159c6ce44f38e5218ba120c7472b8e07e483286a127f609041f9874305ee052c80d43c589ea1412187c30f09650d8e0cb952a830309c418c947282631b9466840e79412038a066c153267d003e0c0800f1ff205740668ec8801f06040738f7f02be3f740078f0102b23b246ca8ae081cf15dc1b185170262039c7ff8f3f200214b40078f0106564ee47648b97033628821b1c181001e3c0428b832b1d92056c1948fdc82630d8c7bf8181001e3c046ca89491d9205747fc851702610d8e49c81808263003c78080e7188604c47bf418181ce0d8c7bf8181078911be0768ce9189106060738fff03023fe42b990010a5a0d8c7bf8aff151d0d8e0c0858b1ff106060078f011b2a06044a38ec88307107c51341818a12039c7ff800f1e0204b40c1816906c63dfc2c88dd315de271c3b094d7021e06021b1c1830637041c86341838306041c0078c1f1e01060e0c18fdd01ce04b401c8509001e3c047bf85911ba6305457789c7026e002c0d78ce7105a0d3c4514183825a1424073880b1056060c7bf85911ba62bbc0d741839fba060c727881311525624801880f106a003c780816701fe0c6c20f899b144e07f410f8fcf1f7e013418194c9297a) (ReplayFast.packedGroup 6 0x2a641bf890b20d22444462891311a2472c1188a9b1526027c8a896c9072e2a0c94e8a850e1e12c454886790a0e2a5c324967a8a0f0bd43c3873b0daa57fc1c1823100fe24dca7344b18bd244bcae881e3037e309c13d426588922a641bf890b20d2244c46b823115360acc2588a930e5e1a248a896c9072e2a0cae282cb04ca2a5432e86ad1a1e179c2f48a9713d22a42258cac70f0e112454c837f121641a41188a9b073a5b2469a873105ea0e3a04ac2311536112454c809515060dfc48590692d92027c11c8787094e12c4339869512f912c61188a9b08922a641bf890b20d25b243988a8d1226235c54a9559054f179c97894e6812b1e1c4e5844915320dfc48590691226235c468823115360bd415883a120f64c24549809f234209c413580a7152a575415392e30cba078c5458a311aca44bc04a8747152e1b5454844a788922a641bf890b213e41a41188a9b094e56fc54344a788922a641188a9b06fe242c83484a725da2a0a253c449153208c454d837f121641a48c284b088bf4e8c54944498a961124540845f094e1f3c2e7879d0e262a5416086d9001e0ac416b44a78892117c2538a950fa249bc5408a85152208c454d8a970e525b3c9f78a830bce4e8c64e44a784622a6c54b872908be2a14385844915021a0c33084a71522176c1c696cf0c920b0454194250bda12c61588a92894f117c542844910b62a02224c67d0a96112454b972904622a6c394845f150a0e24543859f0c5d117e22f89ad150111c692a894721c5117e9e0824908be2a24176823115362a5416089ff150e0e1c2538471152e1f3c33844a7870e17442c190a288e31d2454a823115362a4441a847117b1117e540867b0e4a1534a06845f152911c61cb925e88bf08c454d8a3f13fa2a1a1bfc37f1512199c3c8853d151d0dfe1bf850687e3149c02a438f952e286c546437f84622a6c1c78a81251e11e491d924d06fe2a2c2f385ef15190e3e8448a852752122c54a40dd8e7212c406e437f8e1a1c1c5489239152d08c62388a99071e2a0433483010f961f2454a8a9729b60b04383891311ae58bc54982310c9245741cb8579250508c62388a99071e2a0433483010f962a5416087c9152e536c48988d72c5e2a4c34e873d0f0a0dfc5438231150616a4049906505da0e9cb22886909420fc400d437f88e22a641c78a810cd20c043e58a9505821f2454b94db1226235cb178a930e7a242c8b084cd11b22a341278a8f07460fd41bf964d02f258cc545438f88e22a641c78a830e82129c542870f046a1a941809645074e15442b18a8d0f96159454a8a8f1516197434297ab0852244c46b845f2b8e2a4a253c4a715121e14352898108661c9417686ab2bca015a253c7250f0a0bb43558497151e11c454c853d25fa242c8b096ab23c50e3e547830108e22a643e587c9152a2a5c4e882bd2ef21a1c29e89d515224fdc5444301871e15943288a950ae22a3430b8a970e5a129c18085e7151611c454c890328ba2a0c54386930ad608bc5428a8f08521b3c459866915224224540465188e22a6430b8a970e0e1974328944111cd19462388a990602179c32846178ae20c042f384711532129c2458a9515162a3430b8651aab2208230bc5e708e22a6447488e722161f7c4a28a930c0a141e4f68a9089eb0af400744a7871e2a2425385068963127c38b91fb0ca21882253c38f15160c042f3855109622a5c54784711532199c91891f50e1a22c454888d7094e59ac54a430195160c045448571151a13d4258c47115321c1c25845718ac60e3a180c38f0602141e2b18a8c86030c0427ad1d5152d0c0639684d308e22a6491d8a910cc61c341c7877b0a922a3c24c83010d3a492c2458a9509ea2a1400887250a92348c243801a89eb11c454c86630b2a290497c8a8686031cb43a484d3152216545458a93193a0f94bcf9055119a23441ff88bf0ef224143928301150912c6b998a8e871f4a4c54984b1071e2a3427a87350e2e46042b89101151513d61c78a8d09624a4c5498507152a1d0c54583e509ea414c83090d70c2d1d0e2388a990a0e2a5423d8a89152e0e3c54684b124662a3a30bcd211939141e2388a99152e1c1c1c78a8d09624a4c54985ed20c213d423c8bc7151d13d65468a9315164edc88044b189622a341c7d419152a159c39f849f25262a4c2388a990f0a458c28b89472d5a366427a83df21de2a5c392861709922a14466853b0fbe0e3a258ca8f0aa612c2238c7430e822a3c9f4867b1512109c33a87c529da152c2e5867d0c7a47243de89dd151615442b18a8d08e22a5c8ea89bb083e33dc1898a5a88e32a0416086a908e2003c549850718c512c6bde8a8a804300842584241804209023f8c0210fe123760108aa6839f00840e741a78042069a11bc021046d0b2601082c8814700840514825804229423f3c0211c0d122601084888f33008462743ed80420fb23afc02119f11bfe01086fe8dfb008446e46a38042294a346c021144518460108a7e8b7f00844a7443b804210ea2b6c0210ebd0f5e01083d6894f00842df44358042269a1ecc02113490bde01082f6878f00844cf436b80422672178c02105e10b6e01094e285a300844cb424f8042264a114c021131506c60109176812b0084253407f80420f1a03ec02112f101ee010843480f300844ba40578042)) (q (ReplayFast.packedGroup 6 0xb3c280448781260e8c12790828893231445e872527da1c0450043f38afe08a21dbc2ef0f2506960d2955286e71c2c1cd834d10a5095608493ba84a7196c6754245893e0de402f88608453161416441fb8756094a0d5c5f313a9060650a871d0f06060463286f5009247da0c0c4b1045201269e08a152e821c7456d9309086606040d4804904aa168c22481ab162e361c59741ab9c0a06a42d183b7164e2cb45818b1d164a1a0c330885b0e160d344e48b29284a4fdc590404998261e743e78049283a1fea0c0d30927825d045f383f30cf65f2c50a974127824c2416b844917f635e418e805f03560dcc1cb83f30e3a10cc56d82f5267a172c12a85a304861ebc48e913b03f6421c1ed818102620d0a0fdc2d717f61c7442581fb079611e426383c3105e125c7bd84290a71090e23c842283f71e0c0fd86650e8a0f0c2598ff283f727c449091cb11ae07ec4198acb124d07ee5a18b1520f22e6a0d5c4490e3a10cc9e0974126120b5c17a8a1504860e0c37f82450356017c7028d7921620c740fd4433874610ca1f9c44927825d0498482d715b6285424383f30f8a4bda243d73d1af10fce5e98aaf0b621e943c58b1507e62cb217ec4a305fa1aaa219c75f15390fce348866a867f0bd498483a1056256f42e0808f2292531c19e9275067d0f46160888b037e50cc1a483b32bd221da1cfc38705de2802183c7e516790bde35482c10ab9070624f87170666063a0d6c439094e0f0c00bc017287906ae38e85cb0fcd036e1318932802f26b400b87472fca011e02f9162802f0bdc2a689ad283a10e400b84a70d52121c1838423089228cc4da89f900be031413880c90896011cb5981ab1e4e3d4473a8ee71e5e3cec603815301b63cd493e83d11ec106ae02389f9194e16241cf81ad032e06ac7fd8e9520ae3c546de9045057a0b140e084090fb90e7e02392af10f23db47cf8e7b1de633647bd8207081203bc0e081570fb90c1e1c4818c85ef50f41c489ad089206340d4854d283a10e400b8683094e0bdc18383f30e1632941a68d8d169a0e7c58f43f38d521dac59a43078d520c1c5a842f7972637ecbc4858f1ec5005e17b8d8907e636244d68283283a28d44c88b9717662d245ae801717510fce4d6941d16662ecc5a495b716b90f0e2bb856885ef0bdc6c48b5c85ef0bdc2a78b4885ef129c17f87a106ca06342a6874505ee172c1e197cd093e15dc53643c3884615a428342f7894e15343a287830786419452583f308660bdc51e450786ca0ea4b538f4a894f11e4253450594763a846d944b18b96498a253c4a7135a2cda253c4a7071235ba253cb6d094e19f4be58b68894f1d2417f84a71562284c6c6839b0a1206a4164871d09e5129e3948683169627cc0bf8b6288bf0c9c40c442f8ac213f21cfc557144a33021c7c68313290dfe383889a86e359142be8902860b1ca43838d5111fe23f49a288670fbe41a47e2852d0f5d09960a989bf028908c664b8f7b01e638c205bc64d0c8a03f4464409584622a6c2248a9906fe242c8348265152a0dc45418095152e0e742ec4095854e0c14549844915320dfc1188a9b04ca2a541b88a830e8a02545408513150e1e1c17a82cf0456244c42680b7150a280c0df885c816f112454c837f04622a6c1328a9506e22a0c04a8a810a262a1c17a8787060a2a4c3a2838f0bce0a9c489884d2b7202dc54881bf0e2a1b5425585c486e30e3c2f38370871f08c454d844915320dfc48988d704ca2a5404a87ed15010a9e1188a9b04ca2a54341844915320254540837f1226235cafb82a7060a2a4c2248a9904622a6c1328a95012a2a041b88a830e322a1438795b9152234341a4839d22b90dc6182845e854f112454c82311536099454a837f121641a454b96db144208c454d8265152a112454c837f121641a454b85d9072e5b6c1828a930d06025454086691226235c153824115050a9e1828a9308922a641188265152a0254540837f1226235c15389cc860b08c454d84491532099454a837f121641a48a883970d060254540891311ae0e742cf82c10fda2a0c3c3907b1a1e179c1ca8a97120e438c3b7851b0a0909962248a9906fe242c8348231153609945418691060a2a4c397839d22310c161328a8308922a641bf890b20d208c454d83050c125b3454b430584622a6c1328a830d220254540844915320dfc48990f7202a078c1ce91da84cb09945498231060a539cb7c8a56860b0994549844915320dfc485906904622a6c1828a8b2e9a1ad454b4305951e099454983052df22a32182c44915320dfc485906922c208c454d873123ea2a2421787af15da167a132c44915320dfc485906904622a6c8c282310902539a04ac26515060254543844915320dfc485906904621d5c54d4265812a2a1c253844915320dfc485909f20d2244c1188a9b073e099454a865d0c9e5b1c36d83710a5e2a3a132c2311536112454c837f121641a404a8a87073e34d454b909f11f62a144dc8a910cc6095a04ac265012a08e43c3838f152a19ccafd827b070a0c1454183a10dad0c162248a99150a1c3c0df837f121641a4488885904622a6c1ce96c91a6a1b6c398809f152e0c1454689190692146c68690ec871f0bd4132878708922a641bf890b20d208c454d84b111be2a0c1ce96c91a6a1cc41c744b184ca025411c84a70892) (q (ReplayFast.packedGroup 6 0x4e3201ec0631a7a21f440a8885106e007467d803d01d204a4066403d81a6337c01e888700e236b400e8cfb0096016c6448075020a360c1068201041e081c6cb8d6d1b76356c2dc832f15f1041600e8cfb0096016c443803d00ea07f40388dad01a6337c0b885be819b033468b40d390fa02ce40a801d187a33ea038c0631a7a221c409801d19f614240388cdf021a30540d0810480e3165c00e8cfb10fa22240978da9007a221c0318d3d00e2345c40a87ff110a22ec41b804b00b6034c044816f1b2e02cc6dd812900ea0824101820d1ab635b46c181b7059a0a0c14a8cc3129a003406b412f89b63162094c59b0b2a01ac07a80f11b06327caad87cd0492071c6ad40d390fa018c0388d170796034c64f81290a12232c15741298a120b22069c87d00c634f40388d170a1221ec3fb80d3020b0b246d840d381e214241e5853b034654141578097218101c640a801d19f6016c99f4063910a210c031806f8b2e102420584031b5a36ec6d48175020e060ca8b8d6d03fe356a031c06300de36b2031c0631b6e15f46df406390fe228400e8cfb00b61364287404d84420462012c19f0326068464f8d172b0636c2005c0390a1e471c45088a50016202c8b9834b026d007602d801d1ada00940b483291b4a01c46d380d319be01340fe8205040236ec6c181b1020a03ec0808d3d1986327c0cf828b13c501360388da7004a013410e80631b06046620b8109003d018e012804d043a01c46d383291b4a105c4cd83af1a7901362cd8597003a35b40f4883d215e01c46d3802502d2018c6d685951ab630dc124804d081a36ec16882251b061acc1268c9e809b166c2cb801d1ada07a441e90af0b2a356c61b8025064a034c190884511aa210c66f803900e2369c0b4804d00b61fa407486111b7617fc2fe874905865a7c6c140d380e2369c0128331064a32242594071804a0ca46d28169003a35b40318dad0b3616642cb8595081201c466f811901a608141008dbb1b060f3c442887d108622240f6828b198628b420a8da907d6134c0a6407180c636b42048025065236940b4801d1ada016c2cd85990b2e01c4442887d110e210c444881303d207b4102820105060a2c6dd8d83198628b407d841524d636a468b83e926fa11548db8c9e804b00746b680631b5a166c2cb8d97040607a441e887f025200946d341299b2e00746b682030b36165c0f4883d1016018c6d6884511aa02cc6dd812919be2fa4857814f1ab604d4ab6802d0052013402d812f02ae04ca097d56d0b7600b401480390b3616642ca812f0fb2062c68b93d702fa05ec60e4135aada00b4014805b026a055e087818b1a2d053e2cd859506060722094c0631b5a365c2cd8597003a35b410181e9108a23540598dbb191204640b280d31b4e04f420d8819061e087c2dd873b2a6d034e2cd8597003a35b40f4883d10fe018c6d680258b3216544fa401d80c636b464485990b2a0cb419a833b1b2e00740b284b31b4e10241e78885117602cc6dd80250b721aac24f8bd0804b0cb400e81650232206409e401d866e36941968d9706760cd40318dad17d2007446980251b4e02cc6dd821908360eac1d68d831a7a059c08280548167165c2ca874f042210342ff402580c60cb419a833b17d2337c01c8d97066e36b4644859b0b3216541e58409079e221443e8887106e204c0128d5b036e41dc8768ab32b8a1c8435591c100ae034c04b8da9009e1f5c087818d1a2d007666f8d971b5a32242cc8595101642bc43f80251ab643b439086ab003a27d46d3401d8e42365c6d683db095e16ec6d885db1b761dcc3a7801c80e316642ca83ce80df16346df40639912162c69e8063097612ac5728333029e365a031c58b1a7a018c66f8c890b36165c2ca8da700de02cc094832d15ca35b425b8db1034201c40f4883d101621fc60a859302164e0c6d441299b4e02cc2c58d3d00c6337c2cd85970b2a365c09481571ada07a441e880b10fe4f1c2c98d171b5213b4a744157866e053e1d68da4825332241018211041235b46dd8d5b066a0cec2d940b3824a139cb0440718402360c3b48dbe80df162c69e806319be016c644859b0b32165c2ca82ff0e4a2fa41968ae51ada12a46d881a1026e2024407883b110607a403983ce80c7018c2c58d3c80c7017c03187251b2e32241d68da5095a0cca031cc8915c1016e644805b1a7a05640b0815f02a6337c6d68d9715c233ea02dc06f0b36165c2ca805b1b5a05740ab816319be33ec6cb832d1ada07a441e90af00be0bfc18a80b280b7018c02d806f1912166c2cc859700e233ec0a8815519be365c0a78d6d03d220f485781291a2e04443ec809d0136330c4e58c9e8253166c2ca973f11c204a20a7c07119f605546cb815119be053c644832f0c7504a617f80b38392356a038c06300b601bc2cd85990b2e02cc66180710216048408c8d1719be02740ad87d91b2e20f419680f983d235b2038c07100de053c644859b0b32165ca2d938321ca134c6d483eb111a210c0f48128816701c4037814f191216642cb80f90166516c9c190e509a636a41f5888d108612c4094cd6d065a0cd46cb82cf02b6337a059c07100de053c2cd85990b2e00bc013814b01660464070828319be11540ad8d97065a0cc46b681e7108a223c1f48da9082622bc09444b18b36165c0f444a7928e) (ReplayFast.packedGroup 6 0x742f88f46803b004c0b6800b002a13fc0838a6903fa130481784d31e1a5cfc374837922c63a2423c80eb0006075c2068bdf104a40e200ac57b0027004c3f880151cae33842b990351f2e01842a8800b1e1a054c817801d2b263d1c1b1954109a6136c21f902d09de40aa00ec00b1e1a3e5c0a98dc3003a3a245328099035e20a441587ff14d60364aa480bb084a1a4c220822b0fde226422d840509b6291a00ad0351f2e0184009800b1e1a054c2b9902f00620d8c7a380a7199e54ec21c902b079a102400a970e8063004c2b9902f206a3e5c030800b1e1a054c02584d309b640b42778465082240ac1fb840900620eec8ce87250e2e1c840278f47199e13dc8648439091640340478a610c4a077c6f2404f9f2e01840058f0d032e533a009c8dd0a2e3e5c46e800b1e1a054c0278013005e046ca9e951f1e8e33f4744845508dd004e46e804f097212f481584bf02e204f4032953d2a3e3a2422a8067002633f404a4067a06a395c670957280cb40dc0328ce1012901960158103019611e41ff92930485013e46e84b9206a12f481584ad1f2e018481b800b1e1a40b426f83631e8e046ca33804f199e0f24009c0a705e2004a027d03500163c347cb81531cae338449f843f18a9004e05381032c1e333c019867f046e122c0c481bd2529002e027801300160ce419880728017004c7cb806102d601946e28071035e01bc415880b0016004c7cb93c700cd01c60b580131f2e37140ac806f8c763b5a033d4e91e8d0196005801329d233f2030c0f100ca395a005c0130016017628b88dc809f019c009c0610b16059c0058dc50b0a013c7a38949024249d498c8e571bbe40bc2c28ed702ba1324012849f07a610e41e3847909fa559c0fe955d0b9207c47448fd12a921fdc406883f0266004c0f4404f8b0a37140bc804f128e3772027c00b0b0a018481a90370b1640bc6e2804f025a563c409802511720172030c58b205e002c81b8c431e8e516c195802f024a3b5c2c290351bba563c40988b919ea017621c8544809f251c76b400b8af6002c7cb806f1b8a013c816805d2f4a0ca47a3902900ce026c744806102b22b8476b406185f60a2c030406780de0a9a02ec04f205a002c3b1804f205a02cc81780671f2e002c038806f00ba0cac03a40b39f2e40340af804f205a002c038806f02d653cc7a381af10521ffc04d8e8926761154a8f802f0299026e2098473005e5352027c04f29e63d1c04d8ed7021e3e5c038806f0ec1026e005832a809f002c195902f080a3e5c0b0804f001601c40378ed700ea5e947a381af1056202cac782c9206901d676b8075205d021e12482f680eb3e5c01c816119ce40341018fd1066e01ce3d49028801701d403984eb09f240b47cb807100de403476b902f080a3e5c0b084d3001501d603a808718a23d1a043c0731dae13ac81784f9205a1014269806f15a901d60378f9700e2134c27584f9205a013c817840500e60b2472b8ed700723e5c8178161206a471c18587fd03fa0ca4815811919dd01ce6e2894680e303c40768e57291e3a22037cdc5128e3134628808680cf016c9bd40659b8a03d40768fe91d12018ea8d92ad0cfe111412f8a09052246da030c32d1fa1016e2028409205a0efc815403d8e7e458a012c49f10c100760128dad00c6007467d805b19be0434030803d1b4e012c2cd85990086205c3ec8065012e54ec64f4065804a007467d805b19be202c0d282291b610096012803d1b4e12d46d8805b19be007467d858b0ae634f46db84df2a3a36a4076935f08d2330a012c05b19be007467d858b1a7a00943fa405b807a369c25e8dad00c600f46d3801d19f613046d88065193e016c69e80f10346099202dc03d1b4e019464f80671a2e018c20b805b0b36165c2ca810702da5cfc02a82ff03fa01bc6ad81c9106220e441d88a90a1e10346dd8cf303fe35b2037c1fd00c6018400e8cfb0096016c10f821d043636ec6cb8d8301e636aa033c06300c2007467d804b0b361664088809b0fb2205c0214065807a369c2608db100c6018420b801d19f6012c2cd85990b2a112c6678d170222019469e816d03aa0b6ca9d93211ab607f404b82492ca9018e269806280cb0d8c03680c280c700f46d3801d00c633ea030c03d1b4e007467d803900ca019c0308cdf097a36b400184d300c7136426d8db709de36a201ec5990b2a00f403189f51b59018e01e85990b2a0f3c20e80711a7a05d4083805503fa018c66f840b080601bc6dd8da9107a2094a8b90af1b2e053c6ad407180c6337c012801d181233ea031c03d0b3216540318dbb08160f3a031c03d0b3216541e7842102e2166c2ca8073080636a41688d8300c634f40378107107a0154a8b90af1ab607240e382ff0492093418e8c9e80c705c41688d8300c6330c52283b11b2d018e0b882d11b06108400e8cfb00c615b45138d97180a35b2031c59b0b2e040c64f80631ada0a1c40381e680c7040c64f801d19f6016c2eb8063090a13143b28dbe80c7175cabe8bb70062134c166828318d2051201ec88510fa210c3ff803d080201cc204840b080636b46dd8da900c6360c0598cdf00e203f40818cc3193e24a4a938283050e11546b6957d00620b32038c59b0b2e05c451380f880c700f42058dbb081236b40318d3d110e204c00e8cfb00b60b440b88cdf004a))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe5ce834d167d022621c8073017e06a406680bf035230bc05f81a901121cca017c71d00e61e0c62f802f082e04c2044c0730e3a1e6c33790c90112023c27b80bf035253ac95882df01090336af580d114b102fe21c80d3017e034c03980cd09ee432438e94eb18ee1e6c1ba866f149d033621c80d32bd65f4c06640d38872034cad48732819b3ec406680d380e653ac0c08c76819b3ec421c80bf80e65cfc93796150b9633da017c073027a00bc2518cd680e71c94b8583870f3619bc0398b57017e01cc04a87250f3619bcb8583870e3e06344fd8b66817f01cc392879b0cde2e42039c0950e4a1e6c337970b070e1c7c9cf80cd031a02fc16080731ebe14fc58740cd8e3e4e7c52480950e4a1e6c337970b070e063405fc00f0c3a2f84b028732817737248218403209902de0728699119102ce09f87d2816335c45dd401582020052009c1090025010655c8040815f05d4507409b8816082a04cc78705f901d624f851c805b0be40168121068101c63a0843c80cf06a4551406595ce2f0202cc6ed23d5013e3728c8280970f6c33b9469078d011691d8b52807b158c01e40379a4a0114654893b15ee352c3c3878305a6469401b40458b1e37c2021c0052a3611e49b340378626340c6c540078a2e0de2002c04f10be00140278f2517ae010c1898f41006e001c03382952211001e01b8005009e2f5c02183131e820c6479682091e4a34944a380071eb22f541d88f3901f6085414a8745299500de002804f17ae010c1898f4106323cb46928947006e01147ac40379dca3ccc1048e211e4a03c40a9804b006e001c07e9229050624bc41d87dd08020384914802b016202bc03840079c423c9407880071dc9010e0028e211e4a03c45eb804f1a4a251c7728037008600ac01380b1015e498409e8f41012205c47ac805900ca001c69289471dca054c6e88071809634940508f552a7a0fe426982690baa0c2c32b8409279a3d3a032c04f000a2f5c021802724c23d0402c813d02e23d640448e211e4a03c469289471dca0194033c3b11af1019614a80e5000f115400384691ea901661018209041a3ccc79687f91e71010e0028e211e4a03c40278d25128e3b9401b804324c204f47a0808902e2037c7ac80590406083479982951e71016614080a11ea9010ea9c804f021600147108f2501e234944a38037008601162c48f5e80873d747728f2502a6012c7ac84d90086206c40f88a910e203f414080e11eaa13fc22a848108f210140ed8b3b16c201642af8b8522e617b4395834f0e161a2432f82c528490016027804500ea2f5c654800506264984013811f023a01943ac87170b3a07ba032c9cf0646037c38e8e0e800b01d45de80710c86191404d800480c3108c2b489b4800b01d40228c231af2083464a804f1952251c0308155022203f491480e105060a84015806700ca336c00280b30ec6559c26985c926d6050a002c1472b420014420406580ea013c654894700c2011407e80e1012e009c6118c951af20554088804b17ae05c409e831902820264032409b80ea013c65489470136013c03a8ca9177a01c44a3806102aa196402780751952251c05b845500c20444022839708d211ac2408479016626d426f8b6117162dfc0a18b850a5e206c40f888111520784221889120d217640ed8b870a4a336a05bc45500ea018408887a30aca26d423480b309be4ccc0a140b39f42065472e409b88d2246c3994099841200ec40b881b14d645cc2008099092a10e412c83b11c5d026635b873280e301c403a8ca90d2e0112038c04500ea32a42368a17016e2822037ca391721011604c807100de013c03a8ca9013605bc1898217008a0c5c62f409b80e201bc07e809b042a0a5455f409b80ea2f8a04cc04f10be2f5a038c04f10be013c04c8bd706262ef418c80650412019c65482ff00de251c030811100e22534a6083ad103a1d2442a8843106e07fca64856f0b921694a588fae8133013c02f809902de0cf204cc04f00be01d4654806f027a047c08e8099067a1d644e74099809e047408f802700ea32a45eb805f00de038406f86a7067a1d643bb93092dfa0aa203ac85f009d01ce583817f161d01c60278e59032a217c7cc406f809e217c39940679c123dc2032cf6b032a38ea030ce13032a3bc202dcc8d1729013e400858f033100c604589b2804728248db400b8046002c0308f96801715ec0054015986214dc12f893280271ae4571844504dd002e011806d002a40bc0058f0d00263b5c08681511a3e227a011c00b004600c400a8d1f0af6004c3f88406804700c40118015205e002c786801319da3b5a011c015205e002c78680131dae04340a88409081a016c8159039004620940a188171016013c8818c40809f539453884471bbd00c6018800b1e1a004c3fa8ed68063002c00a8d1f006215ec7cb403180163c3400987f31dad005600a8f9700c2002c78680131dae04342bf90eb2069005604a858102ea004c85a8dde8027004c2bd80150016162c11494ed1a3e40d400ec2a7171215045bf40158026007428b80152e7e1c942c2927a802b00748158517205e10240058f0d1e8e005405f9036803b12f4005801509fe103c1df80131b8a007472b80ff0982112ca9d932126b20f741bc8029004e19e41ec8460803b002c00a9037205e134c78684c1206a) (ReplayFast.packedGroup 6 0x1b49e981b3036a3db413392d080db20f443f83bd014601340898fb300da164437b83cf04ce169c7b640698d421a6c353864d0c7a028c7d4806901d2353c2088abd07f20ff42308f9f0776134c21c83cc812f006408985c92f861044031846707f200ac73d80ef1ef6013407e8083809a03a48584063803239ec0778f7b009a353c00a40198032044cbe1804d014a0a0200cc04d1a9e025c0418019236e118c03180c118fa33fa060d1b708f24c5200cc097009a02940748d4f0272025c0268d4f0caa0062041c08300c701346a78062810701340418f9b295a025c02680a501d2353c14f813881073dec02680a503c6044c6a7839701821aa407a8f6d043a020cb82916b2a9a29ea041c0a504e646dc041802308c6098464c40c19ef60a1404b804d014a078c08980c1010617841638bf481833dec142839703c6013408982a9046a08f4aa68f9f057e03e47c989a11ed9025e07b804d8226051402680e70d3a38c431f823108da52fc7b9829b068a5f0c1f9925b136a03a407180970c9618f40358d4f1556567c16e82490872086c0608f6d09f61fda073ce31028a013431f8231022603a47da8589028e5944073873f0f860a641a284c281cf044c1188e310c7e05140268fb31f6a4abc3e480e9028e3dccb28813701ce1f141f9806900da01ac0a697c318fe318428a88a7117617fc2d2870d029e11e4267923118cd053e92489b501f50536208938481cf039c7d941379f662eac073c74f1f120884a4a9062809b04dc3a48e310c7e08c40898fb301d2353c7da92af028e3dcc0738f8908a2088412482dd05060a6cb0c814d1302096c20c8f6d1f4606d49e9883d108a42bc454959b03b63e7c0268ef2829b044c03586532f8605349b488a6829b01a4036851481cf03a41188e310c7e0fcc09b83491f6a1624089968b26a2353c28c8299188e52544da82d72616086c12481c5075258d411c813d0702009c13680e6826f3ed41188e310c7e04dc2888f7308a23e2416b828300d657bc7b681b503ca211445481131f6601a4036953f255d04de718863f04620fcc6a78fb50faa19f4b94825d026d051e10a848e828b08c40a1c6c91f6904fe05282a3053a2fe2089c113027e3dec11880ef255a39ea09fc1130875045614b80148227044c31f8e311cf603bc07e8f7a8227353c0898231022a46dc236846318fa3e4a08acd4f01d2044c1188115046a04fc49982a515a104fe089823101d21d7208ac3f3046a02946a78115027324cc0654115948a1a8485985908227353c089867f022a04de5048646822b1b1ca7f82d08227353c36382d129fe290c231846d0d8e1064111841f149a4b2c14a83ec81fb09ac7c940f581de39ec1598231014a03d4a9d8f9e81eb3dcc0778e7b056608c407a80f904924ab207ccfb3138e566a07acfb30b4e102c7b9820705060a1c73d82b52b3620e446a85fd0b920d14be140b78ee22d3a045d03d05123a5a027cb8d02fe2d4a006c73d0f0a0e9c83281f927465994550804f2cc61c0caa84003801615e42c786bf0d861b2424386e30272022c09f88f7065602dc67f80f901fa003407a8ad7041e04dc802840d09b2000a006ccc914f243747c28eeb1a6e39e469d8f8b081a1364077896f170e2e2c92987eb0e9a1d2c00681150226200c47a966d01ad03f604581390dc61b24361858f027e23dc1958cff01f23bec7eb84d9140a160c00e8fd881f303e477e8fe11fce1d3c9df40f987623e3c09b80f9277d02de3c3921901fa2b3405b413f8926124409a413982720d8409d88f68273022c1b586190e3104de7768f031df9022e177813902e20dac177858b011605c409b841d026a162490e4137826e16fa09cd0d3064205dc10e836a826f0884413413586ae0d6402a41338be6323a097c393001501264a38a58802f11e4097854d02521e8c9e08017069a012200bc129025e15349e087a3002e012659c8b43145610a42ab974d0f6206b4490891d166a2c1446b913b009244c200bc1290f461c2c3b581330d1e10a42ab974d1982247489d804916ae0f0ca1e8017071901262f3943d24762b6c024817928522e142f98b80826719ec3d18b77169a06b4585885b2d9e2dcc591871b067d04be0948479025e0f9c5a38b7b069a1c2c3478cc10bce48ec5cf85f309162eb2097c479025215046a4930f10ae0d1c383891116722d3459188c5069a04bc2458b76825f59ec1588b74825304a45d888ad170e215c5bc85610f4604bc098851718ea1642098c0af18d504be2b08517059201d463541298a962d149e08bab0d0604a45b489c9170e5f9456d8df916b215dc4f98727008d04a69e08bab168a1e8ca1e81ad071a2c5c1608adb00922e1c0bc95bd091a5c0c4f58639108e482c5ce40898a960224a388b68824b03844dd411faea6025208eca0d0129046e24f893c8233150404a410f93ce0252086c3790845042e8ac895105190426b538b5c820b0e44005410199ba132207dcaad29262eaa07cd6a91f1d03ce4b88bb481e3038424d40eb92b239c2070c493092201f206fcb1b161e155458640d9a476179c34193e32db5034e1ba804881a3286c1868620818f1cc424c928b12161e44313862b24e503163928d230cfe1c9494a80c5047608dc09c87e6818b19fc94a827904fa074c06280c700ae10d2066c7351a550226044867d28bd)) (q (ReplayFast.packedGroup 6 0x2cfc05f82b10e162b2ca1240678582019c05f8b53073614c2034cb3f2d9e2ca2033c85b0be60e3c59a40638cc2286200fc747003e5f9202fc73b0652171c460833280a346ac3d74047972a0f9c5da4045801a1f5201fc045012a00fc5d9804700a22ec42c180630cf6017a022c09500ce0112031c095008a2d64031806796d214fc5c9406380a22ec401f8bb3035a27f458b404580a22ec40228b690cf6011c01f8095035a2ecc2c18b1713fa2d6402fca3f002e2e4a022c04700a22ec42c1803f176610e404a805f162e297416089ff2cc22d641c3804480bf01445d8803f176602544d6804480a31aa4023803f0f121f52023c047168a014401f8bb3009a2ec4354809500160e1458b82c1001e581c5c988ad10ae2e1c5bc856100b901465ac803f1766011c5a2804d176202546a48b92809b152c0394047812a00fc5d982ff008b04a45c9403f801a0c045c980451762150401f4045801a0224180403f92062744597403da4b6010a019cc43068100b6b0a80310c4500a63c787910da21b4c316803f06dd007600687490faa1e0c00e97e50b521d1c00fc577008d00760068baf170a02543d98b908037467400d80330e8a0734aea401ba33a0fea006c01b0f96160c3e287c9012a007400f802d0afa1ee42b28563005200f42a08b93164e2e445b88b7f0e0e1974bd5868506fe244c5c788d7001900f60c68ac51226235c022803d00dd01167a48f431e4a0e441d783ad1e723d044618357267a200201ec65d005237e40bf8b2716e22dfc342837f171e0036ae383d7001900b600f8095003a006c3e585830f8a1f24b22818d00522cb45938b2f00a205fc2a08f5d08b20fd2014c3990052197402989d9172621d4693402980de22545c8401f80361f1400f96452c86025400e87cb0f921e145d88bad00a22cc411795b700b62e541b68b4710da16a43f086c51711007e00e80950f8a1f243dc85650ac62ec45bd8b89172a1274362868b168e22d45d382ed10de21a4b3b8b30803b006c3e28b5b012a006c3e4801d003e19745ac8b4f29b6244c48588d722c200a4b588b1e80531d041d3964d169a5d4c5a8401f80361f2c5ab401d80361f2c5ab801b0f0a00742d48b34803b006c2b19645163e0af434387410b061f2417f8277008e179c5ac81ab0a2e0114012401b8f8a160c1d1801d0692007c55282f50f961f243c2802925061a742ba802d06fa048497d913726ee02d4048801b06f6195c93f8679072900b63c28aa5128e0a340fb80770e821c945e8809108661a7401684c880531f141d1801d0692007c1468aa505ea1d043c2803d0f6e00a4035821300c60e92014c2f506fa04840149317016a497c90888c7072900f63e283a3003a0d2400f828d154a1d04b22962b00534bec0479092803f0a3455287852cea158c0a589472bfe4a0c8ac962b2bf24ddc08582130c7a314410a827b0b85007600f82ef074600742be92830f0a1d0404983712c5600f41a08029218100f61778a071885007e00e857d0f961f143e4837122b258acafc863d00625904b13839502162a941468c5103750076026801f0af2020c03383a325061f2c2c187c50f92017ca3390c9226e00f4048808f07f6188c03f8b83170e00745c285ed2039019e04183a30af24a0c036801f009a1f2c2c187c50f92019c141823f0d4a444c96e90ab00d21b94ba483952be62f0c12480fb1ca6187c742406781060e8c036801f0f96160c3e280951786367cba48be31aea019c6b996371cf215041448b26810715e4b15406d8af201b4b15407f8166405c78484d71e0901a620f918b2482188a016c7410f0a485c93f924b0b6a16dc55c8a9d024e0f04019401f8af2013403487c90746418c326863d25065914b1582f50e8200b44e78c5d031656f405383412d3e3a4c00f4069809a57e43e28394809b01342bc80692c8a0e8c94e87cb0b062f9c16b80952c1e302c1898ae880d301a43c2806b154901b6b22807724b501ae1778947063d01a602682ef07464a7439287cb0b061f243c2806925061a7439e81cd217e5dcc2ba812700fe4ddc8738657063216f4264406987460134031821300d21ed42b1827f11b101a6109930721ce0c441464063ac8a0e8c94e87cb047e1a94b0681d12bb60c642c185750f6a236403f84c90b7a2ad2026c3a305de0e0c94e87cb0b06193417783a505ae1e1404a8be7186235e2011cc2b012900662e5854b0b2205b4017401580d6018c00c8f73009a03a46a780150c7a19340118e7b01de3dec10a82dc802b01a40268d4f002a3dec0778e7b2a36036c7c9406b80d200647b9804d1a9e08d40358e7b01de04547bd406b854624cca8d406980c600647b9804d1a9e01a473d80ef1ef6085408a82d880d34ab4026406380323dcc02680e91a9e050c7bd80ef1cf6029403180cf027e32e2031c1431ef603bc73d80191ee601346a7951b088a11ec4cc91b68033006473d80ef1ef60134031806916023e4a034c0191cf603bc0a18f7a80c7006473d80ef1ef601346a780630d821ae416580ab0105018e0348f89012e0a0c00c8e7b01de3dec026806b01d2018c35382271f3e07ac42288d500da5e3c7d4406d809a044c7d9874f013656547b64069803239ec0778f7b009a353c00a80191cf603bc7bd8221050601340898fb301d218f4353869b00d23e8c1f982271f3e) (q (ReplayFast.packedGroup 6 0x2f41608661005e018c04f8b54805f0e740174077803602f403689ff0d060b043d38921073a446c398800500ee027c00d839d0d060b043d3892122361cc40028b8900d301b4b7c806880ef30645aa96f9183501b6115839d0b2a1984341877d2d62239c47288db20d22144bc08457051d01a63548283010e1e8c022839d0a3e01b4490806880db0a0c04386a9008a213446b95c90fda5a54601401b803601b403b907b16a501de03b80050d52006c04a800b0b060b0412482d71fc6020c5f8854117c9020e34182b7109e23bc88b40778d52006c04a800b0b060b0412486e111de1f8c03b82831ac60b5c5ed407791ce1f7c0368095000a006c3308077137a184c83d8c1c80ef308483d8bf080db00143418caf173d01ae002839480d3011cbc0402f8d06007e0349118803700145cf809500362e044568b8c803709240028395012a0b0434184d3171a150442b8c8b0c52179c28d87188033240c04340058e3a001490d83f30036172c00c8101099500662e5800507e61e6c33e879f184a007c00c802f0af6023c0b78c631b0a034c042406788761144921404d8be64f8a00fc0050099007616b84f4803748d4002c00d0fa20014033806b00360074614401b80360014006806b16b9006e0068005012a019c035801b00da2c6c0d68b4916da007c5c5872d146a18dc5cb406d800a006c00689ad1635006e04a806d0036160c2ed806b000a00342e589c316ba2db46af8b96803701b416086610492001404a806b00ce1f442c1800d0f9e1e0c5ae8ba10b961e0438485f30b522e2c396808301120b5c00d93a317523204b17942511d2347426a83ad06ce063403b401b8e4a1e0c30d808d0d7a006a044c7830b521c9416080890c36598c3a28a35031a2f4479b8f3917f6597418983970f8102264e98f7d0342068c0cb8ec71c9a064479e408380d600143e8800d0f9e585401896070c4a28d40c68f3c80ef3c74794808d25fd01b6124800500d901ae00287d1001a2ebc002806b070e0e24036c00d038501ae00280950fa2160c0068783287a01b44d68c0100d62f14aaf8bcb0a7e41ec2d482d701be302c2be8ffa80d700340028067012a1f442c185db00d650f403689ad29e20e5c60082c100ee30e405c844c80ef0bbc1e8406d800a003403585832e82070a035c7d1000a00345d740678fa21f3c020406387361a0c3d686ae800b1f443e78005008300fc5d540058b060014b94806300821f4458a40418b0600142ed80630082019c1cd85d9162217cc419891f06ca1ca4224806c80cf160c00297288083160c00297290b0600142ed806316225764581907b160d00162c18797000a28fc03189ad160e025400289ad00c61e0c2d48b0d000a26b403187b3161d006e2d493a314aa1a8483284a109461054ae0804100350016033806b00ce1e543948583001a1a0c03b81ad01060d343858089072e0e6c1ce8c930b3e2d2c32f80910eda50945a682b325c630cc0c68b510a7e0012048c5e70bda01ca044c70b069a14c442982bd0bce17b427980728107019c041839b1669020e03b8095001a06b403385d9123a44ec4338b35166e2cf429f877080ff179c2f693a3168101de033838c80db2c442f98b0506e62c1a033c79500c61f442c1800d0f9e342458a8067073a2c14581834d0e160ac458985ed26922b6c06f40678f2a1e5c58a8dcb16222c141a68531057a0cfc581406380ce018c035c7d1003a2d5a033c0630fa2160c3e7806700d60ac45d1406b965a01acb678b4280d70bd412487290ba228fc1c394f10c7a196433d806b00da2484467884d0bce01dc61d8bf52d3a2bc203bc7450bbe5dcc22f406d8e525b24596406b84922fb463684770e8a078cbb985e50bbe579ca19406785ea018c12487290fa2160c3e785c90d12019c16b8e030ba228fc1c394f10cb219ec1cb9119123e01ac490884d0b92186c03689ef14165a7461a406d9fce233c15a8bec80d72bac07d839e80cf018c12487d10f9e19b483d87950f2e019c4f78b9b20f61e5c3ca866d0fa21f3c19f406784921ca419f8b9b27de2d0a031c2490e521f442c187cf0582198403386750e36176c031838700d60e5c1ce806d0bda58bc47488c52ebe0cfc58e406d8bb60e1c17a871b0d061ca43c18077163a2cac1a6870b0e8a50944eb85e7222a51cc03685e280ef176c1c3871b0cea0cfa035c729070e198416086830bb22bf429889210bda0d342908b4105622c72031c58300ce176c33082c10d061ca403585d915fa24842f385ed00c614841168073af2e2c7a035c66105821a0c394839b073a2c7c035807316aa4e8c59a85e7129501ce39485ed2c5e23a4462975f166901ae1ce839b163e0e5c033871b0b4a19841608783012a01cc5aa962f11d2239c472910b109241a4035407385da295483281f900db0f1413f406b85fe1ca49ff8a6304a202e45a58479169a5dac5a8406785821a0c394878300ce0bb4036806b2bb21c242f98bd902661fb41c78397069223a458f888b22162314aef81bf16aa2bccb6881e30b5501ae036868300d60e6c5a9406d8d06160c03394f1072e01ae2ec80699242235c88b406785821a0c39487cf00ce0bd4034885b2bb21c242f98bd902662c743f6839706920ac447488e51682442c83495f1230a23e4b6884d703c6238c59d40698cc20b04341872900d2) (ReplayFast.packedGroup 6 0x41e5c880410e0e1b8c3d193a3165a2f74117810e81df01c402040e1808217b44f78b572fb22e6a065cb272ef22e32063cb2505622e0a02ec00d00b902ee4d48094815f02ec0578b1a8187250c04a40bb961e02546a48b07017622b45678b0c8177025458788ad161a215c5858d490a822c5c9878347122223145818707160e0254587854105ea457c3a383a116262adc2408b14805f1f1c01740af801a00441d18076805343ec01440a185da5f745f497dd01f102262aa80c680bb02242b1805c8117003403b403ba10a244c488890b109a216484f803b27f900d646888d727fe58bc0f182b3006901c639486830cba1c1cbc9406586d224749a09189210101261d18010807b0e9c0084033831a26da008c00d12060034b6a8011172200343a087bf004200448cc892b07162cb40598ba316ee2e141808541007a40f474b828b11e65cd2011cb910a7a2d9a008c00d1256004418080330092237416480230e65012600692f72c4e00340078301071624ac914919900ca31e40f180491cda01c40cd805b013e022c21b8021259e00fa038cf4d051239da032cb1f164a2cac593868b164500ce050803303190126006919912560cac18d80708047003449580110af60284057800d12564664a9a81030716089c05d857b00421e14180804914b2008c21c844f088a019432680cb20b23d7c78b8cd30185032e02482ad0706032c02d81970a823bd45bf40cb9eb63ba47958f571ea6136c37540af801a002a050c00d12560044057800d05920c040509763185d02be006892b00220b248cc832b2a3206343a095ff060233841bb83408143378c18040338e8200348cc892b2bfe0bd401992f680b30164432405585e604aa027c0130b5100ee116866903f624d2015c0e11581009e0c68a351ebd008e011802701f60cac78b90352a363a5c5f0800f01de040c2b995a901964164138802b1f9254cc01d820701424142013c1032b52032c01380af0a1214942938523097a12fc256813d00aa1c8cb1a81d301f63f2481a90471be23d7c56e86ab009e37e402d87270b4e342a057d7dd0b21008e28b80010b22041c05780cb004e04f4392927b082e00c402a4005800a008a023c005008d03ce00280f2820b001462d405b800a016a080c005191903fe0028bb881fb001462b40fb800a2ffa07cc00518dd03de002847e81eb00145f940ed800a0df2073c0052c6d038e002898c81bf00144c44045800a011206ec0050725036e0028b8881af00145bd40d3800a2cc2067c005176103260028b94818300145da40bf800a2d6a05ac005174d02ce0028bac815700145a340a9800a2daa053c005163102960028b9e814700141c8409f8c822e3a04dc5170591025e00280c904d602a4608408f87521a6c11a832705550236194832b17d10226006873f0ac65c6c8b4923f0ace4a4c31e864d0a2e127c0468093000a0e44044408d801a5fa2044d6152c4e01dc252827d01fe307a026c5bf0b21010e4de8094802f00dc00b800d0085005e0028037002e0634026805b146a1a3c0448b511a7e37e4281806f0cba1eec9fa8257072e244c4858b2711ae41a412088108113001442b805a809b3d8c2c18f5c802f00dc0268acf002e010e1f9905c802f001422a8583002e2ed402181790f0e00dc0038947026228ca00bc78708aa00dc28b8007128e046c0128725002d01365678b9301122e5a01bc5790001004e4b080368003001400089610ac615840d3855100262e5c5b8804d011203745c94089800a34fc5ca404d800a004c5ca800112c2069c06e808e80270014000818d12c205e42b185610aa201345da8b7b01122ec4ba6891d2276004cad8404d8ac615842a88541214e010c89588ab230a1f8448a92bf11d64a7c046804d16862ce4281974d0251013639282ef09e20132046c5610aa22e6c5b985032e9a2e72026c1d916265bb458a40438a822df421485350fc2245495f88eb253e2d2458d81d91741000600285630002010c1aa8bb480870014000851717fe49342b081a70aa2010c399848b2dea112c93d87250e2e02342a0812916f62e7c5d6974d0cb60132046c005172a2e345c881cb1725010e0028001093e145c0d38013172a023c06e82e12fba026a009c541011900062bd800509a6069c04b8f17013e3d7c08880431d2e02746f885630aa23ec452c903501da4d3ca5088171036208c40280d705061a4c05190590206023400983a906ca37840c388570dba2c6c138827504d63f244be800f2622192c491800120bd004e6f8903d1d723dbc1ce8c8700262eba051c4e917a9027e00281a70af61cca04dcd2f033a32ca04bc005034e15ec024408f800a158c2b085510a822ffc5c98b9716e2493439487070d1e32dc5c6408d800a158c5da808917621ca42b08b7b0d1e2e540d3855109a61ec4ba68b5b123e24743c382f510b2231489d97d90b52156c5cf8b47002e1c140058d7b069a41bc5ff83950bea0b9cb87901f2b6208e478b8329252101266aa8048811300145ca8563176a15840028b7b0f622b3c5ad40858e1e0e744a9408394be31aa03bc005025d01b600697bc80d30014082406382465822017c903005d017e6498108805f1d0481187850e4a024c176835b25ca091c02f84ad0eea0c7a00dc01b00c6001403b802f0e62006c0368069189611e45b040638456)))) (q (q (ReplayFast.packedGroup 6 0x2de09280112e3600340619431072e001c38394db1216458484f80950526150405b40c3824a50c40068007085200441cb971b170e2d642a980c2815b50c4331866716da2e8492696b70159026e3838007001a2e5c3948481000a1a3c066878d2a1a4a1c48989110aa2108c1ce88d1118a1d1cbec8955093e026a066cb97000a1a3c38386690cce198c5878b63171a0764564924d2476108c671409b945e2e32003c00709020012003c001019a03245c9870708722dfc04d80e7000e2e5a073cb510e0e00441cb8903164e34c404a409b972603340648001013651745cb409b96fe1c1c21c8007818a5b82000c481093e001c372872500020084041809a8003033421c8517012a00041224007819a10e41f98006819b122c5b1403d81f639544db80b916c5002601e80ef0166039c0838009001a2aec00780cd26160b42004c0a5001a03bc059803d01a6040487b80e711ae1a1c32d86ad0bce21cc00480b4820f00f40778045020243dc05980d3020e179c07e8009aca21a740f1800925f202fa083c10111ae03bc01e80e70d6202ca080c049007a025443580d3017e59dc064405b80b6025207bc3e5016903be006945d0916003407797bd000903be04a971b01b60034064818d00b603ec2a98f5f00423d8a003c517256e025401b80fb0026251c00340d780fa017402380d6810b01f438b87390a2e47ec3b9858324f629d404284dc80fb01f42b0818f0a2e127c39c842f0e2e03ba06bc7170e72145c24f80d7000a1584217818f00fa03be8fd87730b060b8493d847902ca11d430a868c80fb145c24f8739085e0fbc241807c81af145c24f845501ae0b84077816f010a063c2c3835d078d03be22a85170e2e035c93d87390ee602140c784dd0b0e0524877860f078d03669d18b2681af14ec00b8094818b03ec04a4085806e0252040c0810129015e002807500ae02a406080db012a1a14040c9c90191015e03a80c101b6041400286a90a92015c0428041018a48ec052865b0be60202062c0750d52021402080db000a0304082974d1242235c02b85490bce0314052865b01034cb42848080818b4224043c7ed014d021602b80750182036c0028085014a48ec91c85e7135e02d2042c5250a92196cb4a8081a24e248446b80950d0a44c449380a70566031406483850852040424640578a9201d406080db020a00140558085224e24844688057016a26bcbbf85e72476029202bd1271242235c8e5891f0a4a1c5c2a487310d521cdc91c80a500ae179c3b980c906921264214848d125a05e405f86ff27460e5c073805080af1c4432d85ad0b5e4bbcb5a8927079606fc05380d30566131c15680812c92015a042c0db0e621aa4020974d1242247c46888d7118a5bec05a8085014a196c2f99712810b02ac38587212476421c33b83db28d2073c94485e70c0e06e405395ed07aa1be437989c1139a07d40694075810a001403a8087121641a4893809510ae2dfa043c095010e449c48e913b2ea627b45c6408793da2e0203ac087010a01d432e86a92472108c06c8040810f021400280870cba2dfc08c913e810f021403a8005224e248448e88d12276021c91d85e7023e1bc2043c085000a449c48e87df13da2e644d785e7159614949d48719167d02165c580750cba0014354808717422e5c056923900821c1c04240ad800a2e5c5c5856908461c842a48ba907fe0f9408c904e810f1c3432e8b97010b0a4c04a4075800a02145b68075012a150c5cb8d052e69021603a8005224e247489d80952ea62d8c893891d0fbe248446b88971126156432e9391049658c453b85430ba60f841f1820f2aea4a7c38383cf2b4a17fa03ac0051c2a2e2a002c08700922df4002839d16460ac417a878700ea16a450d97d901ed01d6043804916fa035c5b78b71003f22b404a4005803e01d4043804916fa5bd417a878701ae2ddc50e8b790e76286c5b7873122325b1448e87050e1a1c3c3ef89d716e62ce49fa875f0a4a026429d8005138628da00fc075010e01245be96f50f0e035c5bb865d072e0e8450e8b2316f2007c59c870f010a4a1c2a8873103822dba00fc087072e01d40248b7d2dea035c5bb80ad015e03bc366801e81df021c0248b7d01ae01d45bb865d22a6254c5ba84cd084502b6043804916fa01d45bb80d707422c8c15e96f503b22dcc3868c70810f035c03a8b770cba2d340568b7d001a00444818087072e2c8c05797792b1a27645b98b3911ce257429440ad96e2035c0708b4c80eb01d42458b5f0a2e2dbc2c4810680eb01d42458b5e80eb00ac5bc810916de5c6c5be8b7101ae1c1cbd7890b20d21ca405689170fc62444462891311a2224c5b7849f12d6259c07787470aa201d427e810b16ea0ac49d1860d169a179c4b4839b060a1d4c074835328fe0d44185410b87be1ca424f80d70e0e17243448a2f0b9a43bc5b985e71a41042606b802b16f21c1c083800d16fa5d445b8410789a6035c0158b790e0e2dc491885512836108a077d069213e461497695bf16ea279459140e19a920252056d6c92ed62c8a037c07b118e02b2011c6e30b52008c5c887a3012a063403785411a4a3684697402380465e4402040238dc6179c01180e116a22d5cb7981192fad008e2f3804101de2e440838ba30b2e27bc3448b9b0a5248ec58a92c300462d9c1168431261d) (ReplayFast.packedGroup 6 0x15e01a80bf20f60bfc0354051806a02fc49088d70036016402b82b101fa0144043405780b2034c1ce8035017e005402c801b019e015c07f8bd92fb2029202bc0d3006a02fc49287e300b2006c06782bd2bb202940ec9767015500d6064891d10ce44ec02c839b012a1ec43b8800508f203ea010c01500b21a44347868901a600148af80b4802b01640108179002a1a44069930900b5005601a800501b6023407b8035000a036c04683e307be002400d80cf00c6015c285850d0a1203242148059020a449c24c8569123e23144908897004205e4394877d01c6037c3a2808120ca04c408d80d301e203bc05285950e12441465f88f5014e045c05880150fba117404e87d705d20b9405f96350155005607480d514de0394513801502ce03aa058c01b06a2033a046c03501b601640828005224e032421494048103002402b80e10e8a036c24c8059000a449c48f889d1242225c08280210036033c39480e301be179c9d185dd01a60f7c90b92d909ca048406a81110282029440d85f722e5018e02c8035000a036c89380c9123e231400484e107be0f9405a80570e8a016400d80cf0e52046c2f380f10ea21c24052403588f202a402c808101b5008606d801b019e00240628921123e247446b913b0042032407990b9285210ac31c862b0c6218d42138429085a02a400280350e1202946bf80b6806b01643be801b019e1ca405f80c90932038c06f88f505d60ba43ed88b70192016400d80cf0e5250d42a34021818a008406b8059016a1a243c3891d2276036c04a80350472014406488f1285203ec214810b0009014617a891f118a016400d80cf0e5203f4baf80ab03b20e140994035818a008402c80b50d12248446880db0036033c053803500a2179c2f580a5012a016406488f1247603ea028c09500b21a244a28005019223c405b80fa806b02d446b88d10036033cb7d80fd0cc200144e680d307421a9c01a402181ae031401082b101a601643c38a550e4a1d1417a89250fc6006c0678729012a0144053890f1ac6359c15a81e303520d2413f8343011a251c0318bd101ea0b2416a8bfa80a31c943a282f50f0e016400d80cf0e5207641c29635014a049c12980e1019a1b2a010c0590562034c34880c5124a1f8c06d801b019e02ac0108397012a5d9c15e810d019203ec4784021818a006c067891f01561c2c02c88c50e5200841a4831b0eaa142416480590562034c00d80cf0692025418d82f50e5203b44e7839d00a213dc05882bd021a4de2010c0950036033c02c82b101a60bd43c3872928da251c08180ed073a01446219011056600846b98be2820702ac00d834d019d031602c801b019e1ca406280bf01ae46143d580b50d220ac406940c581ae016400d80cf0e52031206bc00901e503161cd87ae8037035c00d40bd91ae2b7a00dc0bd01b6032402c801b0152109cbad9273025e1a2405a40bd818a006e004801b014a042423c8056803704dc05f87870012016400d804f020602d40868057017a299c06941038cfe1c5c2ce824f0e7602643c38009219a015c070810303ee1a8a00dc5a500b2036c398800901e6032409c80b50562034c00d890f03c6040a09cc9c51242235ca17810c826f032406d80590f660252099c2530149007e3548254800f001c00f402b8056007a00bc017003d026e04d801e80471aa40114025804a007a017c02f003d02b6056801e8107020c00f408f811e007a098c901003d0076354801c80cf1aa4033402d8d5200b2001c003003d04be35a801e82571aa4b0341298d5220b2092c6a91245048e36b801e8243348400f411f9ad2007a08dd557003d04568cf801e81fb1aa407e41138d522782087c6a908a10436245801e8217287c00f4109a7f2007a083c6a92615040e48c801e820345b400f40f18c06007a077c60b003d039e361801e81c31a5400f40cd8ce6007a061c6a905ad02ee354861c816f11ec00f407d8902007a020c041016e2c9c2ab800501a611e4b7c8b2100fa2cac29e89a3007d02de0248b32808301245938b330aaa2c9200ec283003900060008040812f5d2404b405589460152059c7010c01007e05d800500da033405980c316ae1e1c00f8b85016e1c1c3878bab076e2d0a066c0bb000a02cc333847916cd02de5d780bb000a007c5c296f91746158424f80b301862d5c3c68913122223444628acf0e8e5f6405b401f81662ebc00f8b9081872ebc5c880e1016502ee04a80b31722150442b8baf00ba2e14ba988b10fc2234448a8ac5253e47545cd85e70c0a02ea014c6df02fe1b44014853281835d9404a40bb928a2e8a05bcbab145e2e6a057c74721c2129a03cc3970021012e84381d12476087c1ed867700962b4c26484a3084201e4229810307e1012e390813b0095000600080ce810701e4576405980120302027c0af014d0116354804480575a849d18ba10bce32fc5398d51069238b41e5850905da01641959666804b1d240928001812a0094000804f00562e1c4568b92809f140c5c985030a82013c0944001804a02542c180830a06000424f81291a921c9449e8b588107025404188ad01e2001a041c0f1170d00960158bb2802f02ec00280b729b6242c83480c31716127c28b80950a82005c01282c9012a00dc3a38082804b00dc009810d128e122c01240c38aae5d3205dc0bb0009)) (q (ReplayFast.packedGroup 6 0x1e62009c00d000a000c5678306801b1a0c00280090cba000c01f8a1d2f221ca4a86839d008201fc004865d007e536c48b87e3122223142a885f90bf60114001834d20de142446e81a907720b1cb208c6b02da059c7688f0b00720612002c0090006008459a93a9121641a448888c5000a2d64006975f01225b24ada807916b9003601087290e5a2d7402e8b4e800b1494004800300422cd49d4891311ae1974b5880130b0600840028b5d0d061cec0048003166a4ea448590691222216432e800d16a6005402780190bce276a00cc7150012000c0108b350e1e4f443b98b51037e0d248ff8309169e04b495b40158d061c3cab7400d8042000c59a800d004200145ae86830012000c59a80730bce218a009c00300d1003600493a9017a244a002c00d12062c7c00f84f480070084001800500262d7400a8b5901260d6c0068abb2ad5005600480050cba536c48988d70e920114010800300262d7400c8903009e2c7caeb80152d69004e010800300262d3c0048095115a2d42009c00307e60084004849f012a006c5ac8c4500262d4200dc00500121d24011400580060fcc3928021001200145a8849f0a2e025495b8037002604ec05740058042000c5a78021000600145a84015aca62d4a002c021000600145ae800716b20024383811c800f00940044005800a000c0108009004a00345ac801b000d001600180210012198c333866916a62d2c844804e8007012417787870012001400580030cba011450d8525002a2e5c5bf873120f611c438c8b27072e179c4c2401580060254004800500160114292878705de286c32e89bd1226235c00a80090cba41ec38c8d1916650056004865d137a244c46b88ad20f61c6468c8b248007000c002c009000a0e1401280150001001600e804507e60e1402782c1001219a404a878701a201d423c80fb000a08cc9fa86332ee100761c2804f05820fcc17f8009003a00a400780bb00564fd448988d7005a237402685090a4a086c10a80010d623f247ea94530be64e4a016c00927ea244c46b804f0582003c2b9810f00ce1ac482c901f0e9e0002015c009012a03ec371847900e900a6160812b001d00160048b6316c226a4044800500da2db2013c00901362d42010c0270b0600b40138021009e0d9404a818d00560bb4019802f084615a401480310656163c0308bcd062609ac56883a92bca599c69480550df900c65198a290062585416d8173014100ae1b2818d012a00b400480a3136e2e5c59e839b0056019435d80010aa214ac5bf402f804e163c1768365031a0254017802d004e0084027803510022efc4e580f904d6098c1ad8045011e045402f8504806b00cc1768725005e00b40138021009e0d94195803508fa01f42418135008a518c39d871907521d6c1a182352bca1a9cb33807b144e29340894029805a002407d8029172e2d8c5bf839b121a5d9201ac589004d00ce17687250ab600be0138009005e160c04a80138a82004a017c02d172e009c010804f001200bc000802b167a00cc1cd80090a522e34331903f04ae03645c74033805a2e5c010804f004e00bc02280e6805f0e6c37d86f90dde1b9c00480250a4a19742c1825705c2131c59383cb0066179c3b3802f0656599c1a185a1171d00ce004871927462cf45c7870f22a500be00485e70ece29cc0428489171900b600680278012009c3a08095005a15040148551277204041cb8052805b002c1b280a3012a009c4818021009e00b40178006805b2c9c00480cb13a21c8c1ed80fa804f00b4013800900160d9404a80a31a9200cc0128006806700240388683000226c497287310a362dfa016c027073600240058021009e0d9404a80a31a9203ec8448b8d13da40fcbc18917013e065c3f18745076a04341a48071241a37e2013c009172e04641f98365004d00ae171870f07362aa2010c021001a00b2010c009004227dc124836500ee2e5c2c1809501ba00ca010c021001200144518025000219a400b8b968043002401280012d32242c84f824906ca00841cd88ed02f2025406e8077023e160c05b803c80430084b7c8009004a0004b4c890b213e2444462836517161cb4015805f0f4223b2010c009004a0004b4c890b213e00841b28ba90736027c4764021849200242e48035004a008401dc07d000900d60048cb50b9232041608681007e149401a8b49275200ecb058913037e2e8484387a716d900d60168583058209241b28009012a037401a870d1742012c5b680b90a86598201ac0092d2a5152016c24906ca01da010c0090042013c11696991226242c33488a3005a31ec5d4402d80120034003877f0d9e240c59540218012013c5d2802116b232d40458bb280430124000401b80fa005a00ac04f0cd201f400b809a8013006c01a801500b2033c39496c901a60024158802122320e5c04a807d07e611e402280fd01f6417c01695611edd002600a80590036033c39480210f560024023403580b2008400d80cf0e52005488c839b017d005600a8035017e1e1c02885a90155014600d80cf0e16014406989250fc6247c462801509a6016439480e301be0e748378a11081a5d9c1a982bb05720c2a028c051006a02fc3c383a100b602ac091805680b700d405f930902f201443c3891d227600543a3872511b2049c06495bd012a125c04196250151) (q (ReplayFast.packedGroup 4 0x3c5d980451c5a1cb4b3d975f1752179c2f9874505621a7c9c78ba1025244440fb8721013201ea007c009000a012403a800d172e003c2c180950a82004c00c83a12bfe005200cc00500920034004800316924ea448988d70cba5ac45994013800a000c027806b058241ec0618fe2801f0014004804900ea1cec906835d0e7648341af868c80170024005800505ea000c024800d16924ea448b87e3122223143878bb31c5a59ec5d482b1024a04a41d983b9001e08e41cb81a9020e025c04a83830a2e0b246fe400d8026003434180050092000c00480190e760bd4567807500365b142719455072e0e74020804f0dfe13440f98014803700243878307167a11e40ee8b368033003400980050012197436687310e5e5eac48988d72d6a0072009c00d000a00240098019073a006c38784e30e621cbc00ecacf018d006e00c839d00260014004865d00062c741588b41230a24743ef80431679006600985e7000600244a997810e1a1c3c48e8b3f0fbe48ec0608b368027179c00680050aa2006c00c80130012197438793a92d8a454c489873111ae5ac40634019800a00342f385510032006e3c3851f1436063c38b80b2803300141ce8041072e0034024800308461cec17a930909a207cc83d806b002b41ec984873b0d4e1e1c38b809900de) (ReplayFast.packedGroup 2 0x2800b0002000c003807d0019001e0038009000a002c00080950006026c2a08909007500360018007000a002404d80ad002d002e00883a3000f000c010800516b20024013810d00fa2d2c3338016800b001c001c00500062b3c022800a800700240018005009200345a493a9122223143878b8b00ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34924 : (runProg 6 (evenMask 217) (s34924,get4 s34924 0) p34924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h64 h78 h79 h91 h96 h104 h106 h109 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34924 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R Z7686 u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),Z4414,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z5369,Z1818,Z1818⟩,⟨Z2692,Z6736,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z164 68),Z3635,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1128,(R (R (R Z4733 u15 15) u78 78) u79 79),Z1128,Z1128⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5867,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u53 Z2807 53),Z6979,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3860,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1290,(R Z4903 u78 78),Z1290,Z1290⟩,⟨Z2238,Z6218,Z2238,Z2238⟩,⟨(R u121 Z2944 121),(R Z7237 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4106 u15 15) u79 79),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1498,(R (R Z5023 u15 15) u79 79),Z1498,Z1498⟩,⟨(R u112 Z2493 112),Z6450,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7434 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3441,(R Z7731 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),Z4520,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z5575,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2716,Z6775,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z192 1),Z3726,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1172,(R Z4778 u78 78),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5990 u30 30),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2845 117),Z7059,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,(R (R Z4925 u15 15) u79 79),Z1339,Z1339⟩,⟨(R u112 Z2275 112),Z6274,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7297 u30 30),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z665,Z4154,Z665,Z665⟩,⟨(R u91 Z1590 91),(R (R Z5046 u15 15) u79 79),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6526,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3209,Z7470,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3503,(R Z7802 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4626 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1944,(R Z5717 u109 109),Z1944,Z1944⟩,⟨(R u117 Z2739 117),Z6818,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z253,Z3775,Z253,Z253⟩,⟨(R u32 Z1197 32),(R Z4847 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 Z2180 106),Z6058,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u104 Z2901 104),Z7110,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4026 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1390 91),(R (R Z4947 u15 15) u79 79),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2358,(R Z6312 u30 30),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7349,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z871,(R Z4222 u109 109),Z871,Z871⟩,⟨(R u65 Z1694 65),Z5114,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R (R Z6566 u30 30) u64 64),Z2608,Z2608⟩,⟨Z3261,(R Z7521 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3586,(R Z7852 u64 64),(R u4 Z148 4)⟩,⟨Z1108,Z4692,Z1108,Z1108⟩,⟨(R u104 Z2004 104),Z5808,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2757 53),(R Z6877 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3809,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1235,(R (R Z4878 u78 78) u109 109),Z1235,Z1235⟩,⟨Z2210,(R Z6130 u30 30),Z2210,Z2210⟩,⟨(R u57 Z2928 57),(R Z7171 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4066 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1436,(R (R Z4993 u15 15) u79 79),Z1436,Z1436⟩,⟨(R u112 Z2432 112),Z6390,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3091,Z7395,Z3091,Z3091⟩⟩,⟨⟨Z915,Z4291,Z915,Z915⟩,⟨Z1770,Z5254,Z1770,Z1770⟩,⟨Z2662,Z6678,Z2662,Z2662⟩,⟨Z3337,(R Z7647 u30 30),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R Z7694 u30 30),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),Z4480,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z5405,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2697,Z6740,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z168 68),Z3642,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1137,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1137,Z1137⟩,⟨(R u104 Z2068 104),(R Z5914 u30 30),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u53 Z2817 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3868,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R Z1314 u30 30),(R (R Z4909 u15 15) u79 79),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2242,(R Z6230 u64 64),Z2242,Z2242⟩,⟨(R u57 Z2948 57),Z7245,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4113 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1535,(R (R Z5027 u15 15) u79 79),Z1535,Z1535⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6478,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3158,Z7441,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3469,(R (R Z7740 u30 30) u64 64),(R u65 Z29 65)⟩,⟨Z1023,Z4538,Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z5583,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),Z6782,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3732,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1177,(R Z4793 u78 78),Z1177,Z1177⟩,⟨(R u106 Z2163 106),Z6014,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2859,Z7070,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),Z3955,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1373 91),(R (R Z4931 u15 15) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2282 106),Z6284,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3000 57),Z7305,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z758,Z4170,Z758,Z758⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5050 u15 15) u79 79),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2579,(R Z6541 u30 30),Z2579,Z2579⟩,⟨Z3231,Z7480,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3528,(R Z7816 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R Z4642 u109 109),Z1076,Z1076⟩,⟨(R u104 Z1962 104),Z5722,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2743 117),Z6825,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3783,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1209,(R Z4853 u78 78),Z1209,Z1209⟩,⟨(R u106 Z2184 106),Z6086,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u104 Z2905 104),(R Z7117 u64 64),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4034 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1394,(R (R Z4951 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6334,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3052,Z7366,Z3052,Z3052⟩⟩,⟨⟨Z888,Z4236,Z888,Z888⟩,⟨Z1706,(R Z5168 u109 109),Z1706,Z1706⟩,⟨Z2613,(R Z6598 u64 64),Z2613,Z2613⟩,⟨(R u112 Z3296 112),(R Z7563 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3593,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1115,Z4702,Z1115,Z1115⟩,⟨(R u104 Z2010 104),(R Z5835 u109 109),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2762 53),(R Z6882 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,⟨(R u57 Z1253 57),(R Z4889 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2221,Z6154,Z2221,Z2221⟩,⟨(R u121 Z2932 121),(R Z7187 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4078 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1469 u30 30),(R (R Z4999 u15 15) u79 79),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6402,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3097,Z7403,Z3097,Z3097⟩⟩,⟨⟨(R Z941 u27 27),Z4303,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1788,(R Z5289 u109 109),Z1788,Z1788⟩,⟨Z2667,Z6690,Z2667,Z2667⟩,⟨Z3352,(R (R Z7651 u30 30) u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3418,Z7702,(R u1 Z14 1)⟩,⟨(R u4 Z990 4),Z4494,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5411,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2703,(R Z6747 u64 64),Z2703,Z2703⟩⟩,⟨⟨(R u68 Z172 68),Z3671,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,(R (R (R Z4745 u15 15) u78 78) u79 79),Z1158,Z1158⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5962,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u53 Z2821 53),Z7028,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,(R (R Z4915 u15 15) u79 79),Z1325,Z1325⟩,⟨(R Z2266 u42 42),Z6242,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2955 57),Z7269,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4117 u15 15) u79 79),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5032 u15 15) u79 79) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2503 112),(R Z6489 u64 64),(R u112 Z2503 112),(R u112 Z2503 112)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7449 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,(R Z7763 u30 30),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R Z4592 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1903 117),(R Z5686 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),Z6790,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3738,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1181,(R Z4814 u78 78),Z1181,Z1181⟩,⟨(R u106 Z2169 106),(R Z6026 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z2884 u40 40) u64 64),Z7078,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z461,(R (R (R Z3976 u15 15) u78 78) u79 79),Z461,Z461⟩,⟨(R u91 Z1377 91),(R (R Z4935 u15 15) u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2316,Z6294,Z2316,Z2316⟩,⟨(R u57 Z3011 57),(R Z7319 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4186,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1623 32),(R (R Z5054 u15 15) u79 79),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2583,(R Z6553 u30 30),Z2583,Z2583⟩,⟨(R Z3235 u64 64),(R Z7485 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3536,(R Z7829 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1097 u30 30),Z4678,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1968,(R Z5728 u109 109),Z1968,Z1968⟩,⟨(R u117 Z2748 117),Z6835,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3789,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1221,(R Z4858 u78 78),Z1221,Z1221⟩,⟨(R u106 Z2188 106),Z6102,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2917 57),(R Z7127 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4042 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1412 32),(R (R (R Z4971 u15 15) u79 79) u109 109),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2401,Z6342,Z2401,Z2401⟩,⟨(R Z3073 u64 64),Z7374,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z899,Z4246,Z899,Z899⟩,⟨(R Z1738 u42 42),Z5186,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2636,(R Z6628 u64 64),Z2636,Z2636⟩,⟨(R u112 Z3304 112),(R (R Z7596 u30 30) u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3613,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,Z4714,Z1119,Z1119⟩,⟨Z2016,Z5855,Z2016,Z2016⟩,⟨(R u117 Z2782 117),Z6914,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3833,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),(R Z4894 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,(R Z6168 u64 64),Z2226,Z2226⟩,⟨(R u121 Z2936 121),Z7198,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4086 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1473,(R (R (R Z5004 u15 15) u79 79) u109 109),Z1473,Z1473⟩,⟨(R u112 Z2484 112),Z6418,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3101,Z7419,Z3101,Z3101⟩⟩,⟨⟨(R u91 Z952 91),Z4374,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1797,Z5301,Z1797,Z1797⟩,⟨Z2675,(R Z6700 u64 64),Z2675,Z2675⟩,⟨Z3359,Z7663,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3425,Z7715,(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),Z4504,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),Z5540,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2710,Z6764,Z2710,Z2710⟩⟩,⟨⟨(R u1 Z176 1),Z3686,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1163,Z1163⟩,⟨(R u57 Z2095 57),Z5978,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2835 117),(R Z7036 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R (R Z4919 u15 15) u79 79),Z1331,Z1331⟩,⟨(R u106 Z2270 106),(R Z6254 u30 30),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2976 121),Z7290,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z657,Z4126,Z657,Z657⟩,⟨(R u32 Z1555 32),(R (R Z5042 u15 15) u79 79),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6514,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3200,Z7457,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3496,(R (R Z7768 u30 30) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),Z4606,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z5697,Z1924,Z1924⟩,⟨(R u53 Z2735 53),(R Z6796 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,Z3749,Z248,Z248⟩,⟨(R u32 Z1187 32),(R (R Z4841 u78 78) u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2175 106),Z6042,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u104 Z2895 104),(R Z7094 u64 64),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u106 Z476 106),(R Z3988 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1386 91),(R (R Z4941 u15 15) u79 79),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2321,Z6306,Z2321,Z2321⟩,⟨(R u121 Z3028 121),Z7339,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4206,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5071,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2601,(R Z6558 u30 30),Z2601,Z2601⟩,⟨Z3247,Z7501,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3566,(R Z7845 u64 64),(R u4 Z144 4)⟩,⟨(R Z1102 u30 30),Z4686,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1995,(R Z5793 u109 109),Z1995,Z1995⟩,⟨Z2753,Z6852,Z2753,Z2753⟩⟩,⟨⟨(R Z303 u15 15),Z3801,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1231,(R Z4872 u78 78),Z1231,Z1231⟩,⟨Z2196,Z6118,Z2196,Z2196⟩,⟨(R u57 Z2921 57),Z7141,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4054 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1423 91),(R (R Z4976 u15 15) u79 79),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2418,Z6354,Z2418,Z2418⟩,⟨Z3085,Z7388,Z3085,Z3085⟩⟩,⟨⟨Z908,Z4266,Z908,Z908⟩,⟨(R u106 Z1749 106),(R Z5200 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2658,Z6646,Z2658,Z2658⟩,⟨Z3319,Z7639,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3619,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,Z4727,Z1124,Z1124⟩,⟨(R u112 (R u104 Z2058 104) 112),Z5861,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u117 Z2786 117),Z6935,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3841,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4899 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2233,Z6182,Z2233,Z2233⟩,⟨(R u121 Z2940 121),Z7224,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z599,(R (R Z4098 u15 15) u79 79),Z599,Z599⟩,⟨Z1481,(R (R Z5009 u15 15) u79 79),Z1481,Z1481⟩,⟨(R u112 (R u104 Z2488 104) 112),Z6438,(R u112 (R u104 Z2488 104) 112),(R u112 (R u104 Z2488 104) 112)⟩,⟨Z3105,Z7430,Z3105,Z3105⟩⟩,⟨⟨(R u91 Z961 91),Z4402,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1814,Z5306,Z1814,Z1814⟩,⟨Z2683,(R Z6712 u64 64),Z2683,Z2683⟩,⟨Z3376,(R Z7681 u64 64),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R Z7687 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),Z4418,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z5371,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2693,Z6737,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z165 68),Z3637,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R (R (R Z4734 u15 15) u78 78) u79 79),Z1129,Z1129⟩,⟨(R u112 (R u104 Z2065 104) 112),Z5868,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u53 Z2808 53),(R Z6981 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3861,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1302,(R (R Z4904 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2239,Z6222,Z2239,Z2239⟩,⟨(R u121 Z2945 121),(R Z7238 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z622 u15 15),(R (R Z4108 u15 15) u79 79),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1499,(R (R Z5024 u15 15) u79 79),Z1499,Z1499⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z6453 u30 30),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7435,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3443,(R Z7732 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z4522 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z5576,Z1871,Z1871⟩,⟨Z2717,Z6776,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z193 1),Z3727,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1174,(R Z4779 u78 78),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5994,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2846 117),Z7064,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3885,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1368 91),(R (R Z4926 u15 15) u79 79),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6278,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u121 Z2981 121),Z7298,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z667,(R Z4158 u109 109),Z667,Z667⟩,⟨(R u91 Z1592 91),(R (R Z5047 u15 15) u79 79),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6530 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3211,Z7471,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3505,(R Z7811 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4630 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u40 40),Z5719,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2740 117),(R Z6819 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z254,Z3776,Z254,Z254⟩,⟨Z1198,(R Z4848 u78 78),Z1198,Z1198⟩,⟨(R u106 Z2181 106),(R Z6061 u30 30),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u104 Z2902 104),Z7114,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4027 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1391 91),(R (R Z4948 u15 15) u79 79),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2368,Z6314,Z2368,Z2368⟩,⟨(R u121 Z3039 121),(R Z7358 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z882,(R Z4224 u109 109),Z882,Z882⟩,⟨(R u65 Z1698 65),Z5134,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,(R (R Z6567 u30 30) u64 64),Z2609,Z2609⟩,⟨Z3263,(R (R Z7530 u30 30) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3587,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1110,Z4694,Z1110,Z1110⟩,⟨(R u104 Z2007 104),Z5815,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2758 53),Z6878,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z330,Z3823,Z330,Z330⟩,⟨(R u57 Z1242 57),(R (R Z4879 u78 78) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z6134,Z2212,Z2212⟩,⟨(R u57 Z2929 57),(R Z7172 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4068 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1446 u96 96),(R (R (R Z4994 u15 15) u79 79) u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2433 112),Z6394,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3093,(R Z7396 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z917,Z4294,Z917,Z917⟩,⟨Z1776,Z5263,Z1776,Z1776⟩,⟨Z2663,Z6682,Z2663,Z2663⟩,⟨Z3339,(R Z7648 u30 30),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R Z7695 u30 30),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R Z4482 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z5407,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2698,Z6744,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z169 68),Z3647,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R (R (R Z4740 u15 15) u78 78) u79 79),Z1146,Z1146⟩,⟨(R u112 (R u104 Z2070 104) 112),Z5947,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u53 Z2818 53),(R Z7008 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,Z3873,Z387,Z387⟩,⟨Z1317,(R (R Z4910 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2250,(R Z6232 u64 64),Z2250,Z2250⟩,⟨(R u57 Z2950 57),(R Z7247 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4114 u15 15) u79 79),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1544,(R (R Z5028 u15 15) u79 79),Z1544,Z1544⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6480,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨(R Z3179 u64 64),Z7442,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,(R (R Z7747 u30 30) u64 64),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),Z4542,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1888 53),(R Z5655 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2724 53),(R Z6783 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3733,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,(R Z4794 u78 78),Z1178,Z1178⟩,⟨(R u106 Z2164 106),Z6016,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7071,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z436,Z3967,Z436,Z436⟩,⟨(R u91 Z1374 91),(R (R Z4932 u15 15) u79 79),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2284 106),Z6286,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3001 57),(R Z7306 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u32 Z770 32),Z4174,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1611 32),(R (R Z5051 u15 15) u79 79),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2580,(R Z6542 u30 30),Z2580,Z2580⟩,⟨(R Z3232 u64 64),(R Z7482 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3530,(R Z7817 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1082,(R Z4646 u109 109),Z1082,Z1082⟩,⟨(R u104 Z1963 104),Z5723,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2744 117),Z6826,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3784,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1212,(R Z4854 u78 78),Z1212,Z1212⟩,⟨(R u106 Z2185 106),Z6094,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2907,(R Z7118 u30 30),Z2907,Z2907⟩⟩,⟨⟨(R u91 Z535 91),(R Z4035 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 Z1405 32),(R (R Z4967 u15 15) u79 79),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6336,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3060,Z7367,Z3060,Z3060⟩⟩,⟨⟨Z890,Z4238,Z890,Z890⟩,⟨Z1712,(R Z5171 u109 109),Z1712,Z1712⟩,⟨Z2623,(R Z6600 u64 64),Z2623,Z2623⟩,⟨(R u112 Z3298 112),(R Z7565 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3594,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,Z4704,Z1116,Z1116⟩,⟨(R u104 Z2012 104),(R Z5836 u109 109),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u53 Z2763 53),(R Z6883 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3829,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1254 57),(R Z4890 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2222,Z6156,Z2222,Z2222⟩,⟨(R u121 Z2933 121),Z7191,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4079 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1470 u30 30),(R (R Z5000 u15 15) u79 79),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2481 112),Z6406,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3098,Z7407,Z3098,Z3098⟩⟩,⟨⟨(R Z942 u27 27),Z4306,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1789,Z5298,Z1789,Z1789⟩,⟨Z2668,Z6692,Z2668,Z2668⟩,⟨Z3353,Z7656,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,(R Z7704 u64 64),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),Z4496,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z5412,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2706,Z6760,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z173 68),Z3675,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1160,Z1160⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5966,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u53 Z2822 53),(R Z7030 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3877,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1326,(R (R Z4916 u15 15) u79 79),Z1326,Z1326⟩,⟨(R Z2267 u48 48),Z6246,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z2973 121),Z7275,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z653,(R (R Z4118 u15 15) u79 79),Z653,Z653⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5033 u15 15) u79 79) u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2507,(R Z6490 u64 64),Z2507,Z2507⟩,⟨(R Z3183 u30 30),(R Z7450 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R Z7764 u30 30),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),Z4598,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),Z5693,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),Z6791,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3739,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R Z4817 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2171 106),(R Z6028 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2885 u40 40) u64 64),Z7079,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R Z3982 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1379 91),(R (R Z4936 u15 15) u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2318,Z6298,Z2318,Z2318⟩,⟨(R u57 Z3013 57),Z7328,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z811,Z4188,Z811,Z811⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5055 u15 15) u79 79),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2585,(R Z6554 u30 30),Z2585,Z2585⟩,⟨Z3237,Z7486,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3540,(R Z7831 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1098 u30 30),Z4681,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1975,(R Z5729 u109 109),Z1975,Z1975⟩,⟨(R u117 Z2750 117),Z6837,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z281,Z3794,Z281,Z281⟩,⟨Z1224,(R (R Z4868 u78 78) u109 109),Z1224,Z1224⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨(R u57 Z2918 57),(R Z7133 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4046 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1413 32),(R (R Z4973 u15 15) u79 79),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2412,(R Z6346 u64 64),Z2412,Z2412⟩,⟨(R Z3074 u64 64),(R Z7376 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z901,Z4250,Z901,Z901⟩,⟨(R u106 Z1743 106),Z5189,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2639,Z6634,Z2639,Z2639⟩,⟨(R u112 Z3307 112),(R Z7604 u64 64),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3614,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1121,Z4718,Z1121,Z1121⟩,⟨Z2021,Z5856,Z2021,Z2021⟩,⟨(R u117 Z2783 117),(R Z6916 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3835,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R Z4895 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,Z6170,Z2228,Z2228⟩,⟨(R u121 Z2937 121),Z7199,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4088 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,(R (R Z5006 u15 15) u79 79),Z1475,Z1475⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6422,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3102,Z7420,Z3102,Z3102⟩⟩,⟨⟨(R u91 Z954 91),Z4386,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1805,Z5302,Z1805,Z1805⟩,⟨Z2677,Z6702,Z2677,Z2677⟩,⟨Z3372,Z7664,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,Z7724,(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),Z4506,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z5557,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2713,Z6767,Z2713,Z2713⟩⟩,⟨⟨(R u1 Z180 1),Z3716,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1165,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1165,Z1165⟩,⟨(R u57 Z2100 57),Z5982,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2836 117),Z7053,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,(R (R Z4920 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u106 Z2271 106),(R Z6256 u30 30),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2977 121),(R Z7291 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z659,Z4134,Z659,Z659⟩,⟨(R u32 Z1557 32),(R (R Z5043 u15 15) u79 79),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6518,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3205,Z7458,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3498,(R Z7775 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),Z4610,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1931,Z5698,Z1931,Z1931⟩,⟨(R u53 Z2736 53),Z6802,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,Z3756,Z249,Z249⟩,⟨(R u32 Z1190 32),(R Z4843 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2176 106),Z6046,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u104 Z2897 104),Z7107,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4002 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1387 91),(R (R Z4943 u15 15) u79 79),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,Z6307,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7340,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4210,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z5072,Z1659,Z1659⟩,⟨Z2602,(R Z6561 u30 30),Z2602,Z2602⟩,⟨Z3258,(R Z7502 u30 30),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3568,(R Z7847 u64 64),(R u4 Z145 4)⟩,⟨Z1103,Z4689,Z1103,Z1103⟩,⟨(R Z1998 u40 40),(R Z5794 u109 109),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2754 53),(R Z6855 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z304,Z3803,Z304,Z304⟩,⟨(R Z1232 u96 96),(R Z4873 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2198,Z6122,Z2198,Z2198⟩,⟨(R u57 Z2922 57),(R Z7144 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4056 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1424 91),(R (R Z4977 u15 15) u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6361 u30 30),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3087,(R Z7391 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z911,Z4278,Z911,Z911⟩,⟨(R u106 Z1755 106),Z5207,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2659,(R Z6650 u64 64),Z2659,Z2659⟩,⟨Z3321,Z7640,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3620,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,Z4728,Z1125,Z1125⟩,⟨(R u104 Z2059 104),Z5862,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u117 Z2787 117),Z6943,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3854,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R Z4900 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R Z6193 u30 30),Z2235,Z2235⟩,⟨(R u121 Z2941 121),Z7227,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z607,(R (R Z4100 u15 15) u79 79),Z607,Z607⟩,⟨Z1495,(R (R Z5010 u15 15) u79 79),Z1495,Z1495⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6442,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7431,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z966,Z4404,Z966,Z966⟩,⟨Z1815,Z5309,Z1815,Z1815⟩,⟨Z2684,Z6732,Z2684,Z2684⟩,⟨Z3378,Z7682,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3386,(R Z7692 u30 30),(R u1 Z6 1)⟩,⟨(R u4 Z980 4),Z4470,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5403,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2694,(R Z6738 u30 30),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z166 68),Z3639,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1134,(R (R (R Z4735 u15 15) u78 78) u79 79),Z1134,Z1134⟩,⟨(R u104 Z2066 104),Z5869,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u53 Z2809 53),Z6990,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3862,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1310 u30 30),(R (R Z4905 u15 15) u79 79),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2240,Z6224,Z2240,Z2240⟩,⟨Z2946,Z7241,Z2946,Z2946⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4110 u15 15) u79 79),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1531,(R (R Z5025 u15 15) u79 79),Z1531,Z1531⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6466,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7439,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3445,(R Z7733 u30 30),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z4530,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z5578,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2718,(R Z6778 u64 64),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z202 65),Z3729,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1175,(R Z4780 u78 78),Z1175,Z1175⟩,⟨(R u121 Z2123 121),Z6002,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2847 117),Z7065,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1370 91),(R (R Z4928 u15 15) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6280,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7303,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z670,Z4166,Z670,Z670⟩,⟨Z1594,(R (R Z5048 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2560,(R Z6533 u30 30),Z2560,Z2560⟩,⟨Z3228,(R Z7473 u64 64),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3506,Z7812,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4634 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z1954 104),Z5720,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2741 117),Z6821,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z264,Z3778,Z264,Z264⟩,⟨(R u32 Z1200 32),(R Z4850 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2182 106),Z6074,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2903,Z7115,Z2903,Z2903⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4030 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1392 91),(R (R Z4949 u15 15) u79 79),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6322,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7359 u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z885,Z4230,Z885,Z885⟩,⟨(R u65 Z1700 65),Z5137,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,(R (R Z6568 u30 30) u64 64),Z2610,Z2610⟩,⟨(R u112 Z3293 112),(R Z7538 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3589,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1113,Z4697,Z1113,Z1113⟩,⟨(R u104 Z2008 104),(R Z5823 u109 109),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2760 53),Z6879,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3826,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1244 57),(R (R Z4880 u78 78) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2215,Z6142,Z2215,Z2215⟩,⟨(R u121 Z2930 121),Z7184,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4076 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,(R (R Z4997 u15 15) u79 79),Z1447,Z1447⟩,⟨(R u112 Z2435 112),(R Z6398 u64 64),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3095,(R Z7397 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R Z938 u27 27),Z4298,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1782,(R Z5286 u109 109),Z1782,Z1782⟩,⟨Z2665,(R Z6686 u64 64),Z2665,Z2665⟩,⟨Z3341,(R Z7649 u30 30),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,(R (R Z7696 u30 30) u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),Z4490,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z5408,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,Z6745,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z170 68),Z3649,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1151,Z1151⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5954,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u53 Z2819 53),(R Z7015 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,(R (R Z4912 u15 15) u79 79),Z1320,Z1320⟩,⟨Z2252,Z6234,Z2252,Z2252⟩,⟨(R u57 Z2951 57),(R (R Z7256 u30 30) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4115 u15 15) u79 79),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5030 u15 15) u79 79) u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2499 112),Z6482,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7443 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,(R (R Z7753 u30 30) u64 64),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z4550,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),Z5661,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2725 53),Z6784,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3735,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1179,(R Z4795 u78 78),Z1179,Z1179⟩,⟨(R u106 Z2166 106),Z6018,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2881 u64 64),(R Z7072 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,Z3971,Z440,Z440⟩,⟨(R u91 Z1375 91),(R (R Z4933 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2299,(R Z6290 u64 64),Z2299,Z2299⟩,⟨(R u57 Z3002 57),Z7316,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u32 Z772 32),Z4178,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1612 32),(R (R Z5052 u15 15) u79 79),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2581,(R Z6549 u30 30),Z2581,Z2581⟩,⟨(R Z3233 u64 64),Z7483,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3531,(R Z7826 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z4674,Z1088,Z1088⟩,⟨(R u104 Z1965 104),(R Z5726 u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2745 117),Z6827,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z277,Z3786,Z277,Z277⟩,⟨Z1215,(R Z4855 u78 78),Z1215,Z1215⟩,⟨(R u106 Z2186 106),(R Z6098 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2914 57),Z7119,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4038 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1407 32),(R (R Z4968 u15 15) u79 79),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2388 112),Z6338,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3066,(R Z7369 u64 64),Z3066,Z3066⟩⟩,⟨⟨Z895,Z4242,Z895,Z895⟩,⟨(R Z1734 u42 42),Z5179,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,Z6602,Z2634,Z2634⟩,⟨Z3301,(R Z7566 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3595,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,Z4706,Z1117,Z1117⟩,⟨(R u104 Z2013 104),Z5853,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2780 117),(R Z6900 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3830,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4891 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2224,Z6162,Z2224,Z2224⟩,⟨(R u121 Z2934 121),(R Z7192 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4080 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1471 u30 30),(R (R Z5001 u15 15) u79 79),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z6409 u30 30),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3099,Z7408,Z3099,Z3099⟩⟩,⟨⟨(R Z943 u27 27),Z4310,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1790,Z5299,Z1790,Z1790⟩,⟨Z2671,Z6694,Z2671,Z2671⟩,⟨Z3355,Z7657,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3422,(R Z7711 u64 64),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),Z4498,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z5416,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2707,Z6761,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z174 68),Z3683,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R (R (R Z4747 u15 15) u78 78) u79 79),Z1161,Z1161⟩,⟨(R u104 Z2079 104),Z5970,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u117 Z2833 117),Z7031,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3878,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1328,(R (R Z4917 u15 15) u79 79),Z1328,Z1328⟩,⟨(R (R Z2268 u42 42) u48 48),Z6250,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z2974 121),Z7287,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z654,(R (R Z4120 u15 15) u79 79),Z654,Z654⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5034 u15 15) u79 79) u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6492 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3197,(R Z7451 u30 30),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3493,(R (R Z7765 u30 30) u64 64),Z35⟩,⟨(R u117 Z1053 117),Z4602,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z5694,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),(R Z6792 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3741,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1184 32),(R Z4838 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 Z2173 106),Z6030,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u104 Z2891 104),(R Z7081 u64 64),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z464 u42 42),(R Z3984 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1381 91),(R (R Z4938 u15 15) u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2319,Z6302,Z2319,Z2319⟩,⟨(R u121 Z3026 121),Z7329,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4190,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5056 u15 15) u79 79),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2598,(R Z6556 u30 30),Z2598,Z2598⟩,⟨Z3243,(R Z7487 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3563,(R Z7832 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1100 u30 30),Z4682,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,(R Z5730 u109 109),Z1977,Z1977⟩,⟨(R u117 Z2751 117),(R Z6844 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z291,Z3799,Z291,Z291⟩,⟨(R Z1229 u96 96),(R Z4870 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2191,Z6110,Z2191,Z2191⟩,⟨(R u57 Z2919 57),(R Z7135 u30 30),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4050 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1418 u27 27),(R (R Z4974 u15 15) u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2413,(R Z6348 u64 64),Z2413,Z2413⟩,⟨(R Z3075 u64 64),Z7379,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z903,Z4252,Z903,Z903⟩,⟨Z1744,Z5191,Z1744,Z1744⟩,⟨Z2645,Z6638,Z2645,Z2645⟩,⟨(R Z3312 u96 96),(R Z7629 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3615,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1122,Z4722,Z1122,Z1122⟩,⟨Z2022,Z5858,Z2022,Z2022⟩,⟨(R u117 Z2784 117),Z6929,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3837,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4897 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2230,Z6174,Z2230,Z2230⟩,⟨(R u121 Z2938 121),(R Z7201 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4090 u15 15) u79 79) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,(R (R Z5007 u15 15) u79 79),Z1476,Z1476⟩,⟨(R u112 Z2486 112),Z6430,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3103,Z7423,Z3103,Z3103⟩⟩,⟨⟨Z956,(R Z4390 u109 109),Z956,Z956⟩,⟨Z1808,Z5303,Z1808,Z1808⟩,⟨Z2680,(R Z6706 u64 64),Z2680,Z2680⟩,⟨Z3373,(R Z7666 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3428,Z7728,(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),Z4510,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5560 u109 109),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2714,Z6768,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z186 1),Z3719,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1167,(R Z4763 u78 78),Z1167,Z1167⟩,⟨(R u57 Z2102 57),Z5986,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2843 117),Z7056,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3882,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,(R (R Z4921 u15 15) u79 79),Z1337,Z1337⟩,⟨(R u106 Z2272 106),Z6258,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7295,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z661,Z4142,Z661,Z661⟩,⟨(R u32 Z1562 32),(R (R Z5044 u15 15) u79 79),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6520,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3206,(R Z7460 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3500,(R Z7793 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),Z4614,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1933,Z5699,Z1933,Z1933⟩,⟨(R u117 Z2737 117),(R Z6805 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,Z3757,Z250,Z250⟩,⟨(R u32 Z1191 32),(R Z4845 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2177 106),Z6050,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2898,(R Z7108 u30 30),Z2898,Z2898⟩⟩,⟨⟨(R Z487 u78 78),(R Z4014 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1388 91),(R (R (R Z4944 u15 15) u79 79) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2356,(R Z6309 u30 30),Z2356,Z2356⟩,⟨(R u121 Z3036 121),Z7341,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z859,Z4218,Z859,Z859⟩,⟨(R u1 Z1663 1),Z5084,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,(R Z6562 u30 30),Z2605,Z2605⟩,⟨Z3259,Z7503,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3581,(R Z7850 u64 64),(R u4 Z146 4)⟩,⟨Z1104,Z4690,Z1104,Z1104⟩,⟨(R Z2001 u40 40),Z5802,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2755 53),Z6865,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z323,Z3806,Z323,Z323⟩,⟨(R Z1233 u96 96),(R Z4874 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2200,Z6126,Z2200,Z2200⟩,⟨(R u57 Z2926 57),Z7167,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4058 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1429 91),(R (R Z4978 u15 15) u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2424 u15 15) u48 48),(R Z6362 u30 30),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3088,Z7392,Z3088,Z3088⟩⟩,⟨⟨Z913,(R Z4282 u109 109),Z913,Z913⟩,⟨Z1761,Z5231,Z1761,Z1761⟩,⟨Z2660,(R Z6652 u64 64),Z2660,Z2660⟩,⟨Z3325,(R Z7642 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3632,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,Z4730,Z1126,Z1126⟩,⟨(R u112 (R u104 Z2061 104) 112),Z5864,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u117 Z2788 117),(R Z6958 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3858,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u121 Z1280 121),(R Z4901 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z6206,Z2236,Z2236⟩,⟨(R u121 Z2942 121),(R Z7228 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z608,(R (R Z4102 u15 15) u79 79),Z608,Z608⟩,⟨Z1496,(R (R Z5011 u15 15) u79 79),Z1496,Z1496⟩,⟨(R u112 Z2490 112),(R Z6446 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7432,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z970,Z4406,Z970,Z970⟩,⟨Z1816,Z5311,Z1816,Z1816⟩,⟨Z2689,Z6733,Z2689,Z2689⟩,⟨Z3380,Z7683,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3388,(R Z7693 u30 30),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),Z4478,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z5404,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2695,Z6739,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z167 68),Z3641,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1135,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1135,Z1135⟩,⟨(R u112 (R u104 Z2067 104) 112),Z5872,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u53 Z2810 53),(R Z6991 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3866,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R Z1311 u30 30),(R (R Z4907 u15 15) u79 79),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2241,Z6226,Z2241,Z2241⟩,⟨(R u57 Z2947 57),Z7243,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4112 u15 15) u79 79),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1533,(R (R Z5026 u15 15) u79 79),Z1533,Z1533⟩,⟨(R u112 Z2496 112),Z6474,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7440,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,(R Z7739 u30 30),(R u65 Z28 65)⟩,⟨Z1018,Z4534,Z1018,Z1018⟩,⟨(R u53 Z1879 53),Z5581,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2721 53),Z6781,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3730,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1176,(R Z4787 u78 78),Z1176,Z1176⟩,⟨(R u121 Z2125 121),Z6010,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2848 117),(R Z7067 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3911,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1372 91),(R (R (R Z4929 u15 15) u79 79) u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6282,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z2999,Z7304,Z2999,Z2999⟩⟩,⟨⟨(R Z677 u30 30),Z4167,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u91 Z1597 91),(R (R Z5049 u15 15) u79 79),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2576,(R Z6537 u30 30),Z2576,Z2576⟩,⟨Z3230,Z7479,Z3230,Z3230⟩⟩⟩,⟨⟨⟨Z88,Z3527,(R Z7814 u64 64),Z88⟩,⟨Z1070,(R Z4638 u109 109),Z1070,Z1070⟩,⟨(R u104 Z1961 104),Z5721,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2742 117),Z6824,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z270,Z3780,Z270,Z270⟩,⟨(R u32 Z1202 32),(R (R Z4851 u78 78) u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2183 106),Z6082,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u104 Z2904 104),Z7116,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z523,(R Z4031 u78 78),Z523,Z523⟩,⟨(R u91 Z1393 91),(R (R Z4950 u15 15) u79 79),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2374 u42 42) u48 48),Z6330,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7361 u30 30) u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z887,Z4234,Z887,Z887⟩,⟨(R u65 Z1703 65),(R Z5167 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6594,Z2611,Z2611⟩,⟨Z3295,Z7542,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3591,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1114,Z4698,Z1114,Z1114⟩,⟨(R u104 Z2009 104),(R Z5829 u109 109),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2761 53),(R Z6880 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3827,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1245 57),(R (R Z4882 u78 78) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,Z6150,Z2219,Z2219⟩,⟨(R u121 Z2931 121),Z7185,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4077 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1459,(R (R Z4998 u15 15) u79 79),Z1459,Z1459⟩,⟨Z2444,(R Z6400 u64 64),Z2444,Z2444⟩,⟨Z3096,(R Z7401 u30 30),Z3096,Z3096⟩⟩,⟨⟨Z940,Z4302,Z940,Z940⟩,⟨Z1787,(R Z5288 u109 109),Z1787,Z1787⟩,⟨Z2666,(R Z6688 u64 64),Z2666,Z2666⟩,⟨Z3351,(R Z7650 u30 30),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,Z7701,(R u1 Z13 1)⟩,⟨(R u4 Z989 4),Z4492,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z5409,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2701,Z6746,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z171 68),Z3651,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),Z1153,Z1153⟩,⟨(R u104 Z2072 104),Z5958,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u53 Z2820 53),(R Z7021 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R (R (R Z4913 u15 15) u79 79) u109 109),Z1322,Z1322⟩,⟨(R (R Z2264 u42 42) u48 48),Z6238,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z2953 57),Z7262,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4116 u15 15) u79 79),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1548 u96 96),(R (R (R Z5031 u15 15) u79 79) u109 109),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 (R u104 Z2500 104) 112),Z6486,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7448 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R (R Z7762 u30 30) u64 64),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R Z4590 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),(R Z5684 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2726 53),Z6789,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3737,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1180,(R Z4798 u78 78),Z1180,Z1180⟩,⟨(R u106 Z2167 106),Z6022,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7073,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z446,(R (R (R Z3974 u15 15) u78 78) u79 79),Z446,Z446⟩,⟨(R u91 Z1376 91),(R (R Z4934 u15 15) u79 79),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2310,(R Z6292 u64 64),Z2310,Z2310⟩,⟨(R u57 Z3010 57),Z7317,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4182,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u32 Z1614 32),(R (R Z5053 u15 15) u79 79),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2582,(R Z6550 u30 30),Z2582,Z2582⟩,⟨(R Z3234 u64 64),Z7484,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3534,Z7827,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1095,Z4676,Z1095,Z1095⟩,⟨(R u104 Z1966 104),(R Z5727 u109 109),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2747 117),(R Z6828 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3787,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1218,(R Z4856 u78 78),Z1218,Z1218⟩,⟨(R u106 Z2187 106),(R Z6100 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2916 57),Z7124,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z546,(R Z4039 u78 78),Z546,Z546⟩,⟨Z1409,(R (R Z4970 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u106 Z2391 106),Z6340,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3072,Z7373,Z3072,Z3072⟩⟩,⟨⟨Z897,Z4243,Z897,Z897⟩,⟨(R Z1736 u42 42),Z5182,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,(R Z6626 u64 64),Z2635,Z2635⟩,⟨(R u112 Z3302 112),(R Z7577 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3596,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1118,Z4708,Z1118,Z1118⟩,⟨Z2014,Z5854,Z2014,Z2014⟩,⟨(R u117 Z2781 117),Z6902,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3832,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R Z4893 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,(R Z6166 u64 64),Z2225,Z2225⟩,⟨(R u121 Z2935 121),Z7197,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4085 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1472 u30 30),(R (R Z5003 u15 15) u79 79),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2483 112),(R Z6410 u30 30),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3100,(R Z7410 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z948 91),Z4312,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1796,Z5300,Z1796,Z1796⟩,⟨Z2674,(R Z6698 u64 64),Z2674,Z2674⟩,⟨Z3357,(R Z7659 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,Z7713,(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),Z4502,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5417,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2709,(R Z6763 u64 64),Z2709,Z2709⟩⟩,⟨⟨Z175,Z3684,Z175,Z175⟩,⟨Z1162,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1162,Z1162⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R u117 Z2834 117),(R Z7033 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3879,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1330,(R (R Z4918 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6253 u30 30),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7289 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z656,Z4122,Z656,Z656⟩,⟨Z1553,(R (R (R Z5035 u15 15) u79 79) u109 109),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6493 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3199,(R (R Z7452 u30 30) u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,(R (R Z7767 u30 30) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),Z4604,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z5695,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),Z6794,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3745,Z225,Z225⟩,⟨Z1186,(R Z4840 u78 78),Z1186,Z1186⟩,⟨(R u106 Z2174 106),Z6034,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u104 Z2893 104),(R Z7085 u30 30),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z466 u42 42),(R Z3986 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1384 91),(R (R Z4940 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2320,Z6305,Z2320,Z2320⟩,⟨(R u121 Z3027 121),(R Z7333 u30 30),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4198,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5065 u109 109),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2600,(R Z6557 u30 30),Z2600,Z2600⟩,⟨Z3245,(R Z7488 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3564,Z7843,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1101 u30 30),Z4683,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1992,Z5751,Z1992,Z1992⟩,⟨(R u117 Z2752 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3800,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1230 u96 96),(R Z4871 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2194,Z6114,Z2194,Z2194⟩,⟨(R u57 Z2920 57),(R (R Z7136 u30 30) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4052 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1422 91),(R (R Z4975 u15 15) u79 79),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,Z6350,Z2415,Z2415⟩,⟨Z3084,(R Z7382 u64 64),Z3084,Z3084⟩⟩,⟨⟨Z905,Z4258,Z905,Z905⟩,⟨(R u106 Z1746 106),Z5192,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2649,Z6642,Z2649,Z2649⟩,⟨Z3317,Z7638,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3617,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1123,Z4726,Z1123,Z1123⟩,⟨Z2029,Z5860,Z2029,Z2029⟩,⟨(R u117 Z2785 117),(R Z6931 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3839,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4898 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2232,Z6178,Z2232,Z2232⟩,⟨(R u121 Z2939 121),Z7212,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4092 u15 15) u79 79) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,(R (R Z5008 u15 15) u79 79),Z1479,Z1479⟩,⟨(R u112 Z2487 112),Z6434,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3104,(R Z7424 u30 30),Z3104,Z3104⟩⟩,⟨⟨(R u91 Z958 91),Z4398,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1813,Z5304,Z1813,Z1813⟩,⟨Z2681,(R Z6710 u64 64),Z2681,Z2681⟩,⟨Z3375,(R Z7672 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,(R Z7729 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z4518,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5574,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2715,(R Z6769 u30 30),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z188 1),Z3725,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1169,(R Z4767 u78 78),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5989 u30 30),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2844 117),(R Z7058 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R (R Z4923 u15 15) u79 79),Z1338,Z1338⟩,⟨(R u112 Z2274 112),Z6266,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 Z2979 121),Z7296,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z663,Z4146,Z663,Z663⟩,⟨Z1568,(R (R Z5045 u15 15) u79 79),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6522,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3207,Z7465,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3501,(R Z7796 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),Z4618,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1942,Z5705,Z1942,Z1942⟩,⟨(R u117 Z2738 117),Z6814,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,Z3763,Z251,Z251⟩,⟨(R u32 Z1196 32),(R Z4846 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u106 Z2178 106),Z6054,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u104 Z2899 104),Z7109,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z493,(R (R Z4018 u78 78) u109 109),Z493,Z493⟩,⟨(R u91 Z1389 91),(R (R Z4946 u15 15) u79 79),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2357,(R Z6310 u30 30),Z2357,Z2357⟩,⟨(R u121 Z3037 121),(R Z7342 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z864,Z4220,Z864,Z864⟩,⟨(R u65 Z1689 65),Z5087,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,(R (R Z6565 u30 30) u64 64),Z2607,Z2607⟩,⟨Z3260,(R Z7511 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3585,(R Z7851 u64 64),(R u4 Z147 4)⟩,⟨Z1105,Z4691,Z1105,Z1105⟩,⟨Z2003,Z5807,Z2003,Z2003⟩,⟨(R u53 Z2756 53),Z6874,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3808,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1234 u96 96),(R Z4875 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2207,(R Z6129 u30 30),Z2207,Z2207⟩,⟨(R u57 Z2927 57),(R Z7169 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4060 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1430 91),(R (R Z4991 u15 15) u79 79),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6374,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3090,(R Z7394 u64 64),Z3090,Z3090⟩⟩,⟨⟨Z914,Z4290,Z914,Z914⟩,⟨Z1765,(R Z5250 u109 109),Z1765,Z1765⟩,⟨Z2661,Z6674,Z2661,Z2661⟩,⟨Z3331,(R Z7644 u30 30),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3633,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,Z4732,Z1127,Z1127⟩,⟨(R u104 Z2062 104),Z5866,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2789 117),(R Z6970 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3859,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1288,(R Z4902 u78 78),Z1288,Z1288⟩,⟨Z2237,Z6214,Z2237,Z2237⟩,⟨(R u121 Z2943 121),Z7235,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z609,(R (R Z4104 u15 15) u79 79),Z609,Z609⟩,⟨Z1497,(R (R (R Z5021 u15 15) u79 79) u109 109),Z1497,Z1497⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6448 u64 64),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7433 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z973 4),Z4410,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,Z5312,Z1817,Z1817⟩,⟨Z2690,Z6734,Z2690,Z2690⟩,⟨Z3382,(R Z7684 u64 64),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34924 ok34924)
