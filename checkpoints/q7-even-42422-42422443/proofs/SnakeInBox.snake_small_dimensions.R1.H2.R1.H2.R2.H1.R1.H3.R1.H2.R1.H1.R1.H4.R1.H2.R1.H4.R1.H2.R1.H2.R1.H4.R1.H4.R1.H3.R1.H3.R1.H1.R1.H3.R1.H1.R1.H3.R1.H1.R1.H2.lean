import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s28110 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 1008918473160097822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 16846094424) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 114361021104176) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033385995) (lf 3408249) (lf 5033385995) (lf 5033385995)) (node (lf 6936768500368374268044) (lf 123156980039726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 6936651389728249266190) (lf 130306155323533) (lf 130306155323533)) (lf 16040911055)) (node (node (lf 1812127763) (lf 102263507550266) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 9150512904345811009594) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 990879888884105236) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7986798679)) (node (node (lf 33537319477275) (lf 14362001436) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665770) (lf 139654889193596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 990895282449776666) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178761))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 1144031961552699422) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 7674512144379207122956) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 990906279982137406) (lf 811083) (lf 811083))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 9150548926545760272430) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920481182758551566) (lf 7231844330904412749838) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 132506789224625)) (node (node (lf 83418980840616371656237060) (lf 16107044871) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447573) (lf 13690945612) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974708232082422267924) (lf 127553281785876) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 13872496542763149099064)) (node (node (lf 18144022421519) (lf 1135020364117164060) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224218816401005428890) (lf 1144031961552699476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17047404750) (lf 91270202834976) (lf 17047404750) (lf 17047404750)) (lf 3277077))) (node (node (node (lf 1171591) (lf 3277145) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 95669054717996) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 6493974566855176880140) (lf 15638012101) (lf 15638012101)) (lf 8389533805)) (node (node (lf 113811198713999) (lf 98965106622494) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781442908838841073806) (lf 12080283700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 7969849201842958352398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 679987)) (node (node (lf 3825410071) (lf 1035951068658057312) (lf 3825410071) (lf 3825410071)) (node (lf 12416508055) (lf 737364) (lf 12416508055) (lf 12416508055)) (node (lf 16577650887) (lf 87970996813846) (lf 16577650887) (lf 16577650887)) (lf 1007707)) (node (node (lf 87046200935750735069642768) (lf 1135039055815114780) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139100905971885) (lf 9372081019704308629600) (lf 139100905971885) (lf 139100905971885)) (node (lf 843875) (lf 990896382364074016) (lf 843875) (lf 843875)) (lf 3178785))) (node (node (node (lf 1253509) (lf 3309929) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 9371954890327439704108) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 104463000387596) (lf 44535388872717) (lf 44535388872717)) (lf 1957999)) (node (node (lf 5436088337) (lf 1008900883591462956) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833321) (lf 9298239976024551850036) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085573325) (lf 82473304375316) (lf 123709085573325) (lf 123709085573325)) (lf 8121131061)) (node (node (lf 14563942553) (lf 138546786844700) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119913) (lf 16643981402) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297449857048) (lf 6493974574551758274586) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1139548161054572732)) (node (node (lf 1351717) (lf 1116994970222805022) (lf 1351717) (lf 1351717)) (node (lf 139650796044462) (lf 16845635616) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777095) (lf 108862657576996) (lf 131407277777095) (lf 131407277777095)) (lf 3178801)))) (node (node (node (node (lf 548875) (lf 3260741) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 1144027563506122782) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 5903597691702104670220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 103366441533496) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 138550143057966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 990874390923231246) (lf 130306960629901) (lf 130306960629901)) (lf 16040714415)) (node (node (lf 14161191059) (lf 13825515598) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 1080966172667183162) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609772716176) (lf 990888684977258516) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2040055)) (node (node (lf 18143888187405) (lf 16107044892) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124557991190806554) (lf 1080977167783460942) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16913268957) (lf 104463939911706) (lf 16913268957) (lf 16913268957)) (lf 3293449))) (node (node (node (lf 106501) (lf 3375445) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 139646433181726) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 5903633720499123699724) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 118760409858116) (lf 1958125) (lf 1958125))) (node (node (lf 112711552868493) (lf 2013495303) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155303) (lf 1116988373153300526) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300559) (lf 87970459942926) (lf 114912858300559) (lf 114912858300559)) (lf 1085498367919390896)) (node (node (lf 98966046916740) (lf 17046741118) (lf 98966046916740) (lf 98966046916740)) (node (lf 103915996881045) (lf 136353133035596) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419557713788998) (lf 7231817313704694988822) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 136905641238745)) (node (node (lf 34636696870935) (lf 138546787287068) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064504349) (lf 139646433181780) (lf 33539064504349) (lf 33539064504349)) (node (lf 193520556769312) (lf 7305703374689027883040) (lf 193520556769312) (lf 193520556769312)) (lf 3211543))) (node (node (node (lf 139271) (lf 3473755) (lf 139271) (lf 139271)) (node (lf 26941055131661) (lf 113261241024556) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 7969714092754625363980) (lf 1663051) (lf 1663051)) (lf 8389500973)) (node (node (lf 7600842263877932630150) (lf 1105950) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 990900779202691086) (lf 62127843434573) (lf 62127843434573)) (lf 2007251)) (node (node (lf 5972893717) (lf 1144050653250650119) (lf 5972893717) (lf 5972893717)) (node (lf 12013854871) (lf 16643981396) (lf 12013854871) (lf 12013854871)) (node (lf 9076770979996205891734) (lf 101165136543766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056379)) (node (node (lf 123156108083344) (lf 11677319198) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198956) (lf 666610816820346894) (lf 138551150198956) (lf 138551150198956)) (node (lf 16443580581) (lf 7969885240535582031904) (lf 16443580581) (lf 16443580581)) (lf 3178789))) (node (node (node (lf 1384593) (lf 3285391) (lf 1384593) (lf 1384593)) (node (lf 95119232770189) (lf 102266258800686) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 118756651761676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7584210991)) (node (node (lf 11879456911) (lf 95666572001326) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026328720) (lf 113262180548666) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595529) (lf 7010456383720266088468) (lf 132505178595529) (lf 132505178595529)) (lf 16980582645)) (node (node (lf 50029859676187) (lf 1116988373152940060) (lf 50029859676187) (lf 50029859676187)) (node (lf 1405189058262794264) (lf 131956428636256) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136904298930377) (lf 7305631313796454940698) (lf 136904298930377) (lf 136904298930377)) (lf 1720444884832141422)) (node (node (lf 12148056227) (lf 13825064990) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 11811971120) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 101166210285606) (lf 131407143297191) (lf 131407143297191)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 126450682986526) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044291) (lf 78074720927756) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 107764756545596) (lf 893027) (lf 893027))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349391) (lf 8486430111093989425198) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 7010456380421731205134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129722695761)) (node (node (lf 12013756563) (lf 737287) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 9298122885732774887482) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107619411) (lf 990896381558767636) (lf 6107619411) (lf 6107619411)) (lf 16577781975)) (node (node (lf 10477894764999764770828) (lf 927853678659469340) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 103916399648939) (lf 1080977167783510094) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101255887) (lf 990906277566218266) (lf 15101255887) (lf 15101255887)) (lf 3244301))) (node (node (node (lf 1155205) (lf 3359063) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 1080990361923141662) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 6789095450437302304780) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 14765572166) (lf 2056431) (lf 2056431))) (node (node (lf 918828891447050372) (lf 1089564) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221903) (lf 9298239972726016966702) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730831) (lf 7010555459613533536270) (lf 16040730831) (lf 16040730831)) (lf 958563)) (node (node (lf 84023517438318590189256710) (lf 117653516222469) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 13825163342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 6493974572352735019030) (lf 119311441748119) (lf 119311441748119)) (lf 1121531563521933528)) (node (node (lf 10551816850382935736334) (lf 1135024762163740700) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723570860061) (lf 1144050653250650196) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304993) (lf 96767761055776) (lf 15101304993) (lf 15101304993)) (lf 3162395))) (node (node (node (lf 335897) (lf 3375457) (lf 335897) (lf 335897)) (node (lf 59926672416781) (lf 123156845821996) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107521035) (lf 91268860657676) (lf 6107521035) (lf 6107521035)) (lf 16175177933)) (node (node (lf 1140973581) (lf 123154362794014) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688745) (lf 139650057355316) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418129) (lf 990910674807488526) (lf 62127843418129) (lf 62127843418129)) (lf 2023603)) (node (node (lf 10268893333) (lf 113254932398108) (lf 10268893333) (lf 10268893333)) (node (lf 16577257623) (lf 123159664394326) (lf 16577257623) (lf 16577257623)) (node (lf 48934106603545) (lf 7969849206241004863510) (lf 48934106603545) (lf 48934106603545)) (lf 1711436586065756220)) (node (node (lf 123156108083344) (lf 963869282075574302) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576082975) (lf 936830092997951508) (lf 34638576082975) (lf 34638576082975)) (node (lf 134156258181284) (lf 114359947362336) (lf 134156258181284) (lf 134156258181284)) (lf 3227943))) (node (node (node (lf 1646761) (lf 3457393) (lf 1646761) (lf 1646761)) (node (lf 130304007577765) (lf 8855274920576303972398) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849541) (lf 5682263785514463297550) (lf 121509793849541) (lf 121509793849541)) (lf 8523735119)) (node (node (lf 14026940557) (lf 837768495663366196) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 123157785346106) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 990876590349172756) (lf 123709085556937) (lf 123709085556937)) (lf 16980549813)) (node (node (lf 102264984453258) (lf 927843783054671900) (lf 102264984453258) (lf 102264984453258)) (node (lf 16711622837) (lf 131956831289446) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454570648) (lf 87971265249306) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 14093884496544902529086)) (node (node (lf 6641602578041397330052) (lf 15033171998) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 945866985711370435) (lf 16845832248) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1108016365720617126) (lf 101166881374256) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309881)))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 139646433132574) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 6789068428839538032652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 1044956072446328892) (lf 909411) (lf 909411))) (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 61027123601455) (lf 1035923578652622894) (lf 61027123601455) (lf 61027123601455)) (node (lf 43435743043599) (lf 84671925010446) (lf 43435743043599) (lf 43435743043599)) (lf 13577312605488510795824)) (node (node (lf 46732801187861) (lf 15436128358) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 9298239979323086733370) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 114359142055956) (lf 64327403610181) (lf 64327403610181)) (lf 66528440164409)) (node (node (lf 10478020867438799912972) (lf 113255738097692) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105015911211163) (lf 117653784674388) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034138830) (lf 14765211674) (lf 15034138830) (lf 15034138830)) (lf 3260687))) (node (node (node (lf 122887) (lf 3490135) (lf 122887) (lf 122887)) (node (lf 11611234443) (lf 1144046255204073502) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 7674539165976971395084) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 127557308317776) (lf 2056363) (lf 2056363))) (node (node (lf 43433863667727) (lf 9060384796) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384938639) (lf 102266661453876) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893197967) (lf 101164599672846) (lf 13893197967) (lf 13893197967)) (lf 974931)) (node (node (lf 963853893275631750) (lf 136348368306260) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416606359) (lf 136353267253326) (lf 12416606359) (lf 12416606359)) (node (lf 119311441649815) (lf 7231844335302459260950) (lf 119311441649815) (lf 119311441649815)) (lf 1121531562716496056)) (node (node (lf 53328528793629) (lf 138546787336220) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570745373) (lf 9298276023513268551766) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890961617) (lf 990895282852429856) (lf 123709890961617) (lf 123709890961617)) (lf 3522845))) (node (node (node (lf 1253511) (lf 3514795) (lf 1253511) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 138550008840236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893198019) (lf 101164465455116) (lf 13893198019) (lf 13893198019)) (lf 1941677)) (node (node (lf 2214731789) (lf 139646432690183) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526737) (lf 1144013269855010868) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553901283135817486237712) (lf 5682272796012252938260) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1126035163149123762)) (node (node (lf 10805780629) (lf 123151745007644) (lf 10805780629) (lf 10805780629)) (node (lf 1107986675349635222) (lf 139652339056726) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769369) (lf 114359276273686) (lf 66526963769369) (lf 66526963769369)) (lf 139104664395965)) (node (node (lf 11476967587) (lf 12482723870) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 1130507970409906202) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 127554087092256) (lf 1892455) (lf 1892455)) (lf 3457325))) (node (node (node (lf 1812045835) (lf 3473779) (lf 1812045835) (lf 1812045835)) (node (lf 103915460010125) (lf 113261375242286) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 81373390077966) (lf 130306155323589) (lf 130306155323589)) (lf 17114734831)) (node (node (lf 7674638256168252850316) (lf 98961684070407) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170899) (lf 138550948364346) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 6936696429023057936404) (lf 132505178579089) (lf 132505178579089)) (lf 8121147495)) (node (node (lf 102264984453258) (lf 1116994970222805020) (lf 102264984453258) (lf 102264984453258)) (node (lf 136901614280857) (lf 138554572243056) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558312547387064394) (lf 990888685379911706) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 1148555360443678910)) (node (node (lf 10847144907794660253702) (lf 16912449566) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11953832472922519257092) (lf 12617277500) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282196226605859799080) (lf 104465416306736) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3473723))))) (node (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 113255335444510) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 2056412) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712081641) (lf 118759067680816) (lf 16712081641) (lf 16712081641))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 126455514972206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 7010438366023221690382) (lf 130306960629957) (lf 130306960629957)) (lf 16040911023)) (node (node (lf 10134659219) (lf 1008908580172857402) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 9298086856935755857978) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 87970862596116) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17114800375)) (node (node (lf 15944730714125) (lf 737308) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 1144026463994544204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218701) (lf 103364428267546) (lf 139103322218701) (lf 139103322218701)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 123151745499166) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 7969660049559096819724) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 114361960628286) (lf 811051) (lf 811051))) (node (node (lf 81000834017453136398098436) (lf 3473791) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524510375) (lf 9298122879135705120814) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920480632667160590) (lf 7674566188674247294990) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1085498367919587536)) (node (node (lf 810731505810817156) (lf 16644087928) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 123158993305676) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 5903651740395191353366) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 136905775456473)) (node (node (lf 34636831121431) (lf 117653516222492) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227823600260169882) (lf 123151745499220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 6936768493214165762080) (lf 1843297) (lf 1843297)) (lf 3293461))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 98967589650476) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 6936696424625011425292) (lf 14564335817) (lf 14564335817)) (lf 7584194637)) (node (node (lf 113811198697611) (lf 245765) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959783715651726) (lf 117659824472116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 990896381156114446) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586)) (node (node (lf 5972893719) (lf 1080987064931844192) (lf 5972893719) (lf 5972893719)) (node (lf 16577405079) (lf 15033172052) (lf 16577405079) (lf 16577405079)) (node (lf 14430036119) (lf 7010555464011580047382) (lf 14430036119) (lf 14430036119)) (lf 1007675)) (node (node (lf 10625756950164884619280) (lf 1135043453861691420) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916332548268) (lf 9298240003512342544486) (lf 103916332548268) (lf 103916332548268)) (node (lf 15906709701) (lf 104464342564896) (lf 15906709701) (lf 15906709701)) (lf 3211553))) (node (node (node (lf 1384581) (lf 3359083) (lf 1384581) (lf 1384581)) (node (lf 103915728511147) (lf 8855473077860397006892) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531386436) (lf 108861046964236) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7584211047)) (node (node (lf 5436219409) (lf 11678031918) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 9372026952319524274228) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595533) (lf 5903651739295679725588) (lf 132505178595533) (lf 132505178595533)) (lf 8389566549)) (node (node (lf 14564139161) (lf 139646432690204) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119897) (lf 16912449626) (lf 66524279119897) (lf 66524279119897)) (node (lf 136904298930391) (lf 6936696432321592819738) (lf 136904298930391) (lf 136904298930391)) (lf 1139548160517701820)) (node (node (lf 10773096719422698307588) (lf 1135009369000722462) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1597507) (lf 936838889090973732) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 114360215797796) (lf 131407277777063) (lf 131407277777063)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 117653516222494) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 6493893502061884063756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803241) (lf 114361557975096) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 139649654702126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 82472901722126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1974385)) (node (node (lf 10403111059) (lf 13825064967) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 1116994970223018042) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 96766955749396) (lf 1728595) (lf 1728595)) (lf 17114783975)) (node (node (lf 33537319477269) (lf 16643981340) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559987) (lf 1117005965339295822) (lf 105016045559987) (lf 105016045559987)) (node (lf 138553499295948) (lf 107762474844186) (lf 138553499295948) (lf 138553499295948)) (lf 3326217))) (node (node (node (lf 172037) (lf 3391829) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 1080987063388209182) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 990874390789013516) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 14765555780) (lf 2056429) (lf 2056429))) (node (node (lf 774698310208405636) (lf 9059942428) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 1144009971320176686) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448519) (lf 90169483231246) (lf 14027448519) (lf 14027448519)) (lf 1085498367650955440)) (node (node (lf 98966248267908) (lf 17046757502) (lf 98966248267908) (lf 98966248267908)) (node (lf 6936804533563976614036) (lf 138552156323916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557713788950) (lf 7969687076654419230742) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 136905641238713)) (node (node (lf 34636696870927) (lf 117653784674332) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860085) (lf 1117019159478976596) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556703776) (lf 7674638256163890004000) (lf 193520556703776) (lf 193520556703776)) (lf 3227927))) (node (node (node (lf 204807) (lf 3490139) (lf 204807) (lf 204807)) (node (lf 33538393350181) (lf 11543412780) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 990879888347234316) (lf 5302231115) (lf 5302231115)) (lf 7315497005)) (node (node (lf 927837190414786694) (lf 113258757996574) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 26941189365801) (lf 131953475846196) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192783) (lf 108861181181966) (lf 62128917192783) (lf 62128917192783)) (lf 2007219)) (node (node (lf 3825475609) (lf 95660598870044) (lf 3825475609) (lf 3825475609)) (node (lf 12819161239) (lf 16912449620) (lf 12819161239) (lf 12819161239)) (node (lf 1777753) (lf 7674692293861860409366) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 15033704600) (lf 1080959575597105182) (lf 15033704600) (lf 15033704600)) (node (lf 1135011022429913260) (lf 936826794463068174) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15637979301) (lf 108862389141536) (lf 15637979301) (lf 15637979301)) (lf 3195173))) (node (node (node (lf 1646737) (lf 3375473) (lf 1646737) (lf 1646737)) (node (lf 103915460059277) (lf 7600896323561772761134) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531337228) (lf 14765096972) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8523735143)) (node (node (lf 14026940559) (lf 1008901983103090734) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026295952) (lf 12482936890) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353743) (lf 7305604288900155785236) (lf 132506252353743) (lf 132506252353743)) (lf 2040053)) (node (node (lf 50031738724379) (lf 12080021532) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308765289616048152) (lf 136354475212896) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930329) (lf 7674566195271317061658) (lf 136904298930329) (lf 136904298930329)) (lf 14093884496544902529086)) (node (node (lf 99517413531813) (lf 688158) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 11812167728) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 103365233573926) (lf 135805189808295) (lf 135805189808295)) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 131948912214046) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 5682263784414951669772) (lf 127008023109831) (lf 127008023109831)) (node (lf 1007725) (lf 108864268189756) (lf 1007725) (lf 1007725))) (node (node (lf 13624369291) (lf 3441021) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994343) (lf 8855364992568851546158) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898083468) (lf 7231817309306648477710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129454063665)) (node (node (lf 14161240211) (lf 1106010) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 1008908577555562554) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134467) (lf 104463537258516) (lf 14430134467) (lf 14430134467)) (lf 2023655)) (node (node (lf 10478020867438799962132) (lf 1008918473160097820) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103916399648923) (lf 1117005965339344974) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114603735) (lf 114359544709146) (lf 17114603735) (lf 17114603735)) (lf 3260685))) (node (node (node (lf 1220741) (lf 3408215) (lf 1220741) (lf 1220741)) (node (lf 11745468587) (lf 1117019159478976542) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 6936669403027247153164) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 127556637229126) (lf 1958091) (lf 1958091))) (node (node (lf 918828891648401540) (lf 229383) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 96218744414351) (lf 9298276001523035996206) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448463) (lf 7674638246268285353998) (lf 14027448463) (lf 14027448463)) (lf 958547)) (node (node (lf 10256777027746147745798) (lf 9060434004) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857884217955877012) (lf 123159127523406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384967) (lf 6789122477532624715798) (lf 14564384967) (lf 14564384967)) (lf 1121531563521933496)) (node (node (lf 1318945) (lf 123151745499164) (lf 1318945) (lf 1318945)) (node (lf 33538661785629) (lf 1080981565830021206) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101272273) (lf 7969822190140798730272) (lf 15101272273) (lf 15101272273)) (lf 3195163))) (node (node (node (lf 598057) (lf 3408225) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 126455380754476) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 7674638245168773726220) (lf 13893214411) (lf 13893214411)) (lf 16175177901)) (node (node (lf 2214731791) (lf 126450682544135) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 918833285667848244) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192777) (lf 118756785979406) (lf 62128917192777) (lf 62128917192777)) (lf 2056403)) (node (node (lf 10805780631) (lf 5637390364) (lf 10805780631) (lf 10805780631)) (node (lf 855785096216887446) (lf 131955757547606) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526963769431) (lf 990896381692985366) (lf 66526963769431) (lf 66526963769431)) (lf 1711436586065690684)) (node (node (lf 2617548835) (lf 1080962874132037662) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 16845553686) (lf 69823216705583) (lf 69823216705583)) (node (lf 129757942939812) (lf 118757993938976) (lf 129757942939812) (lf 129757942939812)) (lf 3260711))) (node (node (node (lf 7379454317793767374980) (lf 3482023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 9150422825756193669166) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 5903624714399380570126) (lf 112713566560397) (lf 112713566560397)) (lf 8523735087)) (node (node (lf 11879587985) (lf 12080685108) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 126456320278586) (lf 1482931) (lf 1482931)) (node (lf 132505178579145) (lf 84672327663636) (lf 132505178579145) (lf 132505178579145)) (lf 2007221)) (node (node (lf 10403070090) (lf 963872580610506780) (lf 10403070090) (lf 10403070090)) (node (lf 16711622825) (lf 136354877866086) (lf 16711622825) (lf 16711622825)) (node (lf 1117012018962432152) (lf 90170288537626) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 17114783983)) (node (node (lf 1368103) (lf 15435874334) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1130512370738184252) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 7010609521500759752752) (lf 1908841) (lf 1908841)) (lf 3359035)))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 1080981565829988382) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 6936642381429482881036) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007727) (lf 14765490236) (lf 1007727) (lf 1007727))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770711055) (lf 1080959575597416494) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 6493974567954688507918) (lf 61028197523471) (lf 61028197523471)) (lf 132507191877809)) (node (node (lf 83417800140907063963435012) (lf 15436144742) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 113263388508236) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 118757188632596) (lf 48933972254741) (lf 48933972254741)) (lf 66527500640313)) (node (node (lf 18144022454295) (lf 1008919572671741980) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150620029098) (lf 1080981565829988436) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17047486678) (lf 127553684439066) (lf 17047486678) (lf 17047486678)) (lf 3326223))) (node (node (node (lf 188423) (lf 3178841) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 1135043453861691422) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 7969687071156861091852) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 14765719640) (lf 1663147) (lf 1663147))) (node (node (lf 81604190059559036492267526) (lf 123154362794012) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 8855274923874838855732) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714439) (lf 7674692289463813898254) (lf 16040714439) (lf 16040714439)) (lf 974899)) (node (node (lf 1253401) (lf 136347495596039) (lf 1253401) (lf 1253401)) (node (lf 12819308711) (lf 138552290541646) (lf 12819308711) (lf 12819308711)) (node (lf 14430134471) (lf 7674566193072293806102) (lf 14430134471) (lf 14430134471)) (lf 1121530463204868280)) (node (node (lf 53328528793617) (lf 139646433181724) (lf 53328528793617) (lf 53328528793617)) (node (lf 103916399665325) (lf 1144037459110920282) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890961569) (lf 8560136014899087638560) (lf 123709890961569) (lf 123709890961569)) (lf 3408159))) (node (node (node (lf 1384583) (lf 3408231) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 139649520484396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 990895281510252556) (lf 13893197963) (lf 13893197963)) (lf 16980484301)) (node (node (lf 3288473613) (lf 11543814188) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 9298122882434240004148) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298454544) (lf 5903633724897170210836) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2007157)) (node (node (lf 12416393365) (lf 126450682544156) (lf 12416393365) (lf 12416393365)) (node (lf 1107989974287171734) (lf 15033172058) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103971162662587912732344344) (lf 990910675344359446) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 139104127525053)) (node (node (lf 12013838499) (lf 102260219002910) (lf 12013838499) (lf 12013838499)) (node (lf 17114325179) (lf 138003474497562) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 96768029491236) (lf 57731273252903) (lf 57731273252903)) (lf 3506477))) (node (node (node (lf 2885787659) (lf 3506547) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884133) (lf 11677630510) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 5682272792713718054926) (lf 114912724033677) (lf 114912724033677)) (lf 16175194319)) (node (node (lf 1204243) (lf 1116991671687872519) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 139650460008506) (lf 1532083) (lf 1532083)) (node (lf 132506252353737) (lf 7010483405318030360596) (lf 132506252353737) (lf 132506252353737)) (lf 8121147479)) (node (node (lf 102264984453258) (lf 13690830876) (lf 102264984453258) (lf 102264984453258)) (node (lf 1116994424494424216) (lf 139654083887216) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1558312547387064346) (lf 96767358402586) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3416479)) (node (node (lf 11745419427) (lf 17046683678) (lf 11745419427) (lf 11745419427)) (node (lf 11953868501719538221060) (lf 12617474108) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175145191) (lf 107763951239216) (lf 16175145191) (lf 16175145191)) (lf 3506491))))) (node (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 1008919572671741982) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 5460875833932270125068) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016073) (lf 14765391920) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 131953073193006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 7231799294908138962958) (lf 121509793800333) (lf 121509793800333)) (lf 17114718415)) (node (node (lf 10403094675) (lf 13691297868) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 963872580610719802) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966672) (lf 7231862348601457147924) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16712130791)) (node (node (lf 33537051025429) (lf 15033171996) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550600218) (lf 1035940071327088716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553499295948) (lf 7969849208440028119066) (lf 138553499295948) (lf 138553499295948)) (lf 3227913))) (node (node (node (lf 1597603) (lf 3260753) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 131948912263198) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 990873291277369356) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 14765506622) (lf 614443) (lf 614443))) (node (node (lf 112709673787531) (lf 3506559) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015240155307) (lf 9371909855430677545006) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300615) (lf 7969714093854136991758) (lf 114912858300615) (lf 114912858300615)) (lf 1085498367919587504)) (node (node (lf 83572884127876) (lf 16912523388) (lf 83572884127876) (lf 83572884127876)) (node (lf 134702591025317) (lf 126457528238156) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 6936669408524805292054) (lf 1761367) (lf 1761367)) (lf 136905775456441)) (node (node (lf 34636831121423) (lf 6040485916) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548349) (lf 136347495645268) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 7010555469509138186272) (lf 53332287299617) (lf 53332287299617)) (lf 3326229))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 102266124582956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638077641) (lf 7010483400919983849484) (lf 15638077641) (lf 15638077641)) (lf 7584194605)) (node (node (lf 783705509597364358) (lf 1089566) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715618958) (lf 12080332852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523156041) (lf 104463134605326) (lf 44535523156041) (lf 44535523156041)) (lf 2023669)) (node (node (lf 2214797333) (lf 1135030260460388448) (lf 2214797333) (lf 2214797333)) (node (lf 12819259559) (lf 15435874388) (lf 12819259559) (lf 12819259559)) (node (lf 16577650839) (lf 96767089967126) (lf 16577650839) (lf 16577650839)) (lf 2072827)) (node (node (lf 10625756950164750401552) (lf 11543085086) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1135011022429913260) (lf 9298276032309361573990) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15906709669) (lf 107762877497376) (lf 15906709669) (lf 15906709669)) (lf 3244321))) (node (node (node (lf 1646725) (lf 3457387) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 98967723868206) (lf 97318390292621) (lf 97318390292621)) (node (lf 12248998395249496195084) (lf 990906276626694156) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8523751535)) (node (node (lf 9731956877) (lf 11677319175) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 9372062981116543303732) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858316945) (lf 6789095454835348815892) (lf 114912858316945) (lf 114912858316945)) (lf 8389566517)) (node (node (lf 1269787) (lf 11543085084) (lf 1269787) (lf 1269787)) (node (lf 1405154423310975000) (lf 17046683738) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136903762043081) (lf 7010483408616565243930) (lf 136903762043081) (lf 136903762043081)) (lf 9335178535360133824700)) (node (node (lf 10773132750418941878276) (lf 1144016568389681182) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4765294659) (lf 1130506871703568422) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 14765293604) (lf 135805324288199) (lf 135805324288199)) (lf 3244337)))) (node (node (node (node (lf 548899) (lf 3162439) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 6040485918) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 7674485122781442850828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150666052579047833768) (lf 14765457464) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 918829987132964910) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 5903651735997144842254) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856913489)) (node (node (lf 12013723795) (lf 1089620) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 8855401027962940342330) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 990895282047123476) (lf 5839167571) (lf 5839167571)) (lf 17114783959)) (node (node (lf 33537319477261) (lf 16912449564) (lf 33537319477261) (lf 33537319477261)) (node (lf 105016045559979) (lf 1135020364117213262) (lf 105016045559979) (lf 105016045559979)) (node (lf 16913244364) (lf 108861986488346) (lf 16913244364) (lf 16913244364)) (lf 3178765))) (node (node (node (lf 303109) (lf 3424597) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 1135030259721961502) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 82472767504396) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 114362497499206) (lf 1941707) (lf 1941707))) (node (node (lf 918813498284261508) (lf 102263641554972) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155279) (lf 9150620984139798331438) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967751) (lf 7674593210272011567118) (lf 131405666967751) (lf 131405666967751)) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 1008918475777507404) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 139651667968076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419007622332438) (lf 990876590483390486) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 136905641107641)) (node (node (lf 34636696838159) (lf 1080981565829988380) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064438813) (lf 1135033558256894036) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305049) (lf 7969786161343779700768) (lf 15101305049) (lf 15101305049)) (lf 3277079))) (node (node (node (lf 335879) (lf 3539291) (lf 335879) (lf 335879)) (node (lf 26941055082509) (lf 117659287601196) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107537483) (lf 87970325725196) (lf 6107537483) (lf 6107537483)) (lf 1974509)) (node (node (lf 927837190347636870) (lf 9060384798) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 26941189365777) (lf 136351522422836) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434513) (lf 990906276760911886) (lf 62127843434513) (lf 62127843434513)) (lf 2056439)) (node (node (lf 5972959257) (lf 245788) (lf 5972959257) (lf 5972959257)) (node (lf 16577454247) (lf 17046683732) (lf 16577454247) (lf 16577454247)) (node (lf 53332287348821) (lf 990895282181341206) (lf 53332287348821) (lf 53332287348821)) (lf 1711436586065756268)) (node (node (lf 15033704592) (lf 12080021534) (lf 15033704592) (lf 15033704592)) (node (lf 138551150149804) (lf 16845488142) (lf 138551150149804) (lf 138551150149804)) (node (lf 16443285669) (lf 7969930276531855818784) (lf 16443285669) (lf 16443285669)) (lf 3309861))) (node (node (node (lf 1384601) (lf 3408241) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 837765193840148526) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301387) (lf 127552744914956) (lf 121510062301387) (lf 121510062301387)) (lf 7449927759)) (node (node (lf 10805715085) (lf 1035923580867362862) (lf 10805715085) (lf 10805715085)) (node (lf 1080961228892078224) (lf 117660227125306) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123709085573265) (lf 7674539170375017906196) (lf 123709085573265) (lf 123709085573265)) (lf 16712114357)) (node (node (lf 50031738740763) (lf 1080962874132037660) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622761) (lf 138553498501216) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867454570696) (lf 7969714100451206758426) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1720444884832141374)) (node (node (lf 11611218085) (lf 14362001438) (lf 11611218085) (lf 11611218085)) (node (lf 14161600707) (lf 16845766704) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365787996358) (lf 104464745218086) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3227961)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 136347495596062) (lf 7046832169) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 5903624713299868942348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 114361826410556) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 9150512897748741242926) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 7969687072256372719630) (lf 1695823) (lf 1695823)) (lf 13577312605488510992464)) (node (node (lf 1220629) (lf 15033475168) (lf 1220629) (lf 1220629)) (node (lf 103916265447603) (lf 1080966172667232314) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 108861583835156) (lf 14430134419) (lf 14430134419)) (lf 2023639)) (node (node (lf 10478020867438799962124) (lf 1135019264605519900) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 103916399583387) (lf 9298239990318203011150) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114603727) (lf 990910675612794906) (lf 17114603727) (lf 17114603727)) (lf 3162383))) (node (node (node (lf 1351813) (lf 3424599) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 1144040757645852702) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 7010456379322219577356) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 118761215164496) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 1105948) (lf 1171471) (lf 1171471)) (node (lf 105015105904783) (lf 9372062977818008420398) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 7969786151448175050766) (lf 131405666967695) (lf 131405666967695)) (lf 958515)) (node (node (lf 14429659287) (lf 123154362794068) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424645268) (lf 126457662455886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577667287) (lf 6936696430122569564182) (lf 16577667287) (lf 16577667287)) (lf 1121531563521802424)) (node (node (lf 18144022470681) (lf 131948912263196) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810925) (lf 1117010363385856086) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101272225) (lf 101165807632416) (lf 15101272225) (lf 15101272225)) (lf 3375389))) (node (node (node (lf 79791760605869320014184452) (lf 3440993) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 131952938975276) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980291) (lf 990888684440387596) (lf 13758980291) (lf 13758980291)) (lf 2072813)) (node (node (lf 3288473615) (lf 138546786844677) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 98962086985780) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192721) (lf 14765113358) (lf 62128917192721) (lf 62128917192721)) (lf 2056371)) (node (node (lf 12416393367) (lf 117653515780124) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287270054) (lf 136353804124246) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769429) (lf 104463671476246) (lf 66526963769429) (lf 66526963769429)) (lf 14020088513050675347516)) (node (node (lf 3422871587) (lf 1116991671687872542) (lf 3422871587) (lf 3422871587)) (node (lf 69823216705567) (lf 792718203456716826) (lf 69823216705567) (lf 69823216705567)) (node (lf 134155989450916) (lf 1044956070567280672) (lf 134155989450916) (lf 134155989450916)) (lf 3309863))) (node (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 9297996778346138517550) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849485) (lf 6493920524759159963662) (lf 121509793849485) (lf 121509793849485)) (lf 7449731119)) (node (node (lf 14027071633) (lf 12080701492) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 131953878499386) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353741) (lf 6493974571253223391252) (lf 132506252353741) (lf 132506252353741)) (lf 2023543)) (node (node (lf 12483518610) (lf 1008908577555300380) (lf 12483518610) (lf 12483518610)) (node (lf 16711622809) (lf 138553901154406) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187843141784) (lf 91269800181786) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 17114783935)) (node (node (lf 10846892702916925472774) (lf 16107044894) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 46734412161093) (lf 138003474776124) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642343) (lf 990895283926171696) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 1117010363385823262) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 7010429357724455305228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 127555966140476) (lf 909387) (lf 909387))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169894) (lf 1116988373153251374) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182758551622) (lf 6936696425724523053070) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 132507057856721)) (node (node (lf 83418980732527781374738436) (lf 16107044869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996995733) (lf 13690896460) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308436063486623812) (lf 1044956069761974292) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 13872496543863466164312)) (node (node (lf 18144022454287) (lf 1080977167783411740) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150620029082) (lf 1117010363385823316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17047486670) (lf 90170691190816) (lf 17047486670) (lf 17047486670)) (lf 3195157))) (node (node (node (lf 319495) (lf 3211609) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 1144050653250650142) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 990876589812301836) (lf 14027399365) (lf 14027399365)) (node (lf 1126030764565676202) (lf 15571058792) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 81605370651179753903570950) (lf 126452897726492) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7010555477762724118670) (lf 112162266251316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893165199) (lf 990895281644470286) (lf 13893165199) (lf 13893165199)) (lf 811091)) (node (node (lf 1677910037) (lf 123154362794074) (lf 1677910037) (lf 1677910037)) (node (lf 12819308695) (lf 139651802185806) (lf 12819308695) (lf 12819308695)) (node (lf 14430134423) (lf 7969714098252183502870) (lf 14430134423) (lf 14430134423)) (lf 1024123)) (node (node (lf 53328528777241) (lf 1080987063388209180) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021045) (lf 1080990361923141722) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622460577) (lf 103364830920736) (lf 123709622460577) (lf 123709622460577)) (lf 3490079))) (node (node (node (lf 1646727) (lf 3457383) (lf 1646727) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 918828887621337132) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 927853687049044106) (lf 103363488743436) (lf 927853687049044106) (lf 927853687049044106)) (lf 16980484269)) (node (node (lf 5435957261) (lf 11543830572) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849705) (lf 1080962874132348980) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553901350691461164236816) (lf 6789077440436839301140) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8389599349)) (node (node (lf 14563877013) (lf 131948911771676) (lf 14563877013) (lf 14563877013)) (node (lf 1107989973884518550) (lf 15435874394) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103972048106303450790821912) (lf 14765178902) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1139548161054703836)) (node (node (lf 11476983971) (lf 1008908577555300382) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866543) (lf 16845586458) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 990895283120865316) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408175))) (node (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 130303739076749) (lf 117659421818926) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960662733) (lf 5903633721598635327502) (lf 130306960662733) (lf 130306960662733)) (lf 16175194287)) (node (node (lf 1543675923) (lf 12483338298) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 918836584202731578) (lf 1466531) (lf 1466531)) (node (lf 132506252353681) (lf 7674566191972782178324) (lf 132506252353681) (lf 132506252353681)) (lf 8523800679)) (node (node (lf 18143888236565) (lf 13825064988) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (node (lf 1558312547386998810) (lf 101165404979226) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3514795)) (node (node (lf 127005338427555) (lf 927853678659469342) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758931139) (lf 16845865020) (lf 13758931139) (lf 13758931139)) (node (lf 16712016103) (lf 108863462883376) (lf 16712016103) (lf 16712016103)) (lf 3522875))))) (node (node (node (node (node (lf 286731) (lf 3227973) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 1080977167783411742) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 5682236762817187397644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016041) (lf 127555160834096) (lf 16712016041) (lf 16712016041))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 136351119769646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 7305586271203111387150) (lf 130305886822541) (lf 130305886822541)) (lf 17114718383)) (node (node (lf 12013707411) (lf 13825064965) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579221) (lf 102260621869114) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906933904) (lf 990882087907393556) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16712130775)) (node (node (lf 33537051025421) (lf 15435874332) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178115550791936065562) (lf 1117004865827717196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15034196172) (lf 990896381961420826) (lf 15034196172) (lf 15034196172)) (lf 3260681))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 136347495645214) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 81373255860236) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 108864805060676) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112711552835723) (lf 3539327) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 1080959575597465646) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448523) (lf 990879888481452046) (lf 14027448523) (lf 14027448523)) (lf 8892402629997261095088)) (node (node (lf 810731505810817156) (lf 16912539772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 131955086458956) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 7010456384819777716246) (lf 48934106488855) (lf 48934106488855)) (lf 136905775325369)) (node (node (lf 17044242358287) (lf 136347495596060) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064504365) (lf 138546787336276) (lf 33539064504365) (lf 33539064504365)) (node (lf 193520556769360) (lf 7231916398394055458848) (lf 193520556769360) (lf 193520556769360)) (lf 3162391))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 7674566187574735667212) (lf 15638143177) (lf 15638143177)) (lf 8389501005)) (node (node (lf 927820697673220230) (lf 245767) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8781505959233624260750) (lf 123157382692916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 107761669537806) (lf 53331750412365) (lf 53331750412365)) (lf 2056437)) (node (node (lf 3825410069) (lf 1144037459715145824) (lf 3825410069) (lf 3825410069)) (node (lf 12819259543) (lf 16107044948) (lf 12819259543) (lf 12819259543)) (node (lf 135804116066455) (lf 990893083158052886) (lf 135804116066455) (lf 135804116066455)) (lf 2089211)) (node (node (lf 10805772432) (lf 1144008871808172062) (lf 10805772432) (lf 10805772432)) (node (lf 138551150198964) (lf 16845471756) (lf 138551150198964) (lf 138551150198964)) (node (lf 16443580613) (lf 7674737335355692335136) (lf 16443580613) (lf 16443580613)) (lf 3277089))) (node (node (node (lf 1253521) (lf 3539307) (lf 1253521) (lf 1253521)) (node (lf 103915460059301) (lf 9297969756748374245422) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531386380) (lf 114358605185036) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7584211023)) (node (node (lf 10805715087) (lf 95666437783598) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026328744) (lf 112162668904506) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709085573321) (lf 6936669407425293664276) (lf 123709085573321) (lf 123709085573321)) (lf 7852433461)) (node (node (lf 32437673631771) (lf 11677319196) (lf 32437673631771) (lf 32437673631771)) (node (lf 11511308765289616048152) (lf 126458870415456) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 7231844337501482516506) (lf 136903762043033) (lf 136903762043033)) (lf 2089087)) (node (node (lf 99517413499043) (lf 13690830878) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 936839988602601510) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 96768163708966) (lf 128108608413863) (lf 128108608413863)) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 123151745450014) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 990869992742436876) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 104466221613116) (lf 909421) (lf 909421))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 9371864819434403758126) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707800064226900869260) (lf 6936669404126758780942) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856716849)) (node (node (lf 14161207443) (lf 1106004) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 9150548933142830039098) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603027) (lf 103364025614356) (lf 6107603027) (lf 6107603027)) (lf 2089207)) (node (node (lf 33537050976269) (lf 17046683676) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559963) (lf 1144027563506171982) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553499295948) (lf 7969930273233320935450) (lf 138553499295948) (lf 138553499295948)) (lf 3195149))) (node (node (node (lf 565253) (lf 3473749) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 1144037459110920222) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 5903651734897633214476) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 118760544075846) (lf 1941675) (lf 1941675))) (node (node (lf 7527046280383705464964) (lf 229381) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458762415) (lf 9298194936729743179822) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858267791) (lf 91268994875406) (lf 114912858267791) (lf 114912858267791)) (lf 974965)) (node (node (lf 10256524826167014998022) (lf 113258758045774) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9002857885867424759956) (lf 13825114190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384979) (lf 84672461881366) (lf 14564384979) (lf 14564384979)) (lf 136904835801273)) (node (node (lf 10551816850933027127310) (lf 1117010363385823260) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 68723570860077) (lf 1144046255204073556) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305041) (lf 990888685782564896) (lf 15101305041) (lf 15101305041)) (lf 3293463))) (node (node (node (lf 335889) (lf 3318163) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 11543461932) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107553867) (lf 90169349013516) (lf 6107553867) (lf 6107553867)) (lf 16980517101)) (node (node (lf 1187857) (lf 9060433950) (lf 1187857) (lf 1187857)) (node (lf 62125695688749) (lf 138550545711156) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 114358739402766) (lf 62128917192781) (lf 62128917192781)) (lf 2023635)) (node (node (lf 5973155865) (lf 112155286552604) (lf 5973155865) (lf 5973155865)) (node (lf 16577454231) (lf 14362034262) (lf 16577454231) (lf 16577454231)) (node (lf 66526426882133) (lf 103364159832086) (lf 66526426882133) (lf 66526426882133)) (lf 14020088513050675347516)) (node (node (lf 123156108083344) (lf 927840484519739422) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 693635713119502356) (lf 1564735) (lf 1564735)) (node (lf 134156258181316) (lf 990906277968871456) (lf 134156258181316) (lf 134156258181316)) (lf 3162407))) (node (node (node (lf 1646745) (lf 3441009) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 7896044228741662457902) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 5534689832924518449166) (lf 114912724082829) (lf 114912724082829)) (lf 7449927727)) (node (node (lf 11879456909) (lf 1116988373152940039) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 12482986042) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 7969687075554907602964) (lf 132505178595473) (lf 132505178595473)) (lf 2072821)) (node (node (lf 85231410240267290920763402) (lf 12482723868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622745) (lf 139653010145376) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 990879889286758426) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1720444884832075838)) (node (node (lf 12148121765) (lf 737310) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 936849884207251512) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996326) (lf 14765309990) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3277113)))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 138546787287070) (lf 7046897705) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 6051198665889813790732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 118759872987196) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 9298086850338686091310) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 990876589946519566) (lf 44535523106831) (lf 44535523106831)) (lf 13577312605488510992432)) (node (node (lf 46731190542357) (lf 15033491552) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740197) (lf 1116994970223067194) (lf 101716973740197) (lf 101716973740197)) (node (lf 117661905731730) (lf 990906277163565076) (lf 117661905731730) (lf 117661905731730)) (lf 2039929)) (node (node (lf 10478020865789331144716) (lf 113255335444508) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015911276699) (lf 9298276019115222040654) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114521807) (lf 118757591285786) (lf 17114521807) (lf 17114521807)) (lf 3244303))) (node (node (node (lf 1613957) (lf 3473751) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 1135039055815114782) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 7305604284502109274124) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 14765654096) (lf 2056395) (lf 2056395))) (node (node (lf 43432789811215) (lf 8926167068) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015105872015) (lf 9372080992216517935150) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893198023) (lf 96766553096206) (lf 13893198023) (lf 13893198023)) (lf 974947)) (node (node (lf 14429642899) (lf 126452897726548) (lf 14429642899) (lf 14429642899)) (node (lf 12819308723) (lf 131955220676686) (lf 12819308723) (lf 12819308723)) (node (lf 14564384919) (lf 7010483406417541988374) (lf 14564384919) (lf 14564384919)) (lf 9187586568371679461560)) (node (node (lf 18144022470673) (lf 136347495645212) (lf 18144022470673) (lf 18144022470673)) (node (lf 68723570810909) (lf 9298239994716249522262) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101206689) (lf 7674692299359418548256) (lf 15101206689) (lf 15101206689)) (lf 3490077))) (node (node (node (lf 1187975) (lf 3490145) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 136350985551916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 96766418878476) (lf 13758980235) (lf 13758980235)) (lf 1941709)) (node (node (lf 5435957263) (lf 138546786844679) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 1116991671688134708) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553310987325458780586000) (lf 127552879132686) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1728691)) (node (node (lf 14563877015) (lf 6040043548) (lf 14563877015) (lf 14563877015)) (node (lf 1107989974287270038) (lf 138552827412566) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426865737) (lf 108861718052886) (lf 66526426865737) (lf 66526426865737)) (lf 1711436585663037500)) (node (node (lf 11208532131) (lf 1144013269854748702) (lf 11208532131) (lf 11208532131)) (node (lf 69823216607263) (lf 846761398985261082) (lf 69823216607263) (lf 69823216607263)) (node (lf 134156257886372) (lf 14765260832) (lf 134156257886372) (lf 134156257886372)) (lf 3375405))) (node (node (node (lf 1006739467) (lf 3424627) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 112161863598126) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 990873291411587086) (lf 121510062301381) (lf 121510062301381)) (lf 16175194343)) (node (node (lf 14027202705) (lf 98964972666932) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 136351925076026) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 6789122476433113088020) (lf 123709085556881) (lf 123709085556881)) (lf 8523817079)) (node (node (lf 12483518602) (lf 1080966172666970140) (lf 12483518602) (lf 12483518602)) (node (lf 136901614280873) (lf 136355548954736) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117015867454455960) (lf 7969786158045244817434) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 17114718399)) (node (node (lf 88859811084653856798556166) (lf 16643981342) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 1130531062436134972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500754985) (lf 103365904662576) (lf 66527500754985) (lf 66527500754985)) (lf 3440955)))) (node (node (node (node (lf 1597579) (lf 3490127) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 1135024762163740702) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 7231790286609372577804) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 108864402407486) (lf 909355) (lf 909355))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 8855401021365870575662) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364581849158054887438) (lf 7010483402019495477262) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 132507057660081)) (node (node (lf 83418980840614172431630340) (lf 16107217008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 117661435084876) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623764) (lf 14765162516) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 13872496543863466033208)) (node (node (lf 34636831121435) (lf 1117005965339246620) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150619963546) (lf 1135024762163740756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139653010866382) (lf 7969741125347505913888) (lf 139653010866382) (lf 139653010866382)) (lf 3227925))) (node (node (node (lf 581639) (lf 3227993) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 1144052852273938462) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 84671790792716) (lf 14564270277) (lf 14564270277)) (lf 1941613)) (node (node (lf 81605370723237347941498886) (lf 138547525812252) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715651750) (lf 113261777895476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714383) (lf 103363622961166) (lf 16040714383) (lf 16040714383)) (lf 811059)) (node (node (lf 2214797335) (lf 126452897726554) (lf 2214797335) (lf 2214797335)) (node (lf 16577454265) (lf 14362001492) (lf 16577454265) (lf 16577454265)) (node (lf 118211661586583) (lf 990879889018322966) (lf 118211661586583) (lf 118211661586583)) (lf 1040507)) (node (node (lf 10625473221738958618640) (lf 1080990361923141660) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021037) (lf 1117019159478976602) (lf 139100906021037) (lf 139100906021037)) (node (lf 1013430876934635680) (lf 7969849211738563002400) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3522847))) (node (node (node (lf 1187973) (lf 3506535) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 1080958476085837868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 990896381021896716) (lf 1679437) (lf 1679437)) (lf 15906480301)) (node (node (lf 3288604689) (lf 918828890909671468) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849681) (lf 1144013269855060020) (lf 132503030849681) (lf 132503030849681)) (node (lf 114912858317001) (lf 990874391325884436) (lf 114912858317001) (lf 114912858317001)) (lf 8121131093)) (node (node (lf 12416458905) (lf 136347495153692) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 16107044954) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 127553416003606) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1139548161054703804)) (node (node (lf 801734203301724323) (lf 1080966172666970142) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 17114325167) (lf 138003474546720) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 103365099356196) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457327))) (node (node (node (lf 1812062219) (lf 3375481) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884109) (lf 11677679662) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 6493929531958414721038) (lf 121510062301325) (lf 121510062301325)) (lf 17114718439)) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 8855364999165921312826) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966728) (lf 7969714097152671875092) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8523800663)) (node (node (lf 18143888236557) (lf 688156) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064422427) (lf 139654620758136) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696388194831515674) (lf 7969840201240773361690) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3383707)) (node (node (lf 15503581351) (lf 112155823800350) (lf 15503581351) (lf 15503581351)) (node (lf 918844288368394372) (lf 936853182742134846) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136905372803303) (lf 990906279042613296) (lf 136905372803303) (lf 136905372803303)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p28110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1527b6c0551e96028a7b5c67b09d61a8a7b4c6790ef13d9e33b85ee9087210c44e88510b4d3d9638385630e613d8e17d83549ec31bac30185ce9ebf1d1c3a482ad07c120960e1882510d21f1a3c2c87d0f0a015226dc4db1e873d0c02a4f5d93920f4c4ec4f5b898216827acc15500e50aa61548200924f070c493855e9eaf20ec3d3c8890f4d3d562b580729ea721744244875912221d43614f518382246e48d87aa9e9f20f43cec88b0f393d3649381c49e9723d43c14f498f8a071279dc14b1d693aae07e81308fcb0b541b487ed0fc91e3e755878e97ef13f40394bf3808601141ae4877910a21dc361483f90fa20fa5f2c7c10f2b22243ca4927907e246e43e87c491eb222c3c748dd9e961b3431887490d8e3cec7a486030d4a1a8c2e787330ba2089c07b803700e63a5c02385ef124e23fc48d8be5075e0eac46e81ef11e92f965fb8be50bb62fca7a5c6cd0c621b1c30486a308861cc27a4c6030d9a1b1c39881630e653d1e3c7888b0f513d161f9851c8f0f01543c388409e871e1443e88229e831d241e44f3b8c621d2436386031e761a942e8826d07893cfe075807282ef058c039417582ee006c0ba4f3d84e60f2279dc6cd0dda180c399831f0ba13ce616d867d05853cde72286e30c2a1d322c0c3851e66160279ac35d06aa042c0aa81389de71d1c3438ef29e671ff4400884c9e631d1c385867f0ef13cbe2d58e6f9cde210a785cf0b0ef120d64428834903f216440f4f2d82c6089c07b80729cff1d0c0b58e7e9e5720043fe485d90e6217244dc4130bd91dae44d87f30e7e1dac35d83809e53214c2d44f279ce22232792c69705920afa791c74302da15f2790c07105d93c7e44888529d8b17047624f1d8dfa19ac3b44f1b81d2031a2eec4050bb93c0e2b88f029e33138c2604f1788a6122a3d8c16f0f8222243d84f158f8e3c4e3c380549e231f143f6c87d0fd91fc642787f09e1f14442954f0d8ca21a8a783c6651e0d3c2e368839a9d8319943b4486590ca189a3bdc77b111d1dfe3a0889b113e1dfc3bd888d108a3b0430a87529da31d0422686471da13c2611e863c9e0f1d042b88f0310861da43bf86af111a1d32782c89d10853c0e3a0857d0af6187476f476f8e7e1dba780c8530b553ace20981cc90af19c43b745718e7a226c44f877f0ef6223442285708efb1df442b4e4d8e9239321b5c0551d660daa2b8c57d0af61854359874c8adb153429542e98ada01bc2b842e785d201a41734eff8ca60f3277ec67b0c793bee22d8459004d3be639f86fd0cd61daa2efc5c10bbd3bde34084130e2217c277ac4531da52b5e3718ad68eaf1b8c3ab4ef387ba1de2778c3df0ef1218e10f82190ba1205e3bf88630c4d1f6e40b88590fb5212e3be884a9ddf1cfc776874d1ccb22343bf884311363992776c44f0ce21cfc35786b30ed214142bc4eeb91222112774c45708aa009a773c7690a0b14144224ee5804605ca771c09307de044c0134ee185520baa76fc6b90ed13b7637f8768902b21cc40a4edb8c8a1324225809b08cd3b6634b8ed7911e22444364ed59c8221aa769c65f1d393b4644f877b108a226c3bf888d0e9a1acc2bc4ecf8cca3b3639f876a9d971bbc32a85d09d93196474e4ec79d76226a762c4050bbd3ae614480ef05d50a763b88eb905393b0e313884910e62192760c7410af21acc3a84ebf8c523afa3b4c73f0ed13afe37785d0902715e42338843113a204a75ec8431d77227444647df90e61f7a75cc7df10e6228a75bc0cd0196006c03381389d6b0da402a8eb38fde1e1e43487869d630bfc36c810f06ad0cd61f3841686570cac36583349d5f03cc0e840ab806209cc0554ead8f3a3aae44587c29d5303640df41078212041c36c4ea785ea0e6a752c71502713a8e17983569b9b00cc376812a839b1c4c0e64dc98a5e14d436c4dc79b8e37242118dcc9b8f10942178dc69d4300cc0ad80728bd317a431e43eb896e0fac20a4e9f83ba091274ec749046e18f274dc6811d33114c31e4e97808a08740394123820a048a74ac10502b6048a29dc5410a761b62749c15f038d3a4621b84ab0a0d3a3e6ec86931ba13a3613982ec9d1703b40e34e89806202aa3e5c88b0f953a1e0af81ce901b222440647f58fea22443dd4e858e7a3a0c2be838310861ad43aac77f111a1d52741c73d0fe61fec3bf877d111a212c2bd857d0d6618543aa4e8187a202e40d74e7f870e1b042bf4e7d8e8a1954377875e9cf7111403946118c22185c36183811cf321dc44287f69cef040c0944e7580ce15ba739c50d0a9a14a2738c89d0fe5396e72d85a69cdf227442845058ef6227a27fc4ff00d6141212ec64b04b939b617a83329cd715342d34e698f5621f43cb4e678e2a1b62732c73f0ce2113c3b486b90af1398e39f83d502ce0eb411783849cc310fc3984e5f82da0e2272ec2fb0db1396e72088509cb31b9432483b50e9d395e3a482fb0735394639f81671ca21dfc44687510d5e1ad43b683831cab227c729c8910fe9394639f87f311360e0c35d876c84bb026c12e4e4f85e20e02726c2fb047a0e6a725c4410c19392639f8843108a1dfc3bd888d113e1d3430787689c8f05b4118857b0d820e22410c79511122082722c7410a1e15e2721c74102da0e12720c89d1135073634181ff0be1072e0e58067039938fe033806d05d9) (ReplayFast.packedGroup 6 0x19547f8481f811603122a8c54d0c263ca20eac44f0a22216c42f8eeb103e20e42bf84a3034e14b205bc4050cda113c28887410e0217043718e451092211c40e885d106a21dc251849d0bba177c29480b9016e10c410581d50aa21e243ea81f4a01b14442a78e45201714a441a88468fcf1f9c3c4500984161e12803c15b024d401611e839aa0073fe42be500187aa1ff47e74fff8116033216ac7890fce0b527fec1ef06593fee44f8eeb1c9d3fe675e874e9fef19243a74fe9837205a47f446139dd61dec3094ff58dda0cba7f9c1330f4e1e027f8c6ef0b9d3fbe32d875c9fdb022c0634feb8b761ce27f4c57b1fcf39bc2d44fe58b0e1d727f1c6470e993f8675e87509fb708c47ed4fdf8dba191c7e48fdd9d7a1d327edc3b10e9e3c9c1c24fd981d6032a7ebc81d10913f5632d875e9fa715542d34fd181ea07227e5c19d0b553f262888fc7889a15e27d1cca90346322a7bec6e90e653db622785789e6f147479ac80b108d3c2e36f85550e393bc62a9871c9d6f08c41c44eab8452183240dc81b106a14a2746c0e9019539fe11688649cbf0f9c20c4e518a9e1c72727c44d1c89391e01f8fc8986700a47b645818e86160214ec73f0539204e3a0881297e70f44723489d845e3f2a448c0411f8d222e17f8fa29113113473f488597e63cd2309c73d1e6d184630986108bbb1c042ee48838e8e3c2a43ec3b11ca121ee3a18e5e8cdf1cfc33748798e8e3bc2439c18b186521c63a18e4e90d300ec75542a9808a0aa2433c73f1ef921660218eb6906303bc74643858e860e1208dc02b0235078e01681e287f300bc1fc43f7805e0fda1fdc02f07f5028601480a0813b00a404e409f8052027a051c029014504ce01d8132826300ec098412f807604ba08fc02b023d02ee01c80ba817f00e405f40bd807202f20fbc03d03ed07d601e81f4824300ac09041e5805a07920fcc03d03f10476015811c881300fc204440b807e102a203c03f080d103601f840c8edb1cfc3b6482b912220aa407c89d1061202643488088fa721a43e9479390d21e4a3ccc8690f31201e434880e900321f440347d190fa1f423d5c87d0f551e7e43e879e8f7f20043df47b990021ee241cc85910711ef642c87bc8f6f21643db486590e62192430c87310e120b644288828fd722143f5480b910a20b23ffc7ff1015209e3ff882690231ffc408484f909e21823f3c84f0fcd1f5642787d48f9b213c3e64805911620123d9c88b0f651f3e44487ce8d8721ec361478b90f21b0a313c8670c4d01563c580548f131e2402a47838f0601523c0c78100a91ff63fe8801114e3b327e7c3d502da0e0c360873f070a189435d861f1d9a227c422c891108a15fa42bc73f10ad0e063a1838087131d0c1c443838e860e0a1c3c743070d1d3639e874c8ea71cf43a9457d8e8215f22bcc7410af115ee3a0857a8aff1d042bf4fb580823ed27d5c6531f553e463a38f909ed31d1c7b44f1b80823c6a7cbc6511f2d23763a288dc9e7308cc79c4ea580863a92055c0ef01550cd602383349f9b19c476e4ea78e923a9a1f5c04707d53a560198e94824700cc0914201808a080220cc04708311076023841c882f011c20b4415808e105220dc04708351de63a3877887471d241d147618e8a1d82058c031016102b601880ac825300cc094412580660492064c0410191033602080cc9cef00cc73b4139808604e2065c0410195031602080c4818f010406340af806202ba059c0310165049e0198126825700cc09541f1806a07c21ffc03707fd0e6e3a4839a873b1d241ce439f8e920e7a1d0c7490741396639e8e588ecb1d143b247638e8a1d8a3afc7450ebd1d763a2875c9f6f01047db4f618c9a3d827bac6531ee93f2e1d78c4f82da3a0c721424b849e092c6274fc98846136a7e3c0c5011a023e047863c8fe71fcc44e887f0e393f165bc8a89059e29627e1c41907da1b62614cc2919b6060c6914fc18486090436c8fbf8a2614540134fbd9b7a38542d28e169f77008c00d845c9f73006c28b4fb781d612a47dac08f018d3ece11e83d905853ec6020804505813ebe0ff8f669f5b1bac30187308ee31c1c33d85ff113519be33786fd0ee13eae1718f949bdb331414a8dec9f430dd47d04e618dd639842e74aaf9af605fc62b473b8ce619ac55747398e721b1439d4c5f98be34440c48dc09f5305840e84f558ad23d527d3c17d031230f27d2c15702aa1cd27d1cbf30042042c100835c9f430dcc0394f9f8e12182c1b987329a733234604818318e532866508d39034e359a7cecd6f1a7e069c6534f9b802a005c0b94f9993f22db40dc898c9f2f19ec27186a89f2b19ec27786a89eef19ec30484e90d453c7e3fe88011eed1d5639e8754911f3c7c4474ebb8e7a3aea7c9c1471d691d3e39e874e9f231c0c7b44f8f8e063bca3ecc8730fb13e366ef8d0f061638227c5c44f1c891d4639e87509c9f08c47274f678bfe1c147b34f8984c618f27c3cd031f0b31340c18d709f0719ec27586a89f0317fc33b86a49eff0f5c4624f7d8a2215ea75dc74f0ed73aec3b5481d90e62072621cc331886060c6b14c3382fa06246194f7b8a6615ba3aac7550fe53de62dd8eae9eef229c77c4f75806200d416d823305093dbe3768f6e9ee718d43544f718fbe1fe273cce790d853dbe019803505e60dc41984f4b9e96)) (q (ReplayFast.packedGroup 6 0x3540698daaa25b056c190837aa25701fc05e512981c2035c64d51278f5604ba892c0e9055a3d7c44851238f12213c2fc51218a9a154c5a44ba98a2214345d44ae5a2422b943738bb0a2431b7c3708ad89cbf10d472f511f875a25aa88ed11d074e0ea44b2511d948a0ecc4b7511b855a03a41725119876e25923fac3d104623a043fa8384a22f0ee43248752a22b08dc88590cea2271d2417d8e66a2230574095510f846e0e7a886c16120ae15ba885c6cb0741066604d8198a1c70bec871430386060e82884c54d0232441e286851ea20b03b4059510381ce032a880c11b21ff1e743d450fd8d0218f287dc08502e543e60458172a1ef03940594c9f834e327a87ac6f1077a0bd43af862f074143ce08c830ea1e30bec1ab40b7816e2d7a877c3dd047a3bcc36883a2a1db1b743a850eb87723fde3718ff6a1670bec1ed90b3216d43a61ce839f0da218d43bc50e785f60f6c1ce50e580ce0baa871c3d921c308f41d150df87da145a86ec44d08d1436e08c8522a1a73c4c86950d99eae15723dacf050f69435e37b876ca1ab044c28b801f02e541661ee9058a1a721042ae50d18dd21cc2867c65d077e1d7a84bc709212d433637f876ca19707fc1ae50c9821604e2445c88b040200740b950c78d72431630e8578a18705d46b24ff586e23fd2860c8a5112e1dbc3b6860f217f1abc3a650bd8d0a42de38790b587b61de2859c6350745416e1188e42816f02dc5bd90b720b6211c426884b10161fac3dc8f2b114a42d42d6858313122c9c0b490bf15ea2d1c28790b3217a2d4a85fcfcf215e398c1d28acb14aa1bc485c50bd8a1e42f45bb86df0a9e147c73e8119077a2b2a85ec50f0e1242f2859c591166e19c438a90bd16ee1bdc76683cf07ae2a1485983d515e942ce17d9005074a0ef41df8acb2166295285ec6e90e6a0d7c1b88acb0dce046429183f30caa39f42eb90bb874a078418950b5a0b6212c45280b716f6166c85a859ca0b72d1c287905aa16b3c7485a50b98cba1d7a84bc6ed212d42de05b8b7b16f22d1c287903916ee42dc2d6898902d215ec423884b10161fac44b86eb0dc61c2439a835f06e22b2c1db9011023218fc189852303c20fcc2eb50b796f202dc5bd859b0b3a42dc5a350818dee420285bd0270c261bf444f90b596e2104c0e690a7150942ae426884b1e56229485550b3813604640cb50b180ce0492857c3a91f9d0a76339829c91371a04388889aa15b0f5c3b650ab87aa1dbc854c76d0c3e1aec1c450a787ae428a852c3ab10e1428e339876e9feb0bcc7fa50a18dc61d4284fc6f10ebd416e2bd81691311220e82d88830ebd0a861af8356816f0a8405b8b7915ea21e45428b4704620f440b6850f0af621347958e43213b0e9473e48798e1e1a1c43c509b8dd21cd284cc2fd040121ee1e8823110f5425e1b88734a12b0f44118884d1e5621ea834d069070d422630b874e913b08cc16142d7846618f2150c0b70e1e248448e8b4715ea143c0b6857b109221343ef881d0f7e0b5c3bc86850d0e2cdc54283d1113a0a8216bc16d168e143c2bd884d1e560f3c1ef8a850462390c1d88988854308c40b6844f0cea02e482f8e8109460a7c0d882a101c2108c10382d7027e1f9a63ac16d070d02de05b83db05f61c3c3a387411de63cc43bc86350cc21a141cd83a3074a05947ff90891092213440e87b9212a1d641de83bf168e2a145b88b3713121b645658a5505ce170422780b90226046473f8129032e094463a509595622f0c5ca8589089e02e42c984a3080a2eda05bc3db05f61c3c79887790c6a1a141d190950b26248448e8b71166e2d4c05b8b46a12b3bcc7ff8a85166e26245b481cb017206e4654509382d24246287857aa11f07bc199508d85ea3f04753508b889e19d425150898af615f4287844f1711421e1c986d8a10b06e44c450839df618f27fec6f31ff942063a68ec70ed941fe7e083a0a0fb195c37985cea0f718842bc50798c921d3283bc231053d40463729010a0eb0ec47418fcea0e719cc54950718a9e1472837c6471ff141b60f785d0a0d715c43b650698c4a15f273fc6751cfd419e241863ca0cb0edc3728750853f02e433a829e9aa3066c0cf8d509e2b3c540df456d8a1a15b2831c6dd1fc5418631d8286a0bf113c05c867509412b860dc8d7095772aec57083a916312aee1db83b1157541762298598910718a43178882a0b71b1436587790c6a0e6a82cc687047a220a82bc06b039d41560338508a0a7059c1c1505185ea0cba827c38f02e9413613d863ca0971e743c1504983de411e32c85d6a08b1b8c7f18ebd1c9d410e1178384a0831a2431e487d87aa21f281fc2f50db140f6405882d10ee147c183871e9e8710c410b84d99e86136281dc84b114a1db281cc6f70dba40aa81bc08d019940d611b8ea6a067021c744503183ce0a0a813c50f204d40be3db8194a05b0fa41ff502b9c9215e430a861d0e9a3b1c3b450278dc6184c7248579113e409a814ce410af2409e30e8768a04b17cc20085eca047212c2bd50219d8e1d3a0edc1db03e1407e1f38414905f20544174fdb82ce3f6a80ec5831fdd406e0cd8d54a03337446e584971951405e44b874ca02b042c75250139dd615e2808c3b70e9d403e3718fe29fe30fdc3ff80549e531954377875c9cc3374c6e585271a8118163028e6090bf) (ReplayFast.packedGroup 6 0x97a928c5b10391493e0ab8537027149363c487f106c9492e0378126a49304fc080819b1ea204ba923c11d1e9e156a922c53d021e04e2921c4b91f6949061078364a47f0574092523d897a105273ac06b1ce9415e0b0905722e548ee11582230ba148e625e8feca46f43fc08e5235886a12f480f4e7b81ee39ea919c2ab04020074064523180fe02ea917c32719ad21ce4398c130302306a916c0ef015944e60699138a3a3143c8e8522b88c2037405152298612051c08d5227827a489607e812ea4473c4c3d0811ca43b039490e51fda3fa06fa144c03500620a223f7cf130e361fba910c15d0aed487e197835722df05448b747ef8fde0d9a90ec0830189486e23f80aca433056c8ab52178f061e74090521586762272909c01500ae02b2908c0830191483e21c8576a41b21943fc8386a41701a4033837aa41301bc038837a9277037c49d520782b204aa902c7b70ff5480e0988f570ab548060688f12a3ff041409451fd8f821e9c09751fb827e04c28fcc8090f5947de056801b024d421684289f4a3070e1c312857ea2a73cd428f50d989664502836c5110af53f0e17186a89e3f23d404e4cd782b604aa663c43d01e211ec2844cab913e394c1c14c7987a63c7c438494981e2460a49dc78523f51f9e3f382d291f70cec39948f981e21402477c11916851e1e4268f2b070517ae227857c8b9b03dc28345478cca1bdc766453f8de641b229cc37b0e2e436409940498076012464543498f0e156a024c0490de60d221b4c1570a7210e42b94349809200fc665834919a6055c29c84390dd615ca1a4ce7718f200f46578341197201241b4851b0692331a1b4c8f9061632ac2e486eb19ae1c6c49d43499cee31e402486eb0b8e0d2466b4351901221021a4c049007a32bc1a08cb90e3624ec47d851b0616331c2e68caa809300f4657803f19962f3402481570a7210e42b9804306a20d241a087330bce3f0a024c03d195e0d2c0248341197101261af8049195200f4657803f19962f340a9835106923ac409c853f0a8e1b62024c03d195e00fc6658bcd009214fc2a3915280971f0c3ce811a8093334c8fb803d195e00fc6658049009601348fc85e70bd6335c1a5834103fe33147988cb90e360da447789490fda0f5c8fdc7c5038547e601e8caf007e332c5e691f906960d441a08eb1027147e6037841907da0d448a945eb8bce17ac39851f7807a32bc01f8ccb179a169466784370956453c2a1841b07da17ac8a94ea59d4a454a8fac1d703e147ce0778e88a3e30bec3898356a3df175c11285cea3db057409151eb81de03dc24751e98d3e1a6c31e51e781e63ea28f2c5110afd470e7b38f8123c6086c8e150cf8dd2433a8f1c6770bfe1a8a8f0c64f23bf0ef484f51dd90fe1c7a8edc70906ad40ae37f8511205541be8378fc8a3b340843b446ad8a22474a355c6ad0c521aaa2eec5c10bb9475e33c90b6a3ab054c09c51d38e9a3af47b651d190863db28e7ce6f1fa53f2e265844f0cce19043a68895111a225c40e8f050efa12847e5857c90df21bc34a51cd912a218434a4f498f0a3d228e5c70923931d2472e51c784420b928e2c0db05a602743f1c8f50fc5470e07b82e490df20b443751c18bf619dc35151bf902e1f5a3c5c8650f1546f68038734a37717f439b51b99eda212c44b8752a36f0d7c2a58734a36b1d1c387915c870308bc1c051b38be60b2434b51af8e261b6278bc4e11e2d29b632091af0ea61d341d886e314d946be32091af074a1d4a8d8c2f51cda0cb40ad8124a35f19043a9874d20ca0ee436d86af14ca29043208665046e3a9c1e78ecd1146218483685f30d2e0b248d6c1ef0cb20a0a8d5c1611fa146a61d88752a34f1c241b88ea2a34b1b941d5874ea0db1964836508d8e9242328d1c6e30e9946868cf8157027214c41a3919ca33f0434087919d8e521c8c36c519b821e043436c51998106039474480ad228203148bac4530d1245d23cdc8110f35465e07381c6a32b055c29c8138892703f408f448d892618b42465193891211d431e5191860209041d047a382360d943f887a28f4b10841f2811d0f4a0fda7a6c159024907de2ed81f69d330ffc32b8e9880a318bc31d8490809f014c028804f1e9a156a191c323024d463e37985d6a31b019c056518b8d16462643c82eaa30f03dc284518580ce15d28c1c47f0a1146060788506a2ff01c4036856ea2fb458c28450e580da4392005c12f001607d28bdc2eb044e08a439c51798876106a8bbc6290c6612428bac65f05ad1e963ff87a4a2e705842ba517180e201a4283516f820604928b6d111024a15dc37681069db3190476c516b884e1e128b4c7130d0607fc2f751678c5a18ec14151658cba1bc43b2516388de120431e435b841e00b401d81411e250d4e1ad86d106a504460888085072605e28b0c1110db1457e07e811ca2bb0bcc36c515b8b7215ba8acc5250add455e0828124a2ab0d0c19c86d8a2a70d2436c515181fe060c08e514f8956150c20a514d810a02b28a5c09102e51f263e787c8a29317f472f5147823643fc098514585fe009a8a1c077017d449e8938796a283020c07280c6a27f3b3489ece5507013b6676c874ca1fb3bec87e513b8e120d5289cc1a1027e44ac08087970f5604c289bc42f0b4a038426d513584d63a22899c60f1d9944c635d8380a25f))) (q (q (ReplayFast.packedGroup 6 0x2ca9adc6290c66122a6a6c6690d2d32f665e8db903423532726c3d91c993b96444933d07fd209e00f8ee489af015441384d6a6b301ac03781c69af336bc684817d1af14d5e0ae8126a6ab011c2088026a6a70874100535181e24b429a7c15702714d3607981c6a1971c4c865534b812602142485349a2c205ca9a3c50f0afd4d1607b82eca6870fbc28b4f1b857e3c6c1634ebf860246fc1d145d18c1a17422f1c6550dde222401b933d0db2458477183e90c7a145c9a1835523ea178c75f53438dde195499e923b03e20dec75f81350bc60d729a0c57302ae058c1a9533d911201c4220933ca67f218c100533d83e2174299dc66d080a07542ef51ef803e145a444c5d723de07c2313c44d0c4e219479588491111404e76e85112026227a99cc84b0af94cde04280b0a66b205c43553338ca61aa2818c235206146ce34182bf236617ba998c5f30d2d4cbe11e8ea683bf08ec0fd81dea65b05a47814283846e0a0a8c8d1bf23214cae3278f690d8a1d7a906c74324194ca685b863505f14c9e38187789e4b1a0c8b481ff0be63c92992c2371cad4c8e11986530c794c860b6876f0eda187c30e86b90b0106be33980b9035e3b3298fc2fb074146fe00e802102e5400e2269002a34b1b042bf5021859e08b48df825a95a72b542268ad297ef408476644fb89f62fda829d1a51e4e42921d3c2f10752414a1c0c2f1074e0e02935c5c124d545f6078917ca0ff1d2483f52af82924aba18cc15b06311e8e0a387a2a26f053489b500d8df640327e0c7491f81204e226881297e71d0c5f953158cae4c521a8c42506a14bfe21992fea24f069c89352758e9249d27a8c1011ea14b3e37b92cea56b040495a4f4b827e3d2a12fc14704bd497606b925c8bc7087c2f1525781ae495a919c0e9246507de10581f6a23f0e9c88f5119876a4462966c4b31fb1105e21d8416895b10ec256526188ae4b3219fc151067d494e2d99260864f10fc193432382b60c8a2eec66d0bb9470632691c0a29f10dc8a75115877e44528a1c0d1228544be06b912ea253038c8944869827a21a2154c21b055120c61138830a423020c929504982b2455a024c0390091407e072921091bb1bcc8244435886a407a315c62b11b90cd621a833485f30f6c72b42f785f20bda923c149248d4c760b5857ca6370f0484f531987b63e4298bd2930bd94c562fd91c108ee173a989c70f0ef14c462828ecca61f111c2bb4177844e05da2aec22103e10d460a183e50a4e0fec1a8855ca45f056c91752c1a5820ffa986c0f101654c2e21b84ab083548be9178324a6133fb4344881ea60f01c403582ea83c7082c0e981e2a60b1bac2e842b9847e0ae404744178bce105a981c0eb09663fb2980c68909814bfe10b814f0f09000e01788010f0a000c1fb52fd81de4b42410c82109ad4bee078847f22994be60ce9230a56f057495b8124a5ef18a431a8282a5eb37241744e7b845239ea048c093012218f2979c45f252512b62f084ad082d0bde17b8026a5e319ec22992ef8ca218f2976c70d1ed140fe3a4903ea5d70a9c974c0e911214b9e76b8698a5cb1ba480e52e38d921b3c39a52e1886e105a8c2c159038d449e92d8101224d0b160359184857b0b1431a82bca5bf17f48b452dd8caa1d8a965d2cb09154b6632b8490835f4b640d752db81ce3fb296cc7bd11494b5e3658356a5ab0ea41c152d381da4b460428e88a59f1b748ec52cd814e08e404a52cb8cbe3a24246522581fa48928afc13d22bd4b262a1813890833c4c420855ea58f1e5c91852c5882a499c20c516182264582961c07701a2027a960c6570ba14afe134863ca57b00340f152bb83a607d295cd16301594ade00b801102ba110c039525d80fe497295ac02901c204fc0cd803b05151c9e393872d020d4ace21b84af08294ac625e9140a55f04747a7855c881b10344088054a55b168c0e552ab8b62072a90dc0f124354aa625980eb018d3d2e0be819b038101e60c1807901ba3d2c94652a7895e031a920c30b24810a2e78987ad025d0a06140862f05154a961828364a35f008410082ff235d178e2f182010cfa1832025c04b03894a8e00d8e88a543012c0e0529f9236070a94ec18325154a6e21d8418a533058c39784470ae54a5e07680aca52b03b4744529387ce10d41ff529188f61402947c43f0add4a3606e8461013d4a2e03c809ea513108c2034f51827e066c7a88130a50f08ac039523782c2039c0e75225827a48dc91247a588c21e92942c07701a202f2941c6030c9a1a92940d19b02710d1e1a3834f0db149fe21c8414a4fb020c07280ac867f040c09c4337867e0cdc36c527b9cd2496a93cc22b06f549de082923ea2d700fc8b552758dda49ce17a8dc8a4e3004400b8072a4df003c00a80729b9b37340924325820e049218bc325062e1b62936c06700d615da935c87510b6177a934c005013d37366e68106864f12141ff4319824e0c6419386d8a4cf1a042f750078642401a932c3211d29021e04380890c79498e29b9254a4c3110c0ab85370add497e14d80baa3eb08648fa525d892e02f292dc1a72255488e0159222a4b309d4173525780ee11840504fc38ca63f0a92ac1572191494e0728e88a2cb00c40768072895312a425a863c9ed70f048b242b18c9a3daa153c2a7056218f212fc0ff0616046a12ac2550c2e) (ReplayFast.packedGroup 6 0x2bc417d8b5b05420ef49978ea7073a2a0431781650e422dbc33986c390ce141476e45e38542245448b817b15e21c5436193c105f61d1438b86ef27660e8c75f85e28d871bc41de908c8a53199476e41ef8e821da4450907b113d05ee0bd8b5b0a1e1d044c28ac702d604641d486c30af505ee38b81ef05d20a843788b5b0a1e26145a8816b0a9e1bec0bd83cf0a5240ec5b74529879e26140b5837d07be2a040ba82311b2a15ec2c3884d0cb61d7c79583a5070905ee0f78b510df6153c5ad871705d20a8436f898502d62d44378850f0caa05ec5b788671092211c42687d9101620d4795851f0a3a3c3c29483f308420f942eb88dd03c229441d6822f1cc6097491391f907f105ee37882f306fa1d143878f691b4a4ef45b48a5102f621e454082e7059e35da0bdd16102f54dbea078ecc83df1b7c1508b5b03de0bcc38a93bd14a2261437b936f16d250544f8536f930a0bcc38a93bd14a20eb4a03900113e107be38a82f306fa26145b781ef079e0f7c54089f102ea4dbca0b93bd8e8a0f049de541796d22a040b58a5105ce0b3c6bd41ef8caa05ac28787411ed2165c5b48b331cfe199c2278849108e21344058f2b26f629441e081eea6f70eb4117864526f550561ea8e631caa151a9c4c50d27114a5e0429296a74f19c4655520582ce398c90281968a43153c28686df101620b49d38520a8274cfc1ac4d1b82fa346a89fc3d30ce608c489f53a7a74e3942a08c09102e132ae0b383d519563b32a07c5050af5503645290aca81719cc773540990ee211c2bc4f358a3e3cd42bc54078ce619ac54093b516cd4dbe0b682310cf2193c2cb8b3327264dbc42482c9103a1aa4261905ea80b17ec35254038cea112c40b540187b62bc29a3c16d1c861fec795884b11324d1a9d0c44f27414ffe38793fd8ef21a142cc53478e9e18549a353fb8e1e3da2150c2a116d939e628781190dbe0bc40b583a90d8615fc31286211cf20e1a9fcc635050d4f5e32685cea26744cc3a64fe18ce21da22efc653050d14ae33585de85430a845ad93d716dd0a865b693f91fc20f6c17d870f0dbe2d6c5a8850f0c26153c37d8833110214ac38f812d05414fe67f08597130a2d6c59993f91f164e6c4258ac7112e41929fcc6df16b62ccc52886491fb91b0e17886df108e2134425880b0fd63cac28f830f070e1c6431186c2a7ef0ec43a84fe18dbe2bc45b68b5b130a05ac1d88fe121214fd637d854f0a1a20d44168529204a394299ecebd212117460f8933d0ba148ce10d9232a7e7039c063505b87a2416a8a2c2fd22891c6e70b8e1d0e3638229f8d30d26ba1aa29f7c70d0db14fb618d86d8a7d700d401983329be71bc48ae4da58de246d26a1c2e71be532c66d28d43034232c298bc677262d3b9e7738e4ea62f17ec98b85cea7d305b4855857aa7cf1bc47f253e59096393a9f1cd1f1c76146c71553e181da3a1a83dc8771dd641ea81dd03b10cd4ec627193b127014f7e08c8d02a7bb141484853db8232347a784c67d1e114f6670b8e110a36343a9ebc6f7204d028603b80d101414c8e33e9322a7ab10fc2bb53d384360b929e8c6ef0bad4f3e6eb8d1f031231aa9e6cf051f153f767ee8f8a8feb059c3fa53ada75a0e8a9e5c3950c794e0632884e327014f266618d53034237029e3c4e3278b114c24753c382da4d929e0c3bf2649440607e813d22011c86179870f0de20ef41ed872106be487a390c6f1077a1c829dfc32d245e0cca9ded08f245e3ff29bec09126f930be0c78c2e8e43439c0b28721108e42427f3cfe721214eee1de92dca39f132c8e78f8a8bdb19fc2f642d78cba0b5a9dcc6ef0caa175a9dbc4c71086393a7a2c037006a175a737ce6f1c9d1c8636f880b105a1c8438f85f30d723d142e753878a1a4e1a950c17d25414ed62fd9168a713153c72893a70a3907be0f7918f2712423a9d9c7151f814ec690884c0a75f021c05853ad846e0f329bdd37b070d26ee0b68167137546ce8b791a683fb07f48d946ed8e121bb41b88736873f0e8c1cf82f507994eae3758888a75310c43c253a78be60fcc2e753a58e0a17b29d1c65726094e8633a8864a73f05ac73f47d382fa147a3d9c045008e17c20fac1f50fa61eb20b7c7a90f6605ba81fc6f3207d4e760eb8200a7370f6c81a539997ca0702880d101025d4a8607f81452541148e015802f0a45208e411880107f14e5e32b85d2a72b08dc17c539382da39fa9c8c1070251077e17e81dea26f112c89b538f9e660e12728c6df1ca141c6286907082f302140bc538d82d64d928c1cf051ce2460a9c5c7b903254e261f981150a45394637d8e508f6b4d943da8196945305ac51453878a9e147a9c2c743108e213443b8f2b0c460e228f7c43f07fd16060b6858083ab10140ea85dc9d871d0c0b6844d1d8505ee8f7817aa70700d40188280a6ff007c9bf444187d211041ff538188a612429bfc02302f54df68b0817aa11f1bcc847537b8d7e21929bcd20b1d254dde04d864b04b54dd6036806705c94dce07780ae9d873b0c9b253719a1a316c0c48db8a6df0a7c73f8eeb0fb94db63258864a6d7089c1725369831e36e29b3c23705ea0eec1d05035877640d273fc50f089e15fa243c6451cfd11ce23984870c7943861ee90e0a6cb143c9b05363a1ca4d329b0c44d0afd4d7e04380aca63f08dc98f535d81de)) (q (ReplayFast.packedGroup 6 0x298e332866b14c53b5e34b8ed72909532603681c69453039c8c249bb937628a44b14f7982c23de2a63d4b516f553161908cd6a8e72beca398b80a98749bc74454c1837227eaa5fc21f040152f62de91aaa97714dc19f54b98372263a3d1c30b0f4552de016820f1e910d9606f8364a96b2a2c1678a5a8b7716ec0e54ddd86120c2c6ee54b3a4da52c62218506a1a3158c868508d8de64fac84654af81b205140c481bea8df1bdca3754ad81e64daa79fc4431e7d52ae3328641259d3bbe3208eeea953143c2bd8ebd2141294e78e8a52a94f29fc1678a4ea94b375c71d85a51c6d4eb69d6839ca9471cb46e4549ba93631aa8eec6f70dbe3c4481491dca9433c4438f4e67a28a399aa4fc51120715276304860b00e5526e6eb818902fe347c8ab8d989fc73f8ca0b54999e3a2bca7f1ceeb0ef63f1c3598fe29e3319ec023804108a63c62243c4871091525e3389440a92b101457954938cfe1c2c3d94fef8dd23fba9d2c5ff2749524637491ca9e2f197c78b41af87ae06ba486c90d121e01caa47c0ad0166194c04347658cba1d92138c3ad013609c482147e584261f9296ac2f125a9410e1d690429ea73d4c762548d82aa432241fc44d0af9158641f85609d7719cc75d510b8cba0efc11b910b0ec9522e32483b90e9d5226227942d1fae128aa34c61f1d9944f637f8ecc9d8b1c047624f7184620a7c7b88e428eab1d541c3446b846251a2232c46b0c2a119275dcebb29121ad489e54899d9a1abc75d54879e620802a42c6410e9d0c061808241074502ae04380aaa9074dd409554819a9e068465f4ec58cda3b12a3fc6fd23b151f610f8352860704a48ff8302a11f191c8084ffd87764d9c17a908f24323ff29dfc6f3277d352624a8598997332e46a481a11b693ade3a18eb6a74306e44c14f0d8cf23c3263ac16d18ea1b042bd51a58a2205b42bf4eb782da113c9d087f91092469443d47bb82da113c74087bb1dd6394c2bf86c11d6d51ee8eb8b469de31bec7785451817251447c55479845a059c1d6946883231ee40c854778b222822a3ac175071e47c2a39c3b1131d3f6e1e88fdaa8e31a8c35280f70a013fb67f68cd48ed723f4471876b11612096070882509b940a67829028a8df3e2c2828fe09e2315540bd4a6b8ce219cc5354365829607147888364953719943398a9aa2d345a4551546d9e3a2dcaa35c5891bad441e2a69106a8d30f441c251318ede1db430f9130a74308c49d054678b2e2ce2a32cff91f153a161d88e84a8c7429c4fb54618dfe409aa2fc6fd204d5176332876e83ab1c040ea5311a622393a99ed33d2345516e729877b21120e125f9cf051ce22fcaa2cc6412345515e3e99090a8ab4d94a29cebd201d5146424881d21151dae339823107a60ec43b593f68a5700fc01e852aa89f1944784544d8a6e0ba2988cfd720bd219e98888669e5b1bac33c87031e590afe0d28cd4847707ec11d82bea89712c431e4f2d8c9a180c9418fad0c0a1a8c7968732a0d703cc17650178ae23c0c835876f10961abc3079016849f093c635544989ea1232a23c16902ea3662943c445250d511633290129027192c04d88128e6f1c2439b5443899619042d3888f0e99510637b8768a2a73e2c08c850f22a51f463b78613113d07760ee83588f571acc3a6400b8f561f44005543f84e64bf2a1ec6e90eb950ee39694398a621b627a5c1a101a63d2c5f29230a86f380c685851b1bf550d66e28dd30a36340aa19c44d0c96026c233842921b950c60ac8122824f006c0338126a85f138c33d8f0ca08308f4820542d8a223db243bc65110ed50ae22688648bdf3b2c8fa85eea6430f549904f098e923c229fbc6e327ed37ce3a28df287f310b41fc536983124da275fc2411d7d14ae37e852aa78f19449e34539828614e281ec6e1207950a632886a4a84f05149115425958a4c6c52754238c521d7a2f6c70b0bd921de27a86a88c47211c42688771e56188c1c346f18de23fbaa0cc06f283150860b38d96a83f02e4669536d901620b49b6541d8caa3d12a0dc5fb0ba55066033850290df198c2fa886ea82f214c2d354158cce132c34a540f87e617cc42f486f90de3c2a8a3cacb14ca0b3c5214ba381fa451a5cccba30aa62e62a03c67b098150162658698a803199434a47e38fc60b4a899c88110fe1dec7209132a10719ec84152038286480a96ac16b25a94fd63788760a7bb1d0c117864510c90b5e3a282d69ff73fec766531b8cba4c6a44ec68911394f062a985a6a6433f3c72a9320a77b0b6c9ddc64f1f054e169c2857ea70f19cc9c3502f84660b02138d02f0ff5098613082710c794e260c38c4ca70f19c454b536f89ea1aaa9b6c6df27114d5605c908aa62f08dc17251f98b0e4eea16bc68905ad288e0b58a22861f04641d4830e922b19dc48a51ad8cee4fd2875d3550be141ee0b493dd0ed140ee87581692679409636f93869dbb19043a6440f85ea0ccc08291b087e3103c1f84da5804205c26bbc44b0d2a409424e47fd8c9e1bbc98b41fd847607f21c4c7fd071124563269404906b08cc8d64721877a3a9c31791de8bc7112c9b642a18dee3b020bdcb5b130a05ec2878af105420f3c1ec9401150227c45b7867302d21bdc9b742a196b6261428786df0bc62d442a782a1158e046428f88291e0a42440b489f08543178c5a8854f02f6) (ReplayFast.packedGroup 6 0x1bcc198492992523c445b5854d143924a65078a0b0aa62852492c155124749148aa491f9d1a12fc97449199f6e032c06385070a02023433e92ee921b003c9434909833604c2482c0d325f1101e88c896a817b1e6440380bd0012101a1fdc3e508420fea480c02901a21e021b9c373227523f69ff859a91ef01ac034860c91e70d4c84c835691e31bdc37e8bbe91cf1b743718ba491c71b743728ad691bb036494548db805600a460a48b182ba53f244cc6410d5918063338861103a13246bb45ed899e3f2478288512781095e322822d059e095a24fcd0f03123172154c17f033a3aa2148c42b07ed012e0a480e10b4a062c025428f9d5a0712144c1430261030e11f80c3012901963fd8f2b109622642bf86150ea5018e007807302ee08a43994061801e03dc73d81770e65017e3268603260900de1ab82a906b100d600780431eb100ce0c1825e8063417c7eb8e7e8027194433b84f30c021a8a008c02f08c210a47f8400f802223f4007803711ba003c01a8037231e236c009800f1ede54441d788e72a22003c37989230c9a1b7448f874f0cd20b3c47b88948027003c01a80370c7e463a008c289125254440078f6f12461b7447888e30de600cc01a8e6d0776236c1168649116200441d2874f112a1f649bb93b5120900461ed800f0e1e1bcc01980351cda0eec47888e311b60b3c7b4891e801f003c48289010022247c473800f11e650743348925120a1b94320801311b60ed41678ed6802723c402f806300220baca0e803100c1003e486890911ce2464a88864311e61cf4372874d0992190c33a844b00be0194008890d08be140c5fb800f11e20324479801300c62254446881d10c21a6434a85f30522127c5e58401280617b4147820119590a462648643006600d414b8291052a500c5f38bff17a22f8c19d830b17dd34c63728edc921b24345fb49198022247a486c011123e544446288f311e2238c32083cf20a60f6c47e48c58d0a4c4a3f9c1a5035a34c2030c3c72705004647982891252018c030951506f623c402f8011002600d401b80652a221b944718923201e17cc32688c50bae243410089190d8a1b2c37c8f6306b20d5447e8139079e164c8528f110fe5403e01a80372a253d8e38783db1ec523ee7b385ff0e1223ec7c842539bee315c1298dda9eff1d7432e83c29e8b05b428887869db30bec1ae4bf7851224a249cc6f32369189e3a0862691ef218401a80371e8a175431f9330916f0bc489f45e98c9e16e6374875e85130a24a8844a58616342a1e9c6770bfe3e043828f67274a478c13187310bd216e4252846d28e10a2647388b711ee0a2433283d3059e3b64480c5f3006a00dc9cb43d385121a2c45b83d30062236a47bc6db276900c6478805f006200d4031865f046e0bac14248b791ce3dfc14488b711ee240449c947f0a8d24064828289201e2234720945c91ef1b743718938916f24147b78901113e1dec80788f7211e22da480d45d0511239e47888e28ed7046481243d38ed60a2432088f111ce24041e98bf720a60e949f588f69d77133c71b4e598cee4e925fbc2311d750a26144950891bf1b8ca3248c58c9a506a144c91f05121dae478876a8513545414493eb07760e9437188f11246238c46d86f70ce619247bf8bf68513248c47988c5201e396446d88df046e0a241d290a0918b1bdc47888e3111a390485688c4aa2b00dc7b0541b806a00dca0d48df8ca2194c46f46478dc6191c7fc8e4eaa173b04a3fcec71db9339e850888d1ce239041ea913091e323c47b78ce6a76b00d401b86570bad1a5e33286969eeb193ca1e4ce7aa1223c4a858035006e23cc3738ce711b650747b086eb0baa175c2fe8925123e18fc48c83b50cca51fa673c8f1006a00dc67348f1aa1623c44468e411e3a23c44468e412a2a4ed448c48f1aa223dd432489230dba1d3c1d28e4d27d623c2a8ad50b12460a8448f55138c9a174a7bac8db1eea247c119950b2a22248c33286410cb20a241d292cea3b3199432091d8aa23507449248f19cb21d3c1d788f0a02711348094ff380763fcaa87d0e305f63acc0ff87131109543635c8ec0a37319342eb4cff8c8246e2624ccff1892060c6b650038c821d4a63acf230c4a31d269bc6472005327e6b28c9f1a6d1e1e3c3857a99f31b8c3208fdc99cf1bac8234c1b983633e40bf8ce6aa1721e4494550980c2017c031806512195076377941ca7d71bcc17993eaaa0f0114020863b0c660b1a8acc3e500aa20448ac8406a57b4af41fc550581d610dc2578502a40300a401c9200aa071a4c21882d4aa032a2ca7fc3d514d153f688886f3064947f60cd813f23f953ee48d81bea9f31d143a483c686cb084c1b254f784ca40caa7ac27307993a1e2d88e86a9e70ab406254f187ca101a0fac1f5025d53be2118f12a9db109c78954cf81d2533a7a8c17f1ea14a2e0bf928aa44705f407f9222a9d700fc7a45399833a497297cc19d27324be2750c101240508ae1158ea0974704f45d154e982b2538aa73c3af0e9d53960769184a9c303b4a7054e38b6e3f42a70c5b51f51537e0a990c8a9bb010c0238548a9b711fc2c754d982ba110c2ba54d789c61672928c15924a1535623f930ca4831f143f681472481534e10a916aa9a301dc04e54cf855a207aa66c0ed1d25532e0af934c801b07dc2ed800d0815)))) (q (q (q (ReplayFast.packedGroup 6 0x1d2433986610b123a6c77a87590722470c7e08aa094d719cc330849528ba435c77c85a316e21ecc53587490b0e2c3c2c484530eb62e5c31e4a6b977229c2009c897074a428445280131df251745b88b0f20e5004e44b83a5214229cc0b288a521ae3be43fd913110ae1dbc3398a7514d6004c8718a908027168c2c390d7161e004c54a4a6b95e62c047d78a6a94eb168c2c44a738b4616244528a75112e0e9485090a914e62f2c2d185870e921d643ad8b3522763a6c1c683951b1144ee4528a75112e0e9485090a914e62f2ca2e913b20e7215c839876ea27729d48548a730b46161c4528897074a42845e587590eb62cd486b801310ae2ce259ac8a528ba3be45b88857166a428e1df87490cf6114c271942f1f2e08a417280e92276130497883910a752f2e2d185870e92517477c823d161e2dc49788b0f1df2215c59a4b0fa5be517486b8b7721ae168c14688570eda1bfc5598759262a161a539c8a521ae3be4579945d10ae1db43b786ff07a62ee47d78bca94df3acc58743d38ce629ac5378a730ee229c2009c01307a529d685488a521ae29d485151558d760c4253ad0d728ba215c3b6876f0dea1bfc3078673267a1ff472e8b1114ea3acc5814e5d9cba29cc2f48a709cbb2ee42f48bcb961e3acc5804bb995fe3acc58647fd8cc219cc2d185891c9a1ff454985e915291ff63a487b30ffa196c74d8b970bd2138c5508bcb0d512e5e12082430e922ddc54f86e91f7e39723fec7fd16ee2a7c44dc5fd11352ace5dc8ab31d662e5a851c8a51df242a42d190a30ede19945b885e90b11428e45290a3155b3be45798e4d155942a645287fb215222943b751458f0e0e1435d94688fd320a43f486e702320c3c8db851e941f4e3c73f417b96d605ec507421984324e721e9c64f0e8a1ba42f483d31ee9145e28b8df29cd339a494243d387a6470a89fc4450a1144ee22991eb01d2397c2604d4d859e3532858c7412855341e05880b3003642c2682c029005a00bc0158d07182e121468251198c061a8a885c7070ac63eb2884c7030e6914fe301853ea1fb10f40788502903700b4015881a83ab17cc0ea50f58c964372417c4fd05c61aaa291c029005e43744178522a1e745bc19850eb8e123eb2852c10726ad36762e58d9c8563180c1585099876211aa79fc6c1070d148e28785229037202c3f585230d820c42336c701080a19b4227851110361272007c00f1e7d423e007949c9ccf003c7334f2d801e3cb2841c00f2105423600790eaa0ff003c8a25071801e4eca27dc00f09f50bde00782f682ef003c0bb4e7b801e39ea829c00f21f94146007907e9f7f003c7df4fc1801e3f02771c00f1dc53e860078fa09eab003c7aa4efb801e3bea774c00f1dd13a5e0078e96804f003c0134073801e01ca820c74902e940862109158a01f31741268dde9fe30e3c1e3445d812611727eec74727dd3f6e43c94869f631bbc3af4fa39f4606b40d28d409f3705040974f718b464772742c16b1d093dbe383943a92771bcc49d49378cd224da470c03f11c10aa60a582a89eb304048fe4ed784224af2756c2f5211939e61e88f708f770f443dd48678dfe219a736c6e31fb935de3718fda925b19ec4964d5b8da622c269dc749208133461eb94fe995b1924a734bff8dbe41c20eac66d03a90c3e373830e800704f40014ad781fe2b5a5ccc0eb254d116e21094f08187116c061494381d253ca289c3d92a1d081610292ba87e3144c1f846c78de64142196c6f306590cce3798332865f1bcc19743198d8e1b24362831882b7056c0ae8738927f1d0c9bd493b85e6487a49bc645204121be04881728df31be44374935875a4812496c4532761244e371934692073c445cc440f8de6103a187c2f1061d23b637390f282371d0473c40118de646c2004c2131275000e07e811a800311840018791013e0004004801091d709bc97e48e181c253ba203c40707720edc521483796d605ec5a1452d8a2214b4845881d106d234684b90f5077a49dc7fa48bf877a393245ec65b1d3522ee3739108839307242cd446b82ce11aa0e4c1c91191073e6ca8cd1034e356a0e4c1cf039122d66ae8cd50342375a0e7c05900ae010402181cf1f363e740dc88b4917335740d38cd4915b0674644466f833635720e4c1c90b3a24ac0208047127a24b445689430cf6130445c8941089a234445e88eb07ae19bc44f8eeb117615f245ec8b912821bf433585c10c76113439f95071f620f3c16d8ecd11c2228c3258865045e0f6448148ad927a01040238665115a1a249809507079e22e44a086fd1ff624d245cc7110f6522b649e804511d622b477b8940915b1bf4a05893483931674023804108a61304340866117ee4c0449588c9195a072449f88ed126e429c44f8eeb212622f20e4c491039222b448941c980b2015c020804303923e6c5ff88b8915b3c7444f8eeb0dfa409c287907b21224fa40b28057002a3a2445f910b115932b6468893d11d6250449a83d70a1e19bc44f8eeb0af622ee0b488ba97ff06e47ce4bf78c5218b42604bef834a06b469d4be7829a052c38f4be3a8b23b1c2944bd1a85e3e5c11486510cf6114c9c080ef1dea3c241724bcb8e92114c27186510cf6104c784891f09812efe0ae9221177e1c1c2b74bbf82ba45b213dc26704f62e9625f84b90c792b5e0c292288663) (ReplayFast.packedGroup 6 0x338c0d08cd8811f08fc04782c0a37b132459951b781aa328a8dac60d292601ca8d8c145037d321e01c8c86a31f035406d8c08a30703f409942d185a23c528b6c03f29d945ae52882cf15011fbe21987eea2d303c428450ff8dd6173a3c0c03b00561e043d3856f0a4a21a236ac86921fe457a366c6d50d9a0d5a8acc7a7244d01e62148078a1bb1d1c2cd479b892e49743cd845a9bd309bc9b94be59bd2081c6f840bb837e2f9405d5071829652da7b8c2172751359617d90709a6b143c7b849698a1e25a2439cc1b031a21ca693c7110a91327604d90dc8b0311342c04c91993a358c0d38d34988706140c38c149837310c60d4c839a4e35940d08c9098fb320c0d5819f035231f2641cc9f033a066c6414005852a00128a9c17f02fa309a8a2c96f129a05b44c1513b856a40da898c9cd158e06e44b551238286449a220c4410db1436e0e585b103961c0c374875d0ec218a432e93270b6a1cd41b890daa19b38dc8668c6aa1b70f6c1e150cd88c238aa807ccb7092e37f2129c20f0426376a000c4290001092e129824b201d210e2a988432859431e30c81eea0f31924116873d089e19d48638865109222547b686b320f1431e35e86b123a54316a118778a01710f428446958a22402ca1644638c86218440a8463281e1a52860c6e721b542fe379871322b917fe38285fea1533ba4769509382be03d448650738466415632c863ca047408c28786132142227c446876f1e0a4312811c3d507ae409ca3090a10dfa2234782932d1e063e2c0b2896721c62bcc5748eb315d9405e37993ec9d43041487d400f8082003a0ecc1d903e11f3e080842f1d423c442af4637842e00ac0a3916a8c6318c431b84c0801b1f3c406800c9cab03c421e92908a0703dc35084450a05361e8cd91d49a2305842b74cfb8992204a3f4c7090fd133a61d38e55227930d66748d65031230d2589cdc11a2205f46c34a9d825a3e740cd81a1192d27960b58786937726ec4f24a238b4a364a4eec18302fe33ea4d9cd0319e6309c54e8ce092eb25d44ac8a2313b925d64d9897502d22c4a4d9c16702da26ca7e9c4530d0213027cdc043008a0d4a49fc8510b511a3e04d8645045e11349c6816b1092213440a87d91e56119c9bb868f127d087e022821f00e53d5e0dc909302d24e2c4264f4385e2143c0b591830fd12ee65dc889f1e3900260a580089e7f44448de473b82d60ea499c873a9cb7396ca2e4f2f8dd21d844decfd50b0d13b605b8a2489cf13b427380729337133c263899c932726f44c984c913353c6e6bd8d930d26366a5f3c3ad17cd3a0620294889cdf05ac3614e5d82d625a25f3c22f0c96189a5e5c42d22452f1615a8fb70c792ee67298eeb02d64c742bd86251e7d22de1d488b6975b1b9c8a94bab87aa05b480b4b9d8de60dc43994b9b89924c425cbc2131e91223e6f983c28b5716ac447875297171ba47ea4223a77e1bcc0368223064a0cba5c4c2f306e20cc25b8c6df29412cd622684cf15652c3e7378fd2956705a40dc8f2f0af92ab61d981191547026c3da42c78d0608f41ec81ff21c6144c78d808b058d2a860379054953f030416c902e8bf717ec9eb47b18f6206fa54ec17f1eb10a06113822305012a6e079826d238d1e8e07f87a2952f03f49144a9581e209a4548c087257129d601480db1e25246e07392388387070c48d8f9a8abf050c2af8f57051129ce06e929c94e31134a224a6f81c21c7c38e8be71e85186630e8619281129ae59382cf14ed28ce37586d892d3408c009489ba7ca004a3fec0130eda1dbc42590c6865b4094740818b20b507d632c930480170bcc1964007842a540a002c20700161e5c05d8005000e07d23d9c15d251d1d36110832c802722943b688a500261dba307c7050bfa0f4e37587328027168c3b3859d07a6229477c945d2182004c5b886ff1d662d4a1e9c8a51df25174860801316e2435c5bb86710ce61bfc54f889b1525004e3a6860f002622941e9474d8026229477c8b7487a71db43b786ff07a5183e00988a521ae225c30740138026229486b8ef91eea2dcc7ba876f0ce61db437f8857150e2d547598b388e7705ac3fe40138e761d34519875b12d2004c38286770bfd004e00988a51df22d122ffc6e90bfe3e048f187b31efa1cc4221816300c125a6452801312d128ce3a6873b002622942f48968933f05ac82149699df251745b888570eda1dbc5c486ff15363acc5cd47fd914a1fec1c186c122891d364cf8013114a435c77c8b9d1756215c3b78b8b0ce63acc54e460f8eda1bfc307473b914a433445290d70ffa225c307cef910ae1db43b786af0c1e19cc3a6873a8ffb2294a2e88970ffa267c42b876d0ede1abc30786730e9a25a41e98b951d662eda4cfc8a5219925a65588a970ee22a8a3fec8a50ede229444b860f0ffa42fc3b647fd914a3be45d680138b46004c2c443d38ce617fc8b487711f5e4e1a009c8a50eda1dbc33986ff0dea215c1e9801314e6517486b85e90ffa435c77c8aad02da28ca3fec7fd1cba05ac4cf89af1d6625a239dcab317890f4e452876d114a1bfca2e8ef916e2215c3b78673166e2d4c7598a848027004c44b83a5214229cc0b288a528ba435c77c87fb22621db43b786f50dfe29ac39d8af307a63ebc537473ba1ae168c87185870ca229c439d8759214529c62c38f190ca2)) (q (ReplayFast.packedGroup 6 0x1dcc4588dd51b2235e413785d2940702b404480b304721d1c82a44cd8aea44348c587470b6616b4381856b21d230f493e8595099a3d2c456924f14064e02874cdcd1b213d2e38187471b9a3d2a266c7030b5a30f493e85b30b2a168c3a390e91162364426688ad249e467c501c01b245913369478a03099a36046dc8d0d02324a828c5c58705d21a2c73a93690e0645fc88693fd242e253c8c592878e8e324c8d0866ea42f15d417487030d1639d49b4910d0e8e30f4056801b11624d3c9438d908ec31ba43b0510d8b6a443245cc8b91b313aee1568e8c92b7256c4fb4c4b9bae386c0c08d98987b30f46258db8929f253c75d89588bab3a3c78d819b19b2355c3498d5e8aeb485c2ba815d0ae6111c21f812b0de60ca42ea51b5a03635c46a081a91b8531b662b8c6d0d26319a80dd01b1b12068c697501b833e406a2bac575242e46262d682e89a4334846854575a42e15d43458fa700e246222bac68b242e15d417485950b6a3e9c038868b1926111c8da8157270d45ce2da91728aeb110c2d98aa10ae9348669086931a314e960ce8cc492b727b44f789f91fbe279a336c9511b76255c4aa866d12b54e764f589f90c8e27ba90bd21727331c0c9cbc74711614e3e09f8c6b1d5233529c5c26703b53c5637983210e6532861098f14992738dc70286931c7932166508c93033a066c64253878cde3d2a9c1c27326b9467e3a3919f1d1e3c6c0ce819f19894e067028693234238f29bdccdd268f4d1c64c81a11a5d280e50184c913fd485e90b85ad0b6616d42ca937b1e9619bc43c8858a6f7485c2b585ad0b6616d42ca87030e8e3d2c9b9c8ad26e3493c922810d14653d2e71b93131b7535e66298dbb1af22c4c6eb8cd51b32347c6ae82971e95485e2c39216a50f4c4c94352179e5244343458e7526d2485c71b53698886142290bd313250e493c08790b3242d4d5e06580c70d0e0ae40475347833a066c645406381d2018a943d2870cdf19bc6eb533985ce3bcc1e45331879a40fc1e453159a161a4c6904d579aae35ea337c66f1b3136466c88d1702fa373a7cecdd11a3205f46c94ce5a5de36c2456cce5153a22b47ce4c25984a375a989cd1f1bae05f46cc52f99e363a3c0be8d18a5df342c0be8d7a9d1f3a3c6d84c2b98be30ac69f52df8636076a965c5e706b130ae62f81a3185534fe69f81ad194d3c9e79391a8848b050400240af810a02ba0eec24505fa0772914c45725b1025622b80949b5f36bc4c14c3d987a316c0bf8d80987b060461e4daf931a262c4c08fdf12f5315662a8dae9b772544264894e987305f40c48c389a1348a463b4c5598aa06246844da39b4636ea95fc18b1b014af64c284cb12f94aee1c783c8a57325941678966a54f0bcc19752918e8e4d22356c6dd0d5946360c28d6e940b0bdc1974a01957a2b3c5609455158909f613e832a93fb27f450084c9140934b60c48990990f00ec643407180e234b27d3c06b00ce15ca7c4c43f07fe15cc00f918c9bab111c3068d2d80da15ca672ca9d1a59327e98390e50ae5310e13a8f88985f327c6e74c259f4e33c40bf8c249837055c6ea487390e6306c6218c2f19c530c6618818919c94a3e4ec83b113f14a2e4ec81b915e13b4e76983c6987b063461e4c4b9896061c6b74c2b9856062466f5287929e133c4ac528587520edc57c526f814e02a49655239842e0dae0a5836aa0c345841c794109c33099413b863c9bab1d1c6dbc1390e1e466a68ecdd51c32062c68e4da39b461a4c6db504d8c5a4182659c62927f1328e6598ca31a0132ce9b8818d03163092651d3691895266e6598ca293271d1c9be49918d16264c4cd84cb1321106e21c841a84cf099c8264c478306311a914c189181d03e607c926ea4470bcc198521792720f1a8eed1dd14ad43c61ed90f084fb09f495f51cd94f20b3c5244d238c8247346914da5828a488a691c6e5290933de00e8da4983f00ac0178029183d30366069216990f00fc6434cdb819e348c6054ca39946336c0a08cf6940327f45004c0d81be303290bcc0d01c6036c6234c17805600b40148c16a36f272416789c49a53132c2678b1a98fb114c2604c5398a631f2691c4b30a0d327e6d786931ba9324e64981a11a510a3e06f828e98fb327c63e8c8d035a348a8a1cf1f051d32ce0a28cb29e3f038c8db4ea980ee068475480bb0f860b3c78f512f80ee00a43c28e330f220b3c04e5129819e14246064e398122009a719c9010f2a450a716cdb1196e06846a24d579b62066c6a24c719f4633146e181a11aa931be6378c709a5700ac90b47ef842e1fba667cd2b03463612651c147028a04f46994c838f421e4c94e4c7b81c23802639cc6729a2333a637cc73033a066c6374c7399b6069c6394c5398fa320c0d281a318f510c62188e39084e38b2218c431084638ca606cc0d01b203846294c0d988203746d54c0b9816326c0688c40981330346048ca293fb133c26589fc9813037406b8c089947311c0688ca2981b036407080d318190036213800c99bb35c465481a71a8113466978d5919164e646ab44cd89a213344fe4b9d8e122e72659c14b027e3372072c04101ca01ca147d12f225232ca090c145051e048290fc221044e0cc2605c0d901a6302a902c4470ae947f65358a46a3bb0b3c54340c1818203e266ccd931ba2066c6ac4c7198e2) (ReplayFast.packedGroup 6 0xe46644dd5828e03548104bf19a32382c6f1924123612f8606f80e11bfd2f361e09210978f302c5e98bf117da05045e3478f9e8e2372154cc0b1b32375c68f8cd51c1a31ac94e878f05512f1e5e38be117a63aa45e64dcf98d6347c66a8d5d1cd221a26dccdd7183330647024ba39a8a2e8c6854da181d652c26c8c749210d35e643487a70f8246c2002cdb1195203540024d6b888e1c8c2b94c8381ba320a6a5d18f1d11351e1598e9e9a53450490e927d2422114c16b46979d9e3b5434b4cf19a52351c680818119e1351e694818b231934a66868db902fa360268bc14b027e351a5facbf503022f6a5fbc45317ee122a67ecd291b21319697e8ca283eb373c68b818918c907b60f681f4997700ac7c94cb99bae31ac0bf8d98993f111c7554c878d960d62623c3c9078e09e41984bc5978a224224fc49f1b7930e67c38c31a2a63e246794c219efe0f1a3c3c50f0f0d0f4e2e583d298173e146054c1b831a062c6134c19a71e3572501c145027e3382500c4c912f9256e618817f02fa3062336cd991a3e060c63544cd899a33b461c8d6a899b133461c817f184113366238cfc84fb1a2c27f81cb099902be057927704f9170e1d683b114b10f7665d81a11a950caea408dbc81f71b641cb937c815f1d1c07d919904fa03ec0428a03015e16b42cc82c5229a05d474481c38d0a3bd2057c68b04fa280c2e180fb1f4e02bc9688dd51e62413c33f81c30cda05d41ee9166815f170c94c827d01f61a2c5018dd51e62413c2238fa7015e19b4794917324c60594195895b197228046ee8d1e8cdb1964385867f0e8e17241ed937c8b87280c8c48c1b0b6609f407d8a030d1605d464983dda87e416464f41c38cbe3a740ba40fb84fa03ec60d8595190d03ee3368a0304fa1d1c3458c1b0b6616b48bb848d01f637542e385c31b4103ee60d827d0b6619b42d6848d087e05d42d18a031af2498c34592290ae605cc09d816301f6070c1ee8c9f1925070e6048c711c1a375c0e18d5c9b431c2c04892908cdb19b40ba827c97df26445f74d798b6a415a666cd45034637e2336c3db183609f42d685b50b2a498c7988c870a9631c43364c8790f23ffa336d3cf0cd92fbe7108bef1999306e1748a0384fa05d413e8a03010a1c0c3a38c1b0e5a4d2260dc27d24c61c0c8784a0384fa498c60d85b50b66165464386871ffe16b48bb87770ad6526c6388a029a5b0adc7ff4cdb82c615ba643c27d02ea1c0c85a4c858312315a002cdb1195235040028da098df0c541e24c1b92c209f41ed817492c31c0c9fe44cd9bae31ac71b8d2d1a3d09f613e84cd0eea4e5a266c27d099a4e643458f311baa05742b9812b087e41f213ecc1b1f4e01c413e859512c245042d685b30b6a1a2c637937b249e055c9388879088e4c1c6494c6fa6263ca428b4c1b84fa15ac381874726e2133413e85b50b5a258498992e50b2a450460d4c2984e64ce24b0c4cd04fa16cc2d6848d087e16542da8f2912c248a47d380c7184a15cc0ab827d0b6a165460dd37b0a2d25866bc8960952b3e2c2878f3692c309f426685ad25ca16542da8c250cde145e4b0895712a633e44a8427d899a1a2c73a8c1b088652c42b78d110d0a114c0b1815d0a2e120423f87470d1645f48198e0d1bae347c54a826b04fa377489845179836110c2b7868b1cea45fc2668517226a439228bc2e91836110c2b7815d0d1639d4a5884b324a613346888e9119b630a443c8516985321cc5c58589115a253228bc2e90e06110c2b7815d0d1639d4a5893fd02c604ec22986851a2246f43948c2918de22b438184530d0a1d1c23e85890c7a0f041de81dd003e006c28b4c6f929a339461291b726361622614c3a508a61a1424a87030e2e1d1c769865b0eba18f423b838d183e0f0c1338c2918de32146438cdd197244c41298eb5061610846f04d39939a27ac4f78f4313b130a64a68c29251644c44f58f4313dd30a66148d39224e35c28dec7331efa1bcc769519f82fa062c6c1518f8cbe09ac31e514988a64c0260dc879183544d63a382ed22ea166260dce751f520ba4381917f0e8e1a2c175913525321cb460d85d51162450c4a651359cea0ba42668747231e45245c586e90cb61d742cc84750d0a021c89a863ca293463c90e868b1cea45fc1758fa905d21c0c266859927fa462c2c4868508a61304943914924de46dc702518f9cea0ba438184cd0e8e463c32d8f7d0b321a142298891091e4524260518f899a16642c4845325b13d2e7a58e06a317162464951439d1e3c6c97c817d2629443624680510cbe0a142e58c929da73b4c1e64cdb99b63e1606f918e936726cc82a8f84a1d3060c0c28c5c850f197c1435055936605f47c4c189187d357e6af8d450d2635627a5cde70bb637f2147c28f228536ee06a82449b5f1ba485c4d91a37a2c8a314c585192515d619b8732899b15d473e84cd1b5e462c2d685b31c6e44348c585950b6616b42668a030c5215ac38187471b223aec9b94d918e8e4e043374a039b7638da314c4cd231616b42d98595221a152c9938f310c521a1c3368a030e8e247c4568d798dd6306a501cdd719261ca460d901a899b462c2d6910d0aea13343b193f50ec219748888fa70166328a266d18b0b5a16cc2ca85a3221a15d43a3868b187a49f42668fa71f1202b4059801b269e280c314867f0eee))) (q (q (ReplayFast.packedGroup 6 0x134682a82d08263280c3ca87a709a204c4434810119e51e3e6a28d7b18ae342c3c78e008f0f05ac4b4440b87ca108420547819b1a345494e8c628c0f321468545cf9b8a1e6c6e544af81be33846978c2d0f024a721fec7c10f861e9c47a83fd258631ec64543fd984e21a461642d1981a0b4406081bf0f821f0c3d388f507fa338463d8c2687fb21a46978a7318590d164ec89cd13f627cc63c89c880f301e42c3811085a330346ac8dd11212364a10fc589022103962298fb481870d1477b40c19a0631346b888d91a8102960b6878680f314dc383842d0e5201e430384470ace195c08884850bae09e4a6180a5018611fc072847526f6030407cc52f0b1216743a28fdd202e076a060c707022216243a288b1129a03048db8ce4818314cc98040798a6e10b430387290ace1c1c34580c1001e01e429783f1268e12ba03cc42d0c0e159c060800f181604442618079043e152c07c8c7f136503e64a9895912a247444ab40c1885a111c03c821f0c0e117c394872f0ace1c1c2928c0d01f2030466c89b32579087e38380e30e8e1672060c21f018103e6061808b01f1030e82093488183266c606895912a2132c6e88d1918ce30c46ac40798cae10b430387290e5e159c38384470222114c0608477001e13942eb8c0b256e14bc1f889b300f10306229842d0b2e195c22f87290e5e159c38384470222123c1fe8c7f0b121d14458803301824dec80d80410a5e2e941c680c28183117c01984530cae123c2e58d050c0e1494060821f981a26ca060c99b181a22a44558959043e2fc403984d301820b444a54079801e13940398043178e14bc2588dc9202e4e2a019c99b11b637446d88d031b6a31346b88d4114e6084c01d879100f21e7c6e280331b3914265ee819b17a510b634585cf08860444216926d0a1211dc42f85888b9f14dc088842d0b9e2e8c93680b304f23b2c2c445cf8a6e04445d18489090a16243ac85ce9747044463685350a5e10b49368fa9181a2e8c2c4875907e130c663d94ae885b072c216480790d202f43d6442d8a6e10b23c0c8f50f8652ba2eacd150312318a216c42d18fe0442216c1110e0e32c42b385650d1614942ea8e8f1a8210b4257c99119b910b63458e8f129210b46208d6119ea21a43d487ad11ea1e644038781019e302c89494b108ee12542578da708b636a23c0d29d08be4da427f80eb092a496c64d442d9ae2313406d88db189a340c6ec8869027a08543d487ad0f0245b447a842d1b964a749798dc48bab1c1c658868b0baa30c4663819b0342264464c4bc588fa2f12663c68b1a5e06744c88c8a986304443838cb10d1615942ea8949186131ee3e087c30f4e23d493481308bab450c69085d501be31ea2eacd5f0a4a17546bc4cb19e2a4442618cc31129931fe383852f0b121ba41f84ba39d1e14942ea8f1b02fe357c484c13f020253ec098478f974621a4267878e91b321a47a3929c91a70404484452b91b214ac4694c6fa2de4f3a4c8c4b31b41044629b81108cdf042c87d4111822231bc337815d261e324a337cc6f02220e9463f8f290cdd18a63d386288cdf072c9368e370cde45349e78de1132119be989866f129d31fe088926d039631bc794868b074a462c223930f1806357403686570c1a31fc2298de10d02352a63fce370396375c95e8cff262606847f64c6f8222110c91081111e52110c0e5868b074a49b4a59850908a6378460184811bb930667128d5d035a33522eac5370ba9037683f835680030374000421b84363b825f0c17d257d2e8e06c8f508bff193c2ff4a9d8c8a353240dc6e71035242609f8908920300e448047f38e024cea36bc08d1a8d124e09e84928c5304f48c144ad8e1e43c2252c0df1e3d0f4e3678d5a862b1c1c86841ed8c0e07b2030c44300c1038e0ae8dcc800f038c00342a98e224232126cc3f049a35ca13eccd51bae06746cc420799621fcc63f81a319350446088872f1926300c10381110d16159413e918122d211bc25894a322c6463c1c88c6e84fb159c7e881110e5a1c1c34582a90e8e165c6d0827d02221d1c18a8c1885530444396870705520c8460190a48553300c154431586723dba154c1110ace3f449e7859d0e5a24942598db884fb0c8485242078e0e044439687450a5e1b6418a91cb184104463838111180622c2088c52f04fa1c1c1038111208228ca103c20704fa14cc29b85670aca53844cd8c031a3e383471b8e051c6235746eb8be12332084c2118a9d0f0109f615482070e0e3ca4314872904fa0f4c29783f19b2205d21e9ce051c1a084c68f814718d612546cc866d1c0a036c71b85330a6e38c46ae803f084644bc95a8cd5246e375a13ec2a904f9030e1f080c31ccd0cc637e8ee685533fbc103848d0e0e443499883cd0dae0f4c198421f9bb62e8c2528df0840f1bac38385670aca1a2c39982a901e2331c8b4846f2302120410f83f1092a38ac6f78e05180600bc10391991a9612b466442a99e52159c7e8868b074a378415484fe9bc3165c9e78dd71f3225fc4c7894d2046260a154c7070ace3f443458da11bc2117c1548d910a6230626f0c45f02ea0aa267fc9eb13d227e44f7850f19fd3346a808cd107a22bea6eec4b11a97021c6a54dd5833e25326dccc0b1b7130666058dd7279e3062664ccc91a3e38347028cd51c6237547154cc9807e) (ReplayFast.packedGroup 6 0x3ca410d85868263018c3a3800f0e0e00cc45891e707924214139858902ea35bc612827c80c704c41568f75001e159c38385650dd2018c2c394d70a66167433d8c7c85bb0b7416f807285d709b402f406185c20b8c039400f80c20cc400780fb80662da2007c0610662003c019927501830e94157400f80c21d1c38383a5001e165c37480c101f63da41e78dc905de2bac4f58b41165e05b41c18f330bd503ee0608033168d0306030833100c2003c38387470dd200cc6e482ef15ea2d7c1d289f5014a0f3c1e887790d0e2a12007c0610e8e159c38380330a9603045a386791ed20bac29785370d4a1aa4394860b098646ac00780fb06ee4dec50688cd1fc6423c27c89fe86ef4dec50b40c180c20304198c67925050bae297865305a324e41e240c180660e9457a89f516f22d7c0b694a880c303042b383fd05a20bac7ba85871f2e2d045a1864f1f0227ac487897f168a2cbc03081b902d21bf433e81af14f50bae5a083a516960ddc59787711f2e2d141758b1c85a3030425a80c105a20ff419883a513de2d8c8508471911a39048538f1d14fe11b61638b5c8663030416883fd074a11b424490230a1211c43b88f9716ea0cc459545099f16212c452801307ae134e54482c71e3a2dd2244c9f909120a947cb847087fb2d341d284b507fa2d92268c80b08ae14721fec54b17020ff43718a9508af0fcc7b042d181820b4422b84b509a22c1c5068ba710fa2692268c9eb15d62eac5a5445781820b4422b84b59eea161c7cb859c88af115c5ad84af874a11b65b6902313e1115e1d2845713de2bbc6738b6288af0e9423684711f2e1224811845711362caa244d39d13cd11c659d902313d111b67c5884b112e004c850845793f210361ea8af885a32d340608567055a193c206892b05a22cf2216c67d07c110361d289fb15f62d949c9884d1e56416c545867d25050ab615680c087fb2e045b28b3d0c8e3e5c596437796820a945a540618c9e0182198c66b06610b4633d82d10d490c6e23686a885d73b4478e42d19f2a423a15dc37700e50ab61e3853f07910a967768e650ea104c601982a516f50306060813100660e9415683bd055f2d1c5af898916d227d40518aca855b00cc152cb4715ea2d7c4c48b6913ea0f543c3427d92ba25dc0b689b4827740a44284131806616240e58b69210a375a060c03316f5028e08c8f5680c350a435484f9211d00ce051859702623ca405181310e8a00cc3458061018204ec8ba858680c304c43ac803323ce028c030868b074a1594383856700c614dc2998c7f0b0e45247e982e707820efc1f08c530689028e0988f2902621d143ac875b00661a2c2c380a3018204ec136827d1d95028e3458033026214d42ce858708be1d143ac88b11b9214bc1f88f790a6614dc03083a50a4a15942b380630436091c13983c1077e0a942ba80a2854b018c458822910f209cc930824708be1a2c1d282eb00ae0a94051cc531a72028a152c7771886115483f421b8eb61d643a282e705461a1c3bc821b08e2175a151c22125bd0a4e118862684fb14cc29a852f193e09f434185f108e20a8c833427d8452327c38885d70db209b496f41f59f6a0a9a09dd0e5260e15da031c04100c504c60988033027614bc25f84b903ea162415d413b826209f401991e700c2149429785370a6a14cc0fa8c710c62162413988b1027509f6019868b04fa0ab47af9259123d09f6098803323ce125403085250a5e14dc29a853303ea18c4827858904e622c49bd8dce843f33546ae8d992272375a064c457019107d6019868b079a0f240608707207d04c62c4803323ce018434585370a6a16746148747116204c43bc868722ee3a340fa41318b123aec8278c25115a145a060ce3f24da3c842bb40a3a6f630240608a0302620ff43c681c10f0231cc05184230996309c6168807182107d62c78747116207d46158bee83eb27f40fa894e827733547188e37092e373a088c6411e0d01863458033088617348c38453022204ec3a284b118864d1402d8443043e01842bb421b854a0abc31e413b9c7e0b5c87241118a6e1a2c01984430b9a130c1d281110b2e46ac4c88c710592152c09d89f880c31c1c2b38060822352f434580330886173407b821b1dee130c164854b0526165c1e783a50b12413c13e81108577300c6214293855a3d7c25a925925d104460888293147e396c51642938c824b9c801421f8dd215da09dc6410ea6225444b88610efa1a642d38665145d04463328663146903e66f68293052e32ba019c1cb006503966898c6103063622061c0c301ca06a40d58c8a81cb32640d68d2e818733146aa81a71b1101e63ac8588806700cc345842d00f2111c987806d0c1a055c0b19474806704442c3868b085a01e4223930f00da18343888111006649b4242848908ea087c3a287591a96175c340827901f100ce2168447022201e4910930f02ae0aec18d85870d16111c987806d0c1a17640ab8163027649b4910845f0cae0394019848f0b8e172c60b82d10186406a168cc0d0a4a05ec3c784af00760b44266895b0996134c2998213081a175218dc5250b0e4dec606813b08be134406042bb80f21a2ca59811124da4da423b842d0cae111c987806d0c1a1a0422987110a5e16243a287590bae1b6418d938a818711c42848dc9018644ec06582bb20cd)) (q (ReplayFast.packedGroup 6 0x4aa5e0c65d0cb64cda247c48f184605fc677448f831205f461d414f829a053a064d3c50192123a5c1c5fd21fd249e56383a915e1233e0a689268f9f16943e74235846a3efa04ac1fb012a3efa42fc85f119d2a3607794f72325060e0c18d0c8c1719e4328874719e221cc23a8485010e486c78686a90c1647ac70c82e493cb14444f246778cee2bf249fc05b00b20dec7cd48b7a05224fa33bcb83116e2a322ffc6770bfd210e265884297771bdc36e950a975b2c7404d8a4a896b447425a8ab8975740f44504ba7a94e2d7a149c66905252e8e33d84530e8a17a46218f969733193488c4acfa50a2ae41d88ace961705f463b4a6194c22e02583c16520d92c1637b8ee6883b0fb420e4ad7964e0a845944ad58a22143c59f4ac38162007c00e8ee495772cc42648b20859f0b3c53d4aaf8162049c0594a95984a0e3c62f49378136113449b4a738772295a536c025083105de2b4817694c30edc5684a598772293a51fc6dd1db925462028950946b46cc5c44a2389ea19442484a1385b619f443b4a0d8dc62b52502c44d17ce0eb42bf4a03875a293a4ffc2cf14f927f63778e7d217646e24eec645059e08b412d47db8fb64dda4e0c51f136b1c64187462387520bc4373862293670ea428789a78dce0bc40b589a7273d26be1508b488d1f0eb434749a79e861bd431147618dd21d824d1cac3263629323edc7db1db5189e313857f8d6215fa4cdcdbd18ba05fc6c149598de625624c8d16f187125b66358e1b031e347a4b4c10f2685256e2fa869692b30aec39a4953a1ca04aa4a8cec5129f0a6c845457f8d7a1adc35f857e9297525c76390ec91db0d7c47649478dd61cc24a2c709212e22c47fa4941913e1dec536475582ca4eb23a7c74f111a3c140b5857d0af618943608754927b1b4439a457f8c4615fa499c64f0dd217a48e190a29043035c410912a86bb4d4c1ae46018c861802497c371078224ea311c7430c451d86610876092571c1437591ba811302cc7448565232611cc32880890915247e11e93169233057490749178cfa0b6c999490f9a1e36f40be8d82921305ac43348ff955e36c2474c3bf221d236e97885868eaf0ec4320875691b345ac5b44765877e1d92467ccfd16d1233661a89dd188a05f460e48cb8c0e36c22e3c5c71c352306077826f298522ae78d8e8f02fe31b201cc0391c6522a617d91da8c5b18b431986a2911f101434a472980ee0a5439440dd9f36037243ec02b20962b5a104c2090426379a42fccfd10bd219680190a11425217e59b84c7164d214603780670a0d1e065858553160906a63c08d6d1b7e06a469e47ef8d8e4dfc50247a7944635c2394c213238906ae3948dbf0e5235b40d58ca48d373edc34f869b25d51e7e0d281ab1add025611f80948f371c246438734849f386c1278e048f1f2e6400f92b28d4303dc350913e8e571cac39286d88d4f18bc31a86a68abb37a4137801d0ab91e366b88ca90356370a3c3c19d033632023c0cd51199d1ca63948d85033a3302394c19f034a3252060c0c11a7e4f22388c6eb0e6911e623c944a8d3301b486446478a9a26ba2f8c5f1134d053e0a1814e8c6315542f8c5531345159607885f12619053e0a78d32848b15946d68ca51b6634f41228d9e8be340cc8b145d781c23d622eac527100d17366eb818d18d5171e6eb818b1a3d170e36292d683d317140f494128aeb2aec4b689c1075625da03ec0f1229901ee03e807b10c9159e379915c8acb159406f80d3196915966d680d5194914fe0a787ee8a5f45643e045178dba4202284c56d2202441a27cc2f1054513ce33286c289a3448459f855516a912d688e911f14850de63848df285770de415d4407880e263452c83b3159d12be25785c3148a0ee457c44af92de25941d7898c8913423c39843fd89f213cc03943c584222f2a1c8c10528210dde0f393be86632db452883b913090bbe5b68af107562b1a175c6531df90b7e31686330d51086e33d84e304363e5a168cebb1fb21aa2157caf502d62d7a156cd09194d0a8e28790c682630bec098835684eb03ac48c41c98cf24cca098c1632416482474b8ed881f733dc9bf810b1c71030606081a30342330a060cd53034a3222031c15d27a9003e0318707006603ec3a4800f0dd22da40988f74801f018c5a1806301f603040078045128a24f47b389412632517c4a3400f801e15942b380fb0182018498c806316b6152c03180c1095e072210dd2eb098107261d28bbb1782298428786e31fee134444940fb80c6245c06080fb0a5e003c2b387070aca018444740fb8436030607d80638e0e03040e486e900c63dd43a481318b0e04c46e4838b1ed216720e4c0c100c6003c2b387070aca152c2c481c91ed2165c1c78eaf1d7614dc93a88ad079a018415688cc8393162403180c1001e159c2b2859d0cf649d41e6827500c23a7425381c884fb143c79a41318e924bc478c83911f8103060318131077a00cc0604131801e479c019908528d5018e00782c90ace1c1c2b283a50a96018c3a381310cf23da42cb8ebb0a6e3abc13e86e90c9e4df4151931b05b6018447f82af119a24cc4978e7911d10abe9bd82ad915623044658bad119d0a8e3a386e91b920a8c02f427d8262086e00782eb00c614bc168413180c604c401983a504360f04157421b8dd21d1c00787071b92) (ReplayFast.packedGroup 6 0x1d6c9099383016602c40358069003a006c121885f20a618348a188ab816e27d2122c8ab048a1672455c7590eb62b0a3c6c1cb01524c4a104c20917c91dce05490b304c512ee2c484ba8a0f1e340d2819f193112ee25d80a90396312a25dc263015242cc05483cd000a098c3a491990976498413981cb074a16749898c591dea39dc258935b26f6018ca52822a8977001413180a90e92466485981cb074a4c4c73b8c7926f644b46cc8cd51bae35740698d171f3227dc4fd894b224d0c0633c86510aca02ac35442458ca219ec0558f968153098c00280a9060239f487d811302161d241ca838f0eb20efc1f8933725a2464c034920b0ee616742cd86890489104e5f786a8860300140548263121e072c1df92d126a249b41c540a98b12243c0e5800504c61d248cc84bb11560e2c131838f0976232c7988005079a104c054827f072a02143a49163194a45c43b986870a0e482418088f2919700141318749233212ec45581cb0716001413183cd04fe32942ce48ab84c60e3c0e5926318e227344fb89f50dc231b4362c1cb18e227d44fc89f713f61bdca8544bb84c61d24209839525e2232a209c005229a01f493681cb0717529441b4301821605ca115ca2b16d500160028413045612ec13182fb275a0e741df90e305ce072c47f814fa36e27d2002c1cb0976266c131838d0976104c6428e7703961d248598cb92222335c4f8814f222a1d6c3ac830111561c541a680050b3d053e13184bb0456321466b90e312a608ac20982630976438c85981cb13ea0f3465c838d071632143a4814f11561b140108128829f12ec13190b30e2a166a002cba511fe30d4517814f000922ae3a493908d8b444473b86c50d9204ac1ac858f00de01b403382010cbe3a6c45544138976236c73b81cb236a072c25d899b11b612ec13188e9127e2f4c3ac841297a7072c65c493f91d2098c1c681cb11b639dc25d874919724dec3ad8ba50b3923a625d88db039632e413190e31cee072c9bd83cd024e12fc77a858e91b712ec64246a599664134764422b8456475c13144138e921dd49c8422b845612ec209422b839612ec61c8cb90456236c131858911d20c068719482845712ec13188db0602072c65c8c39183a39dc2ce87490cf62f4c7ca86a90d4a08f4274893f045651f451648db8b3a072c25d8cb904c60e343a488da983b1d6c77f4bd38cf618f425386a8945f307463d8dbb1aea05fc62848cb871e318a25dc4bb039630fa25dca2f237e098c1c9838f191e1d6425d859d0b323cc43868fdd1de614f41aec35d06ad12ee64f8263191e0efc51787590eb60e3c1c9839503961d245d28ca5181232bc22991ff17a634ec34284bb05ce166c4658dc911b232c429e85451b2132c663891b7210a201a657c587145d329625384b117a5327e1318a2f071e0e543a488db18c5323e2c48a2e9917173470d4093812605ca517c1cb191528b61a991f1040109168f88244895b43242564a2b945628b4a558a2e991747fc9e744c1852e0ab2131c26309820f0c0ba8c4383962f740c244c184c60f0c62142638982098c73e47a78f4e365a643c01d002a006c11c90829887072c0ba899a98574a2c428c16b13dd13060ba82630396162462544138396266a1a2c6530cf24d7c0788fc284c70f1ca7c83a502ea072c6158759190e39dc8888263272204ac09485870046006c1a2859d0e1a16621a2c06700de1b3c2299175018a0d1434285970e16106426043458b364dec209834484c7098c6158c87078e1974a7c88510962129c133858708ee4f42131cc87078e30ac3ac94f9191e322c9c88c5f2666098c62192f120ba1c342ce49e182d62782647cc87078e30ac3ac94f91916138c9c88c630eea1672643cc2b078e19746438279191612149e84c8b8b0e30aa644cc23100f39844034c8782ea32160e58c3898573ca41e3490f839647fc2e34185921e06146158d0282fb370c689817d1b11320669281a1191d31fe23f84fe824f033409380ca91f311fc47c4c7d8c9a1aa263dcc9902fe30422f2c6a70bca501a455c59f0a0e349c2f388aa98f301a403691f698e704140bc4a27944e2782636c033015d032674684b30191318e2cc92ed0b3930de9e384531cbe086a4cdcc371335317e33c867b0b39316e38a8358944f05ac51348699ae23504654927b10d1087e29284950b12087a62ccfab1f2e02b2626c27701de43749af905d1c31104e2098d26904712c42b244dd8852208c26e48079b8e340c6548d412032201c6e54c49841645b2616c3c7185931163838563213516e638386e90b72003c39a4c41959a0ea457b4c3fa3fe063a61bcc37271235c261bc181031a30fa61acdb51afa05fc62c4c31846e40ca616cacf121d306e97d818e830b467c0c28d70831f127c60d8c4d031e340a615c18119e521a66a088691a0530a668f8d99030a386a0a0c1411fe5062661b8ceb031235a2247c48f1891308e2d28d1b1b2d173e6b885cf195103e607c8df91bce0a6c65b45498e0e4b8c2a44c218c5e3dca60ecd2f02fe30b260bc4250856389a606cd9702fe31a25f7c0ef17dd2fc63a280ef291d2fbe546935e97cf179ca5f4bdd825604a403392a2952303c454842458e2a23ca0a7c14f037a09125e9c74927952f2e135827f0c792f1e8ee8b768e6f4b2c39b418398b6060c6c0485190a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3461b44ed89da1e345c08b63212e27e420688670cca2de23c6c8db0f1a2d7c84b88aa8f1b276c4fa878d02d23a0c7e78b0928c22c324edc9db022205a44f648db96ca51cc0ba88db212e0f1c6c144eda12e13b45068b63170227e43bfc16909e62d5a276c77f16ca13b4455c9ff111a39042948b4e8eff2874455811105f605940b493ad0c720f3c3bf945c943b29845029003111a3c144fd89e382d242448368ba09213468c5a6486790ce278c4848a1e90cf05a44338b9f16222b6c17883a90149283605b8a36940b02dc51c49db8cca0444a308e6f02d2276a4ffcedd1a622832357c6af1db926ee0b58a049323026c87a495d8602214642889d892a71bdc36e8e49265924fe5398b7c927b153c8128115091d1bc637889ea925327141dc89f892332a2c2358afa921f28f450c854f144123ce1d88aed15de527c57b4037804200da093d16f024e4dea474c10521f1236e0b489ba91970adc1ac486f9de6259a434ce8d03eb03a40fa482382ea30b23e5c6d7131d1e8e4718edc8f1b0ec457a477593fe2932392c725245d1dce37b86ff14391bc64fb854f13d91b5e4a683d512dd1b168538f1d12ce0b1c4c346a78cca19c44ce469d8d9624f231cc9f9076e2732317c27726b9186e1ea8aea8a0f0f3c28345b9988a16e230cc3a91e8507be30c81ee8177034c05d43c5805a0f1230cc61b0c3117966328cf08b9f0f546744565841e1e8a0eec1dd0f05138e002896a89a34a3c4a644bba2fe0bb2007c563001d115605b895c8487003c2b741dd8f96201476b417ba4321cd2053c17b03ba12ec00280450cf21d1c05380ef048a523c6788651010e47cc1378e19189a115438682b505ee4efa053c1dd02f612ec00286f3008a19e405382430ca21aa2121c1d10e8e163c67883451a0d029e0ee874702f612ec00280450cf203c41218565291e33c43299031014e138c15a85990e1a3efc2b344bba3ae05d218ec26f238d0ad600b80590249098e3a28589045509160778a8d291d077602280050de607440ee8589008a312a121c0f108fe523a115cbf517bd07760bd81751d421d248cc800505ea1bcc0ee92fb0b3616742c3853b08ea501a0eec0450b8d0746327875e82f701144cd804502f607440ee932b0b1107760bd8045000a1bcc0ee81750b36044c88941dd82ea452c753417b82f604140e8904118be21bc32786510b1507460228c8a82f70114002817518be1b1c82080050de619344378113066d01160e581d1008a1d147a04063a80e179494d86a6808b090c002806302f62f344c8800500c605ec5e683bd008a090c0e886f3048a1bc432d8c3906420c7497a826303ba165c386822b064a019c71f935683bb16644948ba5236a02343ba82b503b90c060b4816715dd08ae33c92ed04564494354417b800a018c02286f3048a1bc432d84bb08ea05ec180853d12710c062cc86851a96019c6db417b848a001403186f1097612140e894d50cb60ef4121937b09a205ec19493d082f705ec00286f3060113460bd82e912521e9c6158dd28977001412186f318720c748b792f526f6098c0bfc9f71e2227aa04acd891b8605fc6304063808a090c0e890b30791011612181d1000a1bcc03183bd0b36091432d859d09760c8418e916f0a7601145d286d718b50116378871506b2159c751804507c24524a6a8094897700142cd84bb0a8a14f42b344bb80c6001412281d1048630e4908859b0de21bcc9bd817b06030bcc18042458b0e09121c8c4b90721091612181d104890e4633d84b325d61aa2180c53b0a4a30e490894d5090a4dec7ce839101c2173a162c5450a7a40fa031c58903a20f2412183a5262632e412280630b39091625d931280c72f440314243848a0b14002832122de090c386904f1d45090e00283010b12090c2ce4245800a0c0416292770b1220dc2688e3a84870b148b7927703a20f2495d824317a220dc122853fa6065292121c1d107920b148ab806725a249dc002831d064220dca528ca504862a82122cc710d8a27dc36e89f88487001437983052606091434f869d0092302c1214301877a05d2162c2c5000a05d41de8588858b0014379862f0a7e074400286f307920bd49e7943f266e4b449a8830110f2381446c82c5294914fe00286f30a7e18be3ae8bc1279d14fe0e883c9279e4d4400282f50de6166c6e4838a845703ac5e24063a2de48442ce882326f608aca52806312322fda25dcd071971104e25984fe848731ac7068e3b048638f21c8cf9d0a763724644431b8ca20c6c31e42c59b920b12147c3fd1841098e6068dd2848b3724a6c4243805214fa10fc6350c7218bc1c841d18396098c002824503a20eec10f874718e645bc8cc937b1bae30ac6cc421f82ea4c4a0e8c263000a0f0412283bb043e03b49f081d102b20bcc623421f800a0f041228243051e300c2cd859d22de466410f428f800a090c12283bb18e5090e00282432625098e1318004848b00141e082450b122f4a131c3c10b1109160028243877605d2054c64f0825001612180a9000a310c13180a9263e090e3b9826309760efc0028bdd0976098c0e583bf015200143a491990f1a1d6c3ac94d5048a3e7412184750b36167424a8d3b05ce0a3c67288d90a4a1d2417d91131b9214f4611937b10d1090e002826309760efc3c694d5039602a43a482451f3a) (ReplayFast.packedGroup 6 0x740108ebf237e07840588129079e123c77c8ecd0a32146c8aa8ac88c73143c4c890c11485182e5d68a4b168e277476d8a7b165e1644a4890d521c515d632e8fb08ae326bc5a34455824e2d945028571169a143c7278847101639f41d283bd077e11544eb8b7f138e1dac67d9477144115c68678b4d1cfa0e941de845513f513b61f9847583c24ee222ac16915a204645518a5a882f05a44f0411b823604644e0432d98360612122c16b215506de855909082b708c443d86bf2161049e2d78036822f1904a0040c982d217aa01bc037130600dc4c6858d006e045c093859512fe1b8c287897d23a63e2c320884b112e428406486eb1e5a44241b88574824f134c08b40c98b2a164c4bf897d1f16212c44b88471016113c37181750e8e26048a2898b12de26242a7900d17fe32b4328867910ee363c24b83f312ca3f0c12288790192325208bc037131a00dc2c681b712fe0cb4287812702b6045a093d0270dfa049c32891e3130d049ea3081270d4e1b5c3e841278b22049c4aa432d806e06dc196897e88072624777897c865b143c81c898b065a409c37a8fac865b5184309889f065a1a9c3b783cf08aa044417d90970ea90cb62c88980836f00dc4c7415ba7d240e44bc41278a1e51849f48972822f258c81c895e806f045c5b1858d02b6045c27681750b2616545a0803713de1b8c20b87470e1e21e4093867910ee3da41648245079e2bbc0b3945b0fba2d3c53f909904621fdc14f880b127a2e4a093c12715de276c5a74037822e27bc0ad87030b1a045c276817516821d1c43c9097078e00dc5778a7f036e2d7a093caa9162e06dc5bb4117824e27e4093815b0b1a134c0ba928f08be168c2ca859313d60cb437189ed13ee1bc44f489d90df61a5422788df02d6100c13e86411ada363c08b8824865b27ac2ca9097065900de328867923c621dc305916f245e04a434e8036865b27a44ec89cd0dd626ca093c15b024e13b423a859510f2164c5be81690ae2213479587bf108e202c5a58af916762a241968b5689db056c269c3db1d7e0bec1ed870f0b2621e48598f31110a0d7434c820088eb05a42ca85930ae22134795909710f210345678a8920b62be2206c8790e0642dc85983db05f619fc8df888526a618e2093c15b0b1a049c2c9870f09a605d40b4874715aa103433c88771ed221e42ca82c9048a0f3c2bd8847109a202c795847509da113c35683b1189e185c74246ad95ee24f457644ed94f24264574447595d62cbc53d83b11cf1103656a816910f216542bd884d10963cac44b8475081a1b8c2768aed11322bd2276d0990eae2a1223ac475166d134e2c9870f07b63da427684d3081b103459f44ed8e1e0f6c7b48595165e134e371816920764244425889720ca3b745658ffd14a910365a386410d5a2d22093c16902b616342ca840d02ea21e484b812688eb2cbc3ab8ae8881b164c3818f8f216e0f6c85982fb0cfe3afc442835d0d323f6a1e5c40526a906de3208d76824f1d1c0938c39030a11d490e83cb231e141c3bb8d8882b706dc0ad8b62836f056c0db84ed09a627e40b48591081a15c442588a52156215c58144d389a6056c4fc44d382b606dc27681690b2215c442588a5214e134a31cd4bf0e7115c62f590911719056e0db815b0ee615c431c8b61082e252c5984639836e056c2b8877316c22cc44a583b714b23ff45624571836e056c3b984dd0ae24a3c15289e88ae313742b88639113e1dec83290ed139a3ff449446398dee3f844f4457193ee13760b489530c7213742b89463150e0b1c57b47738b2213b231cc16912a615c4a3645499dba4194a458add1ffa297a238c19703260364467441787622bba0adc4ed0b2211c484b882322de04ac0948cd70a921e6c0ad8023082d11c62768591036e11c4885909705f618e4432888d1e0a39044f78639054a3c0c503816528ba0f3c9d6447189da06dc238910b016d13ce0b4857a88e31e3484b847113fd13760b49074836f2e042c684f309da2d944fd84dd0b22117c2d18169169a143c848903b1092211c426881d10161ee47958b7b167a296c5098a8b20be514484c8afb1ffa29845688119036e430226ec59110ce1a2c3208edd111a3c1426e8a191cda282226ec169212213723a7c3b10e9d13764338baf1dba223478285eb0b222e3a0dbc19307ca06dc26e44f396ca13b42c889fb212e442c0b484f30dc6424442588971dba419457144f3975e19040b48b8f15b217ac75e901089db163427684f28a5321fc53744f3921214a45b185290b42125422f877f1476285c3b988d711aa287c287854f0dbe40a46e98e35105221fc3e984f314dd1dfe29485a108a605a43bf8b7d16f22d5c37b906d109622948568a891696513c48b854f02ea12bc1e48d7e8a53168445588e70a5227bc4738b61016e1944a1785f316822d3c37b8a0c9157236c455895316ee19ec4a98b49204623cc77a893e921316845c08b65121227ec43389e3109a212c795889729162dec33d8a5b14263bd4a3989189213219c3208909112622344058f0513c6243c5108a191ba62ea4a2b4a158dee41ea506c54f1ca230046e991330722069466949db8a9e5082294cedd111a390415085291769236e3c688ab8ee6409c505949f1429219e36e86e317611e360b4811089db16342d084ed0ca218ac7cb867b23c6)) (q (ReplayFast.packedGroup 6 0x46c12d868f28f22a1212dcae909922bd208dc11b168d09565208a4914962e6c52a41998cd2056a0cbc4d30161046e76d8595165d02c609380b10236065c4c181270162046c0cb894d12de05b44c7897f21222134795842c832f06644f7819902ea2d9412a8aef16820f540b3931b158a04641d482f1074e1fec79587b7114e065c04b825b16c21bdc04a93a707c24ef4598425b8bfe3be45ae42558b0606645b2864f05422d0457783d5149e398c12a8f2b114e435c77c8b870bfe2e1212ac3d502ce05d43458e630136192c11782710ff224d412d88150fb200ac28d891126ee09742348465041a44da0ccc583033227ec12a89eb13b2279c98d85a3271a21343dc8847101605ac28789cd02321b9c1d4862321821ed428f81930dee1bfc1fa8099119d09560ba89e70c9e0a844f5874513b227140b5809b13761ed43308115275e30e20ccc19904aa0b7c98d8169212221347958315085b42747e7431582d2424442588a5108e202c2878ab921820fcc37785fb29310b7e0b4819902ea0954848884d1e56212440a864f0b060a847e78a4515ce05a404d89910882096a150c3a5213e12d212dcc3b24fa4fc421681aa84ab05a42c1874504aa4c6c12d84f30afa1ae4224844d15a64c8c33b425b909a3cac56090af15d509560b4825515fa297473183ad0ff6212c279857d0d721874800425582d211342be884d1e56186c5759043149506662c18b2d04aa4c6c5a6850f02d24d94423880b0fd6096c5728ad10232147c57d819916fd096e5a6825502d24d944268f2b2636143c37485e9074a2bec48c8ad1277a269c59e42558b062cb45a68175213a05a49b2884d1e56212440a844d0e8a296c04d864b193a1ed4233851b098630ec48c867d015106664da86228237049c0588583023606644c1897f12f6123c8f0864f21d6262c37b86ef036e438ca0589668333049c058858303322c844f7811b21d609542c1848f149e0ecc04d91e10c9e2d8437781b70b5e470437b8b5d0b8219ac12d90e314fd096e325873f215a08b445185e30fb22cc412d82c9277509568f08ac4833302c4093811b05be160c0cc89e70a1e4784279884b114a095459486f7215a29dc247864f0dde06dc87142558c9e17fc59286fd1df242b41e78a7729223afc7848ee321c5066608d8583091e47842d18315138a026c150845701360ecc08c864b0dce148c226850f1c9e204c13e8849108e213421788150fb221743f587b9132206641f986ef277217ec4fe81e10a56002412a445793aa51bc4e793bb0cf62fc42c88c690a9e2742150c9c51c9e212440a82a0862b143c24791e102d213cc4248815062a026c4c8864f1cfa1bbc0db83a5158630ec220c51b0f690c5628784f310962294423880b148643041f986ef0bf6294a16fc1270b062c745a08127091e27ac22691e10c9e05a42be8849109620543ec88a515820c54525809b0c960ecc4c8846707e6130c5a486f7215a29ec78482df059211d412a4315889a05a42be8849102a292c150c4571321046e2c1811b131d06de41391bf1dc9046e24791e113f62d345b28b2d15a2296c0b48aac8163049c058811b036e1b5c0938583129a26244c1897b12fe25bc332844d27863fec42486b70d761bdc9ee80a5131609164b283a51b5d06de08d85830b4606dc4ec89ef13ea27ac4f3816b0d1e4e3428789c5108e213498d880b0f72273486083a902321b9c31183f50a3e1bdc37f8470836f06dc5778b5f16820f541228b610a8e227c7298e63074e5092122c66515de0f5484b8ac507520bc41d385cf0fee2d3c3f588ed188906de1808583048a2c740db8ae6848b0c04226857d109a212c79588a5062a15c4150824515e90a861508af70d1e3f3c52b931b18810c560ba844d060215f418a850f0dd22134795884710161d14220931b21720e947e78ab90232430438487b508c24e442d78cec8883425c1e18e7c862b2bac30d873b212e2b0208dc98f0b062cb418a89fb169a2dec5b28b7f15f6143c36f93c30d1e211c52d880b0fd64c6c08d8ad0862b1ba44fd8b4d16f62d9457d850f27861a3c7828a5b26361fa456840b18162049c2c1831512f6160c24784550e8a26244c1897f1c9e212c45282a113160bec38486e90e6217f42208655130e222477c83cf1d7d0c564c780b1824e02c42c18b2d062a2c82247c3bf0ae90c562c1831488ab0ef473e43158e8a279c58e81692122211c42587eb114a2b5c37490cf148e234417d94910e122af4971873102321b9c1d9835f088211d418942419c9a2a12058c455024e0c542c18e7d077e1d641de875b16be293c5a08ac5013604642d780b116c20a8445188a1102a148476d8b4f0b222cc2058cb41158a04644f78745091e007401091bf048202c40948c13182a13340ce8abb174a3012247c8891dca0fa4a48431588aa049c2c18e7d0eb60ef43ac83bf062a123c4f589f513ee1994582448f874a11340b4857d1092211c4258815101622942b8863907e6222400e8021237e02c4094848f0a3616bc3da846109990c5609383bf077a0e9428c89eb0e7e27d44e289cd0136046453887b513da059418a85fd13e6170449b90e3139114661df83bd0eb60e94226858302d215f44248847109620543ec880b0fd62294305863907e64ee45c1851903c2187c12e8a628a330fcc9d593b91706) (ReplayFast.packedGroup 6 0x1b40378bed1bce08243c48e470faa1a2c0fc82051e96376c30685cb0b8a41cc84b93aa816b040c09c8067008602d46fc819f034a35ec65b808b2612207c11d8026816b0084701842f0b4a040c09c8155067e0c641a58de7041200f405a834381c2342c01586071e91040e0108e03008606cc0858d7b033a067c65b8df9020612cc70085a5069e0e9c5f6919b04bf1bac41b4103821635ec0ce8cb70366043c086801b0042380c0218bed018e03340758e010b4a040c2a28e05013228cc41b4103808621e41d3859e80430c640d98bed02ae0d0c1c48df91be2498c9278537248a35ec010801b021a040c1a7834b0ace06746858ce51bce082465b803d08d2097c06688790b3e122e2d68e0484bf00ac5f684bf096612f425c8e011bfa108c470887d0f4237dc12f8ddb04ce07c4519807088d3033c07080c7096638021c4c343067a37e21a1c19f24c635ea18ccbed029a052c09f81451c0637c46a28d0b02060cfc1a18339063250e205acbed016a466465b437397da466205ac1b3016a0674716866f1af50d1690d94d5129223e43298c8685c705ac72e80130d721b04425931d0c4a18741c441db82d641b200cc05f0c063d84375805b0c563eb48f783451f3e00647aa882f03b50b86456838f197905de2d8809880bb1944229867b1f2e021c70c91f2806f00dc2df405b8c0613d4328936f0c5a0b8c511848b02ee017400c805b0dd64b020bbc4f50c5a0b8c51192e526de11a45ce94f50e1203bc32886a30cfa18d478681770d960b8417292d327a60dcc1d083e085c34dbc27a862d05c6288c077846905c23d54749873888eb11c44c6431d81de0c720bbc73102ee1cca02dc05900b601744604469a6de13d431682e3144616fc2b5856908d2016c460805e88d34dbc27a82e30b7e18b4511865101de3d54110930485c716b439c82e300b2057c04c42e38b5a4dbc27a846905c611d43838f650d92071ca6e809888eb50bc27a8f0d0b4111c61d5896a88d34dbc32886a30cfa11a49728739006e089c02b82e488d352b47f544658d0e1de222bc1a5052e02ea19ac6890d060cd2225c58511590a7e14f844f108a1f72224c4ab25c111060838f3e885b3e9494041278b6216b409343f187e21c0c383859a881b22c4197440382ba08645c4430f801e425a0b7c701061d020637d856d0e821b7c2868eeb105602042bc850905e2188443a40818a1a3bac415857b0af24094040810102de489a1fac54d05bd0fa61e185e8874f02642df43458e123d845198fad07d247ba18ac0af08190c46377901c861f10142e087430a22113c43a926b0f1620644a7861085bf212c3be883920da16a42d385d71e1d0976178887a84b70bcc9df40d78cce205a05ec0d7092e02f212ac98f0806260a0f4c74906e20bec38486f3173a2e24940860f03d1075639688a8833316b404c4197a1aa0fc20c9c3d714fd0626492873482371c1c7df903e816340f444940a98c86192c52a4099824e02c40cb80990b2619e432780a90236255c4d289ab031226dc2a7870f0b2a21e47b4899912ce0b44a0f4189824e02c40cb8f2d0131046e05489ef0152049c05881971682046c0b387450b06026432781930b2605d40c48b4f02ce193c33c8b610e1e165443c854f1ed22cc453f82d1017232520c4c5930e8a1ba42ff87030b2a1cc48848725169e2d748bc81891661046e0cb8aef0153049c2c180a912f6049c0588197013202a40ba894d0e8a160c32781930b2625bc0b6897f2786211c4058f2d131626042a78bff187616bc2308d8e8153049c0588197013205d4054811a831310140c4411b8b06279c2c1859315ce05ac327867902360664387859510f23da458d8a7705a22c7c59480b90a9e32520ccc5930dd217fc38185950e622c7c59281d51635046e2c18b1c8153049c3a285830162065c04c864f0326164c0ba811b01524e34423880b033227b449e8f2d13ed066609380b1032e026408d80a9271a21347958847101621243ef87450b06193c0c986790b2605d4387859510f23da42d783cf0d524b544cf82c91e5a066449e89a283332a1c83b8b38832719e41a293f0815327ac0b5864f0cf2164c0ba87450e1e165443c8f69165e29ec1688ad50b5e0f3c11887bb017202a42c0818d180d046e2c98aeb0b2a21e45748a6913b22bb42d794512382525204cc099130602642c18b21013227bc04c81750e8a2bbc0b3870f0b2a21e45a08b5f166229fc3218667089608c408d931b158a04641d482f1241a2f5c5e787592721046e53f823116be2e9c5278a030fb502662c1809912f602644a6809912fe046c4c493c3109a3cac424864310f206644b3411b92ee165443c89711736259a04cc583023602645738b1d13ce2af41d482f110f229dc1e880a48133160c08d844d0b2a21e404c89cd13ea27644f489c90752190c0b586670462189a04cc16904aa143c9b28847109a202c3f587b91e56096c12e81190dce0ea4178881b21820c3c311851f20b60c443da819307ea083c38c88e501323cea12ecacb157e2e6c532425b95d2096c9888a6884ab05a42268ac115d62d1c5978a7b0752190c2bf8eb682374c6c08d8a470b2a21e458d8a7714d62b9c4f383ad1cf1046e98d859510f224e4285811b13ea27644e2868f13d5046e226816926c2212442688151e560954325809b08ce))) (q (q (ReplayFast.packedGroup 6 0xaee00a82ba87fb00541fe40fb802a03ea16ec01505b9018600a8060898f005485444b7802a139a24cc0151219122e00a908e88d30054796443b802a420a208c0151ac9102600a84fa85ef005417b4403802a45921fcc0151cf50fc600a8eac878b005482843b5802a3efa1d3c0151f810cb600a8ee280e700547d0405d802a3bea02cc0151dd1009e00a802680af0054039405198620142021c05d186d010626585aa802f0cb42e34015802a016402b81c6802b005c00a81730082010c9bd88c887130efc1d0413b8276169a1b9ce23092e387a1b5c49926690d6e3339404869b0b9ca6380028687262c5be83b115ed0ce64bd898b130217b44c1423988a608e218cc6f305ee1b6211cc65f0c7908d632f863d047208d2186cbc704090bbe788864680432b3c010898c856f19cc89e4021959e008415acacf12d505be118816e85670e946d782ee855316c40cc42759092228ca86857884a7052c06f8b9684874a2c89883a913e627ec5dc89ee8477263c4c1932112dd082e6e193a51b110816173800283ff2bc49908b6e83fb47fc9ed41158e1217a432786031f5a181408a8f7c83f31674229944f126507760e580a683671bcc38187471f220dc41798b9d212e18248d08dc906b2100c2b741398e2a3c940ff81cd0d0607f411f8411055241fc09b90ca813f10e42d68f7a809749b40078e74808f168c1f2802f007e084402a88110ffe0fe426784c7078a4a2438b852505d100f601e9008805b46644cd40038006027c6d84003809600b46bd80031c0649dc0fc8606805b000c70183190366011c5f68165040a012c0c088ff25de46648888df7247e012419494c5177e006c6ed8df100d6107c21f8447015a3a24016820f1bf6381c22f824703b901e690d83450036492a001c04b0a9606cc0238e050006315c47f8139031a37dc02292e300f1000e702854b0006011c5f681f91af64bbc0c0916f1bee3514022823b1c021f3c29285271bfa082c08490de8477486c1a2801b088a401c39c420b97da45bc6a29199196e000c02385a5085e1f3c4ba85250a4e166c2cc8dfd0e06125434284b7207e20845e5845f155d07e6702804721f63a840898d0b031637dc022807980f20fc20ddc2430aed05de21d8be70bce29b209ccc571b62181c47f818d24ca37da08ac00f19b5040e2598274816b003c2bb409f8396011e0238e0480f71f141b08560808f011c2d68e02808f011c6a280430a9605da023ce05008e16bc70040478916011c03d8e05056a0262023c07b1b62038409f80030b46342c02386070a5e0702023c0470916380a023cd0b00f636c407080031c0a2fb42a5842f2332026465b80471bfa403c2ea407b8b623812025c003129900861d5896e800706cc5f680211aae38b4001919911d2181a001ce05036600847168bed022a00846a281b31aae38b44748d0b01fa33348278df7020604e49818e01016a022c234819b00760c645f58be90096381c35581bb1e921e1478994270f221e8400180b7099e1a343488c33013e01ec1da8849212239f45b1404b804235140d98d571c5a23a468580fd199a413c6fb8103260638040fc820b1c0650dc025830d0b96376a105c1630b5a1cbc98741f9820606cc0108e2d1aae35149818e01011611a418c80fd22be1e743e181c50b46169470181630e5e483c9ea8dfd0f4a37ea0ddc20b0676379a081c021036638b409c81031be206cc0108d571c5a04e46a293031c0202d40458469008200ec66683190b4a0dcc7018c5724ee413c68587ef1bee2a5c3d0879306b63c4c6ed8209042e47d470385cb048e48ac6fd413997da00a408ad19918ad040e0108d45036638b46ab808b08d20c640e287c1101a37c49818e01016a00ec8388ddb0f8a01046668bed1e923dc410182091c0e075c15b8d2d0b9208045f38495069a17646fe916108120f8c01340b5885e108c2148e031bfa37ec25e8533086900860d98103004245bc67290fb0c0d008610280211c0602d42a18dfd084a00fc18c81151af645bc68581390b4a38049818cb7034a37e419e904f1be237dc18481f9005634ac2aa836a8273008470180b50a4a150c6fe916f1a1600ac1028425007e010c18c81b302720d2442081bb1e21081607080d901a6380462b90d9196d04e605a853d02062fb409c8df10412085c1298e070b9204d475241bb8132381209cc0b50a7a2fb40aa892506820ce43798de70416381c3959278822b008405a85431bfa151429e852517da067c6fc833d03f2045468585671ced04560ce8cb71c06109401f8bed022a381409c81bb0b4a08146d241399c06109470280ff022a0c645f6924702720816a1b80c71c0107e61a5820882730384015842529d5031e25985af087a09d205ac10317da04e403780b51c02031c25982750b5e3812063c0211c0602d470080c7067e040c09c81551be2342c0158319009232dc069819d034a35ec6fc834b04124934184904f1bed031e21584251bf637f41f3914e816b0cfc081813902aa008470183190b4a10bc05a801f004a031c0248cb7033a06946bd8df90696082487d8342818f380c21785a501c205546f8833f1a1600ac033831917da490c06280c70d12125425e8dfd007e07e41598ba5040a085c12985c51c0d08160708d0b0056135c7a4845f24fa181a0fccdfd007e07341468e03085e) (ReplayFast.packedGroup 6 0x384470e8e1308ee12ac22486a1122a13fa068c1010076066c070828a80ab050c2938e111c3a109c014803b03a637dc1fd835110061ffc406840b08b617642ed85f7092a37ac02a923301a232fa0e9c4270052036c10a8783100a0fea041d0f7048e020c5fe8de904ca09dc6ef84a9203e140c14682db05563874a828deb1c26074c0f187c903ed0f9e70482170b9638721f2c3411bd50ede212842b1c260f9c708433199064542166c3e508420fda159c03f084a094a05ac2b30b7a058405a42b3888616f468842998b6a3442149c5b1130900d6113843d01ee00d2138c44322b5081e90f82ec83eb1a6c20992cd096611f40fa41b5804648f20c4c6e9031105ae5b783d707aa2a048718af0823720dc23481b5051a27c44c2811b0b2e09c45ad820702ea05ac46c931b05662ccc2f58af1109a3cac235416b8dd2436c2cb828d13e205ac6b08e8d191a02e4599416b93e24a2c59983191cf218fc0b54207836a046c2cb827116b61d0414689f1219e2364173820717aa2ccc5b48a51089e121c2f542078dd2436c2cb870d1ffe0a4c44182070a7a3642149d04f1e5d09c64f882711309046e4f88985023609c60b48b5a82372db42cb8b6913e219040da8985168635dc578858916b62ccc46f8031074a0edc19884c310be4644563865f02364d2c9b341b590f22a020b5c3a507621d7c5b6409b81360df4054d09d095d026e28582931376026c334868f14f5026e2858293137608bc04d844d015205ac490891d150a0b2c166867505320e1413887f9210a27d440a81b508ce50cc26d4293889a05ac2bf80a914aa0a4c520450ba572262226bc89511461abc760447992fa11e44bf8643131a39b44c144799cfa135c23c898a89af11e4500845f0d1609d427f84d7006638d4788897e89af261431882e91c6912468e7897e88f31ba432a875d08f20aa44c244798b460fc622f858686ab09cc819883126d619f404441bb82c216d40dd41b38de623ec0d9431987a2113c0b68eb70d7a1ac435b86bf27090206440808110fd0b3e8889207006d035e3a0844f01ad0a7e28790c081cb065c8f080e5168d065e0728b4712fe065c14ec00504eb0aa479441978bd217fc374827516821d140cb805b22162c7414e897f053e212c4528b451df20f3c75f870905f610b41ae429f89f23f1c2888a0a853b1c241f84197832e3dd42c390cf03f109d60cb8b4c836f4dd49a64197a8f603960cb83bf272a065c07283bf05524b72072c1970cba0efc3b180e50b0d065e0cb81b7077a0c620dbc97f032e1a2c0db8f8f0a4506de37781b7203a00120dbc6550dde065c34581b721de148a0cbcb4d08aa2d040cb868b12fe1954377874505f609d416783551692292c4f58a7b0e261bdc3228169045a0f5c36c829d0d2e142c0f985f3053e499c5974355859e2d2452589eb14f62d1437b864507ae256a13ac2fb21c60f6416391bf0ba201b4431923b06a640541aa4197832e1a2c8718522832f19543748455032e2d0c97281b6832f2d045a68275163a115433285a30caa1ba43a285291096229400987691e3a0f3c37a9161237e452c0b9888900b202140458e570726065c26b849108f2167226bc74508ee14ec2ce8fd31a76135c54c452996820594374857b0a16472a1d3c84911463b7c2bd42758cca11341d382748a470b9c00182cf859e292a290c4531a75146615493ce89f305a441f44cd899e2c3a244c4cd00de1222247c16920d90cee26786f885b327a44288e7f13d5060622f818081cb117c072859c83030394188859c81cb03940c0831105b22dba177c3e121850b664c789fb062206e40e5874522ea4c6c16c90cf00090b661f08cd11b8509ae41b82ef0be1060624780e506221d148ba865d03021ba41f084fb067609ac4b3894d214e0b641d2875e86771c24497426b83961c243748745088205d40be418186220602121c73f131625bc4b5898312fe1bdc36f84f883034c6c3a291750cba072c1f084fb106e370c0ba82431b123a6c1358e0f03024512135c1751b1209ac04a91448487072c6e181751b12090c0dc91448487090c4a642d9913e394c4b7887112d5039698d80e50dde1d94154858681cb25ec377833b0cba1d14072919905b20f844f38521229a3a4c62981550a3114868cc806701da482c384851902f345840bc45199246314a16cc68926be0b6490a852081cb0cec66b80e50d1205d428c8c388a431a2454f451982be3a4c9a680e7242a40ba072c3e109f605d4072433b8a321ba419d85a30cba3f9228cc33b263625ec2d1800486772c8c19d8abd05523daa19dcb2d0cca0cec8678b1d12f62c845948a1513cd0cee19d897b07522b9a19dcb2d0cca0cec32e897b15ce2ca42dc89e70b9e2c7a19dc6650dee25ec57382f11956279a005c33b0015142602e82d6842308446d244fb99a23d744fd41d785f647241ac81d706590206407808089e71c542b3413b8a1e168c37b8f1128de1b7c81488b70276241c485852888c7193c9f343a7889a133c23142f98e1a0e9c17c44e7974e081212ac2551319135e1eb8a1087e3065c87143198e1e24e41ed90e707e2435200ac015063108d600a8234855300541544139802a04e201bc015006d049e00a81268237005408d4099802a02620ccc0150331133600a8958851f005414744c9802a424a244c0150911)) (q (ReplayFast.packedGroup 6 0x386c73e8588807f108c05e40398106162437986e9000900be6c180091a1e2ff401c8c288013002401794e91c2900be01780090002353c01f8d83008e033c07980e701da000c65f8c5d034e01ec70b8143085e021424a84971c2610d470880790f521eb447a87992402495c165923080f300fc6c180470012039c65f807b1c2e00046a7814300f1021600091231a9d01ee004804700d600bc14c40798202069c09740479c364944004403fa0920022017c00917fa3d3408484f3240d00260008d4f1b7a00240178d83008e168c01f9248808f00bc6c18009008e385c6de80011a9e2ff470d89851f7a01e462e807b0a4a149c1358e13261612ac21b8705082a48bc39a80230de604a203dc8d30f5223d41f888dc805f027c02380991c3500260238e171b7a00046a7803b00f604148ff92191c12031c2d181990b7e322c981807d010a0cac23d81711c22103c017842b11d6002400140c780f6027e8ff86f31c36020e4de858880f7011c5fe8d831336386c04c807b00f3536ca6a931b00f101ee6de8e1b013200046a7819b1f7a27c2023cdbd0002353c01d8bfd02ba011c095812524ee22c470d83050046006c4cd85351ad616b404f832724360ba470e84311c221c5c39381d9005e48e47044047808e36f401f85a30002353c93b92491b05011e4c28e1b1b7a07640ae80011a9e04fc5fe9277013e360c70980830ade1ecc1748271083e111c7088e151c3a00bc0238ddf00f6382410b80d081072ff429a88b080f71c9c191403f81c200fc70a404da12e39da01fc0df01b2034c01f8df718ba32fc2708082807f2ff406f80d901a637dc62e8cbf24fa407c2378481054d00f68748d8280730d148744001800200d69558e1a801b054c8cb40019b7a061401a8001291a01346c140018072000401e8e1b1f7a168c01a818517fa00fc86492fb2606317447e85990b3600341a584b11ec621e4872869f01f500fe01a833f1b7a00042d1803d1f7a385c70d81d3030a2ff46c1819d197e43640fa8c5d1166031a01ec0010b4600d46de81d9030a2ff40ab92631b0600f4a5d81211a1e493c9228e13003600fc03d8e09129a067c2b28e0f1bbe0d2c1a389430b92082470e842719761c5ca26407ba4c6360c0c28dbd009b01ec4a6403d9b7a498c6c18cbf033a00e60c2894c800300d46de818501d2384c000948d067a360c70780f1024232fc01c81451a1e39dc1b883688073241414d83e4800303a470980351b7a07640c28e090296043470b8039031e12f491a878f22820cfc70893d91c2a317401e804d0001063e0748e13021a385c01c8dbd006a07640c28049067e00f2086cdbd1c12052c0748e13006a07640c292631b0604340e087c10f2a048465f912b092a49fc0119194824310e491e8023249d04369318d83087200d46de819d249e06d465f40e9830a36f45fe803f01e2055c9318d830242343c015818f1c1203a40ce819f249e491465f8e0f003604341a786d91286000c1298365084e3e342e48e1c81d3063c70480f124c6360c0908d0f1b7a05140158157007e07640c292a103823e343e087c50f2a18dc9298e1d1c2a111c112842324ba015c6508cbf01d237da0c7c0f124c6360c0908d0f1b7a0514015803503b2061403d81c10f8e4a6470e8c4907c9048601a833e81e306140fb407b833e069201ecd0f1c2e00f49ec807b00ff382410781f080f7385c687802b1b7a05347a4403d9b7a00ac0a68f491c1236f40a681c500f6048201acdbd03b2061429285370a861514709818f006a01fc62e80f1007907c61f38dde81e3385c212803f1b7a05345fe85a31f7a386c06381f501e232fc22f8477258638449ec879110020b32063cdbd1c2e386c7de8e091a1e05345fe8003001a084c53a80c726061e849ec91511b0503c67048d0f0056385c35080f71c3a1c6c10b878921a6213c9ec900b0d1617e203fc0351c12063c687802b0a6e385c2a18e13084a00fc6de814d0a8a14940ec8185007a168c7de90d91c3632fc23f92fb1b0603fc0ce8ca11bee1a8470e871b25fe4abc3cb93d92256125472a403d9c361c4404c8836806b00d45fe89250a6e386c04c825e806b2ff449286f3007a063c29b8e170a86384c212803f1b7a05340ec81851f7a436470d8cbf08fe4bec6c1807f006a000c22b81a4806b055407884991c3a343c01a855d27b208446ef403d98ba14dc0c282151f7a00f40f881a5867a383a01ec155031e343c01585371c2e150c70984251b7a05340ec8185067a4c0c7078341197e37ac0d2807724be115c3cb8df7007a0fe470e4215830a14dc0fbce1b013226120f8cdbd1baa360a0ecc0e101b2034c70a8c5d21b232fa0c7c53d17fa13cc73b4185a2de0614337818e837f45bc0c240bb8e2e02761828004807310bc1db914f1c29003665f80491b7a38240a5800317f62ff45fc809700ee115c707809d033a0cac6c1810b249e385c05d8deb0e52091c125834f001a384c964854300da054401c806f07d64a9c20c92c503b217842e2863c807300941f6856703e10036394825104920a5401482130296037c21282b312020b5401c8eb50aa60034a0a849b06d502ee6de8003029601dc22b834b1c1d027603b80970006084c0a580df037e02ec3e187c5052a23d43f68deb013a091c12592a523e9078e73e858e83a710ac2198425076e) (ReplayFast.packedGroup 6 0x25343868f69079e034496a899f0bd227341e089c481b727bc4fc80c713d613448508597111a4f344f440c7811a27d405f89f113d627ec06d812b13f227bc28790270c2640e437e889f13ee27cc3fe8faf018d04ae4fd89f108be27bc28789f513b2253406c82e30af6031c42588a51e3a27cc2ff8eb3027627da06dc0bf0b35023604689fb0cca036c4f789ed13f6036436140db811a02fc4f589ef13f619944ec89f10a1e04ac4fc894d01b239741d3857b079e031c430884b030222944e28f1d0c8a036a095c6650c82135c3e8902710c20f3c06386fd01b704e44f9408d817e27ac06d808d13f251644468f0513de143c7b680e6811b27ac05f80db13de27c404689f7024b473c073c59713d102364f580bf01b603644a689ef0e1a27643748b8b0b2e18641d289e905b227340468667089e212498d93dd1389036e4f889ed01b6039c4f7894d13b2076c423880b11764c6c4e640e781b627c44f6854d015e27644e2894d03960eb406c81751b2a35fc2cc8759008a0f0c3d3910909ca137c15d40db93da27e4a2c888d1e0a27bc067c0d920d902fe4f5831113f21b8c06789fb01b627a41548593017e27bc4f683f31f16211c426884b10161ee444b80e713b232b44e2812513ea1d5c4a6412580b619e443b944913ee025c1399025129a134406c817517c20652073c0cf13f6039c07ad1d713e9039e06d89e9062227e44f58cf913dd036e067859513f5033e4f5831113f21b8c4f7902b13da033c777946f13ea016c4fb40cf8b2227a205fc9eb0dc616542c989ef13d227b456a8f8b1092211c42e880b0a3a152c37881250be617f42ee89f2811f08fc04782b905850286014807784ea072a014c12b038e4d640048403038a4d340e5802905523832014c0db0006039c02480f5019e072c0e981d9055201dc014821312da0f347f882471c4a0a5c16980a10fc21e5405f82131a3e38dc0a384c50fcd07661548cd483a7000c0248c671822309c0a3802b0426072c15485b512da31a41e68ff1085e091c63082970fcd06d60e582a91e52072c2c982a926b2002420181c5025606d42568174836b42cc0da41c580f64d6400484030256036a0dac3c7159e060a06dc1cb055219b203dc1cb00120dec0e380f50e124d64201943100f605d441391bf01b60aa40da81c1891a06920dac2a920821c241ff8f2922ee1bac1e69161098d036e007872d01b5069e1ff81a5a19a4f8c58e407b80124d64201807a833b46dc001407ba86201ea0cdcc5f0635066655a8aab151e2a947ef8ab681b705d486a91c88143036c14b87e30141063e3848710830b02642df4171808616620b3c22f075e05b47418c75070e212c35a8897195905760b690ed02973a0c4468f0518e905061fa8012827b11d400040438ca2010a099c5e91eea161c5d181f9078504be387886e824b1c0c4a3412196c2525c598411f8ca63e0c0e485a0823b0b9c2858002821b305c71484211c5d032e065867b1121042607484c118a9040e9bd894c81fb1bcc24440fba216118a078c77516a503ae15084ae81d32a5465140d992ba4512068c59303b9031e3b384fa817b1b4c11a409f876211c2046c6210afd0226154858880ff1d1445e40798452122c17640638c76018a03ac7050e6d01a63a082a280ab2e8c49940539a3e0c247064047a066022201eca27082e059c58b401585ee00541bb83b4807300e401e91990e92257201ec03917b6466201cc66d145232e201ac707001e1cd2017c6cf0649002603494c88003000401a81d91b7900060238001007200d47de4001805e00e42d180011a9e0024687803d00a60cac00b922480a74ab401c403d808e00249ec8e1b08ee078a017c0390b46011c0178e13007a072c7de403d808e385c0008d4f0b4600245fe84b32282040c62e843d088a4f6402a402f8072168c02380091a1e00046a784bd005e00f40298dbd1f7a4c0c07584370a02386c6c1847703364f6436a4053807212f42d18bfd01ce4ac448d93f3248631748818d83011a014c21b810280a72ff470a8e1b00a60cd431e84832525014e02380011a9e0024687813d1c224f642308330807b00bc25e85a3008e385c0008d4f0012343c07e813d0a4a153491a8e11023a1e843c98809007a38547de92b127e6317403a928c807b03ac21b92b30a020f8c22f8290805f011c017803d1f7900e60238e17001200046a78bfd017a014c2938e13007201e401ec0091a1e4ac448d803c805f002400b93030b6e10dc0174039817a00e400480010656171c0cc89f0807300e405e407ba55625b2029c0bd008e385c0008d4f0012343c07e813d00a601fc04f8203018e156c901883d0f3a047c182807b0656057c29c407b80122ff403d919901ce3a1c4b640c7817a014c0238e170002353c0048d0f01fa386c063855f05523c42063c001007201ec19540399c3616c401c409f817a014c0238e170002353c0048d0f027a00ac01d83491082027c788407f817a014c0008d4f0012343c07e802b1c1205040238e170002353c0048d0f027a01fc9ec855b0c5220ea029c0471c2e00046a780091a1e03f409e8053085e10ac2198e151c22387400b84c91c1204cc3d787a90fe21e742e58f8d0926155c1b340bd9c360a4c02381f6813f0aa470d40858552171a023c0470b5a386a03dc00917fa01e68cc849e808f)))) (q (q (q (ReplayFast.packedGroup 6 0x6e4671811901922584232859714f62bac59781970fe9032605d830512ba05d404e87030e8a1ba422090db00aa07e40dc8ce302322d041e780bb060a25740ba809d0e061d14374844121b601540fc81b919c604640ff859715d62cbc0cb82f107063ccc06441ff879e02ec182895d02ea027438187450dd2110486d805503f206e4671811915d60ea41788f45167d07e605d809d060a09d4578811b16a22d6c49382f112c20f3c4f2415184ea04f204ec27500d202744c540bba3ae09d402a806901762ddc4c48b6916be433c52a83b30146039205dc27500d202ec5b5811b062902ee13a8069060a02ec09ec005131502ee7c790cf017604f48e68597062904f68678f8f040902ee13a81cb00aa01a426580bb16c24e848678f8f05ce29fca5380b91b564b3464d40bb8996015405d870d027a21bc072905f1fae3e2a09ec44f09962acc02a40bb892a09d42cc408f84ea07fa034c71704ea20dc03480bb011e04f42cb8983092225f209ec0bb130201a438b83050e1e023c37083390cb6260c37d85530e8a0b7c421888712fa1c7434284530be617d431e86ef130e25fc2f7813d046e0362047c08f0176260a047c0bb131202ec4bf808f00d20544848884d1e56475c43c896f04ba259a0a8d1d701b1023e05d894c804f023c01340bb84ea02ea034c717060a09d4002898f0e2e0c1413a800500d21c5c182824280d31c5c1828275000a260c13a80e50dee1b8469a8f1100d20c1c0a8861d04f907de13a898483eb4f8c4bf41f1878612d40004197832e2b041d48aea83df1c2494041e388f225ea0f0c09b15e9076e28284f882573dd42f4864f0b46072c0ba86e91f3e161c095800f0b721e9c1ba83fc83b301540dc8b5a83af3ffc01c41d382d23fe483641c5a61606120d0c47b21f90676a6f835c83374d64004860c827312bc09c40658ea21d4c35986b50c2e01941c340f181e2000a036d0c900da222a0cac2f521e5061e8df84c6810f4a548828657010d058e0b1872f240905fe29884f282f71a2c983417186b6534ca0a41518dc21bdc39f850f28822eac35e86bf03dd04f6836936d108d040e4ef80b915fd00de5458ef91506517486b876d10ae2a1454386ff14f21dc453e400b801604f401b8103184247843a48185106e52940cd858a828b337c0d08c76827b00dc17a800b18420e8435586f30e9249dc1978dc92531040e005803705ea1aac3a490970e461cbc2064037827a0bd40058037074218d45cc4037820604f40a291e100161bcc93b8037243244242cd414585ea1bcc3a487070db20f141e9817a827b040c17a81470de604f493b83a1123e10447d3413d801604f4a528185106d04f6005818523c21622081d1d705ea0ccc197813d073a4d9c1d08145047a0c74439833d020504f617a8333028e002c379813d206a3a9c99782e50c6a01ac5cc91c1043210449a081850b3504f68f0800b0e920e6409e8185212e0e2c2ce92f10b1904f609e87490de649ca09ec2f5065e1bcc3a490d5066d002e00591d700df166c27585a080af129c22e400b85ea1bcc17c800b09de13f42ce400b85ea002c3a487150446102402b84e90b39002e379841100ce01bc17a86f30e923a9c1d08e4d02a205c409e87150016075c10c91e9122905c617a806f00ce05c40a8cea7067a05443634171827a316a0a3c2270e990516110911a827b0db41b78056827746649bd413987920002092c3c7027903e615e80f912cd00b6016937a81ff141c10540f5a2de4c4a073cf2f0009036e5b28b6f00aa2b441d280a3169901860309332818f0bec0ba405580aa27ba040c7092721015604089f900aa279c4f5945300aa279c72789ea811b057c0e24081810209d44f840818b46015403fc5871e51015604080bf13d60234063805501ce27ac05f8081011a031c02a89ef1f16212c44b807f13f2516407a407f93d627bc7c588470fd6202c040808d018e1ba45c5894d08aa0e9401a89cd06be1b9c08c829f09da0c4a02ac9ef0b3a27ec287805513f2409c37e89f31d661a043b88ef513ea0b9c0ce405593f61ba402a86fd13e6104403f40558cb6148402a89f5139225344fd90291d821f5c435889f1dd615ec2bc81650c4a185488a89c5236e2a742f993a303c2095c0c38258818f02344f589ef0a1e02fc4f8808113ee05fc36f80c713f640e437b902913f220a443f851d281e3c2a063c9f713e2049407a408d93d627bc05f89f1010227b404689f5018e27dc42189e9217a166a063c9f50b3635244f4845313e227bc4f6854d0a1e0df434281c3138a191406389f90dc651642a88613267a224c446885310163c142d3851f0fa6391426a814501fe11443d840c78e92196c5c58961071a18f2046c9eb017e27b44f78081011a1664328852100aa27e4371902b23ae27ea046c0bf13d602044fb808d13d2166c33d90b6811b27b437d89f113de15347c5888f108e212c4f988a5292e27ec38591ac810327ac05f89d9011a031c06d808113f21b8c4f689f50e8e19444f889ef0c2620cc42988811cd6130c786905d0b3217cc10d8ef1080227dc73991e30e0227ca040c9f113da15344fa874708be231c461812b13ee1b7c37d870f02e246b44f78599108e215424a81db0b4e16a40408a6e82571d1c2ff817081b702344fa80c713b227ac06d89ef0b2e27a47c5884d1e56) (ReplayFast.packedGroup 6 0x1fc0098275008e010c6424047808e004c0ba8031003a09d40028f8f05ce01a41d2838f12c2046c0728003029e2e9c051914680d3011c9948174808f004c13a80050dd21d142cd870722c243e40b9859d02ea010c0e581ef01ce0e3c1c98035001e14ec74a89250caa02442588c0918e2201a021c275039607bc00e8043096a0f0c0ba80d91ac5010e13a81810086166c1ed89608087060400e8bdd04ea072c0f780430786003c0728655287a161c2429434808702ec0c040258dd200c400e87451c7e4d7407780790cb63f541aa87390b720092018c0310e2e01a2018c01304ea010c32780310de601143af40438e8a004c00e806b008619e402390db00621c0c07e85e901c61bcc3278f9120c230e2035c0310bd209d40354043806209d4021859c80d7012c84b40438086019c03580130bd20ef40ba82750396193c3a2867b1f2a0b7405583e109f60252021c5ff0bd23dd4379864f04ea1d141018f77057600d4021858680d309d40ee8012806300c4566801d04ea17a41e191d70266167202ec8790365004e009801d12c9004e4bf805d014a196c374875f002600c44c0830f12d50176009898100ba262c052865b129a01a44b5801d23be03ac04e823a80bb262c4c18f8b10962294a4b898f04ea26147c5884d1e5621248e7898927f6475c1e780d900b902964c180a5006204aa052c1f7014a25ec4c786d71135029613a8985002609d40a0887901e2029407d865527cd03ee00e81cc81e303c400e80fb07d103c613a811510f2007417380f08283004c4c0897b02a205040ad864b067626220adc2751e2201a40ad4141828217043258b7715ee198c1178ec300a90546387897b089a143c2bc884902d605045bb8b730cfe1804a334141828205420b5c27500d23c44266898902b705042cb93b7157d050613a8462825709d48fc896a81a324ac99f40cf8996128424e8171258d004e13a898300260f3c4c28525019e3cc44c3870101a2262c2a9888f118a25f2068c03112d60f3c7c88989015e425a067c03112d6004c1e787210f95031e49281a88027004c4c14025803a09d40ff4013804a00c44b580c705e6004c067896f077a2c1c1ce40cf804a031c009837d019d004e13a89851096004c9fd898e818f0094063801d12ca00c44b5822f045a25bc1798967077a4012063c275006225ac0128985018e1fec4438013131e03441d283bd12de390c4a640d18e1e09d4018896b0de607e449d897f13160d7c37d8b70818f09d4018896b130a009406383a512fe0fd437a86fb12760dc44c540c7806225ac012801d018e25bc45f83bd0a16350a063c84b06fa25fc06c9090804b25fc13a8985004a1bfc0a08982804b260c012898f07b60362012c025131e14442bd884d1e56212402ec01d006225bc4b589650de608bc1c283a507be07444a68967131219a4322815b1faa25ea012c3db131d0076012801d04ea166a012c275003a1664012805d219e4c6c0ba87450dd21d8438184411b5e1a1413a801d0b0e41745e590db1871017613a805d2636001202ec98b00d24c6c4b5401da63607c400e80c7003a1b2c85c931b003a1b2c36881df04ea072c61c801d26361b2c36881df00ba19743ae83bf01b2165c13a811b0396034463f87a7001e0012068c275023604ac068405d877e09d402e82730b3a01746948275039605ac44e84fb02f9017613a81cb040605ac466805d09f5077e3a2939082d70f8402ec2d705fa0bfc02e401da63609d401280052636007413a8025219e1c343a286e9272236bc0e587610b0e05d461c8279090a411a012d31b03e1007698d801d0a2a05ac01281f082d71d141054025a6360a7200ed31b003a082401281df04ea161c0f781cb02d637020efc025003a08241f0823304ea161c32e876304060b5c344850903be07ec13684b90581009600e820926360092105c6e90e0e1b62104c237071100963a2820322ea0092101c2750b3900960f78275039613ec06c82ee803b19740ba83bf1f610056012801d002907fe73a84ba83f31c0c86241f1806225aa0f7c275006244c20e6c2e7228e000a0cbc15703dd0606018827509c505ae018805515a20f5455c413d86fa1d2c62783ab0569036e0b68bf3111a3b7435986b5212a15ea064cc711ffe46d2052c247060a07c2018c069060a09d4018813c810326042a6897e80ff1ba43a280808063032473e83a504ea01fc0e58055006205d406c8ae104ea01545788b5b02d60bc40528b4281933ca473e865504ea01fc02a86e90062032406d8b5b02d2166c2ce8707001e1cc407285870bfa42442908b6710962a0437e940c81b701fc02a8031037209d418281cb0dd21d142cd870727224f7c07240c99cfa09d4182803101b502ee13a8f2e80ff09d403f8275017625f401883050266196c0188305131206040f88521023902ee4c180bb089e09d4018898f0ce212544c28849109620744528fcd130203244c385ff1312078c265849d030210040e6811c81931c1c018898f0dfa3b044c485e9001e3eb205dcf8b12fd00c606489830176036401887fb109641b42f58981013b165c4be4031813a032405d80d900620f3c4b782f1070209141c1403184ea01544c189850e0625842328f910b2e259c4c4897d12fe132c01840c9813a1c0c3a283050dd202ec22090db04ea257402a817503f2)) (q (ReplayFast.packedGroup 6 0x16545c8403f80a63cc42c98595013a1c3c15480a3019602ec01f899c817702e405d80bf137d032e4b3803f82d2075c60c8d9929be00fa05dc0b9017626b405fc1d719a902ee05c8701080a1fcc29681f3025a3b62051c2a900a63cc42c98595139628c45038a1b129a075c7128cd5053604da04ec0531e62164c2ca8747013a028c4e58a31140e286c4ef8675089e03fc20289d30176206442d84a3093a25442618373083a1c3c2b340bb9dd650b2051c59500a6028c5498aff07a202ae1548e248147014c54285950b263cc402986750172040c1e8816d198a3ffc6c4409d819602ec05f80ab013a028c22783cb1fae46920a4cb15144a2a9c5c883d10172330a09bcf532859040e5348af302062bfc7408b0c81ff0eac37282f102dd014e029805480db0e4c1ae40538b2602bc2ca8053026e03fc63881750b2652343878f3100da3d8a09bc593015e0264387859500a61d1c0ba80c31b0e054c3798097036a022400040998e1e3cc42c98ebf05f60674859405380a6440c04c40dd9bae0afc71240d18dd6034206ac15b1ffe0e8a01fc03f01fd02d603580ad827e0002037d10b00de061200dc023003604dc06e402b8cda4c4c07680ad003e49f40248c29220a09e412393830006347c66a8de5005603541068171016a05e471d81490f121f340f24179a62630a4336910504f203b4056801f04fe47bc0bc84470ba505e698981bb185102d620f83ff1c5610ac21480b482e30c14185808d1c1902d671b80b51c7505ae8b7866c82c70484102415b847a40da003c00703310496003812482a3001c12a414f800e11d2010c0070041050e0038f3c8283001c1a1413f800e101a09cc007188d04ce00392ba8257001c9d64127800e0e7a090c0071f89046e00383c8822b001c5954107800e2a22080c00714cd03f600389c281f7001c4dc40f1800e26c2075c0071351039e003898c81cb001c4d040e3800e2652069c0070b1103360038b748197001c51b40c7800e2ada060c00716ad02fe0038bb68177001c5ca40ab800e2ac2053c007170102960038b788147001c58c409d800e2f0a04dc0071719025e00383c680e713dc2788072812b33c40bc8ca28123001c2c74089800e11d4203910f12dd01fe0038088804f166c0f386530de61d1c38789390cf2024404a826d063e099c03f8eb107de009a04ac70f00ba02449cd86790e8e194c37981cb1326029c4a6893b05d209ac06340918e8e19e41ef8653012209a418e8a910391024649c83df0e8e19e403f81cb011e07ac02e8653014e253404892a706de02541c882d0812b001c86a809504c241742254095800e177c147844a8123001c379870f12720f7c3a3867900fe072c02e80a704d6253486a82e9011e194c192808900ce032c0e7408f867a0cfc953407f83ce0ca413381cb065a001c13c858912d24d0c612801b129a22b413d80cc80bb01742cd4079800e2df203bd16f115901ae00383cc8053329c035817500520304170818b031a31dc7508c0e805345bc014406b994e22b464b916f1615014e7ec91030b7d00c601c88ac805319bc1564025800e164c2c881270b46009402a8031007e16dc2da802900a619bc0354053800e00a4000803f25b605d482081650a4a357471d8c1919aa38dc0d68399085e01ac7509297299a014c68f86c700ee42449f1884b08e62294330876f14c101de0a1855b1e9e124a035d04912d900a60038175007e01ac1628153005101ae82792db183100fe01f8001209e01ac63793cf11d231c2035d1410cde31c201fc3a5007d01a60038b628063001c0188b62807f173475085c68063001c0128593024e01a4018803f15bd00c603480310b22048444f877b20ca2b12034c031004a05d42c9859116ca2d84598894b07723ff4527403f83fa2d02018c00700aa00940ba85930b22049c885856316821b8c2a4888d1c8200c484b91ff27b62b7a018cf1d1662215c2368192804b001c0188025024e00e466a8d5d007e001c2928031024e00946ae8d99020200e466a85a31bae034c8fd813f253d00fe6cc8101180614942d185b70b6a38dc71d842f0512480c3d6803f1c62150402393e3017e4a4a023c007059e010e7a686f3020d00c60038025024e00be01c88b8804b001c09380f502a645bc745866c803b001c09c4013a3364d3a003c013000e010c13a91f88027010c00383bd0de63f52003c07702ea001c00e80430de6004c3af8fd50c5e266a00ec2750026011400e80070026009461c401d800e09d4009804500860de400e80311c7e010c3798745005d001e001804700d6004c0188275055e2da400390851add001e018827516d2004c5af8af5003a29541d6822f123a2484157921129aa001c54281e100d20b2c2428b47094a35c464c8d931b1606f414b8429141e1362003c4a500260074018827514aa0eb448e892116d20a346b88d930f4e00040de8045000e1c5c0078d9b02c61f946be406b802625740238013003a484413a806b00f207646b8407984ea0154009801d0e8a01e452883ad011e046c41b80af26f61c0c0c4407995c2004a035c27500aa025c0098af115de4a2c59a8d6f15ce12145758d6721223f9c426851b032101a6018801d174e026c8fe404784ea0074009804700aa06e452880d90086004c61c899b06520932023c0d91ae1010e0098275000a) (ReplayFast.packedGroup 6 0x6c7fe9379001202840a98ebf145901667fe80550036001c02c83d70156001202cc2fb000e0a3406a801b009a01547fe805900be0204a60802516dd020659e80b91951017e38a9379014204d41ab4059809a029c7fe804d05f608dc1d1801b000e0a3406a8b7f16b2015459e80b90df62b4439e91ff169a0464832854f0a1a2f240584007800e0164083800700b2006c02a84dd14fd016602a801b00b213747fe88e3058e08dc72b83a5008a23c48ec813d02050166163801b009a1d240348055036645d4066811503b63c72003c2371cae006c0228025009a06cc5b282fb074605941d280551ffa1d24003805922ea029c47186411a6e074c58f4059818e2ad45528089013d001e11b8e5700360114012804d03661d2409e81370206001a00dc05903162614154804d05f608dc1d18ffd011650c49bc85b50b6e4d64004819d0cbe4d2c0b9801b0102017c2d0419d904e4a5c0d3408b8552037402a40598316261417d8237074601347fe808b255206742d092db00b106760c5898505f608dc1d190f90216041404592a90e924664154882700aa2e9432f81a30b6a4d640d3413d85f608dc1d190f905521d2406d813d174a18cc06d8749233208dc7dd8869033a0a142e5815e827b08dc3a4818d027a03520c5c04d0b46072c17d82370746395c02a87490b3616740c5818d006606d408590f900fe03720dac05500fe14fc638418b80aa024c25c810b18e1038682f81af26aa03842118f48828b34740da8c2f031605120dacdf71b461a4c1ee416182a6028204bc1610141008604b8021000106ce2ce80250b41052e0a59002803300a438380188347375c6ae81a31c490196320835b10da1dec01a94591681009e032802680af1a2c02b406f80de009a051c68b0145010634580408033006401341638d16058a0d6c68b26c5068634581a083571a2c273419b8d16066a005c00b004d01860308026823f047c01341a98d16081a0ced449004d0476345811c83331a2c1a6405b80b6009a0cbd10b004d0546345815080c7018c013419398fa009a0c8cc21004d0636175802683134ccc01341818d1641aa0bec68b268905e6158802682e32f44013416f8d1623da0b4d48f004d059e72c802682bf50a4013415b8876009a0a7c92d004d05263458e4a827b4c8c0134137a5e2009a098c68b21c904be345917a825b1dc401341218d160482092cfab004d044e7c1802682073ce401341018cf6009a07fc679004d036e329802681af193401340cb89ea009a064c4eb004d031627e802681871a8c01340bf8d56009a044c6e10dba040201bc107128200da026c3db265200fc044804d008a04ba05ece6d14f502de26580a5806a3c0204fc64103a5022604483db0099022685e828d09a60f6c859932903963ffc022894d01a6037200dc715003501ee0af807a81070f5c15b4027968e0154052802715ea2d7c0b690911096225c9fb8988804f02944c480270106295481d8b5e810702241dd8240804f009c84285a3039626245658119016e020a044c0a516be022459b8f8b20f2212c52a88971ffa2b2c832898881132d7c0528613113e429c5bd9045164e070c52a903b1311009e044802716f60294a308b5e804f2d7c5b484d300aa02245b4803f079e0294013848f1096225c57a86e30762027a044c08916a5027e844891281132da40128988810734048ff8e770061020608581130d9a0d4c2e191ae80af506402b806d89623b22026c04d0e0600fc9fe404d80aa01b4026870308ca1de434280c9220605d4061404d80da05d43a3803f01a614dc02680770102072c0008cf1011102063a38077012e01b6036853d0dd6444a036c70308ca3cc475f808100da42ca040c7030ef218d472b40778de601da02cc71500b2061203bc709234e425c0bf842c80cb06dc005405f8e9239348ba806a80bb32443c38c808097012c08d40598a6e04c2025d03f00d500e628a8059017900d6775877b0f563db2014c0271301007e17994e5254e539409c401381a600a40e5805d05ea1d243798013003e372401a859d0966529201ad0e1259a529200fc7490b36166438790e109661b64a52804b018a007c7dc40138396017406987490de622b4162859b0e1e004c1ed8081035500a60e587490de600e4018807700521e7c58980350089017606987490de620dc4c28039006201dc014879f162600d619e82c50b36065c884402781ce009c4c7898328c225fa013c027006a2624073894d12de260c06c906d02ce212c4b2889705b601941d28835029d009e01a89890cf22534292896f12ce05d44c180d9004e261401f859512fa0c6405c863f05a23262013c983129a25bc1e8823101ce1d1c2d1813d189e0e94054870f004e096a01ac879129a039c4b7896701b6260a007c7070de6425c1b882f3001e10340418c02803300644b781250c561bcc02e909705e60dc401a840c8033016c4bd80e72216260400c896f0db61bcc04f906f1305006602d862b1ec2017c3018fad087e1ccc00c902d062d02ee782844f1eda15f435e837f01ad028e11b865903da3ae4141409d8d160c3204cc3df007d01065bb86410081014e7939098807f21e49fd8055007e014c79885930b2a02741548bb3154e2ef420280b90146440c04c81488147028c20d81c48147332c6e588591ffe406a04ec03f00a6))) (q (q (ReplayFast.packedGroup 6 0x6600a800f032e262c37b801a802b263c03080290e1a25bc0078019004203fc3a38983131600d44bd805502ba0e940548015007224e201ac00f00c200644c5898312de1134831888d1e0a3c8c02a400f81ce003c4c0803517c625fa01ac00f00c200a2007c00f0b26017a007c00f006a16440268150806b039c02a804d130a072c0698dd729724e844bf86650222067c3e8400f806a003c0104035806a001408e80650cca00d407386411c9a0e94967898a80cb00d4030c04d131d00d601a898f01ce2eec4c5403592de039c2cb803480bf16440a840538d8a0152024c593015e00ca021cc93017d000e2d985b700a6017c02a93030b6e0aa445a804300fa4c0c00b80030b6e018402480530b661ce422282a90b4645bc41383ff229e375c7068c1f021a094a021c01702ea000c03080530b661ce42f98043046e130c15484e100ca042c8b781870cc201a41d283bb12d6348c073406985920a1c0d081f480cb005c0ba804d0b6e018402985b30e7217cc02a930309863e8c4be80e7131e215c76a811680c3014c0398017055216dc981800300860154164806500c2055445a406580fa0874140904f01f1018625b81e280b3425c05a405382ea0014021d35100aa000c1648017260616dc15480dd209e093c4b24003a60616dc154805502ea0164002800301ee018402980dd22de0e5c0214061807a037202cc5b30b6e016402fc03300dd01660ba93030b6616dc154800301ee015409783d901b9014e0ba800500aa4c0c2db8c710006413c1cb817d028e008a021c1a90045005e02b904f0b66005c0ba90970b6e015c02983030732087a00bc5b7002e16dc15480010b9a010c03e405780aa4c0c2db805722de31c202bc03f004a015c03e84e10b41015e2db851880a7413c00b404f810a0aa493b85be80870aa427b8c8b18e60014968402b804201041cb838f0e920014021802b0552009402a807d252e3a848a691990cde03bc86a8145233a16fa021c021000a010402681b305520e641c78749047245d42708f17097e45dc750866f008609bc051404380aa4bdc2e58145012e01ec39c402b8042010415483cf104e00ac07491ed0246015c0c2402b80560082020c021006606cc020813f02f20012020c021071e000201ec023003a04cc005403b800a05d41548d98806f03d409d8cb8806b00f401d86dd006a00dc02080af169e2d042a782a91c75010641b8903288500de5988035806a0154597816d0c824cf201ac03b0dba190401e844f0cce010c1468099106e22640208037099601948e78035126228fc05291d30ab22064436888d01be1b047828e710176033c834404380aa190418c80bc807b164c02a803d007620dc0208043106e00ec8e7844f09962acc0754043906e010404d850f1e223fa4072404182da190436e8fcb267a1d3c4cb403d80d22cc401d8b410dbe164c7889443106d00ee01d805500f201342cb859316d600f402189b7172606e41d8804080870154026816d0282052a01ec641162e25bc58081b9016d00ee02a80790c8201345aa804316d600ec2888029007a3fa4247933d1096225c8d487808077013458b805500862dac01d80790c821d1c014805303720ec455485ab0b32133c8ba8b8680872d84026805500520aa4a23403b94ae2d8403c804d00aa2d54014848f1d7a445a01bc641006a132ca0b40338b2603fc3a384d30e1e21e415480330b6e010c01b94cd0075010e3a380ff0b26134c38782a90066010c010403b8b6e00a40ba80372996047c08d80a9030500de01082f324460cbc08d8a9b031100ce01481750066008437985b31162309404a811b02860622019c5bf018a032c0b48cb88047008400280b4801b475408789390de6008ca6f815329c600349ac80330e924d9c85f8347024e106431a863b1eb500ce0a981c701da537c01485b102d5001e0dc88ee800b0134002859d1ffa013400383d9000a00cc1e78165036601544b3898f12d6262c85388a1105a228c40e85a3006e25f437b90a7114a1ef405c81b1007606bc0a690a7113e3bac451881d130622bc073844f204e03848f2804e806f1b8437b871f12fa260c45788b306c60d840704033809a00dc4c78037000a0bec11b83a1074a25f401980fd054a26da019c6f7006500de002804d036500ce4c180e70037409c4bf4005800a001c1ec804d1ffa08dc3a485910552006c019865f09c23c5c74d8037192606b4098817b0ae6061201bc19b029201c40c24033879e0154019805f00b200da02fcb6516b22dfc0538fdf1659016633490a7113e1dec3d180c100d2404c08a403392d6259c4c790a7113e1dec69880f101f629c4071402b81420564033802b229a0e3c4b6401b846e1d2406d818d00360014064810126b2018409b812526be05642da845905523a640e0401b846e1d2406d8ba5000a032408082a90b2201540618185088e15cc0ab88b4800b01342cd8005094e01b2002cffd000a26140e5801b006601fc02a94a524c622d2019c007071e1d248cc94cf0d49006e7fe8005130a072c02a82fb046e1d241d080d3294a00cc29b80db174a4dea003cffd0036001402c859100be006c17d823707461d24154800701030154638919921f204149e7400780b2001c146801b05f608dc1d18ffd0e9239dc08590c90cde024c87c81090262063202fc007051a) (ReplayFast.packedGroup 5 0x54010811b0456251200ac709000a1d248718dcd19e207a4035400d8552001c00285b5212e01ac01080a1027e0bec033815903060e8402880b2800f001415480150b6e00340038159038e4d34021801702de007416384d30035005e00a85b7001a001c0ac934d006606cc0808192800f001c00a85b70552001400b866d220a03b4749801f24461d24043935b0b96010a00bc2f3299606dc19790e30235005600382a92626001c02a82a9004a0cfc018400d800a02d2003c00709a6005400d83d9000e134c00a801b004606cc1548017001a006200dc00500aa02740b1819912a606aa006c009000a0604289800c80330aa400b9041030a00a40404015800a00948df800709a606cc00b82a90036009c1ca8019002a04040b88827005616d40c99359208203cc8c28e99034900ae8208080804f0bec0028e4d0736452c0c88105036e179200dc005000e134c0d9838f07b2010401380d702250066820810b01ae056a00ac101104e4104908933725fa19bc7d98137029e057c1cc806302ee3b62006c19b1925001e00e8005801a00b400a800d000a05d400393250b6a425c0154015801a00140038017009d00160028021046e072c003830300fe171a002c00d2082001c00a8945000900560ba800d800e003400d80150396006200ac007005e439c00680210e1e006c01282a9007e023c00a8c290b6e011a017c007263e00341f084fb01b2362200dc7490e8e13ec1f080d917b1003602a801b005e072c069800c805f0aa4601401b803645d400390e3004201544a2803900aa072c048800c803721e40d9400780aa006c1548035000e00366018036800f00d400d8007000a0aa4012802100aa00340174039860200ea01ac007005b00140ba401b808a001e00380350396437401c802102ea0bcc1b8802d003500e601a800711fa0f6c2cd4035806a16d484b808d031d00d601a82fb0776001c01c812b00ae061486a925503aa472a01cc03505521d2402a838f006d00d6003870900aa00841798371212e16b40ba8049006a4c4c194833f146a232c9bd403587c213ec8d3833f1625001e012830f29f201540e580d3006e375c8ff9131000e347a016c7091162425a014c17f24a9006e09c8c388033003c0df8015801e00b402a400f81ce003c00d8014801f003c00c8029006a00140bc8038806b006400a80290e921d9c0078035047a014c4c18ed112f604dc2d040358032003c4b3803500b6260c4c08055002a020c44f8eeb1f9225ea01cc01500321d9c2d04035802a01541eb89650c92145c4c5401b80321d9c2cd40199306005400d801500321d9c00786f70dfa262c4c3812d0b39)) (q (ReplayFast.packedGroup 3 0x1e004916f000d002617d82f30041001e0038003039601540698030800f0414820870902ea46fc7268129245e004437683590b8a0342001c00d000641240068005000e4104004806b002b04cc03b4009801a46fc00a800500060024003870902ea134c17d81651c9a3fd40db8097011a058409f8df506b2080400b8167024252d408894a6802f1bac03a40158006001c00285bb00b1000e0038709001a0014001802521aa012c027400380060036003800500aa0094154800d0b6e16cc00b909721c601ac09f92cd002a33c200bc00500aa046c0548c3d19e2484400ac33f00b9003600682a9004a001c00281850ad6) (q (ReplayFast.packedGroup 2 0x393400d800a8013000c002804502361d24035801500260152003c0090006001402a800700d6046c1948321032a00348ed838f0025003600380030089001e00181cb000a0154003899b242245bc9bd4007800e04140048003039600140ba914b1c9a01341cd801b0079001e00181cb0e12001c458904104c5) (ReplayFast.packedGroup 1 0x1e002400380011fea001405640018012001400093290039000600480030396001400080230152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28110 : (runProg 6 (evenMask 217) (s28110,get4 s28110 0) p28110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h106 h109 h111 h114 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s28110 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,(R Z4995 u79 79),Z966,Z966⟩,⟨Z1765,(R (R Z6688 u64 64) u128 128),Z1765,Z1765⟩,⟨Z2698,(R (R Z7677 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z193 1),Z3859,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1123,(R (R Z5240 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1966,Z6907,Z1966,Z1966⟩,(R u117 Z2844 117)⟩,⟨⟨(R u1 Z398 1),(R Z4382 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5539,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,(R Z7078 u46 46),Z2078,Z2078⟩,(R u57 Z3013 57)⟩,⟨⟨Z655,(R (R (R Z4829 u32 32) u78 78) u96 96),Z655,Z655⟩,⟨Z1469,(R (R Z5652 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2321 u47 47),(R Z7358 u46 46),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z5028 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z6742,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),(R Z7783 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z251,Z3883,Z251,Z251⟩,⟨Z1155,Z5282,Z1155,Z1155⟩,⟨(R Z2001 u47 47),Z6938,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2904⟩,⟨⟨Z466,(R (R Z4455 u32 32) u96 96),Z466,Z466⟩,⟨Z1326,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1326,Z1326⟩,⟨Z2160,(R (R Z7172 u64 64) u128 128),Z2160,Z2160⟩,(R Z3078 u64 64)⟩,⟨⟨Z710,(R Z4857 u78 78),Z710,Z710⟩,⟨Z1498,(R Z5760 u106 106),Z1498,Z1498⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),(R (R Z7422 u64 64) u128 128),(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5060 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),Z6781,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2755 53)⟩,⟨⟨Z317,(R Z4060 u79 79),Z317,Z317⟩,⟨Z1178,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1178,Z1178⟩,⟨Z2026,Z7004,Z2026,Z2026⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z554 4),Z4656,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1375 91),(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u111 Z2232 111),(R (R Z7201 u64 64) u128 128),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z780,(R Z4899 u78 78),Z780,Z780⟩,⟨Z1544,Z5852,Z1544,Z1544⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7457 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,Z5177,Z1103,Z1103⟩,⟨Z1937,(R (R Z6855 u64 64) u128 128),Z1937,Z1937⟩,Z2806⟩,⟨⟨(R u4 Z352 4),Z4164,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1221,Z5413,Z1221,Z1221⟩,⟨Z2058,(R (R Z7052 u64 64) u128 128),Z2058,Z2058⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z590 68),(R (R Z4749 u78 78) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1409,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1409,Z1409⟩,⟨Z2268,Z7295,Z2268,Z2268⟩,(R Z3207 u128 128)⟩,⟨⟨Z864,(R Z4976 u79 79),Z864,Z864⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z6348 u64 64) u128 128),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2645,(R (R Z7551 u64 64) u128 128),Z2645,Z2645⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R Z5011 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,Z6716,Z1788,Z1788⟩,⟨Z2709,(R (R Z7696 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z208 65),Z3866,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1127,(R (R Z5245 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1970,(R Z6913 u46 46),Z1970,Z1970⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z422 65),(R (R Z4426 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,(R Z5547 u106 106),Z1300,Z1300⟩,⟨Z2082,(R Z7114 u46 46),Z2082,Z2082⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z663,(R (R (R Z4834 u32 32) u78 78) u96 96),Z663,Z663⟩,⟨Z1473,(R Z5713 u106 106),Z1473,Z1473⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z7369 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3707,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5035 u79 79) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),Z6749,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),(R (R Z7811 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z270,(R (R Z3975 u78 78) u79 79),Z270,Z270⟩,⟨Z1160,(R Z5289 u109 109),Z1160,Z1160⟩,⟨Z2007,(R (R Z6945 u64 64) u128 128),Z2007,Z2007⟩,(R Z2909 u128 128)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4466 u32 32) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1331,(R (R Z5595 u32 32) u96 96),Z1331,Z1331⟩,⟨(R Z2210 u47 47),Z7180,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3092⟩,⟨⟨Z717,(R (R Z4866 u78 78) u106 106),Z717,Z717⟩,⟨Z1506,(R (R Z5767 u106 106) u109 109),Z1506,Z1506⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7427,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3738,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1079,(R (R Z5116 u32 32) u96 96),Z1079,Z1079⟩,⟨Z1871,Z6788,Z1871,Z1871⟩,(R u53 Z2762 53)⟩,⟨⟨Z330,(R (R (R Z4072 u32 32) u79 79) u96 96),Z330,Z330⟩,⟨Z1182,(R (R Z5347 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2033,(R Z7018 u46 46),Z2033,Z2033⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z561 4),Z4727,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1381 91),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2239,(R (R Z7247 u64 64) u128 128),Z2239,Z2239⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4924 u32 32) u79 79) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6029,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u114 Z2601 114),Z7469,(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1108,(R (R Z5222 u32 32) u96 96),Z1108,Z1108⟩,⟨(R Z1949 u46 46),(R (R Z6877 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u68 Z366 68),(R Z4216 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1232 u96 96),(R (R Z5510 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2062,Z7059,Z2062,Z2062⟩,(R u121 Z2973 121)⟩,⟨⟨Z603,(R Z4781 u78 78),Z603,Z603⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5634 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2285,Z7300,Z2285,Z2285⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u114 Z899 114),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u65 Z1694 65),(R (R Z6489 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R (R Z7587 u64 64) u128 128),Z2658,Z2658⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z5016 u79 79) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1805,(R (R Z6730 u64 64) u128 128),Z1805,Z1805⟩,⟨(R u53 Z2722 53),(R (R Z7747 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3875,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1132,Z5263,Z1132,Z1132⟩,⟨Z1974,Z6923,Z1974,Z1974⟩,Z2871⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,Z5557,Z1313,Z1313⟩,⟨(R u57 Z2095 57),(R Z7141 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z674 u46 46),(R Z4838 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1478,(R Z5728 u109 109),Z1478,Z1478⟩,⟨(R u111 Z2432 111),(R Z7384 u46 46),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3716,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5047 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),Z6768,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1165,Z5308,Z1165,Z1165⟩,⟨(R u111 Z2011 111),Z6973,(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u57 Z2916 57)⟩,⟨⟨Z515,(R Z4553 u106 106),Z515,Z515⟩,⟨Z1338,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1338,Z1338⟩,⟨Z2219,Z7190,Z2219,Z2219⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z731 u47 47),(R Z4874 u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1510,(R Z5787 u106 106),Z1510,Z1510⟩,⟨(R u111 Z2484 111),(R (R Z7433 u64 64) u128 128),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3758,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1092,(R (R Z5120 u32 32) u96 96),Z1092,Z1092⟩,⟨(R u53 Z1891 53),(R (R Z6817 u64 64) u128 128),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u4 Z335 4),(R Z4096 u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1189,(R (R Z5351 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2046,(R Z7027 u46 46),Z2046,Z2046⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z574 68),(R (R Z4740 u78 78) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1387 91),(R (R Z5618 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2246,Z7260,Z2246,Z2246⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4943 u79 79),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1567,Z6145,Z1567,Z1567⟩,⟨(R u114 (R Z2608 u113 113) 114),(R (R Z7478 u64 64) u128 128),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3829,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1115,Z5231,Z1115,Z1115⟩,⟨Z1955,Z6885,Z1955,Z1955⟩,(R u53 Z2820 53)⟩,⟨⟨(R u68 Z373 68),Z4258,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R (R Z5514 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,(R Z7064 u46 46),Z2067,Z2067⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4815 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1424 91),(R (R Z5643 u32 32) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2291 u106 106),(R (R Z7306 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3237 u47 47)⟩,⟨⟨Z911,(R (R (R Z4984 u32 32) u79 79) u96 96),Z911,Z911⟩,⟨(R Z1706 u113 113),(R (R Z6532 u64 64) u128 128),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2665 u113 113),(R (R Z7642 u64 64) u128 128),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R (R Z5020 u79 79) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,Z6737,Z1815,Z1815⟩,⟨(R u53 Z2726 53),(R Z7764 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z243,Z3879,Z243,Z243⟩,⟨Z1138,(R Z5272 u106 106),Z1138,Z1138⟩,⟨Z1990,(R (R Z6931 u64 64) u128 128),Z1990,Z1990⟩,(R Z2883 u64 64)⟩,⟨⟨Z459,(R (R Z4450 u32 32) u96 96),Z459,Z459⟩,⟨Z1317,Z5582,Z1317,Z1317⟩,⟨Z2150,(R (R Z7162 u64 64) u128 128),Z2150,Z2150⟩,Z3062⟩,⟨⟨(R Z678 u46 46),(R (R Z4851 u78 78) u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1487,(R (R Z5753 u106 106) u109 109),Z1487,Z1487⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3722,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5053 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),Z6773,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z301,(R (R Z4012 u78 78) u106 106),Z301,Z301⟩,⟨Z1174,(R (R Z5327 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u111 Z2018 111),(R (R Z6991 u64 64) u128 128),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z541 u79 79),(R Z4578 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1370 91),(R (R Z5605 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2224,Z7194,Z2224,Z2224⟩,(R Z3103 u128 128)⟩,⟨⟨Z762,(R (R Z4881 u78 78) u109 109),Z762,Z762⟩,⟨Z1520,Z5814,Z1520,Z1520⟩,⟨Z2491,(R Z7449 u46 46),Z2491,Z2491⟩,Z3458⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3763,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1099,(R (R Z5125 u32 32) u96 96),Z1099,Z1099⟩,⟨(R u117 Z1909 117),(R (R Z6838 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u4 Z345 4),(R Z4119 u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1211,(R Z5381 u106 106),Z1211,Z1211⟩,⟨Z2053,Z7037,Z2053,Z2053⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u68 Z583 68),(R (R Z4744 u78 78) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1391 91),(R (R Z5624 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2261,(R (R Z7282 u64 64) u128 128),Z2261,Z2261⟩,Z3203⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1590 91),Z6260,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2613,(R (R Z7488 u64 64) u128 128),Z2613,Z2613⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3839,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1119,(R (R Z5236 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1962,(R (R Z6900 u64 64) u128 128),Z1962,Z1962⟩,(R u117 Z2834 117)⟩,⟨⟨Z384,(R Z4275 u106 106),Z384,Z384⟩,⟨(R u121 Z1271 121),(R (R Z5519 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,Z7072,Z2072,Z2072⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4823 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1436,(R (R Z5648 u32 32) u96 96),Z1436,Z1436⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7339 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z942 u27 27),(R (R (R Z4989 u32 32) u79 79) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1735 u50 50),(R (R Z6565 u64 64) u128 128),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2692 u50 50),(R (R Z7659 u64 64) u128 128),(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z970,(R (R Z5002 u79 79) u106 106),Z970,Z970⟩,⟨Z1770,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1770,Z1770⟩,⟨(R u114 Z2703 114),(R (R Z7681 u64 64) u128 128),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3860,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,(R (R Z5242 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1967,Z6908,Z1967,Z1967⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z415 65),Z4396,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5540,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,(R (R Z7081 u64 64) u128 128),Z2079,Z2079⟩,(R u121 Z3026 121)⟩,⟨⟨Z657,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z657,Z657⟩,⟨Z1470,(R Z5671 u106 106),Z1470,Z1470⟩,⟨Z2388,(R (R Z7361 u64 64) u128 128),Z2388,Z2388⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R (R Z5029 u79 79) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z6743,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z254,Z3884,Z254,Z254⟩,⟨Z1156,Z5283,Z1156,Z1156⟩,⟨(R Z2003 u47 47),Z6940,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R Z2906 u128 128)⟩,⟨⟨(R Z487 u78 78),(R (R Z4458 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1328,(R (R Z5591 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2161 u46 46),Z7173,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3086⟩,⟨⟨Z711,(R (R Z4859 u78 78) u106 106),Z711,Z711⟩,⟨Z1499,(R (R Z5761 u106 106) u109 109),Z1499,Z1499⟩,⟨Z2454,Z7424,Z2454,Z2454⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3733,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5075 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),Z6783,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2756 53)⟩,⟨⟨Z323,(R (R (R Z4069 u32 32) u79 79) u96 96),Z323,Z323⟩,⟨Z1179,(R (R Z5343 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2030,(R Z7005 u46 46),Z2030,Z2030⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z555 4),Z4660,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1377 91),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 Z2233 111),Z7229,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z783 u32 32),(R Z4901 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5864,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u114 Z2598 114),(R (R Z7460 u64 64) u128 128),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3801,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1104,Z5183,Z1104,Z1104⟩,⟨(R Z1945 u46 46),(R (R Z6868 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u4 Z353 4),(R (R Z4202 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1224,Z5414,Z1224,Z1224⟩,⟨Z2059,Z7053,Z2059,Z2059⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z4750 u78 78) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1410,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1410,Z1410⟩,⟨Z2274,Z7297,Z2274,Z2274⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z887 u50 50),(R Z4977 u79 79),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1659,Z6377,Z1659,Z1659⟩,⟨Z2646,(R (R Z7556 u64 64) u128 128),Z2646,Z2646⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R (R Z5012 u79 79) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z6719,Z1789,Z1789⟩,⟨Z2710,(R (R Z7722 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z212 65),Z3868,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1128,(R (R Z5246 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1971,(R (R Z6916 u64 64) u128 128),Z1971,Z1971⟩,Z2859⟩,⟨⟨(R u65 Z424 65),(R (R Z4427 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R Z5548 u106 106),Z1302,Z1302⟩,⟨Z2083,(R (R Z7117 u64 64) u128 128),Z2083,Z2083⟩,(R u121 Z3036 121)⟩,⟨⟨Z664,(R (R (R Z4835 u32 32) u78 78) u96 96),Z664,Z664⟩,⟨Z1474,(R Z5714 u106 106),Z1474,Z1474⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z7376 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3708,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5038 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),(R Z6760 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z3976 u78 78) u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1161,(R Z5291 u109 109),Z1161,Z1161⟩,⟨(R u111 Z2008 111),(R (R Z6958 u64 64) u128 128),(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R Z2910 u128 128)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4468 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1335,(R (R Z5596 u32 32) u96 96),Z1335,Z1335⟩,⟨(R Z2212 u47 47),Z7183,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3093⟩,⟨⟨Z719,(R (R Z4868 u78 78) u109 109),Z719,Z719⟩,⟨Z1507,(R Z5780 u106 106),Z1507,Z1507⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7428,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3739,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1087,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1087,Z1087⟩,⟨(R u53 Z1874 53),(R Z6789 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2763 53)⟩,⟨⟨(R Z332 u79 79),(R Z4080 u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1183,(R (R Z5348 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2038,(R (R Z7021 u64 64) u128 128),Z2038,Z2038⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z563 4),(R (R Z4734 u78 78) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1384 91),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2242,Z7251,Z2242,Z2242⟩,Z3158⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4933 u79 79),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R Z1551 u78 78),Z6077,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u114 Z2602 114),(R (R Z7473 u64 64) u128 128),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3826,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1110,Z5224,Z1110,Z1110⟩,⟨(R Z1950 u46 46),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z367 68),Z4228,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1233 u96 96),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2064,Z7061,Z2064,Z2064⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z609,(R (R (R Z4786 u32 32) u78 78) u96 96),Z609,Z609⟩,⟨(R Z1420 u32 32),(R (R Z5635 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2287,Z7301,Z2287,Z2287⟩,(R Z3233 u64 64)⟩,⟨⟨Z901,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z901,Z901⟩,⟨(R u65 Z1698 65),(R (R Z6491 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R (R Z7596 u64 64) u128 128),Z2659,Z2659⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R (R Z5017 u79 79) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,Z6732,Z1808,Z1808⟩,⟨(R u53 Z2723 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3876,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1134,Z5264,Z1134,Z1134⟩,⟨Z1976,Z6924,Z1976,Z1976⟩,Z2878⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1314,(R Z5559 u109 109),Z1314,Z1314⟩,⟨(R u121 Z2123 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z675 u46 46),(R Z4842 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1479,(R Z5729 u109 109),Z1479,Z1479⟩,⟨(R u111 Z2433 111),(R (R Z7387 u64 64) u128 128),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3718,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5048 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),Z6769,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1167,Z5310,Z1167,Z1167⟩,⟨(R u111 Z2012 111),Z6976,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z517 u27 27),(R (R Z4560 u106 106) u109 109),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1339,(R (R Z5601 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u111 Z2220 111),Z7191,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R Z3100 u128 128)⟩,⟨⟨Z758,(R (R Z4876 u78 78) u109 109),Z758,Z758⟩,⟨Z1517,(R Z5792 u109 109),Z1517,Z1517⟩,⟨(R u111 Z2485 111),Z7439,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3759,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,(R (R Z5122 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u117 Z1900 117),Z6823,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u4 Z339 4),(R Z4103 u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),(R Z5353 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2047,(R (R Z7030 u64 64) u128 128),Z2047,Z2047⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4741 u78 78) u79 79) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1388 91),(R (R Z5621 u32 32) u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2248,(R Z7261 u46 46),Z2248,Z2248⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u1 Z814 1),(R Z4948 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,(R (R Z6232 u64 64) u128 128),Z1568,Z1568⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z7482 u64 64) u128 128),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3830,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1116,Z5232,Z1116,Z1116⟩,⟨Z1957,Z6886,Z1957,Z1957⟩,(R u53 Z2821 53)⟩,⟨⟨(R u68 Z377 68),(R (R Z4262 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5516 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2068,(R (R Z7067 u64 64) u128 128),Z2068,Z2068⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4817 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1429 91),(R (R Z5644 u32 32) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2292 u106 106),(R (R Z7319 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u111 Z3254 111)⟩,⟨⟨Z917,(R (R (R Z4986 u32 32) u79 79) u96 96),Z917,Z917⟩,⟨Z1712,Z6544,Z1712,Z1712⟩,⟨Z2666,Z7643,Z2666,Z2666⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z5025 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1816,Z6738,Z1816,Z1816⟩,⟨(R u53 Z2727 53),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z248,Z3880,Z248,Z248⟩,⟨Z1146,(R Z5273 u106 106),Z1146,Z1146⟩,⟨Z1996,Z6934,Z1996,Z1996⟩,Z2895⟩,⟨⟨Z461,(R (R Z4452 u32 32) u96 96),Z461,Z461⟩,⟨Z1319,(R (R Z5587 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2151,(R (R Z7166 u64 64) u128 128),Z2151,Z2151⟩,Z3072⟩,⟨⟨Z706,(R Z4852 u78 78),Z706,Z706⟩,⟨Z1495,(R Z5757 u106 106),Z1495,Z1495⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),(R (R Z7397 u64 64) u128 128),(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3725,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5054 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),Z6774,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z302,(R Z4024 u78 78),Z302,Z302⟩,⟨Z1175,Z5336,Z1175,Z1175⟩,⟨(R u111 Z2020 111),Z6995,(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u57 Z2922 57)⟩,⟨⟨Z546,(R Z4579 u106 106),Z546,Z546⟩,⟨(R u91 Z1372 91),(R (R Z5606 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2226 111),Z7196,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R Z3104 u128 128)⟩,⟨⟨Z767,(R (R Z4882 u78 78) u109 109),Z767,Z767⟩,⟨Z1531,(R Z5822 u109 109),Z1531,Z1531⟩,⟨Z2493,Z7451,Z2493,Z2493⟩,Z3462⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1100,(R (R Z5126 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u117 Z1913 117),(R Z6844 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u4 Z346 4),(R (R Z4138 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1212,Z5388,Z1212,Z1212⟩,⟨Z2055,Z7038,Z2055,Z2055⟩,Z2946⟩,⟨⟨(R u68 Z586 68),(R (R Z4746 u78 78) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1392 91),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2264,(R Z7283 u46 46),Z2264,Z2264⟩,Z3204⟩,⟨⟨(R u65 Z845 65),(R (R Z4969 u79 79) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1592 91),(R Z6280 u46 46),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,(R (R Z7511 u64 64) u128 128),Z2623,Z2623⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3840,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1120,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1120,Z1120⟩,⟨Z1963,Z6901,Z1963,Z1963⟩,(R u117 Z2835 117)⟩,⟨⟨Z387,Z4303,Z387,Z387⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5520 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2073,Z7073,Z2073,Z2073⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z4826 u32 32) u78 78) u96 96),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1446 u96 96),(R (R Z5649 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7342 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3331⟩,⟨⟨(R u91 Z954 91),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1736 u50 50),(R (R Z6567 u64 64) u128 128),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2693 114),(R (R Z7666 u64 64) u128 128),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R Z5005 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z6713,Z1782,Z1782⟩,⟨(R u114 Z2706 114),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3861,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,(R (R Z5243 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1968,Z6909,Z1968,Z1968⟩,(R u117 Z2846 117)⟩,⟨⟨(R u65 Z418 65),(R (R Z4422 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R Z5542 u106 106),Z1288,Z1288⟩,⟨Z2080,Z7087,Z2080,Z2080⟩,(R u121 Z3027 121)⟩,⟨⟨Z658,(R (R (R Z4831 u32 32) u78 78) u96 96),Z658,Z658⟩,⟨Z1471,(R Z5682 u109 109),Z1471,Z1471⟩,⟨(R (R Z2395 u106 106) u109 109),Z7365,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R (R Z5032 u79 79) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),(R Z6744 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z258,Z3885,Z258,Z258⟩,⟨Z1157,Z5284,Z1157,Z1157⟩,⟨Z2004,Z6941,Z2004,Z2004⟩,(R Z2907 u128 128)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4462 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1329,(R (R Z5593 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2189,Z7178,Z2189,Z2189⟩,Z3087⟩,⟨⟨Z713,(R (R (R Z4860 u78 78) u106 106) u109 109),Z713,Z713⟩,⟨Z1500,(R (R Z5765 u106 106) u109 109),Z1500,Z1500⟩,⟨Z2472,Z7425,Z2472,Z2472⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3735,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,(R (R Z5102 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u68 Z1863 68),Z6784,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2757 53)⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4070 u32 32) u79 79) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1180,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1180,Z1180⟩,⟨Z2031,(R (R Z7008 u64 64) u128 128),Z2031,Z2031⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z557 4),Z4668,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1378 91),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2234 111),(R (R Z7237 u64 64) u128 128),(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4908 u32 32) u79 79) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1548 u96 96),Z5866,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u114 Z2599 114),(R (R Z7467 u64 64) u128 128),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3806,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,(R (R Z5195 u32 32) u96 96),Z1105,Z1105⟩,⟨(R Z1946 u46 46),(R Z6870 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u68 Z361 68),(R (R Z4203 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),Z5416,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2060,Z7057,Z2060,Z2060⟩,(R u57 Z2953 57)⟩,⟨⟨Z599,(R (R (R Z4755 u32 32) u78 78) u96 96),Z599,Z599⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5631 u32 32) u96 96) u109 109),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2276,Z7298,Z2276,Z2276⟩,Z3209⟩,⟨⟨(R Z890 u50 50),(R Z4978 u79 79),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u1 Z1663 1),Z6412,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2647,Z2647⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),(R (R (R Z5013 u79 79) u106 106) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,Z6725,Z1790,Z1790⟩,⟨Z2717,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z213 65),Z3873,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1129,(R Z5248 u106 106),Z1129,Z1129⟩,⟨Z1972,Z6917,Z1972,Z1972⟩,Z2865⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5555,Z1305,Z1305⟩,⟨(R u57 Z2086 57),(R Z7133 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3037 121)⟩,⟨⟨Z666,(R (R (R Z4836 u32 32) u78 78) u96 96),Z666,Z666⟩,⟨Z1475,(R Z5715 u106 106),Z1475,Z1475⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z7382 u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3710,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5040 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R (R Z6763 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3996 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1163,Z5304,Z1163,Z1163⟩,⟨Z2009,Z6965,Z2009,Z2009⟩,(R Z2911 u128 128)⟩,⟨⟨Z493,Z4488,Z493,Z493⟩,⟨Z1336,(R (R Z5597 u32 32) u96 96),Z1336,Z1336⟩,⟨(R Z2215 u47 47),(R Z7184 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3094⟩,⟨⟨Z722,(R Z4872 u78 78),Z722,Z722⟩,⟨Z1508,(R Z5781 u106 106),Z1508,Z1508⟩,⟨(R u111 Z2481 111),Z7429,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3741,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1088,(R (R Z5118 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u53 Z1879 53),(R (R Z6792 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R Z333 u79 79),(R (R Z4084 u79 79) u106 106),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1185,(R (R Z5349 u32 32) u96 96),Z1185,Z1185⟩,⟨Z2040,(R Z7023 u46 46),Z2040,Z2040⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1385 91),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2243,(R Z7253 u46 46),Z2243,Z2243⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z4939 u32 32) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z6100 u64 64) u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u114 Z2606 114),Z7474,(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3827,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,(R Z5225 u106 106),Z1113,Z1113⟩,⟨Z1952,(R (R Z6883 u64 64) u128 128),Z1952,Z1952⟩,(R u53 Z2818 53)⟩,⟨⟨(R u68 Z371 68),Z4236,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1234 u96 96),(R (R Z5512 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2065,Z7062,Z2065,Z2065⟩,(R u121 Z2976 121)⟩,⟨⟨Z615,(R Z4795 u78 78),Z615,Z615⟩,⟨(R u91 Z1422 91),(R (R Z5636 u32 32) u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2289 u106 106),Z7302,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u114 Z903 114),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u65 Z1700 65),(R (R Z6492 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u113 113),(R (R Z7604 u64 64) u128 128),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R (R Z5018 u79 79) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1813,Z6733,Z1813,Z1813⟩,⟨(R u53 Z2724 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z3877,Z225,Z225⟩,⟨Z1135,Z5265,Z1135,Z1135⟩,⟨Z1977,Z6927,Z1977,Z1977⟩,(R Z2880 u64 64)⟩,⟨⟨Z440,(R (R Z4442 u32 32) u96 96),Z440,Z440⟩,⟨Z1315,(R Z5562 u109 109),Z1315,Z1315⟩,⟨(R u121 Z2125 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z676 u46 46),(R Z4847 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1481,Z5748,Z1481,Z1481⟩,⟨(R u111 Z2435 111),(R Z7388 u46 46),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5050 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),Z6770,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,(R (R (R Z4000 u32 32) u78 78) u96 96),Z281,Z281⟩,⟨Z1169,Z5311,Z1169,Z1169⟩,⟨Z2013,Z6977,Z2013,Z2013⟩,(R u57 Z2918 57)⟩,⟨⟨(R u91 Z529 91),(R Z4564 u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1340,(R (R Z5603 u32 32) u96 96),Z1340,Z1340⟩,⟨(R u111 Z2221 111),Z7192,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R Z3101 u128 128)⟩,⟨⟨Z759,(R (R Z4879 u78 78) u109 109),Z759,Z759⟩,⟨Z1518,(R Z5793 u109 109),Z1518,Z1518⟩,⟨(R u111 Z2487 111),(R (R Z7443 u64 64) u128 128),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3451⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3760,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1097,(R (R Z5123 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u117 Z1903 117),(R Z6825 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u4 Z340 4),(R Z4113 u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R (R Z5374 u106 106) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2050,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2050,Z2050⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z4742 u78 78) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1389 91),(R (R Z5622 u32 32) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2254,(R (R Z7264 u64 64) u128 128),Z2254,Z2254⟩,(R Z3183 u46 46)⟩,⟨⟨(R u1 Z825 1),(R Z4949 u79 79),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1569,Z6245,Z1569,Z1569⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7484 u46 46),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3505⟩⟩,⟨⟨⟨Z175,Z3835,Z175,Z175⟩,⟨Z1117,Z5233,Z1117,Z1117⟩,⟨Z1959,Z6889,Z1959,Z1959⟩,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z378 68),(R (R Z4264 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),(R (R Z5517 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2070,Z7070,Z2070,Z2070⟩,Z2999⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4819 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1430 91),(R (R Z5645 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2293,(R (R Z7331 u64 64) u128 128),Z2293,Z2293⟩,(R u111 Z3256 111)⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4987 u32 32) u79 79) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1723,(R Z6556 u46 46),Z1723,Z1723⟩,⟨Z2671,(R Z7648 u46 46),Z2671,Z2671⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z5026 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1817,Z6739,Z1817,Z1817⟩,⟨(R u53 Z2728 53),(R (R Z7768 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z249,Z3881,Z249,Z249⟩,⟨Z1151,(R Z5274 u106 106),Z1151,Z1151⟩,⟨(R Z1998 u47 47),Z6936,(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2897⟩,⟨⟨Z462,(R (R Z4453 u32 32) u96 96),Z462,Z462⟩,⟨Z1320,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1320,Z1320⟩,⟨(R Z2157 u46 46),(R Z7168 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3073 u64 64)⟩,⟨⟨Z707,(R Z4855 u78 78),Z707,Z707⟩,⟨Z1496,(R Z5758 u106 106),Z1496,Z1496⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),(R (R Z7410 u64 64) u128 128),(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3726,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5055 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),(R Z6775 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z303,(R Z4032 u78 78),Z303,Z303⟩,⟨Z1176,(R (R Z5340 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u111 Z2021 111),(R Z6997 u46 46),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z548 4),(R Z4624 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1373 91),(R (R Z5607 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2228 111),Z7197,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z771,(R Z4885 u78 78),Z771,Z771⟩,⟨Z1533,(R Z5828 u109 109),Z1533,Z1533⟩,⟨Z2498,(R (R Z7452 u64 64) u128 128),Z2498,Z2498⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3789,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1101,(R Z5128 u106 106),Z1101,Z1101⟩,⟨(R Z1919 u109 109),(R (R Z6847 u64 64) u128 128),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z347 4),(R (R Z4140 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1215,(R Z5393 u109 109),Z1215,Z1215⟩,⟨Z2056,Z7042,Z2056,Z2056⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z587 68),(R (R Z4747 u78 78) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1393 91),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2266,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2266,Z2266⟩,(R Z3205 u128 128)⟩,⟨⟨(R u65 Z849 65),(R Z4972 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1594,(R (R Z6292 u64 64) u128 128),Z1594,Z1594⟩,⟨Z2634,(R Z7527 u46 46),Z2634,Z2634⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3854,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1121,(R (R Z5238 u32 32) u96 96),Z1121,Z1121⟩,⟨Z1964,Z6902,Z1964,Z1964⟩,(R u117 Z2836 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4370 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5522 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2076,Z7076,Z2076,Z2076⟩,(R u57 Z3010 57)⟩,⟨⟨Z653,(R (R (R Z4827 u32 32) u78 78) u96 96),Z653,Z653⟩,⟨Z1447,(R (R Z5650 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7352 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3337⟩,⟨⟨Z956,(R Z4991 u79 79),Z956,Z956⟩,⟨(R u114 Z1744 114),(R (R Z6568 u64 64) u128 128),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2694 114),(R (R Z7672 u64 64) u128 128),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R Z5008 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,Z6715,Z1787,Z1787⟩,⟨(R u114 Z2707 114),(R (R Z7687 u64 64) u128 128),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3863,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1126,(R (R Z5244 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1969,Z6910,Z1969,Z1969⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z421 65),(R (R Z4425 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1291,(R (R Z5543 u106 106) u109 109),Z1291,Z1291⟩,⟨Z2081,(R Z7091 u46 46),Z2081,Z2081⟩,(R u121 Z3028 121)⟩,⟨⟨Z660,(R (R (R Z4833 u32 32) u78 78) u96 96),Z660,Z660⟩,⟨Z1472,(R Z5684 u109 109),Z1472,Z1472⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z7366 u46 46),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R Z5033 u79 79) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),(R (R Z6747 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),(R (R Z7802 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z264,Z3886,Z264,Z264⟩,⟨Z1158,(R Z5288 u109 109),Z1158,Z1158⟩,⟨(R u111 Z2005 111),(R Z6942 u46 46),(R u111 Z2005 111),(R u111 Z2005 111)⟩,Z2908⟩,⟨⟨(R Z490 u106 106),(R (R Z4464 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1330,(R (R Z5594 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2198,Z7179,Z2198,Z2198⟩,Z3088⟩,⟨⟨Z716,(R (R Z4865 u78 78) u106 106),Z716,Z716⟩,⟨Z1505,(R (R Z5766 u106 106) u109 109),Z1505,Z1505⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7426,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3737,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R (R Z5115 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u68 Z1864 68),Z6787,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2761 53)⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4071 u32 32) u79 79) u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1181,(R (R Z5345 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2032,(R (R Z7015 u64 64) u128 128),Z2032,Z2032⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z560 4),Z4672,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1379 91),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2235,(R Z7244 u46 46),Z2235,Z2235⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4920 u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6028 u64 64) u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u114 Z2600 114),Z7468,(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3809,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1107,Z5206,Z1107,Z1107⟩,⟨(R Z1948 u46 46),(R (R Z6873 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u68 Z365 68),(R Z4214 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1230 u96 96),(R (R Z5509 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2061,Z7058,Z2061,Z2061⟩,(R u57 Z2956 57)⟩,⟨⟨Z602,(R (R (R Z4771 u32 32) u78 78) u96 96),Z602,Z602⟩,⟨(R Z1418 u27 27),(R (R Z5633 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2278,Z7299,Z2278,Z2278⟩,Z3211⟩,⟨⟨Z895,(R (R (R Z4979 u32 32) u79 79) u96 96),Z895,Z895⟩,⟨(R u65 Z1689 65),Z6425,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R (R Z7577 u64 64) u128 128),Z2649,Z2649⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z5014 u79 79) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,(R Z6727 u46 46),Z1802,Z1802⟩,⟨(R u53 Z2721 53),(R (R Z7740 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3874,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1130,Z5257,Z1130,Z1130⟩,⟨Z1973,Z6922,Z1973,Z1973⟩,Z2869⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1311,Z5556,Z1311,Z1311⟩,⟨(R u57 Z2089 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z669,(R (R (R Z4837 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨Z1476,(R Z5716 u106 106),Z1476,Z1476⟩,⟨(R (R Z2400 u78 78) u106 106),Z7383,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3712,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5041 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),Z6764,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),(R (R Z7826 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z277,(R (R (R Z3997 u32 32) u78 78) u96 96),Z277,Z277⟩,⟨Z1164,Z5305,Z1164,Z1164⟩,⟨Z2010,(R (R Z6970 u64 64) u128 128),Z2010,Z2010⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z514 u27 27),(R Z4516 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1337,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1337,Z1337⟩,⟨(R u111 Z2216 111),(R (R Z7187 u64 64) u128 128),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3098⟩,⟨⟨(R Z729 u47 47),(R Z4873 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1509,(R Z5785 u106 106),Z1509,Z1509⟩,⟨(R u111 Z2482 111),(R Z7430 u46 46),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1090,Z1090⟩,⟨(R u53 Z1885 53),(R (R Z6805 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2781 117)⟩,⟨⟨Z334,(R (R Z4092 u79 79) u109 109),Z334,Z334⟩,⟨Z1186,(R (R Z5350 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2044,(R (R Z7026 u64 64) u128 128),Z2044,Z2044⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z566 4),(R (R Z4739 u78 78) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1386 91),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2245,(R (R Z7256 u64 64) u128 128),Z2245,Z2245⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4941 u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1553,Z6105,Z1553,Z1553⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7475 u46 46),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3828,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,Z5226,Z1114,Z1114⟩,⟨Z1954,Z6884,Z1954,Z1954⟩,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z372 68),Z4243,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1235,Z1235⟩,⟨Z2066,Z7063,Z2066,Z2066⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z620,(R (R (R Z4813 u32 32) u78 78) u96 96),Z620,Z620⟩,⟨(R u91 Z1423 91),(R (R Z5637 u32 32) u96 96),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2290 u106 106),(R Z7303 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u114 Z908 114),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1703 65),Z6509,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u113 113),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R (R Z5019 u79 79) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1814,Z6734,Z1814,Z1814⟩,⟨(R u53 Z2725 53),(R (R Z7762 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3878,Z228,Z228⟩,⟨Z1137,Z5266,Z1137,Z1137⟩,⟨Z1984,(R Z6928 u46 46),Z1984,Z1984⟩,(R Z2881 u64 64)⟩,⟨⟨Z453,(R (R Z4444 u32 32) u96 96),Z453,Z453⟩,⟨Z1316,(R Z5563 u109 109),Z1316,Z1316⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z7159 u46 46),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,Z3052⟩,⟨⟨(R Z677 u46 46),(R (R Z4849 u78 78) u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1485,Z5750,Z1485,Z1485⟩,⟨(R u111 Z2444 111),(R (R Z7391 u64 64) u128 128),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3721,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5052 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),Z6772,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z290,(R (R Z4010 u78 78) u106 106),Z290,Z290⟩,⟨Z1172,Z5312,Z1172,Z1172⟩,⟨(R u111 Z2014 111),(R (R Z6981 u64 64) u128 128),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u91 Z535 91),(R Z4572 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1368 91),(R (R Z5604 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2222 111),Z7193,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3102⟩,⟨⟨Z760,(R (R Z4880 u78 78) u109 109),Z760,Z760⟩,⟨Z1519,Z5812,Z1519,Z1519⟩,⟨(R u111 Z2489 111),Z7447,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3762,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R (R Z5124 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u117 Z1907 117),(R (R Z6828 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u4 Z341 4),(R Z4115 u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),(R Z5379 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2052,(R (R Z7036 u64 64) u128 128),Z2052,Z2052⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4743 u78 78) u79 79) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1390 91),(R (R Z5623 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2256,(R (R Z7277 u64 64) u128 128),Z2256,Z2256⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u65 Z840 65),(R Z4951 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1573,Z6253,Z1573,Z1573⟩,⟨(R u114 (R Z2611 u113 113) 114),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3837,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,(R (R Z5235 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1961,(R Z6897 u46 46),Z1961,Z1961⟩,(R u117 Z2833 117)⟩,⟨⟨(R u68 Z379 68),(R Z4274 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),(R (R Z5518 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,Z7071,Z2071,Z2071⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4822 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1435,(R (R Z5647 u32 32) u96 96),Z1435,Z1435⟩,⟨(R Z2294 u106 106),Z7338,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u111 Z3257 111)⟩,⟨⟨Z940,(R (R (R Z4988 u32 32) u79 79) u96 96),Z940,Z940⟩,⟨Z1734,Z6564,Z1734,Z1734⟩,⟨Z2675,(R (R Z7651 u64 64) u128 128),Z2675,Z2675⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z5027 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,Z6740,Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R (R Z7781 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z250,Z3882,Z250,Z250⟩,⟨Z1153,Z5281,Z1153,Z1153⟩,⟨Z2000,Z6937,Z2000,Z2000⟩,Z2901⟩,⟨⟨Z464,(R (R Z4454 u32 32) u96 96),Z464,Z464⟩,⟨Z1325,(R (R Z5589 u32 32) u96 96),Z1325,Z1325⟩,⟨(R Z2159 u46 46),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z3075 u64 64)⟩,⟨⟨Z708,(R Z4856 u78 78),Z708,Z708⟩,⟨Z1497,(R Z5759 u106 106),Z1497,Z1497⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7418,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3727,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5056 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),(R (R Z6778 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2753⟩,⟨⟨Z304,(R Z4044 u78 78),Z304,Z304⟩,⟨Z1177,(R (R Z5341 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u111 Z2023 111),(R (R Z7000 u64 64) u128 128),(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z551 4),(R Z4632 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1374 91),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2230,(R Z7198 u46 46),Z2230,Z2230⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z779 u32 32),(R Z4894 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1535,(R Z5829 u109 109),Z1535,Z1535⟩,⟨(R Z2506 u128 128),Z7456,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3467⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3791,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1102,(R Z5168 u109 109),Z1102,Z1102⟩,⟨Z1924,(R Z6852 u46 46),Z1924,Z1924⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z351 4),Z4142,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1218,(R Z5396 u109 109),Z1218,Z1218⟩,⟨Z2057,(R Z7049 u46 46),Z2057,Z2057⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z589 68),(R (R Z4748 u78 78) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1394,Z1394⟩,⟨Z2267,(R (R Z7292 u64 64) u128 128),Z2267,Z2267⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z859 u113 113),(R Z4975 u79 79),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u91 Z1597 91),(R Z6336 u46 46),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,(R (R Z7530 u64 64) u128 128),Z2639,Z2639⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3858,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1122,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1122,Z1122⟩,⟨Z1965,Z6905,Z1965,Z1965⟩,(R u117 Z2843 117)⟩,⟨⟨(R u1 Z392 1),(R (R Z4372 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5538,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2077,Z7077,Z2077,Z2077⟩,(R u57 Z3011 57)⟩,⟨⟨Z654,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z654,Z654⟩,⟨Z1455,(R (R Z5651 u32 32) u96 96),Z1455,Z1455⟩,⟨(R Z2320 u46 46),Z7357,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3341⟩,⟨⟨(R u91 Z961 91),(R (R Z4992 u79 79) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1760 u106 106),Z6577,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2697,(R Z7674 u46 46),Z2697,Z2697⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28110 ok28110)
