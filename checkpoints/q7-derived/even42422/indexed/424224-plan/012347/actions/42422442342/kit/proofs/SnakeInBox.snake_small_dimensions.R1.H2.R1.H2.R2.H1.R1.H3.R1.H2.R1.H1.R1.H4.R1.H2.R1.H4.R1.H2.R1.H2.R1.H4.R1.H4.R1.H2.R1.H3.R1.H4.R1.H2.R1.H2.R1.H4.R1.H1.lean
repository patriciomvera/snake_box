import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s33749 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 215971) (lf 3589) (lf 3589)) (node (lf 62750375) (lf 17474107516944) (lf 62750375) (lf 62750375)) (node (lf 10891858449) (lf 8739768852584512) (lf 10891858449) (lf 10891858449)) (node (lf 34557254321) (lf 8175853064191012) (lf 34557254321) (lf 34557254321))) (node (node (lf 9505144613903878) (lf 22591337512) (lf 9505144613903878) (lf 9505144613903878)) (node (lf 10844766130431012) (lf 17482160576542) (lf 10844766130431012) (lf 10844766130431012)) (node (lf 65389273) (lf 9776422983688) (lf 65389273) (lf 65389273)) (node (lf 33484559033) (lf 12668021796912) (lf 33484559033) (lf 33484559033))) (node (node (lf 85667) (lf 26222831680) (lf 85667) (lf 85667)) (node (lf 17062196791) (lf 8953895522463784) (lf 17062196791) (lf 17062196791)) (node (lf 62245541) (lf 8177086256685064) (lf 62245541) (lf 62245541)) (node (lf 203659) (lf 13494536666172) (lf 203659) (lf 203659))) (node (node (lf 24876765833) (lf 6415119933788176) (lf 24876765833) (lf 24876765833)) (node (lf 5912387943877872708) (lf 8738942876680246) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 63298253) (lf 6274931931766798) (lf 63298253) (lf 63298253)) (lf 206149))) (node (node (node (lf 10228231) (lf 11566787350544) (lf 10228231) (lf 10228231)) (node (lf 15183667753) (lf 17065010286622) (lf 15183667753) (lf 15183667753)) (node (lf 28105872017) (lf 7262026287585352) (lf 28105872017) (lf 28105872017)) (node (lf 64349875) (lf 12116923801638) (lf 64349875) (lf 64349875))) (node (node (lf 10884489743) (lf 13770112929836) (lf 10884489743) (lf 10884489743)) (node (lf 6697699689188502) (lf 7048716735240232) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 65119) (lf 11288263542792) (lf 65119) (lf 65119)) (node (lf 131316) (lf 7331429738380336) (lf 131316) (lf 131316))) (node (node (lf 10351222038742022) (lf 17481641819208) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 33849919) (lf 17065547166764) (lf 33849919) (lf 33849919)) (node (lf 119401) (lf 22027454476) (lf 119401) (lf 119401)) (node (lf 203023) (lf 16248963387452) (lf 203023) (lf 203023))) (node (node (lf 31452124834) (lf 7259819748120592) (lf 31452124834) (lf 31452124834)) (node (lf 7614145052117128) (lf 17479207790646) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 12886153764588622) (lf 7329778860313636) (lf 12886153764588622) (lf 12886153764588622)) (lf 201041))) (node (node (node (lf 9293627404848132) (lf 16514589712400) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 50684561) (lf 14043220831262) (lf 50684561) (lf 50684561)) (node (lf 8458639374389392) (lf 8953350061613128) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 33353331) (lf 8177090283216934) (lf 33353331) (lf 33353331))) (node (node (lf 27955371144) (lf 13218609922102) (lf 27955371144) (lf 27955371144)) (node (lf 16257413673) (lf 16515252384808) (lf 16257413673) (lf 16257413673)) (node (lf 120549) (lf 9018624975064072) (lf 120549) (lf 120549)) (node (lf 34290130110) (lf 16379155085362) (lf 34290130110) (lf 34290130110))) (node (node (lf 14105727527) (lf 32263430228) (lf 14105727527) (lf 14105727527)) (node (lf 34410429616) (lf 8950597524426796) (lf 34410429616) (lf 34410429616)) (node (lf 32407669449) (lf 15965762901004) (lf 32407669449) (lf 32407669449)) (node (lf 216361) (lf 9023445002147920) (lf 216361) (lf 216361))) (node (node (lf 14645748269) (lf 19349402640) (lf 14645748269) (lf 14645748269)) (node (lf 31864494789) (lf 26865602618) (lf 31864494789) (lf 31864494789)) (node (lf 15195757137) (lf 6486041118662692) (lf 15195757137) (lf 15195757137)) (lf 213345))) (node (node (node (lf 11279883) (lf 26894700574) (lf 11279883) (lf 11279883)) (node (lf 15492627) (lf 25791856670) (lf 15492627) (lf 15492627)) (node (lf 60951) (lf 8741145121177678) (lf 60951) (lf 60951)) (node (lf 17345860153) (lf 13491852310570) (lf 17345860153) (lf 17345860153))) (node (node (lf 111289) (lf 30107549754) (lf 111289) (lf 111289)) (node (lf 11056284949313074) (lf 8950596987555880) (lf 11056284949313074) (lf 11056284949313074)) (node (lf 28627557) (lf 9019449608791048) (lf 28627557) (lf 28627557)) (node (lf 34560930545) (lf 16379960391736) (lf 34560930545) (lf 34560930545))) (node (node (lf 23800925861) (lf 17488075881592) (lf 23800925861) (lf 23800925861)) (node (lf 101959) (lf 8741140557774892) (lf 101959) (lf 101959)) (node (lf 32298539) (lf 26324531212) (lf 32298539) (lf 32298539)) (lf 213303)) (node (node (lf 50160299) (lf 7895062595801104) (lf 50160299) (lf 50160299)) (node (lf 31998451342) (lf 17072526508090) (lf 31998451342) (lf 31998451342)) (node (lf 6633810031209926736) (lf 6697697108586532) (lf 6633810031209926736) (lf 6633810031209926736)) (lf 203117)))) (node (node (node (node (lf 4650039322884967428) (lf 199555) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 16380783056038) (lf 8742236311314448) (lf 16380783056038) (lf 16380783056038)) (node (lf 15192072777) (lf 8458431312731200) (lf 15192072777) (lf 15192072777)) (node (lf 32407659185) (lf 8176265381054500) (lf 32407659185) (lf 32407659185))) (node (node (lf 54337159) (lf 14044989790248) (lf 54337159) (lf 54337159)) (node (lf 8470687283) (lf 32241657886) (lf 8470687283) (lf 8470687283)) (node (lf 127705) (lf 13074970449928) (lf 127705) (lf 127705)) (node (lf 33481405113) (lf 8175442357940272) (lf 33481405113) (lf 33481405113))) (node (node (lf 11817509) (lf 16518897262656) (lf 11817509) (lf 11817509)) (node (lf 34276212407) (lf 7190141956287532) (lf 34276212407) (lf 34276212407)) (node (lf 29151847) (lf 8319473013542920) (lf 29151847) (lf 29151847)) (node (lf 198921) (lf 16793084132412) (lf 198921) (lf 198921))) (node (node (lf 6486041818646664) (lf 7189176125509648) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 28104298181) (lf 7895067696074806) (lf 28104298181) (lf 28104298181)) (node (lf 62245549) (lf 14312731080718) (lf 62245549) (lf 62245549)) (lf 213321))) (node (node (node (lf 52236935) (lf 13424763366416) (lf 52236935) (lf 52236935)) (node (lf 10703754299201576) (lf 13217241782302) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 30253882057) (lf 8739769926326344) (lf 30253882057) (lf 30253882057)) (node (lf 16271074901) (lf 9019316196368422) (lf 16271074901) (lf 16271074901))) (node (node (lf 12853773) (lf 14182429793324) (lf 12853773) (lf 12853773)) (node (lf 8668436978551958) (lf 7893141671663656) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 33866321) (lf 8174062599686152) (lf 33866321) (lf 33866321)) (node (lf 130687) (lf 7331842055243824) (lf 130687) (lf 130687))) (node (node (lf 24606232199) (lf 15420585984076) (lf 24606232199) (lf 24606232199)) (node (lf 33849917) (lf 7261197895761964) (lf 33849917) (lf 33849917)) (node (lf 16270021161) (lf 15964957591564) (lf 16270021161) (lf 16270021161)) (node (lf 218399) (lf 16799258171452) (lf 218399) (lf 218399))) (node (node (lf 6588487181) (lf 8737563386861584) (lf 6588487181) (lf 6588487181)) (node (lf 8177645701662856) (lf 8742241411588150) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 63299303) (lf 9018628733160484) (lf 63299303) (lf 63299303)) (lf 217429))) (node (node (node (lf 22720877191) (lf 17476662393872) (lf 22720877191) (lf 22720877191)) (node (lf 23801975441) (lf 17066889341982) (lf 23801975441) (lf 23801975441)) (node (lf 43603) (lf 16520084236364) (lf 43603) (lf 43603)) (node (lf 65400551) (lf 6274935689863210) (lf 65400551) (lf 65400551))) (node (node (lf 27963499144) (lf 26220210230) (lf 27963499144) (lf 27963499144)) (node (lf 48590505) (lf 7190828614189096) (lf 48590505) (lf 48590505)) (node (lf 120551) (lf 8174474916549640) (lf 120551) (lf 120551)) (node (lf 17347441217) (lf 8598067411450930) (lf 17347441217) (lf 17347441217))) (node (node (lf 7663276581) (lf 34124376131) (lf 7663276581) (lf 7663276581)) (node (lf 101059) (lf 8458291189422124) (lf 101059) (lf 101059)) (node (lf 32407655081) (lf 12255702310924) (lf 32407655081) (lf 32407655081)) (lf 207147)) (node (node (lf 14641547789) (lf 17474107503632) (lf 14641547789) (lf 14641547789)) (node (lf 61971140) (lf 17481623703610) (lf 61971140) (lf 61971140)) (node (lf 15195755057) (lf 8174890991509540) (lf 15195755057) (lf 15195755057)) (lf 220075))) (node (node (node (lf 9434636550935556) (lf 42772510) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 63530658) (lf 17480549957662) (lf 63530658) (lf 63530658)) (node (lf 111255) (lf 16522768597076) (lf 111255) (lf 111255)) (node (lf 6777679273082794040) (lf 16378081343530) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 16530959) (lf 33328787514) (lf 16530959) (lf 16530959)) (node (lf 8740173357) (lf 8950871865464872) (lf 8740173357) (lf 8740173357)) (node (lf 30726757) (lf 13074970474504) (lf 30726757) (lf 30726757)) (node (lf 67498721) (lf 8175855748545592) (lf 67498721) (lf 67498721))) (node (node (lf 24876765863) (lf 12526286289936) (lf 24876765863) (lf 24876765863)) (node (lf 54366919) (lf 8953896059334700) (lf 54366919) (lf 54366919)) (node (lf 121453) (lf 31972685836) (lf 121453) (lf 121453)) (lf 220471)) (node (node (lf 46485135) (lf 14038122666000) (lf 46485135) (lf 46485135)) (node (lf 10892384841) (lf 17488066179130) (lf 10892384841) (lf 10892384841)) (node (lf 32409246441) (lf 8386546981433380) (lf 32409246441) (lf 32409246441)) (lf 203119)))) (node (node (node (node (lf 3412485) (lf 211867) (lf 3412485) (lf 3412485)) (node (lf 90673) (lf 12529507520542) (lf 90673) (lf 90673)) (node (lf 6056784125626454032) (lf 17068231534656) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 8495820645179568) (lf 8319476771639332) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 4464141) (lf 17065021599784) (lf 4464141) (lf 4464141)) (node (lf 25684176563) (lf 17072526508062) (lf 25684176563) (lf 25684176563)) (node (lf 63059) (lf 6202225919532040) (lf 63059) (lf 63059)) (node (lf 8777846451450040) (lf 13080339183664) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 15691170269858) (lf 17480969944128) (lf 15691170269858) (lf 15691170269858)) (node (lf 98881) (lf 8456779360922668) (lf 98881) (lf 98881)) (node (lf 64869095) (lf 12113699413004) (lf 64869095) (lf 64869095)) (node (lf 208137) (lf 16244131530812) (lf 208137) (lf 208137))) (node (node (lf 8175442375036040) (lf 8455813530144784) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 29180138181) (lf 7895342573983798) (lf 29180138181) (lf 29180138181)) (node (lf 15195756111) (lf 7331837491841038) (lf 15195756111) (lf 15195756111)) (lf 212301))) (node (node (node (lf 52252295) (lf 13426105548816) (lf 52252295) (lf 52252295)) (node (lf 5480322201191206928) (lf 23107491870) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 30253882001) (lf 8458432386473032) (lf 30253882001) (lf 30253882001)) (node (lf 31779413) (lf 8316178505166886) (lf 31779413) (lf 31779413))) (node (node (lf 21242377) (lf 15419380383788) (lf 21242377) (lf 21242377)) (node (lf 14970409) (lf 12529508576296) (lf 14970409) (lf 14970409)) (node (lf 67224280) (lf 9018487536109576) (lf 67224280) (lf 67224280)) (node (lf 6886012574026480702) (lf 9023165829271600) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 8104935117636742) (lf 17069861826636) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5769115597764849712) (lf 8738941534502956) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 6489413298765219880) (lf 17614231324684) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 202021) (lf 8176268870715454) (lf 202021) (lf 202021))) (node (node (lf 14641550885) (lf 7190138198191120) (lf 14641550885) (lf 14641550885)) (node (lf 14649955909) (lf 14044563013690) (lf 14649955909) (lf 14649955909)) (node (lf 66969323) (lf 11704338502692) (lf 66969323) (lf 66969323)) (lf 214359))) (node (node (node (lf 27022135943) (lf 26217568286) (lf 27022135943) (lf 27022135943)) (node (lf 25950507665) (lf 22049822) (lf 25950507665) (lf 25950507665)) (node (lf 11969020535546948) (lf 8741144852742220) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 66973415) (lf 7330466860392490) (lf 66973415) (lf 66973415))) (node (node (lf 77447) (lf 16518894641206) (lf 77447) (lf 77447)) (node (lf 33470902953) (lf 8457466018824232) (lf 33470902953) (lf 33470902953)) (node (lf 124651) (lf 6697143594672136) (lf 124651) (lf 124651)) (node (lf 17345864289) (lf 8388198127935538) (lf 17345864289) (lf 17345864289))) (node (node (lf 14107824677) (lf 17072537792608) (lf 14107824677) (lf 14107824677)) (node (lf 5840188786643076100) (lf 8458428628376620) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8460291869348008) (lf 16241447165964) (lf 8460291869348008) (lf 8460291869348008)) (lf 203057)) (node (node (lf 31855040165) (lf 13213488939024) (lf 31855040165) (lf 31855040165)) (node (lf 14919441935) (lf 16520084232250) (lf 14919441935) (lf 14919441935)) (node (lf 17343765097) (lf 6486178557617188) (lf 17343765097) (lf 17343765097)) (lf 207203))) (node (node (node (lf 9434640309819908) (lf 32255041566) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 16016933) (lf 15420031537182) (lf 16016933) (lf 16016933)) (node (lf 33074285718) (lf 17486992433236) (lf 33074285718) (lf 33074285718)) (node (lf 33485089465) (lf 8176266186360874) (lf 33485089465) (lf 33485089465))) (node (node (lf 25461279) (lf 13769707917376) (lf 25461279) (lf 25461279)) (node (lf 97855) (lf 16515252398120) (lf 97855) (lf 97855)) (node (lf 30722597) (lf 16236078462984) (lf 30722597) (lf 30722597)) (node (lf 67486401) (lf 7331843128985656) (lf 67486401) (lf 67486401))) (node (node (lf 31321313959) (lf 14038120545296) (lf 31321313959) (lf 31321313959)) (node (lf 54365831) (lf 15417615610934) (lf 54365831) (lf 54365831)) (node (lf 6561189211801688108) (lf 16245742149644) (lf 6561189211801688108) (lf 6561189211801688108)) (lf 209815)) (node (node (lf 62743183) (lf 8950868644239376) (lf 62743183) (lf 62743183)) (node (lf 13040393801) (lf 7895069038252096) (lf 13040393801) (lf 13040393801)) (node (lf 32409244369) (lf 13491047004196) (lf 32409244369) (lf 32409244369)) (lf 216433)))) (node (node (node (node (lf 18094597) (lf 219519) (lf 18094597) (lf 18094597)) (node (lf 8737020433) (lf 14041341775902) (lf 8737020433) (lf 8737020433)) (node (lf 32401366733) (lf 8952249476235328) (lf 32401366733) (lf 32401366733)) (node (lf 124531) (lf 9023439096567844) (lf 124531) (lf 124531))) (node (node (lf 6581132809) (lf 23100676131) (lf 6581132809) (lf 6581132809)) (node (lf 33201943223) (lf 17488066179102) (lf 33201943223) (lf 33201943223)) (node (lf 25475661) (lf 5851894024521736) (lf 25475661) (lf 25475661)) (node (lf 33355371) (lf 16241447172144) (lf 33355371) (lf 33355371))) (node (node (lf 85543) (lf 15420049113160) (lf 85543) (lf 85543)) (node (lf 17071673) (lf 13766999700524) (lf 17071673) (lf 17071673)) (node (lf 62770855) (lf 11704333781004) (lf 62770855) (lf 62770855)) (node (lf 206093) (lf 16245742149692) (lf 206093) (lf 206093))) (node (node (lf 10492234943190562) (lf 11839092578320) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 31325522569) (lf 7895480012938294) (lf 31325522569) (lf 31325522569)) (node (lf 12886153900119142) (lf 6203878945082404) (lf 12886153900119142) (lf 12886153900119142)) (lf 213327))) (node (node (node (lf 9808650761) (lf 21915281424) (lf 9808650761) (lf 9808650761)) (node (lf 63267501) (lf 17477865592862) (lf 63267501) (lf 63267501)) (node (lf 32401363601) (lf 8459669337063496) (lf 32401363601) (lf 32401363601)) (node (lf 33350345956) (lf 15965226039334) (lf 33350345956) (lf 33350345956))) (node (node (lf 28089589385) (lf 17068647837740) (lf 28089589385) (lf 28089589385)) (node (lf 16255315497) (lf 13216704918568) (lf 16255315497) (lf 16255315497)) (node (lf 54885) (lf 7329775102217224) (lf 54885) (lf 54885)) (node (lf 34426711278) (lf 9019867562799154) (lf 34426711278) (lf 34426711278))) (node (node (lf 5513169417) (lf 17070130262094) (lf 5513169417) (lf 5513169417)) (node (lf 34544644785) (lf 13767002853420) (lf 34544644785) (lf 34544644785)) (node (lf 33483510503) (lf 12667215434764) (lf 33483510503) (lf 33483510503)) (node (lf 200999) (lf 9021519246172228) (lf 200999) (lf 200999))) (node (node (lf 8200149541) (lf 8738250581634064) (lf 8200149541) (lf 8200149541)) (node (lf 14651005453) (lf 16518473613370) (lf 14651005453) (lf 14651005453)) (node (lf 66969295) (lf 8315216164049956) (lf 66969295) (lf 66969295)) (lf 212315))) (node (node (node (lf 52777609) (lf 51147806) (lf 52777609) (lf 52777609)) (node (lf 8457467242565776) (lf 34124362782) (lf 8457467242565776) (lf 8457467242565776)) (node (lf 61017) (lf 8953900354302028) (lf 61017) (lf 61017)) (node (lf 127609) (lf 9019454172193834) (lf 127609) (lf 127609))) (node (node (lf 94871) (lf 25812566074) (lf 94871) (lf 94871)) (node (lf 8471737899) (lf 13766465982504) (lf 8471737899) (lf 8471737899)) (node (lf 124579) (lf 12250336224264) (lf 124579) (lf 124579)) (node (lf 67501817) (lf 13493731358776) (lf 67501817) (lf 67501817))) (node (node (lf 14105727497) (lf 17074685276272) (lf 14105727497) (lf 14105727497)) (node (lf 27432946370) (lf 16515789269036) (lf 27432946370) (lf 27432946370)) (node (lf 120427) (lf 24711819276) (lf 120427) (lf 120427)) (lf 212277)) (node (node (lf 31721609898) (lf 8950044010512400) (lf 31721609898) (lf 31721609898)) (node (lf 6020685853485730830) (lf 30089979962) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17343763025) (lf 8386134664569892) (lf 17343763025) (lf 17343763025)) (lf 202089))) (node (node (node (lf 10611334663) (lf 34134096926) (lf 10611334663) (lf 10611334663)) (node (lf 30702137) (lf 27402475550) (lf 30702137) (lf 30702137)) (node (lf 25473609) (lf 8953903038656608) (lf 25473609) (lf 25473609)) (node (lf 34559355625) (lf 6697286402335792) (lf 34559355625) (lf 34559355625))) (node (node (lf 20003) (lf 14044996081728) (lf 20003) (lf 20003)) (node (lf 8740695583) (lf 8741140020903976) (lf 8740695583) (lf 8740695583)) (node (lf 61196997) (lf 7331424369671176) (lf 61196997) (lf 61196997)) (node (lf 34557248193) (lf 8599305167347768) (lf 34557248193) (lf 34557248193))) (node (node (lf 31319216805) (lf 16512031144976) (lf 31319216805) (lf 31319216805)) (node (lf 14114132549) (lf 7261199237939254) (lf 14114132549) (lf 14114132549)) (node (lf 62248653) (lf 8174063404992526) (lf 62248653) (lf 62248653)) (lf 220481)) (node (node (lf 50157199) (lf 8951006083193872) (lf 50157199) (lf 50157199)) (node (lf 13040393745) (lf 7262025213843520) (lf 13040393745) (lf 13040393745)) (node (lf 34557254377) (lf 16377276037156) (lf 34557254377) (lf 34557254377)) (lf 203659))))) (node (node (node (node (node (lf 5637) (lf 217465) (lf 5637) (lf 5637)) (node (lf 62738063) (lf 8459661820870672) (lf 62738063) (lf 62738063)) (node (lf 15192072781) (lf 8950875086690368) (lf 15192072781) (lf 15192072781)) (node (lf 32408707761) (lf 8316590553594916) (lf 32408707761) (lf 32408707761))) (node (node (lf 38084231) (lf 13216730873896) (lf 38084231) (lf 38084231)) (node (lf 21181183848498) (lf 15420836846622) (lf 21181183848498) (lf 21181183848498)) (node (lf 115417) (lf 11288257239048) (lf 115417) (lf 115417)) (node (lf 33484550841) (lf 6697698719199280) (lf 33484550841) (lf 33484550841))) (node (node (lf 87715) (lf 15418975371328) (lf 87715) (lf 87715)) (node (lf 17062196767) (lf 12530045447212) (lf 17062196767) (lf 17062196767)) (node (lf 64342725) (lf 8317823746088968) (lf 64342725) (lf 64342725)) (node (lf 206083) (lf 14319173532732) (lf 206083) (lf 206083))) (node (node (lf 31321318057) (lf 11564214669328) (lf 31321318057) (lf 31321318057)) (node (lf 5911824443228325896) (lf 8950049110786102) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 63298221) (lf 12113702576142) (lf 63298221) (lf 63298221)) (lf 209221))) (node (node (node (lf 10231303) (lf 13422884311056) (lf 10231303) (lf 10231303)) (node (lf 15179469329) (lf 17477328719902) (lf 15179469329) (lf 15179469329)) (node (lf 32405562063) (lf 14045638858824) (lf 32405562063) (lf 32405562063)) (node (lf 64874163) (lf 6908253855309862) (lf 64874163) (lf 64874163))) (node (node (lf 4463113) (lf 14041901471788) (lf 4463113) (lf 4463113)) (node (lf 8668436978558118) (lf 7189454224644136) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 48671) (lf 6696318960945160) (lf 48671) (lf 48671)) (node (lf 131308) (lf 8175854674803760) (lf 131308) (lf 131308))) (node (node (lf 48059047) (lf 14183643782220) (lf 48059047) (lf 48059047)) (node (lf 17070649) (lf 17477865600044) (lf 17070649) (lf 17070649)) (node (lf 16267922985) (lf 13078728558604) (lf 16267922985) (lf 16267922985)) (node (lf 206095) (lf 16386402865212) (lf 206095) (lf 206095))) (node (node (lf 88621) (lf 11839099394064) (lf 88621) (lf 88621)) (node (lf 8177095005538440) (lf 8459666921144374) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 34288819947) (lf 8174203796737060) (lf 34288819947) (lf 34288819947)) (lf 203089))) (node (node (node (lf 9293627406684678) (lf 16518884679696) (lf 9293627406684678) (lf 9293627406684678)) (node (lf 63275697) (lf 24449674270) (lf 63275697) (lf 63275697)) (node (lf 8459670569719952) (lf 7895482965728332) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 33353271) (lf 8319477040074790) (lf 33353271) (lf 33353271))) (node (node (lf 14317311564936) (lf 13426115510326) (lf 14317311564936) (lf 14317311564936)) (node (lf 25952612009) (lf 17065010295848) (lf 25952612009) (lf 25952612009)) (node (lf 124645) (lf 11700580406280) (lf 124645) (lf 124645)) (node (lf 131713) (lf 16791473518642) (lf 131713) (lf 131713))) (node (node (lf 7661178377) (lf 33328787540) (lf 7661178377) (lf 7661178377)) (node (lf 34410426544) (lf 7262022529488940) (lf 34410426544) (lf 34410426544)) (node (lf 33481411241) (lf 16240641856524) (lf 33481411241) (lf 33481411241)) (node (lf 197931) (lf 9023582441102416) (lf 197931) (lf 197931))) (node (node (lf 14642600461) (lf 15412515337232) (lf 14642600461) (lf 14642600461)) (node (lf 31730014916) (lf 15420031537210) (lf 31730014916) (lf 31730014916)) (node (lf 15195757105) (lf 12116655366180) (lf 15195757105) (lf 15195757105)) (lf 215393))) (node (node (node (lf 6044260875) (lf 27423184926) (lf 6044260875) (lf 6044260875)) (node (lf 30176819) (lf 15418957791262) (lf 30176819) (lf 30176819)) (node (lf 6165082517612825622) (lf 8952251355283534) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6777925770117435480) (lf 14316489177130) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 56980105) (lf 30115938362) (lf 56980105) (lf 56980105)) (node (lf 11056284949313066) (lf 7895340694935592) (lf 11056284949313066) (lf 11056284949313066)) (node (lf 30724709) (lf 12662653087752) (lf 30724709) (lf 30724709)) (node (lf 34560930497) (lf 16792278825016) (lf 34560930497) (lf 34560930497))) (node (node (lf 24874667685) (lf 17488084270200) (lf 24874667685) (lf 24874667685)) (node (lf 20746823) (lf 8952246791880748) (lf 20746823) (lf 20746823)) (node (lf 28087851) (lf 27938289676) (lf 28087851) (lf 28087851)) (lf 214327)) (node (node (lf 46487183) (lf 8458012553416720) (lf 46487183) (lf 46487183)) (node (lf 16383207115918) (lf 17484844941370) (lf 16383207115918) (lf 16383207115918)) (node (lf 6633810031209914416) (lf 7331015810904100) (lf 6633810031209914416) (lf 6633810031209914416)) (lf 207213)))) (node (node (node (node (lf 83591) (lf 201607) (lf 83591) (lf 83591)) (node (lf 16378902432910) (lf 8953342545420304) (lf 16378902432910) (lf 16378902432910)) (node (lf 13040390673) (lf 8951012525644864) (lf 13040390673) (lf 13040390673)) (node (lf 34557239985) (lf 8177090014781476) (lf 34557239985) (lf 34557239985))) (node (node (lf 27686674054) (lf 15415754145832) (lf 27686674054) (lf 27686674054)) (node (lf 8470687271) (lf 33317496862) (lf 8470687271) (lf 8470687271)) (node (lf 47691) (lf 13487288883208) (lf 47691) (lf 47691)) (node (lf 9024343486091480) (lf 8316179847344176) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 5263725831013024772) (lf 17068242825280) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 66945727) (lf 7260510700989484) (lf 66945727) (lf 66945727)) (node (lf 27577895) (lf 8389841758244872) (lf 27577895) (lf 27577895)) (node (lf 200969) (lf 17617720998972) (lf 200969) (lf 200969))) (node (node (lf 8175442375036068) (lf 7259544870211600) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 31325523653) (lf 8458017653690422) (lf 31325523653) (lf 31325523653)) (node (lf 62233261) (lf 15962004813838) (lf 62233261) (lf 62233261)) (lf 214345))) (node (node (node (lf 39657095) (lf 21915268112) (lf 39657095) (lf 39657095)) (node (lf 10703752284622864) (lf 13766999693342) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 32401365705) (lf 8950876160432200) (lf 32401365705) (lf 32401365705)) (node (lf 31779443) (lf 8175028698899494) (lf 31779443) (lf 31779443))) (node (node (lf 21242381) (lf 15416273426467) (lf 21242381) (lf 21242381)) (node (lf 8668436843023510) (lf 8456091629279272) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 6345578553394901072) (lf 8314800089090056) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 17347436095) (lf 8177091625394224) (lf 17347436095) (lf 17347436095))) (node (node (lf 31052354215) (lf 15420594372684) (lf 31052354215) (lf 31052354215)) (node (lf 17068593) (lf 13217247035436) (lf 17068593) (lf 17068593)) (node (lf 15194165801) (lf 16239836547084) (lf 15194165801) (lf 15194165801)) (node (lf 206113) (lf 17623895038012) (lf 206113) (lf 206113))) (node (node (lf 14642600491) (lf 8948669620967440) (lf 14642600491) (lf 14642600491)) (node (lf 20748875) (lf 8953347645694006) (lf 20748875) (lf 20748875)) (node (lf 34288819919) (lf 6204153822991396) (lf 34288819919) (lf 34288819919)) (lf 218453))) (node (node (node (lf 27015844487) (lf 17480957361168) (lf 27015844487) (lf 27015844487)) (node (lf 25950509713) (lf 17479207775262) (lf 25950509713) (lf 25950509713)) (node (lf 58963) (lf 17069842147404) (lf 58963) (lf 58963)) (node (lf 65400503) (lf 12117460672554) (lf 65400503) (lf 65400503))) (node (node (lf 18840155597843) (lf 15417633194038) (lf 18840155597843) (lf 18840155597843)) (node (lf 33468804777) (lf 7261197358891048) (lf 33468804777) (lf 33468804777)) (node (lf 124647) (lf 8315212405953544) (lf 124647) (lf 124647)) (node (lf 17347437153) (lf 9020279879662642) (lf 17347437153) (lf 17347437153))) (node (node (lf 6587435529) (lf 34142485588) (lf 6587435529) (lf 6587435529)) (node (lf 102083) (lf 8739766168229932) (lf 102083) (lf 102083)) (node (lf 33481396905) (lf 23638073356) (lf 33481396905) (lf 33481396905)) (lf 208171)) (node (node (lf 14645746189) (lf 7050087903559696) (lf 14645746189) (lf 14645746189)) (node (lf 31730014916) (lf 14183613110330) (lf 31730014916) (lf 31730014916)) (node (lf 17343766097) (lf 8315628480913444) (lf 17343766097) (lf 17343766097)) (lf 197987))) (node (node (node (lf 4830535838627795972) (lf 51161118) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 16020019) (lf 14045636759582) (lf 16020019) (lf 16020019)) (node (lf 126663) (lf 17072526508116) (lf 126663) (lf 126663)) (node (lf 6777925770114281528) (lf 16790399776810) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 10069198377856014) (lf 33337176122) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 16021037) (lf 7895478133890088) (lf 16021037) (lf 16021037)) (node (lf 28625477) (lf 13487288907784) (lf 28625477) (lf 28625477)) (node (lf 67498689) (lf 8316593237949496) (lf 67498689) (lf 67498689))) (node (node (lf 23800925833) (lf 19342572560) (lf 23800925833) (lf 23800925833)) (node (lf 60658375) (lf 13218583966774) (lf 60658375) (lf 60658375)) (node (lf 15195216429) (lf 32779565068) (lf 15195216429) (lf 15195216429)) (lf 212283)) (node (node (lf 62743207) (lf 7895337473710096) (lf 62743207) (lf 62743207)) (node (lf 13040393805) (lf 7191381591232576) (lf 13040393805) (lf 13040393805)) (node (lf 32409246417) (lf 8597653215539236) (lf 32409246417) (lf 32409246417)) (lf 209263)))) (node (node (node (node (lf 9703941) (lf 213375) (lf 9703941) (lf 9703941)) (node (lf 8737020457) (lf 22563803166) (lf 8737020457) (lf 8737020457)) (node (lf 6056785156821258256) (lf 17480549967936) (lf 6056785156821258256) (lf 6056785156821258256)) (node (lf 9023792654426288) (lf 8389845516341284) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 6581132813) (lf 17068646789160) (lf 6581132813) (lf 6581132813)) (node (lf 24878343847) (lf 17484844941342) (lf 24878343847) (lf 24878343847)) (node (lf 63051) (lf 9776435043336) (lf 63051) (lf 63051)) (node (lf 9024343482937528) (lf 13492657616944) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 15691170269858) (lf 14045667956808) (lf 15691170269858) (lf 15691170269858)) (node (lf 17071677) (lf 8738254339730476) (lf 17071677) (lf 17071677)) (node (lf 61198023) (lf 19074653196) (lf 61198023) (lf 61198023)) (node (lf 198925) (lf 16381571008572) (lf 198925) (lf 198925))) (node (node (lf 8175442375035016) (lf 8737288508952592) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 31327621829) (lf 8458292531599414) (lf 31327621829) (lf 31327621829)) (node (lf 17075330663) (lf 8177087061991438) (lf 17075330663) (lf 17075330663)) (lf 215373))) (node (node (node (lf 6977933276680327) (lf 13770105589776) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 46488233) (lf 15416273426462) (lf 46488233) (lf 46488233)) (node (lf 32401365649) (lf 15420031543368) (lf 32401365649) (lf 32401365649)) (node (lf 30722645) (lf 13078997006374) (lf 30722645) (lf 30722645))) (node (node (lf 10884489737) (lf 16515802652716) (lf 10884489737) (lf 10884489737)) (node (lf 31748663) (lf 6767928951204904) (lf 31748663) (lf 31748663)) (node (lf 67224272) (lf 6203875186985992) (lf 67224272) (lf 67224272)) (node (lf 6886012573489609790) (lf 12668290232370) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 86569) (lf 17482178690124) (lf 86569) (lf 86569)) (node (lf 25954185905) (lf 8950047768608812) (lf 25954185905) (lf 25954185905)) (node (lf 6489131342348980264) (lf 22295890956) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 207141) (lf 8177093504442430) (lf 207141) (lf 207141))) (node (node (lf 8199099917) (lf 12526294166544) (lf 8199099917) (lf 8199099917)) (node (lf 10354461197) (lf 14182002491450) (lf 10354461197) (lf 10354461197)) (node (lf 34288291535) (lf 6696735035905060) (lf 34288291535) (lf 34288291535)) (lf 217431))) (node (node (node (lf 44376713) (lf 24470383646) (lf 44376713) (lf 44376713)) (node (lf 32397157033) (lf 30089966622) (lf 32397157033) (lf 32397157033)) (node (lf 11970670340647506) (lf 8952251086848076) (lf 11970670340647506) (lf 11970670340647506)) (node (lf 66973367) (lf 8315629286219818) (lf 66973367) (lf 66973367))) (node (node (lf 93847) (lf 17066900647990) (lf 93847) (lf 93847)) (node (lf 65372857) (lf 8738940997632040) (lf 65372857) (lf 65372857)) (node (lf 120515) (lf 7330462296989704) (lf 120515) (lf 120515)) (node (lf 17345864257) (lf 8599304362041394) (lf 17345864257) (lf 17345864257))) (node (node (lf 14103628297) (lf 17072546181216) (lf 14103628297) (lf 14103628297)) (node (lf 5840189336398889988) (lf 8739903607184428) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 8741766846058664) (lf 16791205077004) (lf 8741766846058664) (lf 8741766846058664)) (lf 207153)) (node (node (lf 31856089765) (lf 7894512839983120) (lf 31856089765) (lf 31856089765)) (node (lf 6020685853485732934) (lf 17482160576570) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195230801) (lf 12254094320676) (lf 15195230801) (lf 15195230801)) (lf 209251))) (node (node (node (lf 73231) (lf 32263430174) (lf 73231) (lf 73231)) (node (lf 30702131) (lf 16519547359262) (lf 30702131) (lf 30702131)) (node (lf 25473621) (lf 17488066179156) (lf 25473621) (lf 25473621)) (node (lf 34559356649) (lf 8319477576945706) (lf 34559356649) (lf 34559356649))) (node (node (lf 25461265) (lf 13769684059712) (lf 25461265) (lf 25461265)) (node (lf 8740697655) (lf 17065010309160) (lf 8740697655) (lf 8740697655)) (node (lf 26511909) (lf 16373517940744) (lf 26511909) (lf 26511909)) (node (lf 34559353569) (lf 8176268065409080) (lf 34559353569) (lf 34559353569))) (node (node (lf 31317118601) (lf 14175560023056) (lf 31317118601) (lf 31317118601)) (node (lf 60657287) (lf 17479207777334) (lf 60657287) (lf 60657287)) (node (lf 12814616116631596) (lf 16248963387404) (lf 12814616116631596) (lf 12814616116631596)) (lf 211265)) (node (node (lf 50157223) (lf 14175561620496) (lf 50157223) (lf 50157223)) (node (lf 15187877449) (lf 8458018995867712) (lf 15187877449) (lf 15187877449)) (node (lf 32409244337) (lf 14315683870756) (lf 32409244337) (lf 32409244337)) (lf 218023)))) (node (node (node (node (lf 18106885) (lf 221567) (lf 18106885) (lf 18106885)) (node (lf 15183667757) (lf 22570618910) (lf 15183667757) (lf 15183667757)) (node (lf 28105874065) (lf 8742242753765440) (lf 28105874065) (lf 28105874065)) (node (lf 30729779) (lf 9023988852385828) (lf 30729779) (lf 30729779))) (node (node (lf 10876100105) (lf 23103042604) (lf 10876100105) (lf 10876100105)) (node (lf 24878337687) (lf 6415398032922664) (lf 24878337687) (lf 24878337687)) (node (lf 24422989) (lf 5992631513925640) (lf 24422989) (lf 24422989)) (node (lf 33355323) (lf 16378886649904) (lf 33355323) (lf 33355323))) (node (node (lf 10347921624810502) (lf 15420057501768) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 17331158585) (lf 23107499052) (lf 17331158585) (lf 17331158585)) (node (lf 64868007) (lf 12116652214284) (lf 64868007) (lf 64868007)) (node (lf 208141) (lf 16383181627452) (lf 208141) (lf 208141))) (node (node (lf 10492233063875594) (lf 6767238535206928) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 31329723081) (lf 8458429970553910) (lf 31329723081) (lf 31329723081)) (node (lf 12885191691914318) (lf 6274247689784356) (lf 12885191691914318) (lf 12885191691914318)) (lf 215375))) (node (node (node (lf 9291425160367108) (lf 26210248720) (lf 9291425160367108) (lf 9291425160367108)) (node (lf 50684585) (lf 24442858526) (lf 50684585) (lf 50684585)) (node (lf 32405562001) (lf 8741144315871304) (lf 32405562001) (lf 32405562001)) (node (lf 126583) (lf 16240104994854) (lf 126583) (lf 126583))) (node (node (lf 28097979023) (lf 17477875334188) (lf 28097979023) (lf 28097979023)) (node (lf 17068585) (lf 13766462829608) (lf 17068585) (lf 17068585)) (node (lf 54887) (lf 8174200038640648) (lf 54887) (lf 54887)) (node (lf 34426711230) (lf 13080607619122) (lf 34426711230) (lf 34426711230))) (node (node (lf 14103629349) (lf 30107549780) (lf 14103629349) (lf 14103629349)) (node (lf 25953923248) (lf 7895066353897516) (lf 25953923248) (lf 25953923248)) (node (lf 33481412297) (lf 22832763916) (lf 33481412297) (lf 33481412297)) (node (lf 202023) (lf 8389851421921360) (lf 202023) (lf 202023))) (node (node (lf 6588484109) (lf 8949356815739920) (lf 6588484109) (lf 6588484109)) (node (lf 14649952781) (lf 17068231524410) (lf 14649952781) (lf 14649952781)) (node (lf 8953355324476622) (lf 8385584908751908) (lf 8953355324476622) (lf 8953355324476622)) (lf 221531))) (node (node (node (lf 13766481744518) (lf 25812566046) (lf 13766481744518) (lf 13766481744518)) (node (lf 91699) (lf 13769684058142) (lf 91699) (lf 91699)) (node (lf 45591) (lf 15420836849742) (lf 45591) (lf 45591)) (node (lf 17345867369) (lf 12667216490538) (lf 17345867369) (lf 17345867369))) (node (node (lf 48574089) (lf 26222821434) (lf 48574089) (lf 48574089)) (node (lf 8202774059) (lf 7895065817026600) (lf 8202774059) (lf 8202774059)) (node (lf 100003) (lf 7330599735944200) (lf 100003) (lf 100003)) (node (lf 67501809) (lf 14318368225336) (lf 67501809) (lf 67501809))) (node (node (lf 14107824649) (lf 17074693664880) (lf 14107824649) (lf 14107824649)) (node (lf 15695473642178) (lf 17065547180076) (lf 15695473642178) (lf 15695473642178)) (node (lf 29153899) (lf 13081412923404) (lf 29153899) (lf 29153899)) (lf 219445)) (node (node (lf 31720821924) (lf 7191375148781584) (lf 31720821924) (lf 31720821924)) (node (lf 32132931215) (lf 32241657914) (lf 32132931215) (lf 32132931215)) (node (lf 17343762993) (lf 8597240898675748) (lf 17343762993) (lf 17343762993)) (lf 207209))) (node (node (node (lf 9501844199707654) (lf 34142485534) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 30700069) (lf 15420568410142) (lf 30700069) (lf 30700069)) (node (lf 31769177) (lf 8953905186140272) (lf 31769177) (lf 31769177)) (node (lf 34559355609) (lf 7330605104653360) (lf 34559355609) (lf 34559355609))) (node (node (lf 22051) (lf 14182024780864) (lf 22051) (lf 22051)) (node (lf 17062723127) (lf 8952246255009832) (lf 17062723127) (lf 17062723127)) (node (lf 61196965) (lf 8175849306094600) (lf 61196965) (lf 61196965)) (node (lf 9059871722946752) (lf 9023166903013432) (lf 9059871722946752) (lf 9059871722946752))) (node (node (lf 24874666633) (lf 17061789056016) (lf 24874666633) (lf 24874666633)) (node (lf 10890807817) (lf 13218589212726) (lf 10890807817) (lf 10890807817)) (node (lf 62248621) (lf 8314800894396430) (lf 62248621) (lf 62248621)) (lf 222127)) (node (node (lf 62750379) (lf 15412515350544) (lf 62750379) (lf 62750379)) (node (lf 15187877393) (lf 14044565116992) (lf 15187877393) (lf 15187877393)) (node (lf 32408720081) (lf 16789594470436) (lf 32408720081) (lf 32408720081)) (lf 211321))))) (node (node (node (node (node (lf 5639) (lf 219513) (lf 5639) (lf 5639)) (node (lf 62750351) (lf 8741136799678480) (lf 62750351) (lf 62750351)) (node (lf 13040392721) (lf 14182004071488) (lf 13040392721) (lf 13040392721)) (node (lf 34557252305) (lf 8598065532402724) (lf 34557252305) (lf 34557252305))) (node (node (lf 27821153927) (lf 13426111840296) (lf 27821153927) (lf 27821153927)) (node (lf 21181183848484) (lf 16520352668702) (lf 21181183848484) (lf 21181183848484)) (node (lf 65385161) (lf 12112894105608) (lf 65385161) (lf 65385161)) (node (lf 34559349465) (lf 6908804953305136) (lf 34559349465) (lf 34559349465))) (node (node (lf 91811) (lf 15419385626688) (lf 91811) (lf 91811)) (node (lf 17062194719) (lf 6767929488075820) (lf 17062194719) (lf 17062194719)) (node (lf 64342693) (lf 8599298724896776) (lf 64342693) (lf 64342693)) (node (lf 209815) (lf 15968447265852) (lf 209815) (lf 209815))) (node (node (lf 31319216777) (lf 6766963657297936) (lf 31319216777) (lf 31319216777)) (node (lf 5912387943877872648) (lf 7191380249055286) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32408705709) (lf 12663458394126) (lf 32408705709) (lf 32408705709)) (lf 206151))) (node (node (node (lf 37556871) (lf 11841665259536) (lf 37556871) (lf 37556871)) (node (lf 15183667729) (lf 12530044393502) (lf 15183667729) (lf 15183667729)) (node (lf 30253883025) (lf 7895344989902920) (lf 30253883025) (lf 30253883025)) (node (lf 33081648818) (lf 7330466323521574) (lf 33081648818) (lf 33081648818))) (node (node (lf 6581131785) (lf 14044990838828) (lf 6581131785) (lf 6581131785)) (node (lf 8668436978558102) (lf 7259822969346088) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 115297) (lf 6907425195051016) (lf 115297) (lf 115297)) (node (lf 125164) (lf 8316592164207664) (lf 125164) (lf 125164))) (node (node (lf 44387975) (lf 27423189068) (lf 44387975) (lf 44387975)) (node (lf 17070641) (lf 7050091661656108) (lf 17070641) (lf 17070641)) (node (lf 16267921961) (lf 13491046991884) (lf 16267921961) (lf 16267921961)) (node (lf 210195) (lf 17623358165052) (lf 210195) (lf 210195))) (node (node (lf 6588487205) (lf 7893138450438160) (lf 6588487205) (lf 6588487205)) (node (lf 8177644761352328) (lf 8741141899952182) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 63299307) (lf 8314941286140964) (lf 63299307) (lf 63299307)) (lf 211285))) (node (node (node (lf 9293627406684676) (lf 17064345530384) (lf 9293627406684676) (lf 9293627406684676)) (node (lf 63267473) (lf 15417615608862) (lf 63267473) (lf 63267473)) (node (lf 8459670569717904) (lf 8458432923343948) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 65400563) (lf 8389845784776742) (lf 65400563) (lf 65400563))) (node (node (lf 27963499150) (lf 13770115551286) (lf 27963499150) (lf 27963499150)) (node (lf 50688695) (lf 17477328729128) (lf 50688695) (lf 50688695)) (node (lf 117443) (lf 6907837511914504) (lf 117443) (lf 117443)) (node (lf 17347441265) (lf 17616110385202) (lf 17347441265) (lf 17347441265))) (node (node (lf 14107824679) (lf 33337176148) (lf 14107824679) (lf 14107824679)) (node (lf 99907) (lf 14041880762412) (lf 99907) (lf 99907)) (node (lf 33483510473) (lf 16378081334284) (lf 33483510473) (lf 33483510473)) (lf 199979)) (node (node (lf 8199096845) (lf 16512031159312) (lf 8199096845) (lf 8199096845)) (node (lf 54631108) (lf 16519547359290) (lf 54631108) (lf 54631108)) (node (lf 17343766121) (lf 6697147352768548) (lf 17343766121) (lf 17343766121)) (lf 217441))) (node (node (node (lf 10346570253) (lf 27431573534) (lf 10346570253) (lf 10346570253)) (node (lf 47802018) (lf 16518473613342) (lf 47802018) (lf 47802018)) (node (lf 111303) (lf 8742244632813646) (lf 111303) (lf 111303)) (node (lf 6777925770117435448) (lf 15965762910250) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 29039340680) (lf 32255041594) (lf 29039340680) (lf 29039340680)) (node (lf 11056284949046314) (lf 8458290652551208) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 27576901) (lf 7331012052807688) (lf 27576901) (lf 27576901)) (node (lf 34560926433) (lf 17616915691576) (lf 34560926433) (lf 34560926433))) (node (node (lf 22726658697) (lf 11564209945616) (lf 22726658697) (lf 22726658697)) (node (lf 19172871) (lf 8742240069410860) (lf 19172871) (lf 19172871)) (node (lf 62773995) (lf 31165806604) (lf 62773995) (lf 62773995)) (lf 217399)) (node (node (lf 62743211) (lf 8950593766330384) (lf 62743211) (lf 62743211)) (node (lf 31998184590) (lf 17074673999930) (lf 31998184590) (lf 31998184590)) (node (lf 6633810031208865840) (lf 8175440747327524) (lf 6633810031208865840) (lf 6633810031208865840)) (lf 209261)))) (node (node (node (node (lf 99975) (lf 213919) (lf 99975) (lf 99975)) (node (lf 16380783056014) (lf 8953892301238288) (lf 16380783056014) (lf 16380783056014)) (node (lf 15187874321) (lf 15418957801536) (lf 15187874321) (lf 15187874321)) (node (lf 9023792654438608) (lf 8317827504185380) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 74257) (lf 15419379335208) (lf 74257) (lf 74257)) (node (lf 8470160935) (lf 34124376094) (lf 8470160935) (lf 8470160935)) (node (lf 63069) (lf 14311925749768) (lf 63069) (lf 63069)) (node (lf 9024343486091448) (lf 8597654826151984) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 30781297317) (lf 17068653080640) (lf 30781297317) (lf 30781297317)) (node (lf 66944695) (lf 12530052262956) (lf 66944695) (lf 66944695)) (node (lf 29150759) (lf 9023160460562440) (lf 29150759) (lf 29150759)) (node (lf 201993) (lf 14319978842172) (lf 201993) (lf 201993))) (node (node (lf 8174891678910600) (lf 11564221485072) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31327621831) (lf 8950598866604086) (lf 31327621831) (lf 31327621831)) (node (lf 8460567284127916) (lf 16236883769358) (lf 8460567284127916) (lf 8460567284127916)) (lf 216393))) (node (node (node (lf 43851399) (lf 26210235408) (lf 43851399) (lf 43851399)) (node (lf 10703754299201552) (lf 14041878648862) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 28105347729) (lf 14183077813320) (lf 28105347729) (lf 28105347729)) (node (lf 16271067733) (lf 12666679619622) (lf 16271067733) (lf 16271067733))) (node (node (lf 10884489741) (lf 15416291016748) (lf 10884489741) (lf 10884489741)) (node (lf 94777) (lf 8737566608087080) (lf 94777) (lf 94777)) (node (lf 34418831568) (lf 8385168833792008) (lf 34418831568) (lf 34418831568)) (node (lf 6886012574028586078) (lf 8388197859500080) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 48057991) (lf 16520106008652) (lf 48057991) (lf 48057991)) (node (lf 17331155505) (lf 7894516598079532) (lf 17331155505) (lf 17331155505)) (node (lf 16267907625) (lf 16377276024844) (lf 16267907625) (lf 16267907625)) (node (lf 198949) (lf 17624163474492) (lf 198949) (lf 198949))) (node (node (lf 8199099941) (lf 12526287350800) (lf 8199099941) (lf 8199099941)) (node (lf 28088907) (lf 8953897401511990) (lf 28088907) (lf 28088907)) (node (lf 66970351) (lf 6274522567693348) (lf 66970351) (lf 66970351)) (lf 221525))) (node (node (node (lf 44372615) (lf 26216517662) (lf 44372615) (lf 44372615)) (node (lf 32397157037) (lf 25786610718) (lf 32397157037) (lf 32397157037)) (node (lf 42515) (lf 17482160580684) (lf 42515) (lf 42515)) (node (lf 66973427) (lf 6697148158074922) (lf 66973427) (lf 66973427))) (node (node (lf 77335) (lf 15419383005238) (lf 77335) (lf 77335)) (node (lf 65368759) (lf 13216710164520) (lf 65368759) (lf 65368759)) (node (lf 118467) (lf 6274931126460424) (lf 118467) (lf 118467)) (node (lf 17347437121) (lf 8177091893829682) (lf 17347437121) (lf 17347437121))) (node (node (lf 14105727525) (lf 16522781974624) (lf 14105727525) (lf 14105727525)) (node (lf 100933) (lf 8950872402335788) (lf 100933) (lf 100933)) (node (lf 8742248285587656) (lf 13080339177484) (lf 8742248285587656) (lf 8742248285587656)) (lf 198961)) (node (node (lf 23801976485) (lf 7190825392963600) (lf 23801976485) (lf 23801976485)) (node (lf 106063) (lf 27402475578) (lf 106063) (lf 106063)) (node (lf 17343766065) (lf 8597103459721252) (lf 17343766065) (lf 17343766065)) (lf 200035))) (node (node (node (lf 9434640309819914) (lf 30107549726) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 14968357) (lf 14183076237342) (lf 14968357) (lf 14968357)) (node (lf 102039) (lf 17484844941396) (lf 102039) (lf 102039)) (node (lf 6777925769845846072) (lf 17615036643370) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 17055249) (lf 34134096954) (lf 17055249) (lf 17055249)) (node (lf 17070637) (lf 8739903070313512) (lf 17070637) (lf 17070637)) (node (lf 28625445) (lf 14311925774344) (lf 28625445) (lf 28625445)) (node (lf 67494625) (lf 8598068216757304) (lf 67494625) (lf 67494625))) (node (node (lf 31319216807) (lf 13213483678736) (lf 31319216807) (lf 31319216807)) (node (lf 52792967) (lf 14043220833334) (lf 52792967) (lf 52792967)) (node (lf 12814822679300172) (lf 34393323532) (lf 12814822679300172) (lf 12814822679300172)) (lf 220475)) (node (node (lf 50160271) (lf 8458287431325712) (lf 50160271) (lf 50160271)) (node (lf 15187877453) (lf 7261750335934528) (lf 15187877453) (lf 15187877453)) (node (lf 32409246385) (lf 9019865683750948) (lf 32409246385) (lf 32409246385)) (lf 211313)))) (node (node (node (node (lf 18092549) (lf 215423) (lf 18092549) (lf 18092549)) (node (lf 6588486161) (lf 13216704909342) (lf 6588486161) (lf 6588486161)) (node (lf 28105874121) (lf 8459668263321664) (lf 28105874121) (lf 28105874121)) (node (lf 9023792653377712) (lf 9023164218658852) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 10876100109) (lf 12530072972332) (lf 10876100109) (lf 10876100109)) (node (lf 25684176551) (lf 17074673999902) (lf 25684176551) (lf 25684176551)) (node (lf 12182189159523402) (lf 7328125834763272) (lf 12182189159523402) (lf 12182189159523402)) (node (lf 9024343214502072) (lf 14317294483504) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 30645766818) (lf 14183106911304) (lf 30645766818) (lf 30645766818)) (node (lf 17331158589) (lf 8949360573836332) (lf 17331158589) (lf 17331158589)) (node (lf 61197991) (lf 16236883745804) (lf 61197991) (lf 61197991)) (node (lf 199949) (lf 17618526308412) (lf 199949) (lf 199949))) (node (node (lf 87595) (lf 8948394743058448) (lf 87595) (lf 87595)) (node (lf 28104297097) (lf 8950873744513078) (lf 28104297097) (lf 28104297097)) (node (lf 15195754063) (lf 8389842563551246) (lf 15195754063) (lf 15195754063)) (lf 216397))) (node (node (node (lf 70153) (lf 14044983498768) (lf 70153) (lf 70153)) (node (lf 50684589) (lf 16515789248542) (lf 50684589) (lf 50684589)) (node (lf 32405562057) (lf 16519547365448) (lf 32405562057) (lf 32405562057)) (node (lf 65399539) (lf 13491315439654) (lf 65399539) (lf 65399539))) (node (node (lf 21258769) (lf 16518892019756) (lf 21258769) (lf 21258769)) (node (lf 8739122729) (lf 7893828866436136) (lf 8739122729) (lf 8739122729)) (node (lf 34418831568) (lf 6274243931687944) (lf 34418831568) (lf 34418831568)) (node (lf 6885977045520137278) (lf 8386548860481586) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 6587436581) (lf 15420862808142) (lf 6587436581) (lf 6587436581)) (node (lf 34544647865) (lf 7191378906877996) (lf 34544647865) (lf 34544647865)) (node (lf 6489413298765205544) (lf 12117457523724) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 208165) (lf 8600955240108094) (lf 208165) (lf 208165))) (node (node (lf 14645746219) (lf 7893825645210640) (lf 14645746219) (lf 14645746219)) (node (lf 14651005509) (lf 25791856698) (lf 14651005509) (lf 14651005509)) (node (lf 66969319) (lf 7330053738222628) (lf 66969319) (lf 66969319)) (lf 218455))) (node (node (node (lf 52765321) (lf 26220194846) (lf 52765321) (lf 52765321)) (node (lf 32392958609) (lf 32241644574) (lf 32392958609) (lf 32392958609)) (node (lf 11970669802988612) (lf 8742244364378188) (lf 11970669802988612) (lf 11970669802988612)) (node (lf 64868023) (lf 9019316733239338) (lf 64868023) (lf 64868023))) (node (node (lf 48049799) (lf 17068650459190) (lf 48049799) (lf 48049799)) (node (lf 65368745) (lf 8950047231737896) (lf 65368745) (lf 65368745)) (node (lf 120483) (lf 8174887233413128) (lf 120483) (lf 120483)) (node (lf 17345856065) (lf 9023990731434034) (lf 17345856065) (lf 17345856065))) (node (node (lf 7663276553) (lf 17484854656096) (lf 7663276553) (lf 7663276553)) (node (lf 5840189336935760900) (lf 8951009841290284) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8742248285573288) (lf 17615841943564) (lf 8742248285573288) (lf 8742248285573288)) (lf 208177)) (node (node (lf 23667758244) (lf 8457462797598736) (lf 23667758244) (lf 23667758244)) (node (lf 6020121941324106766) (lf 27670912058) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15195230769) (lf 6697284791723044) (lf 15195230769) (lf 15195230769)) (lf 199017))) (node (node (node (lf 10611335695) (lf 33328787486) (lf 10611335695) (lf 10611335695)) (node (lf 30696997) (lf 17069305270302) (lf 30696997) (lf 30696997)) (node (lf 23374409) (lf 8742247048732768) (lf 23374409) (lf 23374409)) (node (lf 34559356601) (lf 9023439901874218) (lf 34559356601) (lf 34559356601))) (node (node (lf 38679904272) (lf 13770118172736) (lf 38679904272) (lf 38679904272)) (node (lf 8740697631) (lf 17477328742440) (lf 8740697631) (lf 8740697631)) (node (lf 62247653) (lf 16785836374024) (lf 62247653) (lf 62247653)) (node (lf 34559353537) (lf 9020693001832504) (lf 34559353537) (lf 34559353537))) (node (node (lf 24876765861) (lf 19349388304) (lf 24876765861) (lf 24876765861)) (node (lf 8106588688450694) (lf 7050093003833398) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 12814822677714988) (lf 17623895037964) (lf 12814822677714988) (lf 12814822677714988)) (lf 215361)) (node (node (lf 44912271) (lf 7895474912664592) (lf 44912271) (lf 44912271)) (node (lf 10892382737) (lf 8739493974675520) (lf 10892382737) (lf 10892382737)) (node (lf 34557255377) (lf 15964957603876) (lf 34557255377) (lf 34557255377)) (lf 219505)))) (node (node (node (node (lf 69127) (lf 30115938339) (lf 69127) (lf 69127)) (node (lf 15179471377) (lf 15415736553502) (lf 15179471377) (lf 15179471377)) (node (lf 30253883081) (lf 8953348987871296) (lf 30253883081) (lf 30253883081)) (node (lf 6669628066400871474) (lf 11704606938150) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 12853775) (lf 13217267744812) (lf 12853775) (lf 12853775)) (node (lf 33200369319) (lf 11842313803816) (lf 33200369319) (lf 33200369319)) (node (lf 49759) (lf 6203737748031496) (lf 49759) (lf 49759)) (node (lf 67496685) (lf 16791205083184) (lf 67496685) (lf 67496685))) (node (node (lf 10351222039006754) (lf 16519569137736) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 17071665) (lf 15416273433644) (lf 17071665) (lf 17071665)) (node (lf 60657319) (lf 12254091692044) (lf 60657319) (lf 60657319)) (node (lf 197903) (lf 16795500060732) (lf 197903) (lf 197903))) (node (node (lf 5372024290913567754) (lf 7048713514014736) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31327621769) (lf 15417615624246) (lf 31327621769) (lf 31327621769)) (node (lf 12886153900119118) (lf 6485353923890212) (lf 12886153900119118) (lf 12886153900119118)) (lf 216399))) (node (node (node (lf 9293624183622660) (lf 15415078076432) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 46486161) (lf 13218583964702) (lf 46486161) (lf 46486161)) (node (lf 8459670569720008) (lf 8952250549977160) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 33354359) (lf 16377544472614) (lf 33354359) (lf 33354359))) (node (node (lf 28097979017) (lf 17480964701228) (lf 28097979017) (lf 28097979017)) (node (lf 31752761) (lf 14041341785128) (lf 31752761) (lf 31752761)) (node (lf 6381115388755739682) (lf 8314937528044552) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34426707134) (lf 13492926052402) (lf 34426707134) (lf 34426707134))) (node (node (lf 7663276583) (lf 30115938388) (lf 7663276583) (lf 7663276583)) (node (lf 17618139967664) (lf 8458016311513132) (lf 17618139967664) (lf 17618139967664)) (node (lf 33481412265) (lf 13079533868044) (lf 33481412265) (lf 33481412265)) (node (lf 207143) (lf 8600957656027216) (lf 207143) (lf 207143))) (node (node (lf 14642600485) (lf 13213483693072) (lf 14642600485) (lf 14642600485)) (node (lf 5984586550283113540) (lf 17480549957690) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 123505) (lf 9018903611069476) (lf 123505) (lf 123505)) (lf 207763))) (node (node (node (lf 3938827) (lf 26222821406) (lf 3938827) (lf 3938827)) (node (lf 15494707) (lf 14044563013662) (lf 15494707) (lf 15494707)) (node (lf 60999) (lf 17482429016142) (lf 60999) (lf 60999)) (node (lf 17345866345) (lf 9019866489057322) (lf 17345866345) (lf 17345866345))) (node (node (lf 94857) (lf 27423184954) (lf 94857) (lf 94857)) (node (lf 8471209515) (lf 8458015774642216) (lf 8471209515) (lf 8471209515)) (node (lf 8530729332999330) (lf 8175024672367624) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 67501793) (lf 15967641958456) (lf 67501793) (lf 67501793))) (node (node (lf 5335924988247821348) (lf 17487002139760) (lf 5335924988247821348) (lf 5335924988247821348)) (node (lf 30654171842) (lf 17477865613356) (lf 30654171842) (lf 30654171842)) (node (lf 28628523) (lf 16242520911884) (lf 28628523) (lf 28628523)) (lf 220469)) (node (node (lf 31721609892) (lf 7261743893483536) (lf 31721609892) (lf 31721609892)) (node (lf 31998451398) (lf 34124376122) (lf 31998451398) (lf 31998451398)) (node (lf 15194169905) (lf 9019453366887460) (lf 15194169905) (lf 15194169905)) (lf 209257))) (node (node (node (lf 9505142734590982) (lf 11842341328936) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 30702117) (lf 16520084232222) (lf 30702117) (lf 30702117)) (node (lf 31765065) (lf 34393335356) (lf 31765065) (lf 31765065)) (node (lf 34559355577) (lf 8597242509288496) (lf 34559355577) (lf 34559355577))) (node (node (lf 26147) (lf 14182435036224) (lf 26147) (lf 26147)) (node (lf 17062723103) (lf 8742239532539944) (lf 17062723103) (lf 17062723103)) (node (lf 64346853) (lf 7331836686534664) (lf 64346853) (lf 64346853)) (node (lf 199555) (lf 8601229312710712) (lf 199555) (lf 199555))) (node (node (lf 31321313957) (lf 17474107489296) (lf 31321313957) (lf 31321313957)) (node (lf 14112033289) (lf 7894517940256822) (lf 14112033289) (lf 14112033289)) (node (lf 63298277) (lf 11426507803662) (lf 63298277) (lf 63298277)) (lf 200005)) (node (node (lf 62740111) (lf 16512031172624) (lf 62740111) (lf 62740111)) (node (lf 13040392777) (lf 7895343916161088) (lf 13040392777) (lf 13040392777)) (node (lf 32408720049) (lf 17614231336996) (lf 32408720049) (lf 32408720049)) (lf 213369))))) (node (node (node (node (node (lf 34311) (lf 221561) (lf 34311) (lf 34311)) (node (lf 13080367549582) (lf 8952243033784336) (lf 13080367549582) (lf 13080367549582)) (node (lf 15187876369) (lf 7895481355115584) (lf 15187876369) (lf 15187876369)) (node (lf 34557252273) (lf 9020278000614436) (lf 34557252273) (lf 34557252273))) (node (node (lf 54338191) (lf 13770111881256) (lf 54338191) (lf 54338191)) (node (lf 93751) (lf 30089979934) (lf 93751) (lf 93751)) (node (lf 111305) (lf 18269345800) (lf 111305) (lf 111305)) (node (lf 34559349433) (lf 7331017421516848) (lf 34559349433) (lf 34559349433))) (node (node (lf 84517) (lf 16518487007296) (lf 84517) (lf 84517)) (node (lf 50691767) (lf 7049404466883628) (lf 50691767) (lf 50691767)) (node (lf 60132005) (lf 9021511193108488) (lf 60132005) (lf 60132005)) (node (lf 220075) (lf 16243326221372) (lf 220075) (lf 220075))) (node (node (lf 31321313929) (lf 7048438636105744) (lf 31321313929) (lf 31321313929)) (node (lf 5912387943877871624) (lf 13768345030710) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62245581) (lf 13488094214158) (lf 62245581) (lf 62245581)) (lf 211273))) (node (node (node (lf 43848327) (lf 13423421184016) (lf 43848327) (lf 43848327)) (node (lf 10700453749739536) (lf 23100676126) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 32401366673) (lf 8458294947518536) (lf 32401366673) (lf 32401366673)) (node (lf 125557) (lf 8174891259944998) (lf 125557) (lf 125557))) (node (node (lf 10876099081) (lf 14179340426284) (lf 10876099081) (lf 10876099081)) (node (lf 8668024526163094) (lf 11842320619560) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 33866329) (lf 7329637663262728) (lf 33866329) (lf 33866329)) (node (lf 67234028) (lf 8598067143015472) (lf 67234028) (lf 67234028))) (node (node (lf 60641959) (lf 27431577676) (lf 60641959) (lf 60641959)) (node (lf 17331157553) (lf 7190829151060012) (lf 17331157553) (lf 17331157553)) (node (lf 16270021193) (lf 14315683858444) (lf 16270021193) (lf 16270021193)) (node (lf 210207) (lf 16386939738172) (lf 210207) (lf 210207))) (node (node (lf 8200149547) (lf 8456088408053776) (lf 8200149547) (lf 8200149547)) (node (lf 8177645701663880) (lf 8952248134058038) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 34288819943) (lf 8385310030842916) (lf 34288819943) (lf 34288819943)) (lf 212309))) (node (node (node (lf 38081159) (lf 17068640497680) (lf 38081159) (lf 38081159)) (node (lf 25950509737) (lf 16517131430942) (lf 25950509737) (lf 25950509737)) (node (lf 8459670569193616) (lf 15420568414284) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 66974455) (lf 9023164487094310) (lf 66974455) (lf 66974455))) (node (node (lf 14317311564936) (lf 14044993460278) (lf 14317311564936) (lf 14317311564936)) (node (lf 33470902967) (lf 7050091124785192) (lf 33470902967) (lf 33470902967)) (node (lf 117411) (lf 7330049980126216) (lf 117411) (lf 117411)) (node (lf 17347441249) (lf 7331430006815794) (lf 17347441249) (lf 17347441249))) (node (node (lf 14103629321) (lf 34124376099) (lf 14103629321) (lf 14103629321)) (node (lf 35395) (lf 7895341231806508) (lf 35395) (lf 35395)) (node (lf 33483510441) (lf 17615036634124) (lf 33483510441) (lf 33483510441)) (lf 203051)) (node (node (lf 14645746213) (lf 17061789070352) (lf 14645746213) (lf 14645746213)) (node (lf 61972685) (lf 17069305270330) (lf 61972685) (lf 61972685)) (node (lf 15195755089) (lf 7330466055086116) (lf 15195755089) (lf 15195755089)) (lf 218465))) (node (node (node (lf 9432437527680004) (lf 27700010014) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 32528492194) (lf 17068231524382) (lf 32528492194) (lf 32528492194)) (node (lf 126681) (lf 8953350866919502) (lf 126681) (lf 126681)) (node (lf 6777925770117427256) (lf 16240641865770) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 8138255) (lf 32263430202) (lf 8138255) (lf 8138255)) (node (lf 17070651) (lf 8739765631359016) (lf 17070651) (lf 17070651)) (node (lf 27576869) (lf 8316174478635016) (lf 27576869) (lf 27576869)) (node (lf 67498737) (lf 7331430812122168) (lf 67498737) (lf 67498737))) (node (node (lf 31317118629) (lf 11839088901136) (lf 31317118629) (lf 31317118629)) (node (lf 5876288089845695494) (lf 8953346303516716) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62248619) (lf 31703726092) (lf 62248619) (lf 62248619)) (lf 219447)) (node (node (lf 50160295) (lf 7262018771392528) (lf 50160295) (lf 50160295)) (node (lf 107089) (lf 17486992433210) (lf 107089) (lf 107089)) (node (lf 6633810030940430384) (lf 8316178236731428) (lf 6633810030940430384) (lf 6633810030940430384)) (lf 197999)))) (node (node (node (node (lf 50939014) (lf 210303) (lf 50939014) (lf 50939014)) (node (lf 16380781481102) (lf 11842310131742) (lf 16380781481102) (lf 16380781481102)) (node (lf 15192072721) (lf 16518473623616) (lf 15192072721) (lf 15192072721)) (node (lf 9023792654438576) (lf 8599302482993188) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 2285640201) (lf 16518890971176) (lf 2285640201) (lf 2285640201)) (node (lf 5588619561984091158) (lf 16522768597022) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 42571) (lf 16236078438408) (lf 42571) (lf 42571)) (node (lf 9024343486083256) (lf 9019867294363696) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 23129574050) (lf 17480559688768) (lf 23129574050) (lf 23129574050)) (node (lf 34141732534) (lf 7893829403307052) (lf 34141732534) (lf 34141732534)) (node (lf 62771943) (lf 11289062546444) (lf 62771943) (lf 62771943)) (node (lf 206089) (lf 15969252575292) (lf 206089) (lf 206089))) (node (node (lf 8175441434724488) (lf 7892863572529168) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 31325523593) (lf 14043222939702) (lf 31325523593) (lf 31325523593)) (node (lf 122479) (lf 17611278546958) (lf 122479) (lf 122479)) (lf 211277))) (node (node (node (lf 43855495) (lf 13216054804496) (lf 43855495) (lf 43855495)) (node (lf 10703754299199504) (lf 14179318126622) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 32405562061) (lf 7895482428857416) (lf 32405562061) (lf 32405562061)) (node (lf 31779429) (lf 8175441015762982) (lf 31779429) (lf 31779429))) (node (node (lf 12853769) (lf 15416273438252) (lf 12853769) (lf 12853769)) (node (lf 17068599) (lf 8948672842192936) (lf 17068599) (lf 17068599)) (node (lf 59093200) (lf 8596275067897864) (lf 59093200) (lf 59093200)) (node (lf 6886012574028577854) (lf 9021516561817648) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 60649127) (lf 17069853438028) (lf 60649127) (lf 60649127)) (node (lf 33849905) (lf 8457466555695148) (lf 33849905) (lf 33849905)) (node (lf 6489413298765219912) (lf 16789594458124) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 199973) (lf 17624968783932) (lf 199973) (lf 199973))) (node (node (lf 6051088909) (lf 6767925729979408) (lf 6051088909) (lf 6051088909)) (node (lf 105037) (lf 13769684058170) (lf 105037) (lf 105037)) (node (lf 63299279) (lf 6485628801799204) (lf 63299279) (lf 63299279)) (lf 210263))) (node (node (node (lf 52761223) (lf 23128201246) (lf 52761223) (lf 52761223)) (node (lf 32392960657) (lf 26862449694) (lf 32392960657) (lf 32392960657)) (node (lf 6128983214411523140) (lf 8459669873934412) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64874167) (lf 6908254392180778) (lf 64874167) (lf 64874167))) (node (node (lf 14433815) (lf 16517144830006) (lf 14433815) (lf 14433815)) (node (lf 50688681) (lf 7894516061208616) (lf 50688681) (lf 50688681)) (node (lf 118435) (lf 12112897269768) (lf 118435) (lf 118435)) (node (lf 17347428929) (lf 8317829383233586) (lf 17347428929) (lf 17347428929))) (node (node (lf 7661177353) (lf 16522790363232) (lf 7661177353) (lf 7661177353)) (node (lf 11428729413) (lf 7895478670761004) (lf 11428729413) (lf 11428729413)) (node (lf 8742248285587624) (lf 15966568210444) (lf 8742248285587624) (lf 8742248285587624)) (lf 201009)) (node (node (lf 31856089771) (lf 7261194137665552) (lf 31856089771) (lf 31856089771)) (node (lf 10892381711) (lf 15420568410170) (lf 10892381711) (lf 10892381711)) (node (lf 15195742769) (lf 9019315927932964) (lf 15195742769) (lf 15195742769)) (lf 202083))) (node (node (node (lf 9434640309031940) (lf 30115938334) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 30700083) (lf 26865602590) (lf 30700083) (lf 30700083)) (node (lf 126615) (lf 17074673999956) (lf 126615) (lf 126615)) (node (lf 34559356661) (lf 8316591358901290) (lf 34559356661) (lf 34559356661))) (node (node (lf 25443857) (lf 13769684058147) (lf 25443857) (lf 25443857)) (node (lf 21723960603692) (lf 15415736576040) (lf 21723960603692) (lf 21723960603692)) (node (lf 30722629) (lf 15961199507464) (lf 30722629) (lf 30722629)) (node (lf 67494593) (lf 9020280684969016) (lf 67494593) (lf 67494593))) (node (node (lf 24874667657) (lf 13763241589776) (lf 24874667657) (lf 24874667657)) (node (lf 60661447) (lf 24449676342) (lf 60661447) (lf 60661447)) (node (lf 12814822679300140) (lf 16243326221324) (lf 12814822679300140) (lf 12814822679300140)) (lf 198973)) (node (node (lf 62750385) (lf 8739762410133520) (lf 62750385) (lf 62750385)) (node (lf 10892384785) (lf 13769687208000) (lf 10892384785) (lf 10892384785)) (node (lf 34557255401) (lf 13078728570916) (lf 34557255401) (lf 34557255401)) (lf 215409)))) (node (node (node (node (lf 9705989) (lf 217471) (lf 9705989) (lf 9705989)) (node (lf 15179471401) (lf 13766462820382) (lf 15179471401) (lf 15179471401)) (node (lf 30253883085) (lf 8741143242129472) (lf 30253883085) (lf 30253883085)) (node (lf 9023792384942256) (lf 8601226628356132) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 4464137) (lf 13424770706476) (lf 4464137) (lf 4464137)) (node (lf 25684176535) (lf 17486992433182) (lf 25684176535) (lf 25684176535)) (node (lf 25475669) (lf 8172550771186696) (lf 25475669) (lf 25475669)) (node (lf 33355379) (lf 15966568216624) (lf 33355379) (lf 33355379))) (node (node (lf 30646815394) (lf 26894706760) (lf 30646815394) (lf 30646815394)) (node (lf 8740696625) (lf 13217241789484) (lf 8740696625) (lf 8740696625)) (node (lf 64872167) (lf 11429454825484) (lf 64872167) (lf 64872167)) (node (lf 203021) (lf 15970863194172) (lf 203021) (lf 203021))) (node (node (lf 10488934528992266) (lf 6415394811697168) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 31329718981) (lf 14180661894198) (lf 31329718981) (lf 31329718981)) (node (lf 17075330639) (lf 5992772710976548) (lf 17075330639) (lf 17075330639)) (lf 210255))) (node (node (node (lf 9808646661) (lf 14182422453264) (lf 9808646661) (lf 9808646661)) (node (lf 46488209) (lf 17065547159582) (lf 46488209) (lf 46488209)) (node (lf 30253879953) (lf 17481623709768) (lf 30253879953) (lf 30253879953)) (node (lf 65399525) (lf 14315952306214) (lf 65399525) (lf 65399525))) (node (node (lf 23794622089) (lf 17065558470700) (lf 23794622089) (lf 23794622089)) (node (lf 16257413687) (lf 8738253802859560) (lf 16257413687) (lf 16257413687)) (node (lf 52837) (lf 11425702497288) (lf 52837) (lf 52837)) (node (lf 34560925375) (lf 8597655094587442) (lf 34560925375) (lf 34560925375))) (node (node (lf 7661178405) (lf 17070121873486) (lf 7661178405) (lf 7661178405)) (node (lf 34544647857) (lf 7261747651579948) (lf 34544647857) (lf 34544647857)) (node (lf 6489413298764681256) (lf 12254897001484) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 197927) (lf 8177094309748804) (lf 197927) (lf 197927))) (node (node (lf 14641550861) (lf 8456775602826256) (lf 14641550861) (lf 14641550861)) (node (lf 10891856397) (lf 15418957791290) (lf 10891856397) (lf 10891856397)) (node (lf 62770895) (lf 8174478674646052) (lf 62770895) (lf 62770895)) (lf 210267))) (node (node (node (lf 27022140041) (lf 42759198) (lf 27022140041) (lf 27022140041)) (node (lf 32397157009) (lf 33317483550) (lf 32397157009) (lf 32397157009)) (node (lf 45639) (lf 8953350598484044) (lf 45639) (lf 45639)) (node (lf 8953906156129462) (lf 12254899627050) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 77449) (lf 17479217511478) (lf 77449) (lf 77449)) (node (lf 17068248624296) (lf 7191378370007080) (lf 17068248624296) (lf 17068248624296)) (node (lf 124611) (lf 9019312169836552) (lf 124611) (lf 124611)) (node (lf 17343758913) (lf 13081412925496) (lf 17343758913) (lf 17343758913))) (node (node (lf 14107828777) (lf 17484863044704) (lf 14107828777) (lf 14107828777)) (node (lf 30789702341) (lf 15416273446956) (lf 30789702341) (lf 30789702341)) (node (lf 8742248285049000) (lf 23906509836) (lf 8742248285049000) (lf 8742248285049000)) (lf 211253)) (node (node (lf 16241464267940) (lf 8738937776406544) (lf 16241464267940) (lf 16241464267940)) (node (lf 6020685853485732878) (lf 15420836846650) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195218481) (lf 8175028430464036) (lf 15195218481) (lf 15195218481)) (lf 201065))) (node (node (node (lf 10611334667) (lf 33337176094) (lf 10611334667) (lf 10611334667)) (node (lf 16020005) (lf 17481623703582) (lf 16020005) (lf 16020005)) (node (lf 31765077) (lf 8953353282838624) (lf 31765077) (lf 31765077)) (node (lf 33485083321) (lf 12255704933424) (lf 33485083321) (lf 33485083321))) (node (node (lf 18979) (lf 14044585826368) (lf 18979) (lf 18979)) (node (lf 17062723131) (lf 8459665042096168) (lf 17062723131) (lf 17062723131)) (node (lf 64344805) (lf 17610473240584) (lf 64344805) (lf 64344805)) (node (lf 34559345345) (lf 8177092699136056) (lf 34559345345) (lf 34559345345))) (node (node (lf 23800924809) (lf 15412515322896) (lf 23800924809) (lf 23800924809)) (node (lf 102985) (lf 7190830493237302) (lf 102985) (lf 102985)) (node (lf 63298283) (lf 11289068849166) (lf 63298283) (lf 63298283)) (lf 217409)) (node (node (lf 62740135) (lf 8458424870280208) (lf 62740135) (lf 62740135)) (node (lf 15192072783) (lf 8950600208781376) (lf 15192072783) (lf 15192072783)) (node (lf 32409232049) (lf 16239836559396) (lf 32409232049) (lf 32409232049)) (lf 212339)))) (node (node (node (node (lf 3936775) (lf 26210221072) (lf 3936775) (lf 3936775)) (node (lf 8737018385) (lf 16515252375582) (lf 8737018385) (lf 8737018385)) (node (lf 32401366729) (lf 8953898743689280) (lf 32401366729) (lf 32401366729)) (node (lf 64875251) (lf 6486041387098150) (lf 64875251) (lf 64875251))) (node (node (lf 21242383) (lf 13426112888876) (lf 21242383) (lf 21242383)) (node (lf 33201942195) (lf 6767241756432424) (lf 33201942195) (lf 33201942195)) (node (lf 48719) (lf 6274106492733448) (lf 48719) (lf 48719)) (node (lf 67234028) (lf 17615841949744) (lf 67234028) (lf 67234028))) (node (node (lf 10351220159693830) (lf 17069324955720) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 17331158577) (lf 16515789255724) (lf 17331158577) (lf 17331158577)) (node (lf 8671741968485542) (lf 12666410125324) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 200975) (lf 17620136927292) (lf 200975) (lf 200975))) (node (node (lf 10492234942923786) (lf 7189451003418640) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8177645701663940) (lf 16517131446326) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12886153900117070) (lf 11429460593700) (lf 12886153900117070) (lf 12886153900117070)) (lf 218447))) (node (node (node (lf 4758337232222555140) (lf 15419373043728) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 63267497) (lf 13768341875742) (lf 63267497) (lf 63267497)) (node (lf 7895689420968080) (lf 8742243827507272) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 31780407) (lf 17614499772454) (lf 31780407) (lf 31780407))) (node (node (lf 23660403848) (lf 24470385718) (lf 23660403848) (lf 23660403848)) (node (lf 31748649) (lf 15415736562728) (lf 31748649) (lf 31748649)) (node (lf 118501) (lf 8385306272746504) (lf 118501) (lf 118501)) (node (lf 17626476174526) (lf 16241715607602) (lf 17626476174526) (lf 17626476174526))) (node (node (lf 6587436553) (lf 32255041620) (lf 6587436553) (lf 6587436553)) (node (lf 34410429624) (lf 8739491290320940) (lf 34410429624) (lf 34410429624)) (node (lf 33483510501) (lf 14316489167884) (lf 33483510501) (lf 33483510501)) (node (lf 208167) (lf 9023170124238928) (lf 208167) (lf 208167))) (node (node (lf 8200149517) (lf 14038120559632) (lf 8200149517) (lf 8200149517)) (node (lf 5984022775292528652) (lf 14045636759610) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 15195757161) (lf 6274934884556836) (lf 15195757161) (lf 15195757161)) (lf 211297))) (node (node (node (lf 11278859) (lf 26886311966) (lf 11278859) (lf 11278859)) (node (lf 30174771) (lf 14182002491422) (lf 30174771) (lf 30174771)) (node (lf 36375) (lf 8459670142369870) (lf 36375) (lf 36375)) (node (lf 16271069753) (lf 13079533877290) (lf 16271069753) (lf 16271069753))) (node (node (lf 111241) (lf 51161146) (lf 111241) (lf 111241)) (node (lf 11052161512006698) (lf 8739490753450024) (lf 11052161512006698) (lf 11052161512006698)) (node (lf 117349) (lf 8597237140579336) (lf 117349) (lf 117349)) (node (lf 67501761) (lf 16242520913976) (lf 67501761) (lf 67501761))) (node (node (lf 5335924988247821320) (lf 17487010528368) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 30655220418) (lf 8459665578967084) (lf 30655220418) (lf 30655220418)) (node (lf 29152811) (lf 25517651980) (lf 29152811) (lf 29152811)) (lf 210231)) (node (node (lf 46487207) (lf 13763244757008) (lf 46487207) (lf 46487207)) (node (lf 27971652750) (lf 16522768597050) (lf 27971652750) (lf 27971652750)) (node (lf 17343750705) (lf 12666411184164) (lf 17343750705) (lf 17343750705)) (lf 199021))) (node (node (node (lf 9505144613903882) (lf 13423427475496) (lf 9505144613903882) (lf 9505144613903882)) (node (lf 21173666604068) (lf 17069842143262) (lf 21173666604068) (lf 21173666604068)) (node (lf 59093705) (lf 34393341500) (lf 59093705) (lf 59093705)) (node (lf 33484559065) (lf 9019454977500208) (lf 33484559065) (lf 33484559065))) (node (node (lf 84643) (lf 25812576320) (lf 84643) (lf 84643)) (node (lf 8471211551) (lf 8953345766645800) (lf 8471211551) (lf 8471211551)) (node (lf 62245573) (lf 8316999112361992) (lf 62245573) (lf 62245573)) (node (lf 201607) (lf 9023991536740408) (lf 201607) (lf 201607))) (node (node (lf 31317117577) (lf 6063276210278416) (lf 31317117577) (lf 31317117577)) (node (lf 14114132489) (lf 8457467897872438) (lf 14114132489) (lf 14114132489)) (node (lf 32408718029) (lf 11701385712654) (lf 32408718029) (lf 32408718029)) (lf 202053)) (node (node (lf 50155151) (lf 17061789083664) (lf 50155151) (lf 50155151)) (node (lf 15187876425) (lf 8458293873776704) (lf 15187876425) (lf 15187876425)) (node (lf 34557254353) (lf 7331428127767588) (lf 34557254353) (lf 34557254353)) (lf 214393))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37b89617e1c70e7e0cf4e4068f117dfd01a4095f6f2409f6d7deca1e35c5f773238a7226e8b4635c5f7331a8c6e26e4e533e48e517dbcdd22585f6b3e38f924025f674088ee5085c0360854e6f01f8e6e4048e117d8ca3a28d88e1018c20228e80617d7c9ea2a75f5b27a8b197d5c1220345f0f2fe89ea28a82da2a75f0b0829f0d7c1cabe7bcc0c20cd5a0f27e8d41681c68e1dd86a93c0cf7a3c0597309d997137ecb7e37e59fb1b6801d67cc0be03744cf08284cd672c0ba04980cd132c20a1324d2b0828d2966dc99631c59a727b8aa1663cbd22a84063018826134acc421334d1b34688ce34a592b3a88fb33fc8fb138ad01638a591b4088ff53f2ce8e3809eed3e5c1261134e8b39b90123a6844d3a1cb922984e773fc8fc1382cede1174dfb2ad8a1237e422b07f822937ecade25e8fbe4048f9508ac9f608a46bf28085df07f8229148c6921af44c701888e112fca1e2a8433b2878a9d08bce2a4058e9d088ca0a07ec1fe088400f12f81fe0ce800e7c299c9003c33a07f9f5e0ce81fa00381fe682822e66d99da1489f6a663422f0be9a0227182c665c8a160ce826607e800e07f84c612e822e2808a0e68199fa1a39f6a6638aba08e897a39c90163e6433b07e800e07f833a6638dfa66d85de67299da148c5b267c852213245df37e99b607f85dd37ec1fa0ce800e66385b6676433b0d1826607e800e0ce99a60e89a06676991a37e99b67d884e612e99ca68282c60be9f6665c9a02285823a2708baa39f8aeb2ba8dff3828fc937ec1fa00385ce099833a66981fe7c384ca682850e13c99ca0b182fa65c9a022858baa39d8451193d01239b41fb07f81f207e997266d84be0b199ca177d9da13c9f0e682421f07f8346087400f00384bd134c1fe283822912fc33268281fe67684e666d84d208a433307f8a0a08a400f68399b60039f62672400f68399b61939ef200383a20ce99a60be9a026818baa67682c665c8a1609984be08e8e6e37e833112fc33a66982fa6809a062ea99da0b19972285826614699f20cc8dfa39b83f208f804664a43333a69f55003c64e0be9a020b199722859a0e66d82666639f5a7c184be3a28dfe39c823e00385de68189c20cc45df6639f063a18dfa68399b6193833a66999da13985de6825f0305480d57bcc64e0be9a020b199722859a0e66d81fe08b89be2808a0e2829a0667e9a0a1a38c360cc9ef26634e773a8823a380ce0239d5ef307f822e28399fa2809a060ce99a664687961dd9f027bc43330cc8aba3e9ce9625e8e0a3e9464f0ce99a67db864e6635f6f0d19f6b07f822e26083417d9c75e1dd9ece67e5f6313599d97d7ca0a08b5a0f07f9a0e08b84d326184d10cccaba0cc5f5719284517c1c33a7d599a5683da0e07f9f0e1329a0a1439f5a7c199c97d6df5a6635a0f07f83a27c38d493b7ce6e4048e99193c35264645df3b78d3a177864e6835f5b099833a66982c60be99726808a1608e8e7237f8e8a7d5d91a7d4c0be0d4832d7d3ce727d2d0163a25f4707f822d7d0c47e121953d7cfdf1a3895f3b1a48a0e1ad5f3735b8df57ccc69228386b97cbc1fe27d82217c6d0123a1433b0ce9f1a67281fe7c2c22e2829f090cec1fe0ce99fa1a48a0e08a82f21ae9f2b7c986920075f271b6890e1d35f233f18e333de8e317bfce2e2b9cff23bf433b64683a6681877627599da0e6998e02f8aba07d834607f9efe08a89862b98fbe37e8e860ce85b67c85eff64680320e99a061dd839a66380be0d181fe0b082f265c9a022859f2637e9efd7c9da0664689d61a380be2ae81f66768e863e5833a25e85b630c9f2313499b57c7c0be0db80dd7c6c2ea7c5c1fe087422707f8a0e0895f133f08e633fc8e617c3cc421345f0b6829f0713c99d97c0c422290914608b8a0268183fa2ea8c225a45eff38980dd3e7ce023e789797becae23a190123ef5ef3646842264a8186049933d7bbc1f6011823d393d02239353bb4ee9ef27bb87fe1f493ed4eedefa7bb93c61f693b97bedefa61387de6185efb20387f66105ef708284d17bcc81a20087ea6225eef4f393da1f993b57bac042285823d7b9d55a295967d7b8c3220c489f62a65edf3ff90023ba5ed37b4942e53a8a525394f1b3f98f197b6c8fe21b895d7b5c01a28186b97b4ded25108a4e50f5ed32958a5a54a4aaf3028aab2ab897e2aa4de70a0826a65447532408de6258472f07c81ee07d9b2d1c5c72e1c588e11d1c75223287457b3c69228186bd7b2c1fe283822d7b1c90e0725ec33e08a6f4068f4d29aca6e25b8a691dfc7561df4f3f07f82020c74e0f3838f3d7afc6d220a87bd7aec6d21f15eb721489597acc59a24481c93d0ce523e49031209c6f61a888263be90163d05eaf27b8a997aacaf22c389b97a9caf62c489b97a8c55e1799e9f12e851d7a6c0b21d25e9712e85ce1415e932e38b827905e8f7a39e9254881da5025e9307881e64bd5e8f533982e07793ad7a2c1ee0855a4b692802e0099915692da4a0089949) (ReplayFast.packedGroup 6 0x1de8f2b3ca8f517bcc92e3189ef1834c47a05f609b2288a6e3e089553fac9361a7a09a2284e0f3838fe9825c0e6060604b3d3889d800c9022575f532739e897bcc9567b088a57bac4aa064497b368a001004c01225e5e9734d8d5d1b3c6ce25e502336e9021681c246154501b4068cc5408cca635d501b22e8701405c7561e950133cb87a5400c2461504fff2cb87a53fcc9f21ad4fef3998e320384fe71b4873d3f5c1aa3f3c05223848271a388253eec55e7a54fa3109a049085c9e60854f9b07c9ef13e4c9d66814de709f8de53dec28e7ba4ef707d9f5108dc1f208d423f07c823d090c1f2090423b07c82390cdc1f60cd432f07d832d0cfc1f60cf46a31a386a11a9c68e1a946ab1a386a922ac89222a47ab24f87a9227c892227495724e8955357c94235741d725181d5358c9423584d5b2508d5935ac94235a47b324f87b11e9c93e1e947af24f87ad3b6cef63b64ebb3bd8eb9392cf923924e1b3fc8e193dad0163da4efb4058ef9397d0163974f2b3f98f293a0cfe63a04f0b4008f093ddd0023ff4c3b4068c393d8d01a3d84f234068f213acd01a3ac4f674088f65065d0220654ee33b88fd53dccee23ee4f073b88f051b3cf7a1b34e573de8e55391cf7a3914e1f3de8e1d3dbd0123f34e3b4048e3930ecfee30e497b3e889793dacf9a25e492b3dd89293d9cf6e24a4f633dc8929231cf662314f0b3d888c5392cf6a23146cf3c286cd065ce4a0655fff24e9ffd359c942359606f244a06d7c1c1f67c146bb1a486b9098c20209846b31a486b11adc6921ad46eb1a586e90d0c2060d0594f003994d7acc1a67ac541f23fa095184c61250760cf3268c497adc8fe7ad60cb02a8182831c10600760c323f896182fc87637689657f9cd1e34695563229fe582ec6d623860b72428dce2a28d1582ce0363335f7b3289f7982bcaee80c60ab2888aa5829c6d223860a30a39b3d3bfc4462f24e7739d8efd827c9f62a8609b7e08701825c85225760937b786613c5d0023c5608f26e9f723228d15821cafa821608b2c78411821caee26e60831f4968d81fcdda258607b3358ff6407d022250901e357607734f8d1627a84bd81ccd3625086023218d5d81bcc961668d252f0cbc22b4879181acb5635c88d60439fed819c57231f8cd5228c89222860632948a5a59e605f1b187093f7cbce3ff90023f7605b3498a26238605736ca0533238d1d381c80620487ee593964a7af9651004c0123de8e05813c0aa21c818d6f1c4fa6f148a722488a565fccd62cb955f55790053d5cf923d5595b685995a09d997d3cbd0223cb604b110843e4d3495b37689597ddcd163129f751faca5a23e80721b187ea1c25fbf36d9f932d68d79557cbca3f8cfe63f8555b2c08d3d555cc9229c8d15554cdb2553cc8e35d554720f9eb9550cf4e333553f377848619e45473138d4d150c5422378545507cca64bfcdbe35d50fb02a9ec53b1cec6554890643ea00e54f50fb3b195522418962361895e5079f9255681da4bf9eda21d8862550955655188fa2939f92556954e15e8c62224893633688a63d3ca6e3fe4ec743e954e24b890e550941e078953e5578ec616281de4bf894643f95567ff8f824068f4e24b9f925568c627ef50ff37784ae1a150fb50781e254f8ec616281de4bf81a643e90fe7fd81c9557cec67e4955a3618d8e5578ca61848d75811c57a810cc62333603f147a01b1708ec23b5d01a3b55d7b224869e2274ebf4088ebd552c69e75e553b2d8a0313b1d54a3b1955254dc9068034ec754d954a3b18dbe507819e3508c4e8069f925568c7e23d953a17f85667a7a03b333991b6468ebd3b1e01a54d9f92556955e507819e182953a34d9f9640a90023b19e9d80ddfa23fd4f5f4088f5e23160333268ca226e601b806955280bcd86809601b361954a7e4955a3638da2557955650781de4bf84ae1858681256c86a23f89593bccef63bc554b80695367e4955a54f856e31f941e251819e07681e24bf9552241895e7b688762129542555954a23e8a4e1b18cd63fd90223d788c6224954d80ad02e3cecfe63ce60272418961808cb02807c8661e3601b7e4955a54f8daa3649552557a017241a0097a7cc7e1599e9d804c876259600f3788961802cdba258600723ea0032938cd57ffc8f220489557feca2a2a85ff7023801d7fcc9022585fef21387c57facc963475fe729f89ba7f8caee34f5fdf0439ebd7f6c8622575fd713e9bb97f4c51e7f3d0023b15fcb3248c8a26e5f677d9901d7f1c8361e24f8f3e48f8d7f0c6da2385f7729f9f75663ca1e27a998d7efd54e22488e62295fbb12e9d897edcb622da89b97ebcdc23238c6a31b9fad7ecc4ba75d5faf35c8b462d389b97e4d41e7e4941e54f8dee3759552169868654f848207792fd7e4c1e27e44ed33bd8ed17eac90a2a28d257dfdf7e3d34def2408ded7e9cf7e7e8d0224075f9f2c08d457e6c94232185f63575f972508c861828d5d7e4df6e5545f8f1b4874d7e2c4ba1414def)) (q (ReplayFast.packedGroup 6 0x14161f33988e2d87bca9221c8745879e1e687ca1ee725838a69a61f30d283760dc9a7587bc35a0d79a95879e1e66e19a360d99b55879e1e668c837e6d861eb0d6836274c61e70d4834e69061e32829f454bfe12e4bf8d4630f9665877cb060ee418f043818d876cd667e98955875cd8a5ef61d324d88a51c6c7361c688e1873ca2628888e1872c92e2295f8b1759f89871c7fe7e161c32828c7186fcf4e229554b12e85d6552615b27ba15986ecd8e86b5fd7368952d70dc35a0dc9ca93d5cf5670d9fd67625c3713984ea6fe4f5770d8f5679761b7318a1ad407d01e25561b331e8c7e4dd61af24ba10186ac8ee869cc6224da101868c9363188c7e840619f1a788a1866cc7a31f9741865ccce864df6a255618f31e8c7e5d3484f21381910cbc0c20cb618b21189653d5c4e276a4ed33b490353adcf563ad61872178965860c6027a75fd37f4902985fdf4a3a7617b02c85920699ec585dcdfe2b861732d68d7d7eac58e3259fa9407d01e3df616f2c0878585ac90a2a2873d859c866061616318386797fac58e7fa60d723aa0d5857c566840615b27a8d4d54fc60e54f569b5a68d8e5a561572d7883320c87c1854c80a20596697eacdea7ea614f2d587b9852cd8a5b1612f36f8d41599c9fa31c5663371a051597defe1a856572a58d25582cf0639a4a832a0a02e58256532a38d19593c9fe1ad564b29388fa31e89421d586c62cb87a63cd8f3a1c2902e2488d591bac6ea238560b2a0890625896562a09652376965e2a09f6e5988906802966631e88ee593893631888a629b8ffa3318cce2f08a4e15685663b1964a58280b244e60df03aa0dd3cac9361df8f2a22760ef227a0af3d38cc5594d6562248a82241941e257964a1f3885e20b88ea597965224f86c67dba00a59896662938c7a2cb870a514cf3640aa0ed1c2cf763c58f0a335870a066855a514500b39290097f8c69a1e45f4328186b5596c566333545301a81c944fc6d21ee513b06981c92f0ca5215f8cd92bfcb5635c4a832bf8d862f08a82596965624b88e644e913e7f888a629b8ffa51482667eb966236396662d68d7231d8ca658285663348a427f99f423075fe72bea0ad7ebc91216a933623781ca026801d514d65624b88e63619fe22298a6e3fe964a3b194525988d8e296857e5998cd22d68c7635c54535148ec558bcc9223855571d58f65514d65624b88e67f888a63d2a12e44e913e5559fae5998ebe5149ff67ac960a1588c86182819e14784ba58b5fe3595913a44f8c4e3189662555c9127f9955616684ca7f88d3e2be89ba3228c49851cb022198c2d670c6c640553372448a8e16a8d252bfcbc22a0964a596965624b88e6670966281d964e85188a629b8f8225587ce20587e24cd8afe5946147318965581dc92e23987fa1a7a099670d64a595892e23999c23138c6e2298a6e3e089561f887fa594964e2c086ba81d59c32448dce44e913e7f9962e16a81ba1668ec67c5960a13284ba6709bba01c82964cd848a73f4aff7f1878e2bf86b9850dfc6849c6ba27f878d7f9cdce7f960d3296a06581dc8321e14bc32a0964a59696565978812849965a5978bc236596663618a8244e913e3238d72244a11e81585aa81d4bc35968a82592965e84b9656239892e7ff8f8229b88a21a7964e1a68f8a3f88f7e3cb88127f196521b1a1422f087b229580e63b180a683461432c78b2e599a13f36ca13b3238d7184cc7b204c8bc92a1ca8626e60b72a4887212a8746682c326381ca0e1484a83381965a44e913e84c9a0a2a05f2b23781c92a0d13a2a08a925959f2a593890e24b88e682d874e1d196621b086d21a6852259488a22be87d61d58f4a8448f2e36187a62c78c197cac8567ca61373ce8f892a0d65624b88e63b1a1367c58a82682c87284b4a83593890e595892e239a0b6598857e31888a63d28a6e3cb8ffa6828a422a08cd2336852231d88ba31e8d861d096661b48d725948b1e707c7d64055a0b593890e1d387461b49ece59487d66829c1e0a99e7982dca8a1d387462359ece82d61373b1965644e88567ca8a422a29662318857e2298a6e3fe8cd23368c7631e8d865998b5a35c5f2b7ca8745381ce065956133027801d381d65a381a12f51481de4cd612b068801d832c6d22214e075978e06832a1275988da2844611b17f9e9d844c8e67bc60cb597890e44e913e832a1123618d965998c8e846a12335ca11f2da8b627dc611383280aa7ac960a5978e06243892e23989563df8f827e88a6e2298c4e846a112599611b36c8c8e34f8d1635c89ea845caca2c6611381c962d832d13a44fa0c9381d13a44f87ee3819652843c10a00760cb216a0c9842cf3a40b8d657e1c69e24d9f86228610731888a5840d54222960ff1e9a02a35660fb4098a6e2295fc323f895d015c0567f060f71d2a0f32358d2583bc7a683ac9263565f837e0889d839cd3631e8d8e35760e31b487bd837c6c61ea4faf2988f6a3eb60db06a801d7b0dec222760d71a788a2) (ReplayFast.packedGroup 6 0x1a58a927a6449b1268685815c5a21a15bd3329a055491c7ce6f4a16e48ad2461f587fa48a524749187e2489616f1a4a16d90ec6921a580aa243874190de43636a8d9e4b164374868d8e488616b1a48b021e4614f1a5a14d66ad93266a9b9209c9c4d6f4c6921a5a16906bdbd23658dae26ea42636181ae26e8d96361a4224b185a61a190f612081de425642f2448696325a05706988e106bd21a488a13a323869624488e242e819a480892e239955217881b206ba05631388a63d283de1028b72393817e47e81d603a906190ac39e2c65bd326ea4264a98d866f4920a36692ae323955284e920a1a59ef647185ce24488e2069919a12e83de1979ced6f4e42a6f489b98a5c4ba8a55bd37bda4264a9a42e199a43218391996ecdbb290d9bd21389dc190dc4da1359bf190cd1c612e846a45885d6759856211d911990bcd8675ac5a619f5bb36ec9d6a13b9d81123df4612385dd90ac9ba90992a61698d861a164273698da236292ae482a42318592fd499d1f21a79201490d266490869e4a5641f370a139906c8e62554fe720f8fe52a1ca7a2a164177e9a071904c60a1819605903cb522d289b9902cd8a547640707793318ccc4020c84f7b011a33107cc1f23de64030818342269801d8ffc3f205f4f2323e8f218fec9f60bf81f98efc2e68ef63f73878e658fccaa28fbc9922c6634b0d4a3498fac30a30484b18f7ca2a8f763e7013a3e328c82618f7cbf27d763db1ce80b58f5df3e7c163d318386758f3ca2a098636f350a36e35263cb4be85ea4e463c78e294d18f0c6065b563bf28a804e09863bb2ae83358edc73a05f63b336398c98ebcab62b863ab047803e01d63a723c97dd8e8c5fa17d85ee51d639f38c80cd8e6c60656a544717b94458e5c60a18094998e4c1d203d638f010a3718e2c5fe5de638714582398e0c0c20cd637f2af83358decb922848a658ddc0468dc558b17e95898cbc00a8cb6373286823d8cfc0c28cf636f2c18df58dac046285823d8d9ce1a3a8636308fa35f299a35b3dc8e7d85fe17e11359f72448d25651d9460a8829e67d594770082b6651635700c86a27bf80d18d4c0267a2634f276a3467c48ae13caca123ca634b02fa33d3cac9ce3caa34700b9e898d0c72a7ce633f2af845685fe17e0cd6337011a3358cec45608b80d58cdca168ccc4568cbcede08f632b02f83358c9c9067f66323493924a007631f31e8d8a356631b12086758c5c8de35c840235d5863618984e1f898898c3c8068c363131f687e6612630f1fb881261058631f587fa618630b1ee87ca8c1c172223630327a89fa34562ff23c87e22554dfb2708df98bec7ee2cba2fa35688b222e895684d87a58bed02e40c8f3a3e387a622b89558bdcb2e3ff8c8684262f323c881240762ef6a59b860e49d318bac9f21cc86b58b9cace28083a22c662e32948a4e56d62a30e8a28980dcc7a80d60633f88f89659c9fe2818d4d3c8c7fa3c8593b1bc984d64cd93a0a682820ac993164ed93a0a98276659593b8a899396aadb9e0e29aa96a9db9a0e29aa57b9dee66fa9aca0dd9d2d7b9dee66a783726945ee70e2837e6e45c572c38d4566ecec68189ee65b2596b66e82a609d996966edc5609c99b968eda3a8b89cae0e29a6d8b8c35a0d79aad68edb5a6e9836668e62df8b79be60d79ac58b7c3660d69a4d69fdcc669f838a6da62db0749ed18ade2da8ad9a760d89a418adc36e8ad62db6b39bee0d79ccd8b5e2d60d9838a6dc62d76a1835a69545b36ea85b26d662d309d82826e162cf2f49f5d726d2a629392356e2dc9a6e2835a74862cb8b1a2ca48e880648962cb20487fa49662c74a792361f992698b0dab23309ad98afdada0d79cd94bfcdbe55492fd8aee15a2a762b70e49b618acc4ba59062af4678da246562ab3d68eba14261938648cd58a9dc4e1469d458a8c28e6cc629f0bb9f158a6d7c212e974916fe11a17f85bd8a5c5626e8629307794ad6dfdb7e68e834a6a45b7f0d783526df628f69b9c920dd9b598a2ca0207e45bf3b08ed616f628787c9e897a5cc7a7a5628324c895589fc932201895589ecc2e1ed8c1d89dc20207f831989cc8562c08c2d249c9261e9626f7a98d4589ac24e28f6037333a0363566267024810605f626327a8319897e03235f625b024801d895c85a064553b35d953a35e4f2b2998f273dc8e693c8c69e1b1892e3ca877e3c98f223c58f821c08cba255625334d901d893c8d22368749892c6e204287bd891c9a231c62431759d8987bc0ae87b61bb31ea1b988fc19e3b4623b3779f9d3b4e0723b4a181582d60a1a8623721c819188cc34a73b5f8b17f819e8468ece39481d53adc8a63ad9f8988bcb16351622b299807e889ce1e3ed62231ed8885887c7561eb621b5018d8a50362172c18d453ffc7fe1d586c63ff601b12e85fe806a119402d00a33562132c78d71883cb5a307620b23f886e25a62072188965846c19e84662032688b1987fcc4e84b61fb378896587dca4e33645072298eb6))) (q (q (ReplayFast.packedGroup 6 0x5056547159a1a9950c7fa4f1653f183a31994ecc4e84b952d94dc1aa025a4f194cc606894652f3189d7994acfe23bb646f29387098e8cc6292956e717c85ea5b954b38e8a46e52c621331da211949cfa210c8ec5948c44210d8ec5408c61a408651f550a0ee1598a4e5bf60ef23e89361a78c6283b651b36e8d75921c7561b1a485226db962269ca5945cc7e31e9705944c696238650f2b58bc589dc98e2678a9a89d604b23ba049942df5e27aa3ed941d51207898d1940c3d60f38d8193fd8da078951993ed8da5cea4ba5ec64f7636a4665ec64f3041825a93564ef0f083be15464eb49e81e243560ab2d6a4c636da0a98aae2aa87464e70688065893c98e26785222a7a24d213c48a21364e38a281fa2828d3d937d5b657d8c7a55064db08282021535d1f74786461959d3d747dd1e1929dc9741dd0619186321959d21741e4da741864a76b64db18e862674064d71b6806579ac0aa79aa45191bc5ea91b64d31d38742933c9f214860ab30a8c2627aa0a9932d27649e801d931cb5a36d8d7192fe4be076a4c3079950d92fd2ea07893f5810c8ee81053eb20388061f693e992ee46634d85ce12e9f834098ed6170501322489363d848af2cb997e2f288ae4048fd965fcc7a65f408b7e08701021c0860008089332ccca22c8cd992dc7fe2939f8592ccb5e44f64af3fd9fa291964ab31ea02b2cb8d6680aa21d929c93623ba4a5557d55e2f064a7293869e812e04a336603b31fa03a84661f762097566388c7e550571b318893623b88a68698a6e31f8ffa87d9719928c1a6029a49f16481c9681c61a32981a61649a05926d0a642a801d925d51a924c1da500554323e89361a78c62550648f4fe81da5446247260a245922c10e838c842838648731e8d362cba0fd920c9461d586c61c08f0e3cb8f5e07387a991fc5d210d866120ec8fe20e895d91ec10e2dc87c590ac48a90a64771748661867c9368676473267820208189aa2dd841191bc5e617b949591acb06352642b02ba235899c47a899634f0e4a34d8cdc2828cd61bb23da1b916fc4ba16f61c723aa1c525ec8f225e5f8723a9f853fac8ea3fa63eb2b3a4298e5c17a8fa631317da39587ac3528ca58638c3986130ec7ee8c4489b0d2a1e9065c89a06548972258c39919cd92919641b24ba4198b3ca061ae4217287a2cd07bc1ee0854f9300c8f91919cd3617ba45d918cb2e2498d61917cc7a357645b7ff88123e28fe22f35543550889d915c6962448c8e23862fb34da2f9912c17e8a9c0ae21e4bff26b898a2ff8c723759dfb120868570bdc2e77e84f213e9bcd77eddbe79484f66fb5c2f77e9c2e13b9e5179ac99a2628aa664c8a9d73ec0a62a84bff2628bfe0d19f462698342722c4828794bff2698bfe8a9834279a848226b8696266a12e2c58b063508de23759c8a19d83f60fc87ca062817e02a88792ffc4822629f461779e6a16780a61a186760648d8618587ce2ff8de237585e273e9046435a11243b62a712083aa7bcd0464285e6b26284960ec83ba177859e029a3fe19d5b4f1a5884a04387bd685c6921a5899a26288fe21b873e1d080ae2a75153454917a2cb9169656da16656828e0a99b4d6cac5a63238dc667d5663216a4394a5ca4e6ca528b1698912598504f1a48791411d04e41191a946fc0b291451ab26b898a31c8d49411e4563778dbe3788d8641389ae266a45a4119c8a19d85e273e9e6a46f91d64b1928a34d88e624b901e321860e46a51bf178a1124a591be31e8d36357902a7f3a11a183919179ac6921f3a43a1e2818a043922973ec6924a992ae49e91c631e88ee3188d36357902640a8a6e3dda1d2331925665d885a1e25047916a4563778dbe3788d86413a44a41186761789cfa4a992ae49e91c631e88ee3188d36357902a3dd9fce3318bc28469976446a17a4665cfb1a481de41d908e23b9ef21f388061e29069411e4563788dde912a45a34e8dbe413899a262859e162866a2a79cfa0779076423909641190523188a521829e6973ec01a266826226b84ce41f92a649e911a4668c6229484468a99cf9916e45634e8dbe3788d86413867219b848226b9ef691692a64ab927a4718c621819e1276484d6776645b0779076423909641688ee3188c7a1819e1276484d686b64574139c9990fc2ee07e5c9b26b898a31c8d41722c1c290f5b2b2cb80ea6ca5c2714a8de5685da16722827270959ab26989ae26d899a262929e4a9919a4ab91c606b8ed165ddc9a4a7593321ca439379d93266a8de66d1829665d64531a486962438749913e24e7b15a7f8b79a7d413cdd6413a4331698685338cce2238504f3758d46262848e7db8dd6169a42e3508c4e90c848207789ae7bd9f6e26989b6266898a41d905a41488e624b84ba2298a6e3e0904e2c58b0641aa44a20181ae906504f006a40268e904d90cc9ae7bda432466644b42181de4a76447125868585bc86685b6443083a2b60e3a2d590fc69616281b232b88e188ce2326e95e9b2438692) (ReplayFast.packedGroup 6 0x1d798da61e8936318869e550a4a6937889e812a18e63b80a63d68a4216484aa3ae83261ac820e742864a14260b746a93a660c91aa6068c7a82d8d5e83b97e286aa66f156856699b90f983bca4e83b60b76068c7a1d7a6765f880aa86a855a15fa0b6567667731e954283b855a159857e29096fa56784aa029a673091832199bc1a65be64df1bb89361a7a4de296a04999acf7681066673fda041998cc7a1818d3697aa45e409902a3b58f7633184f213785c1997ce0238b665b10da50d995cde63b1652f24da52d994c47a2aa664f203a02b03aa029406c89e3d48a6e3c68ffa406664b2948cc9991cb1e98a60df20087568376643108817d98fc69667e663b23fa00998dcff6801663327f89ea1cf662f38a8e1598acca61868d8185ccca6186a1711e9cb921e966273298d71988c34a6fe661f372a011986cc7e15b8ccd2a6c9ea2a666171d59011984c1f20108e6d8f4c5ea8f460db836801d954cdb6954a4c5983e4c636d9fe634f660b2109eb9976cdb688565b31869fbd857e15e81060db8368252024810a1b8806596ac0ae1d365933ce8f51944e5125db85fa5f1651317a860660c63d317c96e189dd81a17a97b1857c8c207560fb06487b605f5e7b95d8a5a17a97e146ad53646a5def893a12a77ba45178edf620985def262899a2a74caf26689ae32ba511773c98e2678a99651c98a2668a993f5c1a6936a5123f5801d46addce46aa422863a5b29519dee1a1847611a9f166515def15698b634da45e40a9fce86aa11a5ce5dd31218685773d1aa769c58a66ac60e19f594766a857e7729bda13e84e277f9f0a75c51ab36f91aa162a18e167855a1888dde3579e7a294a54662da5ea22d88ee97658b786a97b146acdbe62d9dce86391aa19b86223778d5e1329e7a96c99464119dee1d78cb27b181a2893801d651c6223578a5232c8aaa7699dd21259e3a7c59945773c47646a5da71d7888e9649e0677384d676358b746a866e0698c9e080847662d9ec6013a60966ad5f6577957e23b893683e58b70698c9e62d854a23381ca013a31a02d58b70698c9e7bd89ae096a61546ad8b6377862235791aa8f48dbe8639e3a769809e66a5e7b55f956a067a275769ccb28b88aaa7695e3b2ff808e8575def027a61293288ee24d88a63d28a6e7e88ffa2f095f67a5957d769c75e223a5927699e2e77b833279e58b746a86223778d5e36f875e32ca3d213298b67b1a2e22aa9e3a967c19205fa4ab043887989dd5f63b4956979ec4ee7055e3b223a592766dd9a78b84d677b5da71d7888e9649e2e79e84f277b51ab36fa3d286391aa02699ab411a15d46acdde36fa3d262d9ec646a58b78638cb206681a266aa15d46acdbe19da3d213285e21d786223778d5e32ca27646a9046007a266223a59262da59e76984d678e51ab89d8d3a96a91aa282801e31c824a983615f007a612932919623b893685758b7007a12a09281ca232a4e603981124fa8c62636a4aa62d6617082801d984cc62932660f2659ee1982d046007660723ba1017f4c19e7f46603069855197fcffa2f0654786398da951974d327c5521508c9e7bd623702aa23597ed3be4e08a4e97a65f77e88d65682c72a1c99a0997cd7b661a8a5a97a65ef378868597acc7a34d860681e62bb7dea2b9979c9822648a9d978cad62f365df1ce8aa9976ced25ce65d727a8325974ccaa3279ea5973c98e26a8b19972e26600765c705fa5c30399f89880c98688065bf2b383416f5c4e26f565bb07f82060ea65b77e8a45d96ce5b218185fe5d365b35f1860a5b865af36f8d4596ac3260c48a2a7ab65a729495b1968c7263fc659f2de875e223a59277c659b11aa3d1965c0ea1ea65931ff880e4f0658f23b88fa619658b1f5a281961ca027d165831f3819172adcda72a83726de657f1b887c995ec10e1f065775e18a5a55f657329689361a7a04995bc112007656b23d89323189ec1959c6067a56563039a0e1957c4861a0655b2d58d72954dfe635164b320fa4b1357cd5e6078d5e60aa55231888f624c97e67b0981d955c1de4ea6553357982a532981e243875e07793aa02aa1121f387d693486d260460cb1d2a0ca1d1654b27f8521596cc7e596603b31ea039868c04e02d5ec31fe869e7b0895549fc7c21f286d22234d5f49f858a0698d5e547951284487fa20294e643e92f1357c61286898ee6348c7a23b97be318860634d8d5e409a53b29ba1d1868c58a184893223d81de94f938a50593fa83ec60631e8d36318a0fa357603b1fe901d49fc75e49f951e52388f615994aa80ea2821f387fa20287d653992f2542890e02a86d2934603b31f8f7e3e19fa23dda07294e8ccd49fd27e5d18c7e15997be8468ebe3fda042634527f41181de908927d5c5c56680e527f23da54a49f855a5c5975686898e15c5c8f631ea1a6953527f1d7971624390fa02a88da068a4d200787ce844927d5c5d716620a07663857175c5a076953d73e88f97b55c5d71688f9789952d36e4e2a23e)) (q (ReplayFast.packedGroup 6 0x13f890625787ce7b6883a85e857a2bf81da4c693e657093f92bfc4fe80587a69244847182a3c11e9cafe40691aa1e9a51662d8fde211856694796e955de66a40a4fdf46a84fe40698b62bf87a69459eda20e88463f7973221a85665bca3c2993486b1599705211d1aa4068afe1e9a51686a47a72bf84fe241895e46a81a621a855a072806a1e9886e928887655d47a713f81a6241886a15681ca01a8afe24d88ee46a98b61e9884655d809a6a7a4b631888a63d29fa2959975d6a7d1aa2bf920e484801d55dccda92d9719211cafe40691aa21193b11e9d8b613f890621a8afe406895e1f391aa20ea17a55d971a6a787a615f93096a7c57e565571b15f95a155dc57e56a4cdb15f958d21ac86a31ea1a92f0ca52293958d1e9cb2e31e88ee993860655c8c621e9486b2bf901a13f890625791aa31888464ec886e92888765fba3a255d4847318901a46a8afe23b84fe241895e1f3884660e8eee5fba17a56a8bc294e8ff9211c86a21197ee605869e837a59233655c31d5844229488ad403c1da4db4aff15e8c622bf8c7a24da6052bfc4fe4068906257900e21d886e2bf971a87d500f318901a2bf893623b81da86ca1012bfcc6232c84fe809901a241895e403887621ba4a22ab893623b87ce77a9dee3bb893623b95c21108a522bfa04a2b587765a0846e6a75deb24d88ee77b988295c95fd403cc620769dea13f901a24d88ee241895e1f38eee4039dee4f2500f0769dea406893623ba17a4039def31ea101403c8ee4ca84422f0900e3bc939217a85ce1985deb40698b624d88ee076941631e8c6284058b713f978b376a0255ccc5664d755775f9a572568555f1b190092bfc4422948afd406e01613f4eef24d869e2938eed3f7c5665bf450b55d8a525e244ff13f81da1424cdb23b89362274aff3f78cd91e9ca52111955d142d1aa60691aa2bf976e23b850a5c596f9142d1aa1e9850a5dba17a32988ee46a8afe13f959e40697329768d5e20384462f08a524018fe29918bc95ccc11a2a085d610a954234e8db635784b22b59d31550cca61868d75406d01a9768d4a3578ad220384462f08a523f7501b0468a82175821210aa54612c9d391e9d1aa2bf976e60ca5121e94aff31898191e9cd36917902629b91aa60688ee874450b46a850a13f97e220088fa5db981a24d869e3188eee2278a4e3d2982a3af8f2e36da11a83796fa6038ca62bf450b46a98325f888fa5dba51234da45e4098a6e94b981913fc4fe142936a46a93a615b8c7e62d450b13f850a85e938613f931e4fd8c6246a93a615e893623b85ea17388a68aa8f5a29b8ef23fe86620a68cc9142c4fe46a93a64f0850a4c785824fd8c6295c450b14284fe4f091aa4e993f61e9936a31f856e55047a716493a615e87a53bbc8fa40647a74f093f61a7875e318a3a25018db677a9f4277f44ff14284fe02a890e46a875e32c87a63bb85ae43e88da934887277b4eef13f87a691d857a02a875e3bb88ee24d8c6286988a62308a6e3fe8cca290a4de49d89362298f5a3bc8f4a39385ea17381d619880e6990527755f8bc25ef4eef32981a613f890e49da63e23847a791d857a13f80aa243875e85e99fa3bb88ee24d8c6286988a631d88ba31f8f4a3d68a6e5cc8f2e3bc8ffa33287568f4a4c65b8974617387da1e986613bbd27a49da5c913fe58e91d857a13f8eee79e8c628698c7e5c4a57255a5e7b15ea58e619973a5778c7e17c819e2968cd63fd8ebe7a797b13bbc4fe91d857a96391aa3bb893631888a63d68a6e3bc8ffa332a2e283ba5da79e60ef57ba57261c5e7b318857a83ba57695c9e7a173967610986613bbc4fe91d857a1d786b246a8cb261995de2968eee976a2765ec8aaa63485ce7879aca1ff84421dd8bce94a86613bbcca63bb44ff91d857a96380a668184fe8698c7631fa4c693e44ff5ce84fe5ab849297197b113fd7b2176819e17c857a7a784ba16f8ec23af8eb23b984fe0d2866183bc57a56da3a296c95ed3bbc57a61996ae5ec95de0848a5a109a0ee3ba8eee3dd8fe23328c4e95198d21ffa5e1951cdb635ca4e26e78bda34f64fb5c4a3a25d1647746aa47699b981a24d88ee31888a629b8ffa02a875e86a8cca31f8a425bea17a5678a5260aa4df21c8db61d185227b38afa34f64a73afa66591dd1aa91d856615f96fa681959d91dd7e21d7981a1aca1aa24d8c621a7a3a231fa04a60a96fa2968db6567859277a60ef17aa47582dc49e88d59fb1b48842934450b82d850a5038c7a15e98b786a93f53aec4264c7450b15e850a3ae8c7a17e99fa86a98d215ea1aa62da4f6173903693e8ef285e866211095dd67ec0aa243857a1d7993221ca1aa934927667e4ebb14298da23b89363188eba63ba546229a17a29ba5fe57d4ebb1d792aa4ab850a02a890e21c99fa934450b15e850a31e8eba86a98653aec50a31ea58e15e95423ae98d2293a6625ec4ebb3ae973a0678ed25ec4ebb5eca6622908a5a57780a612a859299c450b963857a) (ReplayFast.packedGroup 6 0x109df7a2a69eae34f401315e81e255d842649d88fa1bb8cb23bb95de29380128c98df69448b22173a6626368c626198fde5d384221649d1d2c8e3267ba9791004c0ee23e97ae241a4a2257884a004a6625ca9866626401323e8946004979a2c897955ebd8a697a979d577c1e203b95de8c997be63ba46631e902a99aa505577d9c262798ae5e8890692ea4a25c94eef078957610992761bba0166159eea3bb8a4e65997921739a065eb973a577961d5e4d63a17684365e497b1659da068f44eef07897be6818eed615c0ee627979e68197225ebcc7e846991a8015717241a4a1577cc6210d8fdd562c252019557715e9576078a0be808958955dc1e2109a0be57780ee5c595765e7571721995e9577c42612a859236d9d1d562c0ee5c5979d3b7c4563b7823555ecee239f48af17a9589109c42649d97ae15e81e223e86ee03b957a17a95de22ba326383a5ea57455df1bba01657b95c62939eea3b1a52261595dd22bc8fa57b8a4e22b557b55fa32655e57af109a0be07880ee80895c55e9c57a65948af55fa5ea57d442710988ae078858249d8a5a23e80ee5e98c7a17ea5ea3358ff67e88d665eba32624197a22578b2e21297955e9c1e203b858277da32667097a662b85ce77b989977dc1e203b858249d98ee94497ae1739dee93f59c317a85fa03b97a5109e0be22b858249d8a5a23e81e294480ee10999c297a98da31885ce3f759c382f97b25e78c6221999c23f785da58e442782f8582108842677d96c697a963977de46a2c195b30cc83b93bacc7a81e48af77d92761bb81e2805858203b88ae8f497ae3bb8442173986e1988c623ba8f7656c4eef5d1986663448af07880ee49d86ee8058a5a32988ae3bb97ad7bacb163529e7b8b387913bbccb21738eed5ebc58229688fa5e797be11097b2318901a3f78ffa1768a6e58e8b167f888a922bc1e217885ea18e81d236097be2dc8b1e5eb86c61f988ad77dcdb6160927629686ee32c9e7a77da5b216b5e7b36d9f7a2a98afa27b8d3d77fcf762bf585717497933188fdd5dfdeaa352570b20da14149dd2762419dfe7b6a0168c9894a928979203b977e615a4ba5c25dff49d9eda82fa0168c9894a03b977e61195ae383985623b858297a5deb3fd891a96d586731fa4a684647ab05f819203987ce1ea527761980aa07880ee15e92769449dea5e797c65ec885a89599c231e842258ea042176a09177ac1e294480ee1739576216a256060842203986623b98eea3939fa23dd81d693d88c28105577629988e31e9576919527707880ee15e80aa49d85ea1739dea5c5885a895818210880e61989f8a3b98eea5ce8e4e3dda15d5c5d88e5c896db23b8c625c541cf21ca4c623796da0735deb15e80aa85e9dea77f885a89598e20605dff571989e6239def318986d77ac90e02a887277a925298fa4d1670cb161e358e30f8a62949dc0ee02a979e21697b206088ee31880e649d96e28f4819e9868ff639381d549dccb25ec8c6223b885a02a890e85e9dea49d8ffa29b88aa1a687961d187422899f5d5b9c5fa5b958670789786963986615e8c6267098e261e59c3670986631885ce15e85ea77a987261b95b60299a0611e817e970971177ac48a36d8b5a2c088663095a9f8188bc95e4c5ea17e9791670c0ee612596731898e331ea0b291958bb80288ce94658b709fa38d61bc4422948fdd61ac0ae11ea255616c8727ba57bb29484422f257ab1b4a4795e0c1aa93c57436598521556cdb6556572f043970f2d79fed5bcc6c61f48705016c05a09856db23588ce2a4a5a9592ca4e29695a157ac0a67ba501b15f9019578c4d21e455c3219819156ce58e5cea0d2619555f84987894a4df222b8528f262801d004c0125b6485f217895d3e8cfa2949a5224c851ab1f499c1406ca5a3324fdf8248cc93bbc61a6818aaa7824e0f383984e29695c9383ca5229395ad317c82e2574c57241895d2cac8f68654b232248c7e067955d2bfcc6233248af2f28e0e1ec47a70c18aa913fc87230b44c31ff8eed073c5ae43e40ef00487a613f890646a976a805a07e609981e31e860603b97de065c8fa03cca4e99840ef7b6883a4e8a64e602406f15fa649004c7a613f890625787ce62d801215ea01603ca19a03b884a06581ce01b819e8468ed23afa63661b406f5ee806e5e041cf5d0970e592972d065e54e63840ef13f87a615e80f280598b603b40f313f883a7b6890625787a6004a01662d87ce866a48e03c819e076a4963b4938103cd7425cb936617ea029004c57a13fa0162418afe62d87a6004a4a203bd5c2923401313fa0162418afe62d87a625787ce4068fde570884a22b80ee57a844200440ef23ea5ea01bd64a5ea401323e95ea62e928e4a497ba1d586c617a85ce1988ee63ba8f2e3dd8f161ea9016332a05e03c81ce03b8b222ca8c5e315806e00484c206548af3f7985a56c986e1d5844222b55c307694024ef88fa97e501b80598e2578986a23ea5f13f7ca4e9694aff62d87a6)))) (q (q (q (ReplayFast.packedGroup 6 0x8189a360e5a2ed818c3828185b976e59a560df9bed1badf621ba61b736e8d41555c93e24c955586bc622364806d83ac7b21eb88ba83a61a716290f9867c0222708776866c6fa1a861970e8a585858c11a5cd97e22069829857c5a667d61430788a8184ccc6283756e70698c96166a4d952cd6e652c6127239a1c9336c8e6336610b23da58d840c8ea867470b23e870983cc7f684c60ef365a2f1837c8ee86b482700a8825836cd968be60d329d8d1582cc8ca83c60af163a161824d3ae36b941181ee07a3678dae505607b4ec8d964ea606b2c287912fccc0a2fc8795819c3b21af83a9818c386690604b3248d2580ac9f67d15fe329d8d257d0e1e29618d497cacd6622ea4617abccee2385df760f8d9660d5c031b787bd5e5debe0f881cd3d0cf425e597e53d0c8123d05817239981529fca7e3465af3313a60d3cfc8f63cf57ab21097a961acb160ed5867243a0a5605cc4e87257375cd939620797e55e4c98a26b8c715cdc81620493a949dc10e20d87c1441cb16352500731896593cfc92e8414cdb24b889d15cc81e1fc9735140c24a939442f10c843e3b142bb2358065073c82a44f418f122a20d01bc06e00481ce33680a6063a32606e959e15f8a5a1bb8cb27ba92762a09f162de82122aa9bc9063c06e33681ce004a02202991061bb808e5c2979661a801d01bc06e00481ce15ca326481920a602406f00481ce8c985726068c622248cda605982a29386ee567857e063806e5be8ff63fe90060699fa23ac8e827ba976e77d8a821758ca6084842e14082ba12d8232186855515ccf3e15c981633680125e4986a84491fe60257931f3881206080e65e44f3f15c8cb26058cda1bb85923cf81ce004970a5e5986a60245736058cda1bb81ce0048cb22aa964a61985ae7ba8a827c5970a5e5a02a70085720849bc95e5c8125e5586700498661f39af2700e1125665af300481ce33698165929eae05f86ee32c8aaa8c9846e2a09f160849c2a6bc8df6074861a7005eaf61987ce0049816441a0c661ae112480586733681ce1bb955d605c1ce219848a064500b6809c1609c9c81063ccda2938c7e06788fa073a326004894615c900a1b086c660388361ee87be0f8818d602c47a5ece0c605f5783293a45957ad7b2409545382b88a5336c1ce8c9801257a8cda5be981a15998665db4cdb57a81ce5149662336801261a97815e4d6fe7e297715e0ccb216b91065bbe12a43e55eb51481ce8c980125bb920657a56ef514a17a0738cda004910657ac0aa5989782007510747f9106616920d514c01233697e65f781ce8c997e2844970a3d0c7ee5f64cdb80881cf004894633681ce23e8f425fe97f6241a01682f895e22498065ff87ce2128c7a5fc86c62cba46e5144fdf31884c1073ccda00481ce7b680ee5f54f4303b8cdb00488f6336a066336894a07388f600487fa24ca56a25596f63df8ebe8124cdb25281ce0048cda47c91ee5fd8f426018fde564a1121f8a0da5fc4fdf318857e86e4f4384488121f897fe5ca97f1336c8f624c894a07387fa004a56a336982631e9815336c94a073801295a850e7ab8cda6819599336e56a6078a4e23d89321fe89563e18f7647f92021bb894a4068c4e7fd8d4a2b4a45a108a59d073c0120738fdd21acb2e8429015213cf4207541cf07380122138cda21a98065bb97f61598c6286e486b24c8cb233695ea004a51623d979220189563e18f7621aa532602856680a580b23d89563e18f76810976921ae516609886a81055eb02a887257a890e16b81ca236a4d1336c8f600481a643e855a33698065fd8c7a86d4cdb24c80aa24381a643e855a23d801267e8cda31ea1aa60287d6605e5325da4cdb60998161f5a111213c0125fb8cda21396ea0678ed25d74cdb31e80125f588f60298cda7d0484f00497d624c97de2139fe27ca484f004884e336a1121f395e9213cc6231e89322ca87d621397d9073c0120738fdd577c46e2a041cf00481ce02380aa47891ea00741cf23d801257797d6073a0627f8a0675bb8c7e159a1b65fd606300481ce5ff95925fd985b23d892e318a1be01b41cf32ca5b207355df004985a5779fe224c88f6004979220189563df8ebe80aa112812e11a5da602b84496f57f8e17a5f9985684497dd577d85a24c801232c95de16b9f2a43e81a232ca24e79a801d577d85a24c80120699f2a43e855a004979223d893220189563e28fe23e18f763df8f2e844890e004959a2948cd657799fa22e8a82602875611b87a97cac8f656397e65f7985631889567da806d616c8f60049f2a96c985a5ba856631f9f4386997dd7caccb27ca850e16b9dee9315f2b0048cb296c81ce5ba5eaf96c96f577dd8329449e965db5def2339f29670ca528195967201a531228c69a22858db36d9f9d615c81220197d55ecced617157af85b92115e5c7e26044f3f7738f3d5e4cd5e5ff572b36da069577c42e9785577211a38a5c15277004982a8088fdf03b97f93bbc69e4954b230fc83a9) (ReplayFast.packedGroup 6 0x18cccce4ff8632361a0364e886125008d8a4fe860e121a0361a093a118cd3fe4ba8cce4e0a0364e8997e23d858a41c940295990323e386324f4953e8a088064fe507380d86124e84ccf4ba936680d93a233395364fd4ccf4e085fe80d93a24d193fe8468c7e15988f63af9fce3fd902a41ca072333a1fe500507341d90723688d8e4fea55250053474e0a0364e893e65008d364d1954a7e0534780d93a21699382175934693ccdd692fc46a1a15f8312e9f8281c61237f98bda35c603792fa02e7ebd2ea2529f6e65fd3fe18c80ee4f453e74a28dc641d9072323a1214efc61a554531b0f6840a30a4cc73739fad18ce4f2500931a4ffa0364d1a4fe4fe8cc64e8843692f8c7a366941e24193be25788fa29387ce20b93e62cb997e2f2863297d8fd94c6df6e93d8cc741d9072331931a4ff8dd6169a20e3538c8a3249ea94c6e4fe4fea4f250095364fd8d9680d88f64e0934617592ea34da6628068a522939319331e4f2500938234da4fe4fe95364fd8d9680d93463139f427c292ea17586067b193fe23da6628068cc6294931b4d993be85e93197b1cdd67629bfa13685a67725deb068809e7b14cc723d8c7a3658a4e7da9dea33164ff2c08d4a80da4fe4d165077959bfa0d89cd993fcb028788d466e58c161e360372c5a0361e4878e441a4fb215a2cd80de4f250093fa93e93fe3628b1641d90724e087921e3910634da2ce2148c4e1ca872220a93f64f988f62cba036156a30993ee22e3758dd293de4be4e864f393ca4224e864f34ba81e280593f5937c9ea3464fcb3f28f9935fcc8e35f63832aea381936c76a1bd86a12e0c3462c648232e087a220864d3234853692e646b60498be36798cd907c9922a85df777da41e91a8da2362983192ec062098805e23864b72fe9f5d929ca1a09a8f798b5c3a28fe62b78ada2d60e5836a68c64972e1a3ad8e1dd266f8826a71a60eb2e0a3ad1cdcd121cd8aa980fc02a8e1807d573c0c27c180fa3918e91561ce7e3a5944308f800a0cd51233d2a1011ebd44257387ae57c81e256991229089601448e0ea4488d8636595fa43fa216156858a3b1956e56195e7321819e17595bf34d912712ea03d448d12256fa53e44955bf162912755ba072561512383a95e640a90327f38f8e906a49655b819e3219122156851e12e9585448d5e624b912644890fe57e9ffe5bb95bd925c1a616290fa43f95be20495f983ac60a55b858a94f55db7e88f2e2cba0ea0749f291ebc906573a01681f896254d960225795fa36195a61f3884a57694422cb85fa1eb55cf4c995ce92595a5573d53657c81de51047af92995ce1eb8f3a40b8d6234d95851ebc7561eb91aa03a95be7b69325929d41e56f86c65618d36358902e3ce87b203aa3264c964970769441924cbfa2aa648f4e692e207893d5714c2720a59c5191ec902832888d91dd9ee1be9e2991bc6d61d2490324289022234efb00d8e5e3be81ee2b586a177dddf691b8d9a36b98f191bd8ea36798f591ae41e60e8d8e60a641f3648da636a98ed77dddf660b486b1f688698fdc7768d363d3018826228a87498e2c93286463678d980858e1e3f607b619323da1918bec6be0ec9f157dac8f62939ffe7da8cc58bbc1ca012801d4a3c1fe4a385dd758e2ee7588b8e75762ef2e78b9279f629706785fe075606300f8022047807d771c9ca07c9d9b1a88efa39c5d6f2c886be0fc83b16e5e0626e55bd709ea3856eddbd66ed9d8613b9d6d6f5dbd66fd84da7715bd71359bd5552cd8689d85a6244a29626a89a68c29ff636185a61a1a2e231b89128bea29626a89a68c2848e2b28af22648c6a552a0267bd9bb22e58b8a007809e907888e76662978b88c6e31a954a3618912809a2968f481ad8a5cd86169867e185820a36185a619f8686809a296470846a1838476456919644585d612e8562759629755285a63618686120a2958b8cd86350629736590f20779091552cd863509f0a8be8c6e36185a61a1a0268e2899226a89a62bd8af22b2a2961ada41e8bba06e5af989e61c98d25ef954a5d162971698686244a30a8a7867e80980b28b8860e8a5630b84a81c98b8c0aa183a2e18bbc5a61a1867e0f08c6e809a41e857a06e2359dee961a30a7fd801e21f98620269a7e8bba463077934d907c4762a8638b36189128e2a3d3324a15e267a3c3266801e068a1cd8b8e2e28bb62978a596bd8bbd4aa8bb94698b8c1de4e2a2e24d363a3421929e07790e58e2cd86809a3a27dc929a169868643884828e263a341190e58e2c1de42062fb3618d458a5d7be57b9746084a2958bcc5d612e82126e962ef8bb943d8b8e2e250f81de4c862e38bb81de8b8936d8bbd48e8b8c21217585626ef62771699dd1751caaa66e84b275160eb3cb9fa283a4a7f3248c8a26e9f7229f4b572d5a41d893c90225a620f2448d1d87dc29a8d161d302e80d5872c04608f5bcb6e09bca0a09b39818e06287283720dd9acd872e0626a8838a8bb60630e383920de9a956e5db96)) (q (ReplayFast.packedGroup 6 0x3348a4a36b8dc651a81e22924dc72d68a4a84fa59d292ca4a5b0946658e91624568cb658785fe0679e9e3b08eb29088a823698fba6bc96bd334e4222a04cb73619541292d162456a13e8478a492d8c02a8664a4b32381ea361a20d291dc5e0a69c3d253d3e665b489729ba1250afcc8e37141eb07a85a62a08d860af86ca8058896244859a84f8c8e2da8b622918d1634f89ea2539fb6132a0cd253c9ae2534a4731b8c6a7dc894f06b9169225d16636b91591b2cc8e93142bf36182be7fc81e90afc2be2a086ca36781e251c46cb0af8a8207a855a5b1859a58785cb51985be58e44a706e9ece1d242bf16981eb1298ec67eca02e07a82be5b0961e45791562928a4632e8cb625396c658e8d36180946606784ba8609f8a3b09fce3b5889640a85ca35a8abe3e99f050afccd20af935213fc1de51b42bf33496420af9fb280b894e96aa14a12b81ea2908d86851969a24c96d224e84a63b1855a8ac84fe59f88f21808d360468c8651b819e5ad851e2248ec23b39fce3b58f623948e4a40a85ca1d5a2961b295ce35a4cd3363894e07a84a63b18a5a5a0a02e85282be2909fb2361848613f9356077a5a513fe27213f8afa21ca28a24380aa1489f268f48de5253e4220afdfb212985ad07adfb212981ea16b4233077935107ae02e908a14a36184861a085e2121a02e9089fb296a84a615681ea5b096d251b96428ac8c860678d361478ec23b39fce3b58e5240a85ca8a58d6a0ca80e625481de2538b1e4d48416808a04e018969659f9fee5ad869e5a9889292041eb1299fb2178a02e908a5aa1888ec61568c7e969819e33496c658e8d367a784ba7e28ec23b29fce0398ed63a0902a1728d6a0ca8b1e7c184163a4823239581ea04e812e0af4cd331f8d8e23d96468468ebe3fd8cd231896b996ae5aa5875fb31629fb1969d47236394657ecdfb22a08da636a8d86809a59285c96bd7eccd861628a82809a5a5129e02e12955bf1799fb116fcc8606785f217395bd129c5be1298a8296d955297096c23699fbe5af65c396d85be55484a62a0a59f36aa59d96dc4a62a085aa96444a716f8d8616892fe85284a61a065ab5898d8e58a614b85296d25b08d965b2614b96a8da285265ab5af8d8e5b3608396a87e282065ab59d87d659a45bf16a8d8680ba5aa1678a829648da636a861a5af9162456961e519963a11f8b5a93185ce7e29fe616f80e6307832a0b8841596ae5a61678a81969d6c2967c1e251b659396496d236a96c5964cd9236796c1963c03e1be807e8898a6964ec76e64e5eef0119eee95dc0f63918e7995ccaca2f68b198d7c28e28586fa00a89d677181f22b5a35d8d8c27628580468d84e770b69ff92b6ce762b6654f0f78d717d6cbfa7d6635b285a359951c0221dba199895c76e4ed6213029973d4f8d50218881e207698a64f8a0be7dd98ad83dc90a83d56572428c9616596557ddcda601b548f523a1017bacdde88559a736980ed5d4cc96244a06e6698d1d5cfc9125cf47ab1b187561ea574712880a605f573f16a81c95c9cc8e7dd56ff17c85fe5dc562324e9c1e8848f09523cf4a3cb91a9371c616371519f847a13d403d48e40397464679ee9403d48e46796fe7db97528098d86004900d4dbc90a829519f467936e52395360779745468dc9619b9cd9467d73e523972646791a27fda2565d4962203ba02e5d1625716989128c2573f46791a2523973e16989125d5dff68c2573f8c99746588c1e2077936e58896fe25297525c98d5e363a4225d5562346791a2007948e7fda3265cf9746895955e1f39622244975295181c28448d86363867e1859755951d6fe36a806d588d19e4689ff68c99746523a30a58897521699eeb07896fd588d19e4689ff6007a30a156a25655787ce8c997465cf8c6286ea1125d58d8636a9eea3519c562bc96fe5889f460d092fe199a1e5895c1a2216890e98f9dea895878e1d388e2873830633b9f5d150c20a080854194fcd8a36395ed866c9ca866653b05180cd510ca1a2af944194bc64e7c69eee25d8f991c7c8ca236a1ce0c2871e2a8652b0c18aa1949e5266d0828e402652708382a6402635b08fa35a2985a4b00a9a49948c57a31e8d92318a605947e1e60ea8a81945e4564884eff2948efd93fcde219f5f3f7cf833593dc1a6154a1a207261ff52a84ba523618703b983580dd2da03b93997dac1da43b5eff7bf80dd642c12e0489909614c6fa8d54fcf0688fcd383ce0e1eb98aa2959851703c26206d9f616d5c7768d55a230db9b5565fc1b605f59236488146688540331ea041376cdda86153ff54d8a814fed3fa7a49e2e2df9e314fede367918ba679353f77729bfa09b9c7d4f9c29e0a19b3d4f4dc6e09b9be54e8c4fa6e853831399bb5137d38213784f66e953836ef84ea75953670bc9f2d4d1c9da0e4a3454bacd9631e9f6941dc58e3258549333ddde78584ee1779c0d18ce0364e88632375863280d93a233390730698c96163a20e1839f0a1524dc73718d75) (ReplayFast.packedGroup 6 0x482454b0669f6e1a2854a1dfd20a418877b07790b91bac0b22a5a451152df6e1ba919a18385491bac19a006877a1ba854b16989ae0698c96152477b006860e1bad052077a499066df6e1a2906e48a89a626b89b6266898a482920222488e624b86ea47aa43a02a966264c87ce91491f24848a961d581ae442a0da906a5164888f7e3e1819a069955236c8ebe3cb962246185e222e91711bad20a1f8920224b89a626b89b6266898a1ba8d8606b97ae47c92661d5877e3c78f4a1de8cda2b485451dfd2022248f2e46a8b1e84f922234d95551bac7e2480892e8bf8f7e1baa07647c46eb26989ae5eb904e7bd8b169618a820d090ba576a51648881a6554a13e36c91860f784ba6df9cb11a2df6e47e90ce41b86ea1a292ae1a589126f4919a26b84ce26989b6266898a1b2955236ca13e4a783de06b855e12e9d7273f85aa11091191a2c75640e85ea24f868a26989ae26d899a2628d36076907e49e889224d90123d9892a3c48f324098f1e3d28eda49c81ae194929e17085c664c92361b1869e1f488ea46a889e1de877e1c08c360db8df949ce07290b91991bad0ce47e92561ba929e85b9247076907d1bad0ce47e89a626b89b6266898a06ba42e133919a1baa45615784ba076955236ca13e41f9d7210283de65f46eb46689ae26d898a269899a06b85ea1ba92ad15ac56a110866147ed0ce7db90dd433d06e07891fa435927243990ce4919fa6906527343591fa24489ae1a5801a1fba41a3df9fa249a90f66f48db2133a49a1739fb949ac5ee358524700686ca43da07290ba49947ecd9e36b90f61b290e5433d06e1f387e21fc924648ea43a4214d6334d8b2e35847871a4878541bd71647e90ce6bc926a8098d86076906e0049f6e49c5af35c591fa07890cd66ac2fe08a571741190cd48ac5a62ff4b3f1f3a43a48a4adf2ad89da2b79f128d44b3b2ce89762cf56f317a97cd5a9d5fe36895f55a6cd562e2864260e56973b88e9558acc963298df5584c1621bf80854ffcaba87a52977439d2a1359ef673d517312e916f158851d459c3a64d9514b83ca05d412c3323454fa36678f0f04e99252abdbba13b9d71231e3fa4fd47ab1b188921a78f5e2318f0e3ce87a926ad94209f9b3d21ac2126e8483b239901d1bacd361739f8117ccb7284f453f1ba9f6e14f894a07a85f2512962601b8de288180ee58445f31baa0be7db883a14f81ea21a89aa5b2953680589068c98a825b4895e5a585f2212a2f65a949ab07a953601b486b4ff9f6e51b8c7e82f946a20e81ea15ba0063fd9fa23cba0be51a9f6e51b883a805890651c895e249884a51746eb20e86ee7db853e07a953680589062a0a07e257886a076946e51294721ba88fa15b85f63ba8d36513486b1f3894a07a93524b3932e4d5a1b24d3856e801886a3fd882e576934117cc5f217e962914fc53e40889aa54d8a8240881ea51c8012076935526adf6e5b449271b187e62cb89268c7453f07a95362418a827db883a81f853e51b946a15e8c7a8018ff67e8a466513453f241a07e7db95362a085fa14f904a20e86ee66e8c568098aae3b18a82069890607289aa023804e7c584b23e89c4e6e4914709b9d11412c83a1bb99ba315a0262ab87ce069890607a81ba7c5914601ba3261ac9049451cec62a084b23e89c26751504b5ad96961a78fea79886c214cc53223849ab20e86ee66e81a624181ea072806a02d806e8c996ca5ada1c65a5453f24181a616481ca02682465c5a07e20e9f6e315894a07a8c9e5a68caa14f9f4226a882e412801e45c80ee452504b07a914526acd52045904a00789aa45b504b2698b7645449ab1bb8d5226a9dce459914e4128b764a5514745b80ee45151534549bb15a6c1a61648fd607256473188c7e159a0dd45ec58a44e4df32418df2258516b1c29029371dfa23cb8b2e1fd9f2921ac1ea4cf80ee4d4483b54d8dc645aa0167b68a82507894a7db917a076945a513894a5078a827db917a7db946e2a09472241895e1f3883a07a8c7a91985ee40a902e7f38fe25178b2e21a8efe22f8ec685ea182512517b4cf935266992cd45acdc645ea01645a517b2569f6e5b2516b2a08dc625681ea58f96b25b39157919902a3dd912315e9401371d3fe51586227db967e07a801207693391ead6f201a87a9292c7563d991211bad46a51b8a4e51541eb80b81e9172c20207f8315131c4c61ba408b23a869e1f486c602244ff854933e1fe933907ac4fe24485ca29281ea371954a2a08d9e45e91765d54dc713f85ca292954a2a08d9e079935513fca4a9648a82172a14a07a84fe43f8dc513fc5ca4558d8e13f51571728a4a07794713d8c73a22345cb1728a4a3d885ca07a8d8677445cb2a091565878a4a5b1855e1725157292916245681ea36191562a0a592325a20e0699f0a457c54e096801d455c1ea36199a93e9df0a1534f63552a1493b3c1a20724ecb3248a723494eb33af9ea13a0c8963b04e5702ea539371d3563639351152def61524a4b))) (q (q (ReplayFast.packedGroup 6 0x4a7489f1a28dca22787061a2818e59888f636a80aa2cfa452290857a22e8f863dd8cca3358c6231f919122ee282336489f1a2818e066889e37247ab063868a22e895a64c87a922ec18e1a29932372489f243a4a279a47b329091bd1dec90e6f44707066868a227819a1a2818e7b69f6a42346eb26989ae26d899a26281ae1ec92b5063c6ea063868a1c1877a36987b336a929d1dec6ea063877a1a287061ec923a4a7928295a92591ecc6ea063877a8b2887a1a28706842819a65187b222e8b1e22f86922939e6e37a8dda89f869e3e18f7698a897a4644ddb006a322906a62a3e1918e3dd897b31f856e25e48bb0668dda8b2887a842994641b869200688ba2939e6e79d8d6e79985e637a8dfa8c8918e9068f8a3f89a065ee911137ee27e84d91a937aceee49e48bb0668dda8b2887a651906e48d922e489a41a24b8f7e3e28f2e3f89c1e88797ba99688ba039910e450846637a9d5679da19235b862e7994deb48d922e9068f8a3f8a65a45097ba443846637a8baa7568d6e75085e6681918937acdea2f14ddb8b2887a651906e79f99762938a5248b9226443a41a3df8f8a3cb8fe2376a65a887914203984667578deb112818a4194ddb79f89a62628b7e7589e821198b191ece2ca21e906e1a489a62668b7637d9e8679c8b2e490477b1a286ea93a868a1ba87061ec923636a87791ecc6ea1a287061ec892e1a2818e1ba87061ec8daa07890e6293904e2b48b16916843642847b31ba819a06399461a289a626b89b6266898a65d929e06b90de004a2c641b801a41f811622280ea6c94707066889d1bae016252818e1a2819a1ba90e64ad92be36480ee496a32607690851bae0161a2819a41b86ea48f92c643b86c61f98d9a49a8b2e40b8f3a1ec8ffe03a92628c9908d1bac9a6063899a8058b7606699461a2906e369870643090f61f98a4e9198b2e921902a40b9e764328f163ce8fe221886ea40f47071a2a0161c19f7641b8a4e1f986c6369893e24181da4259fae9198c7a22491691c1c94a66992268c981da419418f5e2868a066818e1c1923e22fd2361ded0c2077801241947071c188be063868a0668dda1dea56a00490d5376c706372868922fc7061a288be85a81e641a4dcb07881e640f4d5b7369d3e0d59e5522fe16e22f4cdb906924d22fc1e243247071c1925685b868a1eaccda41f470706692a641b818e1a286921d787d21ea907e21f88be37287061be8d5a04c847e7544d5b1a4801a0459b211c1d06e06692a641f87d21d586c61c1a596437470723e8f363c58d5a1c14dcb49e89363188089356c69e49e48bf41f92a6266898a0068aa644680b6296807268047ab4a98012437418f1a2819a227906e066868a22f818e36a8d9241f923643792ae23ea5b2931919a31d819e85b925612a893e00687aa93248bf22f8daa336c1da437418f1a2819a41b899a262801a2a9818e04680b604588be36a923644690de296807203a992d22fd2a607790ed063c68a066818e227d2a61dec1e243b418f066898a2668aa6361868a269801a36a8d9241f911a4ab8b5a063848a96c8b068a2a0aa09883423798172105468b1a29062066921a42e889e077920a805877a22f489f42e868a418a02e227468b1a2920a805819a486868a482922242e806e3618d8a80492111a2c19a486868a90d8cd91a2c19a1a2906e4868d5a484894a3724d5b486899a2629e6a47a8aa64428a5a1a489a6262a16e47ca5da2a0834207e92024999c123c8835e738468b066921a41b86921a29062356920a376a1ee47a8cda90da16e47c8dea3d2a1024804deb85b91f23368d861a4a1ee47a86c63af8f2e7078b1e989918684690b9376c19a1a2906235692124868dcb9098cd9356d21a8098d86336c06e42e468b1a288be805868a06688be41b9202484921a909920a1fda41a3df8e4e681918642e80ea8a548bf41b92121fd819a486922234d8d8a2cba31e40c8f8e22f920a906920122fd21241b819a48692223628b2e34da31e40a8f1640b8f3a3f886ea47a903239487f633688be42e860603a81d5336d01650791f11bac7f623e8a4e1b191491a2c19a486906e1a286ea42ea02e1dec94a03b8dda47c46eb486922231e920a23da4361fc92221ba91f224ca53242e46eb48886ea7a689a60d087f247a877a24b92011decd36407a2fe17886023df91867e8847e091a08a35646eb1a4a0691a2c77a4828dca809454b2399ec1123e4428ad419b1a285a60668dea774419b269899a1a29f6e066854a3368dfa4a28b7616989ae14384ce26284ba1e1848e1ba47876ed8f124e884dd1bac01a04589ae2629f4617782ce1ba841622283a21e1a2ca8e892967688b867674f136ed84f21374dfb16989ae14384ce2628cf21a1954a1238aaf12e8aae7b14cdb1a28cda2378dd68574cdb1a2891216981ca2699b2a266854a24a8b7626b850e133898a375868611a847690f915241189ae14384ce8bc909924acdea89d468b0669f6e1a2877d227c1de) (ReplayFast.packedGroup 6 0x6e75ca71a587ba0635ca30bd86856aae54a1cf5a8712e9d715a7dabe6a6837269156870fe818923ac93623a566f820969e5a187fa59b570f1a5970e06351fb382823946dd1b66aa83720df9a6146ddada6fe837674f493f2d7818e903438324fa6150d5d1b60d583820d491f90e0c356733837e6a143570e083860d59a75720cc628aa5c5f3cd854d29fc9123b29f7229fa20d41dc9127fa81a67c29075713c1a60918c9d46adfca347489b46a8899712c8f62555a378fea1e23465a2358d8606518489b2269a360e49a2168dda360d89a69574c80a5745c3f29c9f71709c2ce7cb4fff1d58ffd707e2460d05c1711a86756f4c9f62a7419b06689612f3c81e2f35bcb30f8d816eee0c22205bb71a287ad6eccda25b6565b23d965955fd57e4c888064c4557f207880a57253074c181de55f5ba376b9bde6e884f67c29e116e8ddae6f784da75d4f5b3d695fa57c8d964bf96013d6d2fe1a24edb25f89928974d6b3b68f59213c7ba1ef8b1e039884e35a5b931338d2a311a20d570c4ae5705b7320b8965226d1aa2264eff0e48efd6dadb6a6dc9b660db9a456dcc3920d89a796dadade701835e7375b4f2dfa3ad6d1c9d600c86a1499d2663855b4327382a67a25b3b010827201f5b3325fa3ed6cac28e6bc5b2702f82720d791856c8d8721a798d1312cc6a3125af3008a6116a8c9f60bc8aa1695c18e54e8b75692c3ea05f5a177bd84dd680de166809d89682c2020818411680c5ba736597f5b991955ebd7ae65b42570958551577c32a0d795de94759772949e49651c1a68695933047996d64bc3aa87981e962cc0468d6586f55a84ba55f57af5eb9c71616dd8a1369bf9612ca0289857bb667828e74b57af0a99b3d5e0c14a038571704984554a4d292038422f08b84555a9ce3205480e12b8cb862ad87762b856630a0a3693a1c282997a36932fca1227182ae32f8e8508eca1a08e56232afa37e2e48a123a58ee22cc560b38ca539579e39e3a455572af83363a48e327c054533c18e3603853e319398b53a2d8b609f8e894e8c2fa08a408338780814e0c9ce09d8a1629952c72e784554adc07e4a5c00a033528b27a8bf62a852730f78d75446c6fa446526b00f813201f42370118235499ce2a0345257286a37655e8b35490c00601d523f1e892378dd8e7a39180f948ac6f61db93122a493b547ec34e6b351d701098b609f8e7a387807546dd1b64759a6a0da9a95475c3960db9c9546ddaa2729836674c51ab46a83760e183526dc51ab46a9a560d29a8546ac3560de9a311e1c7866015193205881e61348eb23a9d79463c90e02c9f8d462d18a20388064f0518b4ed881e61247874f898b1137c7861379bb51e1d3821e151872afa38e7d3833545cc022053807d45acdba259515308495ed452cbee8885147237a4d1450cdb6848511b00a9dc53bec9e63be510f17f95e5442cda2616504f369904d3c7c0363c750cf008a3a9022c93602245bf15785bd140c09a140509b1889f75425c9d693650870dda1f5152c932152507f0d5a38141bc06a69250676d3818d418e14e0634b2305b8b21414c8ee514504f160986d40ecdb695650173689781401da0a1ac4fff24da0d53ebc8ee401484717e88453cdc60e8ef4f333248a2a67d4f2316286753c7c9e658281ed3c4c9da7a24eff3bfa1f24d14eff00b877204a80d53bbc9622224dfb37e8eee6e382827054eef09d826a7554dfb7209c4a0a69b41291ca4637e9bca09e828a6e44a473bb8a460a482a27134eef6ce9b320ab9b4537ec26a09d914537ac7d64fb4ddb276a351371c68a57e4cdb7a2896e8724cd703d8e3a3894b3f3a7845125ecdb635e489f03b9255066c8ce35c418f227904625e8d86227819a01b818e46d889e076905925ec18e25ea026471497b063897a46d81e2227497b411889d257cf3640a8925227c18e42c419b066889e06391c5066df6e066495b3dfa41922fc9ca3eb48bb2428749227c19a227818e41681de42c489f063889e48a91b5227c1e242c47070789219066d1d6063c19a1c1818e43b477b879a655063d04606347070639046063906e1de8df2437870643d88ba377889d22ec7f21f5903e85b90c9227d0d637c90de24b88ee34d8c7a363901e178a55d1fac9ae2628c7284b47b37319ca20dc9b691eac2fa177477b0639536063906e43790e61ea909a1fb8da223d869600690d69068f863e28f763c58fe2670a49a1628bfe40f8efe1fa8b2e430877a43d47ab41b90de43987ee36888f6063819a006859e4358bfe906903e0458f863dd8f161ea90c2651888a293a05e04b9b251ead0d6006a17a401a4991c1e422063468b94f96a5063c19a1a2818e1c187aa22788ba437868a22f819a06387061ea889e22e906e23fa0c22578d861f3895a43990f611285ee2cb8dc63f68efe2f287b2426495b98e818d22fc19a1a2818e1c187aa22788ba22f90dd22ec1da22e48bf685903d22ec8ba66988be685941e41a48bf41f966249548bb4219a16)) (q (ReplayFast.packedGroup 6 0x61b957565dc436016848674f92ee61bc1526b6586762898d61a7987555dd40a54fc0ee4f5515f1879576785504f86197fd3baceae0f7a5b92b5e2be6fe48b70d79ad9130c3d671f443780984c222d84362b5a512785861e06996e690b8c965c7859a31a9ef64574ad710d891253194a654985ee785861e0698c965c7a06e3ba8c6e873953e7ac4437619a5123109e1663c982e62898ea5f092a24a99e8e41396c22b584366359e5674f838211e83de0f698c257ca50a9829e4a2959875619d4c643790da529951e549952217ba46640d8ef2619904e519843691f9d3e160847a50e586754792ee112954f15e8661413c46e5ec4eeb53d951e4bb880e78f888e6198885130e016130891284f8c8e3518d428c08c6a5538eae34a91c27ee9195130c8b63518d4227e84c2880a11698984ce7629976310a299130c4c23518d4227e8c427a392a24a9846e7fd8fba54e840a05f4c4303b806e7c444c33518af635089fa31394c643790da54794f65488fba80c8d76178904e50e84c252990da3518d4227e948a3ab8c427ee44c385e950e13094e122dc8b616995367ca8d1e19f868611d83ce6e4a4e276293f661b48b722da42254d8eea03b98a65e78d36181a01a785860e5c84eeb63c97c21819e161839b9a5d248b7908953622d85a67ca867e1a184760f3943a93893f522dd53653d951e54888b65198ad6795a2026cc8eea1a1858a65dd4a652284ce7ee4eeb548847692d997650e48b754d95265298d3611a86821a185e2183855a167948a50e8ed229488b63ba5f2b169a4bd7c4d3d607697f97c0de567bbd64e78a5edf17b92d57b0c2da71f56f37b79ec25bc98397b7d4ca54b85ee52a5ec317e86065dc5e9f0f593f57a6c0ee63a5e870fc9e15358c9c28d6438334d83824098d61589e072589a5665125e836ac9bbe0d79cb5760dab26ef839276f5d7f09f9b515d4cf325d44b2f6fb84da75f495f5f9869e5ff470b6fc9ad20d79cd1126cdde126453b31e8b2e1c286c614e470b31e8942293895e1b1870932ad9aa67b466b19a866e740425732a82552e1cd3a7608b8675f5e7f2af9e770109e73286823e55e8b313f6d64e0ee4f2f2fa8185249c7e6293892515acda66709ede15a49272cb8bca3f68f2e7e8892579aca1a2cd5b9b34d9e693f5c1ba3f5573315e97316d3cc966e65b472709b4d3bfc0ba3bf514b05d9149066cdba0665b430099b41425c7766d14c4b3228c49421c02a4254b4f27390852d1e13e2d18b4e2d5818e7dc512717f9125129c1c21295e6b1809f813f5c1be3f55e670309eed798c9ce8d854f301aa525004c622004514336797d1418d1423019061153c69653c425306a825215357b37fd97b1784c61e52c9e15774cd566af5dcf8338ead771c7be0634a7329c8c29768c18e8315d9f1a79e2974ec65a76b48bf284868e22f5cfb29a9cab8898085717de2e6f9827671b4a8b2a2890a3f95ae7068808e07258e727a8e75626ca561c34feb1b187d23fa5897785862e772572773f9d3d3eecd722bda0313acc59a06389123708d021329725131c71a1314eaf2dc818e7ed48b312e8fba1418eae22d88b23ac554f186954d624c90a345588f09a9be5611c90e02a99f95fdd27e221579b18c81de528484f34d860621350772878d25347c1a616289127ac8c96375a15e3479f0a71790755c7c59a325a20d5a2df667e6553f02a9cf9493c58a54f524b493924a363982153cc7ca063524f367924b6098daa63940f35fd94f272a988e248968a5c7979a6b9989a72a988e493924a0169946624984636588f27fd9eb203c98955a2dcaa6238922067979a6b9989a1818d3672a988e01698923658ed27e0989617585a6375a4465a24923077863114ec92214e5cab54d97f56b9e4225fdd7f66b994f16e6c1a6166a4ed6b9dae6078988d6b9df6e6259ae662681da18c81e2623a61e42698916b9c622364806e0768631247c91e6b99bea0e59a516b9c38e0e49ac9247dae6708838a790453b247a0fd14dc53a14d84c5358c6063585b8f82899416a9c2767165a5f67b9bfa0a99e4966ddf72353531b1eb931a569959e36395a94c6cdaa36495f543fd77a5db8d8e5dd405b12b9d9e0168bf606481ba43f405b37790fe167858a7678b068a2805a4c681ea1328f554c6dd9e2c190fe16784ae8a28aee0d0a1e51dec77a4c683720dd9ad54c6daa674e477b6fd9b9a0df9a5d016dd9e43f8afa16999b60168dde7678bd61de47b31ec9b8e0d69ca91dec4ae1a0931a062405b7678b062bb834237784ae30a90fe1629d9e2c1859e8a2877a0168262023817d1dec41605c87796e3db8e6f95d9f3778d456dfdb7e8a35d7b961a1e23535d770a08e0a8da5d730108a1688a5d632718cba62c5d4700aa58d64ad92a1175d436619cd2744d8b670e5d0f6439ad262d9a65737c2ce7375cff73f9cda0df9a8d73fc3520d39ad9737ca2a0165cb33918ea56e3c7b20d39b8d72adcc60d29d2970ddcaa70da62274f5c3770d834e) (ReplayFast.packedGroup 6 0x1518b7a6b69e561dd89d60149d3e0e180320ee8eba2bac11a0388aea38d4ebb795877674f8386054933d151cbae78f9ada7958776275805274f838600c843e10d894a223811a05c80e26c78e2e02e8ae68d58f9223c892e9068f8229b854622944ff28784fd2ebdada7958776275805274f838600c843e10d894a0568bae23180e27968e2e2b990961bc9e4a2878eba66a9ada74f9e560e183ba2d7966d3aed6920ee84ff0bfa09d10fc58213f9e3e67b805274f9ada3ae9e5610f8b7a4c3cbf62f59e4a2fb9e5910fdada0149d3e67b84fe3ae9e5678f843e008814a10d894a21e879a4c3a2e67369cfe02f80ce3899f1a38ea37e79687b66c7803e03e530f6b699ee0089d3e6fe91b60a589e67a28e6638c99ca0439b1d3cddada0089d3e0529bfa46d8296279a2860384ebb78f80220528436252838627587760388e2e3898e362b98e3a37f8b622b89e4a7968be221e879a1ed9b1e00f80ba03e44ff10f8052960443f0149d3e6b699ee0528436252843e13f9e3e2238bf62f58b7a7929e5a0ac8bee78a9f3a6fe91b61aac6aa2d34bef0ac814a8d29cda00886fa272a37a75c8fb671f8e1e81883ea6c744ff74f9ada05284fe7bb4adb7d9880695044ff1bda25510fdada67b805274f814a10d9e560e19f6a2de843e78f84fe78a9f3a6fe829637686ab3978e9e11544ff10d99ee7da8386008814a1a6877627593b6038a47638d9e4a37f8be22b89e5910fdada74f9e560e1814a1dc84fe4ed83ba1bd8eb9014dada1aa8ada2fe8c0639d9e4a78f964e78a9292046843e6b686aa2b68c0678f9c822fe9e4a39d8bda10d80324a486f2272812a1fc86a26c798423c183c60148e367369bfa0d780dd2b6c6aa2de843e6b684362529e562b69e3e05e8c122fb887e7929e5a2ad80526fe8f3616040530bb80b6014804a1f24f376b6a3f60a88c1b06e9dc92b6de561f39c822b6811a127816e6c780ba3cd9e4a30683d671f929278a9f3a6fe82763bf52931bc92913cdcbe68baa3fa7969e2a6fe803227583922314adb7209e562b69e4a05593b61bc85812b6dc822f9a2ea7969e2a00c89d605588c60d183928fe9bf9231c0e27c8a0e91aac43e6b6843625287fa78f986272086aa4649e567d98e7605b984e6fe964e78a89e68d586f2792830a27a998e1c787c51fec17a22346ab10f9ada1aa9e4a2e9993a16046ab10d87724649f6605b9b1e02e830a8ba9e2a00c89d6034a35638b88122b995ca53e86aa07881d22579e1612586663cd88c510fdada10f87fa795848a2b652931db89ca8d54adb67b8c0678f814e2fe9e4a1bf93b61db9e2a7ce9a5e11f930d1fecb7a67b87fa78f8c122fb8ada7964adf27087766144adb79299ee2b69e2a7ce9bfa69783922b74adb2ad89c21dd8ada86747fb05387721fe93b612784aa59a95ae0e4836e6fe9cda0ef9c7e0a3936679247fb1dc814e2de80221bf86f67929e2a2f99f3a7969bfa2ad8392276929110fd9ee6b68436252843e1fe9e4a4f19e3e22381760469b1e00f9eee61399ee1be95b9613c3a675e55bb67b9ada6fe9f0280f83460d7a5be73653c76b6843e39d87fa79299ee72086fe053802261380d22e38e2e7968e622b9a54678a9f3a27f9bfa84583466d04e7702f80ba6e49cd91fed9ee008843625289ea8fa8e767369c7e02f80421fe9e3e223887a05d811a1e69b1e03e8e3e38a8e560d1835e6cc9aa26fe47fb27aa3ea73699ee10d814e70088061fe876e4f19e2a7ce9bfa7c0835e56e849259e5c0367b814e27a8e7671f80428fa9cda02f80220348e2e3869eee67b86f601e443f67b9ada10d9e567da811a10f9e3e05d9b1e7009f761dd85817ddde4a02e99ee00880d238b8ae63868b6278a9f3a69790cd700c43667b9f6a05d9b1e252887a1e69c021dda5a278a5c0302e99ee00f811a00880d23898e3a03e443f795877210f9e4a2e986fe613443f10d98621f39e5610f83920db9bfa7369aa20f19c0110fc77210d9f6a04680220388e2e3988ae64219e2a7ce89f26fe8e76276843e8d15f6b252888e78f814e1dc9f674f688124ed5f4f0489b1d7cac7721dd9e3e7c4c72a78a5b277969b2671f5f0367b9bfa697827227a8e7671f5e1333ba4b9767c3fa6c742371458235747ca2a8274ebb7ce9e2910bc42e3ae9349720c7721db9f016e4c3c66c759775fe981a1a797e161be33671f5867272a379616db1e0489ad955dc34612c4c3b30e985e1ff98854cdc7fe4f5515f5fe880e4e9443f09c9c7d10dc43655d843d310d8a603b98f110fe02610f8c424578c965c7859a4cd9f0a0cc985a772515f784915e5314c431b2843f10f8c427a3848a88d9866160c6b278a443f65d94c654995225299e1217ba46640d8ef21609d3e747986e53192ee10f859250e4583108847e198858250e597765d8c424a892a6954597743790da954586f53d950e61b94e21ac9d9d61bc1a654388ee53da17a43e943a156a0b65198212720557710da276809843665d848674f805a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c022395a62e49a47176fe9ada67b802227f86ee1d987160539e3e1c687262739e491d9dbfa67b83460d7a5727369e5a2b383c68fa9f5a6c78b7a7929a5e2738a12818a22629947176b68e766fe80220338e2e3898e623869f1a6d09e4a1c59b1e0f49b3a71f47172fea3ea7369bfa6b6a0627c182721c5433b0289e2a01486ee6b69e560ce872a8ba9f2a78f9e4a2e987661dc9d3e30b815a4f680ae13447730bb84d11d9de4a7959e3e2e99ada6fe83921dc9c7e1d983ba30b96911d9c76610f477309d93823c993451d9c39200b89c204a8efe23182761c5c4c2796433b79580a278a80526b68e060ce46a70d19ec90ced9ee00886ee6fe83920ce9d3e052829637685473998e3238792b50cedbfa0e499ee00886ee10d894a0ce9e3e1c99e4a6979b423998e323959b1e4529e5a2df8f290cedbfa0e489da67b8022053877223180e27968e2e3989e8a0999a5e09c9e9e27c8be60ce8a1e71f914633b8715028c0526b685462b895ba74f8ac67958eba01485461bb8ae256e9ada74f8ac67958f021ce9e4a27287ce00c868e10d894a0289cda07d80be2d789321d99b1e05c94527968b922af8a128df96223a38fb22b98f9e8de8a5e1a98c820ab8c522ca476727280be2d7876624c803263e98fe6728e2e3898ae67c686a60cda41a2b08f65028ca0207fa2e60e8883e07e818e028801d3c0dd3e6b69e3e0568f020d197268fea2e67928c2a4a483fa02e9b1d3c0c76e05680324ed80e225c89ca3899e4a7c6a2d62bae32a7364ac71bb9f2a27590960e18aea3c093b62d781263f19e3e02f9b1e2b19cd956ecae215195ba79595e728095cb0e9a43d56ecae215180521bb9ada7ca95ba78f873a79295ca0d1a29d572d0963c08fc627584362528b5e6d180ba796914a6c755bb56e83460dba3fa7369e4a0f19b1e4c3c0ba4c355bb4258f023f189d62d7a0ea02f80ba56bde5a3eddd9e7364ae31519ada00c80521bb84362529bfa2798ae27958fb674f91b64ed9e3e1ce9e4a2d3829a3998e6a38c8f72672a37a6c79e5a05c94532f5a2214edc032056876e59780e13eddada01485462b89e566fe8fb60d78f92736530f04a92913eddada01485462b89e5639d9bfa27980321bb84362528b5e1db9e3e1ce9e4a3e49cda3ed9e5a4c39b1e61695e67c1530f4c382760f49c7d4c3cabe07b8e5a7c683353edd14a0f59b1e71f827694b8e5a07b4f930e7a5bd2d7c0327bf86a12b8dbfa00c86ee7ca90960e48f023c18fc638d80e203780be02e9cda6c78ac60559e3d2b1c73a0fe9e4a6d19e59151c69a01486ee6b699ee1519d3e0528ae22ba9e562b197268b98b7a4c38b5e1d14ac76b680521bb854674f99ee05280322b19e4a0ac89ca3e48e2e67280ce6c7800a02f807e7368e220fe8f728de9e593e4c2b23ec8e1a8de807e49a9e5a3c7c0426c7840671f4ac76b680521519d3e1bb99ee2b88f1e1f3814a2ba9e5600c843663e98fe2fda2e673680be0338e2e3898ae67c6a32a25c8ac22b186a21a989329068f673d98f7d3c7c6ee67b814a2ba9e5600c869a78f87461db80e238b8e262b99f1a1a889728ca9cda8b98b5f2a4a2a12bac0320e1877651490952b8dada74f814a00c9bfa46d829607ba03e399800a8e74547151984e15199ee6b6803201486ee79589d61dd90963c08f063ed8e3638885820d1836e73683be71f9366792828e285a0622999b1e2df83fa796458305180e1151d9ee6b6803201486ee6fe89e61519e5639d858278f8c061c6835e73683c68fa83be6c789ea71f811e7929a5e6bc471b39d871a7929b425828e651c6cc0639d843625289ea8fa9cda2b880ce38b8e628d4826609c829e71f9dca7c38a2a4518cee1c64ae3046811e2219b1e1ed83d26c94583053876e8d545476fe99ee00c877642583923c78f0609c8e3671f8e5610fc3d26c74053160843e0149d3e6b685462b88b5e2ba8ebb0d1a5852bacb7a2ba9e3e2fd8bd67929e5a3ae8e2638c9f1a3a981523e49b1e01293b64f1c17202d53b709984553e4ca027c19cda11583a209981f93aeca1200c99ca6c7804a05c80b609982ca71f8152033a32e1154aeb00c9c822ba8e2e3898ae67c68eba79289ca1bc86a13aecbd28b59e5a2ebdcda02fa37d2d7cae22de85466b6803210f805274f9bfa46d8aa63998e5e38c8e9e2ba9e3e2fd9e4a0a681521154aa76fe81ee2d382660a4826a7929dca71f89ea8ef8a2a2a985263408f552b8c5466b6803210f805274f84362528ae28b99cda73f80be2d79e3e223887a04681721e680ce6c78e2638c8e3a3a980fe35081e20cc82663e54b5f02f80320568aea4a48e267929f1a13fa37e7964ae36b6803274f84362529bfa46d8ae23998e326729b1e2baa30678f4aeb0569c820384ae307b8b4e099826a7929c7e27a9ff9151dada00c843e0149d3e795838627587762eb9e3e1518b7a3ae8aea79589d674f838600c8436252887e3e49b1e6728e3637f8ae22d79e593e4c04a89e82fe02d4ebb) (ReplayFast.packedGroup 6 0xe19e3e74f80521d79ada00b815a0388e2e3988e020fe9b1e0fb9c7e09a8cd908bc23a08b834696191b508bc38678f9d3e79680521d7822e7369ada05680be0a4a37d08bc22e86582390a4c96e3a4422f0e19e3e74f80521d79bfa2b09bfa0e19e3e74f9e5a2e7822e6c781420a4a4a671f42930e19e3e74f9bfa08b9b1e0509e5a2e7871a8ef845a20f841a0a4852a772445b7969d3e6c7838678f87a20508b9e014875e0f99e166b680ba0368e2638c8e3a3db8ea603f8b3a17e845908bc38678f9d3e7968b9e014875e17d9c7e09a9ada00b815a08b80e117dde5a74f80521d783ea7369ada00b85f520de37699780d10e1c38608e8eba08e8386280871a0149ada1e09e2a00c9d3e1d788c67968bd62b28ada79289ca2709cda02f80de2d78e2e1bb8e0220d9c7e5989b1e05c87b6809888920dc1fe01382ca28c80b6100883669549c31c683862319e5a2b69e4a08e8a020149ada1e09e2a00c9d3e0e883fa07e9b1e0b299ca3a19c7d231c23a0e180526b6878278a803274f875e17da19673645f702f95550e1c23a01491b66fe9ada1e09e2a00c9d3e1d785f679283862d345f708e805246d9ada1e09e2a00c871a74f875e1ce8aa60e1d6a6399423b74f80521d79e562e39e4a2ea89c208e9e3e6b6838605688c679685f671f8282285a3362748fb5231c9c26d188c63f1800625bce3203645f77959d3e1019b1e0fb9cda356896d0dec4d278a423b7958b8e79289c274f8baa0de871a014875e6b683862b1823a79685f671f828228589d273683fa6c78867049a33517dc04e0b2a3e202da06e21999ba0fb83b108ede56014871a0de8b8e6b68ac674f83867928baa1d78ab62849b463ef8fc637f864e7c68f6e38c8eaa2e99c7e0a09662510823a2cc84526c79cda17d9e852e9c0521d7804e0b28ae202d9b1e04680ba0364ac71c69d3e2b19f112e3c37a2d8d9aa1c64ae301293c52b6c73a13f4ac37928a5f6b6815a00b8fee2d349d32aea176561496f2ae9efa41f437b7959d3e6fe80521d79ada0ee837a71f89d27928baa0a6a34e2ad8aba79683ee736437b00b9d3e0de89da014875e09a8f123968e6639a9f1a38c8dfe4ff896d274c71a6fe9d3e0de82e63b18292306496f672a49656b471b74f80521d799ee25b89d21c68a5e78f81666b69cfe2b09e4a0ac86fe2b69b1e0fa9af271f4adb00880ba499a0612b0d9ee0149d3e25b89d21c683462979e3e6b6802273f81661d79c2671f804209f8ac279683fa6c780ba0348e2e38680752b0c27e01080526b68022059875e2e798b639c8e7a1938e2a3878e9a034917211780ba1bd9b1e78a83f208982fa6254a5f0d18a0207f80521d7878278a9ada73f802a0528ace2979e5a2f583fa6c7803e02e80d238b8e262b98e3a2d89e4a28780fa1e683f66954a5f0149ada052878278a802a2979e4a70991d671f471b274896e67b9d3e014875e2b09e3e0599ada00880e238b8e263808e1a7c68ada2b89e4a0ac86fe45c871a3c74ae3014896e2749d3e67b8ac26b680221d79e3e05980e238b8e023899f1a2b68ae2736a32a25d8b8e71f804209f823d2e3cbd22878aca28081fe10182ce6638b2b7af8aeb1009a552b8c9d2014896e74f99ee2b09ada008875e78f81660388e2e3808e267c68ada38e83a20fe9b1e06183ee00f80ba71f853e09f934a1c687e203e4adb6b699ee74f9e5a62d9c7e2eb9e5a74f99ee78f81660e883ea6c781861f087a24d04ac3014875e1e09e2a6b6802a05280e238b8e263808ae63869f1a2d89e4a2b69c7e010827e62d9e5a2b09cda8ca897608f4adb6b6878278a875e28a82ce4a286ee1a889728caa2a273649d325b99ee74f9e566b6838600880521d7814a0388e3637f8e2638b8e023869f1a4ff9cda1d783862749e5a2b0c14a00883fa6c7803e0fb9c7e09f8075274e49662d9b462749c7e7929e5e0b3833125bd9ee74f80521d79bfa00982962b09ada46d8f360529e2a038878238b8e2638c9e3e3988e027c68ea68d4896e25c8ada7968aea0fe83ee6c7a1ca71f4adb05292c52b0d9ee74f9bfa0a58026014875e795837a3c48e6638c97826b64a5f2e48bed278c0b60129f4d275c9d66d544ff2f884fd20fdd3e7369c368cf47fb2fd8f611dcc02a272926a889a3791d9cc121ce87f91aacada151c80a464443737a93d90ced8b655e9e690cdc13211540a33be8e71014dada01486ee0289e2a0ce89fe151872a8ba9e3e79284368659cda02f95ca74f815a2ee87165c984563a88e9a3ec9f1a0cd897225d8a6510dc0a278a85468ba9e4a014872a78f833a27f86ee6b69bfa10d834646d835e95c9cda79683c62e39b1e0ef9e6271f44370289e2a151a2ea7929ada014872a78f869210d876674f815a0a68bba1aa47672739ada00b8e761d98e2e3989e8a09d9c7e080804e0074767033880a037454715180a23819e291c5c2661af45476b699ee00880a278a833a01486ee6fe871674f91b605282961519bfa7a289e27b39e5d)) (q (ReplayFast.packedGroup 5 0x8e95e667b83a6014875e0b082266b69e2a91d8e76272a356047843d0e1c22e037916608ec22e6fe838608e9b1e0f1a2bd08edbfa1c69e4a08e9c7e09d9e5a08b80521d7a37639c8e2a6b68e7600b9f5508edbfa0e1823a8af471b0e19bfa1c6a2bd20dc9e600d827201086f6766a3711c6c05208b80de6fe83861c69c7e2fe9e5a1d783c66c780466b68e7600b81220348e2e3898e0238ea37603e82664fd82721e687a267b9e3e05e873a1cd8eed1c6c3be8af458300f813603e43876fe83867369e5a2af822e014875e16043876fe838679289ce796822e0f19b1e08e9c7e09da37639c8e5e8d19ad90e1dbfa796822e014875e0e18719160dada39d85810e1c22e6fe883620f83be0c283863b1483f6fe883608b83c66c79e5a67b80266b68e5638b8e0220f82720ef9c7d20fcec68dd9ec120dc0de796822e014875e0d1839e1c6dada7368e762af85837cf85f5037c22e037871a0d1a29e160471b03783467969e561c68836736836e6b6483767b822e014875e0ef9c7e20f9e4a0a39ada00888c66c7811e02e8835231c3c608b483f4d9822d1c6c0de160de566fe82930e49ad9037de5a795822e014875e0a49e4a6d18fbe7c6858203799ee1c69cda8df80be6b6471b0bb839a7c540df79680521d79b463f18e323ef864e03781f271f40df08b80521d783be7369ada02f8022037458379680521d79b463f18e326fe85827369ada17dc02e67c4583014875e6d18fc23989bfa08e9c7e09d93466b64293795829232a822e6b680521d7802216082f20e69f2d0a4de56014875e6fe9ada00b8292160dcda02f80de116ce267c6a3b90a4dbfa014822e795829267b9ada00b875e0ef83c66c780ba0378e2e39893460e1c1ba4fd42936fe89da796822e0099ada0a49c7e0f4823a6c79cda8f58e550a4c026014875e09ca3523998e32160423b0ef822f74f871a08e838678f822e0a48a021169e4a2ee85f60d181fa09982ca0bd9c7e6b69cfe05683fa6c796621938e9a11783f662545f774f838678f845a7928bba0a4822e08e871a014875e6b6815a17d9cda02f80da3898e327c68ea63bd845609982820ab9c7e772804e8f884021499a0117dca020e883fa07e9b1e0b2986d116cb620a4d1b66fe9d3e0a49e4a0e19e3e014875e29742936fe91b674f80521c6823a08b845a71f826a0e19e3e1d782927369ada00b815a0388e2e3898e627c69e8a25ca1e9116cbd228789ea2b282020b9998e1018b290a4c22e) (ReplayFast.packedGroup 4 0x1d7802608e9c7e10f9e3e1c69cda6b6835e17d8e2e386838510fdbfa0de80521d7878278a9ada279871a736835e17da1f28d4437b014845a10f82660de84d21e5437b037822e0de99ee10f82660149e566b6875e05e83e20f29b1e73680ba0dba3ba3a48e327c780da00c9f12278443f08b80de795843e7929ada0f59c7e28583d671f83e26c783ca7368aba0db8fc90dec43e792837a71f80526b680221d7883e6c780ba04780d238b8e0207c483f08b83e2037437b08b80de795843e7929ada11682c210183be6c79cda030811e2b7837910fde56037822e0148be62879ada10f845a6a8883e08b80de09983ca7368a1e2f99aa21bb80521d780227c78e2e2b990960de445b0149ada795875e6fe83921c69cda02f845a17d471b08b83ca037443f014822e037823a71f9ada2878be6795843e6fe9aa20f29cda1c6883f67b8ada1cc87951c6c0521d78042008871a38b9f1d1c6c6ee2b98e1a425917278a872678f443f014822e0379ada795875e0e493463998e3217d83ca7364387010816201d423b03783d608b40df08b80521d79e5a037823a57999ee0e19e4a10f9c7e0a39ada39d8022446a38e78a8e721e08e2a78f814e034443f0e19e4a08b80de))) (ReplayFast.packedGroup 3 0x4cc6ee1ad40df1be8771014c16604c9b1100dc22e037837a00d95e60e999ee4d99e4a014828e130405308b80de0de80360e9936679295e667b80521d79ada39d80220f59c7e010823a1e09e3e05386fe034a62e01f423b014875e08b837a00d83a657999ee4d99e4a6b68e7678aa47627281468d54037037822e0de80521d79bfa08e82660e199ee0f59c7e09d9e4a66386ee1cc9e2a1c6803627986a27368f0638d9ada0d785f50e1dbfa09c84c108edbfa0de80de08b80521d7823a67b871a7369ada00b835e17d8e2e3989e8a07b89ce78a9e4a0c28732663423b6fe8052)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,14315832778760),(4,9981535748639),(13,67174460),(20,7328115626091017),(21,16934035070599),(22,63275665),(24,26757124263),(27,13213634720287),(32,14254623869373444),(33,18151616028681),(34,4088545417140809),(40,5318230894447972389),(55,2003297341852884489),(59,8812358572575),(60,53520460),(76,30655220297),(99,105667),(101,2310319754711430687),(102,66968801),(107,2236279510273802961521),(115,31998188233),(117,19662099983374),(122,45154860),(123,20075359784997),(124,39487557129),(126,30646816933),(133,17074570515112),(135,44124717),(136,32928518309),(137,26486067365),(138,61165733),(140,4473632454087039007),(141,10348542382067215),(143,20217226874374),(144,20217230544390),(148,8668024526164615),(149,8140671397221014),(152,15829951401606),(164,9016009993247269),(174,8701967509033095),(175,66974401),(203,20486200251919),(204,64311461),(205,5480321169726905865),(206,2021525393110224393),(207,20492646372874),(208,61429931),(213,31721608237),(224,1182883431013940491807),(265,9024756070339272),(267,4041288542347887153),(269,2217327442460668109328),(291,31720032301),(294,32397160621),(297,8636141513575609),(303,8460704588861608),(305,4439754863541833366),(306,93363),(307,63532211),(308,51728549),(311,32797451428),(319,8425104671328905),(320,26619485319),(321,2092913248070299698),(322,4330504077833441338),(328,59873477),(332,7613456511757974),(333,7614007475531431),(334,1994558679715344850505),(335,59070508),(336,25549696675),(337,8458294943588881),(338,4511584128113225),(339,62490254),(346,1118066744190846397993),(348,4330716142911122449),(352,9505357214520329),(364,1755653242558547256356),(367,8736113192479),(370,15967660888739),(375,59855013),(380,66974415),(388,66945719),(396,37791760),(403,199463),(410,9055672137183280),(418,4584116886454989352),(425,51726893),(426,8458294955917905),(428,53579973),(429,30655221957),(430,59871429),(431,62214309),(434,66974449),(435,276136600307456582733022214),(442,8742247068402241),(449,8739150377304607),(450,8385584908761133),(453,62212649),(455,8460291593298569),(459,22860613667),(461,8460290119529128),(465,15970888681608),(468,65397473),(473,8213379964560009),(478,16791217694765),(479,15419385651264),(481,8953900371606604),(489,8742248277701297),(490,31332594341),(491,33330098216),(492,7330466882428973),(506,34290632385),(510,4277625826711773321),(520,3101056443290811899919),(521,1034822491254899875849),(524,16593392081550),(525,2002453400643193353),(526,605636479971047366762558),(529,13218600484383),(531,1922197339406156447254),(535,32405565645),(537,2021310365301480973),(538,3320923421500004905),(549,55999251029),(550,16241463478317),(551,4042416295539687455),(552,23391087145045),(553,23380215509077),(554,23380214458948),(555,8948384123342879),(556,1071571476084488433719),(557,9016003412645413),(558,8776878598490248),(559,567737463881955609432098),(570,23380213668425),(576,8777430504675472),(583,16248978067501),(584,19352823839),(585,2310319754713010736),(586,65397441),(591,16662522611874),(595,2996169743513440806),(597,12393708111573072),(598,28329629755984),(599,2217291276224692521536),(606,34288819390),(618,2996169743511343652),(629,3840053625231882),(657,8175442374248489),(658,1126947984770588252745),(666,12674635349135400),(667,213845),(668,4620463520475881648),(671,4620463519929299106),(672,25814925356),(673,4494115958587740834),(674,17143550546628),(678,8742248823246024),(682,17074703667368),(683,1211225922516896920401463),(693,9018903611078701),(694,16455282543241),(696,14389258296969),(697,203589),(698,1211143742593697291259554),(703,13238136266074680),(712,6732125588233865),(715,8315765919873081),(718,25168269336142),(719,13799979043018792),(721,17556951130786),(725,34290918095),(736,8460567284127789),(737,2374828527234306827313),(752,3609646662479565376),(755,3396510735841504813073),(764,17693313178308),(767,26223145105),(782,4042487292420735057),(784,2347211963526798688287),(786,65398450),(789,115408),(791,30255718093),(807,13081444699286),(811,8953901983034518),(813,66940545),(815,12674429056479793),(817,17143547122338),(818,13238136269230136),(819,4619721136704389182),(820,34270642220),(821,9466659827618822),(824,8777773964948118),(838,17625670340792),(839,65372855),(842,64318643),(855,4331345753986341440),(856,2165675975338118662),(857,13449243307596862),(858,174907),(863,17626476960958),(881,2347212527856511148072),(882,26210255425),(889,8174891275718697),(891,65389249),(892,63292097),(894,4186670920545378345),(896,203559),(897,53578405),(898,10387094950400016),(899,4476029125313745484),(902,203529),(903,207625),(906,201485),(908,207629),(910,199439),(913,207631),(914,7732335187937758230),(915,211743),(916,219935),(917,9432437393461764),(919,201509),(923,5316783586016496644),(928,41772171861),(930,2001853407536357385),(939,17556010027170),(940,4602449121288745634),(941,1071571583011859230253),(942,62212653),(943,211767),(945,23129511976),(946,9024342811586744),(947,29039333511),(948,4512343256755734),(949,213819),(950,4620674419600751778),(951,1033992172710515187718),(952,208751),(954,8988677133926061),(956,222017),(961,208709),(962,7588219999861902358),(963,5005534751367688),(965,215881),(966,217929),(968,25953922736),(971,4638196298225622152),(972,17625666908327),(974,217935),(975,45665796693),(976,4330717392616596032),(979,193365),(981,17624981915776),(982,2291727615370012459560),(983,7444104811786046486),(986,7083676930625537058),(988,208745),(989,215929),(990,1034856863838970322959),(995,220001),(996,62218923),(997,5478632319866641933),(998,10492233063878159),(999,7155734524663464994),(1000,6202225922679304),(1001,8672216549772438),(1003,25855734884919),(1004,203625),(1006,2365785303252466227874),(1010,1913118077396995599),(1011,33074254471),(1013,64581257),(1014,7191382288587428),(1015,4511929872980553),(1016,217969),(1017,8495405637407428),(1018,7158254836297),(1020,31326310597),(1023,3805764099283529),(1024,13081444705449),(1025,7367579029037225),(1026,2143575159334322085929),(1027,32260022326),(1028,14680279575992906),(1029,2183725488440119856),(1030,13238136269214249),(1031,605636479971047367548990),(1032,66962103),(1038,17555867403426),(1041,51216927),(1042,4620463863264006309),(1043,1173364178742023685177375),(1044,2310108442731264085),(1048,17555875259042),(1049,59082385),(1051,26349670917),(1052,34425111223),(1053,4620463864207487160),(1057,22279761463817),(1061,22279759104525),(1062,9980594127391),(1075,18147314506249),(1086,27026074769),(1087,4584398364652896314),(1089,64068269),(1090,8330248759849),(1091,4472477235042847),(1094,7225763712521),(1096,13238137075837505),(1097,1127379202644706606614),(1102,29039357576),(1103,31998451401),(1104,4584391826630541882),(1105,15830354054807),(1108,4331348501553240613),(1109,4512343263576635),(1111,2069717038861641622080),(1114,66962128),(1115,5588619561848558102),(1118,29041716872),(1121,2001149307240846345),(1122,4042416641282449992),(1123,15970890257065),(1127,17556951106722),(1128,3483510826905657386),(1130,1211226843013882478948514),(1135,31191303849),(1150,1035019521879539994128),(1162,583804440609583474438838793),(1165,1025200829231714276358),(1167,1025254872427242722310),(1168,9291425160892934),(1169,7894718998413855),(1170,8953898744463956),(1171,63275703),(1173,2021525393107865103),(1177,9329083434669060),(1180,17626476175025),(1181,31998188177),(1183,4331844943832227982),(1186,8354738748100776),(1187,44124806),(1189,9432437527678468),(1210,2292093906378340425),(1215,66945726),(1217,7892863562567711),(1219,7226434788877),(1222,4584398364663153192),(1229,2069715347879191941648),(1241,31319218341),(1243,17144221635222),(1248,12674084645129765),(1256,61174437),(1262,8458432946446417),(1263,66974391),(1268,3752846776486359593),(1272,26746787483145),(1273,5851883828957705),(1274,7895474917122637),(1278,8390129546748476),(1280,13238137075837496),(1287,59087561),(1296,5378642594998538279),(1297,4581572671156539422),(1315,7570571696713),(1324,34139046463),(1340,4186670233060135433),(1357,115393),(1358,9024753373904034),(1359,2069715348913343446544),(1360,67239607),(1361,16593392079502),(1362,65372801),(1363,5769119446458726448),(1364,66974398),(1366,34289607373),(1367,54631112),(1373,8457467241504813),(1375,4330644818406711848),(1378,3573301278731210887),(1388,16867993410216),(1391,6697271503648311),(1392,16588959195784),(1395,2002345645007969798),(1396,2346417354303252746257),(1398,7444458926604590623),(1399,3464544723768461837),(1400,31729209509),(1401,31856085641),(1402,13484006623442474),(1412,18156055973897),(1416,2273726899629872650),(1417,3527802104301559248428),(1418,9059389608657079),(1419,17142210727062),(1425,8812358838839),(1426,4330222602856731200),(1427,31863181509),(1428,9024343216844969),(1429,17625659043497),(1430,13238136269226551),(1432,20217631886863),(1433,33350345965),(1441,16451918452369),(1442,11302996611203639),(1445,188203),(1446,4584114682192515647),(1447,6697147352766988),(1462,4511926108057119),(1465,65367715),(1467,13838701380753),(1468,17487009734719),(1471,8457458489781791),(1474,27836911761),(1475,32397664910),(1477,5480321169726905869),(1478,4330222602858561593),(1479,34425137335),(1482,34288803473),(1483,32400837777),(1484,6767925744923152),(1485,4330505730185798208),(1487,33464593544),(1488,67213509),(1489,25948398222),(1492,2365677284681624408231),(1493,14869493531793),(1503,8601647826961570),(1506,123617),(1508,65137347),(1509,27836912305),(1510,19352823866),(1513,2310319751359136315),(1514,34279887505),(1515,4185192348230111782),(1516,26084459665),(1518,4185542257601958439),(1533,4331844944100663438),(1538,13354303824520),(1541,45698302549),(1553,27836650129),(1554,8354456611933320),(1555,34421957285),(1557,3681987379683697216),(1560,8458432946422353),(1561,6489096153942221352),(1562,27560072356),(1571,3752770632618889767),(1572,9024343486091465),(1574,3027304756852055626248),(1580,2165675699789123087),(1581,20218437193225),(1582,66962110),(1590,66970317),(1592,34273583759),(1593,8460567142556327),(1602,12112894108175),(1606,193335),(1608,6202225919533582),(1610,12709263508262928),(1611,23666968705),(1612,2995179355451432461),(1617,27028450961),(1619,14311925762056),(1622,4295601049061874729),(1625,310085840761616112217781791),(1626,4185614698131509797),(1628,1921456566119264700936),(1629,4042416647720438336),(1631,17141257257014),(1635,16455825723560),(1641,4265087228740127),(1642,61164169),(1645,4620463176341357730),(1648,6777925769438981673),(1661,17625670865080),(1662,7614076736053896),(1664,4618383304041723963),(1665,66940585),(1666,31993716899),(1667,67230437),(1669,32812658852),(1672,11836817702444),(1677,9024335145683593),(1678,12254926890029),(1682,12117622989448),(1685,1211143742593697291271330),(1695,14316511207469),(1697,4618172192153956407),(1703,6363594053566636080),(1705,3320497155124253221),(1706,4277590092449682118),(1721,29039338119),(1736,4331350700576512581),(1738,3699312110344713),(1740,16524544678060),(1744,20080191621641),(1747,33468277419),(1754,8316591373581357),(1756,34418826957),(1759,6274935719748653),(1762,3428939870628241453),(1763,2996169749554024996),(1765,31721605165),(1766,8813154432567),(1768,13081439665212),(1772,2183724730906603039),(1773,4584399468469748264),(1774,4620145757716584592),(1777,3753480100155259448),(1778,17556413734078),(1780,8742248285556901),(1781,10351223251427879),(1795,3897631716421735046),(1797,25953923245),(1799,33350310059),(1801,31317905061),(1803,16799276025964),(1805,9019316742717485),(1807,4494221992884798626),(1810,12393711334111312),(1811,25549696681),(1812,4617889892538796553),(1813,67226317),(1815,4186670233060145193),(1826,13285719089709),(1830,67236035),(1832,9020485780458121),(1833,62496963),(1834,24817405272073),(1836,156431),(1847,16036109568655),(1854,2165675696031014921),(1857,25549692993),(1859,5304618468047348236),(1860,2714739674823610618889),(1863,8460287827070629),(1870,3429218514818857009),(1872,2715964798449518404138),(1873,1108825956161721212425),(1880,2327981689942330895),(1882,34425111230),(1883,13149087813775),(1884,529875304121149771747844),(1885,2021311396764721167),(1886,67197093),(1887,2364179410627099641865),(1888,8316178224148525),(1896,27691393679),(1897,67207863),(1905,27969291918),(1907,8988814572872866),(1908,6693912584157196),(1914,52785287),(1915,64843912),(1917,8953905211867265),(1918,34410426513),(1919,14821433010072120),(1924,2300825099303413960871),(1934,7612353908386950),(1944,3947874892925455),(1945,1838984329988415503),(1948,2273762503968181766),(1949,2273762503968181769),(1950,32945314504),(1951,2273762495512464905),(1952,6485628802854957),(1955,17072545407096),(1956,8319469927309884),(1957,13449243308358715),(1958,2291727610892758587935),(1960,10915272985439766),(1961,8530935482505890),(1962,8530935485400226),(1963,8776949331227286),(1964,65367688),(1965,34418825929),(1966,16383207117454),(1967,27836912270),(1969,8774195442942012),(1970,51730597),(1971,64329925),(1972,8742243840086558),(1973,32935873159),(1974,59085457),(1975,5075285695020048),(1976,1173364647401716808240264),(1977,15966583967789),(1978,63275693),(1980,26223138860),(1981,124083),(1985,20493313791503),(1986,125619),(1987,17074301002407),(1989,45174949),(1990,199467),(1993,15970888650887),(1995,31317905573),(1996,52529829),(1997,4638442666026172607),(1998,27432946341),(1999,18499777877514),(2000,88229),(2001,59857061),(2002,201515),(2004,10281058111080964),(2006,8354807868908204),(2007,8742248823245992),(2008,31061003926),(2011,127713),(2012,8777776389260450),(2014,34426704615),(2015,196437),(2017,3665026610401800),(2018,8322989964814),(2020,34426708670),(2021,13449243308617247),(2023,67232461),(2024,211839),(2026,17143548969655),(2031,66970302),(2032,59089097),(2033,27836909713),(2034,8777913827689634),(2035,215863),(2036,6903670653176275999),(2037,4584110352465445406),(2038,30255717009),(2039,27836912273),(2040,4620463863129805496),(2041,8989021002106018),(2044,67236577),(2045,26080780937),(2046,8460291593556135),(2047,12393710260369481),(2048,65389264),(2050,66962136),(2051,59093185),(2052,34423030417),(2053,130785),(2055,32408443537),(2057,131297),(2058,61167781),(2059,115329),(2060,8989020060222626),(2061,1885031735394134163472),(2062,310085877799219447712748094),(2063,665327331016819347974),(2064,13238136269744696),(2065,6777925770110085697),(2066,9024341603627192),(2068,9024756205596856),(2069,17625656942761),(2070,4620463863129796758),(2072,9293627406424585),(2073,23667758248),(2075,34425131191),(2076,26268053304887),(2077,8809134463561),(2078,4584114684210496016),(2079,63292120),(2081,8531211309384866),(2083,1211226662799667695289506),(2084,2291726486094651376144),(2085,27955367951),(2086,2309262227331653700),(2089,16934036673174),(2091,17625656946352),(2092,17625667178168),(2094,16936052298390),(2095,63292049),(2098,1135511821040401456898184),(2099,34289608370),(2100,4620463864878575817),(2102,2291811122908271675),(2103,2310108442729425464),(2104,27835835022),(2105,13449173777284155),(2107,1173570164832963957310),(2109,4620462897025347720),(2110,16451784221320),(2112,45656349257),(2113,23380886597717),(2114,30117261913),(2115,14251012465295),(2116,8812358838864),(2117,8460705125734572),(2118,21319293627935),(2121,45664485973),(2122,50939031),(2123,66971841),(2124,4511930547219000),(2126,34426712814),(2127,66974446),(2128,13217250433055),(2133,32400841358),(2134,67228389),(2136,4331350711309991953),(2137,8493544826543240),(2140,34426708663),(2142,52784809),(2143,978832084474884268042),(2146,34423030479),(2147,8952248132759136),(2148,1182775521852833964088),(2149,62215845),(2152,13766487777417),(2154,4511930544069176),(2155,9981401530911),(2156,8949356814462480),(2157,66971873),(2158,4476745906694712),(2159,25922836148309),(2160,33350345893),(2161,3982992300347912),(2164,4830535838628321796),(2165,4331345823513493562),(2166,605636407631978352910398),(2167,32392698532),(2168,64313509),(2169,23666968621),(2174,59089089),(2175,16517131429406),(2176,16731107334316),(2177,34418825873),(2178,34418823825),(2180,33464593553),(2181,67232429),(2182,2347067844215687135248),(2184,4331880128472752271),(2187,67213997),(2188,3212766662235806251),(2189,32399253649),(2190,63281857),(2191,4512343256755743),(2192,9019448516961325),(2193,65137387),(2194,27971625607),(2195,34425127632),(2196,605636407174237379394619),(2198,13354303824521),(2201,44376711),(2202,8671741968485545),(2203,9023860289133218),(2207,12393710260367437),(2210,31854776485),(2212,17058561815569),(2213,19661703626254),(2216,31854514341),(2217,2217651881828673725065),(2219,4331349470479708726),(2222,9024756070339240),(2224,9019859906361356),(2227,64327877),(2228,6203733590430247),(2230,4476028846124334607),(2231,14315683863083),(2232,125057),(2234,31326309001),(2235,7613180688280719),(2238,23666970789),(2239,12393708111568457),(2240,9024343484254936),(2242,14869493531784),(2243,7262026296771153),(2244,25803128375),(2245,34426670743),(2246,25953923217),(2247,13449173917819502),(2249,59087505),(2252,4313617168253145736),(2253,2021310365301481487),(2254,529606906612591493387268),(2256,14389802781321),(2258,2021521471400058893),(2262,2165675699789123078),(2263,3842321375579657),(2265,20969114574857),(2267,8953905748738221),(2268,20218434833926),(2269,20218434833935),(2270,6489096157701104168),(2271,20493313791498),(2273,3537025986808805417),(2274,1182775521852830816824),(2275,20218434833929),(2276,9504111942439942),(2277,8212346883627145),(2278,2346201177255962234911),(2281,7050081599793216),(2284,2291726977644797936206),(2285,8212348091310734),(2287,31320526473),(2288,31333396642),(2289,8950041578339895),(2290,8946743043718672),(2291,16036109831814),(2293,18500448966159),(2294,8212343653732998),(2295,9059457927827623),(2296,16448426692230),(2297,16448426692233),(2300,2217886914946063751336),(2302,31317904009),(2303,13149087277704),(2304,45176454),(2305,6061620638275615),(2306,4331345823513493534),(2308,6415392532355103),(2309,24275188479543),(2310,24206461151824),(2311,8460429710954664),(2312,130753),(2314,32399250065),(2315,65373879),(2316,34425111216),(2317,8953899163648609),(2319,15691842407049),(2322,1135437763496281893053070),(2323,15969947840648),(2327,13449243308651070),(2328,4329517264937441311),(2329,26267917517371),(2330,2347067848484752515150),(2331,8178677567555720),(2332,8953350883729571),(2334,1178087050759530154631304),(2335,2953788875111890972717),(2338,54366865),(2339,7895343928743952),(2340,8742042119266984),(2342,24462781470),(2343,14868013198472),(2344,29039088273),(2346,4331351331427132047),(2347,25924320133691),(2348,63282889),(2349,8742042127131304),(2350,8671190052327591),(2351,34410426541),(2352,15404454132753),(2353,66972913),(2355,61184197),(2357,7083486392946823),(2359,9024343215819448),(2360,34404913317),(2361,13628773830791),(2364,33470902445),(2365,2272847681100185424016),(2366,16868673166021),(2367,30249680056),(2368,34290098855),(2369,4620001234596689965),(2370,4476031397495134376),(2371,3396510735975717298221),(2374,34290123454),(2376,8743638051393),(2378,4331669437106188977),(2379,13689750181400079),(2380,605636407174237379393055),(2381,27025810055),(2386,62232773),(2387,17626476150449),(2388,34288796834),(2389,4330220952379228191),(2392,27835834895),(2393,13449243308357151),(2395,27834008719),(2396,8425382100427436),(2397,10381453501928454),(2398,31998451345),(2399,31998155911),(2401,62216357),(2402,12393708110519885),(2405,6019629290723229201),(2406,25952349869),(2411,66967745),(2412,66970295),(2414,46226083),(2415,62216363),(2419,16524537583779),(2420,8706852508228258),(2421,4277482336005998728),(2422,66970285),(2423,8742248280051849),(2425,17074704208552),(2427,30249676976),(2432,16930540973734),(2434,16383071298190),(2441,34426707127),(2442,66968759),(2444,8354461990884038),(2447,52792994),(2452,8742248277697169),(2456,2310319753507403295)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33749,get4 s33749 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33749 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39d8f0e200987229d8e677dc8d412fbcdae399438737f81c60e18e962fb91710e1c46e05d81ea1c2838669f4bef0f68d7a77d8e9635184b22c58bee3bb8efb4648f293bbce6206e8e852fbc7ce7298bee3bb881e4574eef60a8e672028f0d37fc1c60f68d462fe8c0611c848a07a918a2c09fbe4c68dfe4109a7e2c08e6657188021f795b6575890a9528fe5399cd9e5744dff567930a56495aa2029e063559e3520ccdfe6be41c720c8e960719afa6bb8e6609b992606e9b093a5cb363bd8e8f3be8e8e3698dae57c4e8f57b8daa57e4b373bb8b3636b8d9a57d4b3757b8d9e57f41c745c81c611b81ea20c8d46418926a05e9a7e1c287a22e591d691a41c707188321538d4612c8b3637a812232acb1232a4b37351883212c8346071854e27a8caa3a3871e4a4812a2cd8b966b4471f27a871e3c94b3704a8bba6b49a7628687a22af9f065a58b353a3cd4615384b227a8cda32acb3a36b8d9a41e8fba5034b3b50190822ce41c720c81c62f9914a32a817a71783872e5838532ac54e3518dea0488bef12c8b123f441c749c81c60489ad1071cd4620c927204684b227a81c62e58bee1c78f264a44bef4ad8bee09c811e6904bef35192b62868046396834610799862fb8abe3a38e963808ee2090850e32a879a2d08d521874cab0469275071c11a27a8caa1c781c63c9c73a3c941c71f181c64a4c1226b14cab0468e5a4ad929232a9a414add93269952930d18a1a09c99862fb8abe3a58ee22cd879a49dcb16221527335189ea20c854e3f492726fc9cd25779ad149ccd4620c854e27a8fd211b906207a81c669fa39649ac94e46dd1b6475cef68ae51b777d91933408d41071cb96071506327a9276982a3f13f4c4b241793a62cecfba81e483311c81ea20c89cf6bf9aee0d79a2520cc48a3518c062fe8b7a462883241089ce71e9e466fc9e3679888162008b0257149cf2de8b3a71b9be67319e2e0118abe273a35a3649e712cecb7a1e88b3a575a15655195c620095b52cec7a23678daa2058b3a3f48fb23808a6a8dd9c71410d0424c78d9e418932920ccb7a567930a20c9c6e6f99cc678b8046273a35a3639e362af9e7120cc80a1fc959220c9595462cd462fe917322e916706e8be5452dc7a79182766fc41c71e8981106dc04e06d858a0719e391dcc77274b9d020ad999d0a5c2966e1999e0a99d2d449c2e21a141676679b067409d2674b8cc2751405301481666674fb70b3873a8684e5b3ed8e59412c912412507f01a8cd93fbc3fa30748df2ad9e710aec8de0ae4e0b38298b53e8c30e1a1471b1c68fa13f1ce0a64398b66b44f673d9999d059c16674a471b1c6812e6c14fc31bb888d3efc16278c4fb73db9ac60479b113dbc14e04d9a25371d5a23cd8dc53d9c1466a54f635ee828209f99dd2e9c45a2e99b85297c0422974cdb3369a2604b990d3d6c1ae4474f371858f593cac94e1d988b91a2c68a5808d9657c4f271f2888937acdea6994f1f62a989e36398ad3c4cc8e49ca1393c3d8ae5ff8d9e6274f0360197fa36398013bfd3ae4ec8d8e4e94efb568959e36895a53bde13e0f795513bbd5a25678d9656a4edb0f583ce35f436f66199e20db990d3a9c9ae3ab854d3a1d3d276d4e6339899d939dd29a4838d9e4ae4e6b2069189253ce6a2539c5939ace6a09c93e66ef4e6b650826e6714cef71e9bf209c99e522ec8ba33b9dba09b9be9399daee09c9af9398dbe609c9c6d396d9da643812a6494bef2fb99e538dce3678786fe6754e371bc86f66774e2f2ee8dea04a8dff6c582766bb4deb69082766b243630d89e41376c1ba67d4d5b04fa48d33bccee22e4d133449bea65082b66ef4d13344829e0a899dd344ddba0a999c533bc28a09d9bbd336c122051992532ac11e6504be72f997ad320db1a68983926bb4c2f0e49abd306e6260f38eda09843636fa83627324be72f982760a399412fbd9867c199252f9dbea677827271c48bb71c9b3e0a89c5921fc7ca22e887d2f8de326f983926b14bbb699812a6be4baf0fd95392eac3ee710a2d262c4ba709c999d059c1366c1400f059800d2e3c1ae2ae4b631a19df52d7cb5e09a82826fa4b5f6cf829a71c463f18f96fe5324b4f7b287912cfde1e6c3a33671a4b3356781de50a4b2b8cc86792b7c40a1a04167059814a6b14ac70fd8681014c05267681426494ac36cf9aee6fa9d626fd4abb48492be367929d038c2fa1a140db90d92ae4828d924a9400703680060384aa70679125297c02201f49e78ae9df5278c332353400f643815a00349db23287c9274c14a67949c318f9d3926adf727f28d262328a3d25cce028dc496f0ac827e71c48c75019412363941520fd986679996e1148ea23a68e021e5df1a51047731dc99de0aa9db91dcc2b20ab99c51c6c15e3c346a328a8d1278445f73559839130c3e61a042970a599420ac9be90a5c29a0a599dd116c9aa0a5826a65b443f1bb888105ac16a78c438725498290dec2de1a1423b2848a1a71c422f1968b3d) (ReplayFast.packedGroup 6 0x3f983c61538a860458b3520fc056168871620f896e33b871a0fc868125be3fe1a0483f1c585a235180562b3839e0f19f5a11d883e2aa885a418483f396818233b471735181ce01545a30159df635181cf2c1a5bd038d41a3679409015c05635180e25798716073414b20f8149038c1ce038926a168896e11d832125bc0e2073926a16880560bc8685104c54e399433b3228f5a7f241cf0ce80e2351805628081fe84f81ce10484168be82f63468c6a8788af626a899a2e344172c19d79104c0e2073a13e0ce90821058b360c88596104a13e187468b0038bee1cd44173d8868a71041cf038a13e0ce8056351896e1058a222c5926a0bf8a9629e81ce92a80560ce80e284f896e288926a0bf8a9629e8192073cd462c58a02073888e26b800e2fb8b39288c33a25b8416038a13e351805607f81ea8fe8fe645282660be8a9629e81ce046810e0639eaa381887a2fb887a3c3841e2748ab20d4865a72d49d3749876e74a441f21e9ac26b198626c841cf28081fe274841e06b8af222381cd274c1fe1cd8aba0039eaa223496f0388d460158a8e410433b015984e35140e30158fd2038833a1c5dca249a433b0ce80564208d4675e86eb35c8ca23268a0207f8af60e1865f06b86ea484433b01580e24208fd23518a0249c9df5052dd362e29d2d038c14a0388fd20ce8d52197883e1a284164578d723548d460158a0207f810e063838680c916607a414b3f4833a3c980e23f4833a354865e20f868a4208f3645789d2052998646d99dd197dc427259d366679d2e3d88b8a79f433b03890823f49df6188833a046865e1a28ab21c5883f2e68bb679147171a2918a3f1468b3d8896d197ddf67108f621979bb50ced08277d80e23f48d46015833a197c59e0c840e34208fd2015871619780e28ae465f0158fd2420868a1c58a2220f811a07f8d463a382fa7de9ee23b88842063865e0e181ea2acd1722e69cd20d49ad1288c2668ae483f1c5868a04690823f48d467109d366679a968ae82668e38e7a3878a5e1bb8a9a2888d711c5d0823f4805677d87160389bb51c5cd461c580551a2c83e015868a0be8fd21a1483f2d88d52015868a0be82664208fd23518a0207f8d727de8c9a2d0883e2e681ae7349ad277089d22ac80be0d4865a85f483f3cd915e05299866718352196883d3b8cd7223588ce07f9ca61d083867b24b437109c9674d999e3ca8a1a8e38abe10781ae39f9d2a2bc8ee2221879a2d049d32749ad12d8c0563f490821a282fa2d8468b4208fd235180568ae833b33b9df600386221a28cee3d9842a11181ea2c588861e681520ce52731a182f6177526b01591bf1af8d4525bc96e65b51b702f8352588518b118883e3a88e024629c7a07c9e45462e34a74451731178ea23809d0e0d49d410cedad26999a766438abe0ce400f003999e6a5814e74a51670d48ab270e9cd279d9985457dad26999a7679f990d3cacf2a710514b9388055420d07a0154fc76a58fc6699507b3518b0696150432c1a2893f4c0563f48d460e9847a8a24fd33f4805641082f211d8d4657983a607f9df635e8d720f688ce2358c9a328854e7aa87ca7b297f683293ba3969e2e78d8b8a3cd50633368ced410c47e3f4cd460158fbb0e9a289015c05664b4f2b7259d3679f999d3c9c6161044cef3ee8f252fbc1ce107cb962ef9d35073dd2a2e69e35015c05611e841e0f68d7a10783da015846607a84763ca8d4677d8fe61c281c635581ce69f8bee2bc8642487983a4888a8633b4bef973888622381122a591be00741cf2e5873660e98ee2fb88161fc9882073a469107cfd23bd841d1cde07a501441f3ca80561198fd211d8fe607a870a1078d461cd9a7e410a06e187504311d854e0c28a7a33697f681e907a7aa473725487362e594053f9cc6a3504fd301584763ca9df635c8c9a3519666350473704f87353cdd3aa5048daa5014f2b11f8057015992d371d322371931d3bedfe635c4e8727ea4dd33bcb8a231dbea6b2835e73241c76f79cbe0d79abd015c1c601588c65528ced371cd964ca4cef1888f361a2c68a37148c712181c5015d92e0718482071805623185a622e48c701591920718efa0158116351867e2318e86254846a07a870a2e5940604f8ced231c3da1c74117464894d015d1723be8d46071a2ba015a5de924846a07aa50a1c29a7e0738b96231811662f87a233b86663ca4cef19f83da1cdc15668941171fca3b2633405733b894e1998f2a7d78a22924846a10781ea94281ce69f873601581153eec8c63658da25064f2b2e5895223198ee0559dd1398ccee3988b96254940645481626504f2788694093bec1c6121992d071c1c664b4dff076943932adc3e3504ba774a988e71b4b5f2d79c428b49d2d116cba61169c410e1cb123ee41c70e18dfe3a581c632a816e25391b62f94cab0f68d7a77d8e9635184b22c58caa3c98f2a3be91653c9c6427814cab3518b162bd87ce7298caa2fb8f263bb91713c9cd9a20398a53bbddf6)) (q (ReplayFast.packedGroup 6 0x35d80ae326992e08183fa6959ea685689fa07a8ac60dd441310281890c5c0560038b6a2dc8d462b2831664b82060fd9a562c3a2a66124317015800e2dc8b6a35180ae102a5862c5a449095c0560038b720638b6a3518aca55483f6274992d085e42200341cf64b83fa05040af2b281fe2809a55003c73608585aa07387fa13f800e1d987360858d460158aca3a183220c58d1a17280ae31a9f3268da1962b783462c58a2e34988d220f8ac63c389be04682662db84561078e9a3a78e2a104840a09589aa18f900d104cb3e1db84126c4483f07387fa35184fe1d982160c883161cd8d1a68d8b160158aca3a185ca31a8ade00380ae2db88791fec7661cda05608544ff1d98736085a0560738d460158aca28782161cd89ea1d987fa0bf992e08184fd1fec1ce35180560038aca2878b761d9a0f913fcfe620f400f1d98736085a0561d9873608581ce35180562b285a213f83fa64b81fe280800e0bd82fe3468c6a2b78a2e67d400f2b2800e1eda2222dd888a1e08a1e242a46d13fc1ce16887661cd8d460158aca1c6814213f8b122c5a5ba1fe89022218b6e2cea08d13fc76607385a2050871a1cd8216351805613f82f62ace5be64b44ff3a184fe68d831513fca1e2a584fe2ac992d2a1df7246a476701583e21cd8216073805611d847a11985a22a187660c08cd91d9cfe607a85a20f783ca3518aca3a1a5721d98b2207f95e62b78e5a2db88892c8cd463a185a22b281c67a086368589a7e2228b6e2b78e764878d964814adf2e38e652a1c1ce085847611e85a2271c30a336483f2e38a851cdc83e1cd81ce77d8ade015483f1cd81ce77d82162719ca20739df61cd883d271c736073871a05f8ced1cdc1ce77d847608543a378b99da1be9e19085c2161cd805635189c628081fa0e8a2f9271c3fa64b421735186be07382162718b352b1cac62ef8bb274b4217085873620c8d452b6c18e21e9fca6244ac774a8bb678b445b8c38c39085c45a1cd82160738d460158aca27a8a1e6638b767f78842845871696e8e65116cd461af845a271c73620fc83e015433b0ce8d1631a8f5a7dc483f2b1992d116c7360738d462cd883207385a21cd8056116871a2b68141116cd460158aca0738a1e2dd998e7af85a22cd873611687fa050473701583e2085954a1cd476724297961d98d251efd9860d799411d9cc922dd47371cd81ce0158d463ee87662cd86432f9817a37a9c5e11b895207a83ca0f781c6190982a2ec8787732835e6fa47672cd84b216883a61e147370738d460158aca27a8a1e66383e22dd97961b4a57211a846e1688cda1d987bd085cd4601582160739bb61cd88331af8b5d1cdddf61209bb60858cee0f887361e1c8320488de9104c032874876e731a52e71b414305084121e1477b1778b5d0dddee68798b5e20f877a0dd8cba2718baa6c14ac373283526b24a23961992d274c1fe39949bf2749a9526ade066af876e780496f0e7869e4929975073cd4610581cd20fcb5e20f9ee51c7c34a73047171a59dc5073cd460738715050c142689471704580550c3caca39941173518bda64b4057045a4220158d4686581160158d7a0fc81161c78d460158716099854e2b3820635c838680c81ea85689fa0c39ee51c5c7161c7811684f89e62d78e8d0c3c30e32e87791e1db0604a9d2907bc2063be897a0fc854d045cd46015a1961e181ee1c78116167831507bc1161c5871e052878635180562d782062b3911e6ed85a607b430f7b9814a26f89fa1de830e0dd9c4262c9b050ddc3762b047871c58d4601582062b381161c7814a2ae9df607b85aa1e141436a581426b1483f0c387791e1cd462cda2a22d747375798cd91c7c0563e48d4507bce8607b45a31cda07a4e98d9a503439f3c087863648d9e628430f6999d62689422f4c2932a367931d07bc9aa346411735180568658115038cefe0388d9236a940d045c11607b839e3e8883e3518b1620f8d4604581ee1c5839e168822e1ce887a05c830e4a245a3045a2ea351871607b839e1fe8bee90c9bb63c78a222e9876e8e1439f07b848201581ee0f09d6a0158d460e78716045830a0f18ace7d6871e2aa87321e2441305681266c4422f1a08b2206241ef0458d460158ace08185a207b822e29e896e05c841125bca7a7298e6508bc1ee045896e351883e2c5a2ea015839e27a8b368e18a2208b873a21e81722a8830f28987c908bcbee2e9876e3c341ef045896e351883e2c5a2ea015839e0d18ace1fe9ca62fb87362d08ba66f99d2a7868b3607b830e397822e76d4b433c3880a3bb483f20f8d4525bc96e1684a236a59a6609a9a4120fe5be0154117288811620f91921a14b3b26b8b8d288c116288883e1168b3646483112accace0818b1a3f98b8e7aa4a2320f896f0158d462b382062fd9ca632a411720f8d4627a80562b382062fe83c61538fe626e8a8629d8a26045896e1f28482222496f351805612083c60e781ea3988e5a371411701582063518ace2fe883e) (ReplayFast.packedGroup 6 0x2c18efa08ba28a0a544ff106830e0038d464108299106c33a02b841a1c6833a014814a0c380ae4c885a61dc433b0c3800e0fb871d0c3cd460038202014830e13f854e0b7824e0b2833913fc2ca0fb992d0cec0562b3992d0c3cd46003820202b8052093833a0c38c2a1538afa2c08aee82388ca242964e21f430f0ce800e09382023518bd61c5830d0cee05602b833a106e13e13f433b003840281580ae55484fd085c75e03440530858d4601489ea2fe8aee2c181fa0d0992d085c052351800e28a80ae0809f5e08583d6153833a12c8af6399433b0038d460148a2a7d7833a41ca3bd0cec00e08583d628a805235189ea2a8846a02b82021539f5e3f99eaa5fd9eba93881ea0ef8e5a69f870a2e582e710d9405085cd46014800e28a9f5e27a8aa202b82e60cea13a08585a10ceca2a7d789ea2a8890a0808aca14484026958b3a7f2a0a645185290b9c00e351805228a9f5e82b82e68f3801a28a9f5e1fe87be4e8992d0b9e3ce0068a2a7d789ea2a8890a0808aca7f2a4b9014c0ae003820235182da0b9833a1068bd22fd8a8e15380523be80e1106c33a00382e60b680ae10685f618dc71a0dd45f700382e60b680ae84e84ff1c685a1106c33a0038d4627a8a2a0808aca18f433b00382da4494263003a4228c58262989a13e35c8e8e27988ce0a5804e78e4263908800e3518aca10085125548d768568e8e329a3e60a540af098848a02b411781b841902bc0ae0cea4e204544c32bb80550cee216098429b130992d098c4fe00382620a683ce35e429b0a6826213f80ae00383ce0ef846e07a833a938870a071969a231433b0a69df6464826213f80ae0038d460a6833a77d452b0808a2a2a8890a2a1433b3a183ce0ef846e07a833a07e9e821c288c60718b8a18d85f50cec46e07a83be0f38e8628a8aa29389e821c281c618d8d5660e8b9669f817a7ac9dea8f3429b12082631de84fe02b800e351826235e83e664ba13e1ba9f15098c77a13f854e02b800e0808d4677d8b361f1919205282622b3a2a20a58fe6106825e32589ba7aaa3020ce890a1f2887a0a6441b0138912703426300380ae13f877a77d87c6464992e106852a05f804e0988a3641247c71de80ae77d84fe153800e0808d463a187fa346833264b8ace7f299f50a6c29a1f182551fece86153820228a8aa22428a862bd8ace709992d1dec00e13087790a6dd2a6f9829a78b47bf2b3820228a8e667d7477b02b871f1908d4513fc0ae0038d4613f8bda0fb86431af992d13fc00e0f5800e0fb8a323518aca080992e28084fe18fc51277d8b3a39944ff00384021a040af11e80ad07bc7be64340af02b84fe00341676f8871e74940af18f800e02b82ca045cab235140af35180ae045863e1a181ea5c38b7a099811a061a1662fd88720c99f3a059831607b8d462b39f3a003820209383e601589c21d99e267879db27808cc215ccd5660f43170598ac20c58572330865a64a86411d9d97625b87375fb8d8e5fa46432728a6a29886fa28499e50c5c3166b0463f88580ad15cddc26aca34a72d4317789a34a730411700383ee02b811602b8d460038bd60b2818502bc31602b800e35e83e615c85cb0b1992d15ccd46003831602b8d7228d82021538c9a7aa838623588ce35e811a0f987ca64b826600382ce0b29eca052874a059825621e99da7869b1278b80de78d451328c82022dc8ae902bc0ae0c5441f257981d02bc00e28c8d462dc83ee10080ad0cec8ca235a3010c5c00e0938202351831664b8ace0fb83e6153833a77d841e01584ff0b7817d107c2e605f433b16786790c5c00e073c2ca05f40577dc8d19003c00e0158b5a0734217050873a1c641cf00381ce085805635183163ee833a12c8e962dc91d63bd83e22c588860dd8e2e717433b351805608581ce0c58fba0ce89e61908e8d0cec3163bd800d0c5c1ce0858d4615c800e0158d461078d46015800e554831628083f664b4317351805600381ce14484fe845a5ba0c5833a0508ac61de93210cec00e0738d460158aca22189022d9877a0ce43170158d4600381ce144a11696e8aca28783160158d4600381ce14484fe2dc888513fcd46015800e107818a073821635184fe15cc9e620c8e8d13fc1ce0038d46015851210784fd144cb0e2c5a4e2104992d13fcd4601584fe683a11513fcd46015800e07384fe2b28b1296e95522dc8eea31a8ad913fe3b6663441f2dc8b6a10283fa02bc0ae64b41cf073800e08580563518b722da8ef611e83e20f283de119837635d80ae07a88ce2358ca632681c6271841e69f8e5a2ee83027a0863614585725be441f063888622287827aa874a082830268e9e82144a2ae46944132dc818e0818bad0c5c7163994257618987262787d262f41cf085800e0158d462dc8b6a09583160dd841222181ce050840a02b44132da8b722b28b0e10480ae695820664b44132c583f628843773cd8376368a0910ddd3a636994090c5c0560038b720638b6a3518aca0c58412))) (q (q (ReplayFast.packedGroup 6 0x21fcd5e4f641137ba846a9088a2204443172018a1d044c622169859e162953625b84ca156831620f84ba06e887e63a940a4a895f262892a6111801e2039cf6666888604b81126c0487f20f84ba863867a22c887e7e2812e04e999922cc83a53da1aa543483f403948a5d3974a5c88d8a03b483b88f8c4119eccee116d53e4bb431718885a6167858a54d896e156845a403867a22c88f60c5881e84481de52143174b493760c59301116c4ba25e845a20f81de54c94fe54a951634d8c86180880624c883925ec97a26f883f077883d26fcc7e59189c2544943603c881e294a38925eccee5918631116ccee506845a4bd8c861809fd125bc97a5ef896e274497b10a89be271897a558910a5b74a231678b1656c8d49287c93289449e706e86a1274d7c252980ee5e749c735797a1270d6da24849bf8a4938d211c80a21149ab4e2a27e4df497b591979925bd7c236297c5257cd363218aa5240c00e1329d89142c26614248d70039d89233cd3a1a0426b09a88ce7149d7d09ac8ce658826a66048cf66b9c526e748bf1e083b922cd492077937121fd52290295251fec18e04387f9142ca5a142483f20f9fd654c484720794f920fcd8e365952920cc1ba06447fb2628ea5140c11214047c7843a0e11efcd6a849466b19a9dc9140c6e2140477b01c98991dcc9122d18c8e2d5a0523ac8d151d9c87a064471f2f0964a5f9471b7ff88122959a9d1c5ccea34388e2018996a6eb9b360a3993d1bac9568448f7e7e884591a8dd6e05f468b324a0b919ed00e3658da25d6442b10a8d9636897d1190c812293a19118fdf3a3f6445b506814b4e3a0724dc411705281150b8c2e21a84257116825518dc11a39a45f70088e55037c2b203741ab06a9589172c5ce22c45c7053922915cc28e75c452b1649c4d144cdce29f44ff324a059130c5ce56f44b30a098b110ce1e696f9b9510ad7ce36397c9003cd86003441b4838da2485441744d91323e7440707694050ffc1e24bc43a3239a3a50dec1de417433b205880a5f5432709d9981059d4b20594317294a6610c3cd3617142df2419139054c1526429921054c15e04e81526404053014983d0b5c3421e489821ae42970a5815205799110a6d42a8e695710a5da9a05199a1098e0364eb424f34d95e9059c1668f1970508bc1164ec41b74eb8c6218c411704592d9059c8468c49479052c5fa7b7414391990363bc954d045c6064de4057069a49d014d4d203b980500dc036003c00e01483d200380520158d460fa864102bce360e84057014800e0fa814200380520fa85ca014800e10183fe04580ae015824e0fa992e099800e0b38d4628081662de800e080897a2c08b062bb80da038839e07a89ba0328c323819a766b29ac26b4a2c207d8abe22f40af00380520fa85ca00380520fa992e351841600382ce3468052101814a0ff8d7e045805609382023518aba31a9eaa02b8689045c00e0458051015c00e01483ea1728055059cd7a77d405700380520fa8142043818e0ff8202351805654e8a02975405700380520fa8142015811677d816641e8325059c00e01481160fa81420158d4677d8b0607a8b0209183fe7378a923fc81667418765050c2ca64b4057015800e01483ea172405700380520ff840635f8116043818e09382023518142052832613080562bc8af67b28f0e5bca0f621e89a9050c2460fa9cde64b41170ff868102bd00691e405300381420f5820208b82d6153804e3068d4657981b60ef83ce02b80520b79df630184722c081ea0e780ca77d9ac6071870a1f7880a2008d56098954663140530508d4608b800e0b583d615380520a58aee04584190a5c142003822e0b581b60f5854e01480ae0808d4612c8b162c48af60a5829a242a08e28e9aa90a6c00e02b814208b82d686842970f597f5098d87661e8d925f8422f06d800e05083d60ef83ce01480ae0808d460988c0611f847239681ea0b78eda08b829639688c669f81ee071870a0a986fe3559aee4f287a255193f10a5cafa07e426306d800e05083d60f380ae35e8cda16841b7003814211d82620f381b619f4263908814211a81ea11d848600383d60ef83ce01480ae351a28a07b88c6071870a2e28d5641f9415050cd46003820202b82960a682de05082622c08b060ce81ea4c6839e10a80ca6a542630038d4677d826228081fa2bd85121ba42df038833a0dd429b003814246f8299050c00e0a5805202b8202351830e0b282de0c58b022c1833a07a837a19e80e20e780ca19e81427b9969e6a58bd68b0843215c9ad10dec3e664b4317003830e0b282960c59df664b83ee0f98d790c5c00e0de830f003829601480ae0808d460c383160ce871a038433b2d6854e3be43172c18b02167871a07a8b7a0998b2a19e8c2a0f990060c5430f0a580ae18d829602ba4221c68ced0a5cd4600380520c382961af833a153992e2b381ba106c2023cc80550cec04e81ba3e10a5c0520c3833a10684fe1c6854e02b800e0808d46) (ReplayFast.packedGroup 6 0x19dc196077867651747631f888a519dc1960778416515a4b251a453f065853e19d853e105960e512960606588e624b81ea9048762255a5323df88c239395da075a562585476302a912e44a81961f387ee060a10e585453f14f8196113819607a9646590864337585a677e453f321841606588e624b81ea81c860240990328948a6e39487ce20788061fb864214f818e453945e8a580e67fd818114fc196239892e14f966a516a5628a5464307aa07240c8e524cf93424ce9ebe039a2964b3453f2289fc5105c642105819624b81ea14f9ffe3df9fa21c5a072113c44e4cc471706586774cb81de5124643105853e190860e1c58ec616786751c5d2ce065892e07a9ffe3e28fe23e18f1620488e61118a561de8bce1a6869e2b48792516464314f819624b81ea7ff8f7e1059fa220486ee2398642077a56694c935231d860e24485a61d8a4f5190e406065444f077944d105c416065892e07a853e7ff8f7e7e8848211386421838f21190c1ea5899641113cf8229b819607a8dd61a1859e163a4e218d98163d54417065892e07a853e31e8642156a31a065892e07a853e7ff8f863dd8c7a4ba8c523168c4e046881218888e6178a0ee894a1da34c8b26352860e1058ad25818ea240599c2113453f14f805a1c581960778716493932e240819607a89c24cc490324a93511c5c71601692cd1c5c71624a946d1c5c19624b81ea2398816255924e5128a7a3e1453f51a87165b281ea065a0765a486ee24b87e28498a6e0778f824d3a2fe14f47e31698c4e3758d1e75e8a391c5c196252862207a8d5e5a486ee06581ea84488161f8934e14fd70a5a8419714f9466298934a456916207a89221c596c203b806e5a39ff658e95c25b696be5879946184967606596c51c5ca624d2915a45887167fd9eb11c5ca624d2915a4589ff65878912298934a456916258e8a7e13284ba2a0855e1739d66240980a06c9f161c58ec5298ca862988a812a1d46607a8a7e5b0963a2a1961e18489225b186067a58c7a40a8f76810857e1d88ec52a1d63a07a819e3b4a4225b14a7f58e81ea1698d1e37584ca75e8aae5874a630769465296dbc213e9dd9093c6060939e95248c92214f96ad248d46207a8a5a5ae8922586819e1828c860788a8258da072077902a40c86327f38e528a580e65d184ba45b8ec5248c9225ad8d1e8504a5b24896b60788a470af8a81248c92229181ea01b4a4707a963629196ba6889e9640a9fce016a11a5ac961a065994659c4a4758d81ea184a12e5868c4e26fe11a646965926ae50626a9c320da9b7926ac35a0e39ce922ada1a09c9c8d21fdc8609c9a11211d4f24029972653483f0a39a2d20ec83a68783966bd483b0e3838a68a4763183852919dc47619d44970f283c6153414b0698c9d044c14a125a5ba0448bfe5ec475b32581a65d48fa65c746eb0439da11aae5ba81983f20fd854e7fd46931a49fc6063454715186aa4f09336501467b0e989e118dcd2a350449b324907511adbba87e414b0528d86296431726f97c1052c11293c814a0c5846a54d952111ac14a0c581129669536044948a298846a2968dbe543952629189d281c8a7a40a43170c5814a044849a908846a9668676291867a1ba952a52494ae90586351bac112126814a0c5a42211aa59a19d8a4619e85e2044849a31e88f6211896e894947659194a119ec846540953224c88f62558f863dd94963eb951918dc81e90695150c5c14a044831611aa5ee4bb431718d814a044849a11aa59a19d8a464b492f64bc92fa4b585e24b88c7e23d831518dcdbe296414b0528dd6296414b044a59a044867a1ba8636052a4222518112126974a63c819e18297c281c8d36409902e40c8fe239481d604e80ea04f98c211a867629198a203998ea0d198d6404875a49f8b1e0fd84022f28bc62b487620eb8e067429c467278a160a28fc918dc11218d867b11aa5ed18de422044849a19e86ea18d883e2c58d4a1e4973a5b88c4e1a688ee9599f7e22a46eb077814919ec14a908811207780ee11a8676291883a5e746374aa92ae3108b1635287928b39dea007414b0528de2296414b908811212686220529406504863623d8b161e386321f3892e1ba414b908811219e941a502846a19d814a29190324f78f8e201a41a18c467b908a1b2044846a19d8a46126867a23d887e4dd935a4d88932659487f21f819e3b488f6044849a26a8f8618c8a7b3dd8fad291cb16352878e1e483ba0eca2ce1ca8726291833121fe422270939118dc87e5044547151863529ac906200ca2e007463718d9872200989d298c1127054a5b044a4bd291c3e60c84a3b13284dd28dca7a8124a2f0268ecd288cd1a0cc8a451a2c90a1a249e7324890a7f849c723288da0724113169859e04446830bd817e602810e0634113044849627189e61a049c736f8112125a5ba2714a1f3109525271c58a07081b232b97b126fe1d65f1497b30f88e125bc93224b80f122ccaf67a99fca834467b19e9409)) (q (ReplayFast.packedGroup 6 0x7859e7c5848210c41af7c28d49063c01a5bb401f1258642120801e0638685007c48204481960079f162269c1e352401f006848204480a6007824a06b418f8c68d3a0634497044819607f8206722448f0039e150edc9124ef83b3006a13e3238db2132919e3128d3e8c08ead0c4c38a6db4233006801d06bc32280a8311063c1120658d42352a5be7d0866e87940db04481966f6866a0d69cb9006c0da08c894a0ed801a0ec818e06b921a03b848e47c41af036823206b801a076894a0ec818e42380ee41a848f20b8c55036c3b6036801a0ec90ee42e90d642c915643d42330ed81ae08c43b70ed84760ec89ae2628c72350898a04481fa26b867268543b704481962629f4610c41af269898a1a481ae044805a2ff8b1a16784ad06bc692036801a063984606ba0260ed84a225b80da00683b243b90ba42c90f643290c28428d3617ba03906bc3b219d906637d40db06b80da00683b2063848e36d84961a483b612890ee43990d643298463f790c1128c3b201b8705125c1ae0368231123c3b272643b70ec92a622790dd06bc3b25e4a1b5036c3b21fa401b06b8d86063a18a06b801a036818e5ca82330ed877d036c3b2036401b06b898a006811290084867d1992d06bcd8608c81ae496a22e473819612385d6003448f6dc818d06bc99a26d89ae26289a606b818e361848e6dc83b24988da647c448f06389a62628112259882e123423336189a626b89b6266898a08ca02606b42331d7823280b929d08ccd860ec89a6262894a08c8112123cb1a35143b306389a626b89b6266898a1a5876219583b206b929e36785f24af43b312583b2128848e1a4869603c928248b88f218444970ec876249e43b319787624718656153848e0ec86921a589a6262801a1a092ae11e846e12583de17b928e0658b1a6da468317c818d197c4a21538b1e12383b210886921a5892e1979226496871a11e9111197c8e61288696184a07648e44a30ec848e1a484a206346131538b1e0ec8422123a27e2018f8a3f8a50e177c46e065454f0ec848e729817615344a3242a0e205b99f90ecc9b612386ea195817e0ec868206e9d050ecc48e1a583b226d87fa1958692269898a2c684a20ea865e741a42e18743b3177848e18483b21959d061a0c9b60fd86ea1534657128848e1a487621a5818e26989ae26d899a262921248291f206b920281da48a47a45df12386120ee89b626286821774647191864a1959dbd197c98a16a85dd184c01a9008611191dd321919d15128c6961238692269898a0448b1a19784a212bc1fa12b465f1a5848e1a489a626281122c6801a900865d1d8d066123469712386771a5972e063465f0448613065898a7d18899123c9a626b898a90b848e04481961339f460d09a3a41190aa12e90b1123c18e90b9f6e17c848e4888dca4ab448f006877e123919a078a499123c77e123877e16f905a07791c512bc19607a84966e543570d583b206543b70ed848f40f81e643743b737292450afc652003423326989ae26d899a262865d07ac3b6123819712b819619d81de4cc84ae0af819619d81de4d482324d581e22a081ea84b861231389be4cb467712b823206592ce51c81e633442bf12b823206582be4b394720798a450afc4ae08c819607881de2a082be4d544af06584ae2a081e208c81ea427947219d946e4ef8db2512855e1d8944e13281ba6a147633bd844d19dc67624881963cf8a6e3fe8c6212b8a8207881ea02a80a6515901a3b1467712b8a82248819607aa1121f381e242786ea06044af248a42212b823231887e25b444af01682327bca4225b39176065892224b81ea8498a6e3e0a41a7ff87ee5a087c65aa444f1ba817d08cc92208c8a8219d84ae113819623981ea5e9946d19dc44e51344af113944e08c8a8206581e61138912428909e4b384ae512859a5d544af08c8a8217381ea6e6444f08c8a820788195105cc7a811423308c84ae105819611381de4ce444f08c844e105876259f86767ac476308c84ae105819607a853e58c46771058232016967a11381960298ec64428d1e59f423312b844e06581ea85e99463b182327ea81de4d48c7a15fa13108cc44e65184ae065a4621138d1e85e8ec665184ae065910a08c453f959902629b8f3d12bc196239892e07a84ae4b3853e51a881e2558f8229b8196239892e19d876251b453f11384165159faa51b84ae14f8f8229b86773cf819514fd2ce42790a206581ea906880a1fc945a517858a069890e8bb9ebd12bc44e1059946515444f14f844e12b805a40344af06588e624b889224e81ea32184ae016963e81c860240ca2521e7946912bc41606588e624b81ea1de89563df9fa281c963e12b86751dec4161f3805a59e963e5a886d251a8717321877919de23658c444f065844e065892e239871632181ea180a25214f86761fc893a224a07240c92ce1e7ce5206781d61e78e4919dc19624b88e632181ea180a2521f3841619d93424ce86d24b3877b067884d) (ReplayFast.packedGroup 6 0xa1995509bc38e19899ce09b9979198c29e09c9c6110ac42a0e3991e0a79ab910ad90668b828668f431710a83150dac36a708835a739436b0e3836a6db450b142978e29597c9197c1127c546570a29a2d190c6420a89aa5190db3e0a29bbd0e0cbe20e0838e0e59a4d184d50e03b98d517cdd0274684fa6e045eb158857e5c045c36f19df113cc38e0e59a3d13bdba229684f213b9c0916ccf425f8980e1f99829150d73685893a5143c912348446b19b811211a8195135db760e29a8911ac46a10dc4360d688b510ddbfa0d99a610a4c2926fe9a620e59c310a4c4360a49e5510dc38e10d446b19b842204481966a39b7a0e291a110dc38a6ba4383706838a6b8437b1be9b290b9c3820de82e61f787f262742e70b983834fa83821fb87f64f543834fa93ce20798850ded8be10d880a622414325889da11a405b006868a7dc4017016801605090b5082cb060654143005805a135837a485814247f91b20e0918212e81fe0828542143921e1878d362579baa17084f61ef4543460819e46c838212e820607f820a1758196150921e1878c8616c84ee13e8e82147454326c898e5548eea84f450f252820a36c88d5135c016016837a5b992150e0c5e21819552487437b32c89b22638c72005805a050837a32c841a363921e976819646c8d8623d955a47f896e318a17246085663ad437b016801642d814201b8379005c382135805a0828016143854237396e642ba49a17984ba76586ca187458b9768195150c50e43a850e42b83821508db614384d626c898e082858a31c9daa12ea5b2429458b31890d1150c57a14384d642b90f231ea46640a8f7681090d1146e5da1748195143c1e205043830e0850e135814214685ce07890f2438858a40d8ef217a855e15e854117ac66291f842296e8195162e0e681c854343a96e6429451b17a85ee43c450f0e0854214689b22638c7205085ce078820a00590d2318850e92684ba761451b150851a0504543554a13e26c898e3ba8db23c484d608181fe70d8195135c14236a84d6146c1e243a44d73678dae07890f21b290e10e0c14207890ad050c38205084d6465850f1868ca6080820a0698555135c38215092a214685f208181fe135819661a800e49480ee43644d70e0805a47084ba143854214684d607f820a184858a44585ae21a46130e091c212e820a08181fe6df458b4a891c217984d611f929a369a47e3b98ebe84690d9150c38205091c214685f20828db265f84ba235451b01692060e0e016050c5420508d861464143016814210385420e08589161cc0607a438342d84220e091ee7db92162418c56317885e21491f64838926478438303b9f6e48541431038542161858a10883828098dd243a814242b4383150978a1509f6e1508c56150858a161840e10881da184884a8c9a1ae4ac91d2497926e36683824a146134229056050cd921738141162c58a46b805a487820a476858f18784c1162c05a15090f2487a0265b98d864b0806e0769091161c05a161921e47685ea43c4587016858646c860642d458717e85ee42b454301692064aa858a016920613592aa103842216385f215085865a28661161d20617c800d150c05a481840e10892aa17c858615045f317391c1150c58e13586623b99fa2150458f34d91c1150e45e15044d715784d6465458b17e90d9161cd92150d97e4a8451b1468d41135c57a5b992a1103c20607fa5ba0ebe1e6065434b0eb889a065405b01681fe082840e19984de1468112065840e199866e0d2820607f820a1359a39146c9b22639f6e31c44d708181fe0dc440f044819608181fe879437313584e26d7836668f434b044819608181fe082800e6fe9d8a7369c36136834a1998669016c37201685f254d91c1016cdde0448196081820a252805a175800e680405b016894a3778112065820607f800e736840e26a405b081820a0169056044819607f851a1508b0246e9a3a032854f1389a31150c20607f81e9146c206044819607f840e1218899103c05a415811206581fe2c091ba10c880a301a2dd0dcd2fe044819607f85f247691ca10383720d9835a14684d654d91c23658432698867268f451b044819608181fe0829a390dcc112065820607f820a1469b5a0dc82121849c91146d1ca08181fe080899e26384d61389b5e6d99b2e146917e161858e44091d22a78a526db440f08191ca4bf811206581fe080854291c840e682810e1ed90561eca1fa20791c1150c54e044819607f820211d91020849bde6cf851a45f858a150454f081820a044819607f9cae6e9854e084861311d910117cc112065820607f820a17c9a3a184811206585d607f85ba6e88672809848d184c11206585d608181fe0829cae6d884da72d8672680a02600345f30448196175820607f820a22685f272b9b6213a88ce73545f308181fe15385ba6e2834a6f7454f07f820a88c41cb0688cde33e8fce07244af00685aa2448801128c6e2042a4e5125cdd690c401f0448196)))) (q (q (q (ReplayFast.packedGroup 6 0x54d867a37585a6347849619f900e18d84221698dd604484760f0865e7b180da175856256044b7181867a13f86c64ea885201b983612d846d214c4fe53246c7181801213f81de532460713f983a2529f6e8098c5624194ca0d4983636187ce413981e317885223b98125f986c65bc97727a5902640b8a6e3cea596245a10513fc4fe25286060d4458f3228c921a48d4913fc4fe25b858d17bdae608c44ff80984fe17b496f078801117be02600d44ff11b867a00484fe17b81e217394a917bd7fe357983513fc8c226c446f19e8012244801611b85ee5c781a61668c6a13f48c317685d65dc44ff35184fe1a545ef23085ee2308a4a230855240348c3403977212e88c218da24111bc46e35145531739b9911bc01219e846e292801219e846e15485ef07894a9154ca46004867a11b85ee17381e254494fa81d94e6154861e87f9d95154c59a595943e15d9dc911bc96e5ff981e60e80162448a4681d8c4a5f98552313846e3ae8f55154c8e65dc88a63d28a6e7e88f8281ca41a403880a15493a919ec012276867a60e8a4b078952d291c4ca7c2971d276c11255289c300389bf175831519ec01219e8d9e5dc9df6361800e17588c3244920e3508d4608c8c6a1a481a21b9962d1c5cf0a1b0871519ec012363800e552811217597c90d1c34623044330d18431065c67a065446f11b819522fc8be06546a31a88195044c112065442f0d1842d18fc63e06542d70d182d526ee36e06543870e1819526dc3466cc49b388b819526bc34696f49ab0d19f2d269c346938499f0d1a115266c34695c498b0d1a43d259c3464d942230d18221257e21606549570d1a201251c34697347bf1ef8195250c346942492b0d1a3f9249c346900491b0d1a289228c346878489f8778195089c34608946931a481951d6caf606543a70e981951aac3467d1439b0e6819507ec34607e449f127819511cc47206546832c281950d0c3460d043bb0ee8195194cb12065421b08681950eac3aa06544931248195119c4660654607076825280945fb4418195123cb16065440722881950d4c01280b80127db832a0d493aa50594124e2a46640a8f7644886310d4c0120ca9eda8c9835263d987e62a89425f28d36315884a63798ca22489362924353809806e094432b54d8011093c00e7724013547824e5ef8012044819617580350c3c00e736424f093989e0048d863759e99093c01204481965ef85d6003830e4bf951e63b86061238dd663a824e0ca9d2219c84761979ba10cac3526af430f004811206597be175800e178840600d8dd636f98ea63b9e964098ed617e83ae0ca830d0ebc1120eb45fb0448681101c01204481965ef85d619b8035004d51e10198ee4a6801217e875a1aa45fb17e865260a475b24a9829004c40663b80120658d424418d861d645fb10198ee0048196003951e17e8d42441875b36c894517ec40663b929a17e86ab1ec98e917ec926547800e01b455324481a6166a4a21d6446f2c4889d101d7be101900e54785be60a4407547982a5ef85ce003891a547855260a801206584060769eb2501846e1aa44070698406547455360a97be17381a617e8d52123962a37d859a1549ba276b857657b82ca5cf475b43e8759101d82a8848405246c92a63a4013249982a176800e547891a0d1929a00498ea12b859a57b91527c585766ef49272499829246c91a547494763a80ee627491b403819e60a894663a856e31f97be1749ea22a98ec22468a6e63488ee841494740397be60a929a16f83b663b492b07680125014927101951d172d86a06544b73748dd6094982a9558dd6374982a607892e239889236c983a005825236185ca403860a12d9771172c016141c7627ac44b72518c8681ca53240c87ce1e782328929811094c25253284b6378951d12dc2525328d8636f8dd654b952a00792f2544892e31e8c6286ea112414857e1f388161fc8a4250f94e64639509094d4aa163a01654790e224992f2544892e36c952a23d8d8615e85ce31885ca14188a6844a0de40384b629b87ce31d8ffa3328a421d882327c99ed21648251249c58e80581e6547458f54b8622354892637d951e438823224a900e18894aa132858d24ac9121669ae607992f1249d5123748d8654a857a5008ff67e8a46652a49230d19f41240c34675e48d7375a3dd233c1120d0437f28a9bd10d3c37e6a4834e69b437f0df836672448c32aa9eb69424797193879522dc2868e348b30039e55006c01a29a48a3006a26d227c01a22c489b006a56d21ac01a5df485f006a08d213c01a5ec4387006838520bc01a66d48130069c3d144c01a14448030069fc91fec01a54e47f7006a0851fac01a8c247e700698091f8c01a89647df006a5511f1c01a40e47bf006a5d11edc01a84a47b3006919d1dfc01a331477b0069fe51d8c01a7fd47070069f711b2c01a80c46970069ea91a4c01a7a9468b00689b91a0e5862d3467710d9cda6a3838a6de466b29ba101198c3966f39b4a) (ReplayFast.packedGroup 6 0x122848635681ea0f083c611c842a0e7848a074813e4b987d64bb461718a800d10dc32a4ec433b3018435038c33a121847e038861637385ad185c97e261898e1fd898220b85ad183c1666da433b0ce848611f85ae03845131b9a4e5083c38e08383be21f83630a9827665e420f0e3835a08383620a999950cec33a11f847207e875218385da14482121d4848a11f861619f460f121847e1d4848a183847211f81fa12180161c28c063058ef63538166256839d1c2cdce11c847e07e833a0388016264870a2fe8812353470b0058992244885e06e891621145130039be63059bf90cec47e11c81fa0ce8511195c48a121847e567930a1fc8816565a4b256345131f3848a11c847e373a0020039bfa0848512195867f4c781e24b246571f3a002185c47e17ac1e637f45131f3a002185433b121847217585da12285120ce9379144c7ce800976d0cecdce20287f27e797f226883390e7cad20e783960e39a450e7cc2e6f741bf06f8fcd038c01611c847e17a80e237389a60da80e22bb85110d9c3667a040e317a848a11c84865e287de19f81661879dae1959dd63009dde038839e0329ab519fc7de17a84721218b02059861e76b9dd6195c3966ad45eb121847e17a461711f8486122860f2cc930917acaae17a857615e855e55b45eb17a95a61599565168c656694454f51e81de5be447760c81de534446b70a9b520a3996110dc1ea0f09f91105db8e0a9827665b438b6d29c220a399550dce4ae105432b80b832a367800e17393850cacd520caa02e16880e24178aba0ca935e4b68d5280b80e241785a21df930a158937a4438aa50cac112361a026552800e175938e3639385080c1422bc8112080894a233a5ee93f832a11d86610cac46a04483120f7832a2e284d5080e4220808d3a0508af204483723f986860d0830e26f8af50dcc20234e81422bc81121a183422bd9ef60dc9a390d9ca720d98ac10c5c83a6d9838a1c242030508af204482020d083a9080c14a350414308081422968111050c14a044890205281121218d4227e8b820508dee89141431208112052830e2bd848635089fa2669f0a68e894605083162549a7e22388861b484361298ac510dc112121814a35089fa26681422bd830e7c29a3a0c5895269f97f626d83da19f83062b74317044814a0c384d60048b8a2e5831269f888e1ce854e0c585d64e143170e2814664d41432be814a04484361208486185860e0f783da25584ce0509a3a2bd85b60c54afb052811210d867e20e848611d895626d92fe7bd8d4268e89fa2b785ba26683120c584d62e2894a0ca483b07183661c2c1c669e835a69144d71c284d60d98af90c3c43620e9b7a0e2830d2bec35a6964af705280352bad9520d699912b7cd0292d431755283152b6c2322448a2d29cca726ac4ad37019ade0e29e0d28ec112234c8a235248c71f382e67ae8545052cde2052467355f8012571880e4c7466f0f181e9052c14a19c80162b187ce12084865578545080c9ae044414b044867211d88c6246820219b8d3a0528a39231c8c623448d776f828a71d48d307a867204488d60818ac60b548cb23288d20194ac777a8231235cde207a83c60f2848212181125fd8381080c202231c11211d821d080c20213cc3be07a42b779099e20ad9dbd080c4f2013c04e08044f311d88d613c83d233683be11d848219b8672044891a0718d124b281d227344f311d8482231a1a223184f211d848212181122b189062449ed2175850a4c14ac719c847645e865e34e8a39231c67277a8203080823113cc47613c88d619c83be11d81120c48226579a44d13cc3be11d848604498e624683110dac4f2760431323183120d983692b0db5e69c838a72d4a8b27e899d29fc8824ee83810dac35a69443630da8361161c5860ea44f313c9aba0e29bcd29cda720d69a3d20ec4366a346637db86622aa426f09b894d198deda23fa00e55d43130c49a8110ac83a320426f10a826e19849a32a29f9e5d0479f3508c6a31b8a7e24f8a7117fc5fe24e8c8681ca5321e79031264c9922684abb1668aad2acc50208c4aaf2448dce1448eca268c9a229f4aa7373895d1dccdc21dc453f363853d105cd921054a9f3618d792a1c2ea19744b700a84b51f4c7d23ff44a302384a10eae1e60ea42d726b82d514ecd8a14e49bb04489b92a0cd566564a7f1fd8d450eedb960ee4a6b2b3878d298e1e630081e9296c3563aea1e5280c6f21bf998a0d6994913fca0213f4a4b0108e6e62d4a47325850d276ce1638a85f525bc04648d40d705580d5256c7b2187491706c81c27d8485316b81ba0c647ff1ff97e11f9cc467bd455732985551c5e4aa22346c71b193a620380111b1c80a20193a9029c0a61f9467b321819e1c59029181cd961fb95da2564573248811113fc9f630844b727286fa15c449712d849609480da54d867a007832a0779416504863214f9389125c4b676984b60ca953619e80da4039536044803617597ca59197b5036c4b6)) (q (ReplayFast.packedGroup 6 0x169c5a616a84dd192c6ca238464324f880289a868918acd0e92d81e9185d536006460f0fe8f2d040c9862658aa103fc0fe002810116dc5b605283ba16d8a3917fc6a61d145f774c9e422e49e4d16dc14a04489ae29645a316d9a69164d68630845578f585f514fdffe89f94d514ec59a291453720187fd14cc3be69243030c084dd14ad446509451302e80f5140cc0e0c1957513ee0fa1d9437f0b3837d104cafe3d38f3d029cc0e34387a5019c06602982ea11980161eca2460a2834207a428b27e8d3a1fe86ca95340a701980161ec85ae06c8ca6186a5027c28555019c0161ec80660cc85ae0a29541019c41234e83561048d3a00587b213e80660fc83fa98a9bca31ca1c227b8851019c0161ec841234e8db636e8d8613e801606e81b2029815208c806618c8502935955e0959e8e844845913ec4fa0ee44730fc83fa360441300587b255081c225881b206e8d461f789fa89180361fe86ca35c88e21048b721028a5a123823298fa26611c93ba0548376757864a0ce44fb0b18331139ce7a391a391137c0e255d448b24485aa28d447f3618b7a8099df5096dcd60d79ad506be2462e08d45006c01a06b825a06e8016113c5de113425b24181ae7f69eda81fa0168098c56212801a7db8d8625281ba0058232248843205d847e09689ae2a683120b5859214d8e0e7b480ee1eb850a1758be50b5c61e0b5425b35281ea891834106bc1ae0968317248843106bc25a006890681f8c5680581ae0c581b2005823211c85321874317507848e1e49f320ee41af0968c560c581ae22f848e1e441af80581ae05981a6005890681f8c56122831609683b90c5c1ae005890681f8c56137823211c8316006a0161af85920594317241801a06c9f6e1398d4906bc01a241a07e7db8c560c581fe06c823213e84de11c81ae139c97a87044df507848e7cc879106bc1fe08c801a06e93a2241a07e3158e0611c874a2208502096a016241a07e1259f6e25286be13781ae7489cf21399d4d13ec25a00681ba805829606d44df11184dd0c5c25a0c583b9137c44a4c9931266992c90c5c016241a07e315848e0c581a6122c7be08c847223843170069f6e16b84ca099848e8098d3a005825a006890681f8c5608c81ba952803a0a5850222086ee12284de6f7a03e780425b006890681f9f6e315825a0058316123823206c847223887be11985ad137c4de70284e66ea44df13e84e27644317241a07e006825a80595763ae859218789ae0b5c166071c316071425b352801a0b580167db85ae137825a08c44df7db890681f82d6315801a16b81a6137806700581ba08c80669359e7a11c44df0b583c607a8332352448b122994265784e664f448b12299be13e99b1122c4e213a99e90b5c01a80585920ba82d611983da0f1860d0b5c01a00582ea0b483021228466236890681f8c5608c81ea11ca4d60b5448b00680160b483020b7e4e608c401b0058232241a07e005848a17b801a28b957635283a60b7401b005a02634e82322b1801a7b58791006c016122890681f85ee0068ac631587ea2b8823211c888213783ca1f244df00683328098d3a07a401b0058019122e0261228d3a24182320ee8a2e0cc4447110844606d448b12282df13784ca1f98fd60b7448b352801a1af448707f82060d2447f245851111cc6e298f8881092c09a092859244e852a0f688c910dd76e07794990ced2da4d7833a10d81b6417937a1f793ae4e993aa6ec863110de01606d43b32b286c90ced05e06d89120ec41b70ce848606d433b0ce8631098c89a95f823106dc2624ec93ae4ea84724e9843641781b618ca11286e85421568ac511ccc561f38471098d39a09893ae4ec8c7a10d93a61b1893223d847d121d3ae5e293a64b693b24de853e18c447f4b6a5324de426325284367db826111cc906317941e4e7853a4e544173518aca1c1433b4de9f6e4e988e624b88920a4935e4b693b234d84361808c8640787ce81c893a17f867a4e742933258fd67ac428b34e83b908bcdba35140e311f847208780e1083c9820d04117045a3ca08b40e30388c56305a02504fcc163008381038c472121861603881ea3019a7e298830e003895204dc5d65db40e30388ace0d08471038c20e0f183c2185848a11c84860a4842a038841604f8381038c48611c813606e820e0a483be11f8c120ce828a038a06e4c641370f084720e78486122820e0a483be0f2861611f81360e08c120ce80e210da06e11d8a824c6413708384720a4800e0f1842a0f08616122848604d84170ca9fbe4ec413704d812a0a8d91e0e39905083c3be0f183ca185848a11c84863058c0230383821f0842a24786560a281ba105995a08387a20e2939e0e58136641428b247836a190828a0a89b4a0e585a1185c47218a8c021858c062f6848a11f87c2176800e6b69bfa7969e3e6c7812a08487a24c546170f1830e00386160f6831518ac47207a83ca0f083c60e786160a48c160e087c21f3878e07a83c611c842a) (ReplayFast.packedGroup 6 0x6789e420a380fd02dc02e07c83d26b3802e07381f2099801e08584de0e69cce02f9e3201280b68df8e9238c81ba2359e421cc9e2200c876e03541f374c83560fa9c760a080dd073c01e099804a02d873a79081ce74c83560a0855d073c3d2099801e01280b61ce9e4206e88d500bc02e19b83b903fc3d271d40fb0fc9e0d00bdb1a6fb9ace0ee81ea03e802e678803e04780ba0f083be78381ce71d402f0ee802e30481ea1ce830a97781026d384ce06e8b2e76f402f07a83ba6fb9e4209d80fe7889e426b381ea0ee802e67886fa8188e12193a37609f402f07a83ba0ef9bee7909ace00b83ba0079c768dd8e723979f52085830276f9c2e7c28b2d03fde4203f81f20b4c1ba67841f36fb83ba00782a607c8e12385864e397a3766d09c760b482231378217052953622c41f36fb82a66b3811e00f802e01f86ee00780ba07c9c768dd896e39c879a3978e2a6d086560858a7d07cc1ea0ef83b903fde426b381ea0ee80fe678827e0479b2a70b81871bba2cd03fc72a8b39c2d03edb1a6b38b1e78c812a1e880fa4fe80fd05bc7c24c540ff00787c203893ed03ec0fe6789b1a6b39e3204a87a200b80ba0ef9c76011818603e40ff6c69e326b3812a02e9e3203f827209f40ff6c6802609f401f0078222678404f00f81d295d81f1007c01e05e9e3203f816e07a804e6c69ace02e811a0c89c7600983ca7934323007816e13c40ff03f9e4205b81ea6fb801e09dc27609fc3be71d40ff6b3816e6fb802e07a804e6c680ba007811a0f283c27939e0e08899e205e9e3207487a203f818738f8e2a034875e1db8185088c04e6c6816e07a801e0ef9c7601183c278383ca7939bee6b380ba04681cf09c84e68e3416f00785de11e821d009c04648f401f0ee9d320079c76009827e0a099e2037d9aa79040270139b1a74c816e79380268dd864e3a681ce2e78b9a17d9e3279582226b380de24aa5de3e58d0e19142230bf80dd073c04e6c6816e793a3761938e9a2869d320468f7a11781ce08883221f999e10c8dd320139b1a05b9e4e0468a1a1ec8f79088c04e24a817d073c04e6c6816e7939d320468a1a0878f79007dd3200983560f99e0e0888322073801e18e95a1073c04e07343236b3804e6c69d3205b9e4e0098b9e17d9e320b389f674786ee1ce99e207e89da81842230999d3200982227479e420ac82ae67881ba76f422374c8026088886e22c80aa67882b20aa9e4276f8d0e0df4223013818905cd00e1bf9cfa15ba366117416f05b817271d416f05b83b9061e2ea788416f013817e66a83567909d320139b1a5988e7a39180460469ace02e80f607483f678340df05f804f0138486213404f0f19ace05b99e204681ea177847a0f4822671d9e220de89aa790402700980e274c402710880de013818600940df0379e2201399e204688760c888b27908c162fa86fa2729d3279382b272aa379061c3560fa8185013c04e00941730fb8355009c02678880df03880de13483b9009dc7600999e20889e4205c816e05e9ace6c6930e78c417379080266789d321189b1a05c85920d544630a089ca2858b7a04680465989d7612c8e7a39f86223918f7229986f278c88760039ace01b8511088c65671d802666a99e1002e33a115800a25c8ea1009c0de2de811a009827e09c828e74c9bee790849e3038c12088822622c9ace78c9e52788894a1db89de2094027037a01e00984621bb84aa7889f3a1459e421bf9e3221d88b230583b9145e01e3fc44ab2de811a12d86f6790832278c402700a802612a446301080de2de811a01f8e223dc846279084b64e084ab78884d26fb446304687a62f78c0e7938a4a74c40df12a80de0ee421b18e9e0d037cb7a046821a11899e21459e4203782c61ec9c75145c46267884aa0d59ace74c8266807811a2a482ce7ce9c76788832278c81861bd83fa2979e4e4f88e110c8c87630288b1037c46267884aa0d59d328078a420c883ea6c6818621d887222c9f3a18380dd118c4aa0d59d322de811a0b282fe0bd9c76790864675d9b1a0fe8172308421b12a83566b39d322de811208699e20b282fe0bd9c7679088666c68fee191863d086c21a12a9ace74c82668078b7a046865a1188ea238686b67908a920b385167ce9c7622c9e2229788761bd9e311adc6b6021465b12a9d328078b7a046865a76f82fa0b19e4271d84b6788a42a7ce465b08682662de865a15e9e561459e421ad9cf91f9c2f619147b379084b61a99e211e9e01222c46b71bb86fa1ad9e21037de220379e4d18fc4aa74c8b7a04682661188ea23eca01e90a863e78887a63028bea05c9e4279399e21be98651e9dace78c81921db82fe5f586f2790476709f855f0fa9c75145c2662de8bde0be82ce7939dbe71d8e8a010855e3b7427b09e851647e47538818d4282f8a8a08b470b22889ae0ea467b361800e1c1867a25747073618d423618d46485800e27e9e8e891868a19e89b11a2c7623618d462e0844d19ec5d65dd465703883b9))) (q (q (ReplayFast.packedGroup 6 0x2c3880234e850e011a326007802e00285ca298804a37d404f0a688ae14a404b16682d5011c5ca00783aa137800a005823209282d500bc676172401f00b801e12083a900bc34a0528d45007e23a54d800a17283aa052830e08085a6270400b00292fe96b98da0ea8666080400b0ea801e002802e00280161d882322b19dee271955e05da502939402f11e8ef616b400b172801600b84de0c1801e08c84ca01181ea2bc8b0e0a2a0ce21a9dce0708009011cc9a328869607a402f3bd802e00780467a3973215e856615340470d985c900cc0160ed402f005822e86d8af20a2402b0038da204d402736e8752066401f1868ca694085ca007847a3bda60298a8b6a32d954263898da071862a0c4802294d9ed201b81d21eb89ce1758509008c01608c401f1729a06137400b1b988e20178a3d001c046237400300880021888019000c00a0088006007800237c81b5000c00a0008b5a793400b0009e4e00283f60f78355002c02208b802225280060d49e0e009801e002953606d400b188847e00240277db8021002c00a795402322c85b622c80060009e4e00780220029e0e0f7840a10083f674c86466c69c76733834a0099f362de8bea2f79e3279096620a08a168cd8e7a7998e1e078961210b82f667840270009e4e22c80220029e0e0f7864633e8d49002c63a74c80060009e4e0f883d60f29b1a71d9cce0748046030800a03d8e4238f8e027d28f9a0cb89761798241008c8b20018002793801e06d8d6e78392da0749b1a0f883fa0d5400b0009e4e00783e26c683ca73380c20f59c7601184de099800679980f62858e427908e021408021001c00674c800a0009e4e0fe80060d5402308d9dbd002c13a6c640070019b1a00083e279340070489acd000c02a78c8002012800605899e1000c00a000802e00780260b08021009c0320099d3100cc00a000802a78c80b600b8b1e0078c22309892a0b399e20899ace2fc85c6788402700a9e322e7800a02d802e00793220b282c60b382466789dbe05c9e41002c02a78c80b671d800a74c8b9e01280326788e0a086802671d800a01d402771d800a012802a78c80b66c6802602e9acd00cdc76002804a00c9d3200a9e322e7800200b892a0bd9e4276f804e78380760359b1901dc3f20d5404f18b8279012dd3200a816900cc00a74c802a78c80320569acd00cc02e000802a78c800a74c8b9e02d8b1e007932213f81f9002c002007800a008c086137400b000802e0028006678802a78c82f27a487b1002c006678802a3ef4007000802e00780cd000c02a78c9ace0558032000804a71d400300b800a6789ace00a9e3202d801e000839a0bb9cce1e58e2600180e2315875e19c40036b3802a78c80b674c8b9e1158ea23a78e0238aa3720009295002dace00a9e3202d802e008804e71d807674c8b9e292800a1bb86f61d79f3a788407700b839a01d9ccd013c032012c04a0f49d31012c03210883ea0d540336b3802a78c80b600b8b1e0079b1a02e87a204a896e71d8032678803e5739cce0e69d322e7833672c858100cc2ca05b402b0128032678802a74c80b6007815e037804e19f9309013c0b61f3802a00c804a03780fa6789d32057804d03ec00e6789d32057801e19193a618c833a8449eb24eb40df0128019013c02e2c782fa0b19e4217d9c7662d84b61939e223a68a0e1aa8455012c032678802a74c80b600785b60579e561a1a4220ca859e4ca403300a8356013804a71d81ba00c404b00b9ace00a9d3202d8b1e00782ca8688fb61bb872a79085f678889ca8de8f723aa97160fa9b1900cc04e6b3802a74c80de39c8e2a0129b1a04980ba00c404b00a802e01380de1938e9a74c9dbe02d8b1e007804a0fc9e0e18b845217d82fe8f640df74c8a1a76f80b66f5a37678383f26c6404f00b802a74c892a7908a1201382f60b29dbe71d80d66c680de7948cbe3ea864e6f580f9037c8a200b40d700b966239f8f7232f88a2794404f087802d00ac02e007802a0e6804e67880cf0bb8221013c21600b802a0ef9c76010839a02d801e13782ea0bc9dbe79083c60f088b66c69e0e39e812e0138e1e490402b00a9ccd00cc03200b402b03599e2037802a03599e22af801e02184de6b3802202f9f3e0334087197802d01dc0b646180be6b3402b00b80d667880b60bc82c208e9c76010823e39e8e1e0378076021802a1bb9f3278840df0519acd035c02e0bb9ace007821613781fe0359b1a0128231035c0be00b9f060488e9238c803102dc02e007826602d9b1a03580de08584de6b3839a02e9cce7c18e9238c80fe78c812200cc0ce00180321d7a34278840ff7c18e9238c80ba1e8812a033800257340df035802e03780fe0e69ccd03fc02e03580b66c680de67885566b340df099801e1378a8607e89f60ad40d774c802e03599e203f9dbe0ab80dd03fc2d2035dd3200b82aa0ac9dbe4e89e4102dc0b667880d674c87660d540d700b80b667880d627d83d271d82861ea9dbd035c0b6) (ReplayFast.packedGroup 6 0x5238b7e3fa408b0079e8d00ecd862578029009c0b2006c0b642f80c21f780b653980b6527801a00980b64b7803a80580c1006c0c2022802617380b6537801a030803253a88f6252802603385e600d856a50b847a13284ba31884c27619cee35b8b85033c0b6006947d022e01602240c303080cd006c0c200680cf53b80b7009861602d401b40880260af808a07981e24b794de4ef892e23994ea31880ce906853e1fb970a00640cf2258f81030c0c21858089030c0ce009894a03094ea007949e35480260a484ca18784c251f40cf078802500ec1e60224027007861602280265fa94b6077939601b800e00a873616285d65d74027007803a185808a4788dce1dc97ee52d81de1df8aae2ae9396009855a257910e5d7403b00794b6007861602291e2077939600e85065ba403b00780d65f9802a02280ce3e08a6e00797de24b88920e89fa224e91e647783b652d82325fb819e00e8c861829f9635988a63d7860634b8d322c98c661b340d73df80cf00797e600a808a5f7a41a16c85425c29855030c08a07888f6537837252740b7078808b5e1801e02d8012538808a61e97e248c81da4f0909a0ed987502dc08a61e92321f7408b538801e02293c25f880b686b987502dc01e5f8808a4f0923216f85065c4408b00797e207694e1006c01e022801a617408b536801e07897d9021c0862a9821e2a980e2350870a0ee408700580860228bd6038879d022c0160218b522d2882d021ca8e0388016307808682c96523a18a8e2bb8c6a19040870388a8e307808a0218d06350408b0058c8a32487f5021c0e22a38c1e345870a0388a8e0828c1d01dcd0e46440270078086009801a5be4027007808618596e2465808a059861e009807601b974a2448762173806678599d23438cea782828e719891692e408b0078026021801a007803201b9749009cd86021808a02d8d42030802606698ba17783f60cc83a9030c00e00a851a5b840b7007847e403a0be0af408b7db800e17396e1021c1e200796d600780860789181021c01e021861e059807602285d6084821e6f7408b1d8844d021c01e25280320218d86003802a351858a93185d24608779021c01e01b81e25c04077007807655a9566078942101dd422007956601d93027dba0be55b909a403407700781da5594067173857676b406323b8371016c01e26c848e1e489ba1e3a4fa37d402b361802a26c8d4201688a2002405b0078d860169df600a9c563518af201786ca35c83f635d405f07f8206002405b00a8d8626c8d8600a80b6554a13e35183f63ae800900ac2be007806200a805a017841a36180662b1405f361805a3508d4627e806284f8c6a26780161018076279405b02180160078d860189df60168d4100ac01e018802a77d9206361a2e2021805b31a840629d89e61b584a500ac01e5318d86016805e00a980e3508d4627e92062b295425be982e5db9f8a03a868a4e9402b007805a60b80124818029017c01e0168d8635197fa0049206018800e1b48b722a78d729898386326976e26b97aa1f284ce0dd83da0d380ca10e85a1016c01e3618d4235189fa481806232c955284f84162b2899e279805a14b805d018c01e03082be1c1801e36180623518d4227e80c2109808a1ac82be1068da210794ca077823206b93aa023838601d84fa124871e5c69de5022c01e00482be030982e0188d86109808a606402b0078d86351802a0e1408b0078d4231397e229388fa5fe85361a7808a23a86b279b980e3d48f1a1c086c22dc80cd030c06236180760058d4284f89121268415018e2e20079df6361806202d801631a848a1014063007801602d9df63618062030887a0358d4231a840632486de2db8a3d035cd8685684be0308aa228980cf21e87161f240c30078d8677d80b62cd806203080ce8568aa2005a2e233fa3c1033c0ce065884635180161d686522008dd9033d1be37e40c300780622cd80b677d8d86151825603085de20c8a21030e15a2a884be28987b9018c01e00580b677d8d8603080d6037801e77d8d8603380622448d4206c8ce1033c01e77d8d8603080b603380d63128016177825e1a489e20ee40df3128f3210140d718d85267c28d19033c01e36180c202d9df6003854622380ce06583ce81b816618d9d8e1389bfd033c01e36180c20059df603380d63468c6a10140d700780ce36180c22cd801677d846e166844618d9d563128ba21a4861e0599d49033c01e36180c22cd9df628c846e1119d5a2e29d55030e15a7fe40b700385da021c01e00388c2175977a365976d01dcd86019cd420078065017cd86351875a0058d4227e86ca35d801e005895a19e404b260a41d007c57200781120eb89ae012401f044814a240814a351811205089ae007404b15c83b900bc1e24e1400b00b8046007800a00585ca8c981ea2c09df624482320129ae500bc046007800a00585ca00ba3262988df60178d0e34285ed017c04607a8af28c9801e00b800a1728a6237d8016)) (q (ReplayFast.packedGroup 6 0x7e81ee080906e0119a7e053802e11e826a2b5804a6f89b3e1bd80422538d0e0028941010c042028404b0d7821a730876e20d40070c5800668983d20c5800668982026b0892269081ee41b9a6601082720129aca1be83e26b480828e3404b07b89226909a6609c80420c5800668982026b0906e0a69ad2286823e39e8e1e01282420c19ab213d84da6b59f0a6ab404b046817601f86f66b14007039831600b800611e89220809ac200081fa07b80a61bb86fa6b289ea01281b60d08009029c02e2489a4200081fa006885a21b895600d8d3a6b584ea7bd9aad001e09600b400307b8202248906e0c5800207a828e00183821bd80a60f18f6e0a440a700081ea029814e4218ae63d186f61da88220f2824d001c20224880020a381ea07b906e0c58006083811a05d842a00f80ba0e487760f080d26f7420f07a802e04780a70f18429001c20e0808922000828e07e81ee41b83160a5803602986ee001811a05d829310a803e69081ea00083be0f29a660938272028ce6e8e3400769081ea000824209982da0f283c6699824e10a804200180a28e340a724881ea0c582922489a42083831607e829600d80a60da84f66b582b333ca6510a5c20e07e83160a5886e11e9f6e2aa429724881ea0a48315083c20224880020a381ea07b831624786fa0068296080892224781ee000828e1be81ea07e831600d83be083428f6b083926f840830208e7909acd86003a24e0d1420f0839ac271a9e1e09a811a6ca420f083811a05d82b24258f0638882c26c59afa0a38a5d0b0c0ba27542b36b2a35e699420f09083ca0f1820e6b49a266b29a662df803e001420f0f1802e083811e8d79af90a5c86e0a4426b00b811e0f19b0d083c02e04783c66c540bf02e80be6bf41ef08381ee3ae836d039c0e6336420f26b990e00083922349941034c1d233580d1080c20209a8316083829300b83c6336426b1a981e9001cab609980064958d521e681562228cb22a58d626b2424f6b483926fc420f080820e093825f1488a06352424f216878d083df321ae86b2083800908dccfa0c7422b0f18181087c0a600d421b70e835e69942171e0a549080e54a08089ae002420327f86a907ec0e20c541bf1d2801906dc9b62a841a7882803505fc9ea2fd885a2e041532158019045dcca1be9cc1040c10245097c1040cd9236a97c5022c08a0cc86be352408b103811602b86ea10386160ea808a22783ba2b3865204580ae0548102036803a00b8296013816609a9eb205541531b2847102bc17e02b411702283ba19483aa2b3840e08c815204586ca06f415308c880206f4117103808a0ee8652227861600e815604587be3f54117097816603f8ccd040c6a20fc80ad036c5320fa80af054802d022c43224681fa0838355019c5ea0a440471d180ae006402f005861600b80460408066003802a1758589019c06602286323188616086a12629b8f82036821623b8046844a58a08d87c60804103005861600b85ce00380660228632036804611681e284492e220187d64bc87c64b940db0198046036805f017810212385fa1e4878e891a2ce1ab87121c88649040c1022488009040c9ae0d0a24635240db00587b5019c032011402f087861600b404706d861600b804606d80fe0368065011c046040808a16580162b64103040811606d81e24b541171859386040c1020b0404718581b600b82c2011808a040c1b60188631019c6160ac81b5011c04603f81b601981e24b592d2036c4ca130406706d861601182c24da92ee16f9385011c0160118aba03640472de8116019861606d867e15d84421668c96069853a0939b4e08a9a1601184ee04083de0f6936e23188861709db5093c22a17c40db18581b60ff8011019c0162ae859a0cc80da06d861619f857618581b6045867e110806600bc02e4b5406717380660939d0233c83ce22e42c34be861650381e206d42bf12383b90adc6d200642b34da81e24b442af77f8f8509ec8fe006408b185808908dc27a089821620782350aac99a44f429b0fe83e20ea422f08ba1b627e8dba94683b235e42530948035007c01e0c042930078b310a2c01e11d42870078435045c01e04541b700781b50a0c01e11f427f007854d09ec01e1b141670078165013c01e0134053007805109dc01e43f406f007806d097c01e16b424b007920d091c01e481424300784dd08ec01e52e423700797fd089c01e5fe422300791ed087c01e4de421b00793a5085c01e4e642130079765082c01e52f4203007939d07cc01e60941cf0079769070c01e5bd41b30079819065c01e6084173007942905bc01e566416b0079775058c01e5d8415f007976d056c01e46c41570078df5052c01e487414700794cd050c01e531413700794c904ac01e51e412700794c1044c01e52640ff007861d03ec01e60d40eb007982d037c01e60c40d700796f9033c91e2f980ce0e38361033cbe6247838a0e5883e64140c31619a7d02ac0aa00640b7239a09902cc7d2) (ReplayFast.packedGroup 6 0x280f5017ccfa0178155002c03e0028016061808602783c60ef82dd044c0ca1e4400b002803e0cc80ca00084660d5410f020823101dc1a201d41071e0813102fc10e048405b02f80060064047011861601640fb23c894a00a854a1a78c4e1c38a4214e404701181e62528285011c616016802a011811252880fa51d81060009eb252ba1121f3802e038810a004910a50941070058165011c61601681e201140b7047810602b407701f88e1011c016185805a00a81ce059800201d816281d87b608c804201f804605387ce84480b605a869a7ab81bd01dc1660738616016802a08c812e1f3a11205a80d201d803d04bc78e04b878a1a081021a6801208487ee02d4167023823103ec05a03e81e2016802a528964652b40fb03e800200584ae057c11e02240cf033801103ec1e6016d4a601681da057405b470817a05980fa08c81a2017805905ec08a05dc002047416747084ad056c09208c414f006a4ce02e411b046843d04fc11a3f04137046888500bc19200b412f060802d048c18a00b4097025802d02ac0aa00b411f177802d045c17a00b410f043802d042c49200b4093024802d041c10600b4103042802d023c08e00b405b000805903ec02a27440b724b80b503dc0020af40e7032878d034c0ca35140cf0008589032c00212340c71bb86b9030c6ee1ac401b1d3801902fc73e00640bb1d08019029c82a00640a31c98019027c72a00640972108019021c7120064083027801901fc6da006407b242801901dccf6072406f00a8611003c00e287404700587e9007c0021634013125801201d824a01b83b618580fa00a801d004c06e0468616011801101dc06e0788616004406f18594aa04d85ce094404f11a88aa0a98325012ca96006403f00085f9007c06e00b40071ac809e00840032488432000892207a800a0019a7e00780c2251a54a08c817a185847a00f887a063890e98f80761d2403f12883d6098401f1858002248800a0019a7e030888609081ea2518ab1000c9ae00f800200780063518d4a234813e0e0804e0f283be0f083c61e48206012872a0988889012c04a0558d820ae8231012ccf208d403f11e800326b8d4a09080e20f183c20ef8342234807a0e7842a074817a000862605c826e0338d02979401f00782420389f6e7b686620f083c626b88d20e7842a8b6891d007c47a0f183c200b801e26b8d4a228842a048812e00f401f09982ee007804901ec00626b8381012c20608b89ae3529f0a012839d00fc2a20004007185807a006800600b881a20580e2004400700f89ae01f8006038803e251807a006808227a89fe1d8800202180961bd9c120d69ce1025caea00040872808001020c00600f899a038807a1f3a57a185825501fc47a246803f00f88d207a403f00f87ce3528a0a262822900fcd4a020820601e87ce01f876200f407f038807d020cd4a01ea2cd01fc2b2351407b02187ce01f86a601e407f01f87ce020408701f80071f38006020c00a29a834101fc07e00b87ce020808625985fd021c07e00b808203887ce06083c607a89461ba4083038809608c892607f894607a407f04687ce038807e7f082e501fc7ce1b4807e243a6320aa407f1f38082046807e07a40830f183ca7ae407f381807b09082ee0bc8745013cc1622183c60f2927d012c5e20599002013403b373808500acd8600a8086003c00e00e85d600a804a1f791c20568daa474404b00e800e01285d609d404b00e800e1748101011c1de00b4043243801900fc91e0e080021d1801a1bf86f2645839667f40071e380063ae83a6064400707f87e21af81fe1f895e1000c1ee248800601080466bb811e00b8182011892201f9b6207d800607b80426bb811e00b80ba00f82026f8868e00081fa0c5804a0c4837a27286fa6cf801a0f583ce216886e13581c625580362af8a120748d3a03d9bf63908f9e30d9ef66e9404b0c5800607b804224880466bb811e00b847a01f80ba00f800207e820241b8082135804a0d980a238490ce01e93e61bb98e5028c03e1938e3a22d80f66cf81d20f381c5012c0020c5800607b804224880466bb811e00b847a07e804a01dc076250408327a8aca05f84bd01fc9ae000404700089ae011404b21688620874047001835e010800207e892207b8316273811e00b804609982a60a782721e19cb608683d66398a2a7c3a60a45182e22428d0e32580361318969011c92200081fa011875e012836613d825a27e8d3a00d9f6e06b404b00081fa011875e25589b624880060c581ee01089ce047802e0d78202012801a0698d3a73584ea7bd9a39012c6ee04589ea94a404700181ee0108922273820241b80be0479266433404300181ee08089220c583c60f4829a0f684d6071804205d802e09080ca011835e0869cc244687860c1836613d825a1369f0a68e404709980c61cb9be26d89b3e1a38abe286a38e39c9f4a0cf85ba6e980463da8c327bd40472779f0a6fd404324880020c583c60a684d60f48006))))) (q (q (ReplayFast.packedGroup 5 0x3e18a7a049400f00480560828066028800e049802a050814605ca41a041857e0ab4067015820a049805f02c8011015c01602481de000808d00fc0120298062354805601180b601781de9068f7e3e19fa23c5a072005803e04a80127ac806a03e810d00fc0120118d5201580a601880b6017a41a3df9fa2005803e0778d3608281460468b1e098405f02980b618580c6027801218582460189eb201a84ae04380660179f85031c61600080a6354805601180d6321a072180814203f902a40c819e7f38e52075813a13284ba73c851e119856201940b718581b20778125029c002021c016023403f00489321d5811d006c01a00f81bd015cd860158029004c0120218002029808d021c0121858086032401302d801218580d102dc012185800203181da023c23202380b5013c0e202b4013039810a079892e00481e203b80ea0338232023a5227ac80d9004c1e204280f203a93be036857a1048122013800e004410b04280f207880320399646036410b01180f2078855203b40e3045815a022408707780e101cdff200a40577fc8131009c05e01c8109003c0420098055002c00a021800d00ec00e0028039030c00a030405b002805904dc00a05340b302c800d04cc282003412f1c6800d014c00a0144123442800d047e0da003411b8c7800d044c00a148410b871800d041ca5200340f7112800d03ccdae00340ef002950103ac00a52040e700280f1038c00a08e40db00294fd034c00a53d40cf00290c5032c00a08940c70029251029c00a08840a31f6800d01bc8060034063203800d017ca56003404f293800d004c00a50c400f029805e079800a029804e00480a2033800e011800a029804e54894f6018806d029c04e029801202740a700280c604980a6017823a20280128448145031c1de01740a70138029028c1da017c002017840e02880b608c40a3017808a1038159027c142024c00a00a822603b80e9021cb7a04f403b2de8119004c03a004404f5e28011001c00a001403f185808600f82160ee403f00f846601980c500fc21600f808601384f222f404f7b38216352403f031802a02480a20278086379804e305821609780a600f40c7024809e02180c6057810a03683a9031c086024809e028811e0c68089024c09227f8105024c186352402f024802d021c00a381405f038801100fc136002c0e600f800a282811201780c6010405f005800a04484d2185803e06187b608c8152034805e28b400b0328792) (ReplayFast.packedGroup 4 0x4403b0188011003c5760034033173800d009c57a003401700582b6010802602e8082008402700580420ad805a27c8111005c032185801600080c2003801201880f600e869e0799d52119802650e403b930800d00cc17602f4017005802e05d401700b8016022402f076800d007c1e6003c00e185802e05d801e003c032003401f0039f6e004803e07c808a00e80de81d801d00ec00e3618071007c03e07c801201b803e052a41a3e08a6e00e9816007403b16a800d007c00e012807a0078d2100bc03e0a2400f0038045005c40e00b8231003c04e004803a185809201b802a01489327128f8200f800e01581f1003c01200e8616024806e00a805224c9c4a3e08056003801200e8616024806e00a805224c9c4a3df8ebe84681c1003c012014861600e802a024806e24c9c4a3e080560038ca600581de08c8fd604086e206a80ae1f2816e1088b1e04b405719a8011014c01200e80521858092013a076065404f003861600e804e02440531858029013c0420ad81de02580aa04d403b0518126004861600a809e01ba111003c00e252803e01498ba802916a06683de09e840a00e840e013405304c8051003c0a6027801224c8062003802a09f81de0519c4a)) (q (ReplayFast.packedGroup 2 0x436808d001c002007861600a80060088046002804201f801a290950e00c803600395223398075002c61600280160079506017950d003c03e23b8026318a1be2bf4007008801e185950e00e8082026800a004943a003800606e9de1007c01e029402f000802e02140131a7801100fc936) (ReplayFast.packedGroup 0 0x2e00086160078006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2275:=zu 43 1 [42,47,11] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2278:=zu 43 1 [42,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2454:=zu 47 0 [43,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3473:=zb 15 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  intro h16 h26 h70 h76 h78 h87 h90 h94 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u77 := (R (R (R (R u78 (R (zl 13 1 [12,15,5,29,45] (by decide)) u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R (zl 13 1 [15,9,5,29,45] (by decide)) u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 (zu 44 1 [46,12] (by decide)) 77) 109)
  have u105 := (R u109 (R u77 (zu 44 1 [40,12] (by decide)) 77) 109)
  have u101 := (R u109 (R u77 (zu 44 1 [36,12] (by decide)) 77) 109)
  have u125 := (R u109 (R u77 (zu 44 1 [60,12] (by decide)) 77) 109)
  have u73 := (R u77 (R u74 (R u65 (zu 8 1 [9,12,0] (by decide)) 65) 74) 77)
  have u10 := (R u74 (m.sepC 9 (by decide)) 74)
  have u66 := (R u78 (R u76 (R u74 (zu 9 1 [11,13,1] (by decide)) 74) 76) 78)
  have u106 := (R u78 (R u76 (R u74 (zu 9 1 [11,13,41] (by decide)) 74) 76) 78)
  have u13 := (R u77 (m.sepC 12 (by decide)) 77)
  have u79 := (R u109 (R u78 (R u77 (zu 12 1 [13,14,44] (by decide)) 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 (zu 12 1 [13,4,44] (by decide)) 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 (zu 12 1 [13,28,44] (by decide)) 77) 78) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33749 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 8 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u87 Z1192 87),(R (zp true [7,41,62] [] 0 0 (by decide)) u106 106),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2062,(zp true [31,37,59] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2881,(zp false [17,30,51] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨(R Z325 u23 23),(R (zp true [19,28] [16] 1 0 (by decide)) u93 93),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u26 Z1329 26),(R (zp true [14,37,62] [] 0 0 (by decide)) u79 79),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3093,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [31,41] [32] 0 1 (by decide)) u106 106),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1585,(zp true [19,59,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3322,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z1032,(zp true [7,19,26] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1858,(zp true [26,31,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u126 Z2774 126),(zp false [6,23,24] [] 0 0 (by decide)),(R u126 Z2774 126),(R u126 Z2774 126)⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [7,19] [16] 1 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1219,(R (zp true [14,19,59] [] 0 0 (by decide)) u79 79),Z1219,Z1219⟩,⟨Z2082,(zp true [35,37,38] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z363,(zp true [21,35] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1407,(zp true [19,21,35] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(zp false [23,30,39] [] 0 0 (by decide)),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z962 u23 23),(zp true [35,62] [32] 0 1 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u16 Z1635 16),(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨Z2628,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),Z2628,Z2628⟩,⟨Z3385,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1093 u69 69) u93 93),(zp true [7,21,38] [] 0 0 (by decide)),(R (R Z1093 u69 69) u93 93),(R (R Z1093 u69 69) u93 93)⟩,⟨Z1885,(R (zp true [26,41,62] [] 0 0 (by decide)) u106 106),Z1885,Z1885⟩,⟨(R Z2813 u23 23),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2813 u23 23),(R Z2813 u23 23)⟩,(zb 39 1 (by decide))⟩⟩,⟨⟨⟨(R Z165 u12 12),(zp true [7,55] [16] 1 0 (by decide)),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1235 87),(R (zp true [14,26,37] [] 0 0 (by decide)) u79 79),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2098,(zp true [35,55,62] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨bk43.2.2.2.1.1,(zp false [18,39,51] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [26,31] [16] 1 0 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1431,(R (zp true [19,28,55] [] 0 0 (by decide)) u93 93),Z1431,Z1431⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R (R Z3263 u111 111) u125 125),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z996,(R (zp true [41,55] [32] 0 1 (by decide)) u106 106),Z996,Z996⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [21,35,62] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2666,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z2666,Z2666⟩,⟨Z3512,(zp false [39,53,63] [] 0 0 (by decide)),Z3512,Z3512⟩⟩,⟨⟨Z1110,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u93 93) u106 106),Z1110,Z1110⟩,⟨Z1981,(R (R (zp true [28,35,41] [] 0 0 (by decide)) u93 93) u106 106),Z1981,Z1981⟩,⟨Z2843,(zp false [17,23,27] [] 0 0 (by decide)),Z2843,Z2843⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u26 Z1260 26),(R (R (zp true [14,31,41] [] 0 0 (by decide)) u79 79) u106 106),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨bk43.2.1.1.2.1.2,(zp true [38,47,59] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3070,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3070,Z3070⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨(R Z1489 u13 13),(zp true [19,35,62] [] 0 0 (by decide)),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,24,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3295,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3295,Z3295⟩⟩,⟨⟨Z1016,(zp true [59,62] [16] 1 0 (by decide)),Z1016,Z1016⟩,⟨Z1784,(zp true [21,47,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.1.2.2.2.1,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩,(zb 26 1 (by decide))⟩,⟨⟨(R u87 Z1176 87),(zp true [7,35,47] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z2046 u101 101) u111 111),(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨Z2861,(zp false [17,27,30] [] 0 0 (by decide)),Z2861,Z2861⟩,(zb 53 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1196 87),(zp true [7,55,59] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2066,(zp true [31,38,55] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2885,(zp false [17,33,51] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u87 Z345 87),(zp true [19,37] [32] 0 1 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1361,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u79 79) u106 106),Z1361,Z1361⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3098,(zp false [23,27,51] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨(R u26 Z894 26),(zp true [31,55] [32] 0 1 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1605,(zp true [21,26,37] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3351,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z1036,(zp true [7,19,37] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1864,(zp true [26,35,47] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R u126 Z2778 126),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [7,26] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1223 u23 23),(R (zp true [14,21,31] [] 0 0 (by decide)) u79 79),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2086,(zp true [35,37,59] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2949,(zp false [18,23,63] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R u16 Z367 16),(zp true [21,38] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1411,(zp true [19,21,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u16 Z2455 16),(zp false [3,17,51] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3211,(zp false [23,33,39] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z970,(zp true [37,47] [16] 1 0 (by decide)),Z970,Z970⟩,⟨(R u16 Z1641 16),(zp true [21,31,38] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2646,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z2646,Z2646⟩,⟨Z3465,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1098,(zp true [7,21,59] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1889,(zp true [26,55,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u87 Z2820 87),(zp false [17,18,63] [] 0 0 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨Z173,(zp true [7,62] [16] 1 0 (by decide)),Z173,Z173⟩,⟨Z1239,(R (zp true [14,26,59] [] 0 0 (by decide)) u79 79),Z1239,Z1239⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [37,41,55] [] 0 0 (by decide)) u106 106),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.1.2.2,(zp false [20,23,24] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (zp true [26,41] [32] 0 1 (by decide)) u106 106),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u76 Z1447 76),(zp true [19,31,37] [] 0 0 (by decide)),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3271,(zp false [24,30,57] [] 0 0 (by decide)),Z3271,Z3271⟩⟩,⟨⟨Z1000,(R (zp true [41,62] [32] 0 0 (by decide)) u106 106),Z1000,Z1000⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [21,37,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2673,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),Z2673,Z2673⟩,(zb 20 4 (by decide))⟩,⟨⟨Z1114,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z1114,Z1114⟩,⟨(R (R (R Z1994 u70 70) u101 101) u110 110),(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),(R (R (R Z1994 u70 70) u101 101) u110 110),(R (R (R Z1994 u70 70) u101 101) u110 110)⟩,⟨Z2847,(zp false [17,23,51] [] 0 0 (by decide)),Z2847,Z2847⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R (zp true [14,41] [16] 1 0 (by decide)) u79 79) u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R Z1305 u73 73) u90 90) u93 93),(R (zp true [14,31,62] [] 0 0 (by decide)) u79 79),(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [41,47,55] [] 0 0 (by decide)) u106 106),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3076,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1521,(zp true [19,37,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨(R u126 Z3302 126),(zp false [27,30,51] [] 0 0 (by decide)),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z1020,(R (zp true [7,14,26] [] 0 0 (by decide)) u79 79),Z1020,Z1020⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,59,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2734,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2734,Z2734⟩,(zb 26 5 (by decide))⟩,⟨⟨(R u87 Z1180 87),(R (zp true [7,37,41] [] 0 0 (by decide)) u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2050,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z2050,Z2050⟩,⟨Z2867,(zp false [17,27,54] [] 0 0 (by decide)),Z2867,Z2867⟩,(zb 54 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 6 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1201,(R (zp true [14,19,26] [] 0 0 (by decide)) u79 79),Z1201,Z1201⟩,⟨Z2072,(R (zp true [31,41,59] [] 0 0 (by decide)) u106 106),Z2072,Z2072⟩,⟨Z2889,(zp false [17,51,53] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R u16 Z355 16),(zp true [19,59] [16] 1 0 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1387,(R (zp true [14,47,59] [] 0 0 (by decide)) u79 79),Z1387,Z1387⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3102,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R Z931 u90 90),(zp true [31,62] [32] 0 1 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1625,(zp true [21,26,55] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3359,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z1040,(zp true [7,19,55] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1874,(zp true [26,37,47] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2790,(zp false [6,33,39] [] 0 0 (by decide)),Z2790,Z2790⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [7,31] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1227,(R (R (zp true [14,21,41] [] 0 0 (by decide)) u79 79) u106 106),Z1227,Z1227⟩,⟨Z2090,(zp true [35,38,55] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨(R u26 Z2962 26),(zp false [18,27,53] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u16 Z371 16),(zp true [21,47] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1415 26),(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),(zp false [3,17,63] [] 0 0 (by decide)),(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩,⟨Z3235,(zp false [23,51,63] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨Z986,(zp true [37,59] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1647,(zp true [21,31,59] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨Z2650,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),Z2650,Z2650⟩,⟨Z3491,(zp false [30,33,51] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨Z1102,(zp true [7,26,37] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1949,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),Z1949,Z1949⟩,⟨(R u87 Z2828 87),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨Z177,(R (zp true [14,21] [32] 0 1 (by decide)) u79 79),Z177,Z177⟩,⟨Z1244,(R (R (R (zp true [14,28,41] [] 0 0 (by decide)) u79 79) u93 93) u106 106),Z1244,Z1244⟩,⟨(R Z2177 u10 10),(zp true [37,47,59] [] 0 0 (by decide)),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨bk107.2.2.2.2.2.2,(zp false [20,23,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(zp true [26,55] [32] 0 1 (by decide)),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1457,(zp true [19,31,55] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨bk113.1.2.1.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3281,(zp false [24,39,54] [] 0 0 (by decide)),Z3281,Z3281⟩⟩,⟨⟨Z1004,(zp true [47,59] [16] 1 0 (by decide)),Z1004,Z1004⟩,⟨Z1754,(zp true [21,38,55] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2677,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z2677,Z2677⟩,(zb 23 2 (by decide))⟩,⟨⟨Z1128,(R (zp true [7,31,41] [] 0 0 (by decide)) u106 106),Z1128,Z1128⟩,⟨Z2006,(R (zp true [28,37,55] [] 0 0 (by decide)) u93 93),Z2006,Z2006⟩,⟨Z2851,(zp false [17,24,27] [] 0 0 (by decide)),Z2851,Z2851⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨(R Z273 u14 14),(R (zp true [14,55] [16] 1 0 (by decide)) u79 79),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1312 26),(R (zp true [14,35,47] [] 0 0 (by decide)) u79 79),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (zp true [41,55,62] [] 0 0 (by decide)) u106 106),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3082,(zp false [20,33,51] [] 0 0 (by decide)),Z3082,Z3082⟩⟩,⟨⟨(R u16 Z787 16),(zp true [31,35] [16] 1 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1572,(R (zp true [19,41,55] [] 0 0 (by decide)) u106 106),Z1572,Z1572⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨(R u126 Z3306 126),(zp false [27,33,39] [] 0 0 (by decide)),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1024,(R (zp true [7,14,37] [] 0 0 (by decide)) u79 79),Z1024,Z1024⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2757,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2757,Z2757⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u87 Z1184 87),(zp true [7,37,62] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2054,(zp true [31,35,47] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2872,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2872,Z2872⟩,(zb 55 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.1,(zb 62 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1215,(R (zp true [14,19,37] [] 0 0 (by decide)) u79 79),Z1215,Z1215⟩,⟨Z2078,(zp true [31,47,62] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z2893,(zp false [17,53,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z359,(R (zp true [21,28] [16] 0 0 (by decide)) u93 93),Z359,Z359⟩,⟨Z1393,(R (zp true [14,59,62] [] 0 0 (by decide)) u79 79),Z1393,Z1393⟩,⟨bk45.2.2.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z936,(zp true [35,47] [16] 1 0 (by decide)),Z936,Z936⟩,⟨(R u16 Z1631 16),(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3378,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R Z1064 u23 23),(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1879,(zp true [26,38,47] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2809 u23 23),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2809 u23 23),(R Z2809 u23 23)⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [7,41] [16] 1 0 (by decide)) u106 106),Z160,Z160⟩,⟨(R u87 Z1231 87),(R (zp true [14,21,62] [] 0 0 (by decide)) u79 79),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2094,(zp true [35,47,55] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨(R (R Z2996 u90 90) u106 106),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2996 u90 90) u106 106),(R (R Z2996 u90 90) u106 106)⟩⟩,⟨⟨Z386,(zp true [21,59] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1422,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z1422,Z1422⟩,⟨bk49.1.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R (R Z3258 u111 111) u125 125),(zp false [24,27,63] [] 0 0 (by decide)),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z992,(zp true [38,59] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1669,(R (zp true [21,35,41] [] 0 0 (by decide)) u106 106),Z1669,Z1669⟩,⟨Z2659,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z2659,Z2659⟩,⟨Z3500,(zp false [33,39,63] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z1106,(zp true [7,26,59] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1959,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z1959,Z1959⟩,⟨(R u87 Z2833 87),(zp false [17,20,53] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R (zp true [14,28] [32] 0 1 (by decide)) u79 79) u93 93),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1253,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u79 79) u93 93),Z1253,Z1253⟩,⟨bk43.2.1.1.1.1,(zp true [37,59,62] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3052,(zp false [20,24,63] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1468,(R (zp true [19,35,41] [] 0 0 (by decide)) u106 106),Z1468,Z1468⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨(R u126 Z3291 126),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z1008,(zp true [55,59] [16] 1 0 (by decide)),Z1008,Z1008⟩,⟨(R (R Z1779 u66 66) u106 106),(R (zp true [21,41,55] [] 0 0 (by decide)) u106 106),(R (R Z1779 u66 66) u106 106),(R (R Z1779 u66 66) u106 106)⟩,⟨Z2681,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z2681,Z2681⟩,(zb 25 1 (by decide))⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(zp true [7,31,62] [] 0 0 (by decide)),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2021,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u106 106),Z2021,Z2021⟩,⟨Z2857,(zp false [17,24,54] [] 0 0 (by decide)),Z2857,Z2857⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨Z318,(R (zp true [14,62] [16] 1 0 (by decide)) u79 79),Z318,Z318⟩,⟨(R u26 Z1320 26),(R (R (zp true [14,37,41] [] 0 0 (by decide)) u79 79) u106 106),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk43.2.1.2.2.2.1,(zp true [47,59,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3089,(zp false [23,24,30] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,37] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1578,(zp true [19,47,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3310,(zp false [27,39,57] [] 0 0 (by decide)),Z3310,Z3310⟩⟩,⟨⟨Z1028,(R (zp true [7,14,55] [] 0 0 (by decide)) u79 79),Z1028,Z1028⟩,⟨Z1849,(zp true [26,31,38] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u126 Z2768 126),(zp false [6,17,51] [] 0 0 (by decide)),(R u126 Z2768 126),(R u126 Z2768 126)⟩,(zb 31 5 (by decide))⟩,⟨⟨(R u87 Z1188 87),(zp true [7,38,62] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2058,(zp true [31,37,38] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2877,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2877,Z2877⟩,(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 59 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u87 Z1193 87),(zp true [7,47,55] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2063,(zp true [31,37,62] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2882,(zp false [17,30,53] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R u87 Z332 87),(zp true [19,31] [16] 1 0 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 (R Z1330 u10 10) 26),(R (zp true [14,38,47] [] 0 0 (by decide)) u79 79),(R u26 (R Z1330 u10 10) 26),(R u26 (R Z1330 u10 10) 26)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3094,(zp false [23,27,30] [] 0 0 (by decide)),Z3094,Z3094⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [31,47] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1588,(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),Z1588,Z1588⟩,⟨bk113.2.1.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3325,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z1033,(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),Z1033,Z1033⟩,⟨Z1859,(zp true [26,31,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u126 Z2775 126),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [7,19] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1220,(R (zp true [14,19,62] [] 0 0 (by decide)) u79 79),Z1220,Z1220⟩,⟨Z2083,(R (zp true [35,37,41] [] 0 0 (by decide)) u106 106),Z2083,Z2083⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,23,33] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z364 16),(zp true [21,37] [16] 1 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1408,(zp true [19,21,37] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,17,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(zp false [23,30,51] [] 0 0 (by decide)),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u87 Z967 87),(zp true [37,38] [32] 0 1 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u16 Z1637 16),(R (zp true [21,28,62] [] 0 0 (by decide)) u93 93),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2637,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z2637,Z2637⟩,⟨Z3388,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩,⟨⟨Z1095,(R (zp true [7,21,41] [] 0 0 (by decide)) u106 106),Z1095,Z1095⟩,⟨Z1886,(zp true [26,47,55] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2815,(zp false [17,18,51] [] 0 0 (by decide)),Z2815,Z2815⟩,(zb 39 2 (by decide))⟩⟩,⟨⟨⟨(R Z166 u12 12),(zp true [7,55] [32] 0 1 (by decide)),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u87 Z1236 87),(R (R (zp true [14,26,41] [] 0 0 (by decide)) u79 79) u106 106),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2099,(zp true [37,38,47] [] 0 0 (by decide)),Z2099,Z2099⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z402 u70 70),(zp true [26,31] [32] 0 1 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1444,(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),Z1444,Z1444⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3264,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z997,(R (zp true [41,59] [16] 1 0 (by decide)) u106 106),Z997,Z997⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [21,37,38] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2669,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2669,Z2669⟩,⟨Z3517,(zp false [39,54,63] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨Z1111,(R (zp true [7,28,47] [] 0 0 (by decide)) u93 93),Z1111,Z1111⟩,⟨(R (R Z1990 u101 101) u110 110),(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),(R (R Z1990 u101 101) u110 110),(R (R Z1990 u101 101) u110 110)⟩,⟨Z2844,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2844,Z2844⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Z250,(R (zp true [14,37] [16] 1 0 (by decide)) u79 79),Z250,Z250⟩,⟨(R u26 Z1261 26),(R (zp true [14,31,47] [] 0 0 (by decide)) u79 79),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u43 Z2225 43),(zp true [38,47,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3073,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z611 76),(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1490 u13 13),(zp true [19,37,47] [] 0 0 (by decide)),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3297,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3297,Z3297⟩⟩,⟨⟨Z1017,(zp true [59,62] [32] 0 1 (by decide)),Z1017,Z1017⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,47,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.2.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨(R u87 Z1177 87),(zp true [7,35,55] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2047 u111 111),(R (zp true [28,47,62] [] 0 0 (by decide)) u93 93),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2864,(zp false [17,27,39] [] 0 0 (by decide)),Z2864,Z2864⟩,(zb 53 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u87 Z1197 87),(zp true [7,55,62] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2067,(zp true [31,38,62] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2886,(zp false [17,39,51] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(zp true [19,47] [16] 1 0 (by decide)),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,⟨Z1365,(R (R (zp true [14,41,59] [] 0 0 (by decide)) u79 79) u106 106),Z1365,Z1365⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3099,(zp false [23,27,53] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨Z906,(zp true [31,59] [16] 1 0 (by decide)),Z906,Z906⟩,⟨(R u87 Z1607 87),(zp true [21,26,38] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3352,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z1037,(zp true [7,19,38] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1866,(zp true [26,35,55] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u126 Z2780 126),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [7,28] [16] 1 0 (by decide)) u93 93),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1224 u23 23),(R (zp true [14,21,35] [] 0 0 (by decide)) u79 79),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2087,(zp true [35,37,62] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨(R u26 Z2950 26),(zp false [18,24,51] [] 0 0 (by decide)),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u16 Z368 16),(zp true [21,47] [16] 0 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1412,(zp true [19,21,55] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2456,(zp false [3,17,53] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3220,(zp false [23,39,51] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z971,(zp true [37,47] [32] 0 1 (by decide)),Z971,Z971⟩,⟨(R u16 Z1642 16),(R (zp true [21,31,41] [] 0 0 (by decide)) u106 106),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2647,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z2647,Z2647⟩,⟨Z3473,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3473,Z3473⟩⟩,⟨⟨Z1099,(zp true [7,21,62] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk45.1.1.2.2.1,(zp true [26,55,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2821,(zp false [17,20,23] [] 0 0 (by decide)),Z2821,Z2821⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨Z174,(zp true [7,62] [32] 0 1 (by decide)),Z174,Z174⟩,⟨Z1241,(R (zp true [14,26,62] [] 0 0 (by decide)) u79 79),Z1241,Z1241⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [37,41,59] [] 0 0 (by decide)) u106 106),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z429 u10 10) u13 13),(zp true [26,47] [16] 1 0 (by decide)),(R (R Z429 u10 10) u13 13),(R (R Z429 u10 10) u13 13)⟩,⟨Z1448,(zp true [19,31,38] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk113.1.1.2.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3272,(zp false [24,30,63] [] 0 0 (by decide)),Z3272,Z3272⟩⟩,⟨⟨Z1001,(R (zp true [41,62] [32] 0 1 (by decide)) u106 106),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [21,37,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2674,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),Z2674,Z2674⟩,(zb 20 5 (by decide))⟩,⟨⟨Z1115,(zp true [7,31,35] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R (R Z1995 u70 70) u110 110),(R (zp true [28,37,38] [] 0 0 (by decide)) u93 93),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2848,(zp false [17,23,53] [] 0 0 (by decide)),Z2848,Z2848⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z270,(R (R (zp true [14,41] [32] 0 1 (by decide)) u79 79) u106 106),Z270,Z270⟩,⟨(R u26 Z1308 26),(R (zp true [14,35,37] [] 0 0 (by decide)) u79 79),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [41,47,59] [] 0 0 (by decide)) u106 106),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3077,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩⟩,⟨⟨(R Z750 u13 13),(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u26 Z1524 26),(zp true [19,38,47] [] 0 0 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨(R u126 Z3303 126),(zp false [27,30,53] [] 0 0 (by decide)),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z1021,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u79 79) u93 93),Z1021,Z1021⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2750,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),Z2750,Z2750⟩,(zb 28 1 (by decide))⟩,⟨⟨(R u87 Z1181 87),(zp true [7,37,47] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2051,(zp true [31,35,37] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2869,(zp false [17,27,57] [] 0 0 (by decide)),Z2869,Z2869⟩,(zb 54 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 62 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1212,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u79 79) u93 93),Z1212,Z1212⟩,⟨Z2075,(R (zp true [31,41,62] [] 0 0 (by decide)) u106 106),Z2075,Z2075⟩,⟨Z2890,(zp false [17,51,54] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨Z356,(zp true [19,59] [32] 0 1 (by decide)),Z356,Z356⟩,⟨Z1388,(R (zp true [14,47,62] [] 0 0 (by decide)) u79 79),Z1388,Z1388⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3103,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3103,Z3103⟩⟩,⟨⟨(R Z932 u66 66),(zp true [35,37] [32] 0 1 (by decide)),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u16 Z1628 16),(zp true [21,26,59] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3372,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z1041,(zp true [7,19,59] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1875,(zp true [26,37,55] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2792,(zp false [6,39,51] [] 0 0 (by decide)),Z2792,Z2792⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [7,35] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R u87 Z1228 87),(R (zp true [14,21,47] [] 0 0 (by decide)) u79 79),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2091,(R (zp true [35,41,47] [] 0 0 (by decide)) u106 106),Z2091,Z2091⟩,⟨(R u26 Z2966 26),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z372,(zp true [21,55] [16] 1 0 (by decide)),Z372,Z372⟩,⟨(R u26 Z1417 26),(zp true [19,26,31] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),(zp false [3,18,23] [] 0 0 (by decide)),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩,⟨Z3236,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z3236,Z3236⟩⟩,⟨⟨Z989,(zp true [37,62] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1656,(zp true [21,31,62] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨Z2651,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),Z2651,Z2651⟩,⟨Z3495,(zp false [30,39,51] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1103,(R (zp true [7,26,41] [] 0 0 (by decide)) u106 106),Z1103,Z1103⟩,⟨Z1950,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z1950,Z1950⟩,⟨Z2830,(zp false [17,20,30] [] 0 0 (by decide)),Z2830,Z2830⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (zp true [14,26] [16] 1 0 (by decide)) u79 79),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1245,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u93 93),Z1245,Z1245⟩,⟨(R Z2178 u10 10),(zp true [37,47,62] [] 0 0 (by decide)),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(zp true [26,59] [16] 1 0 (by decide)),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u76 Z1458 76),(zp true [19,31,59] [] 0 0 (by decide)),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3282,(zp false [24,39,57] [] 0 0 (by decide)),Z3282,Z3282⟩⟩,⟨⟨Z1005,(zp true [47,59] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1755,(zp true [21,38,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2678,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),Z2678,Z2678⟩,(zb 23 4 (by decide))⟩,⟨⟨Z1134,(zp true [7,31,47] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z2017,(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),Z2017,Z2017⟩,⟨Z2852,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2852,Z2852⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨Z300,(R (zp true [14,55] [32] 0 1 (by decide)) u79 79),Z300,Z300⟩,⟨(R u26 Z1314 26),(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [41,59,62] [] 0 0 (by decide)) u106 106),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3083,(zp false [20,51,53] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R u16 Z797 16),(zp true [31,35] [32] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1573,(R (zp true [19,41,59] [] 0 0 (by decide)) u106 106),Z1573,Z1573⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3307,(zp false [27,33,51] [] 0 0 (by decide)),Z3307,Z3307⟩⟩,⟨⟨Z1025,(R (zp true [7,14,38] [] 0 0 (by decide)) u79 79),Z1025,Z1025⟩,⟨bk107.1.2.1.1.1,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R Z2759 u62 62),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩,(zb 31 0 (by decide))⟩,⟨⟨(R u87 Z1185 87),(R (zp true [7,38,41] [] 0 0 (by decide)) u106 106),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2055,(zp true [31,35,55] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2873,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2873,Z2873⟩,(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(zb 62 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1216,(R (R (zp true [14,19,41] [] 0 0 (by decide)) u79 79) u106 106),Z1216,Z1216⟩,⟨Z2079,(zp true [31,55,59] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨bk49.2.2.2.1.1,(zp false [17,57,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z360,(R (zp true [21,28] [32] 0 0 (by decide)) u93 93),Z360,Z360⟩,⟨Z1394,(zp true [19,21,26] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk45.2.1.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z957 u23 23),(zp true [35,47] [32] 0 1 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1632,(R (R (zp true [21,28,41] [] 0 0 (by decide)) u93 93) u106 106),Z1632,Z1632⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3380,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R Z1065 u23 23),(zp true [7,21,31] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1880,(zp true [26,38,55] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2810 u23 23),(zp false [17,18,24] [] 0 0 (by decide)),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (zp true [7,41] [32] 0 1 (by decide)) u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 Z1232 87),(R (R (zp true [14,26,28] [] 0 0 (by decide)) u79 79) u93 93),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2095,(zp true [35,47,59] [] 0 0 (by decide)),Z2095,Z2095⟩,⟨Z2999,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z389,(zp true [21,62] [16] 1 0 (by decide)),Z389,Z389⟩,⟨(R u26 Z1424 26),(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R (R Z3260 u111 111) u125 125),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z993,(R (zp true [41,47] [16] 1 0 (by decide)) u106 106),Z993,Z993⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [21,35,47] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2662,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),Z2662,Z2662⟩,⟨Z3501,(zp false [39,51,54] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨Z1107,(zp true [7,26,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1962,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z1962,Z1962⟩,⟨Z2834,(zp false [17,20,54] [] 0 0 (by decide)),Z2834,Z2834⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (zp true [14,31] [16] 1 0 (by decide)) u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1254,(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79),Z1254,Z1254⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [38,41,47] [] 0 0 (by decide)) u106 106),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3057,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3057,Z3057⟩⟩,⟨⟨(R u76 Z599 76),(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1471,(zp true [19,35,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk113.1.1.1.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R u126 Z3292 126),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z1009,(zp true [55,59] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨(R Z1780 u66 66),(R (zp true [21,41,59] [] 0 0 (by decide)) u106 106),(R Z1780 u66 66),(R Z1780 u66 66)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 25 4 (by decide))⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(zp true [7,35,37] [] 0 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2032,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u93 93) u106 106),Z2032,Z2032⟩,⟨Z2858,(zp false [17,24,57] [] 0 0 (by decide)),Z2858,Z2858⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨(R Z321 u23 23),(R (zp true [14,62] [32] 0 1 (by decide)) u79 79),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u26 Z1322 26),(R (zp true [14,37,47] [] 0 0 (by decide)) u79 79),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨bk43.2.1.2.2.2.2,(zp true [55,59,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3090,(zp false [23,24,39] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [31,38] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1579,(zp true [19,47,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3315,(zp false [27,51,63] [] 0 0 (by decide)),Z3315,Z3315⟩⟩,⟨⟨Z1029,(R (zp true [7,14,59] [] 0 0 (by decide)) u79 79),Z1029,Z1029⟩,⟨Z1850,(R (zp true [26,31,41] [] 0 0 (by decide)) u106 106),Z1850,Z1850⟩,⟨(R u126 Z2769 126),(zp false [6,17,53] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u87 Z1189 87),(R (zp true [7,41,47] [] 0 0 (by decide)) u106 106),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2059,(R (zp true [31,37,41] [] 0 0 (by decide)) u106 106),Z2059,Z2059⟩,⟨Z2878,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2878,Z2878⟩,(zb 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 59 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u87 Z1194 87),(zp true [7,47,59] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2064,(R (zp true [31,38,41] [] 0 0 (by decide)) u106 106),Z2064,Z2064⟩,⟨Z2883,(zp false [17,30,57] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨Z333,(zp true [19,31] [32] 0 1 (by decide)),Z333,Z333⟩,⟨(R u26 (R Z1333 u10 10) 26),(R (zp true [14,38,55] [] 0 0 (by decide)) u79 79),(R u26 (R Z1333 u10 10) 26),(R u26 (R Z1333 u10 10) 26)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3095,(zp false [23,27,33] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [31,47] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1591,(zp true [21,26,31] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3328,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1034,(zp true [7,19,31] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1862,(zp true [26,35,37] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2776,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2776,Z2776⟩,(zb 34 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,21] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1221,(R (zp true [14,21,26] [] 0 0 (by decide)) u79 79),Z1221,Z1221⟩,⟨Z2084,(zp true [35,37,47] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R (R Z2942 u105 105) u125 125),(zp false [18,23,39] [] 0 0 (by decide)),(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨Z365,(zp true [21,37] [32] 0 1 (by decide)),Z365,Z365⟩,⟨Z1409,(zp true [19,21,38] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨Z2435,(zp false [3,17,33] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(zp false [23,30,53] [] 0 0 (by decide)),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u87 Z968 87),(R (zp true [37,41] [16] 1 0 (by decide)) u106 106),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u16 Z1639 16),(zp true [21,31,35] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2643,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z2643,Z2643⟩,⟨Z3401,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3401,Z3401⟩⟩,⟨⟨Z1096,(zp true [7,21,47] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1887,(zp true [26,47,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u87 Z2817 87),(zp false [17,18,53] [] 0 0 (by decide)),(R u87 Z2817 87),(R u87 Z2817 87)⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨(R Z167 u12 12),(zp true [7,59] [16] 1 0 (by decide)),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u87 Z1237 87),(R (zp true [14,26,47] [] 0 0 (by decide)) u79 79),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2100,(zp true [37,38,55] [] 0 0 (by decide)),Z2100,Z2100⟩,⟨bk107.2.2.2.2.1.1,(zp false [18,51,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zp true [26,35] [32] 0 1 (by decide)),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u76 Z1445 76),(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3269,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3269,Z3269⟩⟩,⟨⟨Z998,(R (zp true [41,59] [32] 0 1 (by decide)) u106 106),Z998,Z998⟩,⟨Z1678,(R (zp true [21,37,41] [] 0 0 (by decide)) u106 106),Z1678,Z1678⟩,⟨Z2671,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z2671,Z2671⟩,(zb 20 1 (by decide))⟩,⟨⟨Z1112,(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),Z1112,Z1112⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,⟨Z2845,(zp false [17,23,30] [] 0 0 (by decide)),Z2845,Z2845⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨Z263,(R (zp true [14,37] [32] 0 1 (by decide)) u79 79),Z263,Z263⟩,⟨(R (R (R Z1301 u73 73) u90 90) u93 93),(R (zp true [14,31,55] [] 0 0 (by decide)) u79 79),(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,⟨bk107.1.2.2.2.1.2,(zp true [38,55,59] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3074,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3074,Z3074⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1492 u13 13),(zp true [19,37,55] [] 0 0 (by decide)),(R Z1492 u13 13),(R Z1492 u13 13)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3298,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3298,Z3298⟩⟩,⟨⟨Z1018,(R (zp true [7,14,19] [] 0 0 (by decide)) u79 79),Z1018,Z1018⟩,⟨bk43.1.1.2.2.1.1,(zp true [21,55,59] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 26 3 (by decide))⟩,⟨⟨(R u87 Z1178 87),(zp true [7,35,62] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R (R Z2048 u101 101) u111 111),(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z2865,(zp false [17,27,51] [] 0 0 (by decide)),Z2865,Z2865⟩,(zb 53 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 7 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u87 Z1198 87),(zp true [7,59,62] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2068,(R (zp true [31,41,47] [] 0 0 (by decide)) u106 106),Z2068,Z2068⟩,⟨Z2887,(zp false [17,39,53] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨Z353,(zp true [19,47] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1371,(R (R (zp true [14,41,62] [] 0 0 (by decide)) u79 79) u106 106),Z1371,Z1371⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3100,(zp false [23,27,57] [] 0 0 (by decide)),Z3100,Z3100⟩⟩,⟨⟨Z922,(zp true [31,59] [32] 0 1 (by decide)),Z922,Z922⟩,⟨(R u87 Z1616 87),(R (zp true [21,26,41] [] 0 0 (by decide)) u106 106),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,51,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3353,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z1038,(R (zp true [7,19,41] [] 0 0 (by decide)) u106 106),Z1038,Z1038⟩,⟨Z1869,(zp true [26,35,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2783,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2783,Z2783⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1225 u23 23),(R (zp true [14,21,37] [] 0 0 (by decide)) u79 79),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2088,(R (zp true [35,38,41] [] 0 0 (by decide)) u106 106),Z2088,Z2088⟩,⟨Z2960,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨Z369,(zp true [21,47] [16] 1 0 (by decide)),Z369,Z369⟩,⟨Z1413,(zp true [19,21,59] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨(R (R Z2482 u110 110) u111 111),(zp false [3,17,54] [] 0 0 (by decide)),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨Z3232,(zp false [23,39,54] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R u87 Z979 87),(zp true [37,55] [32] 0 1 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1643,(zp true [21,31,47] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨Z2648,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z2648,Z2648⟩,⟨Z3488,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1100,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z1100,Z1100⟩,⟨bk45.1.1.2.2.2.2,(zp true [26,59,62] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u87 Z2822 87),(zp false [17,20,24] [] 0 0 (by decide)),(R u87 Z2822 87),(R u87 Z2822 87)⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (zp true [14,19] [32] 0 1 (by decide)) u79 79),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1242,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u79 79) u93 93),Z1242,Z1242⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [37,41,62] [] 0 0 (by decide)) u106 106),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.1.1,(zp false [20,23,30] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z512,(zp true [26,47] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R u76 Z1449 76),(R (zp true [19,31,41] [] 0 0 (by decide)) u106 106),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,23,24] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3273,(zp false [24,39,51] [] 0 0 (by decide)),Z3273,Z3273⟩⟩,⟨⟨Z1002,(zp true [47,55] [16] 1 0 (by decide)),Z1002,Z1002⟩,⟨Z1731,(zp true [21,37,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2675,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),Z2675,Z2675⟩,(zb 23 0 (by decide))⟩,⟨⟨Z1122,(zp true [7,31,37] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1996,(R (R (zp true [28,37,41] [] 0 0 (by decide)) u93 93) u106 106),Z1996,Z1996⟩,⟨Z2849,(zp false [17,23,57] [] 0 0 (by decide)),Z2849,Z2849⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨(R Z271 u14 14),(R (zp true [14,47] [16] 1 0 (by decide)) u79 79),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u26 Z1309 26),(R (zp true [14,35,38] [] 0 0 (by decide)) u79 79),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u106 106),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3078,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3078,Z3078⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u26 Z1530 26),(zp true [19,38,59] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨(R u126 Z3304 126),(zp false [27,30,57] [] 0 0 (by decide)),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z1022,(R (zp true [7,14,31] [] 0 0 (by decide)) u79 79),Z1022,Z1022⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2755 u62 62),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩,(zb 28 5 (by decide))⟩,⟨⟨(R u87 Z1182 87),(zp true [7,37,55] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2052,(zp true [31,35,38] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2870,(zp false [17,27,63] [] 0 0 (by decide)),Z2870,Z2870⟩,(zb 55 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 62 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1213,(R (zp true [14,19,31] [] 0 0 (by decide)) u79 79),Z1213,Z1213⟩,⟨Z2076,(zp true [31,47,55] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2891,(zp false [17,51,63] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨Z357,(zp true [21,26] [16] 1 0 (by decide)),Z357,Z357⟩,⟨Z1391,(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),Z1391,Z1391⟩,⟨(R u45 (R Z2312 u13 13) 45),(zp false [3,6,39] [] 0 0 (by decide)),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3104,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3104,Z3104⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(zp true [35,38] [32] 0 1 (by decide)),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1629,(zp true [21,26,62] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3373,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩,⟨⟨Z1042,(zp true [7,19,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1876,(zp true [26,37,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2793,(zp false [6,51,54] [] 0 0 (by decide)),Z2793,Z2793⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [7,37] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R u87 Z1229 87),(R (zp true [14,21,55] [] 0 0 (by decide)) u79 79),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2092,(R (zp true [35,41,55] [] 0 0 (by decide)) u106 106),Z2092,Z2092⟩,⟨(R u126 Z2973 126),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u16 Z373 16),(zp true [21,55] [32] 0 1 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1418,(zp true [19,26,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨(R (R Z2486 u80 80) u111 111),(zp false [3,18,24] [] 0 0 (by decide)),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3237,(zp false [24,27,54] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z990,(zp true [38,47] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1658,(zp true [21,35,37] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨Z2653,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z2653,Z2653⟩,⟨Z3496,(zp false [30,51,57] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z1104,(zp true [7,26,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1955,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u93 93) u106 106),Z1955,Z1955⟩,⟨(R u87 Z2831 87),(zp false [17,20,39] [] 0 0 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (zp true [14,26] [32] 0 1 (by decide)) u79 79),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1246,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u79 79) u93 93),Z1246,Z1246⟩,⟨(R Z2179 u10 10),(zp true [37,55,59] [] 0 0 (by decide)),(R Z2179 u10 10),(R Z2179 u10 10)⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,23,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [26,59] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u76 Z1459 76),(zp true [19,31,62] [] 0 0 (by decide)),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3283,(zp false [24,57,63] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨Z1006,(zp true [47,62] [16] 1 0 (by decide)),Z1006,Z1006⟩,⟨Z1756,(zp true [21,38,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2679,(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),Z2679,Z2679⟩,(zb 23 5 (by decide))⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(zp true [7,31,55] [] 0 0 (by decide)),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2018,(R (R (zp true [28,38,41] [] 0 0 (by decide)) u93 93) u106 106),Z2018,Z2018⟩,⟨Z2853,(zp false [17,24,30] [] 0 0 (by decide)),Z2853,Z2853⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨Z309,(R (zp true [14,59] [16] 1 0 (by decide)) u79 79),Z309,Z309⟩,⟨(R u26 Z1316 26),(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨bk43.2.1.2.1.2.1,(zp true [47,55,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3085,(zp false [20,53,63] [] 0 0 (by decide)),Z3085,Z3085⟩⟩,⟨⟨(R u16 (R (R Z803 u12 12) u14 14) 16),(zp true [31,35] [32] 0 1 (by decide)),(R u16 (R (R Z803 u12 12) u14 14) 16),(R u16 (R (R Z803 u12 12) u14 14) 16)⟩,⟨Z1575,(R (zp true [19,41,62] [] 0 0 (by decide)) u106 106),Z1575,Z1575⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3308,(zp false [27,33,63] [] 0 0 (by decide)),Z3308,Z3308⟩⟩,⟨⟨Z1026,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u79 79) u106 106),Z1026,Z1026⟩,⟨Z1833,(zp true [26,31,35] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R Z2760 u62 62),(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),(R Z2760 u62 62),(R Z2760 u62 62)⟩,(zb 31 2 (by decide))⟩,⟨⟨(R u87 Z1186 87),(zp true [7,38,47] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2056,(zp true [31,35,59] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2874,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2874,Z2874⟩,(zb 55 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z88,(zp true [47] [16,32] 0 1 (by decide)),Z88,Z88⟩,⟨Z1217,(R (zp true [14,19,47] [] 0 0 (by decide)) u79 79),Z1217,Z1217⟩,⟨Z2080,(zp true [31,55,62] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2916,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z361 16),(zp true [21,31] [16] 1 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1395,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Z1395,Z1395⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,17,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u126 Z3195 126),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z958 u23 23),(zp true [35,55] [32] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u16 Z1633 16),(R (zp true [21,28,47] [] 0 0 (by decide)) u93 93),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3382,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3382,Z3382⟩⟩,⟨⟨Z1067,(zp true [7,21,35] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1882,(R (zp true [26,41,47] [] 0 0 (by decide)) u106 106),Z1882,Z1882⟩,⟨(R Z2811 u23 23),(zp false [17,18,27] [] 0 0 (by decide)),(R Z2811 u23 23),(R Z2811 u23 23)⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨(R Z163 u12 12),(zp true [7,47] [16] 1 0 (by decide)),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u87 Z1233 87),(R (zp true [14,26,31] [] 0 0 (by decide)) u79 79),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2096,(zp true [35,47,62] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z398,(zp true [21,62] [32] 0 1 (by decide)),Z398,Z398⟩,⟨(R u26 Z1426 26),(R (zp true [19,28,37] [] 0 0 (by decide)) u93 93),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u49 Z2505 49),(zp false [3,18,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3261 u111 111) u125 125),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z994,(R (zp true [41,47] [32] 0 1 (by decide)) u106 106),Z994,Z994⟩,⟨(R Z1673 u94 94),(zp true [21,35,55] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2663,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2663,Z2663⟩,⟨Z3505,(zp false [39,51,57] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨Z1108,(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),Z1108,Z1108⟩,⟨Z1964,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1964,Z1964⟩,⟨Z2840,(zp false [17,20,63] [] 0 0 (by decide)),Z2840,Z2840⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(R (zp true [14,31] [32] 0 1 (by decide)) u79 79),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u26 Z1255 26),(R (zp true [14,31,37] [] 0 0 (by decide)) u79 79),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [38,41,62] [] 0 0 (by decide)) u106 106),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3063,(zp false [20,27,63] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (zp true [28,37] [16] 1 0 (by decide)) u93 93),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1477,(zp true [19,35,55] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u113 Z2521 113),(zp false [3,24,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u126 Z3293 126),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z1011,(zp true [55,62] [16] 1 0 (by decide)),Z1011,Z1011⟩,⟨(R (R Z1781 u66 66) u106 106),(R (zp true [21,41,62] [] 0 0 (by decide)) u106 106),(R (R Z1781 u66 66) u106 106),(R (R Z1781 u66 66) u106 106)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 25 5 (by decide))⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(zp true [7,35,38] [] 0 0 (by decide)),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R (R Z2043 u101 101) u111 111),(R (R (zp true [28,41,62] [] 0 0 (by decide)) u93 93) u106 106),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z2859,(zp false [17,24,63] [] 0 0 (by decide)),Z2859,Z2859⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨(R Z323 u23 23),(zp true [19,21] [16] 1 0 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u26 Z1325 26),(R (zp true [14,37,55] [] 0 0 (by decide)) u79 79),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3091,(zp false [23,24,57] [] 0 0 (by decide)),Z3091,Z3091⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [31,38] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1582,(zp true [19,55,59] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3318,(zp false [27,53,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z1030,(R (zp true [7,14,62] [] 0 0 (by decide)) u79 79),Z1030,Z1030⟩,⟨Z1853,(zp true [26,31,47] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u126 Z2771 126),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩,(zb 33 1 (by decide))⟩,⟨⟨(R u87 Z1190 87),(R (zp true [7,41,55] [] 0 0 (by decide)) u106 106),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2060,(zp true [31,37,47] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2879,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z2879,Z2879⟩,(zb 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 59 5 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u87 Z1195 87),(zp true [7,47,62] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2065,(zp true [31,38,47] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨Z2884,(zp false [17,30,63] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R u87 Z336 87),(zp true [19,35] [32] 0 1 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1360,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u79 79) u106 106),Z1360,Z1360⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3096,(zp false [23,27,39] [] 0 0 (by decide)),Z3096,Z3096⟩⟩,⟨⟨Z883,(zp true [31,55] [16] 1 0 (by decide)),Z883,Z883⟩,⟨(R u87 Z1603 87),(zp true [21,26,35] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk113.1.2.1.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3337,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z1035,(zp true [7,19,35] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1863,(R (zp true [26,35,41] [] 0 0 (by decide)) u106 106),Z1863,Z1863⟩,⟨(R u126 Z2777 126),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [7,21] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1222 u23 23),(R (R (zp true [14,21,28] [] 0 0 (by decide)) u79 79) u93 93),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2085,(zp true [35,37,55] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨Z2946,(zp false [18,23,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z366,(zp true [21,38] [16] 1 0 (by decide)),Z366,Z366⟩,⟨Z1410,(R (zp true [19,21,41] [] 0 0 (by decide)) u106 106),Z1410,Z1410⟩,⟨(R u16 Z2454 16),(zp false [3,17,39] [] 0 0 (by decide)),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(zp false [23,30,57] [] 0 0 (by decide)),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u87 Z969 87),(R (zp true [37,41] [32] 0 1 (by decide)) u106 106),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1640,(zp true [21,31,37] [] 0 0 (by decide)),Z1640,Z1640⟩,⟨Z2645,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z2645,Z2645⟩,⟨Z3460,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z1097,(zp true [7,21,55] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1888,(zp true [26,47,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2818,(zp false [17,18,54] [] 0 0 (by decide)),Z2818,Z2818⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨(R u76 Z172 76),(zp true [7,59] [32] 0 1 (by decide)),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1238,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z1238,Z1238⟩,⟨Z2101,(R (zp true [37,41,47] [] 0 0 (by decide)) u106 106),Z2101,Z2101⟩,⟨bk107.2.2.2.2.1.2,(zp false [18,51,63] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z404 u80 80),(zp true [26,37] [32] 0 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1446,(zp true [19,31,35] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3270,(zp false [24,30,39] [] 0 0 (by decide)),Z3270,Z3270⟩⟩,⟨⟨Z999,(R (zp true [41,62] [16] 0 0 (by decide)) u106 106),Z999,Z999⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [21,37,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2672,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z2672,Z2672⟩,(zb 20 2 (by decide))⟩,⟨⟨Z1113,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z1113,Z1113⟩,⟨(R (R (R Z1993 u70 70) u101 101) u110 110),(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),(R (R (R Z1993 u70 70) u101 101) u110 110),(R (R (R Z1993 u70 70) u101 101) u110 110)⟩,⟨Z2846,(zp false [17,23,39] [] 0 0 (by decide)),Z2846,Z2846⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1304 u73 73) u90 90),(R (zp true [14,31,59] [] 0 0 (by decide)) u79 79),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨bk107.2.1.1.1.1,(zp true [38,55,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3075,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u16 Z729 16),(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u26 Z1520 26),(zp true [19,37,59] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk49.1.2.1.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨(R u126 Z3301 126),(zp false [27,30,39] [] 0 0 (by decide)),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z1019,(R (zp true [7,14,21] [] 0 0 (by decide)) u79 79),Z1019,Z1019⟩,⟨Z1807,(zp true [21,55,62] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 26 4 (by decide))⟩,⟨⟨(R u87 Z1179 87),(zp true [7,37,38] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2049,(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),Z2049,Z2049⟩,⟨Z2866,(zp false [17,27,53] [] 0 0 (by decide)),Z2866,Z2866⟩,(zb 54 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(zb 62 0 (by decide)),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R u87 Z1200 87),(R (zp true [14,19,21] [] 0 0 (by decide)) u79 79),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2069,(R (zp true [31,41,55] [] 0 0 (by decide)) u106 106),Z2069,Z2069⟩,⟨Z2888,(zp false [17,39,57] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨Z354,(zp true [19,55] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1383,(R (zp true [14,47,55] [] 0 0 (by decide)) u79 79),Z1383,Z1383⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3101,(zp false [23,27,63] [] 0 0 (by decide)),Z3101,Z3101⟩⟩,⟨⟨(R (R Z930 u66 66) u90 90),(zp true [31,62] [16] 1 0 (by decide)),(R (R Z930 u66 66) u90 90),(R (R Z930 u66 66) u90 90)⟩,⟨(R (R Z1621 u79 79) u93 93),(zp true [21,26,47] [] 0 0 (by decide)),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3357,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z1039,(zp true [7,19,47] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1873,(R (zp true [26,37,41] [] 0 0 (by decide)) u106 106),Z1873,Z1873⟩,⟨Z2787,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [7,31] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1226 u23 23),(R (zp true [14,21,38] [] 0 0 (by decide)) u79 79),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2089,(zp true [35,38,47] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨(R u26 Z2961 26),(zp false [18,27,51] [] 0 0 (by decide)),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u16 Z370 16),(zp true [21,47] [32] 0 0 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u26 Z1414 26),(zp true [19,21,62] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(zp false [3,17,57] [] 0 0 (by decide)),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨Z3234,(zp false [23,39,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R u87 Z980 87),(zp true [37,59] [16] 1 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u16 Z1645 16),(zp true [21,31,55] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2649,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z2649,Z2649⟩,⟨Z3489,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z1101,(zp true [7,26,31] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1943,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z1943,Z1943⟩,⟨(R u87 Z2823 87),(zp false [17,20,27] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (zp true [14,21] [16] 1 0 (by decide)) u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1243,(R (R (zp true [14,28,35] [] 0 0 (by decide)) u79 79) u93 93),Z1243,Z1243⟩,⟨Z2176,(zp true [37,47,55] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,23,33] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [26,55] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u76 Z1456 76),(zp true [19,31,47] [] 0 0 (by decide)),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3274,(zp false [24,39,53] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨Z1003,(zp true [47,55] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1742,(zp true [21,38,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨Z2676,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z2676,Z2676⟩,(zb 23 1 (by decide))⟩,⟨⟨Z1125,(zp true [7,31,38] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z2003,(R (zp true [28,37,47] [] 0 0 (by decide)) u93 93),Z2003,Z2003⟩,⟨Z2850,(zp false [17,23,63] [] 0 0 (by decide)),Z2850,Z2850⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨(R Z272 u14 14),(R (zp true [14,47] [32] 0 1 (by decide)) u79 79),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1311 26),(R (R (zp true [14,35,41] [] 0 0 (by decide)) u79 79) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [41,55,59] [] 0 0 (by decide)) u106 106),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3079,(zp false [20,30,53] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨(R u16 Z786 16),(zp true [31,35] [16] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1543 u14 14) u62 62),(R (zp true [19,41,47] [] 0 0 (by decide)) u106 106),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨(R u126 Z3305 126),(zp false [27,30,63] [] 0 0 (by decide)),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z1023,(R (zp true [7,14,35] [] 0 0 (by decide)) u79 79),Z1023,Z1023⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [26,28,41] [] 0 0 (by decide)) u93 93) u106 106),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2756 u62 62),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩,(zb 29 0 (by decide))⟩,⟨⟨(R u87 Z1183 87),(zp true [7,37,59] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2053,(R (zp true [31,35,41] [] 0 0 (by decide)) u106 106),Z2053,Z2053⟩,⟨Z2871,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2871,Z2871⟩,(zb 55 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.2,(zb 62 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1214,(R (zp true [14,19,35] [] 0 0 (by decide)) u79 79),Z1214,Z1214⟩,⟨Z2077,(zp true [31,47,59] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2892,(zp false [17,53,57] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R u16 Z358 16),(zp true [21,26] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1392,(R (zp true [14,55,62] [] 0 0 (by decide)) u79 79),Z1392,Z1392⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,6,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk45.2.2.2.2.2.2,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z934 u66 66) u90 90),(R (zp true [35,41] [32] 0 1 (by decide)) u106 106),(R (R Z934 u66 66) u90 90),(R (R Z934 u66 66) u90 90)⟩,⟨Z1630,(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),Z1630,Z1630⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3375,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R Z1063 u23 23),(zp true [7,21,26] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1877,(R (zp true [26,38,41] [] 0 0 (by decide)) u106 106),Z1877,Z1877⟩,⟨Z2795,(zp false [17,18,20] [] 0 0 (by decide)),Z2795,Z2795⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨Z157,(zp true [7,38] [32] 0 1 (by decide)),Z157,Z157⟩,⟨(R u87 Z1230 87),(R (zp true [14,21,59] [] 0 0 (by decide)) u79 79),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2093,(R (zp true [35,41,62] [] 0 0 (by decide)) u106 106),Z2093,Z2093⟩,⟨(R u126 Z2983 126),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z385,(zp true [21,59] [16] 1 0 (by decide)),Z385,Z385⟩,⟨Z1420,(zp true [19,26,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3246,(zp false [24,27,57] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨Z991,(zp true [38,59] [16] 1 0 (by decide)),Z991,Z991⟩,⟨Z1660,(zp true [21,35,38] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨Z2654,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2654,Z2654⟩,⟨Z3498,(zp false [33,39,51] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z1105,(zp true [7,26,55] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1956,(R (zp true [28,31,47] [] 0 0 (by decide)) u93 93),Z1956,Z1956⟩,⟨(R u87 Z2832 87),(zp false [17,20,51] [] 0 0 (by decide)),(R u87 Z2832 87),(R u87 Z2832 87)⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨Z186,(R (R (zp true [14,28] [16] 1 0 (by decide)) u79 79) u93 93),Z186,Z186⟩,⟨Z1247,(R (R (zp true [14,28,59] [] 0 0 (by decide)) u79 79) u93 93),Z1247,Z1247⟩,⟨bk43.1.2.2.2.1.2,(zp true [37,55,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3047,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3047,Z3047⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(zp true [26,62] [16] 1 0 (by decide)),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R Z1461 u90 90),(zp true [19,35,37] [] 0 0 (by decide)),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,23,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3284,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3284,Z3284⟩⟩,⟨⟨Z1007,(zp true [47,62] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z1769,(R (zp true [21,41,47] [] 0 0 (by decide)) u106 106),Z1769,Z1769⟩,⟨Z2680,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),Z2680,Z2680⟩,(zb 25 0 (by decide))⟩,⟨⟨(R Z1143 u94 94),(zp true [7,31,59] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2020,(R (zp true [28,38,47] [] 0 0 (by decide)) u93 93),Z2020,Z2020⟩,⟨Z2856,(zp false [17,24,51] [] 0 0 (by decide)),Z2856,Z2856⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨Z315,(R (zp true [14,59] [32] 0 1 (by decide)) u79 79),Z315,Z315⟩,⟨(R u26 Z1318 26),(R (zp true [14,35,62] [] 0 0 (by decide)) u79 79),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨bk43.2.1.2.2.1.1,(zp true [47,55,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3087,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [31,37] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1576,(zp true [19,47,55] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3309,(zp false [27,39,51] [] 0 0 (by decide)),Z3309,Z3309⟩⟩,⟨⟨Z1027,(R (zp true [7,14,47] [] 0 0 (by decide)) u79 79),Z1027,Z1027⟩,⟨Z1837,(zp true [26,31,37] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u126 Z2762 126),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩,(zb 31 3 (by decide))⟩,⟨⟨(R u87 Z1187 87),(zp true [7,38,55] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2057,(zp true [31,35,62] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2876,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2876,Z2876⟩,(zb 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [7,14] [32] 0 1 (by decide)) u79 79),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1218,(R (zp true [14,19,55] [] 0 0 (by decide)) u79 79),Z1218,Z1218⟩,⟨Z2081,(zp true [31,59,62] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨bk113.2.2.2.1.2.2,(zp false [18,23,27] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z362 16),(zp true [21,31] [32] 0 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1399,(zp true [19,21,31] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,17,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z959 u23 23),(zp true [35,59] [32] 0 1 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1634,(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93),Z1634,Z1634⟩,⟨Z2626,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z2626,Z2626⟩,⟨Z3384,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3384,Z3384⟩⟩,⟨⟨(R Z1068 u23 23),(zp true [7,21,37] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1884,(R (zp true [26,41,55] [] 0 0 (by decide)) u106 106),Z1884,Z1884⟩,⟨(R Z2812 u23 23),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [7,47] [32] 0 1 (by decide)),Z164,Z164⟩,⟨(R u87 Z1234 87),(R (zp true [14,26,35] [] 0 0 (by decide)) u79 79),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2097,(zp true [35,55,59] [] 0 0 (by decide)),Z2097,Z2097⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u26 Z1428 26),(R (zp true [19,28,47] [] 0 0 (by decide)) u93 93),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk113.1.1.1.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R Z3262 u111 111),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z995,(R (zp true [41,55] [16] 1 0 (by decide)) u106 106),Z995,Z995⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [21,35,59] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2665,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z2665,Z2665⟩,⟨Z3506,(zp false [39,51,63] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z1109,(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),Z1109,Z1109⟩,⟨Z1965,(R (zp true [28,35,37] [] 0 0 (by decide)) u93 93),Z1965,Z1965⟩,⟨Z2841,(zp false [17,23,24] [] 0 0 (by decide)),Z2841,Z2841⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(R (zp true [14,35] [16] 1 0 (by decide)) u79 79),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u26 Z1258 26),(R (zp true [14,31,38] [] 0 0 (by decide)) u79 79),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨bk43.1.2.1.2.2.1,(zp true [38,47,55] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3067,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R (R (zp true [28,41] [32] 0 1 (by decide)) u93 93) u106 106),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R Z1487 u13 13),(zp true [19,35,59] [] 0 0 (by decide)),(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨Z2522,(zp false [3,24,57] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨(R u126 Z3294 126),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z1014,(zp true [55,62] [32] 0 1 (by decide)),Z1014,Z1014⟩,⟨(R (R Z1782 u66 66) u106 106),(zp true [21,47,55] [] 0 0 (by decide)),(R (R Z1782 u66 66) u106 106),(R (R Z1782 u66 66) u106 106)⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 26 0 (by decide))⟩,⟨⟨(R u87 Z1175 87),(R (zp true [7,35,41] [] 0 0 (by decide)) u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R (R Z2044 u101 101) u111 111),(R (zp true [28,47,55] [] 0 0 (by decide)) u93 93),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨Z2860,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2860,Z2860⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨(R Z324 u23 23),(zp true [19,21] [32] 0 1 (by decide)),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u26 (R Z1328 u10 10) 26),(R (zp true [14,37,59] [] 0 0 (by decide)) u79 79),(R u26 (R Z1328 u10 10) 26),(R u26 (R Z1328 u10 10) 26)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3092,(zp false [23,24,63] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [31,41] [16] 1 0 (by decide)) u106 106),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1584,(zp true [19,55,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.2.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3320,(zp false [27,57,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z1031,(zp true [7,19,21] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1856,(zp true [26,31,55] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2772,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2772,Z2772⟩,(zb 33 2 (by decide))⟩,⟨⟨(R u87 Z1191 87),(R (zp true [7,41,59] [] 0 0 (by decide)) u106 106),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2061,(zp true [31,37,55] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2880,(zp false [17,30,39] [] 0 0 (by decide)),Z2880,Z2880⟩,(zb 59 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
