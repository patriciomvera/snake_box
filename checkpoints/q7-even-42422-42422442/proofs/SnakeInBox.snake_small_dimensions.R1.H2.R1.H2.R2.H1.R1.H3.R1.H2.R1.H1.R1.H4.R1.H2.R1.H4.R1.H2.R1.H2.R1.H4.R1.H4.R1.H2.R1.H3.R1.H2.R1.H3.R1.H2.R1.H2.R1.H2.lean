import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s34465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 6936768483318561112078) (lf 57349)) (node (lf 33538393350157) (lf 1080958476085461008) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114897932) (lf 9150404810258172526636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 1080980466318442580) (lf 16846282987) (lf 16846282987))) (node (node (lf 9740205143287027277828) (lf 3473791) (lf 7010528450110397169700) (lf 9740205143287027277828)) (node (lf 32439284441139) (lf 1117024657037197328) (lf 32439284441139) (lf 32439284441139)) (node (lf 132505178595529) (lf 1144016568389681198) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 950352991003951142) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46730922074131) (lf 113260637044782) (lf 1098971775351849002) (lf 46730922074131)) (node (lf 105016045559987) (lf 954873077803057176) (lf 105016045559987) (lf 105016045559987)) (node (lf 761931) (lf 1117009263874179124) (lf 761931) (lf 761931)) (node (lf 136905641238745) (lf 6567806576947399835656) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11611185285) (lf 113262784675918) (lf 8560172059089269456956) (lf 11611185285)) (node (lf 117111747322053) (lf 1144014369366392862) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1080966172667281466) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 6494019602851450667020) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3375445) (lf 9002866869972572291086) (lf 1335435)) (node (lf 130304007577765) (lf 112155286732816) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 900814491796176940) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 1117024657305698416) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624500363) (lf 136352529055760) (lf 882795691481956388) (lf 13624500363)) (node (lf 31339638579221) (lf 139646432690200) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 1144027563506122798) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 1004400585250062384) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573011789929414664) (lf 10939531316) (lf 8707664940288851722288) (lf 10330573011789929414664)) (node (lf 9224218816401005428890) (lf 1080980466318344216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728667) (lf 837769594571014198) (lf 1728667) (lf 1728667)) (node (lf 1144052310303654074) (lf 8781451894593591590920) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 15637733541) (lf 10939760736) (lf 15637733541) (lf 15637733541)) (node (lf 13490512007) (lf 1144026463994478622) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 927851480844189768) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 8560081960708442816524) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 8560054943508725055508) (lf 10000343173)) (node (lf 34637904994343) (lf 102261024309264) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967695) (lf 9371900847131911159852) (lf 131405666967695) (lf 131405666967695)) (node (lf 110621361578709332567834670) (lf 950356287794053132) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 17043571204103) (lf 13087244312) (lf 9003074047650059616292) (lf 17043571204103)) (node (lf 64325524299797) (lf 6442827800) (lf 64325524299797) (lf 64325524299797)) (node (lf 974871) (lf 900819985864507444) (lf 974871) (lf 974871)) (node (lf 112434676543674628493180980) (lf 1062965523153518652) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12684845205) (lf 107214598537270) (lf 8707800048277673082928) (lf 12684845205)) (node (lf 1564735) (lf 819749693805658142) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 8855392018564662329398) (lf 778319) (lf 778319)) (node (lf 1148555359906676926) (lf 9002947931467330224136) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 25841543503883) (lf 139651063988348) (lf 25841543503883) (lf 25841543503883)) (node (lf 114912455614601) (lf 136347764326430) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 9372062992111659581512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 1098955282677432332) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 1062930883168108564) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 1144026463994478608) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 136347495333934) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 950352989795991572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44533509398543) (lf 13087244318) (lf 792726996664057898) (lf 44533509398543)) (node (lf 1107986125593821334) (lf 900819985864507416) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002143725928598) (lf 1117002666804314164) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130791) (lf 6493893499862860808200) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613777399822) (lf 927851485340483656) (lf 9003056040948131495986) (lf 10551960982613777399822)) (node (lf 139650796044470) (lf 8321875998) (lf 139650796044470) (lf 139650796044470)) (node (lf 1925349) (lf 9150485882748046737466) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 8707529812508821061644) (lf 3195139) (lf 3195139))) (node (node (lf 8633913990596238000266) (lf 3489906704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302231115) (lf 837764092583641132) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 1117004866096398412) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408183) (lf 6125057700878335901710) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 936826793187803150) (lf 155655)) (node (lf 59927477723173) (lf 3490037776) (lf 59927477723173) (lf 59927477723173)) (node (lf 112713566560397) (lf 7600896322462261133356) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 9150666041026793046100) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 3342721) (lf 6567833613938326896676) (lf 1006739467)) (node (lf 92484965266054652776169490) (lf 1144050653250650128) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131955422773452) (lf 109959484866606) (lf 131955422773452) (lf 131955422773452)) (node (lf 132507192074417) (lf 1004399485335765034) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182981059645083369476) (lf 131952334995502) (lf 8560136020396645777450) (lf 10182981059645083369476)) (node (lf 103916399583387) (lf 109959484866584) (lf 103916399583387) (lf 103916399583387)) (node (lf 614427) (lf 8322285620) (lf 614427) (lf 614427)) (node (lf 1121531563521933528) (lf 7231889363602151653384) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 56628540203047) (lf 113260637421646) (lf 8560226102284798001212) (lf 56628540203047)) (node (lf 125908377247941) (lf 1144016568389681182) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 9150666026733141884986) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 7010528436916257636364) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3359063) (lf 6272631656766815633428) (lf 1089541)) (node (lf 130303739076749) (lf 131948911951888) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 8855355984270085161004) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 1004384089891045384) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9887652990688889487364) (lf 139651063988240) (lf 1098968476816965668) (lf 9887652990688889487364)) (node (lf 64325524299827) (lf 900814488306286616) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470204565) (lf 1144030862041055278) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846348531) (lf 846773493344731184) (lf 16846348531) (lf 16846348531))) (node (node (lf 10330573028832560971784) (lf 136352529055796) (lf 1044931877552980016) (lf 10330573028832560971784)) (node (lf 68723570860085) (lf 131948912312344) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956932425629850) (lf 8855337975369133785142) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389500989) (lf 7231970428395444469768) (lf 8389500989) (lf 8389500989))) (node (node (lf 11879620745) (lf 1117024657037197379) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 1144027563506122782) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 9371873840927309676616) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 801717703244398604) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3260777) (lf 792714902036152340) (lf 11074117765)) (node (lf 61027123601455) (lf 1144016568389681168) (lf 61027123601455) (lf 61027123601455)) (node (lf 8191291231262545068174) (lf 1144008871808598060) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 1004406080392364044) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43433863667727) (lf 107213926793246) (lf 6936777503711955402790) (lf 43433863667727)) (node (lf 34638441930803) (lf 139646432821272) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777863) (lf 100063880069172) (lf 1777863) (lf 1777863)) (node (lf 1117027414004498644) (lf 1098994320172548156) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1810581) (lf 900827140340645946) (lf 1044932977064607794) (lf 1810581)) (node (lf 34638576082975) (lf 954857684640038942) (lf 34638576082975) (lf 34638576082975)) (node (lf 2089183) (lf 100063880413238) (lf 2089183) (lf 2089183)) (node (lf 8523849841) (lf 639588116658765836) (lf 8523849841) (lf 8523849841))) (node (node (lf 58827831861259) (lf 3489857552) (lf 58827831861259) (lf 58827831861259)) (node (lf 128107668906181) (lf 819749693805674540) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 927853681746493516) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326251) (lf 8560136003903971360780) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 8707709960891962720276) (lf 13355835527)) (node (lf 62125695688721) (lf 1117005965339246608) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418185) (lf 927841584031383598) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211049) (lf 950352990869733412) (lf 7584211049) (lf 7584211049))) (node (node (lf 44533509398537) (lf 94568939520044) (lf 7674638261661448142890) (lf 44533509398537)) (node (lf 66524279136281) (lf 1116992771199516696) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901717) (lf 954875276826345524) (lf 8120901717) (lf 8120901717)) (node (lf 17114783975) (lf 7674485120582419595272) (lf 17114783975) (lf 17114783975))) (node (node (lf 319523) (lf 1080973874818842696) (lf 1044938474622779448) (lf 319523)) (node (lf 12752224432) (lf 109955995041822) (lf 12752224432) (lf 12752224432)) (node (lf 1925351) (lf 8855355991966666555450) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 6567779557548658819084) (lf 3293443) (lf 3293443))) (node (node (lf 33538393350187) (lf 136347495153680) (lf 33538393350187) (lf 33538393350187)) (node (lf 15772278987) (lf 954857684640104492) (lf 15772278987) (lf 15772278987)) (node (lf 16712081641) (lf 954876379022393422) (lf 16712081641) (lf 16712081641)) (node (lf 3211577) (lf 7674584203072756809742) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 7231970431693979353102) (lf 1204357)) (node (lf 130304007577771) (lf 6442827792) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960662733) (lf 9150422824656682041388) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930637) (lf 9372062998708729348180) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 10939170832) (lf 7674638258362913259556) (lf 9597722763)) (node (lf 133603213631667) (lf 102258473943064) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 1080976068271767598) (lf 1745107) (lf 1745107)) (node (lf 132507057660081) (lf 1004406082405629994) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080579607) (lf 13087244334) (lf 8707718980185845383210) (lf 2080579607)) (node (lf 105015911211163) (lf 1080976068271767576) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810635) (lf 1144046255204073524) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 7010555456314998652936) (lf 8523849851) (lf 8523849851))) (node (node (lf 10847144912192639614982) (lf 116561319788628) (lf 8707908141265799938108) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 1117002666804314142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 9372062984415078187066) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 8781415867995595816972) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 6936714443421567451156) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 837769590141796368) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100948774286038799349235726) (lf 7822347323339725979692) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218401956012) (lf 1004406080123928584) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9887797121270329483268) (lf 102265520603160) (lf 8560136017098110894116) (lf 9887797121270329483268)) (node (lf 33538930286629) (lf 1080958476085461016) (lf 33538930286629) (lf 33538930286629)) (node (lf 9002984002601856041108) (lf 139646433230894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 950362887414054962) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 139651063988276) (lf 7231970450385677025328) (lf 1269899)) (node (lf 11658900734477227950124) (lf 1117024657037197336) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8389402717) (lf 8855355989767643299894) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 8781496930589865377800) (lf 2089087) (lf 2089087))) (node (node (lf 96768164659336) (lf 131949717749827) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259970569) (lf 1144030862041055262) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1080973869248675912) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 8707664920497642422284) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3195245) (lf 8560081965106489327636) (lf 13221798021)) (node (lf 61026049810471) (lf 109957605818384) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 1116987273910353964) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 1062972117002059788) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113259295359110) (lf 109964249595934) (lf 7231970444888118886438) (lf 113259295359110)) (node (lf 93696104730989123407757334) (lf 112155286732824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023635) (lf 1080966172666970164) (lf 2023635) (lf 2023635)) (node (lf 134706416615636) (lf 5460866824533992112136) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12684796045) (lf 1080966176089964602) (lf 8781496953679609561138) (lf 12684796045)) (node (lf 69823216672815) (lf 94566321848350) (lf 69823216672815) (lf 69823216672815)) (node (lf 876645) (lf 9372026953419035902006) (lf 876645) (lf 876645)) (node (lf 8523751521) (lf 6051198665889813790732) (lf 8523751521) (lf 8523751521))) (node (node (lf 90068884532266470469812234) (lf 113254932348944) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035209) (lf 927836086473179180) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803303) (lf 9371900864724097204300) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 8707718963693170966540) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3506553) (lf 8707908119275567382548) (lf 1122313)) (node (lf 11216124826914795126800) (lf 1080980466318344208) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418129) (lf 100063880069166) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210993) (lf 950357388916310052) (lf 7584210993) (lf 7584210993))) (node (node (lf 10035389090457605734408) (lf 1116999921515298860) (lf 7231925411090868355114) (lf 10035389090457605734408)) (node (lf 1405189058262908952) (lf 927843783054671896) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 6510288921) (lf 112158508154932) (lf 6510288921) (lf 6510288921)) (node (lf 2039929) (lf 6936642379230459625480) (lf 2039929) (lf 2039929))) (node (node (lf 1368227) (lf 1144024269602144328) (lf 1062957271447273528) (lf 1368227)) (node (lf 1630403) (lf 131948911951902) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 8855364999165921312826) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 7674584201973245181964) (lf 3547567) (lf 3547567))) (node (node (lf 24741897609229) (lf 94561490010128) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 94566321913900) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 113258019946574) (lf 1925227) (lf 1925227)) (node (lf 3195197) (lf 7674593210272011567118) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 8781496933888400261134) (lf 1204359)) (node (lf 130304812884139) (lf 139646432821264) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886822541) (lf 7822320301741961707564) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623630630956) (lf 1144046255204073568) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403045515) (lf 113262784528400) (lf 6936777502612443775012) (lf 10403045515)) (node (lf 1089973376418857106) (lf 6442696728) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 113256140750894) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 1044951123436044330) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12282159239) (lf 102265520603188) (lf 6936777509209513541680) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 1117005965339246616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056415) (lf 7379535399074901999670) (lf 2056415) (lf 2056415)) (node (lf 17114816747) (lf 7231925392399170682888) (lf 17114816747) (lf 17114816747))) (node (node (lf 127005875298439) (lf 131952334995552) (lf 9003074060844199149628) (lf 127005875298439)) (node (lf 5302198343) (lf 112156629106718) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 8855355999663247949896) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 6936768482219049484300) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 6567806583544469602324) (lf 2483200005)) (node (lf 26941189349415) (lf 1116992771199516688) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967755) (lf 954857685445673004) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 950349690724188172) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13758472325) (lf 13087014936) (lf 8707718976887310499876) (lf 13758472325)) (node (lf 64325255864357) (lf 3490037784) (lf 64325255864357) (lf 64325255864357)) (node (lf 729111) (lf 136347764326446) (lf 729111) (lf 729111)) (node (lf 68727597867061) (lf 950363987596787772) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269909) (lf 1080963977066709046) (lf 8781496952580097933360) (lf 1269909)) (node (lf 12685107373) (lf 1144050653250650136) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 8855364996966898057270) (lf 14832804045) (lf 14832804045)) (node (lf 140204578824383) (lf 8781532959386884407304) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 127555161342088) (lf 136352529088632) (lf 127555161342088) (lf 127555161342088)) (node (lf 99135754527527676485877768) (lf 139646433230878) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 9150666034429723279432) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 882782497342423052) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 6936777493816350752788) (lf 2617368583)) (node (lf 34637770711055) (lf 927853678659469328) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523155985) (lf 102258474123310) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144046262788374734) (lf 1004406080526581774) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 26939175854093) (lf 13087014942) (lf 8781496947082539794470) (lf 26939175854093)) (node (lf 135802505322663) (lf 136347495333912) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826967) (lf 918844280247222324) (lf 1826967) (lf 1826967)) (node (lf 8121147447) (lf 630578718380752904) (lf 8121147447) (lf 8121147447))) (node (node (lf 990895282450497676) (lf 102265521143866) (lf 8707746006181656166450) (lf 990895282450497676)) (node (lf 12819325111) (lf 102258474074142) (lf 12819325111) (lf 12819325111)) (node (lf 843843) (lf 7600959380553625829434) (lf 843843) (lf 843843)) (node (lf 8121098337) (lf 666609714423037964) (lf 8121098337) (lf 8121098337))) (node (node (lf 129205167022219) (lf 8321695760) (lf 129205167022219) (lf 129205167022219)) (node (lf 8560262138234951729288) (lf 1116987273641312300) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 1144026463994642508) (lf 15638257865) (lf 15638257865)) (node (lf 3195187) (lf 9003074034455920082956) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9739988966106397196292) (lf 3416479) (lf 6494019616045590200356) (lf 9739988966106397196292)) (node (lf 16174686381) (lf 131948912312336) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192721) (lf 102261024309294) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194609) (lf 950362886474530852) (lf 7584194609) (lf 7584194609))) (node (node (lf 12013707411) (lf 13086654510) (lf 846770192461004842) (lf 12013707411)) (node (lf 33539064487979) (lf 1116994970222805016) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 113258019799092) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 7674584199774221926408) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10773132750418740527108) (lf 1117004870861127756) (lf 8560145037491505184828) (lf 10773132750418740527108)) (node (lf 97926681115943860034904130) (lf 837769590141796382) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1597603) (lf 954865382027067450) (lf 1597603) (lf 1597603)) (node (lf 3293449) (lf 747674507715854348) (lf 3293449) (lf 3293449))) (node (node (lf 59926403964941) (lf 918828887084204048) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 7527091331768779194412) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 9372026966613175435342) (lf 16040960235) (lf 16040960235)) (node (lf 3162431) (lf 7674611224670521081870) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 6936777490517815869454) (lf 90117)) (node (lf 59927477755949) (lf 1116987273641295888) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306155323595) (lf 819749698503360556) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 1117009263874277460) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490004103) (lf 3506559) (lf 7674611236765148987428) (lf 13490004103)) (node (lf 30240126951443) (lf 131949717749776) (lf 30240126951443) (lf 30240126951443)) (node (lf 132505178579145) (lf 927851479636181038) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 950362886608748582) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801122323) (lf 113262784528430) (lf 7010609518202224869418) (lf 46732801122323)) (node (lf 103916399648939) (lf 109957605818392) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007709) (lf 116556554731572) (lf 1007709) (lf 1007709)) (node (lf 1121531563521933528) (lf 765686707202113544) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15369347237) (lf 1080977173353726030) (lf 8707746011679214305340) (lf 15369347237)) (node (lf 125907840344261) (lf 102261024309278) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1116994970223116346) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 6567806579146423091212) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3391829) (lf 8707800029585975410702) (lf 1597579)) (node (lf 130304007577741) (lf 113254932578320) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 9371846803936382615596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823949) (lf 9372063014101892137072) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 10939760656) (lf 936838887815708708) (lf 1155085)) (node (lf 64325255864371) (lf 94561490010136) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771141) (lf 116554675683374) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 122607358115888) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560988180) (lf 13087014964) (lf 9002812845468741419056) (lf 10330573028832560988180)) (node (lf 9224227823600260169882) (lf 1117009263874179096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 9371783759039157452854) (lf 2056395) (lf 2056395)) (node (lf 8389615725) (lf 846751500763332616) (lf 8389615725) (lf 8389615725))) (node (node (lf 11879637129) (lf 13087244384) (lf 11879637129) (lf 11879637129)) (node (lf 15503843527) (lf 113256140750878) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 8855365006862502707272) (lf 15369543845) (lf 15369543845)) (node (lf 3440927) (lf 8707655913298387664908) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 8707628896098669903892) (lf 11074084997)) (node (lf 26941189316623) (lf 1080966172666970128) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532717199) (lf 1080958476085887020) (lf 131405532717199) (lf 131405532717199)) (node (lf 110620845065368920025317422) (lf 1004399483322499084) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 25840603766799) (lf 139648916504600) (lf 765703199876530214) (lf 25840603766799)) (node (lf 64324987297813) (lf 131948911902744) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038938879508502) (lf 918834384642424884) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434676557187076642734132) (lf 1062972120223285308) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12684845197) (lf 1144014371850010678) (lf 9003056039848619868208) (lf 12684845197)) (node (lf 34638576148527) (lf 900814488306286622) (lf 34638576148527) (lf 34638576148527)) (node (lf 1040479) (lf 954863184882860086) (lf 1040479) (lf 1040479)) (node (lf 1148553160883421374) (lf 6051171644292049518604) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 58827026571307) (lf 2013462544) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311039013061) (lf 1144050653250650142) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 1144024264971616328) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 7010609501709550452748) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 1098959680723943444) (lf 13355786375)) (node (lf 1450033) (lf 954876376337989648) (lf 1450033) (lf 1450033)) (node (lf 53331750412305) (lf 8321925166) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211053) (lf 950362885400789012) (lf 7584211053) (lf 7584211053))) (node (node (lf 26939175837705) (lf 139648916504606) (lf 6936768498711723900970) (lf 26939175837705)) (node (lf 1107989974220062870) (lf 927841584031383576) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 109959484866612) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 639585917635510280) (lf 16712130743) (lf 16712130743))) (node (node (lf 10551960982613777367054) (lf 927851487487967304) (lf 9003074055346641010738) (lf 10551960982613777367054)) (node (lf 1564861) (lf 139646432821278) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 900822188377571386) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 9002677717688710758412) (lf 3219847) (lf 3219847))) (node (node (lf 1053944578863022218) (lf 116553869934608) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893214411) (lf 900814488306352172) (lf 13893214411) (lf 13893214411)) (node (lf 16712016101) (lf 9372062994310682837068) (lf 16712016101) (lf 16712016101)) (node (lf 3424567) (lf 6272631653468280750094) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 1062927584633225230) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 100059182383120) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 7822257251347178405932) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 1080980467123880020) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 13086425104) (lf 792723698129174564) (lf 2885787659)) (node (lf 92487031319406406334308386) (lf 139646433460240) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131955422773448) (lf 1144024264971190318) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507191877809) (lf 950357389318963242) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408787) (lf 131954482479150) (lf 8707709972986590625834) (lf 14295408787)) (node (lf 105015911276715) (lf 1144024264971190296) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 139646433230900) (lf 1007643) (lf 1007643)) (node (lf 136905708339416) (lf 7674611221371986198536) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10846928735012479320070) (lf 113262784905294) (lf 8707800054874742849596) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 918844280247222302) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 1080966173472718906) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 7231889365801174908940) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3424599) (lf 6493992585651732906004) (lf 872488965)) (node (lf 130304812884109) (lf 136347495333904) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523139655) (lf 9150503889449974857772) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080994218402152652) (lf 950352988990685192) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9887797105876965343236) (lf 94568939094040) (lf 7010609514903689986084) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 927836086473162776) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 131948912312366) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 1004406082808283184) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 10939760692) (lf 1062946276330897456) (lf 1269787)) (node (lf 68723570860077) (lf 136347495694360) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 900819989354315830) (lf 1810525) (lf 1810525)) (node (lf 8389369917) (lf 7674692286165279014920) (lf 8389369917) (lf 8389369917))) (node (node (lf 15637815461) (lf 1117024662070427760) (lf 15637815461) (lf 15637815461)) (node (lf 57729259987013) (lf 116554675683358) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 9150539933640156676168) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 6936777489418304241676) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 6936768486617095995412) (lf 13221601413)) (node (lf 61026184060943) (lf 918844280247222288) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125297806) (lf 9150666019036560490540) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 950363984375562252) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81605370723237347941498886) (lf 10939170846) (lf 846767993437749286) (lf 81605370723237347941498886)) (node (lf 31339772796967) (lf 100059182432280) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023641) (lf 900822184887795764) (lf 2023641) (lf 2023641)) (node (lf 136355885498596) (lf 1099000917242314812) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1548429) (lf 918841538850160698) (lf 1062947375842525234) (lf 1548429)) (node (lf 69823216705583) (lf 94564442800158) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321745) (lf 1144014369366736950) (lf 6510321745) (lf 6510321745)) (node (lf 8523849825) (lf 6936615359831718608908) (lf 8523849825) (lf 8523849825))) (node (node (lf 90067113590792198824411146) (lf 102258473893904) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595131529) (lf 837764092583591980) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004680) (lf 954875277631717452) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457327) (lf 8707709956493916209164) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 8781496937186935144468) (lf 11208417415)) (node (lf 62125695672337) (lf 113258019799056) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388905489) (lf 954863182198259758) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913489) (lf 1004396186398179364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10035389073414974177288) (lf 107213927219244) (lf 8707655929791062081578) (lf 10035389073414974177288)) (node (lf 66524279119897) (lf 100063880069144) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973385241) (lf 112156629106740) (lf 5973385241) (lf 5973385241)) (node (lf 17114783927) (lf 6272559592575707807752) (lf 17114783927) (lf 17114783927))) (node (node (lf 352291) (lf 109962102538312) (lf 1062952873400696888) (lf 352291)) (node (lf 565315) (lf 113254932578334) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 9150503897146556252218) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 738667308461096972) (lf 3318163) (lf 3318163))) (node (node (lf 26941055131661) (lf 8321744912) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 94564442865708) (lf 13893197963) (lf 13893197963)) (node (lf 16175145161) (lf 9371900865823608832078) (lf 16175145161) (lf 16175145161)) (node (lf 3277113) (lf 8707601871202370748430) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 7674692289463813898254) (lf 1335429)) (node (lf 103915460059301) (lf 131948911902736) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 837764097012875308) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727060930605) (lf 1144030862041382996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 102265520603152) (lf 8707655926492527198244) (lf 10403029131)) (node (lf 837769598262853778) (lf 109955994861592) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728707) (lf 112158508154926) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 950363986388828202) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3691192343) (lf 139648916504622) (lf 8707800044979138199594) (lf 3691192343)) (node (lf 138001528610987) (lf 112158508154904) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056413) (lf 136347764326452) (lf 2056413) (lf 2056413)) (node (lf 8389615675) (lf 7674638242969750470664) (lf 8389615675) (lf 8389615675))) (node (node (lf 88859811120685952352403462) (lf 1144030864524427348) (lf 8781695117560772362300) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 109959484866590) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1144016568390221882) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 9002776796880513089548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 8707601874500905631764) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 954863182198259728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465358) (lf 927836087681400876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 950373879711924232) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11610988683) (lf 107214866432024) (lf 8707709969688055742500) (lf 11610988683)) (node (lf 33538930286613) (lf 1116987273641295896) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002017000365523092) (lf 1117024657037197358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306159669) (lf 1062972119552196658) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1532059) (lf 954870335600754742) (lf 7674692308155511570480) (lf 1532059)) (node (lf 1423205656064114740) (lf 131949717749784) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 6241820749) (lf 918834387863830582) (lf 6241820749) (lf 6241820749)) (node (lf 8523800687) (lf 9002857859474782650376) (lf 8523800687) (lf 8523800687))) (node (node (lf 127555161342116) (lf 131954482577520) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729796874249) (lf 131948912312350) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1117002666804510792) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 9002812825677532119052) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3244397) (lf 8707655917696434176020) (lf 1105927)) (node (lf 34637770743823) (lf 1080973869248479248) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523156041) (lf 9372062976718496792620) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017742) (lf 950352989393338382) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13825597578) (lf 113262784528414) (lf 7674692302657953431590) (lf 13825597578)) (node (lf 105015642841255) (lf 116553870114840) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 1116994970222805044) (lf 1728663) (lf 1728663)) (node (lf 136355885383892) (lf 6272523563778688778248) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 14832279693) (lf 1080971125435793466) (lf 9002857882564526833714) (lf 14832279693)) (node (lf 69823216672799) (lf 1144008871808172062) (lf 69823216672799) (lf 69823216672799)) (node (lf 942181) (lf 1116992771468492854) (lf 942181) (lf 942181)) (node (lf 8389599345) (lf 6272559594774731063308) (lf 8389599345) (lf 8389599345))) (node (node (lf 90068884532267569981440010) (lf 116553869885456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443769540) (lf 954857684640055340) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145191) (lf 1080976068271931468) (lf 16175145191) (lf 16175145191)) (node (lf 3260721) (lf 8707800028486463782924) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13745036271623) (lf 3187075) (lf 9003074038853966594068) (lf 13745036271623)) (node (lf 1369155862660497424) (lf 1117009263874179088) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 62128917192777) (lf 1144014369366392878) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194665) (lf 1004400584444756004) (lf 7584194665) (lf 7584194665))) (node (node (lf 1204243) (lf 94568939749420) (lf 8560090984400371990570) (lf 1204243)) (node (lf 1531963) (lf 954865381221548056) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 1144026463994478644) (lf 8120901705) (lf 8120901705)) (node (lf 8121147449) (lf 7674512142180183867400) (lf 8121147449) (lf 8121147449))) (node (node (lf 1400995) (lf 954875282128011340) (lf 1062977062656868408) (lf 1400995)) (node (lf 1663171) (lf 136347495333918) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 9150512904345811009594) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 8560027917512914272268) (lf 3178761) (lf 3178761))) (node (node (lf 59926403964965) (lf 819749693805658128) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 1144008871808237612) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1144027563506270286) (lf 7449976939) (lf 7449976939)) (node (lf 3244349) (lf 8707610878401625505806) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 9002857862773317533710) (lf 1335431)) (node (lf 130303739125901) (lf 100059182432272) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 900814489917128748) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016382146554406048989228) (lf 136347764326496) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 10939531280) (lf 8707664933691781955620) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 131948911771672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 1080977167783411758) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367650955440) (lf 1062965521945559082) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 100065692762246) (lf 112161125400628) (lf 7231925414389403238448) (lf 100065692762246)) (node (lf 9224227824150620029098) (lf 113258019799064) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826971) (lf 837769592691966006) (lf 1826971) (lf 1826971)) (node (lf 17114816699) (lf 7674647250169005228040) (lf 17114816699) (lf 17114816699))) (node (node (lf 1035927981061849222) (lf 131948912312387) (lf 9003083068043453907004) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 1080976068271767582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 9150503904843137646664) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 7010555458514021908492) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 765693304271880212) (lf 4630683653)) (node (lf 34637904994347) (lf 100063880069136) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858300559) (lf 8855392013067104190508) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856700463) (lf 1004392886252634124) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13758734477) (lf 131954482479128) (lf 8707800041680603316260) (lf 13758734477)) (node (lf 64325255864341) (lf 100059182383128) (lf 64325255864341) (lf 64325255864341)) (node (lf 680007) (lf 1144050653250650158) (lf 680007) (lf 680007)) (node (lf 66528305913909) (lf 950373883201585212) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269901) (lf 1080971125167358006) (lf 9002857881465015205936) (lf 1269901)) (node (lf 1548475) (lf 139646433460248) (lf 1548475) (lf 1548475)) (node (lf 1810645) (lf 927841587118587958) (lf 1810645) (lf 1810645)) (node (lf 140204310388927) (lf 8560226073697495678984) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 127555161325704) (lf 1144050655733727352) (lf 127555161325704) (lf 127555161325704)) (node (lf 99135754527527676485861384) (lf 1117024657037197342) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 1080973870054113352) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 936825693676175372) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 8707664924895688933396) (lf 2617434119)) (node (lf 61027123585063) (lf 112156629106704) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750412361) (lf 113254932578350) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788341966) (lf 1071979316391034894) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44531361898509) (lf 131954482479134) (lf 9002857875967457067046) (lf 44531361898509)) (node (lf 855784546461073558) (lf 8321925144) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023623) (lf 927851479636181044) (lf 2023623) (lf 2023623)) (node (lf 8523800631) (lf 6936606350433440595976) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636696870935) (lf 107214866972730) (lf 8560226096787239862322) (lf 34636696870935)) (node (lf 17114325179) (lf 6442827806) (lf 17114325179) (lf 17114325179)) (node (lf 942187) (lf 7822320309438543102010) (lf 942187) (lf 942187)) (node (lf 1729451534465302640) (lf 6936642381429482881036) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 837764100167843978) (lf 139646432641040) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443769480) (lf 94566321864748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803301) (lf 9150666036628746534988) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227955) (lf 666610813934665742) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 6567806592340562624548) (lf 9740205138888510980100)) (node (lf 16174686381) (lf 136347495694352) (lf 16174686381) (lf 16174686381)) (node (lf 101553901283135817486237712) (lf 1080966172666970158) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584161873) (lf 1004406082002976804) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013756563) (lf 102265520603182) (lf 882798990016839722) (lf 12013756563)) (node (lf 34638576115755) (lf 102262903357464) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 1144027563506122804) (lf 16711885013) (lf 16711885013)) (node (lf 8121032761) (lf 6936723444023752441864) (lf 8121032761) (lf 8121032761))) (node (node (lf 10773348927599370608674) (lf 112161125793868) (lf 8707718990081450033212) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 100062001020958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 8855392020763685584954) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 6936723446222775697420) (lf 3326217) (lf 3326217))) (node (node (lf 33538393350181) (lf 927836086473162768) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928551661581) (lf 7822239236948668891180) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 1117005965608026190) (lf 16846266603) (lf 16846266603)) (node (lf 3211583) (lf 8707628892800135020558) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 8560090969007209201678) (lf 548869)) (node (lf 59926672416781) (lf 94566321848336) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 9371765739143089799212) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 116556554829908) (lf 16040943787) (lf 16040943787))) (node (node (lf 109960357789828) (lf 3539327) (lf 8707628904894762926116) (lf 109960357789828)) (node (lf 63225610018867) (lf 1144046255204073488) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912791199944) (lf 109957605818414) (lf 114912791199944) (lf 114912791199944)) (node (lf 132507192107185) (lf 1004406082137194534) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801155093) (lf 10939531310) (lf 7231970447087142141994) (lf 46732801155093)) (node (lf 103916399648923) (lf 1080973869248479256) (lf 103916399648923) (lf 103916399648923)) (node (lf 761883) (lf 131948912312372) (lf 761883) (lf 761883)) (node (lf 136905708437736) (lf 6936741458422261956616) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1026915284114751620) (lf 1117005968225271886) (lf 8781532987974186729532) (lf 1026915284114751620)) (node (lf 125908377215173) (lf 1116994970222805022) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 102262903668794) (lf 7047258149) (lf 7047258149)) (node (lf 3162383) (lf 765688906225369100) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3490133) (lf 8781587005880947834894) (lf 1597587)) (node (lf 103915460010125) (lf 116553870114832) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 7600977387255553949740) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 1144046255204171888) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42332338626571) (lf 13087244304) (lf 1044925280483213348) (lf 42332338626571)) (node (lf 33538661834789) (lf 819749693805658136) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771093) (lf 1080980466318344238) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 846773492539424816) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252196339615170568) (lf 131954482479156) (lf 846773490995888176) (lf 84628054252196339615170568)) (node (lf 1548349) (lf 116556554731544) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 7600959378354602573878) (lf 1663131) (lf 1663131)) (node (lf 8389566573) (lf 936823494652919816) (lf 8389566573) (lf 8389566573))) (node (node (lf 15637815463) (lf 139648916504672) (lf 15637815463) (lf 15637815463)) (node (lf 13893165191) (lf 1117005965339246622) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 9150512912042392404040) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 8781442889593360089100) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 9002776801278559600660) (lf 13221568645)) (node (lf 61026184060967) (lf 1116994970222805008) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532684431) (lf 1116987273641721900) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 122604942196748) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 43432789811215) (lf 139651063988248) (lf 6936741474914936373286) (lf 43432789811215)) (node (lf 93091568025198314593337364) (lf 136347495284760) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777875) (lf 100062001020980) (lf 1777875) (lf 1777875)) (node (lf 136905641320661) (lf 1071972722408276028) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1220749) (lf 1144021519950659638) (lf 9003074054247129382960) (lf 1220749)) (node (lf 34638576148511) (lf 918828887084204062) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 1080963973644025910) (lf 778271) (lf 778271)) (node (lf 9408965512754617893054) (lf 6124958620587021942796) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 32438747488267) (lf 94560952975376) (lf 32438747488267) (lf 32438747488267)) (node (lf 128107132035269) (lf 139646433460254) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 927853679867445324) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195179) (lf 7231970430594467725324) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134610055) (lf 3228021) (lf 7231970434992514236436) (lf 10134610055)) (node (lf 26941189365777) (lf 113256140750864) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434513) (lf 139646432870446) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946257) (lf 1004410478975811604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361882121) (lf 139651063988254) (lf 7010555475006696325162) (lf 44531361882121)) (node (lf 31339772813337) (lf 100062001020952) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288981) (lf 1144024264971190324) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 6936615357632695353352) (lf 17114783987) (lf 17114783987))) (node (node (lf 86441664369572064459407374) (lf 109964249792584) (lf 882808885621522488) (lf 86441664369572064459407374)) (node (lf 1564849) (lf 100059182432286) (lf 1564849) (lf 1564849)) (node (lf 1876163) (lf 9371846811632964010042) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 6272631652368769122316) (lf 3252619) (lf 3252619))) (node (node (lf 1417261) (lf 6442696720) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 918828887084269612) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 1144026463994871884) (lf 15638241481) (lf 15638241481)) (node (lf 3506487) (lf 6493992582353198022670) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1098956382189060110) (lf 1106053)) (node (lf 59927477723149) (lf 102258474074128) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323589) (lf 837764095133827116) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 9372026969911710318676) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 13086474256) (lf 6936768495413189017636) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 94560953024536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131955422757064) (lf 954875276826345518) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057856721) (lf 116009885696042) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295408773) (lf 136352529055790) (lf 8781496949281563050026) (lf 14295408773)) (node (lf 105015911276699) (lf 954875276826345496) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608356753915930) (lf 1117024657037197364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905574121688) (lf 6567833598545164107784) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10847144912193109418018) (lf 1144027568137027662) (lf 8781587031169715273788) (lf 10847144912193109418018)) (node (lf 8412670172896167502018) (lf 109957605818398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 9372026955618059157562) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 7674611223571009454092) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 6567779561946705330196) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 8321925136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028331806735) (lf 918828890305691692) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152620) (lf 1004400582565707784) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 81000834017446539126980612) (lf 107213926793240) (lf 7231970443788607258660) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 954857684640038936) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 136347495694382) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315699) (lf 1062965522348212272) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959676955) (lf 13087244340) (lf 1098975073886732336) (lf 3959676955)) (node (lf 68723570810925) (lf 8322285592) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321749) (lf 7822338321638029361206) (lf 6510321749) (lf 6510321749)) (node (lf 68727329366077) (lf 8560136001704948105224) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15637717129) (lf 131949717749795) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874309) (lf 1117009263874179102) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 954873080487510088) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 7231925394598193938444) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 7010555462912068419604) (lf 11074183301)) (node (lf 34637770743847) (lf 927851479636181008) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125265038) (lf 1080958476891324460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 1004407179904008204) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9597698182) (lf 13086654494) (lf 1062940778772758566) (lf 9597698182)) (node (lf 34638441930791) (lf 102258474123288) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777815) (lf 918836583665713204) (lf 1777815) (lf 1777815)) (node (lf 136355885498580) (lf 1062972120357503038) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1810573) (lf 927848738104918074) (lf 1098976173398360114) (lf 1810573)) (node (lf 69823216705567) (lf 1080958476085461022) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 9150666024534118629430) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523817073) (lf 8707502790911056789516) (lf 8523817073) (lf 8523817073))) (node (node (lf 90068884532267570048622626) (lf 109955994812432) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107668971721) (lf 900814488306303020) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282196226605860044872) (lf 9150539935839179931724) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178801) (lf 8781496932788888633356) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 9002857866071852417044) (lf 13356032135)) (node (lf 1369121227842879504) (lf 1144027563506122768) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 62128917192781) (lf 100062001020974) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 950356289404665892) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10035389090457605750796) (lf 1080971124496269356) (lf 9002803834970951778346) (lf 10035389090457605750796)) (node (lf 1405154423445291032) (lf 1144014369366392856) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510288969) (lf 1080976068271767604) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 6493920521460625080328) (lf 16577781943) (lf 16577781943))) (node (node (lf 417827) (lf 109964250021960) (lf 1071960072789655608) (lf 417827)) (node (lf 581699) (lf 116553870114846) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 918836586887086138) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 6936714439023520940044) (lf 3326211) (lf 3326211))) (node (node (lf 59926672416811) (lf 139646432690192) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 1080958476085526572) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016073) (lf 1080977167783559246) (lf 16712016073) (lf 16712016073)) (node (lf 3391803) (lf 6272640660667535507470) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 8560136005003482988558) (lf 1597573)) (node (lf 95119232770189) (lf 136347495284752) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 9371783753541599313964) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 1117024657037197408) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476770955) (lf 107214866432016) (lf 9002803831672416895012) (lf 11476770955)) (node (lf 1089973376620322978) (lf 112155286552600) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990867) (lf 1144026463994478638) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587504) (lf 950367284923760682) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3691241495) (lf 139651063988270) (lf 9003074050948594499626) (lf 3691241495)) (node (lf 102816351084699) (lf 1144026463994478616) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810587) (lf 1144050653250650164) (lf 1810587) (lf 1810587)) (node (lf 8523833403) (lf 8707655911099364409352) (lf 8523833403) (lf 8523833403))) (node (node (lf 12282290311) (lf 1144030866671910996) (lf 9003056046445689634876) (lf 12282290311)) (node (lf 8412670172895966150788) (lf 1144024264971190302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 7600977402648716738632) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 6567833600744187363340) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 9002749779680795328532) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 100062001020944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929432590) (lf 9150512896649229615148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994217999302828) (lf 1004417075240370184) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13758472331) (lf 113262784528408) (lf 8781496945983028166692) (lf 13758472331)) (node (lf 64325524332597) (lf 94566321848344) (lf 64325524332597) (lf 64325524332597)) (node (lf 729159) (lf 131949717749806) (lf 729159) (lf 729159)) (node (lf 68727329415221) (lf 116011093688376) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12550627475) (lf 100066497658934) (lf 8560136023695180660784) (lf 12550627475)) (node (lf 1423205656064114732) (lf 1144046255204073496) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 8389369941) (lf 9371864823832450269238) (lf 8389369941) (lf 8389369941)) (node (lf 8523735103) (lf 7674701293364533772296) (lf 8523735103) (lf 8523735103))) (node (node (lf 1044931881714614408) (lf 1144046259834699888) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 99135754527527676485877828) (lf 136347495694366) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 109959485063240) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 846753699786588172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3260781) (lf 9002803822876323872788) (lf 1006706695)) (node (lf 61027123585067) (lf 109959484866576) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750412365) (lf 1144008871808827436) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374758) (lf 78070896066574) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13825597574) (lf 116561319460894) (lf 8560136018197622521894) (lf 13825597574)) (node (lf 135801968418983) (lf 6442876952) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827015) (lf 102262903357492) (lf 1827015) (lf 1827015)) (node (lf 2023543) (lf 6493884492663606050824) (lf 2023543) (lf 2023543))) (node (node (lf 14832607381) (lf 1116994973108994106) (lf 7674728338052042227762) (lf 14832607381)) (node (lf 69823216607263) (lf 3490037790) (lf 69823216607263) (lf 69823216607263)) (node (lf 876647) (lf 9372062982216054931510) (lf 876647) (lf 876647)) (node (lf 8389599329) (lf 6493920523659648335884) (lf 8389599329) (lf 8389599329))) (node (node (lf 102815948431499) (lf 6442647568) (lf 102815948431499) (lf 102815948431499)) (node (lf 7969930299079227113608) (lf 94564442816556) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915977) (lf 1117004865827766348) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309873) (lf 8707908114877520871436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13745036271621) (lf 3219847) (lf 6272640672762163413028) (lf 13745036271621)) (node (lf 1369155862660481040) (lf 116556554731536) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 53331750363153) (lf 900822184887795758) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695729) (lf 116009483042852) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3422724115) (lf 107213927448620) (lf 8707664936990316838954) (lf 3422724115)) (node (lf 34638710399027) (lf 102261024309272) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973286937) (lf 113256140750900) (lf 5973286937) (lf 5973286937)) (node (lf 8121131113) (lf 8707529810309797806088) (lf 8121131113) (lf 8121131113))) (node (node (lf 1466531) (lf 954875284275494988) (lf 1099008059235991608) (lf 1466531)) (node (lf 1613893) (lf 8321925150) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 927843786141843514) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 8707601870102859120652) (lf 3211529) (lf 3211529))) (node (node (lf 33538124898317) (lf 837764092583575568) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388872717) (lf 6863008545114027376684) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 9150666037728258162766) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 6494019603950962294798) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 7674701296663068655630) (lf 1597575)) (node (lf 103915728511141) (lf 102258474123280) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 8855337969871575646252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 1144050653250650208) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 13087014928) (lf 9002812838871671652388) (lf 13624270987)) (node (lf 33538930286643) (lf 136347495153688) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400632900) (lf 1117005965339246638) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 1071972721200316458) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 31337759285257) (lf 112163272884276) (lf 7674647272159237783600) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 1144027563506122776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728715) (lf 8855274924974350483510) (lf 1728715) (lf 1728715)) (node (lf 16846315707) (lf 8560090965708674318344) (lf 16846315707) (lf 16846315707))) (node (node (lf 11879637157) (lf 131954482479200) (lf 11879637157) (lf 11879637157)) (node (lf 13893181639) (lf 1117004865827602462) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 918844283468480584) (lf 15906676901) (lf 15906676901)) (node (lf 3522841) (lf 7231916387398939181068) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 6936741465019331723284) (lf 4630814725)) (node (lf 26941189349391) (lf 1144014369366392848) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967751) (lf 9150539918246993887276) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438094895) (lf 950352989259120652) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 918828891447050372) (lf 136352529055768) (lf 8707908128071660404772) (lf 918828891447050372)) (node (lf 33538661720085) (lf 102258474074136) (lf 33538661720085) (lf 33538661720085)) (node (lf 974919) (lf 139646433460270) (lf 974919) (lf 974919)) (node (lf 68727329169461) (lf 1004417078730031164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1548443) (lf 1116999922186387510) (lf 8707718983484380266544) (lf 1548443)) (node (lf 12685107373) (lf 94561087356958) (lf 12685107373) (lf 12685107373)) (node (lf 1810637) (lf 9371873831031705026614) (lf 1810637) (lf 1810637)) (node (lf 1148555360443678942) (lf 8707800026287440527368) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1400875) (lf 1144050657881211000) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 131949717749790) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 9372026963314640552008) (lf 16577781927) (lf 16577781927)) (node (lf 3260711) (lf 1044912086343680012) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9597689991) (lf 3342703) (lf 9002812830075578630164) (lf 9597689991)) (node (lf 61026049777679) (lf 1080976068271767568) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434569) (lf 6442876974) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144045712696983758) (lf 950349691261059092) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175854089) (lf 136352529055774) (lf 8781713119864653971494) (lf 26939175854089)) (node (lf 1107989974220161190) (lf 139646432870424) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1630359) (lf 109957605818420) (lf 1630359) (lf 1630359)) (node (lf 16712130803) (lf 7674476113383164837896) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960965571011592206) (lf 1144016570873266234) (lf 8707800049377184710706) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 131948911902750) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 900822186498523194) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1729450434685173856) (lf 7231790286609372577804) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 1053944578930204834) (lf 94560953024528) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443753096) (lf 1144008871808188460) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388489) (lf 1080976069077368908) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506485) (lf 6936642382528994508814) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 765702100364902436) (lf 9740205143286557491204)) (node (lf 1974449) (lf 8322285584) (lf 1974449) (lf 1974449)) (node (lf 114912858317001) (lf 1116994970222805038) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584161841) (lf 1062965521542905892) (lf 7584161841) (lf 7584161841))) (node (node (lf 7748434236364146507923) (lf 107214866432046) (lf 1044928579018096682) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1144016568389681176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 116554675683380) (lf 16711885001) (lf 16711885001)) (node (lf 113643491687329514818043960) (lf 7674593206973476683784) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10773348923200854310916) (lf 112163273277516) (lf 8781505966376422457404) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 1080963973643681822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 954865383906115642) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 8707610877302113878028) (lf 3178765) (lf 3178765))) (node (node (lf 26941055082509) (lf 954857684640038928) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 819749696624312364) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 9372062995410194464846) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 6567833601843698991118) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 846754799298215950) (lf 90119)) (node (lf 33538124849165) (lf 1144008871808172048) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871749) (lf 7379535393577343860780) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 1144030862041153620) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3211649) (lf 9002776810074652622884) (lf 1138699)) (node (lf 63225878470707) (lf 136347764326416) (lf 63225878470707) (lf 63225878470707)) (node (lf 1080978823360118984) (lf 1080973869248479278) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192074449) (lf 950356289807319082) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182836929063844724740) (lf 13087014958) (lf 7674692304856976687146) (lf 10182836929063844724740)) (node (lf 138001394393267) (lf 1117002666804314136) (lf 138001394393267) (lf 138001394393267)) (node (lf 680011) (lf 136347495694388) (lf 680011) (lf 680011)) (node (lf 136905708437720) (lf 7010528434717234380808) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1368103) (lf 1117005970372755534) (lf 9002893916859104002108) (lf 1368103)) (node (lf 117111478853765) (lf 102262903357470) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1144016568389992506) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 6936741460621285212172) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 8781713106670514438158) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 6442876944) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 918828888426643500) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 1144050653250683000) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217707533) (lf 139648916504592) (lf 1062939679261130788) (lf 42334217707533)) (node (lf 33538661834773) (lf 837764092583575576) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206549) (lf 116556554731566) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 950362887279837232) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988168) (lf 136350381572148) (lf 855780690384846896) (lf 10330573028832560988168)) (node (lf 33539064504365) (lf 1144030862041055256) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056347) (lf 900819987475267638) (lf 2056347) (lf 2056347)) (node (lf 8389566525) (lf 1062924286098341896) (lf 8389566525) (lf 8389566525))) (node (node (lf 15637733513) (lf 139651063988320) (lf 15637733513) (lf 15637733513)) (node (lf 8486430125394151096454) (lf 113258019799070) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 927851482723237960) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 9002803818478277361676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 6567833605142233874452) (lf 10000375941)) (node (lf 34637904994319) (lf 102262903357456) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297862) (lf 94566322274348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 950362884863918092) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 43433863553039) (lf 94568939094046) (lf 6936768496512700645414) (lf 43433863553039)) (node (lf 1499191) (lf 8321875992) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 1080963973643681844) (lf 1827033) (lf 1827033)) (node (lf 136905641205973) (lf 1071979319478042684) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1548437) (lf 900822190994817082) (lf 846774590507515954) (lf 1548437)) (node (lf 69823216705591) (lf 927836086473162782) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827023) (lf 1116992771199860790) (lf 1827023) (lf 1827023)) (node (lf 8523849849) (lf 6272532573176966791180) (lf 8523849849) (lf 8523849849))) (node (node (lf 58827831894059) (lf 3087204368) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455598217) (lf 94561490026540) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044900) (lf 8855365009061525962828) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 7674692288364302270476) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 7674692292762348781588) (lf 11208351879)) (node (lf 62125695688749) (lf 1080977167783411728) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395977) (lf 837769590141796398) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 1044957719029415956) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44533509398541) (lf 918828892922937388) (lf 7231916403891613597738) (lf 44533509398541)) (node (lf 66524279136309) (lf 1080963973643681816) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973385289) (lf 927853678659469364) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 7010402333927667777544) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 1080973872671359048) (lf 936852081955274808) (lf 303139)) (node (lf 1548465) (lf 102258474123294) (lf 1548465) (lf 1548465)) (node (lf 1876131) (lf 7822338323837052616762) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 6493992581253686394892) (lf 3285391) (lf 3285391))) (node (node (lf 26941055131685) (lf 131948911771664) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 927836086473228332) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 9150539936938691559502) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178809) (lf 6936714440123032567822) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 7010609502809062080526) (lf 1138821)) (node (lf 97318390292621) (lf 116553870065680) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 8855274919476792344620) (lf 114912724033677) (lf 114912724033677)) (node (lf 59930564993069) (lf 1117009264142909524) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 2885902347) (lf 13086605328) (lf 7010555471708161441828) (lf 2885902347)) (node (lf 92487031319405306755432466) (lf 3489906712) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 696403) (lf 112156629106734) (lf 696403) (lf 696403)) (node (lf 132507057856689) (lf 950362886877184042) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 116558232961156) (lf 10939760686) (lf 9002857878166480322602) (lf 116558232961156)) (node (lf 138001528610995) (lf 112156629106712) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810643) (lf 131949717749812) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 6936768480020026228744) (lf 2056315) (lf 2056315))) (node (node (lf 10847144907794593103878) (lf 1117009268907638868) (lf 9002947960054632546364) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 1080973869248479262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 1116994970491748410) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 8707628891700623392780) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 738671706507608084) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 139646432870416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61028197556295) (lf 9371864818334892130348) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855504637150434525356) (lf 950362884595482632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9887797121270128132100) (lf 13086605336) (lf 7674692301558441803812) (lf 9887797121270128132100)) (node (lf 64324987412501) (lf 94564442800152) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 8322285614) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 1062972119417978928) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 139648916504628) (lf 7010609521500759752752) (lf 1269907)) (node (lf 1423171021246464044) (lf 139646433230872) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6510321741) (lf 918834385984782390) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 8707709954294892953608) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15637815433) (lf 131952335093872) (lf 15637815433) (lf 15637815433)) (node (lf 44535120437257) (lf 116556554731550) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 9371900862525073948744) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 8560090967907697573900) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3178861) (lf 7231916391796985692180) (lf 13221666949)) (node (lf 25841409253391) (lf 954873077803057168) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 9372026947921477763116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 1062965519932293132) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113259295359110) (lf 107214866432030) (lf 7010609516003201613862) (lf 113259295359110)) (node (lf 93696104730989123407855638) (lf 109955995041816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 102261024309300) (lf 1728711) (lf 1728711)) (node (lf 1117027414004498644) (lf 1099008066416705644) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1810621) (lf 107214866743354) (lf 7674692309255023198258) (lf 1810621)) (node (lf 34638307647519) (lf 1116987273641295902) (lf 34638307647519) (lf 34638307647519)) (node (lf 843877) (lf 1080963974449463350) (lf 843877) (lf 843877)) (node (lf 8523817057) (lf 8781289767206029213708) (lf 8523817057) (lf 8523817057))) (node (node (lf 90068884478223274941366282) (lf 112155286503440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013001) (lf 918828887084220460) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196226605860028488) (lf 954875279510765644) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3211569) (lf 9002857861673805905932) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 8707745989688981749780) (lf 7305658333200028598407)) (node (lf 1369155862660497452) (lf 116554675683344) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 53331750395921) (lf 1080963973643681838) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211025) (lf 1004399484933111844) (lf 7584211025) (lf 7584211025))) (node (node (lf 10035389090457605750792) (lf 1116987276527599660) (lf 801734195918815274) (lf 10035389090457605750792)) (node (lf 1405189058262908980) (lf 900822184887795736) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8120967257) (lf 1117004865827602484) (lf 8120967257) (lf 8120967257)) (node (lf 9372063017957968363702) (lf 6567707497755597504520) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351843) (lf 1144024267454660680) (lf 1098981670956531768) (lf 1351843)) (node (lf 1614019) (lf 6442876958) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 9371864826031473524794) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 7010501415318493364236) (lf 3350935) (lf 3350935))) (node (node (lf 33538124898341) (lf 94561087356944) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 1116987273641361452) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 1117005965339394126) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178813) (lf 6936723447322287325198) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 8707709957593427836942) (lf 1138823)) (node (lf 130303739125925) (lf 8321875984) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 7600959372857044434988) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 131949717749856) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 109964249595920) (lf 801730897383931940) (lf 13624254603)) (node (lf 1089971177395601554) (lf 116553869934616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 954876376337989678) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 950373881993625642) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282159251) (lf 100066497314868) (lf 801737494453698608) (lf 12282159251)) (node (lf 138001260109995) (lf 1080977167783411736) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827019) (lf 139646433460276) (lf 1827019) (lf 1827019)) (node (lf 17114816755) (lf 6936777487219280986120) (lf 17114816755) (lf 17114816755))) (node (node (lf 15503646887) (lf 131948912312355) (lf 8781713131959281877052) (lf 15503646887)) (node (lf 1630279) (lf 954875276826345502) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 918844281589432392) (lf 15638241445) (lf 15638241445)) (node (lf 3408153) (lf 792710503989641228) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 6494019607249497178132) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1080963973643681808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644899552838074382) (lf 927836089560449068) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 1004384090159480844) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 10939531288) (lf 9002857874867945439268) (lf 11610988677)) (node (lf 31339638464533) (lf 1144008871808172056) (lf 31339638464533) (lf 31339638464533)) (node (lf 974937) (lf 1144046255204073518) (lf 974937) (lf 974937)) (node (lf 68727597867093) (lf 129757338239032) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550627467) (lf 107214598307894) (lf 8707709976285125509168) (lf 12550627467)) (node (lf 1423205656064065580) (lf 136347764326424) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 8389369933) (lf 927841585239539766) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 7674728314962298044424) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127554490237064) (lf 136350381604984) (lf 127554490237064) (lf 127554490237064)) (node (lf 99135164195684672269221896) (lf 8322285598) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 1144024264971386952) (lf 16577847527) (lf 16577847527)) (node (lf 3162407) (lf 855760899175546892) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 801722101290909716) (lf 2617319431)) (node (lf 61026049810447) (lf 1144024264971190288) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434573) (lf 100059182432302) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796814) (lf 950362884998135822) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9346855575561) (lf 10939531294) (lf 8707709970787567370278) (lf 9346855575561)) (node (lf 105015642742935) (lf 131948911951896) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023647) (lf 1144016568389681204) (lf 2023647) (lf 2023647)) (node (lf 8523817079) (lf 6567671468958578475016) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832607373) (lf 1116999922454822970) (lf 8560172053591711318066) (lf 14832607373)) (node (lf 11732696719070832541742) (lf 100059182383134) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 942183) (lf 1144014369366966326) (lf 942183) (lf 942183)) (node (lf 8389533793) (lf 6567707499954620760076) (lf 8389533793) (lf 8389533793))) (node (node (lf 129205167038635) (lf 131948911722512) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560226109437932765320) (lf 1080958476085477420) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712016103) (lf 112158508318796) (lf 16712016103) (lf 16712016103)) (node (lf 3162419) (lf 8781713105571002810380) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 6936723459416915230756) (lf 40133852274697)) (node (lf 1450157) (lf 1144030862041055248) (lf 1450157) (lf 1450157)) (node (lf 62127843385361) (lf 927843783054671918) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194641) (lf 122606552809508) (lf 7584194641) (lf 7584194641))) (node (node (lf 10134659219) (lf 10939170862) (lf 9002812842170206535722) (lf 10134659219)) (node (lf 34638710399019) (lf 1080966172666970136) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901657) (lf 1117005965339246644) (lf 8120901657) (lf 8120901657)) (node (lf 8121131065) (lf 6936714436824497684488) (lf 8121131065) (lf 8121131065))) (node (node (lf 1351717) (lf 112163273048140) (lf 7674701321951836094524) (lf 1351717)) (node (lf 46734412161093) (lf 139646432870430) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 9371873833230728282170) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 9002749775282748817420) (lf 3227913) (lf 3227913))) (node (node (lf 59927477723179) (lf 900814488306286608) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132727140365) (lf 7379517379178834346028) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449960491) (lf 1080977168588996686) (lf 7449960491) (lf 7449960491)) (node (lf 3326269) (lf 6936741461720796839950) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 8781505941087655018510) (lf 1204363)) (node (lf 97318390243469) (lf 109955995041808) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 9150485875051465343020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873069) (lf 139646433460320) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476885643) (lf 131954482479120) (lf 846766893926121508) (lf 11476885643)) (node (lf 31339638579237) (lf 8321744920) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 113258019799086) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 1098994318964588586) (lf 1990771) (lf 1990771))) (node (node (lf 10330428896601853558792) (lf 116561319460916) (lf 8560090987698906873904) (lf 10330428896601853558792)) (node (lf 9224227824150619963546) (lf 116554675683352) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056403) (lf 9150422830154240180278) (lf 2056403) (lf 2056403)) (node (lf 16846250171) (lf 8707664918298619166728) (lf 16846250171) (lf 16846250171))) (node (node (lf 11208532105) (lf 136352529055840) (lf 11208532105) (lf 11208532105)) (node (lf 15503794375) (lf 112158508154910) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 9371864833728054919240) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 7674638245168773726220) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 7231889370199221420052) (lf 9463472261)) (node (lf 61026184060971) (lf 954865381221548048) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858267791) (lf 954857687324721196) (lf 114912858267791) (lf 114912858267791)) (node (lf 110621361578709332567834702) (lf 1004396184787566604) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1171471) (lf 10939760664) (lf 8781713118765142343716) (lf 1171471)) (node (lf 64325524299813) (lf 113254932529176) (lf 64325524299813) (lf 64325524299813)) (node (lf 581655) (lf 837769590141796404) (lf 581655) (lf 581655)) (node (lf 112434676557187077582389300) (lf 1044951124644003900) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10403094669) (lf 100066497888310) (lf 9002866888664269963312) (lf 10403094669)) (node (lf 1548461) (lf 94561490010142) (lf 1548461) (lf 1548461)) (node (lf 794719) (lf 954863183003811894) (lf 794719) (lf 794719)) (node (lf 1148555360443547838) (lf 8781587002582412951560) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 32438747504683) (lf 139648916504700) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035271) (lf 1144046255204073502) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 1117002667073142856) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 1062926485121597452) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 846758097833099284) (lf 10134560903)) (node (lf 61027123585039) (lf 112158508154896) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523123217) (lf 131948911951918) (lf 44535523123217) (lf 44535523123217)) (node (lf 1974385) (lf 1004392886789505044) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898505) (lf 10939760670) (lf 6567833617236861780010) (lf 44531361898505)) (node (lf 1107989974220161174) (lf 837769590141796376) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023575) (lf 1080973869248479284) (lf 2023575) (lf 2023575)) (node (lf 17114800375) (lf 6272532570977943535624) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960982613777399830) (lf 1144021520219095098) (lf 8707908135768241799218) (lf 10551960982613777399830)) (node (lf 140200551866551) (lf 136347495284766) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892581) (lf 8855337977568157040698) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 8559955859918876213260) (lf 3187075) (lf 3187075))) (node (node (lf 1053936882281627786) (lf 3087253520) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663051) (lf 819749693805723692) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 9372026965513663807564) (lf 16175145189) (lf 16175145189)) (node (lf 3359031) (lf 8707529813608332689422) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205143287027277830) (lf 3441023) (lf 6936741473815424745508) (lf 9740205143287027277830)) (node (lf 1466419) (lf 139646433230864) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 102262903357486) (lf 132505178595533) (lf 132505178595533)) (node (lf 7583965233) (lf 1062972118612672548) (lf 7583965233) (lf 7583965233))) (node (node (lf 1220629) (lf 109964249595950) (lf 1062942977796014122) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 927851479636181016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136354006204616) (lf 1080980466318344244) (lf 136354006204616) (lf 136354006204616)) (node (lf 136905775554793) (lf 6494019600652427411464) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10773348927598900822020) (lf 1144026468625399884) (lf 7674728343549600366652) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 100063880069150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 9371900854828492554298) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 8781397853597086302220) (lf 3195149) (lf 3195149))) (node (node (lf 59926672416805) (lf 94564442800144) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 8855256905078282829868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 1144027563506499662) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 792711603501269006) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c0f58f350476072c3e187c50ebe1d8c3e687b9185e3bf40d08f3b04de47a432f867507de1e4a617c18d0b4a16b48f4857b1e7e0fec2fc8f3c866705bc13b8f25185e3bcc19982a123de0acc15d8f1b1e163cac7a0819d03561a9c0b585a11dfa3cec0c285ab002201245a282971dba0bcc18082c71e6a47840c692091e131ee4431c8750f890cce0ce8c2f1de609dc792816f1dfa05a41998f410b420d9479a82cd10c63cac0c281ab001e00440248f3b1dba16ac78491e1031a1ee43b187c50fb24824785920b23ee3c6a905c0f50511482604581d30be217dc2fa8f3f1e7a1a1431651e1849a47847854f0985e62d1478d82fb03b63c2a431c2771dfa3c2478583331e82218c13b83331e8216848f6c16f001e0612431c16f0b42077c2ff8862a3cb04cc18e51e184b609648f24f0984ee0d9479a8efd06663d042d0816902de093417b83dd011607d4473c32f039648043f7486582de0612431c1851e7a05bc007804900a2077c76e8f37084218141fd820d11ce3cfa1eecedd00920612199cefd07ba0ccc0d58f3a866709dc8f68f1b058e3c941668f350f1e3cac39382771e4a47b478d82c7059a3cd4199878f82de4782199cf250df216046178ef30b561e3c2e583a910c61b0c4338767100e21943b287f30b8e47b478d83331e1148161b780510b460e42784c2771e1219cc79e4f098cbe167431785f90cd23cfa199cc2f1de60fbc1998f3706d600ec1bf43338cbe09dc0b785a30ce63cf41998be98ade18b2431c49909363cdc430c36f00a2168c1c9478f84ee3c9437c8581185e3bcc0b788450ec6218c3c786c286673cac16384191dba0ccc19b82f303ea0a6c785801f0bfe07821eecc2f1de609dc0b783dd0f1f126c3c743dd9dfa09dc0b783dd0f1f3cdc02885a303090f760d58f3b0b563c9437c858102d230bc779803b10c2197c2e38843108a1d7c3b187b70f1e0f74004810890c330bc779803b06ea0dac0d58f3b0b5609dc79286f90b0205a4430875f0f6e063478487e90fd61d8c3b3880310c621241be86c317d2171a784c2ef1e492fa613b8f250df21ac46178e331e123cf43098bef17d213ec2584f098b3a18b42fc85ff1e1121861b585811002210c430837f0b8e1b0c1f786110f2718c479e476b8ed61e4a900c8730f8547b679282cb02d21a846178ef301ea0a343eb875f0fce06ac79d86f905dd30be13b816f009a30bc79e859d030930be61781451db930be306804d04ee05bc05192011e16061461791ef0ac6165c2d185a1033a083479b84211e560fec8f68f411e4a3cec37c8cef1dfa3c6c16592051985481e004828ca40b1b8c17084cd0e11480e00b81dea40307e4617c0a30c1a013413b8f2502de06142b185970b4616840ce8f3b1e6e3d041fd86f9185e3cac2108be518560a8c78d80f9233e0a6437183010e12109e26682e28843109c2888420985f1cb415a8bf0985346f40ac4783905e1e0a612c4f917f314ec2574bcf8f0220164358804968b1a9c14c48e7979e239c128825d1e163ba45a2809b03b52d163028f3f0c1238d40ec8bcf168a30a477e825b1e6a0c2c78d920117f20d7c0668c2f00d218f42238c24a4030b2c79251ff90a647f643587ae985318143048bcf168a3cfc2ff8f3d0ad2239c033819b06b23cd41248f13034a3cec330827d18512d1671a8ee9089630940648b44a3f7182405081e0a3f303e48fbc6a706060a628f7d1ef1de647ce8f98f24a3eb0c0c79551f385660a8415d8f2b1e363d0418191f18b421a9c14c8011030947be02681850ac616847928f41056a0a8c7958f1b23db0c0c07c8298a3d7026c47381850ac2077a8f4c77d015d479e121824523cb3ba479f809b23c718140ef51e18602477e14982950022158c0c249f99dba3ba406c89f88c6b08ac318c6310ac218d28eec16b00b2093c0c751db8ad218aa8ecc78723ab21f43cf51d18b2a17ba06acbbb1502030c65940d381a6005c06a4d9597762a040628df488a736548ea91d108d2114c5334d959b2a47445298457149936566ca8d9908b2368a6cac47108ca3652097c175025e04cc14c51d7945629cc35e8a86a3ab11dc235845f1b8d474e5158ad900ee33828e8ca5914ba11745254f078dea3c1a788c0570b56063a783c6730e4a3882773c1b90362165c2f74ee1814214a276fcee11dbe3c1c11e8ee69dbf091c11d8ede9dc33c4477082531dfd473e04d85ff03c546de2dd85f90cb93ce677e8f1304723c2a784cf0904a23cfc1d68f389e133c2c1d68f08a0eb151c8db43c982d2059c0b59074877b0f241de84e09c9b181432b4e4b9c96393427051cd86160a6c2b781e2a39705d418582990ade07728e4c73b0cb1471e30381de8ddf138429486a90af61c6437751c58642470e38f871d0af50f762d5819087af0f7426483d6a3830dbc254859f072946fe30186010a5146f60978131004d173e43c88228b9b173c2a785cca3770fac22751b98a8e0e741f1847d089146de1ce844ca36b1c6c3a051b387c6107232dc60503c5196632d85690cb146c609391af8f3e21f43ca431b83b6077c09986070c1214a2184c309013e078218cc31b0a4e0c628d6c5930bdd46ae14082cea35304540af51a79e7e3cf43338f128127024c04b8528a34b15cc2b091a3809a06128d0c16b04aa0bdc0e6519f81f20a5a8cec16702f9) (ReplayFast.packedGroup 6 0x19d40c18181042a215409a86970e52343a09ac0670b76181432d819b0fde15ec148813490ab3b7479e836f1e6e10841fd891c826b15d438e8027026a0c723f7c0670b76066c1ac865a8aa70ccc7898f2504263cac10b8f3d0f3a06140b792310cb60bcc47c82411e6a0c2c78d87290cf20cc43f787f50ebe1d9c3eb88552466154c2ad861891f33c940c182170666061c0dc92310c0a16bc0c2816f11f215ec91a8f1b0596315c1ac86e705b948d618582911e6a0b3462b523382d20b2c145523186663c4c0c28f3f234e091434c8c5e93f3003c04a89f88ec31d84005522f8b3a18b2914d1e7042a488e76e818506663c4c77480d9048628228f3c79d030a0ccc789816f23ce2f1a90fc69717d948762ff81dea41348247955213a40a3cda904c7ef065d1e761998f1302de07943ce85610b3a3cf410281ed1dba3c2c04a81de8f3b07941998f1302de1e74795820107b947ce33685c68f3b07941998f1302de1e7479e820507b947c63038528a3df485c139479d8f3a468e0a58edc90d30dbc1cac4190729042624c81088f3b07941998f1302de07ac78585ff2452077a20bc16f2345101e20b84070a511dc643987d68ed71dc43ce46c18d8204243b58868a3bf0dbc1ca51cb80da1382403c80710cf216c433477d8c3209bc1d38850894b1dfc1d3c8750f9d075679f8ee90136196a0c2c1d50efa0bcc0b783a71e4a129478d88571e820aec0c2485782de47c20c2cef3009a03e40c2856305311bb60b791de874f3c941d38f1b03aa1df4179816f0dda3cf41138f2b05660ad47798f410f2703e45a246ed874e3c6c3c98f0b03ca07543be82f3066605bc2fa86ed1e56089476e808b10ae3d0415d8ef301f20a4c91081cf0f861f143af87630f9a1ee490e48578f263c2c0f283a71e361bb479582251dba022c2fa81d50efa0bcc1998f1302de1a9c14a9221039e1f0c3af87cd243e47ba1d3cf2505463d041508ef303aa07943c9877d1e160be479582251dba022c1138f3d0bea0bec79a818103060ccc789816f1c6638d48e5885703423cec2bf86750c36213c3af87c3039e08f411f8ee91e7e019c2dd819b05ae0b641d386d10d3a15bc8d2c35d0ca9215e78585f51e72073c3e1875f0f9a47ba3c9c2131e561bb48d28f1a8edf1dbc42b46ed8dda03e49048ef28ddb07543be82f302de484a18ac8730f6d07560b7816b02da3c2c78d8f250f26060c1098f2b05660ad47798f4101f22d1435381d503ae0c2c18b83150dd91e4e792816d1e3605ac785816f23e63bcc02680f9030a158c2d082991e820c0c15a8f2a8efb0ccc789877d1e36488c792829d0f2612947958f0b03ca089c9058f3d0f861d7c3e6826f066619e478951eb8ebe1f3413747bb8eca1eea4fcc16f030a168c79b859d1e7a0ccc7898edd08420fec8f589f8a45307941998f1302de003c04a81851dba16741028f3ca4471df478d922303ca3c94252c16f05420a8c77984a51e81488e3be8f1b06663c4c0b791a51e163ce40d08f251e760a7415082a31e563bcc7a0804d0b42061411282271dba3cf4045857f0cea17d40e887c30ebe213c30d91cb87de0fec8e08f36a34b3c943c9c16f053a0a841518f2b1de63d0410984a5809a16840c243a7894a12a427083d706e201a422285b9074d1df61998f1302de1e4c779804d01f21df48d281850ac6165c2ce85a1233e0a6479d8f3d1e8219d491492232442077c8e5809b1e6a091c774522983da080c8fad1f51e15488e13787cd0f9e1d7c3b187c30fe2485478583031e561cb419a52158bea07323becf2524461e4c779816f0efa467c3538f41056a0cf4795477da4464854785818303ca1e4c77980f9009a0ccc7898e331c6a488490587c30ebe1df43e69229044e08a47958edd056a022c7a0826f0cbe043c25484a702663cdc01b80af07de48b6315922b8bf617f42945229a42a3c2c199922124161f0c3af87cd03ca3c4c8f48f3ca44f0ccc8f48f12a44b0df479b520b83ca0ccc9058f128ff71f3c3fd826f06ae197c33a866d0e623cf479f85f90ca9488678592211e25488e90a8f0b03ca1e4c77980f906663c4c0b78b4505263d0479282b51e5608941138edd1e7a022c2fa81d10f861f143af87630f9a1ee490e92219e7208ec1698f34a43b03e40b782990d5a15d4149804d06663c4c90e921f83423cec33a826ea43b0b1c7198e351dfa062c0298059004e3ba404e80992437055429452158f263bcc07c816f04263cac90a9213968a484a90ac2131e56060c1858317062a07540eb92150d4e484a90cc26f242f1edc43987cca42b3cac37692139e820ad479246ed82de467c07c804d1c6638d40cc83730a52129c36841998af6009c0cc857b004e1bb4908c11905c51e4e3c98f0b23e6084c795920985663c928f9c16f23e51e4e3c982c72412483c7a082bb1e49483e0b785a10d4e06140088296a41b1f0c3af87cd0cfa09ba3c9c79324134824792520b985e073476e85f504523cf2904c18303ca06f41998f1305660aec7958f41044a089c3538edd1e7a022c2fa81d10f861d7c3e68843109e47bc0d08f3b0afe19d430d83ef07f61b2c79b86f1240a47de1d485cca3df3c4c79c91e98cf209ba3c9cf2505660aec79587931e8130be04581eb03951e4e1998f1302de1684353818500220054014804900a22d1476e8f370602)) (q (ReplayFast.packedGroup 6 0x1fcc197455983c63c2a199c58923390be627c84e08393059c0bc41c789521b4a0c2c04f238104d6353919e806705bc1998f130f3a04d4785816b0066068479d878d030a071c79581c91e6a0bdc90587c30f8a1d7c3b187cd04de09b433686751e7e3cf42dd82291dba0364774806703360b1c3fd41c986663c4c019818503423cec3ce920d030a1e3401981351e1605ac0b781c924163c6c17982d305260a5400c856b0335071e0c2878d0066068479d81351e1605ac3ce83331e26089c1128f3d1dba17d433a808b039e47ac3e141858f1a00cc0d08f3b1e4a04d4785879d030a0ccc2ac82c724421f6478d855b05f2071c7958227044a3cf476e857f0e1a0bbc3f487eb0ec61d9c42888490c3617341f783fb0752484a386c03303423cec37d8f248ab70ccc09a855924423c6c78582c70f1a05ac3ce81850e1a156c2fa828b1e7a1f5c113875f24111c3619981350ab2488478d82c70f1a060c01981a11e763c94785816b0f3a061438682291dba022c0e887c30f8e1d7c3b287e70fb60bbc14586f10df21a7c3658f408e1b0ccc3ec803303420614386869d19a11c362ac8333026a3c2c789823b06b23cd2382c70509961c323c6c3331e261e3479a81351e1608ec3f7478d8f1a0d8c79548558fa2211e43588468ab300cc09a8f0b06663c4c0b785588fb300cc1998f13034219f479d478d86663c4c0198325026a3c2c3ce818502de1e3478d82f917c20c641ac8559178d1e361998f13026a3c2c3ce81850f1a3cd411d8bc68f1b00cc09a8f0b0f3a06141998f1302de2f1c1698559847e08f479f84a59dd216ec1eec0670335042633e85c6806704d41998f391dfa3c2c0b58f250372165c08480331e360b2c0c687b90ec61f143ec81c9026a3c2c0b5879d030a05bc20b8ef301ea0a342ad81cf01160f720e4c1351e1605ac90589f905f2022c79582251db900ce0848f25026a0ccc79c8efd1e1605ac3ce80331e6a0b340c687b90ec61f1442a920b05ee3cac11282271dba3cf404585f5039d00ce19981351e721e740c28bc7021204d41998f391dfa3c2c0b5879d00663cfc2fb81c9031e001c0e787c30ebe1f3409a8f3f06663ce43ce8f130ce209ba0e4c1351e163cfc2fb816b0f3a0ccc78987b70f721d7c3b187cd0f8a073c0458edd0452469c137403382120ccc0dc81351e723bf4785816b0f3a16bc01982c7031a1edc3dc875f0ec61f343e2920b05e60724774808d039e17d479e82292445072609a83331e721e74789816f0f1a0064137835d0532197c47c4033866604d479c8f0b02d63b9c905803303924692019c16f026a0ccc79c8f0b02d63b9c90582f3052603e477981b90b5e1e7478981cf0bea3cf411486811dba00cc2ac826d094a02a23bfc8750efd156647383331e2605bc06c85591dd13b9e19981b90b5e042447381351e723bf4785879d1e2605bc3e187c50ebe1d8c3e687b923ba3ba4137865f0ab104261998f25026a3ce477e855510aa042416382cb1e3646943e1875f0f9a3b9a8d2c1351e1605ac3ce818502de482c0e782f301160a5476e86a7044a08a47a08f2b1e7a1cb46314ee79e4a3bf408482cd1e6a0b2c78d82c710aa16b479f85a511ce04d41998f390f3a3c4c0b7826f04da197c2ac8ee901b23b74114891d8cf23cf22acc559003203322acc91d0525042642a8efd066604d479c8f0b02d61e747898109000e022c0c58edd0f6e08a43af8f3d0f9a47a2084c85503023bf42d285590aaa153c79288e7026a0ccc79c8f0b02d61e740c28f1302de46940e78f1b0f861f143af87630f9a1f9c40087b903160004029810904de0bbc779865f0de203e40878ee7004e12641d4836f24491e3647380cc82133bf409a83331e723c2c0b5879d0aaa073c3e287630f72062c00480010f861d7c3f3878d234a3c6c0dc85971e4a061417786f70de23d0435381090d9d469609a83331e723bf4785816b0f3a06142aa8557039e1f143e387630eca3c943dc87db0596481c0c549f9826a3c2c0b5879d2416073c17c85f51e56089c79e48e79e4a2154043813506663ce477e8f0b02d61e740c288e71e360b2c62b89f91e56089c79e85f5039e1f143e387630eca1ee43ed818d0316155c90349f9864a0be462c83590631239e42a8183010e007c09a83331e723bf4785816b0f3a05bc8d291e71e56239c1498299058e15ac0c687b70f721d7c3b187cd0f8a27e40e785f71e7d239e7958087026a0ccc79c8f0b02d61e740c282f311cd479e043801f026a0ccc79c8efd1e1605ac3ce816f044e3cf42fa81cf0f8a1d8c3dc818d058e0b3414983011e69469642a8183010e04d41998f391dfa3c2c0b5879d0aaa16942d681cf1e7e1f0c3af87cd13f23cac1138f3d0f3a489a4fcc01f026a3c2c3ce818506663c4c0b7832504de197c4fc8c5905260a6417b856f234a3cd24fcc023003e04dc8e1831f06b224761ad829711f315bc32a4855826a0ccc79c87ef8f3a06145e34697849209ba2a9c5ff0c5904d609a879d030a0ccc0b791e71dfa06842a981df0bfe18148d3921e8aa704d43ce89f8826b06141998f13042e085476e813501363ba491480d91dfa068479d867d0d2d04d61998f13042a3b7410b8f3d030a154c77e81a11e7619d409a8ee901b21a5e34e8a28826b05bc2a98efd030a0ccc78982131e56085c79e81a11e76) (ReplayFast.packedGroup 6 0xb123b1c4a102461d7e41188790f2d1c3638d86df0c6b15241ad873e8ab71b7c2a485d10af61c64322873c8ab3124436391bf0af50f7641c87a6874f13ec383439589e215320bec03d02f90d5e27c853b09590c3629c838109590bde04a91e285ab181432a423b8e361bac39f41d58b021bd42e341cb90721e6a0e3c59f038d05e61088552826b07943164109806604d40d881090f260b540bc87ad10ea21143d588730f8604d4789817500663be40b38e3503963cd416985590fae064c0ea81e31dd23c2c0469207039e3cfc2a885550bea16ec79e819b0fb601b40dd86570b2211241f1862a839704243c982d502f21eb443a87cf006604d4789817504760b1c2ac826d03963b7406c8ee903ab07340dd41cb8ab6075478581351e26042411d82c70ab21e4c16a81790f5621cc3e1817500663be40b382f7039606ec04681cd1dd10b5609a87631e2508ee09a8f1302121e4c0198ef903aa3c2c0f3823b02f21eb443a87cf04de0b543388f3e85ab00cc77c81351e260754785823b03ce04243c981790f5a21d43e7826f123a16ec16a81351e260754785823b00663be40f381090f2605e43d688750f9e09bc32f826d0f5621cc3fc85f90caa1cc41ab82f71e560e54033830c872b04d478980cd061b3ba406c91a285ab04d478981d51e1608ec0198ef903ce04243c981790f5a21d43e7826f0cbe1eac43987c3068205d40b38e350046021c0c981cf05aa17c42fa85f71e7a3cfc2dd8655037616442bd86ad0e7d075609a8f1302121e4c0198ef903aa0e54774830d012a3b740fe80d902f2091c136430d82121e4c09a8f1302ea076c32d81e303ca17fc186439582121e4c09a8f1302ea026c8e781db0cb60794186d1a70f8a05e2123c3a70f59075608481351e2605d4124824703a9042679280331df204d478982f302123c2c1818f2b056207ec386830c839b16d41ee4109826a3c4c0848f3505e600cc77c816703ce08ec0e68f2b061a1eac43987c30ebe072c77e8087011a3ba4115c067019907360848f35026a3c4c11d80331df2079c17981671c6638d41838305039a05e43d587ad10e621d43e187cf185e48541378edd1e7a197c3f78634839b04d478980331df2079c79281671c6638d415b82b91de63d043c6839502fa1eac43987c3185e48540e68edd1e7a17c43f7822b094b1664319439580663be47198e350ecd0c3679280331df20ac41ca410985e63c940198ef9026a3c4c0b3830b06020c3c1868f0b1e56079c15883950f5621cc3e181091e7e08fc2fb81cc82133c940198ef91e560ac409a8f131e16079c1ca87af10d61fcc19887ad10ea21143d588730f8638cc71a84a50be215442aa85f51e7a1f6c77381090fde08b23edcf250cbe1a0479d86fb0b8d129609a8f1300663be478581e702ea059c0e881cd011a3ce491084a482133c9409a8f130be215442aa85f51e7a18b42cc85911e823cec37c81088f8f1bec33485c68f6f16ec32a479d813e14a22adc14b1e5504d61b28134832705d43ce4135832604d48d08edd00663be40a58f2b03de3c2c0c9813523423b7413b817500663be418180951e5608243fd41359e4a00cc77c813505621eda09ac135058e3cd413b8f2502ea00cc77c8bc723c23bf40d287e91e7504d60c982f3026a05e43d7833b10d6156c79541359e4a05d401981351df11d9e2c785891e6e3cf40278407238105e60198ef902ce0e540bc878d1e5504d615b82b91de604d47a0425f8b761814901819a83273cd43f38f2b0f2605d43ed83950f5621cc3e18f250066064c0db8f3b04ee3be412f8f3d241a3c2c17b87c717963cfc12985bb1dd2019c3b3425f8f2605d43ed83950f5e21ac3f9825f23d23c2a12fc27d03263cec13b817503ba076c302809b1e7e3ba4330825f17ad1f9e3f387931e6a064c79d82771e4a00cc77c8be10fd20d0c5e347e780663be40ba827724163cf43f3920d8bfe07720c9c1a51dfa064c3dbc3671e55064e0ba827723c23c94166879300663be40b387db072a1eac43987b70326063478585ad1e7e18140ee47db80661f6c77c520b80663be40f9820b1e163b74904c09503b51e4e79280331df20adc15c8ef31e8205d43c952078bee095c04681cea3eb05d4149476783360b1c3f4439580663be40b3817b0ece05e42c48f41072a3cf23fac85b0fe947ae2d786548fd3059c2c286fb02f60bbc3d688750fd147a617b87290661479e04d81de83271edc3e18192a34b05d43538296901320bc40451a180663be40f8820723e93b9e31585990e4e3d024fcc5910c55239e18a87aa9093158c2b786328fcf1f9c78547fba43a3cf23f7c40b083614a23f3c1f123451f6e10381ef04123b747858f3d012a17fc3ed4193849a0bdc0e681cb0aaa001c0c947db841e07823b2c6610ec90e861d080268fb30dac24d837c8faf05d42b4856f0336006414d47c78bee46823e2c7ad074e09ba2acc1750ab21e7600b801f033615ac14d455982ea1e740cd801900ce0a6c774856f047a15623cec5690b76078c79f823f1e151e360198ef9007200d477981511db90e562cc80331df200a401e8039006a3cdc7798edd06de12a41ca476782ce163415f817a8ecb17cc30c476382ea00cc77c81e503fa07ec0f38edd1e563c2c04a830303b51d7e3e187b7039a072c2aa8007031d1c363d7886b0ab7))) (q (q (ReplayFast.packedGroup 6 0x46ce23f91b2a5471b7c38552a18f3e153294fc6df0e794a762f1857aa537168c8ef529988de153294bd2970941127e24f92978b9e20cc2a65295897e10c2949c345025a48ea948c50902b94a3e1ce84888c5f17e4317528d80c206ca945c4db089d4a262f48704a50f0d34909412582260b94092528580960e42941c111018a048492cc79924b14a0604880bca4ff1b7c3e152538902494a93ec399018a49f492c475f8ebe128293ec811077149ee082875f24f13c2e1dd83b909363c2a93cc535020a1af4250520ba416496293bc04501090e1627c86c7070a21da93ac5ed0bc60e42939c05d010949c6088926f818a1502936c71b0e7d49ae39f873d068218dc0b1843324d3206c3d25267820a1d8a932c0930179498e2bd926187d2191c223525f907e211292ec04101091b262b586c8a4b702d492752598f4620642a052579e7a1cf292ad1bf08860fb2929c39d0891494608982e5024d493e1f3841ea49b044c1748126a4970e6421852498b8e20344225247808a0e3a922c5990c59490e1f28528a483220c1ee8162a47f20c491ad1d502b948868ea8162a423167c1c84ef982120a7c77c46d387c6111a366c6d30ac61b32906d19d048e09d2904c509086147362dd819a901f46fc32b47698ed2203a779c6eb0e7d22262ca83908ebf1d7c0904879832a484243ac0510b462192439c4db0e1521be371819a90db100c294486b873a0f4a42fc38910ed217602684b08ab31b142ac45418a8248d218dc17306351f9e27887e690b705d48e6485985824882412c4811049214629f8ef282fb163c0be47658afe1d92426c20f241121060b9920c84bf05cc12f41618a8a05820c5c16903150a360b6828c851705b4145428f82da0a3a144c16d0511063e0b4818e831b05a40c641cf82d6073a0e8c16b03a1074e0b581d286f70dac1bd437d86d60df21bcc36b06f10dfe1b5837e82f7059c0bd44318a8210c2250c48f09411276247849c82cb15140b2415d8a8a05720b1c54502c51cde2a18736886f150421b44358a8210d2219c541086505fe0b3817e8eef21ac3bb480d90ea20323b0c8750ec1200e43a88028fe321d43f847ad90ea1eb241fc87510a11e2642f8788898721bc261481390de21b2286c8790a191ff643c88128edb1ff43b6483d8ffa2222417c7fd10b920b63fe884c90171ff4405439b905e0e6a3bcc82f0ef11fae42d87ea8f23216c3c8455d90e61572415c87310b11e1643987848abb20f42ae480f90821572406c83f0ab91436416850c898720ac261439b901a0e6a3b6c80f0735002e3b6800aa47b16ac0c8c169032148ee08a815f8a8a057a91cc4f10a9b14fc2a6523783ba15bc0ed9207803e0a62255c4f90a7212aa149c17505250d5e2488356839b05c40e651e782d6481a8e7c17323cd0bde0b982f6a38f05cc8e74b4582ea2d128ddc173238d46d62a491b49e37151c8dd465b82e6196a1c6c36f07190e4e1b783928d5f1254357430982e60c2207ec49701f9066e0b8819a83b705cc0ed44b3892212ca256c491095912c624884b087db0dcc1f6438f86de0e3a1c8c36f072111262a3844883c705cc0f141dd82e607720f0c17303c1077e0b981de8897151c22544478a8e111a226c5470899113e2a3844e8e8b15243a2473d8a921cf23a0c5490e813be60198ef88213042478d429982ea0a6214dc17505350a5e0ba8296852b05d414a519f82ea467a39fc5490e7d1d0e2a48742978f1b945e351fb82e647ea91ac15d0a1210c2918c019021d0e56278853f024e3b9c1ca522987c6108a719c1111c65489e08982d0a3d304148f452258a8e0e7427052238b860eea910c2bb0586427a90fc7070e161b142ad521d8fda1e8290ac5c30e15484e2a2811102bd482e3cc8126902321bc40852038dc61c2a24fc48f093d47a635d8762a3c70e641dc51e1902a1e1a8e0c6df0e0d1da6005882f0ed146a62c8857a9c6b0444091487d8a8a0d4c8d4423b8a9208ea41cc545069e46a2412c39d1c691ffe41c88248f171ffc3c5481590fa2052094c1732439047e09484b9023d30c64fe8463186112de25c84b705a112ae24884aa861b124418651ab899a137c38351a78dc2174438151a38a921b7c39f47cb90be1f2a26ec4dd09b60b7a8d0c3e30a510b7605c815885b70b6c26f82dc9e8311040694c25892230923f0c2fd0fc21fb643c87ec9e7f123c1bb849c8fbf21f43ef482990fa20a42614f3d8dca1ba42bd4bf989222fe2440c8811037217c40d4f3b80ee049a79cc6d905ce46aa79bc2bb02413cd624a85289e271b8c3834f0b897e048277ec07702413bce27684750a991ea63ff87a89dd31e8c16787e390de1f8a773c8350f3321bc3cc4edd8dc21b742bd4e358c9a111a3f4c113068a38ca3f3c53f025a1534418887d02220d243f3479f8fd21e7a719c4f10a7e04b4411815e985f1c6438b857a978f125438b86ae923b095c89c44af892214e425744ab870212aa43dc5910c5921de24884aa906f20e441b429381f20a4a411d1af0245156e2ed855a8ff71c2c2c986d08ff31914324857a8fd321f441847e78f3e057a3b1c4eb091e1d8a3edc6e30f8713f42f3870a8f5f21f443d47a78bce1a723cdc1270566048211dc35f04751e4e09687130a8a0454140834505fa1fb443c87a102bd1e361ce83da8ecf21e443b42c58502) (ReplayFast.packedGroup 6 0x4449658109187e27f461e8c1917f614c44554109822214b43af92f10212220c6108c0318a222ae23a807705d20e52441c88308ea1d5460f41098222152419d813306b61c6c8da873f063e0c74322864d09a209fc0ef8017001e028404285290a7a12144fb9311021220c403b91d517ee4bfc5e647fb82224b2c3fd8c39188e2ff4622853505d21adc97287628ff71fec61f875518791fee2a4875f25e21fec4558c1318064a4c8ea8831262211bc2318c2d186e0f8c41248ab91061144231827d115527161a08368915717ac34d864d0eaa30d2441d311106247543aa92f28ff70cec099835b0e3646d439f831f063a191437281df003e0a5a3afcc4d0a7f1d54625442fa5964b1c2178aad155e2ad44e28ab1151a14fc3a58ab68a7f14b436f870d154e04b4389853f261222ac55284fd06ba2aa43a1847510a218dc3268831155620541cc80c5086914fe2a4852d0a7e123c3d091d50a1a20c41ef931110a2118c5548825155510be3fd88830ff61d7c08892c725961fec21789ef13ba27ec4ff49dd822214b44f88b4313ba2d1c5038851106220cc41a91d50b9e1e64943930517c12d1e0888c55184601dc93d8bf296870cec5a0c359167b09f41b44a078e9630824f7c8830ebe04444f789fb0a5a2fd423a807710a220c441d91d50f162d0450391d525262cf25a0c11106762d045a1836906824bb25a1c26325d603ba5a0c11125fe2f6c3a58bdc885f1fec963842f0dc61f0c62186e30f8627c2500c35525f910be3fd842f11072d2c5a8874b16a510be3fd842f0ebf30fc61c874b188110be088854509fa1fec96592c7091e27bc5008c43188e2ff462485e70a6a1c4436d83530ebe30343e18705250e04b426d86b10f421e8c1ee85cf0a1a130c441849d0e6e0dd421783d3090230ca3afcc470a6a0444965875f090230cc06281630f42173c93c8bea9403044427e92c70a5a27c42f38a0108a21d7c3e1870509b61ac41e98375093a20848ea8b3d250e4a4c602475f8bce13f419d81330f861c1426d86b107a60f6c2cf804500e2477c3af853d01fe056420c827d0d3928062f3852d09fa4c443e18705106220cc26d86b123aa173c24e837507a61204503929314022cf660a874b1825280619d8a00940f300c3a58c049403044497f827d06d20d040b180c517a127c6627874b189927be4ff89dd940a1d2c50347fba5964b1c36f89f106ba1d0c31b87fb13de2d2c5a489dd16862d34296847510a219344188b47167a20544fac399018e10d24f7c70d13de30fc61c89fd1832302c298847517a527be08886df0e861c344f789fb13ea27de23a846313ed27d64fa931093f7311c60d807725c127d60888743106220cc41a91d50b9e1e6498289f5025a05740628bed0c9a2f9a4fbcc1d0c9a305a4fac81523aa301c607926f0c9a30224f7c9ff13ee28044fa852d0c9a27ec4f78b3f88b61f9a3fdc6df06ba1cfc38b84fd0ff527c696592e313e22d245a889dd16822d0c089807724f62cfa4f8c70d13e230fc61c89fd18322fec605853113e64a4a4f8c11113e22f246018bf700ee49ec5ef4bc982221c345e4930d25261e843d185cf0f324c145f5847517c52f260888bc925261e843d191d50b9e1e64418930517d64c46296854ca61f1934223530d980e11d4606530b8a5a21425e4cc071826303429a8851106247545e449f3a3aa20c442849f18e1a28144f989f525261e842e7927913e14c0e3268742a5c713f497152e5820a2faa963d2e525964b1c5578c39188e27fc60d807716960444970d27b17d51fee37587fb23814b1e97292cb260613fc96387570ea214b455a8c2118aa11cc386854d16a2281441891d525c22f22984c74b25262adc3868aa697eb30843a58c22979304449848bf50fce2f22984d2ff25262f2a981d2e525964b1c3ab8751259214b46108c5508e61c342a6930316a2304c4188c0323aa4a4a456c5af185d22ae45688ab0dbe1c345539293154a0d74983c73f0e86470438587190e2e16bc2c9857aa60b041493c812100ee3082981c35d0dd61c2c383873f0b261c5c36853018a5a1f9a97fc34f25fb030c0b152f9985e1cf2972d2e509fa4be497dcc470ea6311297cd2e509fa4b263ac92c8a5ef04b497ac34902c14bce5a78c01182204b41a29212a5e328143aa8a02a5df044408282e502461d8c43ec7950a0a475443e45e5809221922ecc5d90bca15ea976c16325d7030c5e452e98b324b9e2fc857aa5cb4b1c9728ab5188e1d643a8852d18a231545a88a050e1a11e496f52e58eae1d4c3a48c4518924b8e36f92d697a71f9c5e952e184764b7e60987e717b54b762f2838307a54b6600792d8a5b71c6c18e52d98a7a02d46145291818a4a4421952d78bda1c2a96ac12d02b94b4e075815d014604ac0ac52d1818a0572967c53d0a514b361ae8c2f0e7d4a1e0969286a5974b2c55684f118714b2e27584e5155d4b263ab8c50a58f30fc3ab8c38a58b202c3da52c38ca2193c2bd52c18e7a1cfc31b8341258210d2940c03f2501492e062924aa58320743d4816090ff130c43f5295a52a057295fc593235a4af62b586caa57720c42a652b98d4a1b2a3a2c71b0e894ade1ce8446a56b136c959c64d0e794ac6025838ea55f012c956c59f07254aae0628160a55317a438552a78726166c21152a580ce066a937c39924dd)) (q (ReplayFast.packedGroup 6 0x15241a353a38c4215ea9d0c74f1c2d4e7e30285bb0cb94e762a385490c0a16bc32e539b8136196a9ccc8312623139498853978b924e5641687c0a7034e041365393806a07229c8c2b3056e42da5e7c03706f62f3c055538f805e4672036c06d00ce11229c6c5ff0422473a9c5d1ff0c354e1e2d39386a707022c9c153878b0a4c149c353898bf216ec34184410cad4e1e01a919ca70b0f1c90253838bee08fc13893819686073a9bfc0590b564df61218271242e063a2aac54f0aaa186a9bdc80b0ef5415e9bd9057057a425a9bdc2a7054a40ba9bcc39908b610c2219c63b08c210ca9bbc2b7054242229bad375056e0a8484d5375a14e0aac8a553738bf218aa9b8c64b0746111a9b7c53907c611fc311838908390f2e1e58595008a0e4a9b6c5910b321c0a9b5c4b5097e15343cf815ea6d314f405d8158a6cf3e64846820b226d4d960ee81e3012a08da919c6a124654d8e022859507960e429b0c64d090a1a729afd35f215e07c47e3535f83ea07bc7b84f8da20e3e341039082a6a74d7c9a98f8703e63db29a9c1f926a54d7e7e590b303e2442a9aed35d03ea081c842535d9f1e07bc7ba535b81320332888d35b26ba44440fa8fd0a6bb07dc1068f88a6b745ec88181f91f854d6600d801d1e794a5e2729296a6af1bec7da53558f1620ea555c4e515554d4e105907ea6a30d141a18b54a69f079c0f681eb212e452c5ee8fa885f7445c89382fb21c143067bb90c1040a42529a6c60503b94d2e9a5934d2242079c84d534d83da07cc844534ba1ea437c0ff907aa0bb4d2c82e909d057640b282ec2b9056e41729a5d14d20ae0b0c84b5161a696458437b9148a6971bec37a914ca6934d247b481e71f294d260f881eb21114d1e7c190df03fa41ea952c5bb2549273e4e7846f08f22c424e7c9d708da273a9a2c75516e94d0e21993418a02153299fc7410e861ba461745a98bd62aca283c50709850e6e1b685a90736212c2e4533d8d3a110434a533b809a014425653398ada15c432b5337837e442a99ac3410c6e46d2986c47f26192f9699a86130c222f9299accf10c2a2fc2999c4f91565345668a874b1a254cc60ba817306322462997c7a510361e8c2a280c50732130c2838430a65b13dc091532b8d4e4ca62cc86caa64f1d4c68246ab852a1ab4355873ea64b0a5c55653238d96167c25645158a26145418f53218e8e342a98fc5eb07b54c76245830d09110fae1f58026861b13e418640fd81fa009a98dc7531a114c66023804b09594c5e2c881b4a62b3cf43a14bdd80922f72989c09101a14c3632683e30d36111c2e985df09b64be25fac47517e94c26240864d0d3518d638d8634a60b172441687b4a5f717ac34d4adf86522b7a979cafb0ec62a7a978c74f0eaa2cea976c56f0d9d4bae15382ce8f270ca43c952e5a43a0bf2970c74b16714b7e962837a8fc304b419487130fc14b2e0fe820b20a54b263bc884aa58f381c3a38e04a4631104244522f87c210ca79cc2651f311d8e3b183dd252514d6082853498cf148c3a047e185020d143f0876298a713dc038924c988b01c41ea4763822a1d8a620c10513b90f761ee87e493df27bc0b24763868a3ce229ac5350ec530f608a882324752fce1cc8bf28fbb3e9c0f890ec858b1f741624c378d721adc67e4c319862364c3a78d8498631d1c3aa8d869843308461b8c3121c6081c7c04c3783ce07f40fd8f86986307bc0f88f98984330848468f6703ea41e2610cc211eca080483f4c2d83ce07fc0fd910a984707bc0f99136984307ac0f48f6c983b079c0fe8f9281ef03dc08d4c19a2763e9c0fa90ec982b00349184c0b809a2d662d08864868f0d1c5ac835506962de25accb57069a319a1a3cc07068e0d4c5ac4c07869e0d0c1a88b88980b003c00f810e89d313bc2744bfb817608da5fbc1111046484a5fac07707292fce03b928297cf04540898a9c89d313a427b8b1e879b14cc25043bf879a0efc27045b18b6616c42704be1964613c47014bdf9a1634143a68d0697bb1674114886497a715241b04bd182263ce25e6c6bb14592f2613b91ba96a71b5c36c8d4a96931aac8cf49dd8a6a27725a3c21b02511ffe13b82368fbb1ffc3ee42c586520b125a1c8630f9d2ace1ce848107b52ab609992da870f0e1c086835695571e7c9884aa989fa179c1e949dd82261af44ee4aa78706188c20e4aa58b6a066a546c35906d1281e13480ee93fb17b424649fb8c0a077a4fbc5ff245d27c696492fa93df49a421a49dd85ca1d8a455c1231dce4c42441c799024121c6090879b024e1fee15082fc8f2f02540ef453f88fe112a217c3730a510eae1d5879682130424217853f0f2f311c6248747188914fe084842f07570eac62a874f18a10eae3aa874b18a5042621792c702121d7c375835d0756310c61c89ff188e2d2c62286b704761d0c606864d18662f5406980c506921b3481043ab8dd60d741d58c3f169230ec298823b0e86302c3268c3117a50eae1d5852d0dd60d74978853f189a08ec3a1864d186e118c96f453f8a5a1bac1ae853f04761d0c3268755186a30445ec84630fcd0426084875f955e2ad43aa8ab2821304245a583ab96a21d545a74109a596151408887fb021230e44ff8c4717fa306c622848f0a6a0ba436c80770d6e049c3ca8797039620a42e78871093a0eac37e41098ff6) (q (ReplayFast.packedGroup 6 0x157c8ed549f8aea15c41b993fca6bf15b41b8857106e64d7aa4ec00d0179526e0489496a933352c1a78cb0a92f01740665495878e0f140dd929b80a24a6a1c7c5ff03c50e361c7838d240a01142ca81baa9271a0c39e404d809a5162a48c0910199523e2b085630e41523607c8298a917029c7d154898142078aa43c16f02e608b2200c33f0c610ff61fe8501080152161f48528a9074494153911691130f1444454818b46105aa3fc1330e360c7aa3ec0c304d203b2a3dc5ff0c5551e6026810ea8ef132c26682dea8eb1a9439054738ac215bc3655471964e0ddc5854ef386ba3bcaa37c2db05c6045c14c546d841e515aa35c59f0096477a968c11125a151a63758742a8cf131c29454658d4e50d2a31c5990b3612caa30c5630ade18aaa2fcad506522bd2a2ec5470a51516e57d876315b551662ce8864a8af025405e54558bd63372910d2210f29514e1948d1aa8a351441a6835518f151466c383491961513e29d942d984a50b2a26d1d52499177632685dc851f03d414753238a7614a2984c53b24af4c8c5fc45dd904a4c2429183e90bba495aa25c35b23694f861a293e0a51b4a340dd544986924f2aa23cdad00ee29d2a22c46708de287aa21cd1900ee28c21e6c1050d760f32a20c481163950fe13d8368a87b0d741b4543b8c3e15ea946d28d01094d869b08694a8532bf4a148349159150a64ed8afd28522b22a1cc0c304ca03b297ec11125f950de1ad8368a51f0f6494783d6a86b168436554338896113c1ce848ca86349341a78ee8a85f152438d8ee1063d33fe35b86b919fd50b690284b28ff70acc3fd542b88ce294aa14c12d01860582a13c11101fe04749695425837e0bfa173c2e705d20bac66342e795ae0b9c573522f8c7648baa11c00d001e0332a10c3e1018a05749348430a3d314cc8f4541f82160434013541d8c2a185c6c5541b8ba6177c6175419a126308c8754ffba02e3fac0f78ffaa82f07842b08864a82b0dc424984e0a8273e9c24d8f54a8233d847a881ff1ea9503e0ba817105c15036268849505320b82a05d1312276126c82543d587b60f542ca91de810311c4236845714c901fe03f80010101502646f88e1004d4bb62b092eca7231bac37282968a6b1af429a52ff8136076a93dc4eb24f549562889254a4670a8c91952978a5a4a5a94ec2bb2721308e0f38c2297c313a45f0524d822a4bfa3b6c4f724990db61b6876ca4f3167c94e525b8a7a496a8fcc4eb24f120962a4882482fb059c0be484d82e62132410c17523f1128608284f10a5a128441091d52425127e272852d093d0fae226844b074a0faaa03c6e90dca30bc3fc874085f3124417c5405892214eca01c52924ab027492a4a0780ee281a8b2d16b1f6a0fec8b25141a22645040f4918aa803500448f86b71259500635d86b913214ffe0aa815326a54b6e19d813306b64b6a9fec7210a514fee82e9063053e40d29afc655089d3e369af8f8ca7f309f42f481b8a7ef05dc9a9820926b90c461888528a7eb4fcc87f81ff21c14fce0f381f322554fc69b2822ea5570d3495553efa262404411e9104a7db3e5c7df81ed1f094fae1b98371261d2aa61b7837115514f860968aaa9ddf4f843a887570af64f7c77753e989f64f9e29d84aca38313ec2564eef8af647044e08eef13714f9613491169ddf1524249802506e21b7c38684e1053213ec27e8015003a0214012810f11c222944968991118225b408884790a5a041403b92971dde0a8c1ca51c18af6009400e84cd09be046c9f389b90e1627042bd836f004a49b439f91c10532144c9f282daa38326e436891c0a7cf009400e811b06ba2702555caab02bd4f862bd93e1129e4f9c49b892313461e4c46c53e78af600949f0829927be267c1b786e313461d244d3835d0e7e0b7c16d8513099a1c1c38586d127cb12b40a381a506d14f862bd93df27c2267a96bc4fd25ad4f8e08d84e0a7c31c344d3874913454f7e3ac875313454f669b9862b0bf61cf2435c48110d54a7625483929d9f175c94e4ecd8b5e18042bd4eaf813627ea748c79f02c139ee7578e7b1d2207ec7354e7b83d239ea757ceab1cde07bc7444d23801a005c05e4c079d9a301c0fd82091d5d301e73782031cfd21a6025859b10d10d1e2a483471d9e4f6460383491a454f763ab8cb6921f243c488857aa7b7031464c53d98a923b3c603834717014f262a38e518186031c5d34e49a792392471d82091ca14f5e70a8e2127ab1d2c7114b47812a2d1a9e9c17502e60c82357c6af0af5182e305857aa6fb01649be4f1182d23c429e8c17303c215c40134e7b83ce39ea766cec31d5607fc73d4e4b812a076a26ac4d509ae13642638ecd1c954f3e75182051d6d4f369e68e431c9207ec71d53cda79a39bc1008e7aa79b07f41038eaaa79704b490953c9a792082c1038ec2a79339ec1068e7e9d9b082c766538383d64e0a9e3c42d14cd4f163a58afca78727043a789a2a78317d40e753bf8e9e32e29d3c5f30c353b3e2a4834716c64e9c6394ecb9d9e3b2c3928ec29d9f1ca43938ecea77b035c0544e5b84aa094c72d53bb91ce4ea29dcc58d0d421afa9dbc05727494ed602b8190a76717dc0e753b188de11642358da0a75f161433685a7260a05ea9d6c66d2757169c2e453a980b209749d253a7868a32029d2c5ad031d4e062fb9380868f) (ReplayFast.packedGroup 6 0x140413e93791b93370c24192fa939b14f4228846308ea37fc6e183e313130e041868145083d1bce3a7875516762a2c709852d0de61c3e3f38cbc8de71d3c3aa845108c611d46ff8dc307c60e748dc8447017e18dc65e8e9106921e943e5827d0bd61a743138109085709940df826081d71d54277842b0de61bac1ae87430c6e19340758a5f1ada37240628463154e3a42075c6eb06ba1d0c32680d30c9218dc39f85230a761d5438789cd14d6262c6ba89891636327c09692cd0222030c1a486230712057480e84250f4a120c05187891b4e01dc07549cd8eaa13bc37889cd018a2a9c7488afb022205749488505102a20c491c4e91825a05840ae834902222b1a4e6ca4713b2285c0968111069203244f789d107322952379c42b0eaa1bcc6b68d330ec633c2379c75500d21bcca898d3a8de71d5437880692602539c2778e91018a1bcc26584db0daa1b944e6920b1a56348499792d4a41703149058afb1ac601dc1cc92590ed9273624189cca4171d8c56d86f105d21fa407f93088de71d54a7386f100d24c0474880c509de27449058d2b15d6348403b812d02ba46c4379932ea4171bc406289d10eaa13bc98f8afb05d2358c03b920a93a314ec1c0830d090612ac0a2841f13a20f7c935531f8db20314034875509de1d8c94983450f461e948ea932f0fc6206c41893430c6e1d0c1b280d3263e0ba456d531f85a23ffc804824509063222980d301263d01a698784db00d14c7e2778a6b1aea2c6c23a812d1b4e0c3469d834505d203fc61e406980d24aca980c4631d23544451d442b8eaa13bc21586eb06ba1d0c31b864d1d221c3c52f84631b913a467488d751bd22c6c9808c9e9d234c7c0888afb13b22c94563812d018a4c441a48e90a63f4c7c5238d7d26225344418531f825a25ec986c0c51fb70574553c7a523aa206c418934292f704b453a8a1712830d24555470f86ba1bac3a1864d0c921cfc291851308a21c3c535898b131211d49668aa71b4d1c3e228835d0dd61d0c324873f0a46144c231845b1146229452a8aa7259910ae3aa94e70856297c6b68d3312fa25ec6e7812d068a2aac23184751b9236742a5c27d0bb910ae3aa94e7085628ec49f89411a42350c096854b262220c413e91d5261a538c0ae454b88c611d469d88251a5510ae3aa94e72a2a1c3c7ed84db261e10aca2393e088571b643aa84ef0a9610ac98f8b1a9fb71d54a8c806927c2543c0a380d328b6544406282e92a2e3f6c6be810519a901a623f8068aa1f10a4a879517148e35f40629311138b20c48ea827d138a058aa8bc2e90db213bc0969293068a2aac3d18a750f321f8c997876d05a2545c6d655198e1e1b643aa84ef08a2152c21580692a322c6a034c5230c9a112c98793eb0e8601a41b280cd0d360084a0d551985d21b645358d7508ea4a4c1a28da70f461e643f1876d05a2545e03881870bd609f40dc442b8a8a118c5238a75025a4a4c24787a10f46130c215850caa2b1d54a7395112a2a136c987951308c6511ea23945aaa2b544436c84ef25661cfc1a0836301a65434174951308c60314804816324d6401c241932f0a123ba4671551399f21d8c6ba5511945a1d8c523550f95f60d14a86530f87c611fc98753e19aea4f846f4544785d2136c26584ef2a2229d46be80c5025a46c4038950f288d544617484db09961b642778545091e14b49888395106201c48ea882925260e646b1950f8bd6120c1ed531f88a2136c2658a6b1aea11d49498da70f461e643b68071263d543657d89d9164a2c6c096846315554bd606192f4904b0f8c41251e985d647a2a85c3a309c12f1e5e387f8aa13501c39f55078b36477aa82c02f0b1205fa58fc377163d540e03881b8a4f31094027c04f24f154060dc81b10bbe2192a7fc82f0f8153f63cf93caa75f07ec9d754fb817e46e2a7cc17502e60c62a7bc59b0b3221daa7ac41f084653ce2cd862ca9e315a431643098bfe0c22a77c5730c5953b630693ed03f2081487051b1822246c40ae54eba43a0bfaa74c05d004d539e088811515d55396017817ea963358ca588d6ca54f4a9c20f52b1881e4ac2a71c0c51a7553868ec80eea9bf327c0628a16a9bb0e2425954db825a4aaaa6cc09307d9535e2678528a043032481049d18a46144c95c838913a1535631380bb084527462cc841c939b12ac1c086cb0b260f4a22ec45d08ca11dc57f445d939a11744e854d3960a2c5c22f89d6a9a34754a67c8152521533607f8e34a9970ddc69f4e059c0a30dc6845269818a0f8493454c9842a515aa63c1e524c9531619e815886bf1bac1af87449c0b30dc35d8e04a9870ad415182fca9831eec3c0526982c649a4a5d54bf8c120fb2a5ed1c30a5152ee22c8430a49711ac1f0924aa973134439e54a3a24a083c87c4cffa94633fc68743a186e20e821fec37507f952de3c380eca96b030c3c48a06a9671dfc3ba54b186ee35f2a57c471014e18541ff542184d603c225dc54507c2031422c942102ba12eca56c50d0f41482e1cc920a9dc33b8418d54a78b2217ba91dc513294d48be29281589dd3044461e923b054e3ba222bc457019248baa55c65b291204c429454a98ace15dc36554a78a4e056295ec55f25790af68b782bd2151415e82b909f228e0aac82f54a58aca15d436554a399fe1aec70554a183360e8c2dd844ea3b7))))) (q (q (q (ReplayFast.packedGroup 6 0x118c90492ba9a872ce43a58b369073118c0628c751062153498885051a86329c41c863d154d31d623191d5102a482439a8c74aa43030c06289130bb63282a8fc4f1022232e471389b9136e030c50087a523aa206c41893432a1e37244bd94c510a236fa9a1c63d08c64d0aa8ec74b137614c43a589bd1aaa32ec92691d51062153442884631b8225eca87551baa321d5c3a88b3aaa332ccc3a58b34aa2f545c3ab875108f24c447095517aa2a382c9858dbaaa2b14c43a588511b79544ea8987570ea237faa89cdf90e9637daa88d5110eae1d44545551195061d2c54253d5aa221d5c9ea55119c421d4471352358f0e141491a550f9bfa1d2c6fd54e395121d2c54354d7954e058aa68c35b067614f405d8744a98b14c42968e0ea97713ec25754b18c6e10c24a0c11110761e2c41a8799106247544a081268bb7151c1f1847f26e250c4a2d870f0bb6188c382859f083950c638f86472861516e00e802306e2033422452fd8bb61c12571d1d5241231a497e8ae2a41320548ea80c502c6058425f9208a88f04440b154318a8e0f8c23f94d70da5501e02494c88e8b1c6c0998549063e3b8417b84d10e894f8629e80bb0c52108c212838309154de6313842307ca522413c8232885f124c217534194ea127465353358c9a14fa997cdbb08f2295298fc8bf1b922c6a981c8c31b922c72980c0d71f914bee212842107c6122a97ad199221e07b489d52d58b3e109294cce9102b14a561f1844aa4f304cca62526f87c6535c227526b88f2118c69c525987c611fc211524b817e14fe1f1853e9b9312442a383e308fe4dc46e451a18a8e46828d9c54707c611fc9b891b30c461874387520b84f650da8f4c0c914d540761f1847d13113cd67858d929d2314f47484f0ba50e127465e4e918a4a04ec2124c7b9006211263ac463252131be06289ac95770d7455d4c53900a0df24d6d291097e10d24a0d427024121e663a924d1a3116a60618a06898714f405d8629046e168c21243e1825a057424e80bf07c1127609692f488630f8c23e92b681d703ac68e924d18f503ae0759293069231ba215c07701dd0f868dc8c8687bb1e948ea881b10624d04218436d84fa4bea130c6a7064107162a393710e1d06261a4842a8203149c291927902b103ae0969293279605840618aba80eb118c297854d1062475440a83e080171d3c3ac875501d62a0c7128b330222002c6c5833b0c6a0d6c11d86d5155a353c13f82e9286232d2005c0eb0eb21d545998a8309de04048ea883100163774039c52f2531002e3aa875901d62ccc541812d093a37dc08087a30f320444277800b00e636ec03b807482034f2c1a48cb480eb0f74093407387c604b423e89891c16250465a400b8eaa1d640758a83166604b424e8df707c626cc4d689af13621d3c712845108ea36ec8dc92b7131202fc31b86511c1632d40058d4f0dd60d7496688790706496c066400b822204b40ae87a50f961e8c3f187990692123c23a84ef0a8a1b64174876d09861fa4168807300ea03a4080818904c20db40e2800a893b04443ac875509de118c062815d0f461e948ea8799103620c4988854d1c16140429793791bba36ec18680ff1c6a0f761758d0e81d71d3c3aa84ef01d60f74545833b167612746ff8e911bca14bc237854d106a1e6413e8c5300e201dc6e184810bd616a41eb869d09f2541c02881ba9d23151c3aa874f067627044df81330a7a0f8c23f937112f6370c23a807718a61e6441a93111c2612446e4d36f2979314e3b68b411aad25ee23f83e326e2151c1ce92610e1e188c1c191b28e1f15ec8e18f34893b04443aa874f09de118c062849d1bca14bc4e2854c893b118c08887550e9e13bc74885050a9a20c48ea881504fa4a4493786371b910f76075875509de08ec19d863506b6512ca738aad0daa18dc326827f07ba127469d8b1b193e0ba4a18449d88c6031424e8aa710620574379c5050a990f76a7389d91476285c53582e9069e032416783dd02c5127606291d5102a058c99a929081d71d3c3aa80eb0a5e127429d86f315162cec618846f0e1d1bce29784ef0de6291c57d895b12b211bc088854d106220d413e91d5102a1e644bd8d750c9a152c6b180770eda34844e6c6eb06ba1d0a4bdc95912b6492c06292911ac6058c31b84f90bd60d043a1869529ee501a379c52f025a1bcc237854d1062475440a9293139a0f861f080c525291bce29788a3114a2764379846708aa29542a58a6a8de71f9c50b449d81d61d3c3aa849d1676384c08891e91a2d127629783ef0eaa13bc3798a4715f6256c4ac8d7d08de15344188833106a09f48ea88150b9e20443cc897b1aea152ca588d63093a01dc37a8f0a92f704441f7924b018a49c49488d6302c60e5c31b85eb06821d0c34d84cb0dd652541ec8c531a411bce297812d12f61bcc237854d1062475494989cd939a0444a738b1b0dd60d7498149cd82ba057c061834118e21bac9818c9e8de7228c4528a6b0a96295423386f292f704b429783e108aa153441891d5102a1bcc06294bb097e0572379c9d9022225ea075c74f0eaa13bc0758a8b167630c46f28111025a1bcc4e68e911bfe0f8c23f89891b8601dc80e87a327960d2465e501d8f32049c1758d16931314f44c44e9182221d3c3aa84ef018a05743d291d5154e206c41886372472) (ReplayFast.packedGroup 6 0x3272496c5bb05a9220e2318409273121f638d929e90471024418479587320f723c3c627084910262319208867b18dc925419982660cf49b4410d955a04340cc84090bb7549459d440983320434099853d00162cec59b9523021a276419d800b166e2304099853d08124c7ca988b090732031427683dd1682539c575835302c50c76082929683330664086892d00164f5418e86e325ae0cec1ac94f92a2213c408881330a7a208c03b85db0f0e545c3ca8e128f0f270403b84750dc613c4088849109f63c4c38586c50b8649f4a89854707c614a438f8ece8bb75444411807706760d64a7c84f1022204cc29e87510f0e544c2a383e30bb6545c7058795906a041444145db93661b8c24884fb0a521c2c38f871d1d9d0c760cc951109e20444086892d10fa24fc6ab8e2505ca11e42ed84f102220c3480e80ff2a26048c06287950f32475441a831d02b924fe27881110ea2353c17286db06a624fc7058105024630f43ca850b0f5e31d439b94b12a2524fe2788111061a407407f9513024631d43ca487d83325444278810d125a208c03b887d1aae49443ca91d5249a32f2455c53d02b2103c256487d80ee13c408887511a9e0b94928887d17e9208e6dd87511b85176e709810511551506278811106aa250a204c409028e0c3218ec5052471066619d8b410a82002c29e8133021a0664496831d0906179c55484fd0bb60f8c4bd8ab324a60084a4b45db89e2044406985db14d629d45458a3b142e04141a982e50192488409145db89e204442ed82e5127e37fc6f48c9f020a208c500493f818a118c80445db89e204446ab88391a750c762a0800b0a7a04cc086819909e224b418e896f127e262445185da931313c4088807717ea141429691b10186329a49fc2e5127e176a4b7c11114aa34ac6d68c89249a0b9408288228a83002c29e8133021a0cec0cc840916821502349c47500ee3be479244098266120c18683871312042c29193d308111506248853d02660434496831d0a8e0f8c23f943126e24dbc294871d0a82516c4878dc90036008400988a3127e0214066807701860b94771454192d625b46e4431d867614f418e8a8b1aae370c6ff82e50a810c7627881110d2625bc5358c9f1a7611d403b80c305ca0c741ca496f89e2044422d87871476285c1a989438c7a0324a6b47878732116c278811100ee031463a854125060f743c394268d2729546958c891b4e0314231863d154e49322a0c4f1022201dc5fa80c5063b14148d84199aa3e538a086caad021a1d2c2988757026614f40cc8b35164e0cec27289db063a2d04576431d918623142a08b0b12f62c74231831d0a991506428831d906247549268ac8833304343a58757125a002c08881991c46383408286bd24f6544494b807100ee11442318dbd2a2613f42f6878c833304343a58531125a04cc29e800b0676066418e8b4112850c7608885310a6a26544c98a7717ea36bc241897b1bd6031423180d320110666708810513ba2d046aa410d955a06643a585310eae24b4099853d00162cd459c88c511864c0c19d89db08c60c740a2810d021610243498b0b15da04541c4440989f6120c2f383812a650e2623180c509da21441cc883107ba20542a0431d89f60cec46188c5092204cc29e815926d252ec8e08ab70d8e103c204832d1d7a5504a5e4199955a0c743a58757026614f4005833b06b20e240a2810d02162d0471189b509f61b8c789870b06d21b141ac94f91d9e069413b871f05b6066418f438986761d2c3ab81330a7a05649b4830d01462d04a888c4f1b7a545423a883b287232da18ec4f102221d2c2988757125a002ca6e80ff063a54446a882e502461e6441a9515247240742318df8863b002c496811129ba042c0a280ff067613c43a58531026614f4a8e84fb063a148c4a181230f3220d491c8451083e26241b784a90712469c8e188a710a225ba4a1c2e512862b8a18ec0ff09e204449e98ae302461e543cc91d5106a48e48d2831d0682058c2ed952129a229b28d2d19f234a15d42558dc91b52295c22d8a6c9b5321442318da895c713c41728a3d0bb609f469e836908c60d042a68ae310615476278951d29c5537619d874b0a621d5c099853d02b24da418680b929ba54f4a9f95111aa254ec6de55418ba254d2a9fc27d0bd24a32a9ec74b0a62538c6e08d552a7711d403b82e5072954e62d086d0aa6f08147b654398f1650e2a9ac6e10e151a4e27d83590dc63c4c1b4870b09521a3c3498420aa670f4c92d83a0aa63276423a8b08aa5f009400a810eaa5b03e4a3c552b8b2e105a2a9c5d50e15066624884a90d8e1b148d281990a2e154c2124199885e14a41f383e5033154a618082e2aa4f166436854dd96b2537443254d1819228626fac37306de1092534cdf508f229a279bcf37024d4d0e24b8495052d4c2e2ac94ba925b24b4556c23b0c6a1b945564d1195021d5c5434aad86760d6c55681330a7a53448cf8158925b24b456e874b15b524b649689c59262345c3ab8d1092631d443a58d0e925b13c4088833b026614f44968c65145e345c0618531138a24bc498854d10a2118c672897b19f524b627881110e9628b4631892b125a030c50087a523aa206c418934319f237244bd8d032616338aa92c7510e962ccaa91c74b13b22b1c59288bf06aa139429685db1636)) (q (ReplayFast.packedGroup 6 0x176424183d91b124f840388c1104d603ba1c0c111024e043429e800b1ac225bc23a8851071220c441a883b1ae647543cc878b131203fc0348d8907024b4c077833f04d630421c0c0c318f90c369458742824f049c1c5830d166a1d5c59d430d89e204441c5812712ba04b41d0830d070205743d091d50b9e20c42a084791c4a38348fc89c4870302fc06291b92a250c3600593d509fa13c4088830d203a0e0407f9513018a118c0ae87a307ba1e641cb812100e22c721d0c00b07164f542788111024e2574086853d074201dc1dd9517106a1e6409083df1c2604144e243df82221d5c706927b13890eee1d08077187a13c408884fb138a0f7c3d191d510221e64418812124a248e407f85312382355c1ba86e3242a0eea1efc49d27ba3cd21d0cdc30eae36f21c5c38b024e0e84593852d00162ce44ae8b3b07be214458587db091f2bb43c98adc87bf043441891d528510e86278838b024e25742578483074213f42f387db15520f7c8ea88310a82118c24783e326e246e429f8ab310d60174a4b8383003e00842bd811b092a1b74912448f8fb634f46ff879319f50f7e24e929318e50e86241838b024e2574096853d001615147138e11298a1c4c24786d50f421e948ea850d0f9620c41ef854108c6543c8dc8431017e18dc1d08cba8dab127465d44af89e212bc3d091d50b9e20c42a084751b8636bc8fc8ce48a834c442a685311c2512be088849d191632a4785807724f631921c5c12712ba002c1c58b3909f62cec56e87931bd62bb21c5c12712ba002c278838b0222120c1e9901d137625ec8d7838687170444248810d0a7a002c1c584fb095e0f8c23f937126de14fc2a087a10ece1fec39091a1027204eca5d91c108461ac41b7860d0af624bc4df83290a621c4c3974541825a1274949815d017e244a257c4f1095e475441885410a6236a42a645419b861e546ff44af822204b4949815d018a37ac69e438b9c4e370429884750fce32ea19ec34d025a031423192ab26d60f72093c4af0e9625741a68715021a049ca928541164a0cf43ed8aeb29ce4a4c36d950d0f5210c444286370e6d0cf6296834d0e2a04b45849531071621445558b1b106213048ea87af0e6e0cf40b045418e96049c45f88c12a4a12bc4ae83d309f62c241c58b1b07c611fc9b8936f0a7e15042bd438b89da04b43ca92aa824f12bc3a5895d0ea24a1c3d087a30fda1e6409386d51c160e2c49846d5a50e1e8c3cc87a10fda13c4088874b069a1c543a8812d09f624c443880771b7624fc27cc5ed2405049e4ae92870f522214257834d0e2a049c27c8839086218dc39b86d50f8520e63ed92870f461e643d087ed09e204443a5883908c637a41c58cf890734754418874b262220e46f444f992ba12bc093928723aa20c43d187990f421fb427881110e960d3438a812d09f211d403b931110e2340a27cd2870f461e643d087ed1b5a338c1c5c4f1069a1c5409681050942530c71a4131a3aa20c409884750f2a4c446f441319b4e13e46d641278e96043429e849107a6049c1f1847f26e24dbc4ee853f0ff61c848d08131027204ec8e0842306de0e2c31394590af607844b588f308ea3e323fdc4fb0a831b1436e87068a7f11fc1f1853d0c3a191c93084230a7e0e9405a80cc824f4a1c3d187990f421fb427881110e960d3438a812d0a8201dc3ca812702421fec67c454187a61d2c6d384630a823222369c4ed0f2913e62319310895f1d2c4ae834d0e2a04b429e800b0a8a4f546a189b7022213c494387a10f461e948ea87990f9620c42578dbf09060e1c70794c5091e4c44286846307be543c8dc8431197202fc31b83a183125354084438787020e1c18684f924b603fc08583a1188a0482257c7a9110a475441887a30f322044278811100164f543a5853d08ea01dc42881270242531407f84910f2a543c23f936f095e2d0409e92b9234112be25784b309920dd436983b70c6e12f439b4b41a6de11fc68986cb05660a84353914e8f2b11d4062879492bb04340058c751b222d046b28d9309fa25744af8afd0eae363424185e707a635fc64e931108c637e46bb4c9d9066173c8fc8cd69683043463a8afd168236343ab8d92968301dc23a84f1022204340058d911b2614c4428838917ea20cc6bb85cf193a2d046bf4c9d8a7a277466b894105ca02fc061891298eb04343a58afb0e961d440868d8b021a1d443a58d2b0222327469d87db09062aa42f384fd0e9635f44ac8d2106a631d4418931108c635d46fcc3e326e210c44358647070615ec36e87c298eb1d2c8ea8c7502c653ec6ba4d3b87a6362a695c10d1a561d2c0888d631afa11d469d93109a571d2c3a8810d1b16327427d84f102221d2c0868d6319aa01dc69587a30f3249446908deb8dc64aa269dc83123aa34ae5008c7e993b1d2c086800b1b1d30f623c84751b792d0666b91f91b252c762f683d895c71a9c3684ab788f2118c6b84aad88f211d46af4873899221ca535cd5b1ac647e46654913a6de0f8c23f937109f614fc323945b122631cc2bd86c51e250f4e27d84830bce0e0443983d293bb11fc1f184910a7a051c09e814b29764684211861d28e9265603b879a9327118c23a8d5892f725ec6fe92871631262657c896f022213c4090497b818a04b4955815d02222ce24b7cd6100ee2be24a1c0c50186) (q (ReplayFast.packedGroup 6 0x4c22d8c71b0e79152e082837c814b0dac3dc87bf10061d843bc837b014a01ea2a0c011001e0c0c10981e10ade0a6229fc02b0afe0fec1f0c3b106f50f4e185865a872f47d414a80190ad6066a1c3d05f20c60afc81743818c12077a0c4c5e10baa30ba098c16302c212e43794101902a475463740f181e201a4093810108c611d423c81888203043403480f102022bc40938b1b0a6204c4428875703132bfc93f8b16826320c48ea849d157d040609386df01ee20c498880c500d2043429e8101026204b40b086d3024218dc3a1835d03122c04592927f0eae2c820c4c6df09f61c2c2f68b0915c21e4c567413195f62bcc298875710a22bdc1e98aee82031b7c1a0873f0e861c5c31b8101025a0d24090815d097215342988ac682431e94553881b096a10d2080d311116622c457d8af30a1a1fe43ab8af681ef03148ea881524120d043a18637135903c6034800b16320314231810d15f204b40938b370a6203c45628349093a48249b588310eae0f749888851166212e459189d1160d03c600586eb15d21e4c56c40eb803600840664069824e01a436f92d7024e01a4098839702220434075845108ea11e4556932f190e259c1f087a50f9603c41ae8d290f26337a078c0c30dbe0f8ca2d83970a7a1cfc3a187170e3218dc961838703121434080810881d7049c0348131072e1b7c1f18549022213c429e80eb025a03c41a0835d06c64f2c55587a30f4a47543cc8789106248e429881210e7a147c293853f0a8213ec286870b070216cc227844709f61c2c2d888ab00ca03da29fcc8918e201dc9288c62824303ac07883412796475441892390a621e943e58789022204b4555836306ca049c0348131072e0f8c29e86370c9e194409085630a1a130c29f810901860622090c6510c9e04842a585a912da25ac6d687fb0af5152e70589b3135e1fec9614121921e1fec65340f181d6049c0348131072e1b7c29e873f0e861c5c38c865101e248e4988853102421e943c4853f070214342a0ce0b0b5236b21c0c7190e2e0e042d4896b1ddd14fe487850d194d0486a2493410a1a243a078c127026201a436f87430ca21cfc0758397022213c429e8831106a47543cc944901e2048428687571912329c63180771e6e0c72080c53d017618a421281010b2a1c12286c6c70a19048638c87170eae243a078c6df0e86194439f85270a92044429e8c87196a242c4848077024203fc9858ca524f6317a075c12700d204c41cb811109e2043429e80f106820d741b1853f0a9a20c441a883b23aa1e643c5921310f203ac09580770b52048407f815926d2028ca108bca8a7f0444282853102be31fc6c58d63296a1e92078c12700d204c41cb86df0a92043429e873f0e86149c38b87190ca203c4298852d12b2256c6be8559185e143627d885e8a073bbc4d545018a4a495226fc609291112be169830b03261f5c0f1443389d64bba213c6eb259903c691c883b0f16043421384330af63b3c41d878b1066173c29e870b0e0a13ec2cc859f14d64bec03b80a3029603c41318368886725444a385a911f5109e4a989490b5223f21cbc6df261e4cd495984c906e20e9438b80cd0042156c3854131824e01a436f92d702610e064d789b3185d04c61c091d510621e943c4813109e20e5c1ef854d0a6237dc6d385a9193d0e5e8ea8831018a118c3ca8aa70a9a14c46dd863b19110e06098812700d21b7c088810d070204b424e9293279605741a080c50e861cfc38c839687bf11e423a8da2872f31a432b85af0b76109c38543878a7a0cfc0a594f4870753cc20f4381956e0e046ba87571ae104c6093806909e2043493f83830f4a1f2c1c3813108c611d46d3839706ba34943c98cda872f320c061896312c21b7c3a1873f0c6e19242918189185e305c19f827b098504c608684f1024e01a493f8383070e04b48ea88310f461e643d087ed022215342818531026213ec3fd8397193e369c67c8349074301dc4384397a3aa20c42a685310f2a25ac4b6855b25450e1e8ea8831132615342988d750f2a358a1c1c12700d249fc36f8111021a14f41c1812d093a4f2c0ae8341018a1cfc6418c9f1202240c38b80770ab6316c951927b09f6325a1c1c4f113260e046ba8d5918ee14c403b8851018620ec4a0878b067e03bc1328c0887030444062815d02c614141a092390e8620c431b94ce80d313c4088812700160e040968383070e40748dc8069298a02fc0ae87a123aa173c418854d08f2388470491f91a190e1e1c0800b072e0e1c1d0846314d10e868ea88310f4a206c91c85010a6238846fd80c5086632e21c3c00b07020e5c8ea88310f461e643d085cf070613c40888483074215342318dfb130a0e1c6f391f919ed0e862788531298a26dc1c3439782220e5a1c1c381024e002c1d0806907060f7c3d291d50f1220c491c85311b7e38842d48cb887bf127465983bb8eae32e21d0c111072e475441883a11b4a37ec29888508743475441884f108c61e5491c85311b7d0e5e096894302b90e0e23c84751b710e062788127021a002c6c7853107020e5c6b9838308c64a821cbc95712aa152c1c5c7571b110e0e4ab895509e204442a4853d1ae60314231815d02c615340958341106220ec40a878b24e24a441cb86370e821d0c28f85230e2e1c6426584df0dd61ba4377838325ba) (ReplayFast.packedGroup 6 0xd3c4d64d3b8a7a1072456c6df15e222b439f4bff97da2ffc6078793169934e68639001049e438a698c18705a134ae29c8dc89a53030c4ff4c4b98961d5462148ef91d223bc3aa88f291e323ac47a875511e1307e24092b6980330045fe87551805209660f8c2b104a30d263dcc7b180230445a7879318a131ee63d8bfd169630343f08c4698f71d546098c030ec62d42335c5910d0218b22e2c055076201ec96485cc86f7160c1d6866b06f631ec2e24d258bf21a149224d1d8f5e034a67fc40f111133ee2ca928499f316ac02c824f0a89337e08e802d00f9336e2d585c9272a477264fc1e5193d331e179829a85e31fac17846d58b560ec401885870daa3c4430a93968fb300ec3ec48b183ca21d207ac0f51161327e2cb85e4931f0f1c04246bf8b1a0ec44c787b10f6a219c41686bf0aae172a612c04b072230948ef4c9d8b56151264bc5ab276932260d587049907172c964807c98ef16840f284fb10ca31d629d933a98df51cc3194c698b3a105ca274c6798f6173262dc41716b21b443ca84a326750c1e18386ad05311b0624d803b01ea1a8415786c089f313f427c4c45a58a05f261ec39908be10d260bc74b14590c36633830c97ef17b460b4b7d8c7a1cda0b0c0c306aa0582573c49d08de4a8251bc10517ed24e630183ec85cf0b9c51b4913a43a2c9a173cd4f05ce24e46a842e79a8a2df457382e706820d6c68e93cb23aa20c44c480691a610b9e6a78b7d15ce044449c8d51122635045738cc70a6a49ec17380771a9a4b8c694493b89fa1c2a49cc74b1a89244e29d8939127615244898d4d09f61b7c5788c3d0e7e19442938559185e21dc2ca8702987b2df469c80c515ce04443868af11a8a347431b84f124d604b47ed4c238d4a14a21a5c34b0c7a1c5439b4c1789fa0f6a604c4410cb12f360ba817105b50f862c183e09797155c0c840078b5a17dc12880069513442486a824f202915160c793950b8d141e544874b14f510de3d2881b0f4615141cc80c90a0e10da35cc29f22c51ade35c86b696db2da41bb8b6c975b125414c46b78d6e2dd2494d40112511ae635c8bc10d7a2eb235cc6b90d762eba5e1c3b1179d1ade35b8b6c968353642944b3f83f241e259cc55f29e129de8eb8a7713a5263e2c694e49253263c49486bd13712c8e67f8e211a1a1af47044b19a37e10e41f64a778d6e2f3253ac23b0c9e4d3439e4a7394e630b461190e294e7423485981ed20fd1a263448b1894e31d1c6574a638ea632ba42cc6fb14c50e1e3a48cae857b0e1c42c82bc857f0afc84b42a985521f5a537ca6f05460ae484c4a6fa13e0ab48a34a638dee4652527c0f9233e0d6414c4a3f8a920d7437584e10a3e1cfa4f7c39908be03144f74445888a034a519c02d0b020ec424d837d18f6172a512c2450c85283e37182de93c7185c3088c3a93a7274c5398a750eaa29ba4e9ca6f13a61c3459c49d393a629c453a875714dd274e4f18a3313a60d745a08a7693a729d45078a3f144a28cc3ed8a4f13a62c8c53b49d395e2274c537864d0a622cfc5314a259466289451f8a7313c629d436686b90e8e1d4c53b8a7106ba51a43268a0f14c6034c1a4902096732ce453b4a33947e278c5198a250f2629d25a0ca6f16731d2c53a4b278e260caca124b238e9629ba58ed2430af52c662ad8717253d2c5e24a92c2960f044c17481229603188c2bd4aff8b221c12579c26f0fa21eec9d44af18dbe1d0a305c493092a147428f860a8d87162c3614ae18b2a0e4a403c3f3075e0dea361c49b0fb2201c361447b8cca10b423d4ac58d3e12643674abfa77605fa55bcbb5176e1d1c5dc4aad965e2cb43a38b2a954f4bc46a14a6b94d61d3c3aa8a8a94d729fc3a38a7c94d34d4c9ae820d03ee3d92503c667274d277633293a693a3274401c803d20c92746818803b215926ee2c682c3007205fa4dbc58502fd22c616588b0800f063c00381ce935b032408a81629357193479e92f8932713d479d49898a5e11bc91c4985818a0404a5b410781ea041a4bdc961251e12324b7c023002a02f24b5c021002602f24b3c59f2509258627e848c92bb164c37f86ca87d30fa422749558eae2f024a8cbc30e962f024a4c94f126e267c4d189230fc223624a1c7531b0125065d98753176d24fe5e08bb50eae2eea498c9131a9124be04d81e292271d543a98d4491fb1d645de40eda6aa03b247dc1bb036601840cd48b1862a1dc49da8557051922ae2c183b100fe4dec1bd48818eaa1d1c3a98e1890f31d3c3aa8d1690bf1a9c14a483b8a7a0f8c23f94d48ddf015401580d700f51b562c18f1106f6200c3dc454b8b1e1eb4401854b02fd12e637786d4877312e425f83b89073181c0f047d78fae42748a982b122991f5e3eb90b7053e45ba3ebc29d054a42a21efc46307bd1f2e1ae86eb09f64c1a3d7c44708960e9406647958da24704365476784260c0c2a08299003e505a397c0590486063a379d02f055e42a2377c6ef0de607ec0fe8fca8de71bbc7d1820726cd1bbe104820b03fe3e6236ac6d50dde3d9c10693668ddf080ca9b46d5a1263dd410090b285a31b6c168464f8c0e077231dd4711629182624884950da1178623b8a06885711d421545d588de4a84926450b84761bac0f186070e7913060b18161097e1304284850b086e220439b45b388c6102409081319062)))) (q (q (ReplayFast.packedGroup 6 0xcf40ae899f137222643a589bd139a18dc3a188a0867b223c4d187131172222c3b5812d11321e1c90987a10fda0cf44bb85370976227219ec33d024a2c9c483488f80161daa445d3df133a15c42ba85790ada15943aa8eef13651e1e1a489068ed723643aa88e08d274f0c3a38a0287bb441c87481fb21050cf629e836f06e602ec3c3415d8d26223c1ee8015003a222c042889902ba118c19e82f30ae2008c2b681e3115e1dac063819b112d1a4e17983dd067a0574445888f0dbe1524a0a84fb002a0074042889908c615b43b5819b27f2122c49288d50d2614b446887e711fd1dae36f8575004a0d743b548978046007406885710ada4fe424586571ff23fc41289024911f0cf436f888f099a1c2c2f49338911f009400e89cd0235222e971833c8e8713c4231812d261905761ee833d113222e436f8549002a15b400e88d9025a057431b89cd0e861e2c1a084fd120e066c042896502ca4fe44ce415d91b222e4088812d018a05743d2881b0ae215d42bc856d0aca222c61e89650fb6258a445c8b911b2044409689370f160d1427e89ef12c90e86460807712d90cf644c83dd11160cf43a5892311721c541ee88990ae215d42bc856d0aca3bbc4ce88d9025a0d34088879329b624dc3d087a30fb61fb43cc896509ea0e8219ec9a311320f7444588c1067a14bc4be888d824e25a219ec4f1002a0094011801d067a5022445c8c5134e27042318531247220c48ea88e5025a4b421eecaa91152222c44c888d113a15c42ba85790ada159453486df09e21f0c4478897289203241cc845b07b91bce469905d05460ab437948d59266264446a8793123d2aa64c6889c94d33bbc44f498d8e96229246dc5710aea15e42b685651dde236a492c5710aea15e42b685651249262e09293f714d1261e5a7908f210207ac7b7498389ae1c1a492ceef12490afe3eb8983057e29ba4c1c7d7056a29ba4c0c141243525a600a802500460074a0444bb822212ea4b1ceef1339253603b896892070dbc1b98d3a9133262c44c89870eaa2602469d05d27f60a8415590a8913326044c588d3116a22644c148b58aea15e42b285710ada3bba44cc8990e1a1d2c4c648998a62240c4a688b50fce1144554896308ea226228cc51f0a3213825a8c5f30b1218648ff938e969f2d3c0fe81f121c92d3e7cd81e71f112d362ff91ce969703146504ab59ed63e140f98fbe81db03b42a64ab1a6aa10aa557c33b06312a96105908a94e30bac9334a05a2521bdc8a14a038eaa269a4ffc4d709a2053c09e922a93e31bec89649118c4a50ea47ac5a115c523ce3a58c6491e33e5c7b581e71f0923be048949d262523b64748cb114e232b2475c5e90d290a4e149885f17f123a6474874b277d23a665d8755197923263a58910918f06c455281ba904f17a434e48258a52101493245e189ea3bf20b2c111018617840b2481da6762d6240cc17102de06ca40bc4db0dba498a369c3d1091904c606286d3081204c22e8c6e10dba0eae34e92e90d35049609285d10756205c3a58757189d205e62a875118990eae09283aa8ba304946248c470e92310c1d5c3ab251217a413e85d10f971c2c37186e10dba23ec2d08b5918ea1b423b5c29905bd17868ec85e08ebf11d43f345d5a3fe05f2092c125093204221f0c4fb243d04960928c3f11e623d41f08c510dbe13ec1d386c50e161b1c5f888ad0ab6313438687cb1826300c14a8bdb05020d9455a8a0505ca4f921f0c12516a2002c1f044ad8a5e17521f0c125188d0bf601883e0824b04944f88c4b04fa12b45a584ad17aa04944f88c4b0ebe23bc4788d2902221a246068713069204b40b287a10fda1dac1ae86eb287a16cc192856302120bf413f82df099a051c984476b98f62faa344c33b286d12b60928755095a280a2d9c35d28d2192421344ad824a1d7c3aa89f1189614c45a78bd909e216cc0618c1125ee1f9c8ea8831104904960928757095a205c3b588c711921a245a6476b8dbe1daa40bc4ad024a1d5c40b881904fa2ac240cc75704fa0d745e6870d17ae303c476834927961f2c3d08c3b0b9e47e45f64817824a12b4386875704fa2ffa256c6df095a1dae38585d189f60422256c76b0ba2164c38086df06ba2f3439f88ad06d2144c1b78109028e12b23c5c01d004a046ca0a45d1824a1c343ab85d08ed71b7c1d381088ba317a45ff41258dbe23a44758aaf024a0e9c3828c390bc6175c3868427181a2ff45f582c58d7a04148fc82e5058910d61ae82e2824b2abc36f89ff024a01dc21a41258dbe049421ad2d7183504962e88bd5155e27fc092870d181a23ac47486df0a9230d439f85130a4e10d461986510ab2042221acc4308ee2f5431b8399018e10d440e878b0bc11746092863713fe2abc5ea86df0f86193460d8c3309ea2fac1cc80c708be10d440b88190b9e20448fc91e31872170c0c4c4fb0e1503be03b8399018e117c07791e1086904964ff8aaf11d623a4578929f0312306c27a80770ba230bc5f586c7187204148fc88270ed604941ae8bfc8ba32f5455789ff15e21b7c2d88c0d11d223ac94f8189183630d438b855f0ba234f638584fb0da130d61a08c4308ee2d2c09685a923b2484a0c4c6df09fa06243854c018da213ec2eb870a8b67030c11d835b236a300431b864d069e16cc61a482595ce118c4288824935b) (ReplayFast.packedGroup 6 0xa6c1808e8f05e61ec43fa857d1d0e07ec197457d86ca0022020c0411c7a0bd43d887eb0f560c5417681451cc22f7c08e8e2b17d6394c02c923d03163a6412181af1d0d0106004857d0b1a0c9405185210922125c28781590082043a2c6c3631d1d15f6004818702ee0d940d84557846a04922a7c1471cc10f2e45781451cc10bd617a857d0b1a182474f4009830e124426884d305c63a4c166828900121ee43d683cb0b1e16242c28e951d363a644348e3d272607940fe8e870d1e0b9c318866b081a3a743378e96879700243dc87ad09a2134c0c382e305120bd60bf8039006a0a3673081451c79002626884d3030e0b8c1448e93059a124400487710f560a3491e81911d32153c0bf803d005e3a541e58e2a851b1244000805702fe26dc715858f1d320f2c74a428b80b209640c54289853e4d0c74540099d260b34004818d04820a2c743400985123a3c74982cd0aae0bd4745828d0012062c12083671d0d0bd626884d3030e0b8c9a1428b85120d9c74742899d260b3426884d3030e0b8c290851f092a125c19282b1063e0a6c74582f505120a2c0048bca97d700fc2498497012253a25efc4d109a605d40b8940f1d163a0448bc2cb122d2f6e5ec8e7d03ee39a25ecc20903de3a6a5ebce63023a38ba5eac4c528cd11ee06f83f308f52f4e2d693a9179b53fc3214b4f83d23f2a593c1e503da105c7a94b07960e2c9c7c081f71f312c9e10681f921c52c1e7d190eb03ea44da554d4ed27da07ac87f4a75a9da44aa537ca6f03fa08140f5908494df29a47ba81e71f1d29a60f681ff1ec9280e0fe82051cf91ae615c86b893ef210c42283150efe48f400080ae93df166430449cf8abe158432a49c188ea11e46cc49b589224c8a4c8c01d004603324c6c4e50959139e2738f3e92ff14f4953447192fe11c42368a5092ff292c23c8d96922b136c39d84468faf14f421142bd857a245494e9031057241b2154c2a914de1f5a15fc019003e0332154c2a9057d25c6682931b1a0d245615e929d05620ad481a490b856e40f240fc17d0666460a0e7c5f704a2073a402c5f704a2022c0e7d3b71e12073a188c313062111ee40383af100a207c23d49079f9a42d4105919691e3504c7ce48c991e2232484581eb20f923260fe81f121c122d6a6f80c323d11d963b2807506e60dc4011801d116a245432680cd089d22d646489068ecb22d4485437d87620df2198c2ef06620b1c66340d18122110403380d08d8715fc2d3876524be1722345c68b246100ee01d86c2915700c4455454b8072152a44bc03d112d25b627b8b068d83026ca4b458b8b161b020adc4f502b504c622f813092d31bac53a48078b0e201a4b2c2ad2771244e24b8912921f008c48748dd8b1e2372182c1ed0609258e10b89f68cd717e433547d98b161f624aec6a312b924361b9890c92bf4d7c03a45018a3a1402184c2190611028605094be870302841c0450d8a7214324add3eb00e9252e1728ee8928b1814a55493d8a8e49ba22ec45d29a524cea4a838c924b124ca4f491f826e50ba489c4d32819243e01092d8921b516c03a48ff89e238d246ec03d06fd236e3ab8c6280d72f4c0cd806b239523562af856b0dc23002469c56903351e9e24187a691a304b424e88bd8692244a25cc4b91179233e81b81f11ea922f611b81249167161401c9305039122be08e807c913314f429d91de912f163c96f817c911f11ac23b861a860b08f404693c081f70c1407d8b44911b27145ef488b996a317c6528ac318820b9a3b5d0a7040a3daa3b1d02b1ea240cc10281248ca711545334639939e27545948471161d13067ac8f6305463d5a25dc589271d0e261c490dd04963fca1c4c2450486409a19ec33d048a090c7a7433d9efe092c7a242c985922b2a0aec26f242e063207bc3b10b06314c3e840c98ec62eda03ac0c900ea002c07b833b00ea15d401289a30e8e269c1ad823b2649056e22f8bf2820307ac87c40f780ea05744a7875512b503263b5807580ea04040ae894f01921c344d340c982b601d40ae894f01ee1c4446c8899067a0d041ac8907126e032408a86db24821cda19ec07502b61cc446c88990ae2008c2b6801d019e227406289070cba0d5480f415b80ea226431e890681ef268c03ac33d0202057444c84c1097601d40ad895b119e1d2c07b415b8e1a15c42b6865c80eb118c2b885750ada159403a88e112b621f44e08121121d01d63a58075119e21f447240758a6203dc43e897f122a01d420488311312231203ac34f128a1f6c4b884ed0712056c03a40f788c6252c4af86df01ee20c44c488b2897705742b885750af215b42b284bb0912007401180cf113213042b8856d0e1a194c31c80c511b518e623185710aea15e42b68565204a3bbc31c89b48f0f1d2c4da44c182ba2254386898d11510486064863d06aa0484260433d82020cf445287870e1a1d2c45446398c721d2c4d9433d8f0e0cf408688e50e9622323c3c15d112a03c446744bb9dde254a1afc53923810cf638d854906e6124c09992ce8203237444c815d12ae267c45088bd020226f43a589b8820304cc23185490e3610bc295923910620404204863706be24f41a7890c82bb0cf40ae88dd067a057425d88bc8e87045455544bb82ba0cf44dc899f0a62226427884bb127a4a4c8ea88310a9a118c45044bb8222)) (q (ReplayFast.packedGroup 6 0x1512267c5930e150f2e2d08c2e871b093c12b90d88707431c12e9138866308b46108124865f167498b4321845e29cc09242ed870618c2169c49717590a3614091468513092c1384109848a0422118c7250c31084e0b984950926084a112c51d0922143c94d8861078a108a109c5ff235107261098124831b005c32d417785a64732084c2cb0b5a0632016c5f7005a19b42d387c9105e190207ac51f297100d611f9380805b08fc9d94009801239a401a81ad02ee002473481c91d3e3a6474686f9005a3a1c26284d10e12042471e80f51d2a1474287859d1d36109410283fb030630aa0bbc0091cd205dc01a81c91d3e3a6474686f9098a134438481091c7a03d474a80430a3a143c4328227033e3a6c212828907f63a2c1518cee8393125424884d1098a168438586ce8213052c0bb40f5801239a40bb85a3039212440048e6910c200d41e3929b02ee14742878423044e21d201ace8d1c5605dc0048e690212398408e80f51d3208c471e8049044a09b401a8b59159e0aec74f423181ea3a6471580091cd205dc0848e61023a13140168e870922133c07182312536218443a83db044e120c74d867513ad08c60168e871c56038c07a8e99001239a40848e61023a13142678e9507b222ac1d883fb159e3a6c15d89ef1d3d03d671580091cd2042473082311c7a06847408057005600b474380e302ee047403c877305123a2c15080f48513125424b84d109a60a64a94829684630024734859702ee0726024822510c905de290851f092a125c0bb831f06420d6414b4177892a125c14c81c902ee3a2c74780091cd2134426982311d1a0b8414e81a10511072624a849705323a2c74781c9053a3a320e4c495092e0a6474581c91c7a3a347478231001239a45ee8e9b0512068474082cb0e523322144ce2b005a3a1c0048e6917ba3a6c1018e99006a09b45f181830c12338c3968e9e84db124426784c507b20f6c207929a846300b47438e8f001239a45ee8e9b040605bc0d68beb1d32394c33a8e8d033e3a042d58243059605720e4c0a302ef002473485210a1e0564084c491092e51e2016c277021238ac0048e6902ee302c730802d033a06ac7408e8d1d32015c2d581c91d2a0ec44578773062a064416382cb241e3a2a0e4c00910ea39a20bbc109001239a426884c51d3e05dc0ce81ab1d023a3474c87090b021be4a408e990b5638ac02b84cf098a3a541ec80310762172c421884b062a1de40c8807d05ca33820bbce8d021238ac730802d001239a4248811d033a06ac7408e9900ae16ac2c086f914663a5443083a91905042600481a91cd103462d5872e815f1614056c5ab0b9100260048e8c808b09149db40418b5e08c201ac491051100260bb80091d0205c402080af1d1e034474381fb008a16d401a87b10f5a1fac3e781c904da0424729824b1d3a02b4118c4950926164497341098922073416381a705da38ac08e8e61028a08b408441c99d0e08c47298067039108c606e81a71c5507262da819b034e0b1c71582ed01c60474146403581a23a1c0578e8f03f601040e4817b006a162474d404581a23a1c0578e8f03f605dc02280ad845e0492022c045006b124401e80351d2a21a471e404580123a041978e2b00c203447438041015e3a3c0fd8e990b0a05ec3da882d0ede1ecc3c181710926124424b8331008a08c41e3950710d2009c74b83ef1c7a021c07380ac86630cbc71580d11d0e02bc74781fb1d3205dc74a8331045a0492198c0091d02018401f81451cc20cc41d48084866303447438041015e3a3c0fd858502f61ecc40480091d0205c424a8493275e1f6474e8e9f0b764ba2197c0d102ee0bd603881ba81a302bc747804100123a040b8849509260bd474e85bb034638ac06885f90af616442cc859b1d323a7c74a86f90e4e1afa068c0091d0206940bb80af00123a040d18e2b005e3a3c5ec80410392155c3d888670fea1fac74d832f092a125c74c80d11d2a0e3474f86f90e5a25941988e8a871b1244262946b0096103c3c692ac81a3002474082f51d3a068c715802f008202bc7478bd903921ecc3bc88091d360ec429f88071c7a3a5c0688e5300aa0f2a197c0091d020bd474e85bb015e3a3c1808bd904ee0492180c6850bf2195a17ac04100123a040d181a51c563a6401785850b4e26dc3da882d0f8d0a261d483b107663a549588e9684f3015406e807a8463011424892ad248e0e4c74f83ef0b361be474d86750aaa171a057c04100123a040b881770926124424b84d1098a051c730803904f238ac03082891d0e069c74c89b70f661e0c17a8e9f0e121be4680849b1d2a052c0228e3d004e07f40438bef015e08c41f7950685eb0a24743817713de3a6c0ff814b13de0a6e1188124851309e4715800903463a0213cc1471cc201040048e8102e212542498491023a2b4c13c8e9f1376126c3d98e950ef20a242da81a50b2a3a1c14d857b05ea38f407181fd00fe2a8c1d4862107190bd674381771d3607fc1188aa2853712440258ae119fe0ea474b80e900fd0a2674f84d1098a3a6438486f915b109e613c814b1c7909e602089ef1d36051c730811d00123a040bb80a3041604941188279034a2b5c3398e9880830ac415b854f1d1d00260c3800900820ac414f828912263a3c1808e8a80830bd4004804105963a2c24a82c7092e) (q (ReplayFast.packedGroup 6 0x2d2a6e6cf2301c63ed2546c3391519372e0c18d668dfb44248bc824d21a913ce2e185eb0dfa13cc6da4dc99e1e035c8004dbd8bee015c2d682510c83063ca7f864099ff075c32e43bf877e17ba361c6610d852b9e2978ae6944b16b45124b198a3a2c621f5cc5507d521a62bf886888f700c423d4a69840a29a21bec58306f910d63758434900f00c4403490f802e243a28bc04b19fd140628b8500946f1924322864d00ea15ea3e5c7cb0e09029601580a4902f1b8440b44eb89d628da579c24315e52c662888b188b5311dc2d44c5b8b42316a637c59918dd1ade37886b69b5f4324801825d22a12e96216825d17a504de09b83e70e1d2d7e5af80c7174936a61b8837312e506568b690f904ae401a08cc119032a0b826d3c4fb1bd5278e4f18124963b470c58e4da58dc23b748e192428e3f468438f91c31dba542a6d1c44900e9217643a885c9b3348ac3164d7f8dc21b744884d7d8e9633c203fc5cd259201fa6bbc017033535ce0b8816f036118a631493a29acf157c2ef88fa843308644204d6595c21cf248ed001123a438a1c1c383200130b61178c2c853728cc14d437b8b4e0dea2aac3730aa9245e7fe89171fc935669b283209a5b30bc94f4ce9a1aa19cc86b4c8d8c2a04924f1c9e30c2a382a5f6d36d27b12e5ea198488818b03141cc845f25812c360df8bec8d9f1b3ca844b018c9e4a7a0b0c9f302c125d630e8b0092e7113c03a45d18ba21c122a7c54f1ba2372c3a58dce8a9f372c2a78d670e1a35622a7cb0d172e35946e686df1b9e1c4c179897512e633a43c983291a5a0d744e6873f0e2e51bc2dd8c2f0a9e51dc13f8c8d1ae304b41a492e5289135666ac8dcc9acb372c6acc7551b9d35462f488fc9a9f353c6a890b1041a3dca6a8c20904163f226a7cfd5217a081c8c84d4d81420c42622cc4511b9245e14f89169a8b3d6c83481f9207931ee87c824f200d31d60fc8f26956b412489682af222d26de4db90ff156a07c4853442f80ea151c21743dd87ba31ec0f78c7498f731ec85746b99a8a350c0ff86b89a8b0a7c15190c09a873da48448205213535069a493469a770a7c1518c109a533f641578fb0987730cc61d4d01848647bc06845818b021bd42694ce1a21a092c7fb4cc79eaa3b5408e8f968b8b00c42e2403b8dea00ea65dcf05221a329602290c499073b6c7e680451ef531ee1ee81e9212131d688381e7226531561b88373088e01d2616c12514e729cc6168c5503d2080c8424c55a12607dc83c4c2d94e630b4104941898a72c1c09245338a66314c7cb82031f7d314e1068201225514ce8928fb5040a45aa273c53309cd314634c85af0d39306660c8c511f9e07ac8874c51840207a47c94b4f98a22d3c8244c51a9062d3e5a782b3054244625a7d04b053a411a583cb0718a2314c0f58b4e98a7314488582011f1d3146101820503da3e1a606cc0d2055303e12190c497bf303c5ef4c4f80865162626d117212e07fc8a54bdf97be422a537cedd0e0d28ce5378a329897010c0d68b590e0931260f5904720aa0a8c8244c47840a437a61fcc3f2076440415790ee987f30fc82282a121ed30fe15d82a3207130f61518c389877410c81b82051ea530e68768f93040a445261ac1ed1fb130ce61981eb03f2414a619cf5503da3d82615c4170ac6523260dc2bb227d304e0ee81db0ac247b2554d45914e915065f7854110c929d65548a74903b207443b4a0f941e068416d885705c5283e37187050e16215c2668a0e85c71b8c8d582e2967f17e434091ea946728cc609820b167d304e7b381f31f01303e9fa8c0e98233ddc0f59086981f41f40f690a6981b2f2c0f690329803300471d8c0d03fe3acc14f8eb6981b3a8c14f8ea098034f3c6008c039cfe08147374c01853e082c7594bff907214a25fecbfd17fe4124155911697ff0adc14f904697fb422c9bb902a97b30b4c5ec4bf9856e38ea5f9c76b21152fc610290a697df15842b1920703c1127e082849e97db04b4a75929297d716842f2449f86ee119c24f4be3852a47d42b7801f03c12f860f9905297bf4fcc8704bd981f614a25e5d043206e07fc81446c98abe1b2249dc6df12752eb63ab85da96871d4417348f98ad623e2570c5230e72113a551c989022248fa519ca6f212643ac0f88fa29377077c1c081dd026e14a24dbcab503f2082c83e4927924e26dc891829f212926de15c82a3211125967ca82a31f4d249e896908b055a445a489c4d1237e3b7247ed28904fa174438548af9d9e1c12434c661274d1dd63ba877f0155219e2a485470cb116563048702877b16541de84e10bde13ec1c9482f8eaa318a357c17307a61aba3fcc53923411f6627d84e08f931384274c0650199089e2ce8227082d0c160f680dd047a0c145a1827089cb2f8427484e509d62caa2c9c7570b2519b69a8866d16c91f1e922862d0b3a0aa23c6c6f919891dce1a18b5a8e5f3ccc3928f2e8e5b047431c47098eae341a37cc75705cd1b3e38b87190ff24c52363c9270eaa248235fca8f25262b2a33ac755153919b61a2834918ad18869938d068b271d54686458d8eaa28aa2bec755264d155e2d18c2e8a8b13ec2a2455586e201d44c8864d089d15162a286c70e050a36172828c8a9f133c78945458b2a164c43b453f91fa2f0228fc2eb2659143e68787591a25134e02c85ab0486) (ReplayFast.packedGroup 6 0x301c0dec3210972041e04a831a814304946038321097202540ff8ec1063501e65fd802e80971624503402f85ea0c8425c80950142012c03c8125180e00bc7538e96805f12e4050804b00f2049402b8e9b045e01143df8779020e462c85980e9005e01ec1d483af19f6460a083c045062a1f34122812503fe42bc074827280f3015c25c8321037a079403c9133211a44dc89c866509762d443d9872510121de489d8807226233ec0c283a92096337ca51407980ae3a6c03c9197231a42d4074802f09761ecc4048779100e01ec8c283a919f501e602282450f720c543d687cd04e203a485784bb2315012e25c80a10d320c8403c9133211a44dc89c90c7020e079471e9001009611ec8984107805e44e48998665012a12ec5a887b10f661c943f588090ef244ec403913119f606141d4904b020e400402a80df00f5041e0e682c70a16449444082b705dd01e625c8321020e04943338e3d09720c8403c804b8096515a083ce9b097202840f2828f1d16041c8cb82792169041e0f28106851303a406e9012820f3a6c25c80a10d320c84144810704f233ec8c5901720ea03a49e342899fce42bc06f824b142509e674d84b9064200bc0838589097633ec3d983a90ef209e41449012851f12e4050832103ca3a6c71e907721ae434c0178589051303a4906422fa32e07fc85a40a1851e015c28b8321045e04946038289211a44c489b91390cc617cc3c89001275209745e987b90f7e10a43bc807501420e240179457090e011c1d4904b0a9601f21c4c0950ba6177c1c48ea70d2d1e4674683208eef16b45e693b68d2f053409d8528871305cc8e1883885133a6c14481870d2e405c1c4919701ba47bc9d44697824a07fc85a8fe7008a091406e91ee85130c8404a9457001a0a2421480ce851304941908289232e28942f881de851307fc85a82478be62892117c0570a2e0c840f28247211a3aac7539139005e207c3d5831527524e94800825b045e44ba123c1e50eee19e40f287770d2e0a2480c90b504863a1c0178247103d0a2602287b9062a1eb43e684bb05123f9a3bbd1972166011401788e7103d1a5e0f28697216a011412292188d2f0794190802f103e1eac3d683150f9e01147638ec50d2e08bc8be4697848209ba147c28f024a199c6038517064238f474c80799d361a5c85690b51fce427c01880788d2f049474a8e928ccf3a3c83b428f83ca0a3c7298697218e435c86c86671d151a5e28b83210d2e423485990b50cce1dda34bc517020e400402a8517226239fc1d4848c820f3a6c017881f0f621e447348e61200e1a5c2579003053e041c740c1451fb9041e08e81069ca70c8404a8e53045641da729c1e50a2e0c84017881f0f5a1f3c72990c721ae3a0c74290d90cce3a0274dc6790ce2465a147c28f1d36145c8568031216a423432f83211d1a3f9c84f807980aa0374125807904e53a6e1478125180e197c28b83211d1a3a4c74a8e999d4e025474bc14d06353a56017812501ba07fc8b591972306092c2c782730fa247f40bf82b7028a41a2749d00103fe405a747d0c703fe435a746d42328ad3a2e863907721ae43647f784bb048e0a22743c0dd04e11a5e80890012032403c0be82470d2d08c689b9139227617cc1184e7f82fa1ecc3bc802f04f239fc03e4e818d2e433c117c0d30876053409d8311045d0a3e03881b10bbe17a42e981e50cbe145c729828f0eef423485690b5213e3f9c06e80310512015403cc7d10eee01e408e814520610a3e0f2865f051e39a2730c0dd1cc139a60179183226240442c48e68851f00bc0f2865f0b1e0a3c7408e6903ca44dc89c8b510e4a51cc89d4e8183ca406480b8b510e4a51cc80d4e7fa24a04740a2904a9cc3163c017920c851f05f43d587710b1e00bc32f832102e64d941798369095e0d640cd801d0af6051434f8e61051e39a606e920c851f44645fe828f2095398680390031fba0a7c1474e53864238f604a822a9c5717e43428211108226ec38d89cf0c592776302820e815700ac06b80aa8f2f17fc43d420f841e1e5a055d3a9298202aa3bac1ff0b122774122884f10a60c548fe93a500020cca377c02b01121dd43774e27878a4812057c5850b5602bc4218845062a1eb40c7800123391b4e34686d29c471ed44168660912f0fcc44b446d88da270623789c08ca7194c52e4a25808a53fc512428981ba0a22330c66127552f3e0158e23296609e2239c08901b62f0a236c47308da50aa5e1c3ad07ea160c5e74a4b8afe0fec5e1447394ba11cc5254e2381124ef2709cd2f2996349a6b2cdf91bb106360c691cc991f323c642837719452c7e3268d64961f181c497446988d2296a581cb0f163e2c0a6fcce0706ee36da5f6cba117620ddc5ca4a97a5ae12323cec5ff09be1e740f14a958dbe25845f64a93952a2a5c1bb8a92991b2e4c1bb8bae988704b4a56422f845e4fc426f91f0981b303470b8c8d1bad309e2bf8c9c981b37e46218611184d2fa62b18be897c3181c3904bcb981a2f2c0f38be09c23196c302809f27f938361f281de9c173ed484f81f121f138267da8dffa13e082c8b54dfd807e4a326fcc6130c2e374a6fbc4a724552fc60fe8bf0962337dc5998617162137de3098615162537a67ba82ad1f61379e85a8fcd03e244326e8cd0b0f26361a6e7c99101a635fc99e4b4b8186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc34c85eb0ba6145c242860b0852151c21d81d50d2d04267988f231df6042478b41d58bd2165c74d816f257250b40ea827514ee1f4486d919b1e661eec02241d59d36075411f8f051e5e3bec79482390bea161c3be423f8bd217ac1d0941b047e2cdc03b8dbe847f08fc03b8dc30e9e36d211fca9f00162cb20eac5e925723a6c39781d51252436c8cc919b221e17d451241d58bd2174c2f5941b238607548e9823100ee35845c88dab1b6604b435e84a084634b8459541d58eaa1d1c61b8dd91bf2461a0c2d01720223f7480d90030e4a162a03cc079000105ee06e80cb823a3f7203cc04929923a6c0b781a10d2a01e406880390142032c09280bd003e0fac0bd845310ea0f5a0bdd1410066404c18291068197012c0d086951d36079435a80ca81a3019ca4840cb9d36462c8c691070afe02be11f87aa80f3068434a804900f202f40488097172d01e60d086950092532474d81e5016608ac01c804b00f20286791900722d60c1487c40798df609bc3e8884723ee1232025cce1047e08f480c4039a2123cb48c88305202900be0ff919080030c8425c8095005e00047558ea71e1e00e40f281bd097200fca2b8320807300040178f0f097204940259133017644dc89c86630be6423425c807920022e948638039034e44d201cd1372272198c2c485a701a244c401c884503aa198489d83a912cd00e689b91390cc616243d6883f066608c401c8185209501e601f8589051e44c49b1850b226a0ea436186610e4a211489d87ad030a0ccc01c904a809712e401780011e1e00fc89b91390cc617cc8468079009640040508695226a032c03090c704ba2f4c05784290752121a065c589131e021489883a91c4605f2050c517034e44c43c890c680f316241f7840f0c361754898404b805e0004787805d097200fc89b9139211a16244c7913102fa1ed4416927307520f44330913480030c84000804b014239e403c40a180960c8400081ff1d8201e660381e504f1012e25c82ef0001000e8c580e1202d00060178321097200040f284ba8003028434c8e9b005e12e4190800121663bdc01f90b50be642bc04a94971fce03842168ba514ce41dc83a80610109000605086991d36000c1c48001232e463480c80e10b1229741f9918526c6464c8b686fb150248343828039030a41aa000c0a100060e2425c8e9b02f600048c590d7202e16b4070937c800319942f980cb00964d8c3d887c50666000401c877504e21f443e687bb10564e94321842d1fdd012e2f9804b00f243445d290108197162433290d3202601643e2817d066645fc01c9363019505ee1c486991d360c840bd918b202e092c35a417b8b1211ec9b1854b0f0a092c1249015201e12bc801876f066605ec01c82ad1fba061480d476f8be61ed43d6876f105a1f3c330888f04e91e1635a854a8eeb038474046b59922284c22c846b193641d4643454b8b124624809824b0f56459a23dc1a708f6152c125901501a240422a5c7c5142605f4070901088f745fc23d90128a1700fc939428f912e0ea493940cba312434c8338c9d030a1bd48c7407982fa0fcc14790d2800b0adc459400381423a6c0178f2b1e5e3cc40028ee50496038421682710fa21f348fe87850666000400180ca800b00bc74d80a11e563cbc798800500f23bea117ca1308de32aa068c3ad112d00162c485f302ce16b412287750f8a0fcc199817b1e5200040028039274a3bc43dc8185107e203479986b50c31028625c80a10642025406881e5180e08bc73c81bc845f301c0f284b9064202540ff8ec10379034625c82ef0141012e025884f10a60c548fe817d0666434400082452749028674d802f097202848cb90b5045e3cc401f850b20321ecc34a91930f7e436406887b90f5a152a3dfc061131e46140be87b5105a02141d485cd0df645b23d9c517034e461486c817d04861f12285c02f01420e2479840a1805e0c8425c80a109770494a2b803f1dee07fc79740a19d3600bc0f280a121663bdc25d8fe70496142c858857f0f56427a285c1a715e641da25dc0a1005e3bdc1c4c389064102860f28e9b005e12e405084bb0d2a142a332c24504963fba2a5c333007219942a583c709191ec62d385ad21a9142e25c81e50976142c80b9191049616148b587ab8b4e1bec8f9885504dd142e2c480b703ca142c19980390a9619941e3928c8ccb0514778450b8be61eac3da882b0ede20b430c87c5049640542d393ad23e60ea43a38487085218fa25dc5170976142c332901723061e469d488e702f9199612285170f8a0ccc2a5c14513a1142e868847b1fdd12ee28b81a71e523b9423dc17d04961f121c4c4b9012a525a03cc0790641028601780a0851f09143e240a186423a6c25c8079012a0284a4b81b4814302dc0f28517051e05f43d687cf01423bec1e8927285eb16f40cd428fa92e3ca2050c24504dd01e671e84b8805f00bc03c828f07de423489b9139226619942f980a103ca3a9c755832104f309e425c42ef81760492147c2ef1cf20c8425c802f01760a3c09242ef897200bc05d812503fe3b04190828f980e09e604a81bd8a7a0c6a03cc4b9005e104c03c83ef211a44dc89c85f30cc606f405041cd86e225ca0dec1e51d4e3aac0de40a18b124e2c25d4079805e01e405084b9082639e40e68124814312e420980a0839b) (ReplayFast.packedGroup 6 0x446404d82bf10b50306000806f044a030411f424782de17b40d68ecf1e1e227c4a688ba818344dc89c83bd226a169c2bf86f10be6198c2e3912506d2210c4228341105620fc1cd80c10e624a7c31f8247085201d21cdc7050b4215fc378899713362ca4924869f0da2341427d82e50e161b8c17340c18cc616242d3857f0be63a9475483c50e661d2c6ee8b33177a186423789890a5e13c408880a7226620c4076848d081220a406083a907350f166ef8b35177e18fc4118988877b44e433185ed240a1234898913307e611b46e942478e2e1c640b78ecf085908fe112806f0002091c89a91372272198c1258f072276168411f9434850f44941b486fb15020d046ed8e151b1211bc5988bbb0a5e53f491c416d82da26a492482871b11041e7538eab1b7a438c10a8106848f01bc1128001227206b40d08f0f218e44dc33182471f320ccc1bfcddb1ba61d546ee433387f60fe48988e272265091e892824722660514396904a848f012489b85f30cc61224a64842921c609443bb42258d2a17a434c824708fe0fbc000869500de44dc89c85f3035a068478790c70b5a08947cc80d32002022405542258342431c0d68f0f224a11fc03a83ef0b2e3a9c755816f081e10140a291310d2e412c2c3941b023a089411886f72275091e00086950d3201bc89c8597226e17cc33185eb035a068489292051e1e431c24291310b5a10a42c3877704a209748719001284653247cc83fb044a44ec37b87251bc10896018836b02d2519488c82cb276a1ee4401880d158a0dfa0aec5ad0c8101be25d806f00020ccc1b4847b0712057424f833306d211ec1c4815d1d36162421d819f0d820f44257415d82ba3a6c2c485970a7a06b42eb85ed02124bec04d80d3048e033402882250726151c1f187af05de0e9427d8527077a1bfc28b433388f60e2474d833304920a3c21d819f0d820f42199c53d1d36092c124854b139a512c26f8423084a06b40d083c50666474223dce9b017611ec28380bb0a9604920e6c991039916265428a830e9629e22a5c24904ca0a3a28bc53d1bea05bc38384d11dba0f94212852910c204e4a5d450ba386181ca3a8a6e82bb165c29e8df502de0572283cbeb0e0912ee25d869900de11fc34a800101a6141c0d681088a0f06842f483d1099b285450b8755142112ee03780010d2a11ee2cb80bb0bc901e63a78bc480df000403c806f08f6067c34a83891d361b041e8828f093e12be6558cb50e9632da23dc06f0d2a01e41c4800108f606e474d83eb021229e4541874b150a127e94f842d8dbe1c5c216407b805601ea243cfcd048a3dea23dc06f0d2a01e41c48e9b049210ee084809b045606e2216c70b0e0a13eca9c43ed8b824be21f5c09b045501be00081ad00dd0c161eb811d06090f5e8348f5b07f641921e8c66521b2090c80c4247813613a2037c0791d3600040d0806f0bd217b4902848d048e10a422980d31f8e462c8bf810907f62972182cedb1e5e0fec7944247a40a12341238a5d14a629e42338fc723160fec8bf4247848e00ce76d80e70065091e0718fcd1f96091c7bd410987a23b6c06c8ee480df000403c8389060a01bc74d824b04922734a2584df18aa06842cb816f1826079419985ef185e4adc39e80d30dca0422199c5690ad624bc084c295021101be0008079060a06841c48369091a0f1424484291d36092ca2584df172e24bca39806f06650e261198c5286672c8c19943058342165c2f585d30bd20da434c8389024a5404583800f03be51cc18243898d32121474d816f03ca08cc18294650d9a51cc30494a50a7626ac1c48109067b29ac2838a8682130cf413787d10f7604241e8c0dd01c63d2a19ec33d0cca0e860718f308713151c21d8311125d0c162428429240a3a6c037833314ee0c146e64333a332466c2f98332860b29dc37b83051a2636fc6f08e0f1c36127c59b43339e66466c51290da860b1cbc39280e31f9508c61188b3680df05bc29d944f10ee04e426484cd05de36a40378f1b283d0bbe29d84910a8e10ec4da8311161d09c609c89b480f309c403c80010092532434a8e9b027605140a682ef0e0a168402494c9189602cc18286d10ade1b7435292d70e162f54939848d099211341f64305833e13ec8e0870b270a1b8c173949b0096023c56182e518bd0bbea4d804b051f32cc6558755196909e6382929f0dbe1c5c69e427180f206b4000417b823a3cba047d16d22d6432c80391670be62e9203cc079000206e402494c9011e012c74d80a104e2284c0a28ac302f63c1479781ed000d09c62cb8049299205bc2e9860b0d32023c6d4804b0bd2174c2f584850a8e04ec0a688ed283652144d5424ba7ae22049d08e2484932a0c53c8755150108fe95c86e50e79023e04781b883ab511c0e7c79f1311023e74d80492992024405e81e5000e0da41a0814d028a07542cb8e9b02de023c54189e714f2227c005874b1a222a140aec5d71a59023e74d80e9047e17b493a91c1091a459c83390d3231a441c8bf811d0b5a073c1228a9316522c840ae808f0e85001e7828f311df608e413787d10f9a1eec9008006847f165c74d80e9047e257495f94650d9a4ae41ab873d111222348b390670542453a11fd42d1646436c8cc919b221e463c2fa8489085228920eac049012202f41b48341029a0514a6481e50b2e)) (q (ReplayFast.packedGroup 6 0x9a182c1250496099c47641378cf219f48c84027849623b4134833c800700040018137004e0c1425c83890a7a0c3c1c0887508490c3e0b7864d00ea19242a4853d030628dc61786cf092a0d6c4a24305817617a409282f70a0e29ca12fc90f0332078a013c5e90d3a11fc01383890c0a091e38288d50cb9090e46a8704804f17a434e847f0de2197c05d840f0a0e009a017ca19142e1d2c5084027824a0c84013802f273e3abc2c1866709a6091a09bc003061e0004121800307f21a741c4860506d204dc25c87050b421ac41c4839b06821a747a084510c0a05bc378865f240a12142a384390c96108447a825f060a010c0cf8085002e0074029805f03be078c76e82e103ca49e4385852b09c60ddc1ff842d07ae296a1ffc54f074a10bc1eb8dd91c2633ac2198b9887af153c18e8d7d19e50dde1eb83ff13a60f4c2168377020a287a1ffc3a5085e0ffc6478039202e0fec7a543ff8a9a0ffc5f6874b19190ffe41987fd1062475490994470a12036401c83ff1f92309c7bd442f960618ec549854d0e9620c4563944d15d50c161c4843b085a0c1452d8a5f0e962982182c30522c9097e2d0816f029204e4a978bd504bd10b64ed89d90e962752214c31112891086248853b0d8a0c4470843f98bd2000a1e9d18120224dfc86843a59f8a036480842438006090c187d2e30bd24d82121c003104e000400182430d0e0c3c240807502de4b5c0a6813b0e0a135c1c9c5a112250c3e3438243240a12142a3843905131c142d0826d828a053430487950d4a1a5a121c243104d097e76e857b0e06125461142438642090c24086050cba16dc96b42438d0e01ba120c55f0bc90856a4785e4830b085417b41378f8612042db865c80070004001853d0482152432686450c9201d412184b9071205bc0c28483038e0e040ef934d084a168c09b41c78c8a152429e8369286e1ce426f81e3128a1094261800f09220e4a0c2c16f0a7a1a7421084230b2e148c29283e702b2071c0c242438c9a02ec09282f714e6090c34e81ad0342034c11f80830999090e05d812505ee29cc15580518a9214f41b4873900a109060018001048614f492c8389273e181425c865f0cba23b42d28c510b5e120c7a0833d021200e40219015202e3fbc2bf8241201e021480380170df64af432d83d30b8e406c179900310861dc49194243800602ec092833d01830994476402fa15a07fc8c14027805e42c2001c001004e000c32280c1071203742b1818303be25a40ee801f052e4b6a06ec64d00ea1924322816f1e7a109c06e86350a76196c00f86cd23ea2f1a060c64d0a92197c024824304be060c2d088ef017a005c04b8b3d06ba1ce48e680c10d2d097e32680750c9215240b78a37185e12542f280b312721a5a121c64d00ea19142a4816f0b2e506c51b84950143053405041858c9a01d432486451e7a1abc36740dd8c9a01d43248549146e30bc367849501b904664b4825e81bb35344a240a1a9b21a5a041c0dd1fee08e47f74027867a000400183a50d3a23b47a0802702124e140cf8039202a3d2c80b900720221bec1fd8de11baa00ee3a58de2807303641218f7a804f0004001816f074a1a7419e88ed04ca04940c08f410cbe501c059803b00ea121449c8039270a020c0cf8369237a009c0a68145092e0d5c36680a10a520374144830f0309037611e8c0e81433b2c9e48e5880730994092818304da0f1406e8e590072051434b93ef2572309201dd40702de0e9434e833d11da099409281811e82060c32f85470872192c3238481240a4fbc01c8369029a04ec042801d0af61c3c24a83610d2e1b9c356811880730994092818300720f1406e83b11cae405c34b814525723f7480d80a105761c9401d43c59dca08f478243a582de16bc3438597035a0da419e823f121a140415f80d32846191c2bd83a5077a3cac0738eda877b03a40718fc6874b12542a38091029a04ec34b8027038a1aa4356811906c10aae76081ed00110a26144865d0ad61b2439080c116810a268df92ed0181091e7498fe6820f3f9c80182ab1fb9000e000832109720254302817306d2053409d814507a6077c9f881e506b60d64189833d11da359c21782250b5e1a1c9ce85eb19f61c3c2808003020e1b3424c823f034e091c070824321a5091e7f3901320220fcc622423f85123cac0708ee4820f0af40834225836616ec47d4107896618140b985af0d0e4e742f5870f0a02061407080c322fe463c35b8b6d1739030675f8e831cae1604764406f9bfa06ea028c049017604ec4124001818208940378001020e44dc89c8663224a0da4028929f0e321c5c123849e80a314f437883ef226e44e4331858902da1c9489d8051226a15fc2d385c7108a20fc43481e5181621d45f5929880a344dc392913b2272198c2c4853d0bda06b40d08f0f218e1bfc380823f0736014412386c510c24bec05d8bea80a314f47538eab02de15c41f285290d2e027c74881391f32108c02880d7091630a480083a50f910e6e352831317c108fe89b866321c60e246de81450e96412c08e8b2882db385c0938bbc820f0304112806f000214f489b91390cc6092ca2589cd226e198c173824b0e6217cc8928369051e041c89a857f0b4e1bec0b68e211b122cc45dd87231ae1041e89b8663035a068478790c7020e097416583892002) (q (ReplayFast.packedGroup 6 0x16bc38686df1d4e44dc7558137062606b41b48f9907123c3c1ae87392736137c32d8e4d0852400400f82410292035c8fa8333169e28820c2c003226e02dc000813101120a2489a857f0ce61bc438281851f320e2430282d50b7616dc0dc92d7008649cc123848d24224004143d13308e644c20c2d1351d4e3aac0c2813b029a46fc32a85bb050e526c0dc428980063a9c75580010b5e0b5432a83770711091e29e92fb10c213ec43a87030952097a120c53d1bea024a044c001000602dc0988ea71d560904044870d0dbe1a7496b836926c21ce429e8051128a0e22044c003226e090489a857f0d3a000405b813105120e24302808908fe091a044c137016e090434e8001000604c494485a1226e44d42bf8289071218141708f991e824004044836885c34b5c24080751db902261cd86050b4244947538eab240a1214898843907f610a4210814911ea44645a780891e1e067c0218085218e007402f82cb1dba0b8466140898112035c52542899e8244d432f86f11d4e3aac0c2813b029a0a1c8df85bb0cba120423f8439240a0a22143d001218e34e402c8c9c848317a405b413182621c3418784b90bd2085603784f9044902de0018001016e44dc1208215060a0e2418991350ce63c1c89d946525b60da439c9125050e1bec0698d9520010a1e7538eab050e0f8c34b43139d4e3aac2d781ad224a0da47878739027605340a28697237e412c32b811d234210e431c9132860b3a9c7558605060a44d4783913b28ca168496d81e309be027c36692b913690c1630285af0b2e39342f78369073a1cec1ae835b03c64e6c26f8017003e112408d83be842b23b410a824b0ce619dc89a91331812068469c42f786ae46b42594241864244dc1ff821585aa092c2d786732269071e6e48f988307449486382cb2231037606f9000816f000c00080b704821a7406e82151d4e3aac241818300a20e220c1c53d0c8a06140e381dd0e3626ea06ec2410d3a085405b864d0c8a3a9c75580dd07120da439c80a081bb191406e8183286e0772120c0b70c9a01d43228ea7226e3aac09b85df0d0e17aca0d8a370b663cf48998635048204c435381a1035a446489290c71e1e0b2c0698305200214f406f89451a72282a05bc0b70d3a23b419e82f708fe3d0480080c701862e9c5af874717510bde34e82151d4e44dc755831305ee0e247a08d390b7619741bbc6030c021a5a17bc1851e823e6480080d701863c3c17b938522610c4e34e8215226a44dc240933d240a400489880c305ee3e640c28d39033e3c3c89283b10df62e4217bc3fb17422e743a38b9e842b3a9c7558321097204c404a82f7026602ec58c869706260da205bcea7226e3aac09b85af0bbe1a1c2f59133016e06b4787833d060a037c072890d0a7a40047cc80d3088604ec05d86470d2e1c3c10a40b7a26e0c8425c908d05ee079405b80bb067a0e4489883f3112e311423a84991baa35941b7c7471bad0c16902913107e60ebc155cd971b361d546ce42418d0e44cc2f5864d226e44ec39291250dee37ec6df845b1c3504de0b78173064104c619086051ab100e636283a680670ef40194027a92e06e2001c0010006009c09883890c0a12e40b7853d1bea00e4433836f0dbe1c340ee84df0846130c04992d70915024e29e83e30ca24b0c6178495012504c605d8125007214f417b8321055604dc18286df01760bdc433853d25ae0da41a08739027646fc8d0865701a616ec0418c871956326c509813116b904de09282f705560c84433813b237e090432a403987f212e41c48039026e0ddc2d785971c9a11f42f7403987f20e2430284b902de14f46fa80390492152c09281831e7a18d49cd81e309be042400b842508460f1c93b43f9807202ec09282f706420aac2a5830580a20dda01cc3f901760c12013c0030002009c01c86df0a92111421d870d25ae0da4902848d0e720d741738497071201240a681452382134c25d819f24e6020c44544bb827605341b48739097608fc06881b889a7284c53c8a8314ba279c4eb8a4308da14dc3f344bb921a05bc2f181a1097608fc0418a12897715240698b172805125e30294072736078c26f8017001e027c04289b50212274c5418a291882275a23dd1070472434a21dc3210c0a10ea222c6790cfe04dc4fe918a88771c346ac409388521cfa01cc0010006009c04983890c0a12e401c86790cfe04dc7e5918b035a48c42468f2f06d2405c1d4835b179e0f560f281dc80731524124828f06d21ce41ad84df2736196c084809f033e26d401c8b230d9a406a049c093026e0ffca0383d4885f168436592b90dca1cfa1eac2490a920da439c854b051e0494059818307aa12443048b231d910f5609d814d0d2e500c58c8083033e08fa049c5af07fe165c0d681a10bde01242a483690e72053409d940707aa020c14786790cfe3b048c5869701262c621eac501088a3d04a028bd507a90ffe1908605286e3562013c0030002009c1fc836f87120dbc12182d487f30e241b7813704950dbe2d782d4804f0004001836f004d0e4e0b7870507261c2a1ebd18921a645fc2c18c9c86ef19e433f918a86df0c3c0b788f9139e219c0a6813b028a0ddc38282430f2a1b441b7855886ef219c2d781ad0bda195424691bf1d76398c75a872d1c5d0c3e19082d50b5e16ec0d940278006) (ReplayFast.packedGroup 6 0x2ca423a813680cb04944ee86b5035e0284147824b0492191c7a086af00ca10d41b282e7059a134a047c001012e02ec3258125016a14f41f48173041e0e0472591bb0ac215c4099944b17aa12bc12585890c7606bc2f6863909d20514047949101a601942a3871f1d063b1412d8eb8811f24f424580b7011e037c065845c89d305cc1ac830b05ce168c27480d30a8e1c7c7418eb505963ac22d1cdaf127a122c14482cb011d0fa600080970c9602d42d1864306ca0fa2321c28f048e1866a4b81b68b47025c05d8125014200040d785b100ae0bd42c3c6f1091209540c5448986ca000217ac0010c96125c14740d585ea0352229c9c51a090e7676186631d8d0e4e5eb8eb485e338c471786968317134c35a82cd028a062c36487bd023a0bc210fc1450d9103568c886632325025e00080d5033a000406a81a9043e01240d5816f0c96501c4b78d23017a46f4048809708a612245cb8547073a25844bd83930b4622621cec39d08e333a41dd824f951219cc885824f202d114e000864b0d0e0e743218873240a11242c3845321a6462c8bf9189220e404c2bf8618873b192c0008647051d063e8b5867322d103563258001031e11c424680d5073a1a2c4ee85bb04ee06940928d2307f21ad41df819b0df613e435b83bb018625545da439d81aa0004238864b091212340c78277034a0e7409283f905eb19a4339919681ab0004238864b091a063c17a868b13ba16ec13b81a5024a348c1fc86b5077e066c37d84f901a90bd600084710c961224246818f04ee06941ce81251a460fe435a86fb0d3213e417a92d68d33192c6598ddb04963884a258617266e3622238c18f000211c4320c1a50d0d11c6000864b031e11c44ee81a30c8209dc0d285df024a348c37346418c9600040c78471034627741248277024a348c35744718002192c0c7847104ee06940d185df024a348c38289670dce083ca3685610ade011c295d3e90da111c6000864b031e09dc0d181251a46092c124944b1c961aba0c7c00104ee063a117c22f19210fa65788255095d063e1f486f10c9600040928471007e25ac4b78d2328da02f48de81af0142024404b86b507f21a642c285ab0dfe25842468489078e2e5c38583a90a8e134437086df0b9619544218845237e0c543d693ff031e2744320817f0a551bfe1fc858510e6028437881370d0e11242298c9d25ae091c8e4854c88e304941f4864b000206dc2f6848d19f61bfc33389dd026e16c40c283af08e11bfe4b7896b0002192c1f481b70bae17b424685e31a46049437389dd07020c4c696844b095e114c05b46e7891a04dc357846d14f11b2681e903103e641a235ad0f922d607cc84f43e98c96000435a86c907760fa47a089dd0c8d0fa613b8d23091212341ce9491048d0e761ce820f28da508c1f446c98d6a192c00086670d0e277413b81af024a348c35786c38d6e1d643a98a7c8d6f344453d43bb8d6e0eec65646b78eb2298a35ac64b0002092c13b86b50c96000414782771a46524432346b593ba512c72546af826e16c406f9491077d16e62dc84488d5311dc238469980ae01642d89281077d1a1e343918b0ce64622343c6770cf64642333c667231a198c8c546678cde19dc8cb46658a7a0564487852106351986483825b06ca0d5a325c27d0001191e1b2854c8c8706a42efc87317ed17062ef85c08c8302841df852b049e242a1bbcf0506ee3cc21e5c16f079518fe0998bd50c771c2c2ca84d71b49165626885948c7338c471781bd0b61186e7958edb01b63b9205bc0b721a5161e77d8f2f1e5a3ca47728f231e0a161c37d8cf88c330ec466d460b80b20572301d1e71fcd06160c291828be7464488481f91f9117be2ef91810b830ecc794454d8b8215322efc3ad075e3cb22eacc7b2195096612c83568b0b15fc2c290b287f30fe48c845d3843e2faa2e0c5c11fde09347fb45c184b2094c86245b19dee3cbc0f98f048b17160484c82a12061160614f82b720b1153680790cf049e440a295d07f20ee093c7f34137826e462a28bd1932212095c80a44d3a20642ac0f9917a8987144491744bb9f9a3dec1288f86892f0d9412a43cb8dbe4a7c38288730b820f2a23ecf2d26024052239c7db10e6113c2424445936a1b4221dd0171e96082c7f34357a15645ec190c20b1f85097619083570416465c12e901688431cf42d8864e87ff46d4327874087f721f458043338666435a050c0a121ad0fe685881f322110fce45a8b60877f0e6c80b43a7a942066c29185bd0e790e6e7f381f31fed0e367828f3104ae3b921bbc2511df50dbe24887d884ab0dbc12a90d9049a44321b7d10322fa0944867425584b609548624357a16a09747f343339ef6082c83b43219f9a09747a543138702026c68e4235846a262a187d18b215e082c7e34305867a0aac23a8dd906de3752144d0d31df6037c7f74247848e436486282571fdd091e123838d04a24062123d10d04ba3fda0c2d0ad03e6441209bd10703e642ba098d3b1055611d422f8dc4816f463412e9012814341dc0f990c4811304ec8df80a08007278c2a740018002000c05b8131226e02240c28137226a19cc120d1350dbe1bc496b91250e0a0da4385835d09f60b9c43088f52262446416590c7033e4a9478790010762171464380c3171d04de0c280890002000c05b81310b2e)))) (q (q (ReplayFast.packedGroup 6 0x19bc33f9138886b44cc338918c881f074c20784218bd206ca207c1d3066223b41e4c17b293606c2123c0bd007e06c20e9c00104fa074c13b8247070f125c0554247a53e0f0c2fd862c83a709f4079c49700b1023654587570775016625780590ea20e1a02cccb10eae32f201ec2470792434c8579107231a404c8bf91670b5a17dc9d48059011a0dac01e858f0f722afc431880d0ec20a7c0e9869f01e6453c179829887f319ec337919287d3105454a43c5800e3c3a1e1c59915fd0efe855910303e23f0a1ddca7f14f21d2453e439da18e438c1289138812f100c04b43938d4650d2050c0a108410e0e6dc8dbb0eaa36c21abcbbf0e962eca025c04b12390cce2da85bd25ae01ba17ac03100563f12147d001226a449406186fb12a22ed212fc359033509763a58ce484b73c3c8009125226244d437d85c484b344c41d89134838f0f1478740dd847e03747874185830a186a084c109038d092e68382e915a9087ea0d873c808b121c8f78edb008a3f320aec05702b9037606e9132835f0ec463382fc831f0d94888418b86ca1bf20c2c1851f8e035c809418581ca037c7a5417b810634e206ac3d1070501ee02b807a81570eec1474097889e122a047c3810cb20b5475785b880fb13ec27e886080ab023c12540018002192c02a807d012e02ac0d2819d0d0e035438282350b76181416a86df02321c2c27e89610a7a097c02792fa8157025c03e80550c960004055816f04ee06a40d581250d0e03540c787051e82219c2d08c0b04ba0a2c4af817b0c0a199476e8a9682f717cc6a2867302f502ae04b807d00aa192c000823504ee049419980ab0c0a4d344fd8017001e06143868654830b1b842d792d7010a06da055c1251c9208d406a8667120e06bc2f68663091a3b047e58f2f07de06f4043809b015610ea0bfc7190e2e3bba04bc001012e067404b864b00fa01540008235034a09dc06a81191259025e325807d000209dc04b81ab0d0e035404783bb1e8205fc9a689fb25b6059e31a801f2721025e325800104ee049403e8055046a0ccc04783bb012e4d34757818a80fb01f400081a50c9601540ce8235043e1c1437881a304ee04947248d4f030a059c08c83fa82cf08d40b3892d120d06161c0853d0cca108c212804f0b3e0f0c27c92d70b2a16f46bb81bc82cf16142d385c7108a1eb40c2825b1f963db47da8edb0c2e183c0b395051362389492482b7053e1cd434f8f5b1f56293c1ab421f84ee092c08c89690842512c050c5bd1aee076a03ec21f01420154325800104ee06ac0d481250e0a302c1b2825d095e096429e890f02b2148428d85250636108c03e8c090a99096612d825884bb1b7c12a425b8b12029c0c242599f963ed476d8f5b023a2c4212ad23b049f0d9439f421f814201543258001043e09dc0d5812510ce0a3c125824904aa0dfc29e824f0c8e4d344b4866525b62d2431a4255814e3f2c7e493570c2e3882127c0d31e8248a210fc64b000209dc125828f06ca0ffc12a40a180aa192c00080a1043e1ffc11a8125269a3abc199870d087612bc1b2825881271b7c433860502e616bc2f180930cad087e02a87ff0c96015411a80a1024a4d34757833304960a3c0c5c35b04b210ea050c0a100aa1ffa0c2cdd31bba1d2c6ef40a180aa08d4050864b0002049419983fb0cc212ba050c0550ffe192c02a8235024a0ccc125828f012f512c97f825c80ab000402a819d0002025c05d80550356141c00080550356028406a86871e822774238417f849e33a2050c00100aa06740008055035605bc04b80b5017614f432580a10172092c5e48705041e0e0472585a10ae218fa05cc9dd28962132050c00100aa06ac04b80bb0a0e000402a80970c9606a4050816f0a7a0a3c12583650a9a3d040a2813b120601941c980d307c619448d085570839028600080550356025c05d850705e901f624b84ae80cb2cc45998755165101560008065014201544ee817e80ab000404b80bb00ca028409280b507de068c11585b10c820efc0d2840f00aa0fe40c2803107620bf4405877b017201f20bfc1a501a902e635a811d043d02860328171012e02d405d853d0c96000405089dd041e0e0472591bb0ac215c4099944b17aa069431d824a8143019404b80bb024a02d43258001034616c435a822b077e0514364811d1586275c0618a9a80cb025c05a80bb0a7a000403280a113ba392c8dd839d02663b8476086631d8902860328001012e02ec09280b907de0f24050825b0d6a062c0d783f90d0e16142d58673081e3d04859910b202e06148ee808d00b20dac01e87b90f5a200c3b0817f11ba03cc15b8499021e1b220c5c09701760494000806504b610d437880a10b62015c24483e9031510d61dd83e9824a02843238f41026e19dc885824d06ca134a12dc097017604940508065000203540d785b100ae161c12d428b975a2cb43a48b2e84b7000403284970775032e06587592635032e3848d12811f023c9ea8e1d0e92386a047c74d0eb21d4c70f40658002025c05d8125016a023c4ee80a100ca0fe42c285ab01961bc42e386b5036e210c18a836509a60b341459497077d032e000808f13ba025c032864b016a0a3c30c864680cb025c05d81250002023c4ee80a10c9606bc2d886b500ae019437885ed028a0d94364818b0a9a04747a08b0513ae) (ReplayFast.packedGroup 6 0xf60838f4a800f0004003803d2896471c0798007000217fc01e80b72896077410b81731b5203540d985911e7a1cf438b8ecf015503ce0038001007a512c8e38001000e17fc01e944b03ba085c05b8001000e00f40b985ff1b5206cc2c8821e81b7400406d9132816f00f400080070bfe0844a2581dc807b000400380b712c603cc01e41079f3203847e340f3800e00049c68da9042202dc2ff817300aa2fa492288ae816f000400380b7042e16748f68128816f09f401ec03d036502666808f4a807b0004003803d0132258c00081ad0d1a2f7401685e9067902660038001007a1a3c4b1403d8002164400385ff02e600f404c816d168e05e43608da903a601542f685d71d9e084c00386c11b5200042ff817300aa3b740f280b70806122c208844f09921c1c28586a7234204e4079808d0442041c4e28d09048f1d2468542219f3219c47e640f381e616242298107969e036408340b7800e1b040f2843501e6162402c83d1016e036c80041d38002001c04c859128f505e6000800701321e5a0b6c099000216440bc8006813300f400380010cbe1a34347809903ca086c31393630bd217ac36080f3067a05b40e6c0e701b2404a0b6c23f060a44ca079cf991f9a3dec5798f4a813300f400385eb013103967bd8fb505963eaa04cc0010bfe077c02fc00f002e021201ec03d0361011673c8ea703fa391a01ec0010b22001c2ff868f042218b2016c02d007a44cc1de8f2a807b03940738f0e805b3e641de8eda800f000401e859d000e00b4123803d000200b40d48043000e16740b7804500be03a402e870501ea03cc121813109ae1b74368809902da18a44d98787133905b62ce862b270a17f42fd827127d10266003802d007a010c02280010352017c074805d02621b74079824302de3154314809882634b5c0424099800200f42ce8045000e00b438281a900be03a4439805d0c5651842fe85fb0da2111c27d80cf0e16026426b89b481eb0c341e4405f808a00f4000802d0352010c003859d02de1a6c43980f30452189c30f82e1090a151c02f92730986113a02fc085003a017c60a8d7f06dd03ce1f6802c808b00f40d6802d800e000401e859d04f200b4398854901ea4a7c09885130a4e36640f2822901e60ddc1868045078a038c1d140f3805a001c94f8717000217ec291803d02de0734767402d805a06e413c80f281d305ec02c402d844209e401e8001005a079411480e9011a09cc338822e81d300b400080070bda09e401e822104520a2424681e50b120f140b68357024e36c403b8b28805b088413c8001007a049401681d300b100b62ce862d0bf617f43188415086a162420a813b05e200b40748ebb1d7a1fba144c033086a1622046c08d0ea20eea13cd3f9000d01160228273a18e438c89c8f0f100a3e62123c1ad04f108fe89883f5226508860d5803c826308842ce854901ea4a7c28985271b321a3c3488c550795001e13980f50a920e841448007047e000401e859d02de0da4055824902f60e74134805d004e034c4c8935b013a091c21f8131245651cc29d8b232336091486d43dd82f602aa1e4d1390cd244d21d0c289035a00f21bbd0c721c644e478791350cd236f2186c6710cfa464a022c3dd00890a26003830d051202ac25d837701c609263618248851308fc0038288861b00f4003823f000208a409282890a9602ac13486c285130e740554273800e0152117c3a11f9905760f58f04805b3aac75387ee800f000401e83c9047e1cc432f822f000e06b434d8555005a0a241f6402d82f61334139815d01b2405480c8ff7011607ac016415d9f9a3dec7c3815d1e9509ce0bd90c721c644e4800815d8bee182a003c22f079208fc398865f07460c340ae80e31e0a07ac003415d847e197c1e48731000200f4117815d061a108434d8273024a1554144442182f60424266415d845e08fc1e48001007a1a3462a815c87bb09d400387d10f760f7486c910d232608e4788440f9eb63f1424d8fce87bb4e0c652427383a609cc3e887bb190607ac65d43c9847e00f41e4869b07ba010c04880d3090249ca1f6c03d0086516400043dd845e08fc19e83dd11da12ec071837687bb0e7447643c9800200f411f822f0d1a0cf40d6803380663c3c7cc80e522650576398865f0b3a05bc0d6821f061a17c430f812503a60e8c0f590c5221a057478243a39f9a3dec7c38dbd1db50e1e5ee8000861b11c486342898b3a05bc313861f1e7a04c439e843f185e0e7c24241d3873a12ec0f581d2808b3e640228f7a848f111c48a83a325f108fe13e8386845f00045ee803c83a74314122910c812305ec476403d83a60cc4000840f012208fc94f85fb0e2e06c40d983c30792526c2eb822f0eca15ec20a84191212117401e423f83a6024419883c9015502460e9842103a6103c000833101221874311862708161054092869b18aa0f7410f801b004252443d7817b1202133423189048123074c04881b282633cf41f64063890a0214186806326b22c7a048c09103a6103c00083310bd61a349b183c9099a526c01e81310896113429192b48123074c20780010cbe1cc419881b5065e1a3462a823f0122091c30f80eb043d08fe0bd84cd051208fc238d0e3227236f4787421f9e7a087a207c1d30662103c1e48058845f4d8c369803d08ba08ba21ac43508bb)) (q (ReplayFast.packedGroup 6 0x104418840538212001c0b8800101d20cf412484cd0c9a1a0403a806b024a046461080530b3a1b3c2d99437068203dc37d93570202449207bca87147227a45228713161901ae32680750d02197c2dd85f9021205c40f2862512221b3c79e85b3092a0d6c035818d072e014c0e38bc70d9a1264251825b27de0bd407b827481d3001c000810902e21bc41e181d10cbe1a0434181bb10e602dc2ef88fd00fa096c0e9943d0e1a1934074818d00a6071c9f783b10b8a06bc5288a4d08aa404a0e9c5f9236e11241f1863303ca085c13a87d1108e00bc02981c727de0ec42e641d186d200041e180070b7617e4084808d0cae4dcc38686df06ba0fbc1f191b9036a063438591cd044a1c1427d807d00da1ac407489d327de114402981c7076222ac528831d143d073624a869681e706541c68de701e61bec33481ae80a7014c89a41b58b6a06840cd8331002e0e3a0d8c93312f506b606c8fe683233f2406c901483171674114863283070f0c76e87c283030fa406e406f8f8601ba0bdc65314f105e620a848c82bb057476d412b8bfe04aa0b6c3ef083206bc079414987f219a48c640f381e64612095c3c30c5903ce8088257220903967fb81f11fcd016e02d8eda8197160c2e685c70762169c798409381263f12058d16d1f6a4e0c87c40998fa21f348fe9201013205f48c2901123ce441204cd0b50c0641fa049d18527064412041cadd15b61d2c56a405d80620df2029d015047a442201bc9cd289636a400381710002009c0cd80ab002e0e3c0254027878634b2003c001004e001c342817900022f740038001004e1a0434281b3006e009c00380530c9a034a029c001000e009c01b805300861a14341803d02de256c2ce85f91e7a1924213863510ca085c0bd80e880a7009c00080070d021a140da8007004e00dc32680d3000e0004013868502de00dc2fc868312b6167479e93f90c6a108410b934c80a313fc9f140398cf617041c140278002009c01c822317d2001c2fc862d0aca34942b388af0156167433589dd006e06dc028949b0a9901460558be906b60d74a4d8295151217543e386fb0083032c6864039804e00dc00080070bf209dc09286310cd618b46928be90abe15942b3859d060222bc1f180ab00720bb4289804108924e347c68e0b10b2062c1b2867b0e7e0efc28a8d890dd60d0c17340418002009c13b8631000e17e4316855f06020f8c01b8be90aca34942b388af015600e4176851309b6093a01cc549088210443238e2b269a134431a402780a2010401b8007000200e405582490132009c07281b0804f152400085f902de16743168229005a06b402e802706d24d6c011873901a64b0c24a840724b500e60288041006e000400385f9078618b44868039036602ec0498330807300041e180070bf200dc02083690c5a0d7438686df0452258c01c80b103721c2c120814909f6020c01e8052807300041e180070bf200dc02080510c5a0604114816f121a1b7c96b85af1d9e195c01c83e312fd03a65068a0b13be28243c98a1680a301440208001000e17e431580ab04921674197809901cb526c3608330813305ec5a3803c80a3000400385f901e501060008007008201440d98f4112c60f72028c5f90b5e529c32b8441237227e2020c03700821c3436f8001000e4b5c1e18369037206cc38288190e160d0439c835d00be010c35884c509f625847a0848b0cb60214028841102f600748d092c302561a9c445805301ca2aec62b8c6d18d612845ab405393a6283450589c7142e0b145044041800e00042fc85af0cae10f421c8441006e1b7c228854925ae0da42468ae1082a10440208331042610a2020c03706d20d741a08001000e17e42d786570b221c3436f854902de06b402081090f3a46840bd812b0eca282c4ef8a1314224b0c08a8aab0eae00e4653403781d2014c01b8001000e17e459f86550b6e02640dc814983661c2c02184fd24e502660008007167e03a401b809903650396072818301b219f480a41318f262bda046c08d0b1103ce1e1862a81d300dc00080070bf2273c06dc2770c5902c6058867f0cf644d2058d1330cfa462204cc96301d1016e78281f11ded014e02a8037800e05b402d80010d0a1a040d993f900862064341803700ba373c0984037800206cc10b822927f2010c40c86f103ca197c05b803d02f635fc47e8099026201f402983d7042209d41e987cf006e0fd43bf80b081233db40be8fc480b70004003868502da024406d94870c4e140431281e50d061a042fc833d039a085c1b4802711da2434043805b01e6039c23d405b867a431c89a91250df6438c8998f991d4a3aa40699371005a01749ad8043017e197c93983a90b9a210c42292011006016c17981c5238a074444c814928ca154406a913128160de202dc843062a16ac1a08361058e27dc0c8846f07ee0fc402d8e1b1c3a2ed46c181630e22310a0e6c0910002001c341816d01b61a1419e802d00ba08b404d80cc81b71a0434282290365024600080070d061a14048833d007b00f40e680da812300040b680070d0a086c048416d800205b462781d281333e647bd80991f91087e19e88ed04ca0a3a108d001050e44d20e9c001000e1a140bcc681036505b600080070d021a140dc4107814e3ce2079cf7b04723e1a06ac23f1f3102de1b883731b45) (q (ReplayFast.packedGroup 6 0x5fc4a940638a7a468440740618a5e029c076405b844a1a6a029c12d117a5122028c75515f1012e3ac8d8a80831e4c57c403f8d7629c201ed34d07fd00e63098617173500de38a82fe806b44ac5528f9680672aa4464402d8db2489a003c4f70799001676c8c751e050006016827d000e00140168067000209dc01980551672066c4e6835d0dd617e49c4865708861cfc28980d105d900ce5f481a500ce1c141e192450ad2066c3718d3c805b001c0028041000e00140339491005a001c00283eb066100b61c380330cbe00040038005007a06842ce803900ce034c0668087013a00b434d8c1f08fe481401f943d286e066c0c985690b4a16f4319949303ca4ae40258035006e44e489a90e3224a44c488c913b0b0605ac2fb86fb06d61a849244035806a21640589124807f23b419e803f00a609940838259055500fe0258037226a449412c86fb1b6636fc3a58dc0805b4e24326802d067900ce0008007000a00f40d0859d0072019c124805506d200cc1ae803f01a6066c07a856923b618b4206843103ca0e0c025803704b100fe2fc85bb0caa0d749524039800e00140208038807b085c5a64039807217a432f86f1000e0014033800107864a240dd80d107d6508c0668087007e3014487929b007a03a40dd88f500a25162029c15d1e1d01460f28035009600dc892904b169e04740414037845e038c7c38fc91f8a00dc7da404b9e5a3c3c7828f311e463ca401bc583015d00d601b804b05ea01440548f871f3200d47e640518f021e0c42387d5019609d489a404b9e1e3c1479893831db500f62fc93890c6600b40f2803d04ea1f443e788470efe012c17a80a91f8e3f242f785cc80973cb476d8f2b17863ca201ecf0f226a00f48984039800e001401c8041833e1b0406883308073001c002800100ce0da41f580d101a60cc406681a1013a21cc01f8243033630141ae890f007206c4223403f89f6480c121819a807b03540d740398bf21eda01bc093226100160038039034600fc0038039034e00dc01e869b0cbe067c030800100822d1c20a804b11da50f447d83a71ace15a42d284850c660ea41e381e501320514137904b226a42340029124808300e400381a7006e00f434d819f00c2000419885ff008250f4a1b88fb1ace02840f185bf0b7a189c007801f292601ac03140418072001c1b4819f066200042ff803f034e00dc01e869b1b52197c030817111da0cf402981e5008218940cb82d706b20b642bd828f03c61254007819100be263c1d483c1079e014427085a71d8d01060cf81a700c223ec6b3856b0b4a16fc2de804080a7087c09240418cbe0794313804107520f1c0289139226a42349c38f9880a306441d285830b9221143d6809102fa06b2020c08524ba49dc24280110a8e113c36585110a3a12cc028403f807a36a401b8039000e00040cf81a700c20da401f8331066621bc037403f80c2069c0b885ff0306017c0f1824304bd00f60208001006e1a0c05b80070072069c0cf822500c205c459e943d02ee0b5c19e821f007a049401f80b3237a051407e4041800200dc34180b7000e00e40d3819f044a16ec2fc8171251237ac02083ab05220d64a3b40378072001c030800100a6016c05580550492012c01b89cd289617fc5a381e30b7e16f41d3803d003e1cf4245806b82360f3c28c405b800e00e403081a70002014c0cf805b006e4a7c49d83330a26149c92e815880b7001c01c81a710e600041e180531b5205c402c808d009617fc5a38edd0c5600f496b809680a7067c0d385f90b760894a1e86548083089427c821500be078c198403980a609f40358039000e014c0ce81a5000202ac02a824904ee2734a2581250c6202841c68517032a010437d805a80d7014c13e800700a600041e180391b5205c403580270ad2036a035c6f10072001c029819d034a000402c808d04ee0494318812b071a145c020805b882a05240b6404187de061420680f28073001c02981a5000217e42dd86850602195403580ab049209dc31686310232166c1f191b9008205e403694a106ba016c01c91072026094c8bb405ba02a3cb406f91888083014c00080070b760c04342806b04ee18c48dc85f90caa04640928249033a069423e805b1c160d9437d80410dd608ec5f48255291a1f1c8e940418df651fc020408982660c7a020cbe9052a1f1c020406b800217e402986850786036a029c0070002014c5a3806b0096022426680ab11da03744e6868d082a06ec114818b1a46234a044c00100a62d1c035804b1b52001c0b88089253e17ec38b8ecf01ea03dc34d8415031606ea07bc181142502260008053168e01ac025800700b200bc2f480dd082a06ec114818b1a4615a42fe8473033501ae0008053000e17e42dd806b011203dc34085490bf205c41b481bb0e7216740c58a370816073207bc24901ba10540c589f9037502262fc8655067a1a0c06e406b800e0004029806b0a9216ec2fc817107860da439c835d239a00742bd8495029a04ec3f794610c9a0222035c00100a62cfc5ee821480a7001c000810900a601ac19e84cd139a512c02581b50142085c0dd406b80a636a40038171000201ac94f85fb0e2e3b3c074c49f037501ae0298da90212001c0b88001011a00bc2f4804b0d3617fc1e1836903763b7410b870b10820e0431984c5098e) (ReplayFast.packedGroup 6 0x25e278870d16ce31642568069199900fe38687570a62044c36f854905ca31041948bf5007e1fec27d878b0e16025c96b8d5e812f1b7c38687c3128e156a01fc6df0e1a35ec3e18d5a807714c436f870d007628a44f08a1d14121f0c3f38a1f288a116c510883b144500ee36f8c410652274c44a889307c2290a013c33f005a1b7c386803b153e2bec45f8adb13b22304563812d0186493414087a50f1200fc29d87fb09f6151414a870b115a156c5998479012e51f405183651ffa2d3c88e80d302720bbc7a080cb004e08ca01fca9f13b22b1c1a78115164a00fc4418aab163611e441d8b328077000436f870d0a621d5c11681310f8600ec07b83290d7e27cc56740f795222bbc4f9924c818b031467a40f195ea0744596407382261b7c17281231326041496b8dac80a327ac12f93cb148d00fe5928b13153e27644c68ac68077270c4e48793139500b601f802d007629ec6a38e1b165638745da8d0717ce0b9436d871106a601540ae87a30f5223b43cc888501be264c39b8def1b6618dc240836c807700fc016833d046213c401d403f805a00fc07b8271007e03dc19f802d008213c4039805104f101ce016803f01ee0104278833f000201440784041966e2ba456c8041153900b619f802d00e62d4c000833d00aa2ab4085827b06d20d040ca87a302ba2ada0cac11305d21e643f1896d059e0a9c0c6415da49a23b2039c195005b0cfc039802d1a9200040d1827b286e04ae68d8329198900b6039833f000200b45db8753176609eca1b8b8306522dba016c12b022613dc174833f00021b64039803f01ee071c10880c90f461e643f18e350eda264c01682cf00e2061c153827703723424a2a862082570cfc0008073165a087c13d943728bd01ce01f815d067e04ac3aa87590a7606b40058bbd13d62d845c3834302260ba42778b7517a21f9441b81cb00e6264c5cf8b930176120c9bc41ad8eaa4bcc56d4195801601e20aec75500162dfa095c1ad00160572064d3cb04aa058a01fc4e5067e032419e800100aa09ec1b4834102562ab40858113031a0b9455b81b116a600fc963418d83a6342201fc1131296141401f412b832a00ee0488079024e00ec25688e8819309dc145833f025609c44a481c700021b342728e05019224846678d09198a2b545b7824b18ba086c09680c32362403403b80d30bba3372064c21305d606346a480c91b0906361948229036904ae00084e5032a014413c80f1851e0ca40c6812a80a3014456c8a2b00d22dca028c00100a203c45438069178103c60008223065220ec09580f1148901460288b36832b002c3aa9345032a2dfc5d781130a5a00fa147ccef14562dcc6698ae718c109c66838d4704e2386a145c33f06b60a2613b8368850f04044b8419196fe34840c88d3284f337845e08a871b1e2b9c65c42738bae54d2138cbb50f26360a12fca470692285a0d2c23b034a2a320d6c339241505760ae893e813302640d6425b8dc213f42a94259869e0d4c65e421184222e0c1088c79069e346a12bc25706a20d4c5ad4257a9322ee212acc791482030c5c14247848e341211ec23d0e92361a129c749176501461948050849f12b46b64215842a2e0a0c6c18d1489090e19481d2839b03740e6422184424f143a5848e838f071c53d424180d235b211fc2e70f1a1d5ca294239847208f41948452847b01bc6c042398e921d5c68583291b0d04c654d813115ad08be1948a26845b2ae41948abc836b06d40888b7a8453333c6208d78844700041118757044b360c1948d06844734341948d88843f1d4c032421b843e086a110cad5042a2bd210fc001065215f210dc7551285084e1098af4842b0ca40004213965a2a6457287e11655078e0f18d82842308445bd834918d908461a2877283c7250c6c241d3a642341a0e8cad50f262a620e6cc311b05071e5208a7d144e27943f08a3481b7036c59441bb9c0e342c35e9266836b331429a8d3e8363341c70185351c3506b60d18d46834f1d5ca8c41a584f60152085c10b1a8d0576386815d1281068e04c8930807700ec6f0410b9a961d1c6a440f78a760d6c96d926d2722042c07b419782660ce46ec94cd26d1065633a8a9e832726444af419194762b9c638418d98fa35ac2568d1e83172b9c6f14185890205220c1cb431aad060646f88e108ea118c5c985dd174d05fe13d943c82fb2bf424e8ac882bb14fc0ae8755177505e609d8bc50ea22ef20bbcb750e961d545bb870d16e505b64e2870d020105763ab853e82931f0c2f385d082771d5c3a58bbe82571d545c2407992a21d5403c40ed84c603b2025c12b0eaa012a095c38b1b1d026617387570131042666a874b19ad041e60b8a2e81bb30c406e8d8e812302443aa80910e963552080c5930a1d03f62c68a2c81ef132c3729256812302446ab40f5a51217a413e88fb0b422194625800d03364fe2079c4910ff103a643c8d1481bf1b6c1a88b7c80c311bc03040dd8e96364206dc65f051503561f38e0c81a3035c37740cb8bae090a050c205014100b6174802c81670ac42c040b189a23692057c2630d7102a626b891281432c9c534409d983a304204cc7591aa5025e563826913b1024e6c587511b2502463a78d52806f487401b408797c214a2041c1fd1ea501be3ab874b1b1901b60a58a3280d74d341fd4067985e))))) (q (q (q (ReplayFast.packedGroup 6 0x264c16782d11b6a0a9c0c385ed2a06047a039c21516dd00fe054833f005a03c4a1f827b007e00ec0138361026601cc09580df11ae23645b782e5188200040918baa81bf1c44099833f287e0d0413d80010e521c9c06f890518ba1d941728c41194614ec27d87fb2a82244409040df8db609ec92687a10f461ea42e787e3110a037c39b8637022624844918ceb19ea06142f480cb19ba1a5448884e70ff633f2089c6db02260b9416882cf048a0944152912b21c2085c845412b82660cfc13d889d1136289c1728c410002274c091c53b09f61fecaa089110e521c9c090ceb722ea1564475407384f6044c5dc8a7f134e26946858dd919620b9429b924d03761e8c29d84fb0ff61e64aa08911132636dc3e185e7070a01ca054c33f005a03c4a1f827b007e00ec013862710761e9c06980a90e221b6c2a1811306c2066407f812113ca2d6c5b78ba3171a0b9406380df09ea0e6472a887e824300043948121024632640ad8c848247044c92680c30f46402c3cc82e50bc23372090c6db022628445328a51024218f427a8436824328444d68a6481530cfca1f8341015103c6013803b01e2048404687110db600fc089802d067e095c12980f702660004394872700b21d241238433249a0b9470087a30f52124429d87990fc6221413b899305a21cdc6d88245070a3a8c916912a824303c401f81130076009c0168bb914fe38646858dd9024218441728537026606ec29d8cb10922376470c8113249a09a43d187a50f32206c4c984571b6e37cc1c28547245a09dc89541219ba22ee2078c53d007e00ec013802d067e064c12b80a900021ca407b8749048e04cc4cc82e518823804248850d0ff6032c3148eb7163902a61f78113177229fc6858cb105ca1e4c9268d870f4606643cc87e301fe065c08f8993096e01c46db81870bda09dc0dc403f8076009c016803f13aa2a6419f8b2f0e221b6c45c88b7287e0d0413d822102662b0492687a9110a1cdc31b8dcb251217a4065869511f6470c488821704c100fe01d802701b500ee054803f0076009c01689eb16ea0b9419f8179287e0d0413d8bc502260d842f480cb01e22e7c237852f13120e5441880710fbe34c49fc40f18176189c41d823319fe1a52054c03f00762a7a01fc74b007e02a401d8027005a0cfc5bb8b8918820ca45d8828d09f60a4a054c74b007e044c09985310076009c01680a904f627b447188e516ee0b946208bf517622e5429d87c30bce0e146bf8072815300ec013813a807f1d2c01d8027154100ee013833f007613c401f80a906c250fc07b806901e103de11c8000815300fc01d84f1022a009c01686f1067e0794179810d015209640008277066a1fcc3fb87f5108e20f43e980f10cbe17a43ad86db01ee318c649826f05ca14bc8948bf50b9903de2788115249a12b43d18cf10f321f8c17292eb11fd03c602c84ad1bca03163a88ddc8153043408a833f0a6202a4a1f83410e9600042f48873018a3254632846f13120b94620839510622fd465480712412322c27d8ab31941031629884f1022a493425687a323aa33cc3cc883118821e6c42892390a9e01c46cf845109f60f6a054c10d09e21d2c02c8757095a377a01fc027067e00fc01d8115004e00b419f81e505e604cc08680a9151628b445188a514be0004046875105ca14bc13b92890bd2032c19a86b10fea499c3e989d304ea14ec3fd8ea31222156434a40a9826600ec013802d011a09ec3a588a9145e229c6208dcb251217a406589d30d8a14ec27d89110e1601ce05486948077009c19f803b06c250fc11085da807700ec013802d021a01cc58988bf11822b1c59d846f095a09dc09085db09da2c6c0c28b0880e7043401d8115004e00b43a581a71592230c4628b15069e12b427184b509da35449349441161500fe1b0943f011900ee2168027805a1c3419f8001004e00ec0958d4880770cfc016870d004e00ec00086df022601cc172803f14fa2edc657924d0f464b5c3cc89931b6901ce016870d004e00ec10886df12422dbc6678a27124604b4039827b0f8633740658dcb185e4acc062407398ba1c34667812d0dbe34140b292d719b900fe08986df0e1a0b941948c791706290492687a30f32264c96b8d5c807703c45724027867e000401686df0e1a009c01d84f1007e28ec0c8806916fd00fe298823f0f8600fc5b28c57143632fc3af8cc0807f14c4278832916f228c4a218d1902221e6c773885080772bac56f8aca804f0cfc000802d004e13c401d803f00e62dd46318097895a01a467840738dbe1c341728097050203dc46f88e116c2048c5de827b03020f84039412391c2237c17286df0e1a11e413480730a761fec27d8545052a1c2c4568365222d01ce2788073175e1e6441a931081ef044c1a293cb00d21e8c8ea87991062264c4c492d71b39025e2788b8718fe01a4127403f89e21b7c38688a3145a27ac12f88a5148e0144172812d05021e8c2758e33129620444e980ff097a14ec3fd84fb0a8a470414a870b115a0dd42e1855b06ca4b5c541911714aa19fc1da403b804e0cfc000802d0dbe14c43ab803b007e025c33680f716aa23344658b7104f61f0c5b4847510a220c440a80cb1b9630bc69692b30c6e27d45b540f7812e4f2c8ea8831131248e4428845108c601a44868ce7123633b466c82770309) (ReplayFast.packedGroup 6 0xcb419389a112b20d6c4df875104fa26ba010c8f71122008400d88cb019a030c03a8023000e04942b9817302de159c495862d0c263fea03ac92b000e04940b7802102ea006c44888f704ca01d448c933106b2232c06680c3016e09f448b8ffe816f05cc0b781711fda3fbc0f78fe080eb2244003812511ee09940b9832b037e09f48714067938a091c6844025a3f6193c06481da804734145b8816d000e04946688ad718be014c687401d864e000200ac067016e26e405b85710aea15e42b685651dde26cc05b8075002a15c42ba80250af20dc40118565003a1a4c4d18007024a4c3c51b84ef12de229406e897d0c6636a4a25852f014e02fc9e880ed01e102de03a80150ae215d4012857906e2008c2b2801d017a1d543a9899d0d26001c092930f146e22744b789770c66512c0538617129e4f4405b40bd80ce15c42ba85790ada15942818007024a019c03a80150ae215d4012857906e2008c2b2801d133e1d2c4de930f146e22844b789790c66512c053861727a2255c05bcf8f037e1d92033c007024a02dc05e836506ce039c2aa91a3000215c42ba85790ada15947778067065626ca05ec0b70e1a039a05bc007002a00940118565003a02dc06f80bd01e24f4419d886501c103c60038125002a15944328a3281bf03c438680de81e302dc29e8df5000e049403a8547002a00940118565003a4f4407889250286219453940f18a7a0dcc05b801d004637d403a854709260dc406680f115c21a5a078c53d016e37d40a58368816f001c03a857106e2008c2b2801d0c6618b498780cd016d039e13e819281c315c401181df046902de03a895f08fe02da06fc075032611fc48640dd934611bc4be40d987ca48ac20e40c9936a3012062c0c501b203847dd40c5a012039c7a440bb83ee3f8a059c0b31e8608347f540b38412081c7a640a983d23d4c24d8f8a813708040fa90370936439a03ec2b7212901ce04d8381237614a2038c875103901960b794a90de500b6016846d14a211a453c4051a0ae02cc159829d205900ee06193da805f281437a89f0805b27040894027a9c2511a003c027067e001c016802f17822edc4f58001153e13c4371833f16ea037c0bc87db00fa2e4c5cf803b00ee262441a88110f321e6c25f83b9076e170c0c48c8c805f00b4013833f01ee00bca1f835900e500be013833f01ee09eca1e802d00021d2c5468b8906522dda016c007004e0cfc0f28001005a00bc32f827b287a2a3403287db00fa014453e875d1c3e2cb46da8887018a044403b84f50fe21e8c19b87990f350146038811109e2014405480bb018b0444500928718fd02ee27887a323aa1e64418898919e226546ce405189e2014452a8a5f23aa119c29792ba80e310b459d8afb158e2c24038812d02c1019670d8a87197208c406e812709e22b9c6f0402f805a0cfc013802f00ca29f45968111195e385c06f8e1f14021e943c485a909f236d2032c06509e200b4013833f01be023402c80bb024e02a4062875115ce362a05dc11f004d01960168027067e037c2ed402f805a009c0038e1b150e069465c804b018604b459b8aa300d23782016c33f004e000439380650dc600b4017811101ee09ec3ed943f151a0d0406487a10f46173c408879901e201f405d832919d63374273846b00ee13d42f08cfd01fe13ec9f4870b06ea488a05dcccf1aba01dc27a879a80fb09ec546833f0a7a02ec3138389046e137c212807d1bd503c61178a40805f00b419f8001004e00bc13d8a8d28bd00be01680f101b500b6032833f00021cac013874b005a13c407b827b0fb650fca1e8a8d068200bc0348121065231945738cf2824332046b780c303a900be0178a5714921f9c233845b14c220ec53640f7804e0cfc06f80f7023f09dc546402d8e96019419f80010e56009c08f827b0fb650f454689db005a27cc585411f804e1d5c19f80df2a31019619f8001004e001c0d28225067e009c0d280070eae1d2c03284f1023e09eca1e833d11da0374093818a823f13c412480ab009601a4573837e80cb01940bf8aa6822b0d6404441138d5236c42358dd280e314bc5894007804e0cfc3788113000e2edc29f817f00f1001e19f80270de2044c00081a5001629f45968d85195e0444096849d06921e843d187a90fda173c4098799110a09dc1b4835d1c3e015436b834b1be220ec6eb818d1c3e1c5436b86f100aa13dc17580070a3e21c44c992c7058201c46da84f32665044e19f80010eaa009c37881a501e2090c61840f1867e009c06fc35d051102a66f28cbd15ce364a01dc46f08ea2e2a016c9db02fa2a82013c03b004e00b46a48d5714762dfc0938d3315d6539c4c4883123aa2804638403f83063522016c03b004e00b401f8d4b146a2dec19f8c6d06aa030c5728111288e1e843d187fd0b9e1e643a482e7287e0d8406f8d2f198a09ec078833f00021ca449b893523f234fc27d87fb2a82244405480ff028a17841c48d2703ae372c1708d50815314ec054927881e324dc49a845108d6052469340df84f6189c41d81990f4e34dc07f815b1a4d02a605183fd238100fe3a5803b004e2e0451e8c7301862bb437c8111067e50fc1a0812702c6073c69a403b807600fc684803b007e2edc596833f05ca00ec013803f1c3e0d4c53e8001022a1b6c0168caf249a1e8c13b87990fc6)) (q (ReplayFast.packedGroup 6 0x4be14f82b91f65006619d801882571d245db40b783d639ba037cbf91c6d006605b800717d201bca9384fb000614e403883c30c5a17fc2fe85fb0bf204c40928147013e04ac20c8bd9168a151c00c801f06ce0d8c067813b130e396c02c412b800e02dc1e1813117d201bca9384fb000614e4038862d0bfe019c092809f08320d9c066cd4117fa232414f82a1027101be00380b7078604c4037805881030aec157808081273124260406f819a02dc00383c3026204940df833b025601bc04940cd816e045c00383c30c5a17fc2fe85fb0262019c5f480030a7a033208bc4c7130503360048529130204bc61f40b7800e2fa409282872652056c0ae833b016e033405581bf022e440414f90f6822f0ae415690ee819b005419d8003000e14f402a854917d22ce4009829505a604bc14c948d139a109c9158019003e045ca31859b0cae03348dc84ff00aa3bcc29189cd000628fc21e814b083d056e0ad815d867608620adc33b02c2056c0038be926520a1c09280b702ba421c15182bb20f652348144161802a01540038be926520a1c59c8125002651644b1859d044e00443168427052e17e461f944b016e05760df80aa82b70d9c0038be9265242a402a8003024a422c0ad88c90bfe21ec31690a50b3619f4591853910ee132c31a821882b7001c5f4932921522ce400184150832428c850867f164612ac1c194a7075a42920a4c0150ade004ca93941f013d03a6074818c827738fc73581fd1d1104e681481eb1ea104c600a8b390c5a15cc2fc8d2c825708f46c24121a176081c7e940dd94ea04140f681f912c900e601c80dc823f001c60941018202041415080a1206d04166238f82820330cc0f681f905423e52028c05114e9036e53a80410542035a04fc56f0a5651ca03ac11f00ea452c157917480eb047c15d82a122c5014602082a3228a3f640f59114808344847d881eb21e9000e1b18075000e04940208055020a000c06d833b141d000e02080af000e0414606807500a2302c02a810110ea0494172833b27d2027c0bc80030fd1041602080af024201d4003805118162fac020805506c6040443a8401024a041419d93e9141e1bb4046854f014e3efc091c2a11f610486003807500a2302c5f5804100aa312c1b384011dea414c7b080e3011901460038075008201541b1870503420b8c028833b0dd9035e619904280a3001c03a804100aa1c142cb886501ae54ac057836303420b8c2f28367020210040928051023e0414694854f014e023208fd07320b60a8c8304051800e049406d800305ca014206bc4fb10b901462608205209101061b18075029e044c217807501ae04041b1833b028e053c089811f0802010402889cc81af053c0898249067602dc0a5836706c6001c09286ed1de61bac183871728de1d9c0cf82bf01563b7c13281bf1fea035c7c0405180ea04041b1833b028e053c089811f02960d9c00388750802049402082db09ba51dc0cf811907b229d461f802d091a014461982a122b9010605b80990502458402082e522924534783914a823f005405b800710ea004c0928597267e16bc60980ab084e0bdc0df86ab0d9a30fa089c01506c6004c00391a315e2180438b8c5b115d040603a8401000e008c5f28067022604041438c4b06c60d9c0a3913d141e44ac78a90530d56047416491208203001c092826711b6317203ac14b00ea001c092811300ce0d9c2008a3302023424035862082030d9c2008007024a28cc03a811300ce01ac080411380ce05b4386897081b70b9c30a86131a6502bea8d80da80eb0cec0a58075000e48dc05740ffa596504207bd3cf1c8902f605e820b228a07f405e40e19302300c71d40af8802001c070812480eb1004003812500ea02bc070c367146502de02581e28007001c0928b11020a000a057c0750802001c092836726962f7c15080b6813f50746b486131ad901d61b180e1015e001c8fd836300ea03fc07b80e103b6077404f85610ade111207bc4d909ae0b7c07b40ff800e392a07bc401000e04941a384d480eb0d9c03a40af800e4d3435280af17c101d62008147000e04945fe80f701fe4dd41028113054239d403a8f6a822739c403a8f6881ff001c09290331cba081403a941081ef39dc73982a11cbd039e00381251a86039c3b140f18a522f544da84d10c12133c36640ed97fa07f40ff93752821039e150876a81c3001c200812506ce021206fce6d140638e206ecbbd0c2a2e7a064c1fd041645141569120817f02f46f482ad03fe3e5205ecfd903fe3e9a042c6f3124e054404240af800e0ffa042c0af189a2fc47e082ad1ed502069a7911680eb47ec04a814302ae2ffa032c07500ca020422c84631ba502060bd8075810201d4230846514b501d60408a5908f23712032cded0ca611bc6e3405183da07e47cf4021813a1f7484a401b80a2162a009c013124224ac00d875704fa008a00dc013124224ac0b781710366006c2f487570045006e00986c71255004e0108075000e04942bb817302de004c2b3817500361b2c032892702a2350469d8032803705c40b781b31ae6004c00d85ed010902de0a88bca80eb0d9c010c007024a00840b9817500ea0c64000832d064e256203ac02100ea05cc0b78007024a29cc2b385730c66000419683271342256408688de80eb008400381250002) (q (ReplayFast.packedGroup 6 0x17a432f81dd1162040406888f52a7200dc15080c502121bc412583ef037207ac067819a82131bc4890911b04a6058c32f85e907de06bc88f40c581a223d410a8043018a3c32068cc770019031601485a10c12040410a8043049623d4a9c8f1f1c5a3b5c35281eb1e0201fe18480c50a5100a600686f100e208540218029001e22c4125803703ba1684288821f045e042412981630bd20fbc2018193054201fc77c8f0d1e3a3c6476b837b03d63c840ef8f0080ff0a841f7865f023a01fc88f81af223501fe32f83ef037207ac071819b046201fc8ab915b200a0ebc068407f835e01fc1d9915483733ebc0d78fac833743cc0d790f083270854021800d03ba22c408482530bd21444117816308060fbc32f86f1001e092c34d81df024605240b781af207e07ac7ae416f9dd607ac7684149a08207ac7af4123a0a23bb40d7904e821314442d081dd1162087c080824b006e085c06d400d820201c410a8043001a092c01b81dd0b4251941c992bd2572042406780db02461cf40cd82250371042645881dd0d9a4f9ca3281088247024401b410782463d82080c1490c1a01c4125803703ba168408081dd0d4e22c408340918122064a0a4c215001e22c40ee85a1013e06b2083d53927d250d2038c24b00e229d4067c215001e22c40ee85a10676041a062c8b1042a003c00685a1029101c609e814f045e058c35289ef116209dc3668071098e08dc8d085a103ba087c1298215001e0034125812902de0d8c0c48323019e0cf40e680c505f509de0a7822f0d4615ac2d081dd1162087c1298215008600342f4836327f21c2ca3b819a84a709dc0dd825306be549a0a4c53d029206d213bd473042509be21c893881230b940484239825e08e212ec3b100fd08f660d904c84733da41518f76846f1044436421f8d4e1e520dfc33b046d06c61818238830b43f48b981f91f79044e6a08021055e0ab481540ef806e42246a082c302a2411a01bc0ef006e0cec6678037000e342456a805318b900de19d80370226334c3aa8cd48227001c01b81131a2628ac07788d118c1044e00580ee806f06140898036825b23cc6314113800e09f42f4928904ea0f0c10f8da715c604261b1947680d709746714037800e00dc3a5814f029604240358a2f04ca3192035c367000e044c0358a3282130d9c0a5800701de0424519806b145e049c6798617291504261b3814b028e053c1b1800701de0424089823d048a123c5178cc7024e029c6794107813e06c201bc037000e318c1328a2c806f0424077826f020e001c68b832518c60d3409681bf006e1272137c00718c601ac0df834904dd061607781090046000c0338757145a11e40c28d03262220c48ea849d18c5061636f801309f614343858363030909c60ea8424821303bc56681090dbe335462c853104e2287213ac0cb01e909c60038265018605dc96b8cca82ef2ac442840ef96ea05dc5b787570e961d540118b7716e6001c4e687db151e18dc3268b5516d227845b5826501dd05de0038b6f16ea05dc3a5875516ce2ddc5b98b550cda01ac4f081bf04ca09be1b1836721c902b62bf80ac84d7165c0d5821d071109a661c914503f23e9a133d4f7036907962288984808f0794023426183ca1502012c1e50049058e0f28848824b07940b1407383ca01ca038c1e500e1001e003812481eb079407a406b83ca01aa01ec1e50079097e0f28b3880670794019408f83ca023a12cc1e507fd095e0f28d2284ab079418940d583ca035208cc1e50231094e0f28be8837b07940de412983ca04a2128c1e517dd093e0f2952a849707945f5424783ca30aa122c1e5141d090e0f28c12847f07944dd423d83ca312a11cc1e517c508de0f28e4a846707943b1423183ca2d32117c1e518b508b60f28c6884530794317422583ca19aa111c1e518dd08860f284a4843f07943e5421d83ca179210dc1e512d108660f28838842f07941c0421583ca2d62109c1e5248908460f287448417079477041e383ca5162026c1e5009907860f2884083bf07944fd41dd83ca302a0edc1e5082d075e0f291ce83ab07948fd41d383ca1e3a0e8c1e510ad073e0f2920e839707948dd41c783ca21920e2c21d024906ee0f28630836b079431941b183ca07820d6c1e503bd069e0f2831a834b2ca470b8007024a008c196800106762ecc6c080531955068e00380b102490686193832d1b15067e004819f03d2079c73c419f9d4e07bc736413f83320a9c81b81f51ea9011e023813f0fde49920ccc1991f2a07a47c14199840207d486f41978332065c10081e91da506660cf820103ea06620cfccc703d23e1408e8f528333438408e9036832f3b540fa8efe815309ac663409b9832026ca05840f03d640f424d91048137026c05488f0832b2b341958ada83272a9c55640c9800e512c32281de817f032405f4191800e049407f876281630cac0004015802a02c20c6c01512e9062e00a88ae831300543674187802a205a0c2c0151159060e00a85b2830300548d9417f802a07120bec0151a5505ee00a8ecc82e300542ec416d802a470a0b2c0150af5058e2b394ee82430c3c0908209041a3dc2085d2db00a902f605e90c0812302440854161841208347b5415b8b322b8a098c9ef1bee549a041c083206d02de05b8e3a810330fc0408092825f04bc7e082ad1f51) (ReplayFast.packedGroup 6 0xcc401981dd2476020c035819900863d4c1538f810b3a08a409786710045024e00381bb000e052404f8011066200cc0ee923b010601ac100813f002d01ae008800080870044003804303d20002021c0430022052404f83310066001c0ee923b01063e5403581ba8107001c0e88115039d01ae04f800702920044198803303ba010c7aa8f99054e005a021c011000e07d40004033800e052404f8011019e027c0a48011000e3064198822d2536026c2a789d3014e00cc2ce8017038e2b4c0118043015100ce003806b056a0aec7ad40118292027c00380370676058c019859d044e00340e38011053202060408c3f0126020c0f59123054244b2041c081026e3f02019c007006e052404f809d004200cc0a380b70586020a05bc037000e054c814409d800e052404f80b702c604040838141026100ce003809d03d604ec0b1833b006e052404f8021022603bca4682992056004415d803282270524003809f013a07ac01b827f028e044a04ec13b000e052404f80b702c60cec01b8e39013a05540a0948d24560404096409d813e05247b38007006e041c7a8809d02a70aec464413b800e058c19d80370292027c0f881e70276041c46782c31f4d04ee72080b7006e05540a0948d2456350408082ad1f4d02de09d80b703e2079c7214107800e058ca93853b0202041c2cc833b000600dc0a4809f0f2a27fc06687c3053200441c8414d80b6081c7f14149800e09f40dd4137810213041508fb2825f3e447d281e91f9904b611c812f1ed5047672081fb1c7103e608680f902370aa400b409f800e06ec5ee809f02960514086409f828a166400381b50bf606ec0b193290da2182404f853b09f64c6494287c309ae531a086c2bd002d011e0038017057a0aa40a980470d5a293a063c017149e0aa201dc03b16b6031c5d140fd8bfe031411f40e9a1723f44103917a81a3034445a89ea81cb45ac0fc8fb480cb11440329075005902ee7fd839b041202ea064c137019207dc10490828193444c0f790ba817702ec7fd40b381ca016a029c0531c1102c67eb9197040e42fa051cec11c9e081c73e409796962ea40638b6280b73d1c7a181ef1e9500f612c803d0e7e077c268891e805f016c01740718b3a06d2035cf851f2e07a47da405b9a9e1bec029c1611f7e081c853402f9a9e4d5c37d8dfe805307dc7df4027816610ea00bc27d002e00dca1b8028802f00dc000812d002e009c00380fd00d6065402984f1005e0cac04b8b74805f13c40968027000e03f45b3816f095a332c66685eb04fa120c02d4017805e005c0038bdd009a078c13e8043032e0652017c11d00e2028c00b8027000e03f401b812d06c2099413e8c2d04d6092c34a802f0d3a4a2431b864d16e6079467b4071802e009c00380370712063c096866d16ce0d3c65f405f83b6158c8cf4017804e001c03880b10bfe04a400b801f0236001c00781e3002e009c01b827d1ace4f34463805f0bd623ec0d985bd073e0be4602890f036902c600380370162090c0648029804e00a400340b180e200dc13e84b880e303f4003812d04ca00dc5a3814d012a06b42b0821d04fa01c2035c037199e02c4684402984ea03a2013c027006e064c074402782ee01ac29e80fd025a1f6c0038013021a3374684802711a2114422f8ccf19ea04cc1f1817d286200a40c0817f255e4bf2086c0fd000e05240b78adb11a20434566414981fa01a4567406b82ee04b43ed819b01fa030c003826503460184276814900d5068e07e8cdd1a1211ac013c0fd0186001c132803715aa234403b8027199e0d540648d0a8337001c07e8cd919d605bc568417784fa001c01b836900020d645b3832b16e905be0888265018605dc91a842a80a733245b28053197d03f65168a270e9628bc0b7870d01f905be003803701622872064c1330e360d6c96d8635063e4e4400f80c8805348a4a18802880e330b46038070829313b427884ef159e49fc56c4071968e02540d681a70ac201c410e8e6c825b317409681490e1a05bc62c419386ba2cf20b7cc63006e068a0a4c82f18c1048e6788ae718c5027e2b0809e81ab0354003411d806e2cf2062c6ad0189042613081c8820f088c00341018442001a031c86700c5038e12a8006802b135c00a40db848a001a068ce5107e5033e1c4804d1841031618b8be080ff01c47368e7d040639e2038c07103f6082475640719d8207fc753400997b6002476081f31cf1010610b81df0f5d00a61f1862302fd00360ee85a1042a092c458804302020034304802901a254e43528041018a01c477a8e2900fe05ba062c6f120a6094c0b1865f0bd20fbc091407183ba040406888f52a7215bc10a800f049600dc0388213035a036a038c04101a254e42b788f5001a1bc408080711162092c01b81dd0cbe17a406283ef02c6041c06d906f20e2038c0eb85c51fbd031600685e90cbe0104378810111620774062906f035e41c2062c00d0bd2197c02080d12a721a9401485a10c121bc4458824b03ba03140d78e651eba07ac03f903e818b010406895390d4a00a42d08609049607740a48e6700fd010606895390ade23d40808071042a003c12580370542031410981ad008103160ee88b10202003406888f52a7200dc03882a1018a042408e86f10496197c2f480cf02c6041c8af915901c60972067c071001a)))) (q (q (ReplayFast.packedGroup 6 0x1e640af8d750f36142403b94af1ac6010c0d04029823e012c024802900160d941728d8f01b63482025c013000e071c10a85610ac6062c13e804a80a3000c25c8c2d00fe301c0364045970e000c003801d16e900a60018029000d00de01b81f703d244aa021c7c30bce13f44358481030e167c3824037a1c2080c87f40358006016c05981f500060532012c0030b3207740a28331279a01142ff81b5004a00d406a80370622000c0ad95270d4a479201bc00303ba051419885ff0b3214f40da4035800607740a281e10661009600181dd028a0cc4021800303ba051419885ff0b3206d40128403094e01149e6831106d100962ff8599036a06b425484a700f5008600180a30412083471c401f8006046a00ccd1d07c6034a006c00304fa30b2002c0010007001c0018019000a001c1b3800d003e0cec9448079067a0304003801906ce003401b804d00220d8c09394510141007e00c80050b3a004c0c48367000e00340268bdd004a00dc0c181d3010100160038367003200340128037004200140288075193e087434e86950abe15842b1833b0286055c1698299291e007c02e945d0cb900160a88367003200341278025006e001419d824680430d9c00c800d004a00dc01081db049e158c01a8005048e08ec8cf403582a200861b380190296014200cc007004a0d9c0a5829b0022006430e8623028e00941b388c9053600dc0668035004201f404582bb027100d6995803515c50096003836700490176202826e804b0574012403580261fec27d805c804b052c04f833b03aa009438280ad006e021c0424025804a003419d81d5029600dc410885f04a21a9c07d819104362f8422280f7056e300c0374025801a0cec0a58037006a30040a08024813f06fc04f833b28e60f5204fc147013d01e603c8ab6813f00dc028809f016d02b61278050815317fc09a40a58cd219cc058409d831a0042041c32d064e020a04dc09d25ea026c8a2409da5ea080c0f49114813707dc876407b812a493a03ac09d00e90146006803700f60294006803714ea014461d407d80fa0aec15c902a80fb01f482a40938ac20872045c0930135014615d808a800b014406e800501520a8c1028268813b02740f68c3e814b0c0c084408785a600dc05e809f291a1ab44c08087057203da04fc09f17e60aec119408b987209a40458c34814308f4893409f858603fa03dc07500f6081404ec0a5156900d601a8bfc80f7027c2604023802e008a036c09503aa086434b402b8396085c34b4003800600ac04e801906ce00dc0a58147006b03b407340038142027400c836701f61a9c001806d10420c0c0d881d504a214f410d814b08461b4406280f3263900ae05680a1013a00641b380030d4e03ec01b806d0296051c0a7833b036200d40c8807b04360adc737802a815b02741b38037028e2ff2050c0a1013a00641b38037015a249a05bc14b017902860a3809d00320d9c05080ad80da0c0c0d882d303aa053c09e821b00aa031408b8528814300dc0a580bd017e350c1579411040a40ca04ec01906ce000c0a5809d0141029605282bb0542448a052d0550546411a04ec8b1001a00dc0a3809d14ea022c13482bb186640da050c367001a006405280a1187230d413440a1806e0d9c00c80a514ea0aec050814701ad028653a8037057600340508f55049e1c147838fa0814302842cb87250cf21bdc3828e20815329d4028896503da30f408240a5800622c400c809c813f027c7d982a11f81027e15d82af1f51027619d814f04e1022e01b81eb040a022a04dc2c3119d024e0fe81e705863d4a045d1150116051c821408b857643fa043c15101be038203dc51d0c1227bc96a405daa82059202bc53d05b9006e00d8016806748ec8f24029806600a487f820d1f0900a60fa80288067039487c403181d200c410682091edd00c619090aa805707540434005936e061453a802b03520012015c02b14ea26dc018803303f206748614033833a3de2018c02b006600c41b5857f136e05a42d580570daa017464b82c700f63e140fb85f5049a07047da8fb7006e074c04d8fa880f700ac01983b100f619cc056403394ea26dc04581f9041a43ec01990f8811729d44db8fb91f0a00cc0fb80e480bb1f0441687b910060ec417e8615015900ae53a89b721fe3efc0b581f5011645ac01b81a9006600148b883b100560dac2c1809322ea07740ce9061219a015c04e87b9014a200c081805c813b015c2d5816b192e3c4416381c3039e452c04dc283050a1da2049c1f522d600cc8b88583076207d48b5803706d605ac0ce90cd0b5601ec2e586bb0d66017440083150aba070c788407b8762211442588030ef20bf4053807a810731fc52380c3170d006e00d9056808b020c0228201040e39b2038c01525ad01ae13e8054806722c40e24011800e06ec0358011000e078419d8129001e1a14a2585ff006614ec13384c700e100ce003801103c20cec094801f001e00cc2ff81b50b32043c086406b8022001c035833b03c1020e08e804480d700442ff800702c606ec0da859d0b3201ac1b440718bfe06d42ce81bb0b32043407c8017021e0aa424880fc80d7031c086404383c2001a019c0110bfe01c40034011813e00440a483310066001c0ee923b010601ac0cc804301263d4c15380170292001c0088093013e) (ReplayFast.packedGroup 5 0x1c4019402d800a0004003806f00ce277404a827d00161c3407180410099000e13e8001000e000c2b4827304b62584023802d041e01ba001c27d00161c3400080070006095ca48804b042e0b540329433172e0014026c04d00a300ec046404d9fd20824811404b8002001c025808d00b2030c0bc8bb902560692001c27d00161c3400080070052016416a80490bda13e402d8003034a0b9c0bc8365069e00c2024c02d091a019a023c4fd12c200b40334017800e011c0088b47082a106400b806d00920362023c03f00ae00de1e180a880670f7c0d2846508ee368200bc3c30269004e00580130002001c00b830b0036007c0a2802500ad005e0098001000e01b4011803f009200441e1840b083209b4023400f800e0d6c02840018002001c019804d000e01ac0078005006e000402f821d000a168400b82b500f501ae5ee80008077034401d874b012d003e026805f04fa003c000405f86b6002a026c05d0002002c0038033002601a438d824b009900ce04a80930359003e02a85d31911000600380010356003c019805f191213ec90181ce80bf002c000800f00665194035800711621c6c31a8ef30996017c2584033800201f4019800a80fb000400381dd191209f4085800a801f0004003800b001e4b6c01981dd04fa0136644805480670d94019400f8002002c0268007035623d4382807d001e077ca25806b000101f6000800b000e06ac47a8705009a071c13e856100aa059c0d6404d80fa0d94034952d009901f61b28aae8007000c052407b8006026a00dc003003501e6001810c80ef000c03f40478006011a019c003006501d600191e4805f000c017400980060022013c003004d00c6001803080a7000c029403d800600f2037c003019101b6001819e80d3000c044406780060482030c00328fd01760018b3c80b7000c6a74057800612e2028c00304210136001923a8097000c05d4049800639ea022c0031c91010e0018c06807f000c1984029800608d2011c0031859007600181588027000c1b440018006002c0998013000e000400e832d0d1214cc1b483590122032c07a80af05ca00fa00ec003001650dc00bc01700cd004e00180070022013402b81e28017000c003800b0002004c667832b1a11004e19683271b09002e005800700261d5c0114013865a0012005c0030016001c56d801d15f5002e022800b19aa13c451680690245002e0018001008a002c0088007064e01a4523400b800e0c9c022800b00a2291c1208007064e291c13184f101060182005c003000e0c9c08884f1002600a41b4800b148e0d046c780691ada14bc4c48831106620d48ea84090ffa)) (q (ReplayFast.packedGroup 4 0x1ba43028063023202640558049069e0b340b88039005e3df40538b9c802b0004007827d0011004e000800f06ca0022008c00300a9003e0058133001e004429e801d00060004003801325b6015400f8015004a1a941b28074802b188c365801e8027001c00580110a7a05d4009830b062e00f4001805502ea004c005830b00b9004e001800b001e0004003803f002a148c38d871d00aa0cf404e869126e200ec0698034801f0044000841b0016000c0a2800f00264cac03c80548027000c000801b00a9000e0098003000e09f412f800b024a0f0c0b680a9002b0d9403440138026000c008800b000204cc00a803f0836005a00ac037000d000e00080030046002602b8095000e010c03b802a8007001c004821702e6000c002827d00161c3400081330a7a00540228021003a109403981bd0416009c0ec871d00a2062c8dc804e802b000c29e800b0266001c004821702e6006413e820f0ac2181c00a8bd525ae1c1c245854701e1002600c800304fa002c3868001000e00a40048413026602d402580eb0456526c06981b72342178c2eb816c8033001c0008003005a002c386827d0066002401481330a7a02d402580eb0456526c0698019036e468447c89cf02f500ce005870d04fa02340038173042e023c099853d0fae038c10792950ac2) (q (ReplayFast.packedGroup 1 0x160078001001209f40028001001e002405c8010800b004c000800f001604cc0b98003000e014c01880050042005402a824924da46d411d871b0dca) (ReplayFast.packedGroup 0 0xb00060014000800700a900060078001000a0032003c35b00c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34465 : (runProg 6 (evenMask 217) (s34465,get4 s34465 0) p34465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h80 h84 h87 h90 h92 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u96 (R u80 (R u78 Z806 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z815 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z817 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z819 78) 80) 96)
  have u20 := (R u84 Z989 84)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z7109,(R u1 Z3 1)⟩,⟨Z1109,(R Z4809 u72 72),Z1109,Z1109⟩,⟨Z1969,Z5451,Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R Z5853 u112 112),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3884,Z7415,(R Z167 u20 20)⟩,⟨Z1255,(R Z4898 u72 72),Z1255,Z1255⟩,⟨Z2081,(R Z5541 u87 87),Z2081,Z2081⟩,⟨Z2867,Z6350,Z2867,Z2867⟩⟩,⟨⟨Z463,(R Z4394 u87 87),(R Z7595 u92 92),Z463⟩,⟨Z1493,(R Z5023 u76 76),Z1493,Z1493⟩,⟨(R u45 Z2299 45),(R Z5640 u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3092,Z6807,Z3092,Z3092⟩⟩,⟨⟨(R u84 Z921 84),(R Z4656 u112 112),Z7777,(R u84 Z921 84)⟩,⟨Z1768,(R Z5257 u79 79),Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R Z5743 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,Z6959,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,Z7150,(R u65 Z29 65)⟩,⟨Z1134,(R (R Z4830 u72 72) u90 90),Z1134,Z1134⟩,⟨Z1992,(R Z5479 u126 126),Z1992,Z1992⟩,⟨Z2770,(R Z5869 u126 126),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),(R Z4040 u72 72),(R Z7446 u92 92),(R u65 Z239 65)⟩,⟨Z1310,(R (R Z4936 u76 76) u79 79),Z1310,Z1310⟩,⟨Z2178,(R Z5571 u87 87),Z2178,Z2178⟩,⟨(R u49 Z2902 49),Z6452,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4450 u90 90) u112 112),Z7639,(R Z587 u16 16)⟩,⟨Z1517,(R Z5043 u76 76),Z1517,Z1517⟩,⟨(R u109 Z2324 109),(R Z5661 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3153 u126 126),Z6836,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4702 u112 112) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 Z1819 107),(R Z5291 u79 79),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R Z5797 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,Z6977,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,Z7222,(R u65 Z63 65)⟩,⟨Z1153,(R (R Z4854 u72 72) u112 112),Z1153,Z1153⟩,⟨Z2032,Z5498,Z2032,Z2032⟩,⟨Z2809,Z6054,Z2809,Z2809⟩⟩,⟨⟨Z305,(R (R Z4116 u76 76) u126 126),Z7484,Z305⟩,⟨Z1326,(R (R (R Z4974 u76 76) u87 87) u112 112),Z1326,Z1326⟩,⟨(R u43 Z2224 43),(R Z5589 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2971,Z6586,Z2971,Z2971⟩⟩,⟨⟨(R u78 Z703 78),(R Z4508 u126 126),Z7674,(R u78 Z703 78)⟩,⟨Z1572,(R Z5210 u79 79),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5694,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3261 u128 128),Z6872,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1045,(R Z4732 u126 126),Z1045,Z1045⟩,⟨Z1870,(R (R Z5310 u79 79) u126 126),Z1870,Z1870⟩,⟨Z2626,Z5815,Z2626,Z2626⟩,⟨Z3506,(R Z6999 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R Z7253 u92 92),(R u65 Z117 65)⟩,⟨Z1172,(R Z4882 u72 72),Z1172,Z1172⟩,⟨Z2057,(R (R Z5518 u87 87) u90 90),Z2057,Z2057⟩,⟨Z2841,Z6182,Z2841,Z2841⟩⟩,⟨⟨Z363,(R (R Z4248 u79 79) u126 126),(R Z7568 u92 92),Z363⟩,⟨(R Z1410 u92 92),(R Z4993 u76 76),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2241 107),(R Z5622 u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3033 107),Z6736,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4594,Z7725,(R Z748 u16 16)⟩,⟨(R (R Z1624 u79 79) u87 87),(R (R (R Z5233 u79 79) u87 87) u126 126),(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u113 Z2507 113),Z5722,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,Z6913,Z3319,Z3319⟩⟩,⟨⟨Z1093,(R (R (R Z4771 u72 72) u79 79) u90 90),Z1093,Z1093⟩,⟨(R u45 Z1892 45),(R Z5432 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2668,(R Z5835 u126 126),Z2668,Z2668⟩,⟨Z3574,Z7068,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7131 u92 92),(R u1 Z9 1)⟩,⟨Z1113,(R (R (R Z4813 u72 72) u87 87) u90 90),Z1113,Z1113⟩,⟨Z1976,Z5457,Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z5857,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3892,Z7423,(R u1 Z195 1)⟩,⟨Z1275,(R Z4902 u72 72),Z1275,Z1275⟩,⟨(R (R Z2099 u72 72) u112 112),(R (R Z5557 u87 87) u126 126),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2873,Z6404,Z2873,Z2873⟩⟩,⟨⟨(R Z484 u14 14),(R Z4406 u87 87),Z7600,(R Z484 u14 14)⟩,⟨Z1500,(R (R Z5027 u76 76) u126 126),Z1500,Z1500⟩,⟨(R u45 Z2310 45),(R (R (R Z5645 u90 90) u112 112) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3102 u92 92),Z6811,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z954,(R Z4666 u126 126),Z7782,Z954⟩,⟨Z1774,(R Z5267 u79 79),Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z5747,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3395,Z6963,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7189,Z35⟩,⟨Z1140,(R (R Z4834 u72 72) u90 90),Z1140,Z1140⟩,⟨Z1996,Z5484,Z1996,Z1996⟩,⟨Z2779,Z5964,Z2779,Z2779⟩⟩,⟨⟨(R Z268 u14 14),(R Z4048 u72 72),(R Z7451 u92 92),(R Z268 u14 14)⟩,⟨Z1314,(R Z4957 u76 76),Z1314,Z1314⟩,⟨Z2201,(R Z5576 u87 87),Z2201,Z2201⟩,⟨(R u113 Z2930 113),Z6459,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4460 u90 90),(R Z7647 u92 92),(R Z591 u16 16)⟩,⟨Z1526,(R (R Z5047 u76 76) u112 112),Z1526,Z1526⟩,⟨(R u109 Z2328 109),Z5676,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3173 64),Z6849,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u84 Z1027 84),Z4711,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1837,(R Z5297 u79 79),Z1837,Z1837⟩,⟨(R u49 Z2578 49),Z5801,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3467,(R Z6982 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3797,(R Z7228 u92 92),(R u65 Z67 65)⟩,⟨Z1157,(R Z4858 u72 72),Z1157,Z1157⟩,⟨Z2044,(R Z5502 u112 112),Z2044,Z2044⟩,⟨Z2818,Z6068,Z2818,Z2818⟩⟩,⟨⟨Z320,(R Z4196 u79 79),Z7513,Z320⟩,⟨Z1361,(R (R Z4978 u76 76) u87 87),Z1361,Z1361⟩,⟨(R u107 Z2228 107),(R (R Z5596 u90 90) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2993 u126 126),Z6594,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4520,(R Z7692 u92 92),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1586,(R Z5216 u79 79),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5700 u112 112) u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u64 Z3266 64),(R Z6891 u92 92),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z1062,(R (R (R Z4738 u72 72) u76 76) u90 90),Z1062,Z1062⟩,⟨Z1877,(R Z5419 u87 87),Z1877,Z1877⟩,⟨(R Z2651 u20 20),(R Z5821 u126 126),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3525,Z7004,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,Z7261,(R u65 Z127 65)⟩,⟨Z1211,(R Z4886 u72 72),Z1211,Z1211⟩,⟨Z2061,(R Z5525 u87 87),Z2061,Z2061⟩,⟨(R u64 Z2845 64),Z6298,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z372,(R Z4350 u112 112),Z7572,Z372⟩,⟨Z1423,(R Z4999 u76 76),Z1423,Z1423⟩,⟨(R u43 Z2245 43),(R Z5626 u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3042 107),Z6742,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4608,(R Z7736 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u96 (R Z1673 u92 92) 96) u128 128),(R (R Z5238 u79 79) u90 90),(R (R u96 (R Z1673 u92 92) 96) u128 128),(R (R u96 (R Z1673 u92 92) 96) u128 128)⟩,⟨(R u113 Z2511 113),Z5728,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,Z6935,Z3325,Z3325⟩⟩,⟨⟨Z1097,(R (R Z4781 u72 72) u79 79),Z1097,Z1097⟩,⟨(R u109 Z1930 109),(R Z5437 u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2672 84),(R Z5841 u126 126),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3582,Z7076,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,Z7138,(R u65 Z21 65)⟩,⟨Z1125,(R (R (R Z4821 u72 72) u87 87) u112 112),Z1125,Z1125⟩,⟨Z1983,Z5461,Z1983,Z1983⟩,⟨Z2748,Z5861,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3998 u72 72) u90 90),Z7428,(R u65 Z221 65)⟩,⟨Z1293,(R (R Z4926 u76 76) u79 79),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5562 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2882,Z6416,Z2882,Z2882⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4416 u87 87) u126 126),Z7608,(R u43 Z519 43)⟩,⟨Z1506,(R Z5032 u76 76),Z1506,Z1506⟩,⟨(R u109 Z2315 109),(R Z5649 u90 90),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),Z6821,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4688 u126 126),Z7787,(R Z960 u20 20)⟩,⟨Z1780,(R Z5282 u79 79),Z1780,Z1780⟩,⟨(R u113 Z2549 113),Z5751,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3417,Z6968,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,Z7193,(R u1 Z39 1)⟩,⟨Z1144,(R Z4838 u72 72),Z1144,Z1144⟩,⟨Z2018,Z5488,Z2018,Z2018⟩,⟨(R Z2784 u126 126),Z5996,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4078 u76 76),Z7456,(R Z273 u14 14)⟩,⟨Z1318,(R Z4962 u76 76),Z1318,Z1318⟩,⟨Z2205,(R (R Z5580 u87 87) u112 112),Z2205,Z2205⟩,⟨Z2946,Z6498,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4468 u90 90),Z7653,(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1541 u32 32),(R Z5051 u76 76),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u45 Z2332 45),Z5683,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,Z6853,Z3211,Z3211⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R Z4715 u126 126),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1853,(R Z5302 u79 79),Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z5807 u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3493,Z6988,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,Z7233,(R u65 Z71 65)⟩,⟨Z1161,(R (R Z4871 u72 72) u112 112),Z1161,Z1161⟩,⟨Z2049,(R Z5506 u126 126),Z2049,Z2049⟩,⟨Z2830,Z6088,Z2830,Z2830⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4220 u79 79),Z7532,(R (R Z349 u72 72) u87 87)⟩,⟨Z1385,(R (R Z4983 u76 76) u90 90),Z1385,Z1385⟩,⟨(R u107 Z2233 107),(R Z5604 u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6714,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z714 78),Z4538,Z7702,(R u78 Z714 78)⟩,⟨Z1590,(R (R Z5220 u79 79) u126 126),Z1590,Z1590⟩,⟨(R u49 Z2491 49),Z5704,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3272 64),Z6902,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z1067,(R (R Z4744 u72 72) u76 76),Z1067,Z1067⟩,⟨Z1882,(R Z5424 u87 87),Z1882,Z1882⟩,⟨Z2659,Z5827,Z2659,Z2659⟩,⟨Z3547,Z7012,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z7283,Z141⟩,⟨(R Z1224 u20 20),(R Z4890 u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2065,(R (R Z5530 u87 87) u126 126),Z2065,Z2065⟩,⟨(R u64 Z2849 64),Z6306,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4360,Z7581,(R Z379 u16 16)⟩,⟨(R (R Z1438 u20 20) u32 32),(R Z5005 u76 76),(R (R Z1438 u20 20) u32 32),(R (R Z1438 u20 20) u32 32)⟩,⟨(R u43 Z2249 43),(R (R Z5630 u90 90) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3052,Z6755,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4620,(R Z7750 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5243 u79 79) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),Z5734,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,Z6940,Z3339,Z3339⟩⟩,⟨⟨Z1101,(R (R Z4800 u72 72) u90 90),Z1101,Z1101⟩,⟨Z1947,(R (R Z5441 u90 90) u126 126),Z1947,Z1947⟩,⟨Z2681,(R (R Z5845 u112 112) u126 126),Z2681,Z2681⟩,⟨Z3599,Z7089,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,Z7142,(R u65 Z25 65)⟩,⟨Z1130,(R (R Z4825 u72 72) u87 87),Z1130,Z1130⟩,⟨Z1988,Z5475,Z1988,Z1988⟩,⟨Z2756,(R Z5865 u112 112),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z231 65),(R Z4024 u72 72),Z7435,(R u65 Z231 65)⟩,⟨(R Z1305 u90 90),(R (R (R Z4932 u76 76) u79 79) u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2155,(R (R Z5567 u87 87) u112 112),Z2155,Z2155⟩,⟨(R Z2890 u128 128),Z6430,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4426 u90 90),Z7634,(R u107 Z558 107)⟩,⟨Z1513,(R Z5039 u76 76),Z1513,Z1513⟩,⟨(R u109 Z2320 109),Z5654,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3145 109),Z6832,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z982,(R Z4694 u112 112),Z7792,Z982⟩,⟨(R u43 Z1789 43),(R (R Z5287 u79 79) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z5792,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3434,Z6973,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z7216,(R u1 Z43 1)⟩,⟨Z1149,(R Z4846 u72 72),Z1149,Z1149⟩,⟨Z2025,(R Z5494 u112 112),Z2025,Z2025⟩,⟨Z2795,Z6042,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4104 u76 76) u112 112),Z7464,(R u78 Z291 78)⟩,⟨Z1322,(R (R (R Z4966 u76 76) u87 87) u90 90),Z1322,Z1322⟩,⟨(R u43 Z2214 43),(R (R Z5584 u87 87) u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2959,Z6570,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4498,Z7657,(R u80 (R u78 Z698 78) 80)⟩,⟨(R u96 Z1547 96),(R Z5055 u76 76),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u109 Z2360 109),Z5689,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3252,Z6866,Z3252,Z3252⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R Z4724 u126 126),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1862,(R (R Z5306 u79 79) u112 112),Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z5811,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3500,(R Z6994 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,Z7239,(R u1 Z100 1)⟩,⟨Z1165,(R Z4876 u72 72),Z1165,Z1165⟩,⟨Z2053,(R (R Z5510 u87 87) u90 90),Z2053,Z2053⟩,⟨(R Z2837 u87 87),Z6136,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z356,(R (R Z4236 u79 79) u112 112),Z7536,Z356⟩,⟨Z1404,(R (R Z4988 u76 76) u90 90),Z1404,Z1404⟩,⟨(R u107 Z2237 107),(R Z5617 u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3009 43),(R Z6721 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4546 u126 126),Z7714,(R u78 Z722 78)⟩,⟨(R u96 Z1599 96),(R (R Z5224 u79 79) u87 87),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2497 49),Z5718,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 Z3281 64),(R Z6907 u92 92),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z1088,(R (R (R Z4749 u72 72) u76 76) u126 126),Z1088,Z1088⟩,⟨Z1887,(R Z5428 u87 87),Z1887,Z1887⟩,⟨(R u84 Z2664 84),(R Z5831 u112 112),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3555,Z7032,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3875,Z7411,(R Z162 u20 20)⟩,⟨(R u84 Z1240 84),(R (R Z4894 u72 72) u112 112),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2069,(R (R Z5537 u87 87) u112 112),Z2069,Z2069⟩,⟨(R u64 Z2855 64),Z6314,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4372 u87 87) u90 90),(R Z7588 u92 92),(R u65 Z440 65)⟩,⟨Z1471,(R Z5009 u76 76),Z1471,Z1471⟩,⟨(R u107 Z2270 107),(R (R Z5636 u90 90) u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3067,Z6787,Z3067,Z3067⟩⟩,⟨⟨(R Z904 u20 20),Z4640,Z7771,(R Z904 u20 20)⟩,⟨Z1752,(R Z5247 u79 79),Z1752,Z1752⟩,⟨(R u113 Z2520 113),(R Z5738 u112 112),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3357,(R Z6949 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z1105,(R Z4805 u72 72),Z1105,Z1105⟩,⟨Z1959,Z5446,Z1959,Z1959⟩,⟨(R u113 Z2708 113),Z5849,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3606,Z7101,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7119,(R u1 Z4 1)⟩,⟨Z1110,(R Z4810 u72 72),Z1110,Z1110⟩,⟨Z1972,(R Z5452 u126 126),Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R Z5854 u112 112),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3885,Z7417,(R u84 Z177 84)⟩,⟨Z1257,(R (R Z4899 u72 72) u126 126),Z1257,Z1257⟩,⟨Z2087,(R Z5552 u87 87),Z2087,Z2087⟩,⟨Z2869,Z6366,Z2869,Z2869⟩⟩,⟨⟨Z469,(R Z4396 u87 87),Z7597,Z469⟩,⟨Z1497,(R (R Z5024 u76 76) u112 112),Z1497,Z1497⟩,⟨(R u45 Z2300 45),(R (R Z5641 u90 90) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3099 u128 128),(R Z6808 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u84 Z922 84),Z4660,Z7778,(R u84 Z922 84)⟩,⟨Z1769,(R (R Z5263 u79 79) u112 112),Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R Z5744 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3378,Z6960,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,Z7159,(R u65 Z30 65)⟩,⟨Z1137,(R (R Z4831 u72 72) u90 90),Z1137,Z1137⟩,⟨Z1993,Z5480,Z1993,Z1993⟩,⟨Z2772,Z5870,Z2772,Z2772⟩⟩,⟨⟨Z247,(R (R Z4042 u72 72) u126 126),(R Z7447 u92 92),Z247⟩,⟨Z1311,(R (R Z4953 u76 76) u90 90),Z1311,Z1311⟩,⟨Z2195,(R (R Z5572 u87 87) u112 112),Z2195,Z2195⟩,⟨(R u113 Z2921 113),(R Z6456 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4452 u90 90) u112 112),Z7641,(R Z588 u16 16)⟩,⟨Z1518,(R Z5044 u76 76),Z1518,Z1518⟩,⟨(R u109 Z2325 109),Z5662,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3160 64),(R Z6839 u92 92),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4704 u112 112) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u107 Z1827 107),(R (R Z5293 u79 79) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),Z5798,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3463,Z6978,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,Z7223,(R u65 Z64 65)⟩,⟨Z1154,(R Z4855 u72 72),Z1154,Z1154⟩,⟨Z2038,(R Z5499 u112 112),Z2038,Z2038⟩,⟨Z2810,Z6056,Z2810,Z2810⟩⟩,⟨⟨Z308,(R Z4118 u76 76),(R Z7491 u92 92),Z308⟩,⟨Z1327,(R (R Z4975 u76 76) u87 87),Z1327,Z1327⟩,⟨(R u43 Z2225 43),(R Z5590 u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2972,Z6588,Z2972,Z2972⟩⟩,⟨⟨(R u78 Z705 78),Z4510,Z7680,(R u78 Z705 78)⟩,⟨Z1583,(R Z5213 u79 79),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5696 u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3262 u128 128),Z6886,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1046,(R (R (R Z4734 u72 72) u76 76) u79 79),Z1046,Z1046⟩,⟨Z1874,(R Z5311 u79 79),Z1874,Z1874⟩,⟨Z2628,(R Z5816 u126 126),Z2628,Z2628⟩,⟨Z3517,Z7001,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R Z7255 u92 92),(R u65 Z118 65)⟩,⟨Z1201,(R Z4883 u72 72),Z1201,Z1201⟩,⟨Z2058,(R (R (R Z5519 u87 87) u90 90) u126 126),Z2058,Z2058⟩,⟨(R u64 Z2842 64),Z6198,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z365,(R Z4250 u79 79),Z7569,Z365⟩,⟨(R Z1411 u92 92),(R Z4995 u76 76),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2242,(R (R Z5623 u90 90) u126 126),Z2242,Z2242⟩,⟨(R u107 Z3035 107),(R Z6738 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4596,Z7728,(R Z749 u16 16)⟩,⟨(R u96 (R u80 Z1654 80) 96),(R (R Z5234 u79 79) u87 87),(R u96 (R u80 Z1654 80) 96),(R u96 (R u80 Z1654 80) 96)⟩,⟨(R u113 Z2508 113),(R Z5723 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,Z6915,Z3320,Z3320⟩⟩,⟨⟨(R Z1094 u87 87),(R (R Z4778 u72 72) u79 79),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1918 109),(R Z5434 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u84 Z2669 84),Z5836,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3575,Z7069,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7133 u92 92),(R u1 Z18 1)⟩,⟨Z1114,(R (R Z4814 u72 72) u87 87),Z1114,Z1114⟩,⟨Z1979,Z5458,Z1979,Z1979⟩,⟨Z2731,(R Z5858 u126 126),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3976 u72 72) u76 76),(R Z7424 u92 92),(R u1 Z200 1)⟩,⟨Z1276,(R (R Z4903 u72 72) u126 126),Z1276,Z1276⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z5558 u87 87),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2876,Z6406,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z492 78),(R Z4408 u87 87),Z7601,(R u78 Z492 78)⟩,⟨Z1503,(R Z5028 u76 76),Z1503,Z1503⟩,⟨(R u45 Z2311 45),(R (R Z5646 u90 90) u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6812,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4668 u126 126),Z7783,(R Z957 u20 20)⟩,⟨Z1775,(R Z5277 u79 79),Z1775,Z1775⟩,⟨(R u49 Z2530 49),(R Z5748 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3399,Z6964,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7190,(R u1 Z36 1)⟩,⟨Z1141,(R (R Z4835 u72 72) u90 90),Z1141,Z1141⟩,⟨Z1997,Z5485,Z1997,Z1997⟩,⟨(R Z2781 u126 126),Z5978,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4062 u76 76),Z7453,(R Z269 u14 14)⟩,⟨Z1315,(R Z4959 u76 76),Z1315,Z1315⟩,⟨Z2202,(R (R Z5577 u87 87) u112 112),Z2202,Z2202⟩,⟨(R u113 Z2934 113),Z6460,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R (R Z4462 u90 90) u126 126),(R Z7648 u92 92),Z618⟩,⟨Z1528,(R (R Z5048 u76 76) u112 112),Z1528,Z1528⟩,⟨Z2329,(R Z5678 u126 126),Z2329,Z2329⟩,⟨(R u64 Z3174 64),Z6850,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u84 Z1028 84),Z4712,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1840,(R (R Z5298 u79 79) u112 112),Z1840,Z1840⟩,⟨(R u49 Z2579 49),Z5804,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3488,Z6983,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,Z7229,(R u65 Z68 65)⟩,⟨Z1158,(R Z4868 u72 72),Z1158,Z1158⟩,⟨Z2046,Z5503,Z2046,Z2046⟩,⟨Z2819,Z6070,Z2819,Z2819⟩⟩,⟨⟨Z323,(R (R Z4202 u79 79) u90 90),(R Z7522 u92 92),Z323⟩,⟨Z1362,(R (R Z4979 u76 76) u90 90),Z1362,Z1362⟩,⟨(R u107 Z2229 107),(R Z5599 u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2994 u90 90) u126 126),Z6596,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4524,(R Z7693 u92 92),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1587,(R (R Z5217 u79 79) u112 112),Z1587,Z1587⟩,⟨(R u64 Z2449 64),(R Z5701 u112 112),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3267 64),Z6892,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z1063,(R (R Z4740 u72 72) u76 76),Z1063,Z1063⟩,⟨Z1879,(R Z5420 u87 87),Z1879,Z1879⟩,⟨(R Z2652 u20 20),(R Z5823 u112 112),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3540,Z7005,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,Z7262,(R u65 Z128 65)⟩,⟨Z1217,(R (R Z4887 u72 72) u126 126),Z1217,Z1217⟩,⟨Z2062,(R Z5526 u87 87),Z2062,Z2062⟩,⟨Z2846,Z6300,Z2846,Z2846⟩⟩,⟨⟨(R Z375 u16 16),(R Z4352 u112 112),Z7574,(R Z375 u16 16)⟩,⟨Z1429,(R (R Z5000 u76 76) u126 126),Z1429,Z1429⟩,⟨(R u43 Z2246 43),(R (R Z5627 u90 90) u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3044 107),Z6751,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4614 u126 126),(R Z7737 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5240 u79 79) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),Z5729,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3326,(R Z6936 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z1098,(R (R (R Z4782 u72 72) u79 79) u126 126),Z1098,Z1098⟩,⟨(R u109 Z1931 109),(R (R Z5438 u90 90) u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2673 84),Z5842,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3585,Z7078,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,Z7139,(R u65 Z22 65)⟩,⟨Z1126,(R (R Z4822 u72 72) u87 87),Z1126,Z1126⟩,⟨Z1984,(R Z5462 u126 126),Z1984,Z1984⟩,⟨Z2749,(R Z5862 u126 126),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z225 65),(R Z4006 u72 72),Z7430,(R u65 Z225 65)⟩,⟨(R Z1301 u90 90),(R (R Z4928 u76 76) u79 79),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5564 u87 87) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2885,Z6418,Z2885,Z2885⟩⟩,⟨⟨(R u43 Z522 43),(R Z4418 u87 87),Z7619,(R u43 Z522 43)⟩,⟨Z1507,(R (R Z5034 u76 76) u126 126),Z1507,Z1507⟩,⟨(R u109 Z2316 109),(R (R Z5650 u90 90) u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3115 45),Z6823,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z962,Z4690,Z7788,Z962⟩,⟨Z1781,(R (R Z5283 u79 79) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2550 113),(R Z5752 u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3418,Z6969,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,Z7198,(R u1 Z40 1)⟩,⟨Z1145,(R Z4843 u72 72),Z1145,Z1145⟩,⟨Z2020,(R Z5489 u112 112),Z2020,Z2020⟩,⟨(R Z2785 u126 126),Z6006,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4080 u76 76),Z7457,(R u78 Z281 78)⟩,⟨Z1319,(R Z4963 u76 76),Z1319,Z1319⟩,⟨Z2206,(R Z5581 u87 87),Z2206,Z2206⟩,⟨Z2950,Z6520,Z2950,Z2950⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4492,Z7654,(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1542 u14 14) u32 32),(R (R Z5052 u76 76) u126 126),(R (R Z1542 u14 14) u32 32),(R (R Z1542 u14 14) u32 32)⟩,⟨(R u45 Z2334 45),(R Z5685 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3216 64),Z6854,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z4716 u126 126),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1856,(R (R Z5303 u79 79) u112 112),Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z5808 u112 112),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3495,Z6990,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z7234,Z88⟩,⟨Z1162,(R Z4872 u72 72),Z1162,Z1162⟩,⟨Z2050,Z5507,Z2050,Z2050⟩,⟨Z2834,Z6118,Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4228 u79 79),Z7533,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1397,(R (R Z4985 u76 76) u90 90),Z1397,Z1397⟩,⟨(R u107 Z2234 107),(R Z5605 u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z6718,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z715 78),Z4540,Z7703,(R u78 Z715 78)⟩,⟨Z1591,(R Z5221 u79 79),Z1591,Z1591⟩,⟨(R u49 Z2492 49),(R Z5705 u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3275 64),Z6904,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z1068,(R (R Z4745 u72 72) u76 76),Z1068,Z1068⟩,⟨Z1884,(R Z5425 u87 87),Z1884,Z1884⟩,⟨(R u84 Z2661 84),(R Z5828 u112 112),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3548,Z7023,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z146,Z3866,Z7288,Z146⟩,⟨(R (R Z1226 u20 20) u32 32),(R Z4891 u72 72),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨Z2066,(R Z5531 u87 87),Z2066,Z2066⟩,⟨(R u64 Z2851 64),Z6308,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z406,(R Z4362 u126 126),Z7583,Z406⟩,⟨Z1466,(R Z5006 u76 76),Z1466,Z1466⟩,⟨(R u43 Z2250 43),(R Z5631 u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3059 64),Z6758,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4626,(R Z7759 u92 92),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5244 u79 79) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),Z5735,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,Z6941,Z3351,Z3351⟩⟩,⟨⟨Z1102,(R Z4801 u72 72),Z1102,Z1102⟩,⟨Z1955,(R Z5442 u90 90),Z1955,Z1955⟩,⟨(R u49 Z2682 49),(R Z5846 u112 112),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3601,Z7091,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,Z7143,(R u65 Z26 65)⟩,⟨Z1131,(R (R Z4826 u72 72) u90 90),Z1131,Z1131⟩,⟨Z1989,(R Z5476 u112 112),Z1989,Z1989⟩,⟨Z2757,(R (R Z5866 u112 112) u126 126),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4030 u72 72) u112 112),Z7440,(R u65 Z232 65)⟩,⟨Z1306,(R (R Z4933 u76 76) u79 79),Z1306,Z1306⟩,⟨Z2175,(R Z5568 u87 87),Z2175,Z2175⟩,⟨(R Z2891 u128 128),Z6434,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4438 u90 90),Z7636,(R (R Z559 u76 76) u79 79)⟩,⟨Z1514,(R (R Z5040 u76 76) u126 126),Z1514,Z1514⟩,⟨(R u109 Z2321 109),(R Z5658 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3147 109),Z6833,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4695 u112 112),Z7794,(R Z988 u87 87)⟩,⟨Z1807,(R Z5288 u79 79),Z1807,Z1807⟩,⟨(R u113 Z2554 113),Z5793,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3437,Z6974,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R Z7217 u92 92),(R u1 Z44 1)⟩,⟨Z1150,(R (R Z4847 u72 72) u126 126),Z1150,Z1150⟩,⟨Z2026,Z5495,Z2026,Z2026⟩,⟨Z2797,Z6044,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z293 78),(R Z4108 u76 76),Z7475,(R u78 Z293 78)⟩,⟨Z1323,(R (R Z4967 u76 76) u87 87),Z1323,Z1323⟩,⟨(R u43 Z2216 43),(R Z5585 u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2962,Z6578,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4500,Z7658,(R u80 (R u78 Z699 78) 80)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (R Z5056 u76 76) u126 126),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5691 u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3255,Z6869,Z3255,Z3255⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z4726,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1863,(R Z5307 u79 79),Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z5812 u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3501,(R Z6995 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,Z7244,(R u1 Z102 1)⟩,⟨Z1166,(R (R Z4878 u72 72) u112 112),Z1166,Z1166⟩,⟨Z2054,(R (R Z5514 u87 87) u90 90),Z2054,Z2054⟩,⟨(R Z2838 u87 87),Z6160,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z357,(R Z4240 u79 79),Z7537,Z357⟩,⟨(R Z1407 u92 92),(R (R (R Z4989 u76 76) u90 90) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2238 107),(R Z5618 u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3018 43),Z6722,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z736,(R Z4548 u126 126),Z7718,Z736⟩,⟨(R u96 Z1602 96),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2499 49),Z5719,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 (R Z3286 u32 32) 64),Z6908,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨(R Z1089 u87 87),(R (R Z4750 u72 72) u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1888,(R (R Z5429 u87 87) u126 126),Z1888,Z1888⟩,⟨Z2665,Z5832,Z2665,Z2665⟩,⟨Z3557,(R Z7043 u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,Z7412,(R Z164 u20 20)⟩,⟨(R u96 Z1242 96),(R (R Z4895 u72 72) u112 112),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2072,(R Z5538 u87 87),Z2072,Z2072⟩,⟨(R u64 Z2857 64),Z6316,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4378 u87 87),(R Z7590 u92 92),(R u65 Z449 65)⟩,⟨Z1477,(R (R Z5010 u76 76) u126 126),Z1477,Z1477⟩,⟨(R u107 Z2271 107),(R Z5637 u90 90),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3070 64),Z6797,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4642 u126 126),Z7772,(R Z905 u20 20)⟩,⟨Z1754,(R (R Z5253 u79 79) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z5739,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3359,Z6950,Z3359,Z3359⟩⟩,⟨⟨Z1106,(R Z4806 u72 72),Z1106,Z1106⟩,⟨Z1962,Z5448,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z5850 u126 126),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3608,Z7103,Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,Z7123,(R u1 Z7 1)⟩,⟨Z1111,(R (R Z4811 u72 72) u126 126),Z1111,Z1111⟩,⟨Z1973,Z5453,Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R (R Z5855 u112 112) u126 126),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3886,Z7419,(R (R Z189 u72 72) u76 76)⟩,⟨Z1258,(R Z4900 u72 72),Z1258,Z1258⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R Z5554 u87 87) u112 112),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2870,Z6368,Z2870,Z2870⟩⟩,⟨⟨Z475,(R (R Z4402 u87 87) u112 112),Z7598,Z475⟩,⟨Z1498,(R Z5025 u76 76),Z1498,Z1498⟩,⟨(R u45 Z2301 45),(R (R Z5643 u90 90) u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6809,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z934 u90 90),Z4662,Z7779,(R Z934 u90 90)⟩,⟨Z1771,(R Z5265 u79 79),Z1771,Z1771⟩,⟨(R u49 Z2526 49),(R (R Z5745 u112 112) u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3382,(R Z6961 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,Z7160,(R u65 Z32 65)⟩,⟨Z1138,(R (R Z4832 u72 72) u90 90),Z1138,Z1138⟩,⟨Z1994,Z5481,Z1994,Z1994⟩,⟨Z2773,(R Z5871 u126 126),Z2773,Z2773⟩⟩,⟨⟨Z251,(R (R Z4044 u72 72) u126 126),(R Z7448 u92 92),Z251⟩,⟨Z1312,(R Z4954 u76 76),Z1312,Z1312⟩,⟨Z2197,(R Z5573 u87 87),Z2197,Z2197⟩,⟨(R u113 Z2924 113),Z6457,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z589,(R Z4456 u90 90),(R Z7643 u92 92),Z589⟩,⟨Z1519,(R (R Z5045 u76 76) u126 126),Z1519,Z1519⟩,⟨(R u109 Z2326 109),Z5673,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3169 64),(R Z6842 u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4706 u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u107 Z1828 107),(R Z5295 u79 79),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,Z5799,Z2575,Z2575⟩,⟨Z3464,Z6979,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,Z7225,(R u65 Z65 65)⟩,⟨Z1155,(R Z4856 u72 72),Z1155,Z1155⟩,⟨Z2041,(R Z5500 u112 112),Z2041,Z2041⟩,⟨Z2815,(R Z6064 u92 92),Z2815,Z2815⟩⟩,⟨⟨Z309,(R Z4120 u76 76),Z7492,Z309⟩,⟨Z1330,(R (R Z4976 u76 76) u87 87),Z1330,Z1330⟩,⟨(R u107 Z2226 107),(R (R Z5593 u90 90) u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2975,Z6590,Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4512,Z7683,(R u80 (R u78 Z708 78) 80)⟩,⟨Z1584,(R Z5214 u79 79),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5698 u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3263,Z6887,Z3263,Z3263⟩⟩,⟨⟨Z1056,(R (R Z4736 u72 72) u76 76),Z1056,Z1056⟩,⟨Z1875,(R (R Z5312 u79 79) u126 126),Z1875,Z1875⟩,⟨Z2649,(R Z5818 u112 112),Z2649,Z2649⟩,⟨Z3519,Z7002,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3845,Z7258,(R u65 Z125 65)⟩,⟨Z1204,(R (R Z4884 u72 72) u112 112),Z1204,Z1204⟩,⟨Z2059,(R (R Z5520 u87 87) u90 90),Z2059,Z2059⟩,⟨Z2843,Z6208,Z2843,Z2843⟩⟩,⟨⟨Z366,(R Z4252 u79 79),Z7570,Z366⟩,⟨Z1416,(R (R Z4997 u76 76) u112 112),Z1416,Z1416⟩,⟨(R u43 Z2243 43),(R Z5624 u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),Z6739,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z750,(R Z4604 u112 112),(R Z7734 u92 92),Z750⟩,⟨(R u96 (R u80 Z1659 80) 96),(R (R Z5235 u79 79) u90 90),(R u96 (R u80 Z1659 80) 96),(R u96 (R u80 Z1659 80) 96)⟩,⟨(R u113 Z2509 113),Z5724,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3322,Z6933,Z3322,Z3322⟩⟩,⟨⟨Z1095,(R (R (R Z4779 u72 72) u79 79) u112 112),Z1095,Z1095⟩,⟨(R u109 Z1924 109),(R Z5435 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u84 Z2670 84),(R Z5837 u126 126),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3578,Z7070,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z7135 u92 92),(R u65 Z19 65)⟩,⟨Z1115,(R (R Z4815 u72 72) u87 87),Z1115,Z1115⟩,⟨Z1981,(R Z5459 u112 112),Z1981,Z1981⟩,⟨Z2734,Z5859,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3984 u72 72) u79 79),Z7425,(R u1 Z206 1)⟩,⟨Z1278,(R (R Z4922 u76 76) u79 79),Z1278,Z1278⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z5560 u87 87),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2878,(R Z6410 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z503 78),(R Z4412 u87 87),Z7602,(R u78 Z503 78)⟩,⟨Z1504,(R Z5030 u76 76),Z1504,Z1504⟩,⟨(R u45 Z2312 45),(R Z5647 u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6818,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z958 u20 20),Z4672,Z7784,(R Z958 u20 20)⟩,⟨Z1778,(R (R Z5280 u79 79) u112 112),Z1778,Z1778⟩,⟨(R u49 Z2531 49),Z5749,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3412,Z6965,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7191,(R u1 Z37 1)⟩,⟨Z1142,(R (R (R Z4836 u72 72) u90 90) u126 126),Z1142,Z1142⟩,⟨Z2006,(R Z5486 u126 126),Z2006,Z2006⟩,⟨(R Z2782 u126 126),Z5988,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z270,(R Z4064 u76 76),Z7454,Z270⟩,⟨Z1316,(R Z4960 u76 76),Z1316,Z1316⟩,⟨Z2203,(R (R Z5578 u87 87) u112 112),Z2203,Z2203⟩,⟨(R u113 Z2937 113),Z6478,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4464 u90 90) u126 126),(R Z7650 u92 92),(R u45 Z634 45)⟩,⟨Z1537,(R (R (R Z5049 u76 76) u112 112) u126 126),Z1537,Z1537⟩,⟨(R u45 Z2330 45),Z5681,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3176,Z6851,Z3176,Z3176⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4713 u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1849,(R Z5300 u79 79),Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R Z5805 u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3489,Z6985,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,Z7230,(R u65 Z69 65)⟩,⟨Z1159,(R Z4869 u72 72),Z1159,Z1159⟩,⟨Z2047,(R Z5504 u126 126),Z2047,Z2047⟩,⟨Z2821,Z6072,Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z4204 u79 79) u90 90),(R Z7527 u92 92),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1365,(R (R Z4980 u76 76) u90 90),Z1365,Z1365⟩,⟨(R u107 Z2230 107),(R Z5600 u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2995 u90 90) u126 126),Z6616,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4528,(R Z7695 u92 92),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1588,(R Z5218 u79 79),Z1588,Z1588⟩,⟨(R Z2457 u16 16),Z5702,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3269 64),Z6897,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z1064,(R (R Z4742 u72 72) u76 76),Z1064,Z1064⟩,⟨Z1880,(R Z5422 u87 87),Z1880,Z1880⟩,⟨(R Z2653 u20 20),Z5825,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3545,Z7006,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,Z7263,(R u65 Z130 65)⟩,⟨(R (R Z1222 u20 20) u32 32),(R Z4888 u72 72),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2063,(R (R Z5527 u87 87) u112 112),Z2063,Z2063⟩,⟨Z2847,Z6302,Z2847,Z2847⟩⟩,⟨⟨(R Z377 u16 16),Z4356,Z7576,(R Z377 u16 16)⟩,⟨(R (R Z1434 u20 20) u32 32),(R Z5001 u76 76),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u43 Z2247 43),(R Z5628 u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3045 107),Z6752,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4616 u126 126),(R Z7738 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5241 u79 79) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2513 113),(R Z5730 u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3327,Z6937,Z3327,Z3327⟩⟩,⟨⟨Z1099,(R (R Z4783 u72 72) u79 79),Z1099,Z1099⟩,⟨Z1939,(R Z5439 u90 90),Z1939,Z1939⟩,⟨(R u84 Z2674 84),(R Z5843 u112 112),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3591,Z7082,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7140,(R u65 Z23 65)⟩,⟨Z1127,(R (R Z4823 u72 72) u87 87),Z1127,Z1127⟩,⟨Z1985,Z5463,Z1985,Z1985⟩,⟨Z2750,(R Z5863 u112 112),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),(R Z4008 u72 72),Z7432,(R u65 Z226 65)⟩,⟨(R Z1302 u90 90),(R (R Z4929 u76 76) u79 79),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5565 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2888 u128 128),Z6422,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4420 u87 87),Z7628,(R u43 Z531 43)⟩,⟨Z1509,(R Z5035 u76 76),Z1509,Z1509⟩,⟨(R u109 Z2317 109),(R Z5651 u90 90),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3121 45),Z6825,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u84 Z970 84),Z4692,Z7789,(R u84 Z970 84)⟩,⟨Z1782,(R Z5284 u79 79),Z1782,Z1782⟩,⟨(R u113 Z2551 113),Z5789,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3432,Z6971,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,Z7200,(R u1 Z41 1)⟩,⟨Z1146,(R (R Z4844 u72 72) u112 112),Z1146,Z1146⟩,⟨Z2021,Z5491,Z2021,Z2021⟩,⟨(R Z2786 u126 126),Z6008,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4096 u76 76),Z7458,(R u78 Z282 78)⟩,⟨Z1320,(R (R Z4964 u76 76) u126 126),Z1320,Z1320⟩,⟨(R u43 Z2212 43),(R (R Z5582 u87 87) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2953,(R Z6534 u92 92),Z2953,Z2953⟩⟩,⟨⟨(R u109 Z663 109),(R Z4494 u112 112),Z7655,(R u109 Z663 109)⟩,⟨(R (R Z1543 u14 14) u32 32),(R Z5053 u76 76),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨(R u45 Z2335 45),Z5686,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3220 64),Z6857,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u84 Z1038 84),Z4720,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1858,(R (R Z5304 u79 79) u112 112),Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R (R Z5809 u112 112) u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3496,(R Z6992 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3814,Z7236,(R u1 Z89 1)⟩,⟨Z1163,(R (R Z4874 u72 72) u126 126),Z1163,Z1163⟩,⟨Z2051,(R Z5508 u126 126),Z2051,Z2051⟩,⟨(R Z2835 u87 87),(R Z6129 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4232 u79 79),Z7534,(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1401,(R (R (R Z4986 u76 76) u90 90) u112 112),Z1401,Z1401⟩,⟨(R u107 Z2235 107),(R (R Z5606 u90 90) u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2999,Z6719,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z716 78),Z4542,Z7712,(R u78 Z716 78)⟩,⟨Z1592,(R (R (R Z5222 u79 79) u87 87) u90 90),Z1592,Z1592⟩,⟨(R u49 Z2495 49),Z5706,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 Z3276 64),Z6905,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z1076,(R (R (R Z4746 u72 72) u76 76) u112 112),Z1076,Z1076⟩,⟨Z1885,(R (R Z5426 u87 87) u112 112),Z1885,Z1885⟩,⟨Z2662,(R Z5829 u112 112),Z2662,Z2662⟩,⟨Z3550,Z7027,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z152,Z3868,Z7398,Z152⟩,⟨(R (R Z1227 u20 20) u32 32),(R (R Z4892 u72 72) u126 126),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z2067,(R Z5533 u87 87),Z2067,Z2067⟩,⟨Z2853,(R Z6310 u92 92),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z414 1),(R Z4364 u126 126),Z7584,(R u1 Z414 1)⟩,⟨Z1467,(R (R Z5007 u76 76) u112 112),Z1467,Z1467⟩,⟨(R u43 Z2251 43),(R (R Z5633 u90 90) u112 112),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3063 64),Z6760,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4628,(R Z7764 u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,(R (R (R Z5245 u79 79) u90 90) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R Z5736 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,Z6942,Z3352,Z3352⟩⟩,⟨⟨Z1103,(R Z4802 u72 72),Z1103,Z1103⟩,⟨Z1956,Z5443,Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z5847,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3602,Z7095,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7146,(R u65 Z27 65)⟩,⟨Z1132,(R (R Z4827 u72 72) u90 90),Z1132,Z1132⟩,⟨Z1990,Z5477,Z1990,Z1990⟩,⟨Z2763,(R Z5867 u112 112),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4032 u72 72) u112 112),Z7442,(R u65 Z233 65)⟩,⟨Z1308,(R (R Z4934 u76 76) u79 79),Z1308,Z1308⟩,⟨Z2176,(R Z5569 u87 87),Z2176,Z2176⟩,⟨(R Z2892 u128 128),Z6438,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z579,(R Z4440 u90 90),Z7637,Z579⟩,⟨Z1515,(R Z5041 u76 76),Z1515,Z1515⟩,⟨(R u109 Z2322 109),Z5659,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3150 109),Z6834,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4696 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u107 Z1815 107),(R Z5289 u79 79),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R Z5794 u126 126),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3439,Z6975,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,Z7218,(R u1 Z45 1)⟩,⟨Z1151,(R Z4848 u72 72),Z1151,Z1151⟩,⟨Z2028,Z5496,Z2028,Z2028⟩,⟨Z2807,Z6050,Z2807,Z2807⟩⟩,⟨⟨(R Z296 u72 72),(R Z4112 u76 76),Z7479,(R Z296 u72 72)⟩,⟨Z1324,(R (R Z4968 u76 76) u87 87),Z1324,Z1324⟩,⟨(R u43 Z2222 43),(R (R Z5586 u87 87) u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2965,Z6580,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4504,Z7663,(R u80 (R u78 Z700 78) 80)⟩,⟨(R u78 Z1553 78),(R (R Z5208 u79 79) u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5692,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3258 u128 128),Z6870,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1042,Z4728,Z1042,Z1042⟩,⟨Z1866,(R (R Z5308 u79 79) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z5813,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3503,(R Z6996 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3825,Z7246,(R u65 Z115 65)⟩,⟨Z1167,(R Z4879 u72 72),Z1167,Z1167⟩,⟨Z2055,(R (R (R Z5516 u87 87) u90 90) u112 112),Z2055,Z2055⟩,⟨(R Z2839 u87 87),Z6174,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z359,(R Z4244 u79 79),Z7561,Z359⟩,⟨(R Z1408 u92 92),(R (R Z4990 u76 76) u90 90),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2239 107),(R (R Z5620 u90 90) u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3028 107),Z6725,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4550,Z7719,(R Z746 u16 16)⟩,⟨(R u96 Z1605 96),(R (R Z5231 u79 79) u87 87),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2505 49),(R Z5720 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R Z3290 u32 32) 64),Z6910,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨(R Z1090 u87 87),(R (R Z4769 u72 72) u79 79),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1889,(R Z5430 u87 87),Z1889,Z1889⟩,⟨Z2666,(R Z5833 u126 126),Z2666,Z2666⟩,⟨Z3569,Z7044,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3881,(R Z7413 u92 92),(R Z165 u20 20)⟩,⟨(R u96 (R u84 Z1245 84) 96),(R (R (R Z4896 u72 72) u112 112) u126 126),(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨Z2076,(R Z5539 u87 87),Z2076,Z2076⟩,⟨(R u64 Z2858 64),Z6334,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z455,(R Z4380 u87 87),(R Z7592 u92 92),Z455⟩,⟨Z1489,(R Z5011 u76 76),Z1489,Z1489⟩,⟨(R u107 Z2276 107),(R (R Z5638 u90 90) u112 112),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3076,Z6800,Z3076,Z3076⟩⟩,⟨⟨(R Z906 u20 20),(R Z4644 u126 126),Z7773,(R Z906 u20 20)⟩,⟨Z1755,(R Z5254 u79 79),Z1755,Z1755⟩,⟨Z2522,(R Z5741 u126 126),Z2522,Z2522⟩,⟨Z3372,Z6955,Z3372,Z3372⟩⟩,⟨⟨Z1107,(R Z4807 u72 72),Z1107,Z1107⟩,⟨Z1966,(R Z5449 u112 112),Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z5851,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3613,Z7107,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R Z7128 u92 92),(R u1 Z8 1)⟩,⟨Z1112,(R Z4812 u72 72),Z1112,Z1112⟩,⟨Z1975,Z5455,Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R Z5856 u112 112),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z194,Z3888,Z7421,Z194⟩,⟨Z1267,(R (R Z4901 u72 72) u126 126),Z1267,Z1267⟩,⟨(R Z2098 u72 72),(R Z5555 u87 87),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2872,Z6402,Z2872,Z2872⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4404 u87 87) u112 112),Z7599,(R Z480 u14 14)⟩,⟨Z1499,(R Z5026 u76 76),Z1499,Z1499⟩,⟨(R u45 Z2306 45),(R (R Z5644 u90 90) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6810,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z936,Z4664,Z7780,Z936⟩,⟨Z1772,(R (R Z5266 u79 79) u126 126),Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R Z5746 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3392,Z6962,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,Z7167,(R u65 Z34 65)⟩,⟨Z1139,(R (R (R Z4833 u72 72) u90 90) u112 112),Z1139,Z1139⟩,⟨Z1995,(R Z5483 u112 112),Z1995,Z1995⟩,⟨Z2776,(R Z5872 u126 126),Z2776,Z2776⟩⟩,⟨⟨Z263,(R Z4046 u72 72),(R Z7449 u92 92),Z263⟩,⟨Z1313,(R Z4955 u76 76),Z1313,Z1313⟩,⟨Z2200,(R (R Z5575 u87 87) u126 126),Z2200,Z2200⟩,⟨(R u113 Z2928 113),Z6458,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4458 u90 90),(R Z7644 u92 92),(R Z590 u16 16)⟩,⟨Z1524,(R Z5046 u76 76),Z1524,Z1524⟩,⟨(R u109 Z2327 109),(R Z5675 u112 112),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 Z3171 64),(R Z6844 u92 92),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4708 u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1833,(R (R Z5296 u79 79) u126 126),Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R Z5800 u126 126),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,Z6980,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,Z7227,(R u65 Z66 65)⟩,⟨Z1156,(R (R Z4857 u72 72) u126 126),Z1156,Z1156⟩,⟨Z2043,(R (R Z5501 u112 112) u126 126),Z2043,Z2043⟩,⟨Z2816,Z6066,Z2816,Z2816⟩⟩,⟨⟨Z310,(R Z4194 u79 79),Z7503,Z310⟩,⟨Z1360,(R (R (R Z4977 u76 76) u87 87) u126 126),Z1360,Z1360⟩,⟨(R u107 Z2227 107),(R Z5594 u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2986,Z6592,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4518,(R Z7688 u92 92),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1585,(R Z5215 u79 79),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5699 u112 112),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u64 Z3265 64),Z6888,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z1057,(R (R (R Z4737 u72 72) u76 76) u87 87),Z1057,Z1057⟩,⟨Z1876,(R (R Z5418 u87 87) u90 90),Z1876,Z1876⟩,⟨(R Z2650 u20 20),Z5819,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3521,Z7003,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,Z7259,(R u65 Z126 65)⟩,⟨Z1205,(R Z4885 u72 72),Z1205,Z1205⟩,⟨Z2060,(R Z5521 u87 87),Z2060,Z2060⟩,⟨Z2844,Z6216,Z2844,Z2844⟩⟩,⟨⟨Z369,Z4338,Z7571,Z369⟩,⟨Z1417,(R Z4998 u76 76),Z1417,Z1417⟩,⟨(R u43 Z2244 43),(R Z5625 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3041 107),Z6740,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4606,(R Z7735 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R u80 Z1665 80) 96),(R (R Z5236 u79 79) u90 90),(R u96 (R u80 Z1665 80) 96),(R u96 (R u80 Z1665 80) 96)⟩,⟨(R u113 Z2510 113),Z5726,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3324,Z6934,Z3324,Z3324⟩⟩,⟨⟨Z1096,(R (R Z4780 u72 72) u79 79),Z1096,Z1096⟩,⟨(R u109 Z1925 109),(R Z5436 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2671,Z5840,Z2671,Z2671⟩,⟨Z3581,Z7073,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7137,(R u65 Z20 65)⟩,⟨Z1124,(R (R Z4820 u72 72) u87 87),Z1124,Z1124⟩,⟨Z1982,Z5460,Z1982,Z1982⟩,⟨Z2744,(R Z5860 u126 126),Z2744,Z2744⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z3996 u72 72) u87 87),Z7426,(R u1 Z211 1)⟩,⟨Z1279,(R (R (R Z4924 u76 76) u79 79) u90 90),Z1279,Z1279⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5561 u87 87) u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2879,Z6414,Z2879,Z2879⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4414 u87 87) u126 126),Z7603,(R (R Z509 u76 76) u90 90)⟩,⟨Z1505,(R (R Z5031 u76 76) u112 112),Z1505,Z1505⟩,⟨(R u109 Z2314 109),(R (R Z5648 u90 90) u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,Z6820,Z3105,Z3105⟩⟩,⟨⟨(R Z959 u20 20),Z4684,Z7785,(R Z959 u20 20)⟩,⟨Z1779,(R Z5281 u79 79),Z1779,Z1779⟩,⟨(R u49 Z2532 49),(R Z5750 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3413,Z6967,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7192 u92 92),(R u1 Z38 1)⟩,⟨Z1143,(R (R Z4837 u72 72) u90 90),Z1143,Z1143⟩,⟨Z2008,Z5487,Z2008,Z2008⟩,⟨Z2783,Z5994,Z2783,Z2783⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4068 u76 76) u87 87),Z7455,(R Z272 u14 14)⟩,⟨Z1317,(R (R Z4961 u76 76) u112 112),Z1317,Z1317⟩,⟨Z2204,(R (R (R Z5579 u87 87) u112 112) u126 126),Z2204,Z2204⟩,⟨Z2942,Z6480,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4466 u90 90),Z7652,(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1540 u14 14) u32 32),(R (R Z5050 u76 76) u112 112),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u45 Z2331 45),(R Z5682 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,Z6852,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4714 u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1850,(R (R Z5301 u79 79) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z5806,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3491,Z6987,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,Z7231,(R u65 Z70 65)⟩,⟨Z1160,(R Z4870 u72 72),Z1160,Z1160⟩,⟨Z2048,Z5505,Z2048,Z2048⟩,⟨Z2827,Z6086,Z2827,Z2827⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4212 u79 79),Z7531,(R (R Z348 u72 72) u79 79)⟩,⟨Z1383,(R (R Z4982 u76 76) u90 90),Z1383,Z1383⟩,⟨(R u107 Z2232 107),(R (R Z5603 u90 90) u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2996 u90 90),Z6696,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4536 u112 112),Z7699,(R u80 (R u78 Z713 78) 80)⟩,⟨Z1589,(R Z5219 u79 79),Z1589,Z1589⟩,⟨(R u49 Z2490 49),(R Z5703 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3270 64),Z6898,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z1065,(R (R Z4743 u72 72) u76 76),Z1065,Z1065⟩,⟨Z1881,(R Z5423 u87 87),Z1881,Z1881⟩,⟨(R Z2654 u20 20),(R Z5826 u126 126),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3546,Z7007,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z139,Z3861,Z7274,Z139⟩,⟨(R (R Z1223 u20 20) u32 32),(R (R Z4889 u72 72) u112 112),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2064,(R Z5528 u87 87),Z2064,Z2064⟩,⟨(R u64 Z2848 64),Z6304,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4358,(R Z7578 u92 92),(R Z378 u16 16)⟩,⟨(R (R Z1435 u20 20) u32 32),(R Z5003 u76 76),(R (R Z1435 u20 20) u32 32),(R (R Z1435 u20 20) u32 32)⟩,⟨(R u43 Z2248 43),(R Z5629 u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3047,Z6753,Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4618,(R Z7739 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5242 u79 79) u90 90) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),Z5731,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,Z6938,Z3328,Z3328⟩⟩,⟨⟨Z1100,(R (R Z4799 u72 72) u87 87),Z1100,Z1100⟩,⟨Z1943,(R Z5440 u90 90),Z1943,Z1943⟩,⟨Z2675,(R Z5844 u112 112),Z2675,Z2675⟩,⟨Z3598,Z7086,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,Z7141,(R u65 Z24 65)⟩,⟨Z1128,(R (R (R Z4824 u72 72) u87 87) u126 126),Z1128,Z1128⟩,⟨Z1986,Z5474,Z1986,Z1986⟩,⟨Z2754,(R (R Z5864 u112 112) u126 126),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),(R Z4016 u72 72),(R Z7434 u92 92),(R u65 Z227 65)⟩,⟨(R Z1304 u90 90),(R (R Z4931 u76 76) u79 79),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5566 u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,Z6426,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z554 107),(R Z4422 u90 90),(R Z7633 u92 92),(R u107 Z554 107)⟩,⟨Z1510,(R Z5038 u76 76),Z1510,Z1510⟩,⟨(R u109 Z2319 109),(R (R Z5652 u90 90) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3143 109),Z6830,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4693 u112 112),Z7791,(R u84 Z971 84)⟩,⟨Z1784,(R Z5286 u79 79),Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R Z5791 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3433,(R Z6972 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,Z7215,(R u1 Z42 1)⟩,⟨Z1147,(R Z4845 u72 72),Z1147,Z1147⟩,⟨Z2022,(R Z5492 u126 126),Z2022,Z2022⟩,⟨Z2787,Z6036,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4102 u76 76) u112 112),Z7459,(R u78 Z290 78)⟩,⟨Z1321,(R Z4965 u76 76),Z1321,Z1321⟩,⟨(R u43 Z2213 43),(R Z5583 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2958,(R Z6556 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u109 Z664 109),(R Z4496 u112 112),Z7656,(R u109 Z664 109)⟩,⟨(R (R Z1545 u14 14) u32 32),(R (R Z5054 u76 76) u126 126),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨(R u45 Z2337 45),(R Z5688 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,Z6863,Z3237,Z3237⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z4722 u126 126),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1859,(R (R (R Z5305 u79 79) u112 112) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R Z5810 u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3498,(R Z6993 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R Z7238 u92 92),(R u1 Z91 1)⟩,⟨Z1164,(R Z4875 u72 72),Z1164,Z1164⟩,⟨Z2052,(R (R Z5509 u87 87) u90 90),Z2052,Z2052⟩,⟨(R Z2836 u87 87),Z6134,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z354,(R (R Z4234 u79 79) u112 112),Z7535,Z354⟩,⟨Z1403,(R (R Z4987 u76 76) u90 90),Z1403,Z1403⟩,⟨(R u107 Z2236 107),(R Z5607 u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3005 43),Z6720,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 Z717 78),Z4544,Z7713,(R u78 Z717 78)⟩,⟨(R Z1594 u32 32),(R (R Z5223 u79 79) u87 87),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u49 Z2496 49),(R Z5707 u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3278 64),Z6906,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z1077,(R (R Z4747 u72 72) u76 76),Z1077,Z1077⟩,⟨Z1886,(R Z5427 u87 87),Z1886,Z1886⟩,⟨(R u84 Z2663 84),(R (R Z5830 u112 112) u126 126),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3553,Z7031,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z159,Z3874,Z7402,Z159⟩,⟨(R u96 (R u84 Z1238 84) 96),(R Z4893 u72 72),(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨Z2068,(R Z5535 u87 87),Z2068,Z2068⟩,⟨(R u64 Z2854 64),(R Z6312 u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4370 u87 87) u90 90),Z7586,(R u65 Z434 65)⟩,⟨Z1468,(R Z5008 u76 76),Z1468,Z1468⟩,⟨(R u43 Z2252 43),(R Z5635 u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 Z3065 64),Z6784,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z883,(R Z4632 u112 112),Z7770,Z883⟩,⟨Z1742,(R (R Z5246 u79 79) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2519 113),Z5737,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3353,Z6944,Z3353,Z3353⟩⟩,⟨⟨Z1104,(R Z4804 u72 72),Z1104,Z1104⟩,⟨Z1958,Z5445,Z1958,Z1958⟩,⟨(R u49 Z2694 49),(R Z5848 u126 126),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3604,Z7098,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,Z7149,(R u65 Z28 65)⟩,⟨Z1133,(R (R Z4829 u72 72) u90 90),Z1133,Z1133⟩,⟨Z1991,Z5478,Z1991,Z1991⟩,⟨Z2764,(R (R Z5868 u112 112) u126 126),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),(R Z4036 u72 72),(R Z7444 u92 92),(R u65 Z237 65)⟩,⟨Z1309,(R (R (R Z4935 u76 76) u79 79) u126 126),Z1309,Z1309⟩,⟨Z2177,(R (R Z5570 u87 87) u126 126),Z2177,Z2177⟩,⟨Z2893,Z6442,Z2893,Z2893⟩⟩,⟨⟨(R Z586 u16 16),(R Z4448 u90 90),Z7638,(R Z586 u16 16)⟩,⟨Z1516,(R (R Z5042 u76 76) u112 112),Z1516,Z1516⟩,⟨(R u109 Z2323 109),Z5660,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3151 109),Z6835,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4700 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u107 Z1818 107),(R (R Z5290 u79 79) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),Z5795,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,Z6976,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,Z7220,(R u65 Z62 65)⟩,⟨Z1152,(R Z4853 u72 72),Z1152,Z1152⟩,⟨Z2029,(R Z5497 u126 126),Z2029,Z2029⟩,⟨Z2808,Z6052,Z2808,Z2808⟩⟩,⟨⟨Z300,(R (R Z4114 u76 76) u126 126),Z7483,Z300⟩,⟨Z1325,(R (R Z4972 u76 76) u87 87),Z1325,Z1325⟩,⟨(R u43 Z2223 43),(R Z5587 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2968,Z6582,Z2968,Z2968⟩⟩,⟨⟨(R u78 Z702 78),(R Z4506 u126 126),Z7665,(R u78 Z702 78)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R (R Z5209 u79 79) u90 90),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5693 u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3260 u128 128),Z6871,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1044,(R Z4730 u126 126),Z1044,Z1044⟩,⟨Z1869,(R Z5309 u79 79),Z1869,Z1869⟩,⟨(R u113 Z2617 113),(R Z5814 u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3505,(R Z6997 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R Z7248 u92 92),(R u65 Z116 65)⟩,⟨Z1168,(R (R Z4881 u72 72) u126 126),Z1168,Z1168⟩,⟨Z2056,(R (R Z5517 u87 87) u90 90),Z2056,Z2056⟩,⟨Z2840,Z6176,Z2840,Z2840⟩⟩,⟨⟨Z360,(R (R Z4246 u79 79) u126 126),Z7567,Z360⟩,⟨(R Z1409 u92 92),(R Z4991 u76 76),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2240 107),(R Z5621 u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3031 107),Z6735,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4552,Z7723,(R Z747 u16 16)⟩,⟨Z1611,(R (R Z5232 u79 79) u87 87),Z1611,Z1611⟩,⟨(R u113 Z2506 113),Z5721,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,Z6912,Z3318,Z3318⟩⟩,⟨⟨(R Z1091 u87 87),(R (R (R Z4770 u72 72) u79 79) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1890,(R Z5431 u90 90),Z1890,Z1890⟩,⟨(R u84 Z2667 84),Z5834,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3572,Z7049,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3883,Z7414,(R Z166 u20 20)⟩,⟨Z1254,(R (R Z4897 u72 72) u112 112),Z1254,Z1254⟩,⟨Z2078,(R (R Z5540 u87 87) u126 126),Z2078,Z2078⟩,⟨(R u64 Z2860 64),Z6336,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z459,(R Z4388 u87 87),(R Z7593 u92 92),Z459⟩,⟨Z1490,(R Z5022 u76 76),Z1490,Z1490⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5639 u90 90),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3080,Z6806,Z3080,Z3080⟩⟩,⟨⟨(R Z907 u20 20),Z4648,Z7776,(R Z907 u20 20)⟩,⟨Z1756,(R (R Z5256 u79 79) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z5742,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3373,Z6956,Z3373,Z3373⟩⟩,⟨⟨Z1108,(R (R Z4808 u72 72) u112 112),Z1108,Z1108⟩,⟨Z1967,Z5450,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z5852 u126 126),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3620,(R Z7108 u92 92),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34465 ok34465)
