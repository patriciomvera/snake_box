import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s38023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 6272523563778688778248) (lf 57349)) (node (lf 88253503491431971867082756) (lf 878296496611885096) (lf 6494019616045590200356) (lf 88253503491431971867082756)) (node (lf 12282388631) (lf 1143997876692123672) (lf 12282388631) (lf 12282388631)) (node (lf 778319) (lf 9150395804158429397038) (lf 778319) (lf 778319))) (node (node (lf 40134926082057) (lf 3244349) (lf 720654015100207116) (lf 40134926082057)) (node (lf 15637749897) (lf 136352529055808) (lf 7010609521500759752752) (lf 15637749897)) (node (lf 35738221977645) (lf 100060658843676) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911015) (lf 100060793143350) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 3162479) (lf 8707745985290935238668) (lf 783713206178758790)) (node (lf 8707709974640019669132) (lf 810742494416699408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 55530505183301) (lf 9150395795362336374814) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908913) (lf 116009483362340) (lf 1908913) (lf 1908913))) (node (node (lf 1261021641035644936) (lf 878296495538143256) (lf 8781496937186935144468) (lf 1261021641035644936)) (node (lf 11879686313) (lf 6420178589958019465240) (lf 11879686313) (lf 11879686313)) (node (lf 9003002017000365523092) (lf 1116985074618204200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255348797) (lf 130856044986478) (lf 8255348797) (lf 8255348797)))) (node (node (node (lf 1597579) (lf 3178789) (lf 747685508200841224) (lf 1597579)) (node (lf 8412490009117514285188) (lf 878304193596047406) (lf 7231970443788607258660) (lf 8412490009117514285188)) (node (lf 16711606441) (lf 86865713807388) (lf 16711606441) (lf 16711606441)) (node (lf 942147) (lf 1116988373153153070) (lf 942147) (lf 942147))) (node (node (lf 5033517067) (lf 3293511) (lf 747685508469276684) (lf 5033517067)) (node (lf 102816082649227) (lf 116561319460942) (lf 7231979464182001549372) (lf 102816082649227)) (node (lf 12685050028) (lf 136347495432220) (lf 12685050028) (lf 12685050028)) (node (lf 1117020816129425576) (lf 102259816398906) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12013723795) (lf 3219847) (lf 8707601871202370748430) (lf 12013723795)) (node (lf 61026049810447) (lf 819754091852234768) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259987013) (lf 86866519392286) (lf 57729259987013) (lf 57729259987013)) (node (lf 112434528969722038816768052) (lf 1062965519663857672) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7969714099905612644488) (lf 1144021517937393688) (lf 792724804620124198) (lf 7969714099905612644488)) (node (lf 133603213631667) (lf 7822176175558769311768) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777815) (lf 9150368781461153497132) (lf 1777815) (lf 1777815)) (node (lf 140204243271870) (lf 846767995786592294) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 8560027915313891016712) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 837769597188259894) (lf 6936777503711955402790) (lf 8486285992611741450374)) (node (lf 34638576115739) (lf 1116985074618007580) (lf 34638576115739) (lf 34638576115739)) (node (lf 8929278100447367282850) (lf 837768491032854580) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3539279) (lf 8560027917512914272268) (lf 42333143965709)) (node (lf 59927477723179) (lf 86863432089616) (lf 59927477723179) (lf 59927477723179)) (node (lf 69823216705583) (lf 1144050653250650140) (lf 69823216705583) (lf 69823216705583)) (node (lf 1941613) (lf 5235081280) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371656237060) (lf 4496523280) (lf 8781496933888400261134) (lf 83418980840616371656237060)) (node (lf 131403384971431) (lf 4832362512) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124496039062568972) (lf 9371900839435329765406) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523800631) (lf 950352989393338382) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164980977407000588) (lf 13086752796) (lf 846773497706807344) (lf 10478164980977407000588)) (node (lf 64324987297813) (lf 783709903146827800) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368537) (lf 9371765739143089799212) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 846774592051052594) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3375413) (lf 7010555456314998652936) (lf 10134560903)) (node (lf 92919941079177) (lf 954870335869190202) (lf 8707655929791062081578) (lf 92919941079177)) (node (lf 7010609527555859234970) (lf 95662343831580) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443613413) (lf 1144013269854945332) (lf 16443613413) (lf 16443613413))) (node (node (lf 43431850270727) (lf 3514795) (lf 6567833600744187363340) (lf 43431850270727)) (node (lf 95119232770189) (lf 819741997224149008) (lf 95119232770189) (lf 95119232770189)) (node (lf 860289795624386718) (lf 9150359766565317345310) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16040943791) (lf 139646433067080) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080579607) (lf 13086867472) (lf 7231862348601457147924) (lf 2080579607)) (node (lf 26941189365777) (lf 1144030862041055248) (lf 26941189365777) (lf 26941189365777)) (node (lf 1990867) (lf 9371729708147047514152) (lf 1990867) (lf 1990867)) (node (lf 16712130805) (lf 950363984912433172) (lf 16712130805) (lf 16712130805))) (node (node (lf 855771900802187414) (lf 819744752982736926) (lf 1062952876890751036) (lf 855771900802187414)) (node (lf 103915996881045) (lf 7822239225953552613400) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 1116987273641525292) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 1062965523287736382) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 7231754255613330292744) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 107213658587176) (lf 8707628904894762926116) (lf 88255274414894044026257412)) (node (lf 16577454263) (lf 954846689524039704) (lf 16577454263) (lf 16577454263)) (node (lf 1810593) (lf 9150404811357684154414) (lf 1810593) (lf 1810593))) (node (node (lf 79791760605869320014209030) (lf 3375425) (lf 8707502790911056789516) (lf 79791760605869320014209030)) (node (lf 25841543503883) (lf 116561319460936) (lf 8781496952580097933360) (lf 25841543503883)) (node (lf 4362575917) (lf 1144014369366392860) (lf 4362575917) (lf 4362575917)) (node (lf 1908841) (lf 1116992771199664182) (lf 1908841) (lf 1908841))) (node (node (lf 26939175837705) (lf 3482023) (lf 6124985643284297842702) (lf 26939175837705)) (node (lf 34637904994347) (lf 94562832187408) (lf 34637904994347) (lf 34637904994347)) (node (lf 97926681115943859833552900) (lf 819741998834958366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846332147) (lf 116009215262728) (lf 16846332147) (lf 16846332147))) (node (node (lf 1261056275853262856) (lf 819744752580083736) (lf 747687708834709540) (lf 1261056275853262856)) (node (lf 63225878470707) (lf 711652308840333336) (lf 63225878470707) (lf 63225878470707)) (node (lf 974937) (lf 954855485617045544) (lf 974937) (lf 974937)) (node (lf 892989) (lf 950357388916310052) (lf 892989) (lf 892989)))) (node (node (node (lf 1089541) (lf 3309861) (lf 846764700003172360) (lf 1089541)) (node (lf 30239724216359) (lf 107214061273134) (lf 9002857874867945439268) (lf 30239724216359)) (node (lf 16711590041) (lf 954849988058529820) (lf 16711590041) (lf 16711590041)) (node (lf 1990885) (lf 1116988373153202222) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3457353) (lf 846764700271607820) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 1144050655733727352) (lf 8707746011679214305340) (lf 8633859947400709554314)) (node (lf 35738356244511) (lf 116553870278684) (lf 35738356244511) (lf 35738356244511)) (node (lf 7449960523) (lf 1116994970222919738) (lf 7449960523) (lf 7449960523))) (node (node (lf 46730922074131) (lf 3473789) (lf 8781397854696597929998) (lf 46730922074131)) (node (lf 91277957943850287122137102) (lf 954862082686615568) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12101532535098123534404) (lf 1144001175226941470) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136905641205973) (lf 87970326142988) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1946378251) (lf 94568939094044) (lf 1044926383753330726) (lf 1946378251)) (node (lf 8929061900174174208146) (lf 6715389545532692463640) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023623) (lf 810742495758942252) (lf 2023623) (lf 2023623)) (node (lf 8523817025) (lf 1062965521677123622) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 11074117765) (lf 3522863) (lf 6494001586253917896712) (lf 11074117765)) (node (lf 26940786663461) (lf 107214598045750) (lf 8560136018197622521894) (lf 26940786663461)) (node (lf 94905178124558541550665754) (lf 819749693805658140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 98960878862388) (lf 7047258181) (lf 7047258181))) (node (node (lf 80999653353768227677749252) (lf 3473749) (lf 6272640659568023879692) (lf 80999653353768227677749252)) (node (lf 59926672416805) (lf 98959536390160) (lf 59926672416805) (lf 59926672416805)) (node (lf 69823216672799) (lf 756691603112132638) (lf 69823216672799) (lf 69823216672799)) (node (lf 13429720636300764741676) (lf 5235114048) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 99516071190661) (lf 107213658325008) (lf 738678309751390228) (lf 99516071190661)) (node (lf 105015105872015) (lf 136347495432208) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 6715389554328785485864) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712130791) (lf 950363984509779982) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 13086851100) (lf 1062946279820984368) (lf 1302559)) (node (lf 12148170917) (lf 6715425574329711493144) (lf 12148170917) (lf 12148170917)) (node (lf 778333) (lf 7822257251347178405932) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 1062965522482430002) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3522869) (lf 8781442887394336833544) (lf 11208351879)) (node (lf 128104984289447) (lf 1144016568389754938) (lf 8707664936990316838954) (lf 128104984289447)) (node (lf 9224218816401005428890) (lf 1116988373152940060) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16443547813) (lf 9150539922645040398388) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794823) (lf 3309923) (lf 8560081960708442816524) (lf 43432789794823)) (node (lf 130303739125901) (lf 1116979577059786768) (lf 130303739125901) (lf 130303739125901)) (node (lf 1144019320927797406) (lf 6862972508620426952734) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140203773485231) (lf 1144030862041055304) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691175943) (lf 136347495456784) (lf 6936741465019331723284) (lf 3691175943)) (node (lf 35737416605737) (lf 774702701744455704) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327672045589) (lf 7822230227550390878248) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712016089) (lf 1071972719723921428) (lf 16712016089) (lf 16712016089))) (node (node (lf 10805829785) (lf 89620801388574) (lf 1062953976402378814) (lf 10805829785)) (node (lf 9002857884217955877012) (lf 837753098406936600) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 1144008871808434220) (lf 1728667) (lf 1728667)) (node (lf 3408145) (lf 1062965523690389572) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 720654014831771656) (lf 1335429)) (node (lf 99517145063557) (lf 878300894926897196) (lf 7231916400593078714404) (lf 99517145063557)) (node (lf 135801968418983) (lf 9371900836136794882072) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 9150422825756193669166) (lf 876645) (lf 876645))) (node (node (lf 92368171745412) (lf 3522881) (lf 6124985642184786214924) (lf 92368171745412)) (node (lf 90068884478223274941366282) (lf 116561319460940) (lf 7010609522600271380530) (lf 90068884478223274941366282)) (node (lf 4094074909) (lf 102259816349724) (lf 4094074909) (lf 4094074909)) (node (lf 13282128667113555558440) (lf 1144014369366573110) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1225005488064806920) (lf 3342709) (lf 792721504877281294) (lf 1225005488064806920)) (node (lf 26941189316623) (lf 1144008871808172048) (lf 26941189316623) (lf 26941189316623)) (node (lf 1026937276495052932) (lf 837756396404949022) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224480056519836713138) (lf 950357387037261832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893321) (lf 89620398800920) (lf 846766900637040676) (lf 10268893321)) (node (lf 92487031301390908245950482) (lf 9150296712871999160344) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 679959) (lf 9150539916047970631720) (lf 679959) (lf 679959)) (node (lf 8523833455) (lf 1044951123033391140) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 1062937482117349384) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 107214463828020) (lf 8781695104366632828964) (lf 88859811120685952352403462)) (node (lf 136351657132184) (lf 783718697226534940) (lf 136351657132184) (lf 136351657132184)) (node (lf 1990887) (lf 9372062977818008420398) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3440973) (lf 1062937482385784844) (lf 13624500363)) (node (lf 26941055131685) (lf 783709901133381648) (lf 8781695117560772362300) (lf 26941055131685)) (node (lf 69823350956087) (lf 116553870311452) (lf 69823350956087) (lf 69823350956087)) (node (lf 16846266603) (lf 1144016568389828666) (lf 16846266603) (lf 16846266603))) (node (node (lf 46730922074117) (lf 3383707) (lf 6936768483318561112078) (lf 46730922074117)) (node (lf 131403519221931) (lf 100059853537296) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302231115) (lf 86866653708318) (lf 5302231115) (lf 5302231115)) (node (lf 1117027414004498644) (lf 846753701330124812) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671579275) (lf 98966985670684) (lf 801734202898137130) (lf 10671579275)) (node (lf 33538661834773) (lf 774702703892070424) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973385289) (lf 9150395803058917769260) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 950357389318963242) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3309873) (lf 8707610875103090622472) (lf 13221798021)) (node (lf 57727649128487) (lf 954863187500105782) (lf 8781532975879558823974) (lf 57727649128487)) (node (lf 103916399648939) (lf 94563100622876) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693605) (lf 1116991671687970868) (lf 7315693605) (lf 7315693605))) (node (node (lf 94567463469188) (lf 3424599) (lf 6567806579146423091212) (lf 94567463469188)) (node (lf 33538124849165) (lf 4832067600) (lf 33538124849165) (lf 33538124849165)) (node (lf 140200551866551) (lf 7822176178857304195102) (lf 140200551866551) (lf 140200551866551)) (node (lf 1957999) (lf 116553870327872) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 98966985670672) (lf 801728704534691860) (lf 810731505810817156)) (node (lf 7010555477762724118670) (lf 139646433034256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879339913230) (lf 774711499985092648) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17114783975) (lf 1071972719321268238) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777367054) (lf 116561319460892) (lf 855781796473192498) (lf 10551960982613777367054)) (node (lf 134702322573477) (lf 810731500911099928) (lf 134702322573477) (lf 134702322573477)) (node (lf 761883) (lf 94563100786732) (lf 761883) (lf 761883)) (node (lf 3293449) (lf 950367286131720252) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 8560136001704948105224) (lf 7305658333200028598407)) (node (lf 11879653541) (lf 10939367488) (lf 8707709972986590625834) (lf 11879653541)) (node (lf 35738222026797) (lf 98960341893148) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449944167) (lf 837769591081353270) (lf 7449944167) (lf 7449944167))) (node (node (lf 81605370723245044590043146) (lf 3228009) (lf 6936777489418304241676) (lf 81605370723245044590043146)) (node (lf 103915460010125) (lf 810740295393411088) (lf 103915460010125) (lf 103915460010125)) (node (lf 1441187619047702576) (lf 9371729702649489375262) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1958125) (lf 139646433083468) (lf 1958125) (lf 1958125))) (node (node (lf 12282175639) (lf 139646432993296) (lf 8560081965106489327636) (lf 12282175639)) (node (lf 91880723694654925561987088) (lf 83567715778584) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400632852) (lf 9371765736944066543656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007675) (lf 116009886548010) (lf 1007675) (lf 1007675))) (node (node (lf 352291) (lf 107212987547678) (lf 1062977066146562152) (lf 352291)) (node (lf 65425170161715) (lf 9371783742546483036184) (lf 65425170161715) (lf 65425170161715)) (node (lf 1810525) (lf 9371900847131911159852) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 1071984268823871592) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 6567707497755597504520) (lf 1335431)) (node (lf 125906229502117) (lf 878304193461829676) (lf 9002803831672416895012) (lf 125906229502117)) (node (lf 12282405033) (lf 783713199668314140) (lf 12282405033) (lf 12282405033)) (node (lf 942183) (lf 95662746632238) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 3227973) (lf 6936642381429482881036) (lf 1138699)) (node (lf 96218878664843) (lf 136352529055820) (lf 9002857882564526833714) (lf 96218878664843)) (node (lf 103916332548268) (lf 4832362524) (lf 103916332548268) (lf 103916332548268)) (node (lf 16712016101) (lf 9371900852629469298742) (lf 16712016101) (lf 16712016101))) (node (node (lf 3422724115) (lf 3424633) (lf 1062937482520002574) (lf 3422724115)) (node (lf 34637770743847) (lf 95661806960656) (lf 34637770743847) (lf 34637770743847)) (node (lf 4899528711) (lf 7822257243650597011486) (lf 4899528711) (lf 4899528711)) (node (lf 8121131061) (lf 855758701561626632) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877013) (lf 89620398850072) (lf 1062939682751217700) (lf 14563877013)) (node (lf 133602945179827) (lf 756688304577249304) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038938879508502) (lf 783720897994670124) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 140204578824383) (lf 950352991003951142) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 6493992579054663139336) (lf 2483200005)) (node (lf 127005875364007) (lf 1116991671687872547) (lf 6936741474914936373286) (lf 127005875364007)) (node (lf 34638710399027) (lf 92363808899100) (lf 34638710399027) (lf 34638710399027)) (node (lf 1925315) (lf 819754093328646196) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 3408207) (lf 6493992581253686394892) (lf 42333143932939)) (node (lf 33538124898341) (lf 83567178874896) (lf 33538124898341) (lf 33538124898341)) (node (lf 34638576148527) (lf 136347495546908) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040943819) (lf 9150539925943575281722) (lf 16040943819) (lf 16040943819))) (node (node (lf 83417800140907063963435012) (lf 3244417) (lf 7010609502809062080526) (lf 83417800140907063963435012)) (node (lf 105015240155279) (lf 102258876825616) (lf 105015240155279) (lf 105015240155279)) (node (lf 59929625468997) (lf 954849988058923038) (lf 59929625468997) (lf 59929625468997)) (node (lf 1117027413064843444) (lf 1098994316951322636) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 837756402512576650) (lf 107214866432028) (lf 1044928582776586282) (lf 837756402512576650)) (node (lf 64324987412501) (lf 9371720692151699734552) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973286937) (lf 819749695013699628) (lf 5973286937) (lf 5973286937)) (node (lf 3285391) (lf 1044951123436044330) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543626759) (lf 3227955) (lf 7010528434717234380808) (lf 1543626759)) (node (lf 57727112224777) (lf 107214866481210) (lf 6567833617236861780010) (lf 57727112224777)) (node (lf 105015911211163) (lf 810743593928343580) (lf 105015911211163) (lf 105015911211163)) (node (lf 15906709733) (lf 1116991671688036404) (lf 15906709733) (lf 15906709733))) (node (node (lf 94567463469188) (lf 3440987) (lf 8560054939110678544396) (lf 94567463469188)) (node (lf 97318390292645) (lf 136347495137296) (lf 97318390292645) (lf 97318390292645)) (node (lf 105015642808479) (lf 6862963501421172195358) (lf 105015642808479) (lf 105015642808479)) (node (lf 13503584176538450182222) (lf 1144030862041055296) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 954862087049461892) (lf 4496818192) (lf 1062937482922655764) (lf 954862087049461892)) (node (lf 8781505959783715618958) (lf 116553870327824) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 942163) (lf 9371720700947792756776) (lf 942163) (lf 942163)) (node (lf 2039929) (lf 950350790772703252) (lf 2039929) (lf 2039929))) (node (node (lf 88521357582479) (lf 139651063988252) (lf 1098976176351641650) (lf 88521357582479)) (node (lf 16443220149) (lf 6863008534118911098904) (lf 16443220149) (lf 16443220149)) (node (lf 614427) (lf 1144008871808335916) (lf 614427) (lf 614427)) (node (lf 3244301) (lf 1062965523153518652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134925950983) (lf 3473723) (lf 8707908112678497615880) (lf 40134925950983)) (node (lf 15637749925) (lf 116559171977280) (lf 8707908131370195288106) (lf 15637749925)) (node (lf 4094124085) (lf 1116991671687872540) (lf 4094124085) (lf 4094124085)) (node (lf 16577798375) (lf 9150422830154240180278) (lf 16577798375) (lf 16577798375))) (node (node (lf 86871016292486) (lf 3195245) (lf 8707709956493916209164) (lf 86871016292486)) (node (lf 6936768500368374268044) (lf 954855485616750608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1630403) (lf 810734799177547806) (lf 1630403) (lf 1630403)) (node (lf 1958065) (lf 1117009263874179150) (lf 1958065) (lf 1958065))) (node (node (lf 12282224791) (lf 734173610880778264) (lf 7010609506107596963860) (lf 12282224791)) (node (lf 11215908654132547092496) (lf 1116976278524887064) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9003002018649834406084) (lf 92363809095720) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816699) (lf 116011094507580) (lf 17114816699) (lf 17114816699))) (node (node (lf 1400995) (lf 1116979577060089886) (lf 6936723459416915230756) (lf 1400995)) (node (lf 11437512784544503578646) (lf 954846689523925016) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761933) (lf 810743594733699118) (lf 761933) (lf 761933)) (node (lf 3277077) (lf 1099009165123027054) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3473689) (lf 6567671468958578475016) (lf 90117)) (node (lf 88255274414894044227608610) (lf 783718705078321192) (lf 6936741473815424745508) (lf 88255274414894044227608610)) (node (lf 16577388723) (lf 954846689524023320) (lf 16577388723) (lf 16577388723)) (node (lf 1040479) (lf 6863008546213539004462) (lf 1040479) (lf 1040479))) (node (node (lf 79790579942186610048679940) (lf 3277117) (lf 6051171644292049518604) (lf 79790579942186610048679940)) (node (lf 8560081976655523119240) (lf 139648916504640) (lf 7231970450385677025328) (lf 8560081976655523119240)) (node (lf 35738221977629) (lf 100060793061404) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781927) (lf 954863182198341686) (lf 16577781927) (lf 16577781927))) (node (node (lf 9346855575561) (lf 3244399) (lf 8707908114877520871436) (lf 9346855575561)) (node (lf 8707709976289488437388) (lf 819749693805658128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336097181701) (lf 9371756724247253647390) (lf 42336097181701) (lf 42336097181701)) (node (lf 130857723297968) (lf 630578720192692232) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10330573011789929414664) (lf 783715955561054232) (lf 9002857866071852417044) (lf 10330573011789929414664)) (node (lf 97318457409704) (lf 6641539518842936737816) (lf 97318457409704) (lf 97318457409704)) (node (lf 729171) (lf 1144006672785080360) (lf 729171) (lf 729171)) (node (lf 8255283261) (lf 134154579869812) (lf 8255283261) (lf 8255283261)))) (node (node (node (lf 1335443) (lf 3195173) (lf 765699906710355976) (lf 1335443)) (node (lf 8412526037914533249156) (lf 95668450885678) (lf 8560136017098110894116) (lf 8412526037914533249156)) (node (lf 16711606425) (lf 86866250678300) (lf 16711606425) (lf 16711606425)) (node (lf 106994141370981130044981282) (lf 954858784151928878) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3375433) (lf 765699906978791436) (lf 9597722763)) (node (lf 129205167055019) (lf 136352529055822) (lf 8560145037491505184828) (lf 129205167055019)) (node (lf 1564735) (lf 139646432968732) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 954865381221597242) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 6494001589552452780046) (lf 7748434236364146507923)) (node (lf 61027123585063) (lf 98960341893136) (lf 61027123585063) (lf 61027123585063)) (node (lf 40136939708425) (lf 86866653610014) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905641320661) (lf 1071972718918615048) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269787) (lf 89620801110044) (lf 801732003874881574) (lf 1269787)) (node (lf 6863008549520194945170) (lf 9371702677753190219800) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728711) (lf 6715425585324827770924) (lf 1728711) (lf 1728711)) (node (lf 1148555360443678910) (lf 950363986120392742) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11074084997) (lf 3326251) (lf 8707601867903835865096) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 878304194132918326) (lf 7010564480006927826982) (lf 8486322021408760414342)) (node (lf 67624193450035) (lf 1144006672784883740) (lf 67624193450035) (lf 67624193450035)) (node (lf 1876069) (lf 837768491838160948) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3375445) (lf 8707601870102859120652) (lf 42334217707533)) (node (lf 59926403964941) (lf 92361661317136) (lf 59926403964941) (lf 59926403964941)) (node (lf 69823216705567) (lf 6346436652957855711262) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315742797) (lf 116553870278720) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516071190675) (lf 13086457872) (lf 9002857862773317533710) (lf 99516071190675)) (node (lf 105015105904783) (lf 5100797968) (lf 105015105904783) (lf 105015105904783)) (node (lf 12249124504285601153036) (lf 9372062969021915398174) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986798647) (lf 950357387439915022) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478164998020038606868) (lf 10939334684) (lf 855780696961564720) (lf 10478164998020038606868)) (node (lf 11363716799950764785684) (lf 7822203197156533583896) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2040025) (lf 837764092986343468) (lf 2040025) (lf 2040025)) (node (lf 3514795) (lf 950362887414054962) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 7231916385199915925512) (lf 11208302727)) (node (lf 128104447402149) (lf 1116994973108994106) (lf 8781442906086034505770) (lf 128104447402149)) (node (lf 9224227824150620029098) (lf 95662612267036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906676933) (lf 954862082686828596) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3162467) (lf 6936768482219049484300) (lf 25840603766799)) (node (lf 130303739125925) (lf 837756396002066448) (lf 130303739125925) (lf 130303739125925)) (node (lf 1144019321196298414) (lf 9371720695450234617886) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17114718439) (lf 136347495546952) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910023) (lf 116559171977232) (lf 9002749779680795328532) (lf 1677910023)) (node (lf 35737416622121) (lf 1144050653250650128) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728659) (lf 810740296198815784) (lf 1728659) (lf 1728659)) (node (lf 16712130793) (lf 950367283447365652) (lf 16712130793) (lf 16712130793))) (node (node (lf 855771900802187406) (lf 878301993499017246) (lf 1071960076145508412) (lf 855771900802187406)) (node (lf 134702859460773) (lf 9150404799263056248856) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 1144008871808401452) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 1071972722542493758) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 8559919828922833928200) (lf 1106053)) (node (lf 99517413531813) (lf 107213658619944) (lf 8781415881189735350308) (lf 99517413531813)) (node (lf 12282290327) (lf 1116976278525296664) (lf 12282290327) (lf 12282290327)) (node (lf 1777825) (lf 9371765740242601426990) (lf 1777825) (lf 1777825))) (node (node (lf 79791760605869320014209028) (lf 3408193) (lf 9002650696090946486284) (lf 79791760605869320014209028)) (node (lf 58827831894059) (lf 136352529055816) (lf 9002857881465015205936) (lf 58827831894059)) (node (lf 4362575901) (lf 102258876825628) (lf 4362575901) (lf 4362575901)) (node (lf 66527500509225) (lf 1144014369366540342) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1224988445433233416) (lf 3178869) (lf 6936642382528994508814) (lf 1224988445433233416)) (node (lf 26941189349391) (lf 94563234840592) (lf 26941189349391) (lf 26941189349391)) (node (lf 125358554259650) (lf 7822239229252087496734) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443662515) (lf 950349690455752712) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056275853246472) (lf 878304192119652376) (lf 765702107344224292) (lf 1261056275853246472)) (node (lf 63225610002451) (lf 711652309108768792) (lf 63225610002451) (lf 63225610002451)) (node (lf 729111) (lf 1116985074618302504) (lf 729111) (lf 729111)) (node (lf 7852630077) (lf 950362886474530852) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 872488965) (lf 3326245) (lf 855771899257929736) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 107214061289518) (lf 8707718976887310499876) (lf 88859811120685952419553314)) (node (lf 16711491737) (lf 1116979577059786780) (lf 16711491737) (lf 16711491737)) (node (lf 1876163) (lf 1144009971320078382) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3539273) (lf 855771899526365196) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 1144050657881211000) (lf 8781532987974186729532) (lf 8633913990596238000266)) (node (lf 69823350956091) (lf 136347495497756) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449960491) (lf 1144016568389795898) (lf 7449960491) (lf 7449960491))) (node (node (lf 46731190509587) (lf 3506557) (lf 6494019603950962294798) (lf 46731190509587)) (node (lf 97318524510375) (lf 1116991671687872528) (lf 97318524510375) (lf 97318524510375)) (node (lf 12101460469257547055112) (lf 954849988058873886) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136905641205941) (lf 116009215295500) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3959660571) (lf 107213926793244) (lf 1062940782262845478) (lf 3959660571)) (node (lf 8929061901273685835922) (lf 6862963498122637312024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023575) (lf 810742496027377708) (lf 2023575) (lf 2023575)) (node (lf 991297) (lf 1071972720931880998) (lf 991297) (lf 991297)))) (node (node (node (lf 13221601413) (lf 3178801) (lf 6936723444023752441864) (lf 13221601413)) (node (lf 22542605918217) (lf 107214598111286) (lf 8707709970787567370278) (lf 22542605918217)) (node (lf 94905178124558541550600218) (lf 837764092583575580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 98961147297844) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000833945388945089052676) (lf 3490133) (lf 6494001588452941152268) (lf 81000833945388945089052676)) (node (lf 33538393350157) (lf 100059182235664) (lf 33538393350157) (lf 33538393350157)) (node (lf 69823216607263) (lf 756691603649003550) (lf 69823216607263) (lf 69823216607263)) (node (lf 15906726061) (lf 116553870311488) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108257235077) (lf 94568939094032) (lf 747685509006147604) (lf 117108257235077)) (node (lf 131404458746023) (lf 139646432968720) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322920488879339946054) (lf 6862963506918730334248) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16712130743) (lf 950367283044712462) (lf 16712130743) (lf 16712130743))) (node (node (lf 10551960965571011592206) (lf 10939383836) (lf 1071953479075741744) (lf 10551960965571011592206)) (node (lf 12148170901) (lf 6862999526919656341528) (lf 12148170901) (lf 12148170901)) (node (lf 761939) (lf 9150422824656682041388) (lf 761939) (lf 761939)) (node (lf 3211529) (lf 1071972721737187378) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 6936777487219280986120) (lf 13355835527)) (node (lf 11342766217) (lf 1144021520219095098) (lf 7010609518202224869418) (lf 11342766217)) (node (lf 9224227823600260169882) (lf 1144009971319816220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369543845) (lf 9371900851529957670964) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3342691) (lf 8707655913298387664908) (lf 43433863667727)) (node (lf 103915728511141) (lf 1144001175226662928) (lf 103915728511141) (lf 103915728511141)) (node (lf 35738356260913) (lf 783713200876404766) (lf 35738356260913) (lf 35738356260913)) (node (lf 140203773452463) (lf 1144050653250650184) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893331) (lf 136352529055760) (lf 7231889370199221420052) (lf 10268893331)) (node (lf 26941055115281) (lf 810731499300290584) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327135043605) (lf 9371756729744811786280) (lf 64327135043605) (lf 64327135043605)) (node (lf 1121531563521933528) (lf 1098994317488193556) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805821592) (lf 107212987432990) (lf 1098982773421408318) (lf 10805821592)) (node (lf 1499191) (lf 837753098675372056) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 1116987273641574444) (lf 2056395) (lf 2056395)) (node (lf 3440913) (lf 1071972722945146948) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 6124958618387998687240) (lf 1597573)) (node (lf 125906229469349) (lf 819749701120606252) (lf 8560081973902582349860) (lf 125906229469349)) (node (lf 105015642742935) (lf 9372062965723380514840) (lf 105015642742935) (lf 105015642742935)) (node (lf 942181) (lf 9371783754641110941742) (lf 942181) (lf 942181))) (node (node (lf 756688309476966532) (lf 3547567) (lf 6272559594774731063308) (lf 756688309476966532)) (node (lf 90068884532266470469812234) (lf 136347495530531) (lf 8560136024794692288562) (lf 90068884532266470469812234)) (node (lf 4094009373) (lf 954865381221548060) (lf 4094009373) (lf 4094009373)) (node (lf 16712016103) (lf 954863182198456374) (lf 16712016103) (lf 16712016103))) (node (node (lf 1225005488064790536) (lf 3252619) (lf 801728704132038670) (lf 1225005488064790536)) (node (lf 61026184060967) (lf 810743593928343568) (lf 61026184060967) (lf 61026184060967)) (node (lf 1026937276495052932) (lf 837756396941819934) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007157) (lf 846751502306869256) (lf 2007157) (lf 2007157))) (node (node (lf 88520954912905) (lf 107212584845336) (lf 855774099891798052) (lf 88520954912905)) (node (lf 92487031319405306755432466) (lf 9371657641756916432920) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778263) (lf 9371900844932887904296) (lf 778263) (lf 778263)) (node (lf 8523800687) (lf 1062965521542905892) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 1098966279136378888) (lf 1409392645)) (node (lf 100617059377319) (lf 98966985867316) (lf 8781713118765142343716) (lf 100617059377319)) (node (lf 136351657033880) (lf 810740295393411100) (lf 136351657033880) (lf 136351657033880)) (node (lf 1892547) (lf 6863008549512073887796) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 1071944681640542220) (lf 7453250302387237781643)) (node (lf 33538393350187) (lf 810731499300257808) (lf 9003056046445689634876) (lf 33538393350187)) (node (lf 35738356146207) (lf 136347495530524) (lf 35738356146207) (lf 35738356146207)) (node (lf 15906726091) (lf 954865381221711930) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 3408255) (lf 7010555459613533536270) (lf 46732801155093)) (node (lf 105015240155303) (lf 954863182198259728) (lf 105015240155303) (lf 105015240155303)) (node (lf 128656485138570) (lf 954849988058906654) (lf 128656485138570) (lf 128656485138570)) (node (lf 1117027414004498612) (lf 950362884863918092) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12550660251) (lf 100066497314844) (lf 846770199171924010) (lf 12550660251)) (node (lf 64325524299827) (lf 774702704026288152) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120901717) (lf 9371756731943835041836) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 950362886877184042) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3326257) (lf 8781397851398063046664) (lf 1105927)) (node (lf 57727112241161) (lf 954870335600754742) (lf 8707908129171172032550) (lf 57727112241161)) (node (lf 138001394393267) (lf 954857684640038940) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564549) (lf 1144013269854847028) (lf 7852564549) (lf 7852564549))) (node (node (lf 9463480452) (lf 3473751) (lf 6936741460621285212172) (lf 9463480452)) (node (lf 59927477723173) (lf 5100503056) (lf 59927477723173) (lf 59927477723173)) (node (lf 105015911243935) (lf 9371702681051725103134) (lf 105015911243935) (lf 105015911243935)) (node (lf 69826438324303) (lf 136347495546944) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954846693886673028) (lf 107214597963792) (lf 846764700808478740) (lf 954846693886673028)) (node (lf 8781505959783715651750) (lf 116553870311440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644899552838074382) (lf 774711500119310376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114783927) (lf 1098994317085540366) (lf 17114783927) (lf 17114783927))) (node (node (lf 86441664369572064459407374) (lf 136350381572124) (lf 1044932980823097394) (lf 86441664369572064459407374)) (node (lf 134702322573461) (lf 810731501045317656) (lf 134702322573461) (lf 134702322573461)) (node (lf 778267) (lf 94563235004460) (lf 778267) (lf 778267)) (node (lf 3326217) (lf 1044938474622967868) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3359035) (lf 8707709954294892953608) (lf 1122313)) (node (lf 97318121808009) (lf 13086851136) (lf 8781496949281563050026) (lf 97318121808009)) (node (lf 35738222026781) (lf 98960878764060) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 837769591349788726) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 3309929) (lf 7010609501709550452748) (lf 96217938911371)) (node (lf 130304812884133) (lf 837761893560287248) (lf 130304812884133) (lf 130304812884133)) (node (lf 565315) (lf 6715425577628246376478) (lf 565315) (lf 565315)) (node (lf 16040960177) (lf 1117009263874179148) (lf 16040960177) (lf 16040960177))) (node (node (lf 10671546515) (lf 139651063988240) (lf 8707655917696434176020) (lf 10671546515)) (node (lf 11215908654132681343016) (lf 83567984214040) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 102762974708232082422267924) (lf 837761893963087912) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523833403) (lf 116010289201200) (lf 8523833403) (lf 8523833403))) (node (node (lf 417827) (lf 954852741804097566) (lf 1099005863165591656) (lf 417827)) (node (lf 30239992635415) (lf 83567716073496) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820749) (lf 9372062976718496792620) (lf 6241820749) (lf 6241820749)) (node (lf 3358995) (lf 1099005866588143720) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 6936642379230459625480) (lf 1597575)) (node (lf 125906229436549) (lf 878301994572759086) (lf 6936777502612443775012) (lf 125906229436549)) (node (lf 12282405017) (lf 810734797835190300) (lf 12282405017) (lf 12282405017)) (node (lf 843843) (lf 954858784151830574) (lf 843843) (lf 843843))) (node (node (lf 1006739467) (lf 3260741) (lf 7231790286609372577804) (lf 1006739467)) (node (lf 129204361732267) (lf 139646433067043) (lf 8707718984583891894322) (lf 129204361732267)) (node (lf 103916332548268) (lf 5100797980) (lf 103916332548268) (lf 103916332548268)) (node (lf 15638241449) (lf 9372062982216054931510) (lf 15638241449) (lf 15638241449))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 1098966279539032078) (lf 82814444134824463330082835)) (node (lf 25841409253391) (lf 954858784151683088) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302181895) (lf 9150422816960100646942) (lf 5302181895) (lf 5302181895)) (node (lf 66528305913909) (lf 950363984107126792) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10805780617) (lf 107212584894488) (lf 1071946882005975076) (lf 10805780617)) (node (lf 102816485367955) (lf 756688305114120216) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777875) (lf 783720898263105580) (lf 1777875) (lf 1777875)) (node (lf 140204511772910) (lf 950357389050527782) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 6567779555349635563528) (lf 4630683653)) (node (lf 127005338427527) (lf 1116991671687995444) (lf 6936768496512700645414) (lf 127005338427527)) (node (lf 34638710399019) (lf 92364077334556) (lf 34638710399019) (lf 34638710399019)) (node (lf 1925283) (lf 819754093462863924) (lf 1925283) (lf 1925283))) (node (node (lf 42334217674763) (lf 3440975) (lf 6936714439023520940044) (lf 42334217674763)) (node (lf 24741897609229) (lf 954846689523597328) (lf 24741897609229) (lf 24741897609229)) (node (lf 34638576148511) (lf 139646433083420) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040943787) (lf 9371900854828492554298) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980732527781374738436) (lf 89620398407696) (lf 7231970431693979353102) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 954865381221548048) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551661581) (lf 1116979577060179998) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 950340894765252622) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 4295254044) (lf 1062942981286101034) (lf 33537050976269)) (node (lf 33538661720085) (lf 6641611576436974796824) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901657) (lf 819749695282135084) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 1062965521945559082) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3277107) (lf 8707628889501600137224) (lf 2617368583)) (node (lf 57727649128457) (lf 107214866546746) (lf 6936768498711723900970) (lf 57727649128457)) (node (lf 138001528610987) (lf 819750793317302300) (lf 138001528610987) (lf 138001528610987)) (node (lf 16443580645) (lf 1144013269854912564) (lf 16443580645) (lf 16443580645))) (node (node (lf 11543879812) (lf 3490139) (lf 8707628891700623392780) (lf 11543879812)) (node (lf 97318390292621) (lf 139646432673808) (lf 97318390292621) (lf 97318390292621)) (node (lf 140200551833775) (lf 774706001621647390) (lf 140200551833775) (lf 140200551833775)) (node (lf 13503584176538450182190) (lf 1144050653250650176) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 954862087250813060) (lf 13086752784) (lf 1098966279941685268) (lf 954862087250813060)) (node (lf 8781505959233624260750) (lf 136347495546896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 679955) (lf 783718698434543656) (lf 679955) (lf 679955)) (node (lf 8121131113) (lf 950352989795991572) (lf 8121131113) (lf 8121131113))) (node (node (lf 105014166282391) (lf 756694358199435294) (lf 855787294031331388) (lf 105014166282391)) (node (lf 12148056213) (lf 819738699360550936) (lf 12148056213) (lf 12148056213)) (node (lf 1007643) (lf 94563100852268) (lf 1007643) (lf 1007643)) (node (lf 3260685) (lf 1071972722408276028) (lf 3260685) (lf 3260685)))) (node (node (node (lf 22541666230281) (lf 3506491) (lf 8781695088973470040072) (lf 22541666230281)) (node (lf 128104447385737) (lf 116553870237760) (lf 6936777509209513541680) (lf 128104447385737)) (node (lf 33539064438813) (lf 1144013269854748700) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257863) (lf 9371783759039157452854) (lf 15638257863) (lf 15638257863))) (node (node (lf 95667109314694) (lf 3244397) (lf 8781496932788888633356) (lf 95667109314694)) (node (lf 8707709976289488486564) (lf 1116985074618007568) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663171) (lf 810734799445983262) (lf 1663171) (lf 1663171)) (node (lf 1941737) (lf 1144030862041055310) (lf 1941737) (lf 1941737))) (node (node (lf 12282159239) (lf 878288798956634136) (lf 7231970434992514236436) (lf 12282159239)) (node (lf 97318524526761) (lf 1143997876691763224) (lf 97318524526761) (lf 97318524526761)) (node (lf 8117540287063797563540) (lf 92364077531176) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315707) (lf 116011228725310) (lf 16846315707) (lf 16846315707))) (node (node (lf 1466531) (lf 1116999920575774750) (lf 8560036937906308562980) (lf 1466531)) (node (lf 11437512784544503480342) (lf 1116976278525181976) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241755165) (lf 810743595270570030) (lf 6241755165) (lf 6241755165)) (node (lf 3293461) (lf 5460866824533992112136) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90119) (lf 3490073) (lf 6936606350433440595976) (lf 90119)) (node (lf 88255274378863047984037892) (lf 783718698635870248) (lf 7231889378995314442276) (lf 88255274378863047984037892)) (node (lf 12819292327) (lf 1116976278525280280) (lf 12819292327) (lf 12819292327)) (node (lf 778271) (lf 819750793988456494) (lf 778271) (lf 778271))) (node (node (lf 79791760605864921497911300) (lf 3309885) (lf 6567680478356856487948) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 139651063988288) (lf 8560136023695180660784) (lf 1400875)) (node (lf 4362575925) (lf 954863182198259740) (lf 4362575925) (lf 4362575925)) (node (lf 15503777959) (lf 1116992771199598646) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854093) (lf 3285391) (lf 8781713105571002810380) (lf 26939175854093)) (node (lf 1433647) (lf 837764092583575568) (lf 1433647) (lf 1433647)) (node (lf 97926681079912863791333380) (lf 6863008537417445982238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852679219) (lf 950337595827666952) (lf 7852679219) (lf 7852679219))) (node (node (lf 1261056275853262868) (lf 783709902542848024) (lf 8560172037099036901396) (lf 1261056275853262868)) (node (lf 1466419) (lf 6862900447727854010392) (lf 1466419) (lf 1466419)) (node (lf 778329) (lf 954855485617012776) (lf 778329) (lf 778329)) (node (lf 958573) (lf 950350791846445092) (lf 958573) (lf 958573)))) (node (node (node (lf 1597587) (lf 3227941) (lf 792721504474628104) (lf 1597587)) (node (lf 8412526040113556504708) (lf 95662008434734) (lf 8707709969688055742500) (lf 8412526040113556504708)) (node (lf 12148088985) (lf 86866519113756) (lf 12148088985) (lf 12148088985)) (node (lf 1892581) (lf 1116988373153185838) (lf 1892581) (lf 1892581))) (node (node (lf 10403029131) (lf 3408201) (lf 792721504743063564) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 139651063988302) (lf 8707718990081450033212) (lf 6862972516324592599178)) (node (lf 35738356244535) (lf 5100863516) (lf 35738356244535) (lf 35738356244535)) (node (lf 7449976939) (lf 1116994970222854202) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 3391869) (lf 6936723447322287325198) (lf 1220629)) (node (lf 61026049777679) (lf 98961147199504) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 954849988058808350) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905641320629) (lf 1098994316682887176) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2080612379) (lf 107212987154460) (lf 846768000148668454) (lf 2080612379)) (node (lf 8929061901273753084066) (lf 6420241640352802766872) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2023635) (lf 6862999537914772619308) (lf 2023635) (lf 2023635)) (node (lf 1040505) (lf 950367284655325222) (lf 1040505) (lf 1040505)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 8781388844198808289288) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 100066497396790) (lf 7010609516003201613862) (lf 8486322024707295297670)) (node (lf 32439015923739) (lf 783720896249823260) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 9150422829054728552500) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932933) (lf 3391829) (lf 8781388846397831544844) (lf 42333143932933)) (node (lf 33538393350181) (lf 94560953008144) (lf 33538393350181) (lf 33538393350181)) (node (lf 34638307647519) (lf 6641584558137745408030) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693645) (lf 136347495497792) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108257235091) (lf 89620801110032) (lf 7231979438893234110478) (lf 117108257235091)) (node (lf 131404458746027) (lf 5235015696) (lf 131404458746027) (lf 131404458746027)) (node (lf 12249124504285601103884) (lf 6420241649148895789096) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16712130803) (lf 846754800841752590) (lf 16712130803) (lf 16712130803))) (node (node (lf 10478164998020038606860) (lf 13086818332) (lf 882802294725836848) (lf 10478164998020038606860)) (node (lf 11363716799950764670996) (lf 9150368770466037219352) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777817) (lf 837764093523214380) (lf 1777817) (lf 1777817)) (node (lf 3547567) (lf 950363986925699122) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 8560081958509419560968) (lf 13355786375)) (node (lf 11879653543) (lf 1116999922454822970) (lf 9002803834970951778346) (lf 11879653543)) (node (lf 9224227824150620029082) (lf 95662746484764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676901) (lf 1116991671688085556) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 3195235) (lf 7010555458514021908492) (lf 43432789811215)) (node (lf 103915460059277) (lf 86865713807376) (lf 103915460059277) (lf 103915460059277)) (node (lf 1144019321196298398) (lf 6641611579735509680158) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16040911023) (lf 139646433083464) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691192343) (lf 116561319460880) (lf 6936723450620822208532) (lf 3691192343)) (node (lf 26941189333009) (lf 711652306021744664) (lf 26941189333009) (lf 26941189333009)) (node (lf 1744981) (lf 810740296735686696) (lf 1744981) (lf 1744981)) (node (lf 16712114409) (lf 1044951121959649300) (lf 16712114409) (lf 16712114409))) (node (node (lf 855771900802154638) (lf 837759151492251678) (lf 1098981673909780540) (lf 855771900802154638)) (node (lf 134702859460757) (lf 9371765728147973521432) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728715) (lf 954857684640301100) (lf 1728715) (lf 1728715)) (node (lf 3293455) (lf 1098994320306765886) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 8707493781512778776584) (lf 1138821)) (node (lf 95119098552453) (lf 954855490918711336) (lf 6936768495413189017636) (lf 95119098552453)) (node (lf 16577388711) (lf 1143997876692172824) (lf 16577388711) (lf 16577388711)) (node (lf 14765719712) (lf 837765192497971246) (lf 14765719712) (lf 14765719712))) (node (node (lf 756688309476966532) (lf 3440961) (lf 720657313635139596) (lf 756688309476966532)) (node (lf 90067113590792198824411146) (lf 139651063988296) (lf 8707746005082144538672) (lf 90067113590792198824411146)) (node (lf 33538661785629) (lf 102259413696540) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282196222757368004680) (lf 954863182198439990) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10035244958226898321416) (lf 3277173) (lf 738678309348737038) (lf 10035244958226898321416)) (node (lf 61026184060971) (lf 954857684640038928) (lf 61026184060971) (lf 61026184060971)) (node (lf 116561454579844) (lf 9150404802561591132190) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577880243) (lf 950350789967396872) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954929301) (lf 89620398735384) (lf 792723705108496420) (lf 88520954929301)) (node (lf 92484965266054652776169490) (lf 711652309242986520) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 680007) (lf 1144006672785178664) (lf 680007) (lf 680007)) (node (lf 14020074998952721350716) (lf 950363985986175012) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 882793497022201864) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 954858784151855150) (lf 8781532974780047196196) (lf 88859811084653856798556166)) (node (lf 100067639099544) (lf 1144001175226662940) (lf 100067639099544) (lf 100067639099544)) (node (lf 1876131) (lf 9150539919346505515054) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3375437) (lf 882793497290637324) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 83564762955792) (lf 9002893916859104002108) (lf 8633913991695749628042)) (node (lf 35738356211759) (lf 139646433034268) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181262891) (lf 954865381221695546) (lf 7181262891) (lf 7181262891))) (node (node (lf 29139004497941) (lf 3539325) (lf 6936741461720796839950) (lf 29139004497941)) (node (lf 105015240155307) (lf 1144013269854748688) (lf 105015240155307) (lf 105015240155307)) (node (lf 12101532535098123534344) (lf 1116979577060130846) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905641074869) (lf 950352989259120652) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3959676955) (lf 95668450738204) (lf 1098969579281874982) (lf 3959676955)) (node (lf 1482805) (lf 774702703086764056) (lf 1482805) (lf 1482805)) (node (lf 1108004269683425430) (lf 810742496161595436) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 211114689232960) (lf 1098994318696153126) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 11074183301) (lf 3211569) (lf 7010510420318724866056) (lf 11074183301)) (node (lf 57727112241189) (lf 107214598144054) (lf 8781496947082539794470) (lf 57727112241189)) (node (lf 105016045559987) (lf 94562295316508) (lf 105016045559987) (lf 105016045559987)) (node (lf 7852630117) (lf 98961281515572) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 6936723446222775697420) (lf 81000834017446539126980612)) (node (lf 59927477755949) (lf 102258473926672) (lf 59927477755949) (lf 59927477755949)) (node (lf 105015911309487) (lf 756691603917439006) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906676909) (lf 136347495530560) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136316053) (lf 107213926793232) (lf 765699907515662356) (lf 117110136316053)) (node (lf 131403384938639) (lf 116553870278672) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423038629232654) (lf 774711499179786280) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17114783987) (lf 1044951121556996110) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777399830) (lf 13086867484) (lf 1098975076840013872) (lf 10551960982613777399830)) (node (lf 16443154611) (lf 810731500105793560) (lf 16443154611) (lf 16443154611)) (node (lf 761931) (lf 9371783753541599313964) (lf 761931) (lf 761931)) (node (lf 3227913) (lf 1098994319501459506) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3408183) (lf 7010609499510527197192) (lf 11208417415)) (node (lf 15637749927) (lf 10939334720) (lf 7231970447087142141994) (lf 15637749927)) (node (lf 1548349) (lf 819754091852234780) (lf 1548349) (lf 1548349)) (node (lf 9003074085041038983332) (lf 9372062981116543303732) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81604190059559036492267526) (lf 3178857) (lf 8781442889593360089100) (lf 81604190059559036492267526)) (node (lf 97318390243469) (lf 774711497837576208) (lf 97318390243469) (lf 97318390243469)) (node (lf 4362592305) (lf 7822203200455068467230) (lf 4362592305) (lf 4362592305)) (node (lf 1144045712696983726) (lf 116553870327884) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671562903) (lf 139646432731152) (lf 6936768486617095995412) (lf 10671562903)) (node (lf 35737416605713) (lf 837753097467166744) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632900) (lf 6863008542915004121128) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 116009483894820) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 107212987498526) (lf 1062957274937262148) (lf 303139)) (node (lf 34638307680295) (lf 7822257240352062128152) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056347) (lf 1144008871808450604) (lf 2056347) (lf 2056347)) (node (lf 3457297) (lf 1098994320709419076) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 6936615357632695353352) (lf 1138823)) (node (lf 125905424130181) (lf 878301994438541356) (lf 8707655926492527198244) (lf 125905424130181)) (node (lf 135802505322663) (lf 756691601501437980) (lf 135802505322663) (lf 135802505322663)) (node (lf 827459) (lf 95662343979054) (lf 827459) (lf 827459))) (node (node (lf 92369178402950) (lf 3178821) (lf 6493920523659648335884) (lf 92369178402950)) (node (lf 90068884532267569981440010) (lf 136350381572172) (lf 8707709977384637136946) (lf 90068884532267569981440010)) (node (lf 95507501207548606221221916) (lf 1116994970222805020) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15638257833) (lf 1116992771199713334) (lf 15638257833) (lf 15638257833))) (node (node (lf 1204243) (lf 3375481) (lf 846764700405825550) (lf 1204243)) (node (lf 61027123601455) (lf 819750793317302288) (lf 61027123601455) (lf 61027123601455)) (node (lf 1630279) (lf 837756397210255390) (lf 1630279) (lf 1630279)) (node (lf 7852679253) (lf 950362884595482632) (lf 7852679253) (lf 7852679253))) (node (node (lf 10805780629) (lf 89620398833688) (lf 882795697656070180) (lf 10805780629)) (node (lf 102816619602099) (lf 6346436649659320827928) (lf 102816619602099) (lf 102816619602099)) (node (lf 581655) (lf 6641611587432091074604) (lf 581655) (lf 581655)) (node (lf 8523735103) (lf 1071972720797663268) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 6125057697579801018376) (lf 2483134469)) (node (lf 127005338443943) (lf 107214463942708) (lf 9003074047650059616292) (lf 127005338443943)) (node (lf 136351522816152) (lf 837761893560287260) (lf 136351522816152) (lf 136351522816152)) (node (lf 1892515) (lf 819754092523339828) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3490125) (lf 1098966279404814348) (lf 1155085)) (node (lf 26941055131661) (lf 819738698689216528) (lf 8781713131959281877052) (lf 26941055131661)) (node (lf 69823350956079) (lf 139646433067036) (lf 69823350956079) (lf 69823350956079)) (node (lf 15906726059) (lf 1116994970222968890) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509573) (lf 3473791) (lf 8781442890692871716878) (lf 46731190509573)) (node (lf 97318524477583) (lf 1116992771199516688) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551710789) (lf 1116979577060163614) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117027414004367540) (lf 950367282910494732) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12550627475) (lf 107214597963804) (lf 855777398426681386) (lf 12550627475)) (node (lf 29140480991253) (lf 7822194189957278826520) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385241) (lf 6863008545114027376684) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 950363986388828202) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3162419) (lf 6494019600652427411464) (lf 1006706695)) (node (lf 26940786647049) (lf 1144021519950659638) (lf 8781695105466144456742) (lf 26940786647049)) (node (lf 138001394393259) (lf 1116987273641295900) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564517) (lf 98961147363380) (lf 7852564517) (lf 7852564517))) (node (node (lf 94567463469188) (lf 3359067) (lf 7010528436916257636364) (lf 94567463469188)) (node (lf 59926403915789) (lf 5234720784) (lf 59926403915789) (lf 59926403915789)) (node (lf 140200551866543) (lf 6641602572536254922782) (lf 140200551866543) (lf 140200551866543)) (node (lf 69826438291535) (lf 139646433083456) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087250813074) (lf 107214866432016) (lf 882793497827508244) (lf 954862087250813074)) (node (lf 8781442908838841073806) (lf 136347495530512) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 7822194198753371848744) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 116009215361044) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521357615247) (lf 136352529055772) (lf 1062947379332612146) (lf 88521357615247)) (node (lf 12685058213) (lf 9150395792063801491480) (lf 12685058213) (lf 12685058213)) (node (lf 680011) (lf 954857684640202796) (lf 680011) (lf 680011)) (node (lf 3178765) (lf 1044951124644003900) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541129293831) (lf 3391803) (lf 8781496930589865377800) (lf 22541129293831)) (node (lf 128104984289445) (lf 10939383872) (lf 9002857878166480322602) (lf 128104984289445)) (node (lf 4362575931) (lf 98961147199516) (lf 4362575931) (lf 4362575931)) (node (lf 7449927719) (lf 837769591484006454) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3342697) (lf 7231970430594467725324) (lf 96217938911367)) (node (lf 130303739076749) (lf 92363272028176) (lf 130303739076749) (lf 130303739076749)) (node (lf 581699) (lf 6862999530218191224862) (lf 581699) (lf 581699)) (node (lf 1958121) (lf 1144030862041055308) (lf 1958121) (lf 1958121))) (node (node (lf 12282159251) (lf 89620398440472) (lf 6936777493816350752788) (lf 12282159251)) (node (lf 11215841098488869093392) (lf 83568118431768) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134705007206549) (lf 9150422822457658785832) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114816755) (lf 116010423418930) (lf 17114816755) (lf 17114816755))) (node (node (lf 1351843) (lf 954870333990141982) (lf 1099008062188847212) (lf 1351843)) (node (lf 11437260579116744491030) (lf 83567984508952) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761941) (lf 6715425586424339398702) (lf 761941) (lf 761941)) (node (lf 3178773) (lf 1071986467847127148) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 9002677715489687502856) (lf 1204363)) (node (lf 6641602578041397330052) (lf 837765199141748782) (lf 9002812838871671652388) (lf 6641602578041397330052)) (node (lf 16711606453) (lf 819741997224149020) (lf 16711606453) (lf 16711606453)) (node (lf 942187) (lf 1116988373153087534) (lf 942187) (lf 942187))) (node (node (lf 2885787659) (lf 3293509) (lf 8707529812508821061644) (lf 2885787659)) (node (lf 102815948431499) (lf 139646433067075) (lf 8560172053591711318066) (lf 102815948431499)) (node (lf 12685099188) (lf 5235015708) (lf 12685099188) (lf 12685099188)) (node (lf 136904835899561) (lf 102259413745722) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3539321) (lf 6125057700878335901710) (lf 10134659219)) (node (lf 61026049810471) (lf 1116988373152940048) (lf 61026049810471) (lf 61026049810471)) (node (lf 98531217785703672605851654) (lf 9371783745845017919518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564565) (lf 950367282642059272) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563942553) (lf 954870333587488792) (lf 1098968479770247204) (lf 14563942553)) (node (lf 133603213615283) (lf 756688305382555672) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777863) (lf 783720898397323308) (lf 1777863) (lf 1777863)) (node (lf 140204511772862) (lf 846767994981285926) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 6936714436824497684488) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 1116999922052169780) (lf 7010555472807673069606) (lf 6715398561535624495238)) (node (lf 33539064487979) (lf 92364211552284) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 9150404814656219037748) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559941) (lf 3457359) (lf 7010501415318493364236) (lf 15944059559941)) (node (lf 59926403964965) (lf 1116976278524854288) (lf 59926403964965) (lf 59926403964965)) (node (lf 69823216705591) (lf 1117009263874179100) (lf 69823216705591) (lf 69823216705591)) (node (lf 16846250155) (lf 9372062984415078187066) (lf 16846250155) (lf 16846250155))) (node (node (lf 83418980840614172431630340) (lf 107212584452112) (lf 8560136005003482988558) (lf 83418980840614172431630340)) (node (lf 105015105904807) (lf 1116994970222805008) (lf 105015105904807) (lf 105015105904807)) (node (lf 12249124504285601153092) (lf 1144001175227056158) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8121147447) (lf 950349690858405902) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237020685) (lf 10939269148) (lf 1098971778305130538) (lf 51129237020685)) (node (lf 64325524299813) (lf 6862972505321892069400) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777877) (lf 819749695416352812) (lf 1777877) (lf 1777877)) (node (lf 3318163) (lf 1071972721200316458) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79187223900077411688054791) (lf 3309875) (lf 6567833598545164107784) (lf 79187223900077411688054791)) (node (lf 97318121824421) (lf 107214866579514) (lf 7231916403891613597738) (lf 97318121824421)) (node (lf 102816351084699) (lf 837765192095219740) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241477) (lf 954862082686812212) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3539291) (lf 8781415867995595816972) (lf 1171471)) (node (lf 130304007577771) (lf 783713199668314128) (lf 130304007577771) (lf 130304007577771)) (node (lf 140200551833759) (lf 774706002426953758) (lf 140200551833759) (lf 140200551833759)) (node (lf 13503584176538181550126) (lf 116553870311496) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1237015) (lf 13086818320) (lf 6567779561946705330196) (lf 1237015)) (node (lf 1450033) (lf 139646433083408) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 7822203205952626606120) (lf 1745107) (lf 1745107)) (node (lf 13872496543863466164312) (lf 950357387842568212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014166282383) (lf 878294296917508126) (lf 882808891795603516) (lf 105014166282383)) (node (lf 16443154597) (lf 819738699897421848) (lf 16443154597) (lf 16443154597)) (node (lf 104576584825608356753915930) (lf 94563235069996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3293453) (lf 1098994320172548156) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852274697) (lf 3522875) (lf 9003074032256896827400) (lf 40133852274697)) (node (lf 11879653513) (lf 116561319460928) (lf 7231925414389403238448) (lf 11879653513)) (node (lf 4094124077) (lf 837769590141796380) (lf 4094124077) (lf 4094124077)) (node (lf 15638257831) (lf 100060390490166) (lf 15638257831) (lf 15638257831))) (node (node (lf 95668115988618) (lf 3309933) (lf 9002857861673805905932) (lf 95668115988618)) (node (lf 8707655931444491223180) (lf 1144006672784883728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1613893) (lf 810734799580200990) (lf 1613893) (lf 1613893)) (node (lf 15906709681) (lf 1144050653250650190) (lf 15906709681) (lf 15906709681))) (node (node (lf 6715326495144419672198) (lf 756694357796782104) (lf 8560136008302017871892) (lf 6715326495144419672198)) (node (lf 11879702701) (lf 6198817661073102192664) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 92364211748904) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846250171) (lf 127557510103144) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 1144021518340046878) (lf 8707610890496253411364) (lf 1351717)) (node (lf 12819292339) (lf 1143997876692058136) (lf 12819292339) (lf 12819292339)) (node (lf 761885) (lf 810743595539005486) (lf 761885) (lf 761885)) (node (lf 3375385) (lf 720652915320127496) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155655) (lf 3522841) (lf 7010393326728413020168) (lf 155655)) (node (lf 88255274414891845003001860) (lf 878304193193394216) (lf 8560054952304818077732) (lf 88255274414891845003001860)) (node (lf 12819292311) (lf 1143997876692156440) (lf 12819292311) (lf 12819292311)) (node (lf 1810649) (lf 7822239238048180518958) (lf 1810649) (lf 1810649))) (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 6936615359831718608908) (lf 79791760605869319544422404)) (node (lf 32438747504683) (lf 13086851144) (lf 8707709976285125509168) (lf 32438747504683)) (node (lf 35738221912093) (lf 1116992771199516700) (lf 35738221912093) (lf 35738221912093)) (node (lf 9076870068535266164902) (lf 1144014369366474806) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854089) (lf 3342703) (lf 9003074034455920082956) (lf 26939175854089)) (node (lf 26941189349415) (lf 94562295316496) (lf 26941189349415) (lf 26941189349415)) (node (lf 97926681115941660810297348) (lf 819741997895434270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577896691) (lf 950340894362599432) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573011789929414664) (lf 878297595049787416) (lf 8781532965983954173972) (lf 10330573011789929414664)) (node (lf 32439284441139) (lf 711652308303462424) (lf 32439284441139) (lf 32439284441139)) (node (lf 729159) (lf 1144006672785145896) (lf 729159) (lf 729159)) (node (lf 958525) (lf 950352990869733412) (lf 958525) (lf 958525)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 801728703729385480) (lf 7158066364012550996100)) (node (lf 1368103) (lf 107214061174830) (lf 8781496945983028166692) (lf 1368103)) (node (lf 16711590057) (lf 86866653331484) (lf 16711590057) (lf 16711590057)) (node (lf 1925349) (lf 1144009971320061998) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3424585) (lf 801728703997820940) (lf 11476770955)) (node (lf 8633913991695816810658) (lf 1144030866671910996) (lf 9002866895261339729980) (lf 8633913991695816810658)) (node (lf 35738356244527) (lf 5235081244) (lf 35738356244527) (lf 35738356244527)) (node (lf 7315742763) (lf 1144016568389730362) (lf 7315742763) (lf 7315742763))) (node (node (lf 29138736029715) (lf 3416479) (lf 7010510423617259749390) (lf 29138736029715)) (node (lf 91277957943850287122169870) (lf 98961281417232) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729259970569) (lf 1116979577060065310) (lf 57729259970569) (lf 57729259970569)) (node (lf 134706483601589) (lf 950340894631034892) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1946378259) (lf 92369915805724) (lf 882796797167697958) (lf 1946378259)) (node (lf 8929043885775664726162) (lf 6641602569237720039448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728663) (lf 810742495222071340) (lf 1728663) (lf 1728663)) (node (lf 1040449) (lf 1044951123167608870) (lf 1040449) (lf 1040449)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 6272640657369000624136) (lf 10000375941)) (node (lf 1384489) (lf 100060054945846) (lf 7231970444888118886438) (lf 1384489)) (node (lf 67623924949035) (lf 810742494416699420) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 9371783757939645825076) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217805837) (lf 3424597) (lf 9002749775282748817420) (lf 42334217805837)) (node (lf 26941055082509) (lf 95660598853648) (lf 26941055082509) (lf 26941055082509)) (node (lf 69823216672815) (lf 6862945487022662680606) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315497005) (lf 139646433034304) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136283283) (lf 107212987154448) (lf 8781505941087655018510) (lf 117110136283283)) (node (lf 131403384971407) (lf 116553870213136) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 6641602578033813061672) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114800375) (lf 950362884998135822) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478164998020038557708) (lf 10939367452) (lf 1044931881311469616) (lf 10478164998020038557708)) (node (lf 12685058227) (lf 9371729699350954491928) (lf 12685058227) (lf 12685058227)) (node (lf 16711884953) (lf 837764093791649836) (lf 16711884953) (lf 16711884953)) (node (lf 3457287) (lf 1044951123972915250) (lf 3457287) (lf 3457287)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 8707655911099364409352) (lf 10134610055)) (node (lf 97318121824393) (lf 1144016568389681187) (lf 6936777505910978658346) (lf 97318121824393)) (node (lf 9224227824150619963546) (lf 954858784151683100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 1144013269854961716) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3228003) (lf 7231916387398939181068) (lf 43433863553039)) (node (lf 130304812884139) (lf 954849988058529808) (lf 130304812884139) (lf 130304812884139)) (node (lf 1144019321196232862) (lf 6715398556030482104350) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17114718383) (lf 1117009263874179144) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691241495) (lf 136350381572112) (lf 6494019607249497178132) (lf 3691241495)) (node (lf 35737416622097) (lf 756688302966538264) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610133) (lf 810740297138339880) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712114393) (lf 1062965520469164052) (lf 16712114393) (lf 16712114393))) (node (node (lf 855771350710796430) (lf 878304192522305566) (lf 1044939577892864062) (lf 855771350710796430)) (node (lf 134702322458773) (lf 837753097870065688) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 1116987273641558060) (lf 2056403) (lf 2056403)) (node (lf 3375377) (lf 1044951125180874820) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 8781280757807751200776) (lf 1204357)) (node (lf 125905692598437) (lf 810742501865848876) (lf 7010555471708161441828) (lf 125905692598437)) (node (lf 105015642841255) (lf 9150539907251877609496) (lf 105015642841255) (lf 105015642841255)) (node (lf 843877) (lf 7822257252446690033710) (lf 843877) (lf 843877))) (node (node (lf 83572078723204) (lf 3506497) (lf 6051198665889813790732) (lf 83572078723204)) (node (lf 90068884532267570048622626) (lf 116559171977292) (lf 9003074054247129382960) (lf 90068884532267570048622626)) (node (lf 4094074925) (lf 102259682131996) (lf 4094074925) (lf 4094074925)) (node (lf 13282196222757368004648) (lf 1116992771199696950) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1225005488064806924) (lf 3309941) (lf 765699907113009166) (lf 1225005488064806924)) (node (lf 34637904994343) (lf 1116987273641295888) (lf 34637904994343) (lf 34637904994343)) (node (lf 125357547602052) (lf 9371765731446508404766) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846315699) (lf 950352988990685192) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805780631) (lf 107212584779800) (lf 801730904363253796) (lf 10805780631)) (node (lf 92487031319406406334308386) (lf 7822131139562495524888) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 974931) (lf 1116985074618318888) (lf 974931) (lf 974931)) (node (lf 2089087) (lf 950367284521107492) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 1044923083607834632) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 98966985769012) (lf 8707908128071660404772) (lf 88859811120682653817520134)) (node (lf 136351657132200) (lf 774711497837576220) (lf 136351657132200) (lf 136351657132200)) (node (lf 1925351) (lf 9371900848231422787630) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3391821) (lf 1044923083876270092) (lf 11476885643)) (node (lf 1417261) (lf 756688302966505488) (lf 8707908141265799938108) (lf 1417261)) (node (lf 35738356211743) (lf 5235114012) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040960235) (lf 1116994970222952506) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 3359103) (lf 7010528438015769264142) (lf 46731190542357)) (node (lf 97318524510351) (lf 837769590141796368) (lf 97318524510351) (lf 97318524510351)) (node (lf 12101532535098123517960) (lf 1144001175227007006) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 134705544077493) (lf 950357387305697292) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671579283) (lf 107214061027356) (lf 792727003643379754) (lf 10671579283)) (node (lf 33538661834789) (lf 774702703623634968) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 7822230229749414133804) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 950356289807319082) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3244337) (lf 8560036922513145774088) (lf 13221666949)) (node (lf 26940786663433) (lf 107214598160438) (lf 9002857875967457067046) (lf 26940786663433)) (node (lf 105016045559979) (lf 94562832187420) (lf 105016045559979) (lf 105016045559979)) (node (lf 7315693637) (lf 954862082686713908) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017453136398098436) (lf 3359063) (lf 6494019602851450667020) (lf 81000834017453136398098436)) (node (lf 59926672416781) (lf 4295196688) (lf 59926672416781) (lf 59926672416781)) (node (lf 105015911309471) (lf 756691604051656734) (lf 105015911309471) (lf 105015911309471)) (node (lf 130307833233580) (lf 139646433067072) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136283269) (lf 107214061027344) (lf 792721505279934484) (lf 117110136283269)) (node (lf 131404458745999) (lf 136347495497744) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920488879339945998) (lf 774711499716657192) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880247) (lf 1062965520066510862) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399822) (lf 116559171977244) (lf 846774597218435122) (lf 10551960982613777399822)) (node (lf 103915996995749) (lf 810731500642664472) (lf 103915996995749) (lf 103915996995749)) (node (lf 1007709) (lf 94562832351276) (lf 1007709) (lf 1007709)) (node (lf 3260681) (lf 950363987596787772) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 7231970428395444469768) (lf 13356032135)) (node (lf 128104447402121) (lf 13086818368) (lf 8560136020396645777450) (lf 128104447402121)) (node (lf 35738222026805) (lf 837768490630152220) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892455) (lf 837769590544482358) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723237347941498886) (lf 3211625) (lf 9002803818478277361676) (lf 81605370723237347941498886)) (node (lf 130304007577765) (lf 783718697226534928) (lf 130304007577765) (lf 130304007577765)) (node (lf 4362575921) (lf 9150368773764572102686) (lf 4362575921) (lf 4362575921)) (node (lf 16040960233) (lf 136347495546956) (lf 16040960233) (lf 16040960233))) (node (node (lf 10268893319) (lf 139648916504592) (lf 7231916391796985692180) (lf 10268893319)) (node (lf 35737416572945) (lf 83567178907672) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762089264516544363790356) (lf 819747495453573160) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1040507) (lf 116009618112550) (lf 1040507) (lf 1040507))) (node (node (lf 319523) (lf 107212987531294) (lf 1071964474192019524) (lf 319523)) (node (lf 34638307680279) (lf 9150422813661565763608) (lf 34638307680279) (lf 34638307680279)) (node (lf 1126020867216195738) (lf 9150539918246993887276) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3490065) (lf 1062977069569114216) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 6051198663690790535176) (lf 1204359)) (node (lf 99517413499013) (lf 837764099630121004) (lf 8781442902787499622436) (lf 99517413499013)) (node (lf 9076653868811560468630) (lf 774706000279355420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 95662612414510) (lf 876647) (lf 876647))) (node (node (lf 92369178402948) (lf 3195205) (lf 6567707499954620760076) (lf 92369178402948)) (node (lf 102816082665643) (lf 136347495530563) (lf 8781496953679609561138) (lf 102816082665643)) (node (lf 103916399665325) (lf 1144016568389681180) (lf 103916399665325) (lf 103916399665325)) (node (lf 136904835915945) (lf 9150539923744552026166) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1543675923) (lf 3408249) (lf 882793497424855054) (lf 1543675923)) (node (lf 61026184060943) (lf 837765192095219728) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302198343) (lf 837756397344473118) (lf 5302198343) (lf 5302198343)) (node (lf 8121131093) (lf 846751503112175624) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268876937) (lf 107212584878104) (lf 1044925284241702948) (lf 10268876937)) (node (lf 100617462112403) (lf 6420223625954293252120) (lf 100617462112403) (lf 100617462112403)) (node (lf 974871) (lf 6715398563727063498796) (lf 974871) (lf 974871)) (node (lf 115457101795695841518534718) (lf 1098994318561935396) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 6272631650169745866760) (lf 4630618117)) (node (lf 100617059360903) (lf 954870335466537012) (lf 6567806593440074252326) (lf 100617059360903)) (node (lf 1531963) (lf 92363272028188) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 819754093060210740) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 3359055) (lf 6272631652368769122316) (lf 24740957888523)) (node (lf 59926672416811) (lf 837753097467133968) (lf 9003074060844199149628) (lf 59926672416811)) (node (lf 69823350956063) (lf 116553870327836) (lf 69823350956063) (lf 69823350956063)) (node (lf 16846282987) (lf 1144016568389845050) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801187861) (lf 3506559) (lf 6936777490517815869454) (lf 46732801187861)) (node (lf 131403519221927) (lf 1144014369366392848) (lf 131403519221927) (lf 131403519221927)) (node (lf 42336231399437) (lf 1144001175227039774) (lf 42336231399437) (lf 42336231399437)) (node (lf 1103514964915290292) (lf 1062965519932293132) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12550627467) (lf 102265520603164) (lf 882798996190953514) (lf 12550627467)) (node (lf 64324987412517) (lf 9150359763266782461976) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901705) (lf 819749694476828716) (lf 8120901705) (lf 8120901705)) (node (lf 3260675) (lf 950367284923760682) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 6936741458422261956616) (lf 2617319431)) (node (lf 57727649128485) (lf 102265520652346) (lf 9003083055948826001446) (lf 57727649128485)) (node (lf 105015911276715) (lf 1144008871808172060) (lf 105015911276715) (lf 105015911276715)) (node (lf 6778560549) (lf 954862082686779444) (lf 6778560549) (lf 6778560549))) (node (node (lf 11543879818) (lf 3391835) (lf 7231889365801174908940) (lf 11543879818)) (node (lf 59927477723149) (lf 116553869918224) (lf 59927477723149) (lf 59927477723149)) (node (lf 140200551866527) (lf 6715389548831227346974) (lf 140200551866527) (lf 140200551866527)) (node (lf 69826438094895) (lf 1117009263874179136) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7822230218758660702340) (lf 10939269136) (lf 1044923084413141012) (lf 7822230218758660702340)) (node (lf 8781505959783715651726) (lf 139646433067024) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 696403) (lf 9150359772062875484200) (lf 696403) (lf 696403)) (node (lf 9372063017957968363702) (lf 950349691261059092) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 105014166282395) (lf 139648916504604) (lf 1071954578587369522) (lf 105014166282395)) (node (lf 12685058197) (lf 9371756720948718764056) (lf 12685058197) (lf 12685058197)) (node (lf 679963) (lf 1116987273641459756) (lf 679963) (lf 679963)) (node (lf 3195149) (lf 1044938474623066172) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852209159) (lf 3440955) (lf 9002857859474782650376) (lf 40133852209159)) (node (lf 11342749833) (lf 13086867520) (lf 8707718980185845383210) (lf 11342749833)) (node (lf 33539064504349) (lf 98961281417244) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040927463) (lf 7822257256844736544822) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 3178861) (lf 8560136003903971360780) (lf 783713206178758790)) (node (lf 130304812884109) (lf 92364077334544) (lf 130304812884109) (lf 130304812884109)) (node (lf 1614019) (lf 810734798640676894) (lf 1614019) (lf 1614019)) (node (lf 16040927409) (lf 1144050653250650188) (lf 16040927409) (lf 16040927409))) (node (node (lf 10671546503) (lf 107212584484888) (lf 9002812830075578630164) (lf 10671546503)) (node (lf 11215908654132681342992) (lf 954846689523630104) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134704470204565) (lf 9371783751342576058408) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816747) (lf 103364831109180) (lf 17114816747) (lf 17114816747))) (node (node (lf 1368227) (lf 1116979577059827742) (lf 6494001601647080685604) (lf 1368227)) (node (lf 11437512784544503578662) (lf 83568118726680) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820701) (lf 6862999539014284247086) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 1099008065611399276) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 738678308946083848) (lf 1335435)) (node (lf 8412526040113757855906) (lf 837765192699297838) (lf 7010609514903689986084) (lf 8412526040113757855906)) (node (lf 12282306713) (lf 837756396002066460) (lf 12282306713) (lf 12282306713)) (node (lf 876611) (lf 1144009971319963694) (lf 876611) (lf 876611))) (node (node (lf 2885804043) (lf 3342661) (lf 738678309214519308) (lf 2885804043)) (node (lf 129205167038635) (lf 139651063988300) (lf 8781532982476628590642) (lf 129205167038635)) (node (lf 12685099180) (lf 116553870213148) (lf 12685099180) (lf 12685099180)) (node (lf 16712016041) (lf 102259682181178) (lf 16712016041) (lf 16712016041))) (node (node (lf 12013707411) (lf 3187075) (lf 6936714440123032567822) (lf 12013707411)) (node (lf 61027123585067) (lf 1144009971319816208) (lf 61027123585067) (lf 61027123585067)) (node (lf 126457193447558) (lf 86866250956830) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852433461) (lf 1044951121154342920) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877001) (lf 1116999920173121560) (lf 765703206855852070) (lf 14563877001)) (node (lf 102816619585683) (lf 756688305516773400) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023641) (lf 7822203208151649861676) (lf 2023641) (lf 2023641)) (node (lf 140204511707326) (lf 950362886608748582) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 9463472261) (lf 3260715) (lf 7231862342004387381256) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 1144021519816441908) (lf 8560081975002093977638) (lf 8486322024707362447522)) (node (lf 34638576115755) (lf 954855485616750620) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990819) (lf 9371765743541136310324) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 3490127) (lf 7231862344203410636812) (lf 24740957921293)) (node (lf 33538124898317) (lf 1143997876691730448) (lf 33538124898317) (lf 33538124898317)) (node (lf 34638576082975) (lf 1144030862041055260) (lf 34638576082975) (lf 34638576082975)) (node (lf 15772246187) (lf 5100863552) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840616371454885892) (lf 10938974224) (lf 8707709957593427836942) (lf 83418980840616371454885892)) (node (lf 96218744414351) (lf 1144016568389681168) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052438445024641036) (lf 9150539910550412492830) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986896951) (lf 950350790370050062) (lf 7986896951) (lf 7986896951))) (node (node (lf 10478020865789331144716) (lf 4496818204) (lf 801737501433020464) (lf 10478020865789331144716)) (node (lf 64325524299797) (lf 783709902341521432) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711885013) (lf 9150404810258172526636) (lf 16711885013) (lf 16711885013)) (node (lf 3326211) (lf 1098994318964588586) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3326259) (lf 6936768480020026228744) (lf 9597689991)) (node (lf 11342766245) (lf 107214866595898) (lf 8560081977201117233194) (lf 11342766245)) (node (lf 138001260109995) (lf 95661806960668) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241445) (lf 1116991671688069172) (lf 15638241445) (lf 15638241445))) (node (node (lf 43431850270731) (lf 3318163) (lf 9002776796880513089548) (lf 43431850270731)) (node (lf 103915460059301) (lf 810734797835190288) (lf 103915460059301) (lf 103915460059301)) (node (lf 140200551768223) (lf 7822194193255813709854) (lf 140200551768223) (lf 140200551768223)) (node (lf 17114718443) (lf 136347495530568) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677910035) (lf 13086851088) (lf 6936714443421567451156) (lf 1677910035)) (node (lf 35737416622125) (lf 1117009263874179088) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 9150368779262130241576) (lf 1728707) (lf 1728707)) (node (lf 136905775554793) (lf 950362885400789012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 720663361889681550) (lf 878297595452440606) (lf 1044938478381236284) (lf 720663361889681550)) (node (lf 16443154581) (lf 819738700165857304) (lf 16443154581) (lf 16443154581)) (node (lf 1810643) (lf 954857684640268332) (lf 1810643) (lf 1810643)) (node (lf 3326221) (lf 1044951124778221630) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40134926016521) (lf 3178813) (lf 5460875833932270125068) (lf 40134926016521)) (node (lf 15637815465) (lf 136350381572160) (lf 8560090987698906873904) (lf 15637815465)) (node (lf 4094124061) (lf 100059853537308) (lf 4094124061) (lf 4094124061)) (node (lf 16040911047) (lf 100060658925622) (lf 16040911047) (lf 16040911047))) (node (node (lf 95668115988614) (lf 3342701) (lf 8707718963693170966540) (lf 95668115988614)) (node (lf 8707709976289488486540) (lf 783720896249823248) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 46734412161093) (lf 7822230222052832739358) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941681) (lf 9372062998708729348180) (lf 1941681) (lf 1941681))) (node (node (lf 1253401) (lf 774708756306296856) (lf 8707709960891962720276) (lf 1253401)) (node (lf 11879702697) (lf 6346391613663047041048) (lf 11879702697) (lf 11879702697)) (node (lf 9002984002601856041108) (lf 954855485616947240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144052310303654074) (lf 129756533358700) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 29140078370853) (lf 774711505823563816) (lf 8781397866791225835556) (lf 29140078370853)) (node (lf 12282388647) (lf 954846689523990552) (lf 12282388647) (lf 12282388647)) (node (lf 1810645) (lf 7822230230848925761582) (lf 1810645) (lf 1810645)) (node (lf 3408153) (lf 6051162634893771505672) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p38023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11d46a553cb825e4efe2ab93ca9a93196c39b49119a9a352466193f71ab2170c30687470bc21e6c3ce93cd13fe2804a0189109a934f349fb8d590b861d1c30685e10f3a1e6c61793bf1a92122c2ff8d550be227fc50093bd026e351ca01c7250e564ff29dfc48b09b6351437c93bf238150061ca84609223351c4ff84dd09ae35246a5838708de24429ffc3872521244648891cea7fb1b7c9fdc6e30c814fe60bc81e0a7ef1e9c6a653d18b6a155c9e853f591c2223a9f9c5570b6a058409981850ffa1ffc4988927102a23140e685d10ae14fc635a82a8925f24c449753ef820607029f6c4cf02f24b229f5c239082d4f369e68d5527d31cb425053e78b7e4f962ff860ca76313449d853e3835a1dc43028167070e12ec2248875124e205c0e64925924e24929f0c605095206b40e653df870e0f0a9eec0c100fa3ff29edc8c527b3249c45253d7870e1122463c91b118d4f366a693cd27ab1e9c6ac53d387b212829e8c571030a4f3e46289270ffd4f3661785f708da1d1c24f87791a9a1e7426b84d1198635249de813707b2351a9e5c571118e246c40681c2a79319dc3cd53c78e8e1a4c32087770dbe1e6a9e2c55d0e521adc32053c391c22072405c92710154f0640a893111114efe1b38aeca77b069496593bb83864ee640a893110114ede0b692c8a76b06c40f04205807a0812416c82d123e1f229d9c6850d0616b29d8c779275f1d4c3ce538f8c8e1d6c347536583ee1a149b2536383ee4d8c20685ad0d0a4e3a9b1c1f7047e10bc3a49362a75b18ec317806304814eae02380d8a7530a6c320480591c220129d3c0a701a14e962768372a747215441053a18c1e184436d539f8cba1a829cec823124221341ba42e583f2029c17282aa906320c43ca891312061b6a99bd33710454e6e33086cea6df02bc2f7536b865a1ad415340db83f64daa06bc0d7001a036a98ac6810d764c54122441183f61c34208936f04854c3e0fd930ea733199c39953978d560c8404f829084d30cd433e8269267920ee02d831b03da20ec116860f0c2e080c9c39394907707b4416882f123e2484410883b040618449ca4883920a220a987c11f07a64c3a9cac09f06360a429c9c1dd09c14e462ff857ca71f01bc120538381564e0a9c6c6170d914e2e279853b0a114e2615784a0a70f20e4410538583f60f3438583a6913b237c44e5383865e0aa29c0c19503d54dfe9988820a6fb18a431b86cea6f7047c9bcc04702a14dde3ca86daa6eb0b6c155537389e615ac283482583da0ac404f828d107a244c4128208a6e307ec3178637048a4dbe00b83aa99e712a42528cf2a6db06ec9b4536b802a0074122863107554da604d810501914d9e3658640a6cb01bc12153638d0a16b2488c70b07491f063e08910a6c3213c478c91311e106de0db81b5004d4d7e0f8843b09d64c723ebc9210fad4d7641e87b525fd1ebe3d78008a6b70cfc03482a90c5e09121b8c10506e14d6618a83728f631ec4004535782fe10c29aac6710d1d4d4e35e85eea6a313cc329856b0a114d3e0fa804d07c208929a6c3d5267d215648f8854900f06243e2c7c5100d4d2e42c891310794d2631188f7123e238a9a0d34110a94d1e03585ac8a2713dc289534580de16b29a1c89b121b24144865341923e21fa99fc1f500920bc410e53018d4e07c404e853b26014cf60348240a6770ddc99cc7d7266f24844265335847a08fc00a862f05594cce33481f507ba087a980d301052123fe3e088fea663247c416532f813a14ec9808292a65b07d4028866b04451ed63da883091d7188c3e088eaa65713e4035867f0a3d4ca61b99327905a247c425532590960dd2991c4ef06e54c86417892110754c5e12e81f506564c7c11086250c4e4c5a98fc00b001a090431782a892171c8442a891f1215216e08c838c8f731ee442d531d8376027415f8495051a20e443f47fb89ee0144335850e8a2313dc028866b0a211ef63de87fa9073247c41c531b905e215e4908856a63307cc003805307220fac121531784824c5600a82a8a62707740f547dd91be1f72988c7d91133244c44c530f8e160ea2986c1f500a219ac110530b91f64c264898824a60f194401c8208a60b1afc05882aa91cf1ed44738622a60702ac35d82a8a6031b2441c891f11ed4bfe0f8805b063608b282cc7e701ff24c440a40fd81fa005407f504d96561c7c5af504780ae19cc11643198632411c82a830f20b10c6618c904d0612412218cc319060e418297ec0b10bdd4bee32d8730a5f302ac35a82aca5ef242445452f58036002c3338510a5e715742de85aca08309441249040a5e3170c30652ef88ae0eac31b82aca5db1af4154477d8efa1dec32046b9a59e079c0d880268d6f1ae435b85eea5d7249c46252e98bee15bc0e092e7918e246c40652e58a6214fa971d19504e2471245fd09f04e242923e1c7c3117d4b863bc879ea5bf2f9c2698bbea5bb1d4c3bc87a3068e119a96dc7790e1e0ea296cc6bb05594b5e0c492d5902a24c43fe52d3903a238449b52d1835611dc22444638d7e17ba230c4630bda1182967c173035e079a966c34d04894b2e30281a50b914b260d981e0a58f1294962c38707f14b0e1c3846f0785172625792c08b0b155c2c285c90ae14b060b381cca57f029405485eea57b047c1d352bb83da081295cc04701a5) (ReplayFast.packedGroup 6 0xaa21d4c1fb07510eae0fd83aa874f07ec1d343a383f60e8a1d2c1fb07494af60fd92bca85b133ca164d598e9a3562134c1f704d14c160fc9304a62f0b6498b549ba9360612a57c4ff0a5552b60e585d90a9952ae00b8156a95300fc04654a789ba4fe29e4c7512791529633c86a0a8d3507445b89110bfe16fc30681e919b651a458354a384a647e2a50c875102d527e3a38d50a93b05949e8549b82ca36daa4cc5fd035611fc0e148a9915224244018180918b231449387ff0301525e38f9496916b238445a541d9222373c6ea85fd283951962fe880d116207143c48544a83b16c46e88b071ba64f6627f807f01823c5e28b92e50a564f644574dd9a7b614a245bcdd9283a4ec46e1877108fe06ac24f89111bae22dc5d68dcf0102025478b9464a83b22dc21952f58b7617f4a0e48b78b8a375c48888b70bfe375438b860925e9525e2fe8491277d4bd66e88dd512222c1c06b8dcf00fe030427f8ffd216a42b402292f5012152560b693f69bb3375c3d28dd8a927330c0c0549181ae0304854548f83d24fb29dbc1e9276d22de30681e919b622dc583548d8c0a05840e6548b8bee04bc6a353cd83ea4f32a44c1250301521e4008188914f246c453456f8aae04bc6a392e70add52160b285b903114fd606090e2903b20749fa84f0a9074f04a1d546da8da13c26a7c3630c02353a409c89310255206040947f8bee04bc0c08b951a8d205640a8363126222242784d4f81d6353aa1cc4df287121664898858a8fb20344008180a8cb2eb44888dcf01022c1c04a94651146374c6e880d7126217ec29880c111aa3c0c2ee546b80fe51aaa3dc68b00fe13fc29753af89ba4ebaa3cd3f1114551de2ab856ea8eb03040e24d458b723512a39c1eb0c1951c62fb946f825e4f42a36c80b111551aea1f8111114e246c3f54d4f9a9e13c2423c909108e0ca2a34c6051b9e374c6e8807f01ca145c29880c102161534a33d3f10fcd509e2fd9426916f1814a328dcf1ba6374445180e50a2e14c449888b6a8cb373ca1f8dd2a77f04dc9df5463826e070aa30c81928bf21bc1fd545d90ba1eee00488df0f75516e32c8640a8b305840c2545780f60622a2acb03018236ea960c60509924b02a29c605098a4b02a28c80b0fd14b762fd92dc9197238446547f191261fc2a27c8010fd5513603580faa0a704b40c05045a0f641141269052916f22dc2a653f1926222da5d7c07b00fe2eba0c5c1f927e106060c5858b030150de2639436a89707a4a0854498ed6356461745cf8bb6173c0e1544790022232a22c58b0b120feaa21c5570b6604dc38d85f70ae15106060810ea87f1a2c2db807f287b145c296543b86c612b427854398dce1e7a96ec0c1038d48f63a486930ed5483e28f85ac9aab1d4c96e8d54a0c3418491e824b241d355e2da8d569093224c424543784520feaa1ac9351212211aa19c12f038515f62ae857ca86317f409693d526072e540c252dd8ef213440d9942d08ce4b74981541d8aae04bca0e542f829e051c013542d82f250ae0d981e6a85306ac23b812d0385509e06081c0a84b0ffc1f4542390120712a10c1370bee1c6c9df541f8bc2178c232541d8e2e15c2a0dc5fd0b761c5c9e553f98bc64fe2a0cd2eb122d505e224886d10eb249c43a54158aae13fc2b6541389fe4b92435c93110d550462e2860c8dd31ba4a06540f8a2e233e49888cf0b3150363a687510c8122464498890a81724d445ec90911795026097871727a1500e03e81889aaf04bc0c24d4d8e7a4b12488c9111aae1eac6a652d1870e4b429fbc4d7259115f60a6857ca7ab04b424881c2a79b197c10f53918aba4e4240fc893103d21be48d886e9003246c40053c78e3e4f429ddc7490e8a1902488cd4d27aa24446a652d58eee1dd43204d598ac21dd43884d558ef2135c3d14d538aba15f26a7c88f2786073a2bcc55d0af1352e08f83a29a8f06ac23981c29a8b0614661c1c3172b202c3ff4aed834a05849dd81cc94034b540c249ff82c24f82488cb9519862bb43a3891113fe28046a58931116e35446a28d4f1a8e1e6a6a7c6d11aa618040738d4f0a2e15426a8c4df012f1b9c3d04095812a002c04b4d4b8e8e2bb45ca8cc31a9624444ff8a011112170c3b58d5109461e743d087770eea19dc34c86409aa313c43a389ff14021a649e387750f3a135ca014d4b86ce35446a284df0f412e563a3891113fe28045ca8d478eea170c3b58c2f8d324f1a5cacaed1a8e2e540b087470f3a1e6c2518d511a962054498888909e2122c6174d5186ce1b9c6a24d4b8c0a502c0e84d478b8e07245768747122227fc500876b0d3210a421193c71a8e15843ba8711090a1e743cd86e70dee351427080fd01c60d9c226913092234f349fb8d591a9a50243b687791a9611d44888cc30c0a06b46178aed1aa2035c6a78d530bfa14c40608f310a2e03942ee854d11ae249c45c49119aaa2e540f48910a81703946a954099aaa2e546a6891127ee35643a393cd0f3630bca048d5303d21b9c6618aed1a8a0e0c07e80e506ce44c2a04c48b1a99501e37486eb0c8135569fb8d5913fe28040bf94071aaa1cb439187290e8e4ff49e387a10f361ddc21686cf09b60e0c3815407a80e04bc61754078b6a17d42ab87130ae2231449388a51aa2353c5768d5309fe145c03e852aa80b1c943958640a807)) (q (ReplayFast.packedGroup 6 0x37445838dcf1ba603042d884ff2a661c5c6eb4cdb916e17140f48b0719b631340d28dd10bf603046e78da70bfe374c298851701ca153445c880b115e0704a7e92e4aa77198c28754698e7a1d726ebd4691bad54ae3cd879d0da2128ca958550a583069496041cd834a0732a9cc51f0b5954de07294daaa6b15b4a678544aa6717cc97294cf0ad954c698f8542aa5f13fc856552d8ee21fcaa95c8c1103e073aa94c71f026e12448c15527901203fc9f89413a826072aa92c0ff039d51a645b842b28d1548e3188732a83b199c2854da7916e3134a0e8dd503d2336c0d2842b084a375c6d385b3292d54863bc87a2aa3f14c43f9551d8b3e16ac0d0551b8cda5466025850caa2f145ca44551583ce544e07980f5004d224e0348892aa231d1c3cd54f387421c4234ec69d0c81504e2ca854ca7cb08440134dc3897606b4a5a4db78bb2072a45bd4f3116e37545d6c5bd27c922de62685fd175a2c1ca79812f1b9e01f445b8dd725ea52ec466816502c2204c6db8cdb2932370a45bcc4d175a04bc58388b71ba2374c45880c12825543e26e81e0aa1b13f429f550b89865232a84c04b0a1d370e9f68dc2aa0f058407281832a0b200498c550381460352a80d4b90ae153fe2fa81330e3e15c2a43d487263153ce5d68dcf0b722c1c03e8c4d0bfa18243058dd101ae374c0608f1709fa13fc6ea857b0af20f7c6268bad160e373c03e8da709421244a799004a9fb13f4092857aa9bf537c29554fb8a8653e6459880e916f2eb42da88b6a9ef017c04754f589ae53baa79d38b29e3023c00b8150a9df1de43ce54ed8f3a1e6c25186d103a2153ca75c8bd103553a609993d0a9cf176429f54e5a5d615b2a71c041011d538600e81508a5f14bc9edd3db0ad90e5e0ba8396a633206445d9318a9bf16540c446b78d6e14caa6ec1650311536e28b854c91a7234c4775335808a14320bdc17b266953660b081a50395535e9dc81caa9ab502c2a554d389fe51dca68c53d299f22cc4644dd98be613fc6ec9476a99b077c0d984e2872f0e5c09147398cce143a39ac7390c521cd2a65c5310a9953262ec854ca98f192c95d54c582e6048aa61c68104894f562fd812f27a953063dd88d4a97f4e8c1c854bd8cba143aa5dc5bb025e4bd4a5cd3cf030552b63d787f4a93701443358224a91314c42a548b7900222daa3dc5791aa6053c28748b7916e2eb4210949aa86f013c28753f3a72a03329eac4ff28ee23343e28d56a79705946ab53c59002355a9dfc6c10e054e563d987d8916f3134a0e85ff12222eb4583807b0bfa22dc2df8dcf0b7237446e980c11e2e13f49ca85790af61ffc39681251016369c24881c6a72b16fca44857aa7170104022857aa6eb05ec9b5c0650b594d7e27e872d0af14d6e026857ea66b05d4013532f8a7a152c98fd3f111594c7639193c4a6331804a5653158c9e4cba983c5f7277d2bb63028aeca60317dc9e5482586162092977c1f726314ba60f8931ca59b155c97450478b6251ea820c741286d24c630293f2924f17f49ea49218ce24dda48fc2c32601246e184935e923307ec97742058cae0812489c1f9266924260fc935a920f07e49b5490583f24dd2480c1ef272923e6327938a91eb07e498a48e9849e410242dc1f310b52396129904691c707e498f48e183da4c1a46fc1e91841073e30281ce912707dc966439183e60e421c7c1f3071d0e4e0f98392871b07cc1c6422d83de08b2118c1ef046108ae0f7822a852307c4148428d83e20a32149c1f105250a3e0f8828e852b07c414a450589e61412283c4f30a0d142627985088ae7155c2b9420383da080a104c1ed04111536300854c8ae3155c2b8456d8aae15b20e9c60503a5072e30281ca83a318140e847978c061e5a2a9c6010aa5154630085508a9718042a5454f8c02153a103c1ed040d08060f6820090fb224c43e4869912621a2450c8e111411fbe47087ee9023238440847b392261eca3fbc9130fed1f3648987cc91a7248446947b192421ec244bc921112d208e490882291bb248447c405d92120172459c90911651fb648487ec8f7f246c3df48db92362462432c91b10c91f1e49387c6915f249c4574863924e218a3f9c9310fe5046e498811a90e724c4439484592622112443c887120d236644388f4913f221c44f451d91be14723f2c8df0fc91f4646f87d08ff324143fc4623923e188a3d7c91f0f5d235e48f89008fc3247c3f0462391c6188a46ac8e90c45234e47286228bbb23742ee48d191b21772450c8db0bb91fce46a85dc8f8f235c2ee459991a616623dfc8d10b311476450851c82371fcc08d405d8f8e0172004c7bf00111ede3db80088f671ecc00454b78ce608be0f7822ea96b059c0e6c605039952ce1e6870b024210041d354b182da07822e4c6050b91352e0fd8d4a88231a0c208535180764d429cbc1f1272d4e0e0fc9382a67b07dc99e52f983f24be2976c1f925d94b6e0fd92daa5b307e496c422583ea0892111c1f50445142e27b850a8e23158438841238ac6048a10fc1f5043d08860fa8220843b07d410e424383ee090a122c1f704890a960fc82a4848307dc120423f83ee08fa11ec1f7047916062ae85808af715742bd457f8aba15fa299c4fb0a65143627b850c8a1f13dc287451f89f2147a156c1f905590a9e0fc82a6855707e415542a983f2) (q (ReplayFast.packedGroup 6 0x59ce3828119072159c633e966f80c6090ab36c6a7052152fe3828119297e0822b35c035041159a6340823eaccf1f74442566580d208f2b31c4cb1d4d598670c80e51631597e70f87a51c39593e01981bb2c9d59760318240acb7018c11e5659820a0de2b2bc10300aa020a969d2d30f2d59569bf963aaca712dc25884ab1a0955eeabd80c8aca3006c320564f8fba0322b26c4c9097a3442b25c7a71885592602b9630ac8f12ec75356458d020902b21c705071d590602b822eac7f1aac148563d8ce21a42b1dc05b064a58c2b1cc063004d58de25a8d10ac6b10641225633a65208aab18c675045958be05592d8ac5b03946be562b88fe35cab14c6912c4f236441b562580be03e2b11c6812679588601a820087ef01a408043f587ee165c1fa561f8b8e024a988c0ab067e0aa2065c0370a0a4c44065530b8ca2587498586c8ab5319c432595a92c3b00d495d538d80b64e32b0dc34705514ce61ba933901994e36339932786220dd4993822c8c1f183c9c647d3913e1f4ab0cc09d060e0a42b0bca91151e009ab0ac5ab0f361e74340834b08260912b09c70b074d574601f95d0ac231974b07c0450a2558362b892e7284d54d62d89534ac171964330876a8ebb1cf4345875cac13438c90682d5250d581e15382ad014e0c0aaaac2e12aa951ae1d583e8a3ef0394a3550498022007c0685035a092095c128825b206941268fb8259049a41228fbd1f72071581690c82d121dd580e00780d2ac03010404955ff832e05526c8c75b0ad63642af5d5ff2bd6434c15e90baabd70b0caf555ffa1f2489415d9270abfb57f415f82d1241157f686d82b92185080e1268202abf7002c00b8152a1ab57ec86a9277057e43fa86ac2c105ae4352afdd2a524d60b0c87955f9808657de3328220abeb00e401e8035213557beaf78a0ea8ab515462455f3868208faaf8c0c1022557be5098387142d57b6334821eabd70b5490155e980920872ab0d561102d579e6d883871b9557963ff880b037d578e35d82a6abc30af48ac51f784a647daaefd451021d5776139821cabb700740ac55d9825a524aa10c5b32841575e332821e9127011c0ac41c78d02224a0dfc1bf0ba2071aaead0fd0eb643daae9c79f0f421d4496a55d18146034aae7c0a701a55736479869080a30134028857aab97124c0e255c9903622f440c860501ca145c3df85d58baa1532ae0c5bd0bfe56fc38592bd2b81571e38586610e6557162de85ff2b7b15e4ade8d52ab870e94387870d0f39570639986670af556fe6a98579023e56f60278150ab7717842f18466ab731b9c3d0879f0b3e1d442f0857b1aa6199c96a55b78016034aadad3b3048956ce060810a8d671acc29955b1808e012c2bd54d58dae145c29894d50f2d56bea0687a0aaf30124abc55ad814603ea374c79d0dd21e7aad5c629074956a634888d91055569e8df91c1087a46baad2c1b303c54526ad29149076a0ec48c855a5a2a2473c1dd918ea7c711e49f155a3835e05cc0f054c5835e53126a6c1ad08f21dc46a653d1825a4f42ad0c691010a567e3e888f2a6074c0ca14559d807e034aacdc5310a9d566609b9182aafb04ccabe5597852e11829e8c5f727a155c60b29570ab2b04cc5bc55938e1e0e9aac8c68f11e224e2ac7c0c1211938f638f8e3c940304bc2da81a51401563627f9533818254ca6a6c3870976505c6a6558b8c0618045ae55898c02503aac3c6e70e05561697b8598a8df17dc0b2946eab070694a4655818b7601f4a6e4d4d82ce35329e3c133278d55fe0759551aaa2074aa9ac5f309fe54d28a4d153075e45226a6c4bb1a9955f62fa93d09403059c50094b4aa0f145ca8348678ae2219c1e1557ba6121f62a55c5e10f39499643393de922b2454a55926524b60b4486754ab85620b1c16290d2a4cb0ae415d90e2922b245490690b9057e480248ac915216e0b2c901491d85620b241629270922f0ae415e9286922b0ad415990ba8b0b4a2c87782bf24c915ce00594aa8a4b0134290c6690449061e2ab85211186233497588cf0f8a245c0c385250eb9148e0b08a01291914862ab85850ae6148c0c387fd0f8a233c48e85208a47148c29388cf122a1d72a83c07d2a0d55ae0b38165172155a633d86790b59559eab59567076655a2abcc66505ea0892abbc165030955ae8f2956b23b155d627f9476aae711949768460aae3058468653c78bea4f1aab7c4ff2a6555b604f830b051955ae1d7919caad30ef48c75567a39e0edc8c8418b85d2062a465c29708cd219e4658866a7bf11e49ef5565835617f423f81c4a103420480881092221558e0968184aac3202c0e2555f8da21c0aaaeccc30305556e408887a82b701ec0c0415582b6003c0aa53c782ca4f1aaacc3a1072a1cdaaabc00d011d4fbe0b081a50b6a04bc2fb95010ae2230c46680ff10264fbc0e554d38b62534aaaac04901a124260558908aaa71aec1a082a8aaa353ac2a8554f814e0aa2aa6c86b0ff9552e9fe879aaa9313ec2f755478cd21cc2aa2c0eb0395550e37392e08a4314843ae554180fe0442a9fc67725a954f62d581e6846f08dc013550b898a038c0e84dd7a5aa1e6a6eac4bf039d374e02482249ba319846e7c6af0c8136de0728db70a9d369e072810a99b703940e54c4d835a542a583c89f105522de45b85c519b618342ff8c4d1baa) (ReplayFast.packedGroup 6 0x5eee3ce879b0dce1382bdcc20b052e125c17d550d8a625432bdbc16703a54b5e0b092d703955286a50844aaf6b017c01357b3818213fc966439b836a0e6a2e6c5cd03895ec62fd80c703895a8602480a705c25a841545761aec2073abd7c367022156ee24b95baaf5b12cc70157ab914221eabd4c64b04115e9e26a9798af4b0e4c3098208af47195c10457a1817e0712bcfc4cd2f3114ce95f8532af3b12cc2578c5aaf3710641205799892e565abc2c4ff2f0a545abcbd5b101a55e5629894f90a7d5d963739764aa4b549444453998af64e646a9576989fa5da2a93c0e50a62549c0e25793852e0bf2bc8cc3106de2b1abc7c81311811f0e3e1888eaf1b0304a7d9474ab770a5cadd578b895212bc71957898a2e5dfab3cc4c92cf15e16ba99784af0f13fcbc2c5b30be615b297ed2fd0bdd5dfe07285312efd54863a984d12a415e0e331850aaf031ed43ec577fadf2074297ec77925fa5df6233977b8d7e14cabbcc367021d5dde07285310bf218140d684a90ee2073cbae88172eeb16443e355378a6254dabb9c5a50f35550e26a9542a72316f49c85771841610cabb7c485091236cabb6c7e7021d5dae27e96b8aed30494b5c57678b7a56c4b9b57658ea6136c3d157638ea6136c04b5761a0b2043abaec6052eb95d7e3a9879aaebb14c407296fb03961634badc7c7102d5d6629896e8aeaf1eec41a5755850a0be2ba9c8bd11915d4629893f10fe61634a44574f8c5a18fc399574d80925c42a91c6252a4518ae315863d0e655d2e9d98242ae9318cc31e87572de941ee31e863909f641eaba3c00b01a95d1602f80f6ae872e8403f8abaae831bc43cd48d18f7e2342b9fd44f02215cf61ed973b809a088ab89c04d2e25047e08f83a8ae7308f411f806d27655cde2de93910e725ae2b9ad38b0a1d5cce35a82aa8a8b07d40fc82f88a8315042e68544ae63047c1e583a6ae5f1994111572d8e121dfab95c0e50a995ca6a27810aad575aac26184c9165d5c9e02f808cae4b304427f8c00ae47189c31b8730ae4319a4176969ca6834d0424a571f881e0eaab8ec6670096144ab8dc7530f415c6629894ecaa5b1814a9657178dae039cacd57158d6a0a9ab89c66504495c463348222ae1f03fca85570d8cc21cc2b47c29706ad573614b835289eb13d4ae64359897e5a3a11bc359046e0d5ab85c6c70186150ab84c2672e0f018c04857058cd21ccab81c46107fe0d4a97ec77925fa119ab80c0e3039d5bfe143844aadfb4e2c0d056e1895e12a473d5653aca65b8468e56fb8a6203940e596f9a9d61532b7bc6950d364b5294dd215122e498293bc7190e2e393a934d26924ee4a6c21e92a4a4d35bdc938843924d15bde21f843b25295bd627c855f0b590e6e1cd9090ade743bc2b59094ade3189c31786a0a12305ac0914ffba1223fec1279094addf4a0c945856b22d95b8625496e0addb017cb75c03f01215ba62ab85f30f8d27464e789d1004d4f6e4da89b3004d022e9ed852881130224000808aaa5b06b4a9656e793c2278c01356e589a64b22b71c4ab094a3222abac5f32ae95b8625284ab1a1d4c2e16a930aa71b09449c6557d8e3e55f2a3ac5fb28e9558e0b29562ac9b16eca2b4dd98b623762a34c5bb28d15866258964cac2b0ad4b0c42038c96080a48bc2b1122d542e0b3950a8a3b16eca6e411b8ab6046a27ac4f50a3915de3338576abe71a04af955dd80da5852aaac0a72aa9543e02195dca9ff05e4a8749078b6a53fa102c1ed04090b7616e890691f300dc47c48f5868223d2b5cc5bd2d7114961f38524adbf0e746ac56dda6564bcaa04c5fd28115b6e3a8874d25aa4ff43cf56d981fe18143b893e1035a5b5e2c887f28d6f17bc05686b6a65f14c499756d58366077ab69c53129b55b462af84f90b8e1d1c2d65255894e129450d504f8b7a17fc2bc5045a09e4114129825923fd47ee27b863d0c5617042bd8579029a1cca83dc77f0bdd41961398220a09f41ec92a824b246140d681a906511d247ec12a904e8ecf157c27c87670ec216b2b67c1fd2bd60b4cafe445988b217bab62d60705f5426e060909aa47f1d4cb625065a06a4194909824b247d5b3613a969ead9706ac98056c98b7e15eab63c5c70abe13e43a596c582e216b2b60c4832d815b0e09b848322a55b0609b85f727795afe53984ff14f95af654f8a8d09fe2a9a482c0a71209173e40589250b9e1e32b5dc6d10d121c0ab5cc5ff0af515de2bb85128d3b1354a7746978d2e1a72980c5b526015adeb5b8d9d01c62c2ab5bc0eb01ca2bfab0dc0ab0d76586ab5ac00b002a0352b59c04b2d63198c28956af8dca1b8432056ad9b021c5c6bf56ab967e12ec59b56a99db61b5c769418b814e062ab53c1fb03f211a2b52c7110c814c9e02d932691cb07bc47253a3a7460e4ab51c063011957de02495f6ad43189c110569f8cbe5a760248220ad374e1cb105699867203f2b4bc6ab051d5a5620296938cfa08fab48c70507255a3e0d6948cad1b197c13d968b80860882b38c26f2ce15a2646b88ec8f53315c3d48c54ad0f14ec6ed56818caa59aab28c29b05325a04b288242ad0b1a04121536d80664db2b41d57b04115a06319823b004d59fe33e8242846f0a6411b567d8356506ab3dcaeb09522cfab23d6471a5159e62618e6eacef0f1c20b5675a70e082248fc64f123d)))) (q (q (ReplayFast.packedGroup 6 0x59541034009b12e10243b18281085e0f1c1ec83d5075a10cc0cd81970f6e19e4b7886a1273e458c31486430cb21d5c26a8009007e0b941aa837d01a1002685f8009216942fe85f830522120cb400491f5237a446c8ce91ad05aa57f2884d21d2212041488c87852235442685f921d0012445c8ce90b522c20b1c1249109235545868b08207058e4e7288bd0ad232a445c8f791a7058e19d41249326801342fc3c2919923aa47b48ac91ab223242c408c805b001148768e68785239145de3d58ad8a2c700540068090a2bb0b8cb4643bda2ba6264c4d83bd075e45da8aed15d22c648a41dc921aa2c70ec41df921ca2bb45748af83b322c5626ec4c9175076e460ac4cc3c107760ed494c589788121d8c140843308121d8c33c8281032e1a84314865f0cb61d5c26a842f07d20eac00b800f012157f63288209104220e43538900abd757acafe82d7058242da44dc03b30fd1ede2069670816f067c04a4009878215ac0f6865309e6625c10480b700121edc44f87f926a202ee063813e816f02dc05d889b027d625e2b584f31042209c41487af0ff2227409f80b926a1625608c813cb1271c141c858918caa0f0401c8206b11f0054006824105320882c46c8371086622e1168005052162262f681e6b10f03ac0b381d0a80716e4a015753aea61532c42c1af03bd5db607295752ed923164629370b10704cc4628906afeb4fc407f81a52fe962062fd9391209e049427e9795037d61fe09e889b91361422c3ec3fd074504e608c8138b0f7199ca8443d387a64af2c3cc017003a03eaaccc71f2b315d6e298975ab0ef02ac15647d389ae06cca7792e10b56586c0f340898c92149c04487d30a0961d6b9782ff043928f6b688a3cb0e7010cc38c65f044561be05582a4adfb158c2ae8158829717040a596fcb0db1c2c1d2586b835a059c25d81d2ae770f9cb9d586980aa00ac0818084b0cf19244728505112e20bac32c19b011950bea179390b0c72334c30c813037d582602f808f2a7b003407d5339ac124ce297ec4d703661de497e46b78d6e54f22bec5c10af957fe0dd813eaa471af41555257883607aa8ffc5f5091660b2894c2290651447639b96c90e654426140864f0a7600dc89486a50d9223ec47e930911321f7447c80cd019e159404d911d04120eb409b95ff221144a6327853b006e44a43ec91ff11320eb447c871f2a46495a8ffc7d90fbe4c2447f82090d921a948ff585f806606ec064585d87ba5c42c2dc3d50439494612b961ca253494489480370a76026c06655f580b60c44116519b80c609840495161a31a466c8cc50bfabea4584847803b217d4586019803722c1604e0dd8c50ac13604cb0482c5058e43e2b04d81321d60b44b04581385a60b5416490e2a6734ce4c0990b905ae5822c09c2cd30254ce690a90c3059648928cdd19b221a465484f831701360b3c29d9338b0b34ecca9c58578e820feac2ac6bd054d614e1be96af0e0552b60968aec827752b409d5851a7e203fca09584f8a62039c2a7984da8ce5102b92d725180d612e2ae85610e6d53360f4816d299a6102c24c7530f45611e3a392f10bc21be43cd58458bae074ac21c1d1039e16542cb85d90bb6154ca058796b08305b40f481e4b07f1de43cd55238eca196ca9186a0b07b003c00583a70c62090ac19c405306560ee01586450a7660e62938504b06f027c146583588ae4b62c19c3490ae7097c11e419980ce01ac2d681990ae616fc21858319e2e030462246bf8d7e0aa2c17c12f0a4560b60978aecadc306b425481ceaca7108c5225575a7e203fcbfc554186de55026dbc0e501fe4fc4c0184a30f421b446db54f3adc2594a3aec5b70eb91d3e3a794f2a6e316c4aba40db881e0cf422b80db26e20ab2907d23d241d59460fb9650830f16e40c3560d8bee58322e7c5fd0b9d60ae0b294308a5f16c429753d58b6a4f52a80c5b52a014c560f89314b0530f44c13c70b0e6d609638f8eb8b04703940718e28b04312bc2598e08b03f12bc25b8e98839703940e5854eb03b1de4a88484786ca08a4423881ab037175c46758198dce5442c0bc6690e6d605617f972f05f1604e16790bab0232be403e8d84b01f0134112580d8cc21cdac05c2c91221602603e8d86b00f1d1c3b5869f0859601634986408e3b1c5438e88d4b0074fc407f80e5299307440e7859529915de60719778b003168420b411186ca0442bffc6c70a8555262af954891371fe444d57fd86da0dbc48857fb912e23babfcc0e51b6f36dc2ca85509bab06b46ea57f780fa0442bfac53128270394a094dd581c63752091c39f02455fce26281a5296911de72684771d415fc621e91b8828705ac0a181a0a7d713349f557ef825e15c2bf6cea309763a0abf5c01100460542bf4c47b2f6114de29b96e88b031fec2c056dbadb61e72bf3c2bd23655f9602681588aef013c2bb57ad895e5eb2bf1c887106d5f862bd87391aa55f7e026821c8737050c1cd57dd895e12dc64457db82ce12bc0e857d983f607dc20b56e1896e5b82bcfc3952f3d5f5e20c81c6afab093cb2457d381fe4f82be8cc7b026632fabe7c4872f615f3628b852aaf97135497057c986ae5f1e0348242af8b03ac2a957c38f365b7c9fe54618cc619842bc545382ce1314a29822928c1072e460881f03955f0628194c0af7f1b44a8b57bd8bc2) (q (ReplayFast.packedGroup 6 0x5fd43f38da6b18b1ebc44a8508b187134ca1558c1802a034a0e0c5f7025e0702c5fc6d70f2d62f62fd80c125c962ee3a394f4b17301f4a3f58b781fe0732ab7c5b70e2e55bac5ac0e3316162ce396857cb163132c0e758af8a2e037445c854caef351b40e25059ae024164bbc5527834a0304a9358adafea2022c55cdd527725592ae5c0bf2b9562a63918729280d5c0625997008fdf1fbc44758a78cba1daa9e2d3c5101962962518522ae7719a4b9d54ab8e8e52ac97858398c9260e2c51c1b30ef2135c233588b8cea1aac18e988ab14308b4b13868eb13f069407292d6b09b14c4c26854cb13b030c5675899975a06549c8512986ca44a2c4bc915311b0be445b588780d20cfc11e5845ada22a12462c12f01022312982d3050d6a4dbc155583d8946025ca778ce6814b0294069583188ea12246e55811895e12a473c57d38032007c07d57bf83f607e423557ad8ac20ea2bd2d5c903a55d0e38f8ef2ad0750f468040ad815a03eaa1ec7190e3e34fa9fad0a50206409293bc6370755339e6d092771a0a129c6735277894a12b4674512b895212bc6b640cb8a4e032a0b7c16f26d54136443988c9b4312a4bd645338a6617ba6cfc24303224eca6cec2d50ca25a0a6cdc2c32401366682687171635365e93b8ed70e3e39426cac1f703f20d525d2c31d22552bfe6ca8ba5116e311457f87ab09163684214842b0942366c06b83832ffa4fd26cacc45116e5d546d08aff1b3a05946cb8d9900fa10746ca812d090606043ff880b037e03046cd4d9dae862bfc45b97551b42170c3048d990b7201f46cd8d9d0bf6030428b943d1e2e5e946cf84fd101a5ae40929501891606faa1ec5170c0216e42ab812f0bee54040c187130ffa200c46792f70e7650f4344876aaf4b16e445388010a56060c27e8125025e5b246cf57558f5622da2e5c1652ac604b424187fd0ffe233c40585d70b96070aba1cd9b2e862e945d68d9f1b3216d42f984ff15fe01f4c188d9cae872bfcba18da11b3617e45d68d991b3a31146cf84ff018216c478b807f08562442ba1c5c50c1a17fc6cf87170b6631146cd8d991b3a563457f5203a7626154af1879a922f480c48e891724b5480e9069225056e480ab78d3b928c55a6637b9302acab06c40ef427584ea4f32297c4ff0a5d55fe28b80e52aa1521624181a5292e518c2c597d31011518e2fb9462a89b171c3a3816d03d250442ef85e10bc616b4a88932b03bd4ed637a9302a6c70774b4c532784da59fa5b0c19d031e16b23dbc2710f6d2d7e175950e96b35ce4205936296a705b40f496d4969b01040ac4b4789265ec259dc6c721f12cce0d5847f2aca112c05a97549637045c5a34ae78a2e55fa4b1c1ab08f65bfa224c77108fe06ac2244117822e2b9c3028963035a1dc43d387ab16c22d7ca4286d10dce2d4c58d8b590bf203ac29896e11653205c40d87c7117a16342a94ad784660d524b1c96316762b5c3bc811715ce1d1c34e93b116362ccc0b38b5316b203acb8c4af98c0a22ec46087bf103e611208bc11715af1eac5af4abb83d217140bc875309ba53fcc2093b50bd251342d6496588324c9a08bc11712c71e9c5b0406f80de090208bc5c30e8e53d459d811709ba4ebc0bc91b50bce17b40f385ad084610743688ad701ba145455d8b290bfa2d642a8978f2851045e3a394f51676170c4b2896308ea521437186df15f22ca4a02876b2caa045a57cc74729ea2cec56b81ab1666354458d84a508ea1dc4b78811710120d8c4938af908562aea08bcb330e8e25944b197430f3a46d4a778775167612942788889185e1be437893f116a6045c5a65743894613c444493f1290a1b445a98b592a2e2d329e0c4ad09e24f04c4356f190e64b4456b54858e8e60fca8891b516761db42518475290a2d345ac8b530a62145c2fc84f1111221cc9f896d92a2e153457384df16362b5c19081ab089552168da948509b62c6c1b1842115f152164b1896526060d7438186c10e8e60fc59d84752a221dd43b68b330b861dacb058b4d16a61c4c39b85f90f1a10a4213892b157646544029484acab25944b1869f26062be4373836316354c0e61787752a21045e38197bf16b103a60969302817312a429885fb034a18143f985dd0f8e202440f887d117207146a396e127c2112ca8b80330172045c07493970f762102afec5c30e8e1daa40ec81d29694e8e1ca846aa73f17fc9aed38b2e6d4d0e09988c4a64f61243a99623082d47be3bc849aa3db0dcc42787b52c7524069ae8900a36b1d1c3d051a78c2218749d18208a33b0cfc33e933ca32b4654c08808100f62d328cad74317fd45862b5937326861c8288dc3eb10b544662d0840b11c1445e7bd85aca21310248ed8439087e46ca85fc83d26122164bd2433b8e020cea485d83d04451ede17583d5043d102621c843d23690cee19d8409229e46843db865f0cfa1a8433e8f730eb21d943b491cd11c20fac1ff841d237e4cb41dc81190e0a4714c4986530ad6242a3dbd1a10cfa3dcc8a7833b0812463401c87b70eca1da48e68655078223841f583ff083a46fc08c989310aa20841048787055e12848e048e1a6ca090c03685ac8f6f468433e84090d42196c32c921c867710242cf85ab0ec60cec20687b7034210ca33cc3c111c10cee38091a080130ce419d8008881309fc13691a085cb) (ReplayFast.packedGroup 6 0x3734ab28c56917f2ee4358c7470b861a7c1bf86e72a221c0c358960b0d9d1a365818b0d278e2c022e9c5d3083222dc3d387ab176e37cc6df954309be55ac6e58ce127c22064335c8010c472c3ca018de08ba722dc21887a70f56136c6f944f58636016c97f80ed0fca20d2087c1c901d9034632e95088013043c06882c3056e0b0400486c1055e13d4c8391dd31ee470227ac4f50ba642b445f930c8ba70f546e9933f0cd64b8a2a7c50d0e724e42117c6730d22589c97f410f81a20b0c15b8009055e08bc087854f07aa174c85296ed238d174e1ea827104ea4cfc857454fa31a1c048cb438b83e2027c02a87ae823715ac32781190d8e61fa087c22f01a20b0c15b8009055e043c293838b07aa046c99f821d00863ff208dc27102350e2e8c6909f203e09f48fa410f845e034416182b70012043c1c5918d269a42921c5c10f045e0e2c9a680d1045e043c1c58535060a193c16186a70d820abc1ea9909043a2d7c85a804d1ffa423419d88952662235c47290a106660cdc855892121650f8612983e08a6b0abc1c1438b81a20b0c00482af09e90a262029668821f0344004810f00620a241c5827d203d0e2e1388289856e463408dc2772049043e06882b70012043c339853504e2002408786730511043e06882b70012046c087838b0a6b463412f91a0871709c4004811b021e0a2613291888237091c08d80d10586002415792ff05120e2c12e84f581ae427a1c5c0d721410a2606882b731d9046e3279628821f091c08783e101a20b0c15b8009055e046c1c582af231a429488880432a05043e12380d105861a9c15b81f100120abc144831b063a043c08d98ed071709cc84f910d007e540a08dc2af203e3ff480880492a05043e32784f300ae1a3447688ef11e64cc431187af112e1f44b2085593072141c043808502ca0e2c39f85350b6a04a408787e70fda4fc408d854f0ba613d42cc468d8c9e1a42117c0d1056e0b0400486c1320e4704138822e87c319cc293864f2c522392117c6c10012641cc7a804901a20b0415b91c1055e0874b4f9721075a477c8f2822f22a60f248e7875b0e0a00ec2b5864f07c21c84293890f20521ef4c4a817f01290f8601d864f0676458444e861911e61a32117c2af009208ba19dc03b26e50346004918b07c209c41f0800923161b0415780d1237209d4b4f833a81a300248c582af01a23956026822f87b60872068c0d1204600248c582af261a46dc29383e10d8245347bf98f5214614ecc1d88952662616c00783d52bda087c8de86291caa0ee48d883a707d60ffc8cf80570ce6094c1174f7f80925c8410e91bd07aa1e2c8d943e18012462c36082af31ca46bcc2882cd009246ccc2d82af0012462c36098e530a201248d782cd2366639c8de864d01a2408c7bf934f07c2197c33591b9236e578401885270a0e15940ac801d27553dfe004918b01a2408c8a68f7f0ff646da7bfc2af0012462c36098e530a201248d782cd2366639c8de864d1efe578644e88f32bc15bb632f8dd2abc3091c12f8279233e46e433985270d213dfe01682af0012462c36098e530a201248d782cd2366639c8de864d26e6149c13c91b881a300248c580d1235e0b348d98277055e010cc2d40d18012462c15780430d82543c13980d106770f54c7a40098d820abc7bf82c90ca20af416a91af21460cec811803f04fa0e0c182835b01220254b76805300ca018c0cb819f0b5a467caf08039001264141268673045a628441787591046081c1d683b5085e100c8d840098dee00221adc06103220232004c00906b547d601f80d1a2c6034219dc2af0d825f9c16482bd0676642caf093d323ea0f04c48882110aa64341e391b12d22643e21b849eb21b1b049c497e6ad230464b48590b855e1b04c8597e686770cecc85c3d709410cee12c824b067646e2c84c2af2bda19a46e9990904e26392c84c27130a163d6c7a90a921460b048585907a31646641609190a3eb46f415e91f49eff3dc415e8f7eabc357848a65905a3720af48f857e7b20a0b4cbf35905a3760ae48f059038ce66282832c04320c916a62d4876ab2031dac3a58745074d63fe31b8736b1fb15acc7cd8f9196163ee29d856b180563e60618b1ab1e363c405f80c3196563de138930cb1eb63d48dd82bf23c163d616b82c3236563ce3cd86e7070563c65aa80c715b163bec7498ebb1da63c4c7598eeb1e363c485182b1213d63c616382b5231563bec7782cb056a46cac77d0a90566428ac76d8e9235e429415d918d057e4704c75c2af07aa1282c74c2af01ad639e1f18520b1cb639416782c3235d63968dd82b52391614685290b1056e428a2e6c0e5034a02fc1b6810f0fce1fa4c28880b0b99638e0a69390adff511c278447188e25bfac70c33507ed532645c881729912c1e32b8507160e0812c6ad8d526e1637ea7f85ed275d28062578a0095db17dc09784a908e62bb2c6ec07d02155e960b3874109925e922a8c5170aa1636e2f39510ae1714c4b8554498e8e5122c6cc74726061daac6bc4d3276d51de0979476b1ab230cc69d3f12a2d53be3a394eea8f717fc2de872d209e629ca3d58d182c20694a1858cf8ed6633634b842c83c717b40f157ef8bee5fbac65c12d28fb51f40df58c9825e16d4b0658c7818217fc2de9475101a20040c18125273e5d9c8024da78182))) (q (ReplayFast.packedGroup 6 0x13845d586f5307d17c621683831222170c67087470bbe1784a8886e30be21bd45d54da5890a122c6234da3a47644c418d925a97571dacaf690348be3170c0c8c19102de54e224dcaff0632170c58884991222107421193b1093622dc1b185f1130225fc5d58a17094e36b41fe840528921d94af68095070640d22f8c319116e2c449d8841d09362bfc2e187470932285c2f884a30966129c8da879d19b2179c2f681790b5a4cac0f345f192222bfc45b83632762108c20e8da30be2369466c8ba7189517c64888aff116e0d8c2e1947309e217c4444888b01fe202c1ac8cd52852305a6d6d1b51b571be49404da389ba0e0c9404d4ba63a1daa671c4ff1e2d3386b3498db2e71313e8c4825723512ede12a9188961f08a45874bb5869659a25d9c04f0a192c4645b87a716212ebe0b294029623315c24c8319175e338c6f485f909162c44a938dec975f37a46f1891118ae122c5d78df10b6213fc4628bb9085236cc38f8b112a6637b25d7cc571bd224445d681e901ae2c4404a8ded01822ebcc4093e920092ec60d285b5305d2ea60b29456974f17f424894ac974b505c1fa4b0f8972490a3aec1a5292d1ac6b91939a8a5f01fc29743198eba2e945d683190932244445b8433282217c435887ab1bde37846f38b0f0b624f623aecba5063212644888c5518922eb46298717189e31443ae94192f0d2e9645b8ba50f5631525d2c499063210cc45b81e9174e06943d58dbf161e379c96585fd1617122c06095608f531ea445b452f8be614ba582c07b2925253637d900a8b1f54942784319916e25343a99763240612644888aff06c60c6420284dd174e163c1c180fd2d6e448c5d291348b1f25349d8831909ba2e9c24c89112ec62bfc1b187530f321ac407598f301fa163c20d849b226211d42458c4a8b1f07ac8884319893224444a6976315fe0d8c18c8ba70966163a358c7ab1bd5163e07e83832d6e44ca18cc7530f3a17b4b8d89112ec62bfc1b19203276205e40f3838315765824b118435082e0c641e48baf20c2129c58244998b1e126420c841f084222dc3588ba7129a05e49d7971b0ea64ec4bb185ed23de1dd40f396dd30f21cd40aa83a9082e097c1de87ab1b611ac624c88b708421ac44a6c7a712991ac624c8419083e108445b976315fe12cc3d58db1176e072445b8b0918aa37bc24186238bee60b224cc8b70f4e188c45b842b0b1e12649db86b1174e2c2c4a64ba78f563382585c58f25c2109425093b72a8622dc257858f01fa5adc89c84ef0df244ca50cc5fb2a4d126631188b7085612644a6c7ab1be512662c78623084a10ac45b84990d62570c3d598311b96579c25292908d631eac6df46238b1e188c21388b714322c2c3588da3175231246da8dc1025a46d4368949910124fc46dd8dbd2a2e36e2358c623084e163c45b8a19161612643588c471896315c252846f070e570c94846b18c46109c2c788b714322c2c24c85c3176246d43a395c309161e743ba894d02aa1ac48bc8bb3174e04bc6d746b1916e12b43588afe976745e4948812d070e2eaa5d8cdb31b9a120c25283872522352c5dc8b7f825a45e25b4c4a527fd2c2ea778c571b822ee46d9812d02ca120c6f48b111bc60304af2940294331e9c45b4a17890a11d46d24a1180fa4d0a4a6c8b7142e11d424d84a5252257bc1c38a111299285e50c8a17129b601c39493fc8c475d546df8bb702ca188c6f788b718aa04bc6ab848b0ffe202c58781bf0182379a311cdbf176e05942c78c55116e10c424586231bc237ac6f380d710062c3c03e80c10fda57c4c4084ed07b243ca335cb952aed174e9e58b952915163e2c785d3116e253421284190f5619aa584c1eb17592c0603e973f280519ae45b84a31b7e2edc62a8b0102ca122c278866b1119253645b858f0ba6128c4a684312eaa36c46df8c55090612846f38b0919c207a4a488b0e9613315424181a5103a2c061b38b0e958b0d9c40e494d916e163c3d588b70f4e37cc26884dd1bd62c3c6f38dcb2eee33822c7c5d3084e1084215858e920f04cc93289068b1f22dc2c787a718ae37a45888ded129a378a2c7c8b70b1e36ac6238dad160236a44a6c3671297039c43bc51730991a3603e940306ce039cb9f458f916e12142e1858f300e21dc34685ff094205547bf860922a51a362e188b7090a128c3068ac50da22c240b28b0b0d1a25344a587290e464ff2585c36701ce13c4444888d27e22004acd94031bb52c265818dbb1b720d9ca8b87c38f8613c2562c8b7090a1d1c2e183052a2260fc2f391ef0eea13841d281dd03b6035c2d68515158a515458180e7210d2b162428165158a2da42dc8b091616376a562cc4b158a0e1c073913696d317f40748b051b8e2c2e1b3887d81ce613243bc8b7090a128c6de81651bba2c2ca0183672dfd163e45b8ba70f4e2ee45d985c3176217e45d488b70c0214c42c78b7f116e51cc5b485ff2d822ed22c7c4a309ae2eac5b48771070e11240d5887710fa177443785910b1e4b1a7bfc133025a314a5afc1a515cd2c361b3890f8dae613a45fc1672efd174e57f85d3084a10ac20f88b70f4e1eac6f98dbf1b62550c26f8dcb27c633822e9c5d3084e108445b87a7117e128c358976f1b8237a45888de31bda0594a0185170a621ff43ff88012efe4fc4405888d19c6153427884d3020a) (q (ReplayFast.packedGroup 6 0x13e42e48987120e1d1c3d389a0930f06b425489f102ba1e9c4d09763132e264c4c385310a2e03ac2a694eb03a517264bd818d09f25b1c2e48a4d2eee254a2e4c97b031a13e42e48167035a257c54380e519b6206c3f6842b2a82282a2e4c771035a1804298907b2dd2205c2e4507b8bf25ddc23a8b1b09ee5ae409293bd12853ca62fc855709fe16c4a968b95915a230c29e8aa58f0a15b2529c36f09e125ee2e984f912f627fc5298aa38f4e2762529c9ff03d21e9c4ce4a3d8c0214c42fd94750182034c4048f290fe5267627b801300422eb44b98a9f01a65af406090ac92f725fc4bb893d132e264c4ce8473035651d427f81b9901e22ccc5e418d89f2174c4bd80250026006c01096c72dce1d6421b84f70abe27bc4f68947037226942fd80c108e606ac0e2880d101e219445998bd09fe27d4b5c904f175a17fc092814d0e26063483d92c3147927fe0b696d08ba713e44ff817f12fe170ca828a5f14a62a242e98a4a94a7294c0b28aa294a7294c4a991b714992a8e0d5847300260094010801b13562c6cb0b8a77a8ea2e54a014a5f80260094010801b27b627444a189c9138a28de0b285b5280601f427f8803146b4bdcbe649ff82fe1e9c4ff89fd0e8e54cc0ae89a512fe26ac4fa49ff89f21e9c4ff4a2b8c021f1c2c6972a93ff170c4ff8817101606b40bf8013004a008400d897f1456274455389270e8e28dc20e8906945727fc40f81ad0ee218042ab8aed0bea177429889c892ff13dc00980252d7225fc82749f18e9654ca4e6c72d209d266e3c5853c92c316fc396857e89f3273453b84f913361e9c3d5848b154a2a8ca5c87470b8654cc0ae8a351012202c07f888b149e297c9f089f129e235444b0925514562a861b384f0949f4ec4a7a8906946b17f453b848b2932070c52f81a529ea27c227cc4f9154a1e9c53b44f994ee13e40b696d10f562a8a27cc4f90abe171491f8a4f139a29dc27b89f12ac22a84b5c8125029a28d4241956b8bfa4ef2ab0ca7709f2157c2e2923f149e27344f896c1146a55842148aa2aac31eac53b55498b8215eaa9fc1b32a9154f6b5c83df209d47ee2ff91faaa67170cb7a552584f661caa82c74b29e305e4b7a54bd8b621c7c98354b989ee049409796b9154152ae2f385aca92f1ad49884e2b81ca38aaa48ceeb10ee3bf2a3cc47b2f4151a603e95d8a8af350c77b8a191df951560409492a86703943f39440a84f031c05f8b56a6cf1b349b354198cc21902a0bc335267900063ee87e5019a000407653ff8c8e149c19d53e98cd260a29ecc1dd06865d129d1c27730b94dd63539614a6e714c43f9880928e94d3e30085310fe637ba9a1c5b129724dc297fc1051ff94b8ec3892cdb0ba1daa963c0a32b6e56b2962cc6118c613fc6335023a046409c21e9028a4cb0564005953ca487017c8b180faa3eb028cba395aca3df145c27f85312f9a51e42a6453f916614fa8dec5172b0a5f328dbc1ab0b7213fc060812f259940ce8188785206546269969566a2c307bc33a88eaa29b56ac1115135a07a093c8fc4637aae60aa431b83a6a24722f4a8b50b5ab92370a859d37527160232830c0c1034a41626aad42d036654843bc8d552c364e8c250504189fa62f2808c16525893dfe39693909be70374a164def915a150a6f6c16d2dc937ae3a084c729a9379e2d887bf81ca5e923c8d5c90f7e175c66d41cb8bf6069430185312df6336c0e5858d102e1e443e34de1834a62b4a134ddd89ba5c6a6edc0c128f9372e46788c32f0d36fe072851702c25414a014cd98bf214c4bfa80c12a4e22b466c4dbd82ce55426ddc5f7286536e62fd80c1034a55842e44db582ca1a326d9c019003e03e46ca4daf83ba03f26d6d5dd1b4b4d14c2c408b8b6213fc28b808a99bf0304c554cd98f12150a66bc1a52601335600897eb2e6d2eae012801302a25cda588d391209e013ca5e4b03865e61ba231c46308d52bfe0b7809087a71c2c1e94863972a060a1e1c863078528560b29040942721ac9634a0f808253c24d5d3c5291526a6060976093031a24389946892ff1cb40a84907803600940be96f48be31c7c4834571adfe500a24dc5b10ae112663a391b52a7e1e7218cc319093210a44bf449989320c64588849b0be25d8c3a3869d06ba22dcc1e97bb0eda36942788889111603fc439880b1302335c60b8cd925a233524c0c9811892370c62549818bfa4b2c0d294550389126618c8b110e8e126c34e849f093217c4bb1897f0852170c3a3869d12221b9cbdd85e10bce1dd49788b61074a066c0ca84f926ca2eac981876503ea0ef4507497f86322c4424d85f12ec61d1c34e81eb2f7a4bc22f8c31916221d1c6a8849b863217c4214849b162212644888aff116e0d8c3a389a9091626acc1e8b0912fe2c0c5098a151b5925fe4c0897f1b592c0e0b284f11112223407f88012596355c66f49ab8e8e53d424f874729ea244457f88b706c6170c6708383247608a46da8dbb094e06ac278888b1606202ca3a49a992222bfc45b83630b8633843a389a9189226ac1148dad29ea127c6258475070648ea6d6c5c30e8e51cc2f095112f761b8c36f94050ed61a64be14a17898a2e9a2f8c49906322c4424d842d0942244457f88b706c61d1c1c185f129de52ac50b81e9307a4a022f8c42d0706170c6708747122217c497881e90336) (ReplayFast.packedGroup 6 0x3b626e5c7a716c5367638f8cbc9b2b1e9c77b44e789c25d7c273445b8d560c74b2493210521116622d8458989b43ec91382d525692eaeb7990e696bf142ca0e98a6961f1c5cbc34b078a4e141a4bdc0a300d225ea555c1933182538a551c5ab22312a7e01a8d9c953300ccaff4a8d8062619a044c03101112a2e0159656951316ecabb4a7d8bf25c2a539c0ab27b1022e2f9808a94df16e4a834a6b807a2c1a532c5b528ed29862de939e94bf1d4c9014a5d858e4942353c2c30d4d25de15b897685130d2c1444a5b87725a4252cc5b52fdd0cee329833a94ab010c8cd4a4f84da5a52526c3453069292e02193a294530bb4b664a2185ea57da058c0b12ef51afe05886be94370d9c1b088b694170cfc99e862f2621282600d920e940f1de4be142379b2a08da4ffc6012ea127f6266970293df17e4bff49ed8be6534a353c6a72629277e3aa93ea93bb17fcbb349d1896e59e24e2c19b050526e69dc947480db09140369344935f0694ae549a997ae04bc63d474f8ef61d3a4d0d339133f0c0c18c499d807e4e9a4c9c4ed26b1262e1a6962292ef0c2c04f966c92e70b1c18c496185920c624afc6b52735256e31398fe92ab087c10e8627001a0aaa4a9c7192e8518ce1a3962e89f30decbdc4117860a08fc587402181d612cc0e7401b89f2045c00d80210f5618ca483c367135118ce4ad8cd914e506362d985570c02145c6e540218c66270200dc18d120e006c4aa8779275d006e08b890712a6008400d44fb8b5653d2010c15d0f56263c4e0940914fa17fca9f87791415006e48381b30042006c4aa84d70ef250ac07d92e109f60d1cc51846b078e12824aac1170c66282a4a9c907022e1d640b6818d12a61714a47974892a7241c0c6894f89ae4eda0c6c117031a1eac52c49498e7a059446743e78af20f9c2bd4947a67224421e9d7992b760f4c2bd490793d618ce3d58117822e063431989e7133e13e448389fd0f4e27aa483c9ef13da145c2e187470d3a293c4ef842b134a251c4ee899306ca6132319c4f90c66256c5398cd9138118ce4cf818d09f218cc4f896c702ba1e9c483898b14d65d8c2108a5b1442281c28b85b901d60204a4349078f4e267c31984f92d8e4ec44d08a8d1b7e25ca319c99f022e063427c86331486292c4838a550e8e60f4c1f95432a661b4450d815d16be26d2483ca4d1496254c25b80e52a6e230440f89b50c7306940e74633831a18cc4dc81a5259617f424588171016071454489548c6718cc4cf8a3f09f22a8c2fe848b0f4e2a7ca9389728b9b121c2e646338c6613e44d785fd0916253ca938a288c67006c31982450042045c08084af133e170c0c684f90c7203ac4a484e1055a449c8978229063a281c8a3842b0dda1d1c483494989f212bc0b3894912862724bc489c4929313e40758021022e006c08084af02ce13dc0d292cb102e03fc40588890bfa122c3d381c328760494b5c894909d25af48a24949933e170c27c8747307e293c368842b129255fc504495d89921d0496992c0927b00248e4411794de267c0c68013004a170ca82897703d225fc0a981170f4e24f42e19505031a13e400980210036034c52f895d3176527c5308a8901f6288409780e720fd257627b8a9f2d7a258484d493d934262ec4c5411792fe254c08b893d1286257c0b293d512b925de537899f0f4e0634009802101a625dc5358a5d13fe27444c549778b861e9c306950509f22994c5d899d12ed2a264dc80c114b925de2ff8a5f12ed29be4cf84f70026008400d80d312b629cc53789c101822a240f4898f12fe023c03e96bf20112a264ad8a73018213dc5d696bf21592a061b3984e94cb05b4010801b14c9264e072899294cb37b407d96d48c7b03acc5844fb852e13543bc84fb0c7a157c01285ef2b762a2251fc7470d3925860968961147d27ee0b081a52a89267e4fd818d14ca2a044b5899f13aa004c010801b1532034c545808f018201f47fe860903d654fc3bc87a7155527ee4b58bab13f613e454089d5153217ec2459526975706345328021003607a45a98ded01f52a261d3846a947b14c479449d18026006c04784f7004a00845d68153147a27144e8894309fe01f48164a3d947a2c6c9ee8a88947b13dc0979155211a13fc060895c945709e4b9e499381ce277a0c6c993031a13e45158a3d0f56275251ec1ab08e6180400980210036034c3d58a9912d614c42fd80c128ea549c404877113f628f43f981e9011e267c03e8f02954f14c4543c5fb2f192a1629885fb2f62031ca7d4a2b932606343d58a8a944f1b04a7d4a0b8f4a2a124c9c99312b5265eb5c8525209d140606f80e10a025f024c9c18d09f2270423f89c114e60304009802101a62a0427b801b14de55bc53e91fb2d72413c5d5898f011e0f9403e9004930f13749d7817931110446073811092f70d3407d4409a3b610248e8496189ee04940978961154d172618c96cf2bd506360c684f90b92256c009802112f627ac0b681e9138261140d5877308fe28f4539497bad8e2924072986b103622f440b81ad0ee229cc29885f9145517260c685c90b8627ac4c7950512fe27045248a7d02ca04bc9e294988b93063427c85c90c0206b4298898f12f6205c626948d06b22a142518a270e8e025a4bdc7712dd225fc53e45d382c25d722e4ca73031b170c4bd818d0ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x451474e41578ac601047c3855d2fca3cb47d985610ac60ea47d880851f6a10e47ad81bb076231ba042c5610ac60ea47d88fb302823ebc0208f87010a0fac0ab8f2d059610147cc8207008601347878f5b049e06ec1d88c47041a30ca103cf2d02823ebc0208f8730ea36a413b8fb91e1e042401587b682af352478780411f0e55e47dd804907d605047d78da9080a3ee47cc825b0c8a451402b86732c5252da042c5610ac60ea47d88fb300823e1c2ae80851e5a01244bd83b10766081c7ad81571f7d25ee0428f2d1a923c3c0208f8700923ecc0a08faf1b523ee412d897b1ad136a613c987092f73c3c0a08faf00823e1cabc8fbb059a3ee48a28da9041e612c4bd4d4980823e1cabc8fbb1f6601047c38a4b12f502160a080411f0e02d40428f0f008609dcc3a4085816a15842b183a91f623ecc0a080411f0e02147cc8d4904be3dc402698151ca93dc60208f8704be05047d78fb3059602d47ad81bb188e30ccc0a825b001659fc7dc4dcf8aba158cbf24d4980823e1c12f8206810b00ac0a08faf02123ecc2b0856307523ec40208f870aba02141d883b3040e3d6c7df804d02af055c2159546810b05047d7824f00823e1c2ae8d490a223ee433981411f5e093c02b8fb70a4e02143e48f712662373a6b4cfb900823e1c9968fb70a4e35926a4c0411f0e157432f906504f23524b9e8fb71ad24b4c7df506580823e1c41ac55d0a211ede0a08faf049e015c0208f870aba52dc41a87d1010a149c175c5111f6d05060208f8704e201047c3814105d617a42f385610ac61edc1e483a91f7b0e9c76ec3fd08cd1ede0208f8702820bbc7dd82eb1f661edc1ee897b8f163efa3dbc0411f0e05041758fb31f62081c2f385e908d20bbc7dd82ed1e5a4cb47db853b1c86392c2398c74840f01047c383b107663d6cb9d8fbe828301047c38141266601041388f86828301047c38fbf028209c40208e551f0d05060208f870bd2179c2ae8f5b04e24c347db856b02823ee432f969f04ea1edc79683c91f6611a40dd8c9308fa314a0a0cf5b00823e1c138930d1f6e15ac0a08f0f005a15742938ddf040e05fc4bd8f2d0092288410e8fbb075a0f2408d8fb092f715746ef8edd018e32a2103c1411e1e15748ca414180823e1c021827330ba3efc10390652a1e19941ea8140840f01047c3804304e661747df82eb05de05067d9878b1f7501060a080411eb505067b8897b033649544bd819b26423d040a08fbf00723ef47dc820703fa3ebc9078257007e451c4109331268a3e6413596a2a68b19ccafa532182823efc4bd820703fa3dc40cd9321241e00fca7b532192f6066c92ac27d0129483e17c908d05f9271602296b08283081c15780391f7a3ee432583c1041220ac46c81411f6e27147cc8fbd1f7219cc126938e938b25ec022826b00c625840464141840e0abc01c8fbd1f72192c1e082091052227441387f910424cc44bd81fd0ac215742b1856b26a22c6c0a0824704fa09ac7d78f990ce657d47a089c529ee00fc79680c1027e001c08c94b71f620fac1d383c705f127164bd826b04fa3ef40fe89c51ee105062ae8b1b012a458c0bf814101825674796512f87b23522020c97b008244ba7dec97b0502258404a497b92f63ebc3808fb912f63ebc90786f91f79483e787802f0c9609648a3882b11b219c4907497b9e1e0d744bd92551f721bd4787835d12f649547dc8fbd2642041c9a28f4092f73c3c0178255228e20a43e8835d040e07f49018f4112f60bf49ac86f1268925ee7878255005e451c41487d124063d044bd8fb90dea4d167dc8f0f268a3ef24bdc255005e451c41487d124063d0441588d90c9625ea9acc207055e07f479682fd0de256a47de5255840e07f48a2925505f925ee34886730ce23e644bd8fbca68b00bc12a9147104621344109331040e0abc98a89931f323ed41a48a4ea64300bc12a9147104621344109331040e0abc98a8f9904da19f41ba8305062e4cf47a0531586265f5292ac55d0a4e5e0c7db520f8ac21574348868f271e149c3ac8fbf1f6e199c3985147840e0abc95d82010caa192c1d68fbf1a923ee232cc6770cb145162ae920e9bcb15ac29d8de4969b15742b183d71699449e202965a840f081c89387850dfe3eea546c5271519449e89386ff040d42361ec908ca24f3efc18c912727a63eca6a4c5610aba35224b0c19b1ee1081e7d79147040e3efc1ec908d12c23eea103cfaf06320b1c1648f2d1f76081c1238257049209547dc8f991e1e07dc33e96712cba451432c840506ad081e92a8206a5a715ac7ad5255875a0f048aa8f5a840f495432a9147040e208442a84a1078e0f5c7d88f5b321e296a8a3cfb3058a0c626e7d5f5045a451c7a046598ac2157c32c8dcea4ab157401e80351f6e5acc796525185f20c62907c5272a323eda901c055020e02128cdc2fd0631455602396fca28f077418284e0a25f44bc7b85145807e157c2b180a32f6944be2ae85630326054a893c2d305723eea88cc3431b5d439e15990f8a187430c87390cf0582438a873c2d70586496a861d0eb24c20afc94350b7a16e0b1c16782b5241142de85b90c30562436a85bc2b7059242da856c2c7059e3e4a84dc7fb2e7615e2816d02d1d9d4236330984aa0ff0864180507b8b625052816c7ab1ded39b63d587a71cd9402676b8f298f4a) (ReplayFast.packedGroup 6 0x239c33792ee888b0bcc21f83d504be3f3c1448fda80b303bc179843f088a111c21b82b5013a02d41d68f8b1eae3e341ec84051f2e1c1402c84e309ea0c341858f95038e3cf227aca4f1f221e3c0fb828506ba15842af80f11f2a1a0418c81bda6ce0bf2078c6ab011219c442188870db501667c68405023200cc7808227056a02742aa830506960d247ca8f3d0d560224082883d1082210c42c87dd0fca221c1c89369037a0c2427281c901da03c402980590a8e4c9c4508f9110e219c4c2b86da8613179cbb940ef85e610fc21b82b5013a179c2d284f51f0a3e2c7ab8f8d060e0f6408c8f970c4203bc7ca808910821f947b6830907e71e6c27240ef8e0a04640198307087e3e347808445088e10dc15a809d075a15543e7883d108221643ee87e507220fcc7b6830909c20d3c79e810500b603bc9b480cd01da06f4bad81cc861307240ee83091e791f3e18382b5013a59b4b0a8f930c3e185c3e788ef0fbe1bbc7c847df84a24e3a3e7c033013a07c43d8805b1eda3cf43dcc34f2725188618382b5013a0eb41f598930f7220cc41f966d011258547c98f950c2e1bbc115861d84a23e4227ac2f3087e10dc15a809d075a0f541ee8f5f1f3e3f7408c830709ea0facc4987b9106620fcb3680892c2a3f647ed86170dde08ac1288fd489eb0f547cf83071f9e0ad404e828506ba13d43688089107a21043da87e5262a16647bc804304ee066cb9383551e8e043e270810500b6043a27acfcf03ea0a141ae80b50ac2157c7ed815704320bfc35786590c823f54337825127fa027427184e5069e07247a3810509e915ce10c83188613041402d80ec85e70ad404e830905e615cc1ea83dd1ebe3e7c7ee83070bcb296c9a5828c8ae73e147c58f57060e0f641468f97107a216452d42f3856a02741d681fd006a0f8c08c82f286130c2415a809d075a0bcc019811907c615cc7c5883d07b2216452d8f968ae70a34ab683051e7a14640448f948a331a04beb933c87c7469c85f829285e70ad404e83ad1ebe3d5c1ec80351ed61954104882110720bcc0448f6886130c241ea8f5e86130ad404e81f1006604641f1885d0f7220fc149828d0c3e0c1418487bb00a615cc1ea84051f9d0f8e08c8033070a0ad404e828503e202d41d68a5b0726216c310861d0e7e0a4c41e87b300a6179412f80dd016a0a141f5805307c605a40fb82b50bd2179c2af85630b4a59fc11e83490f4611ac28c95130f9e16643ef8d77167e0dbc75347cf82121f3c57947dfac32292c7f247cf8212096c57196ab1fbd16661ea8f148a33089c2aa855d042e24446e48dcd1b8a180c03c85b10a3201742cc45e583ee17a42f2855f0ac602cc013860f842e0c621f1c1f70bd217942af85630d02071c12180b327c90bce41c885505260a34ab6861d060e0e3c1c983eb02323cec0e38f5885e33e7c7d683e31f090bae2ae8f211bca3c1a0abc2b5063105060bf972681130c34b1f4085820a024402f8f3a808301047c38085011205041ea9524828301047c38089008602140a08faf0ac215742b18fb920ca3edc0ab8f2d14963efc5a683d504ee3d6cb97856b1f7614ec6c48e5d04a20ee47cc8fb107fe0e9a108c04304ee61920abc0411f0e02141ea80411f0e02240428277267d022604281411f5e01047c3855d1e1e0bc40bf860f1f72084412d815705e63cb47dd810905d614ec044460f80823e1c04283d51e1e05047d7855d0cbe44bc13c8da91f7e4cfc9e6932d2e7a002c79682f31f6e3d6c7dd853b0ad6362472e824f07723e647d883ff264d0bc60208f87010a0f5478781411f5e1574178865f225e09e46d48fbf267e4f34996973d00523cb415782f31f6e3d6c0848fbb0a7615acc7d93511cba227c09687df019d0bc60208f87010a3c3c0a08faf1f72096c0ab8f2d04220abc1798fbb0c8a41947db8527307614ec44e88fd11e6183c34842119f72055c0208f87010a0f54787949b1f6e149c178908d2e263efc1088f5a85e33edc79681411f5e3eec167968684233c3c0208f87010a0f54a4d8fb70a4e05047d7825b0aba15ac9ff8d851bbe225412f93311d863e641af88e482af05047d78f0f04b601047c3808507aa01241789145267e455411298e72936097c7ad86431f7e3edc7cc93ff0ce65fec348408580823e1c04283db02ae02147d980411f0e17a42f3855d1eb60844244847507920f742348fbf0f163eec17a96b31b9215ac7db42119eb6055c0428fb302823ebc0208f870bd2179c2ae8211041622dc166847d1f765acc7db83c907ba11a47df87b78ad63a8a108cfb300823e1c108815687674d0442d421194421e247dd420784160c620abc1411f5e3ecc79682cb010a01047c381570016085c0218211122222dc787825b049e13ac7dc8f991f6a1014b3f41578aba158c0ab81531f663cb47ad81bb0bd202140208f870bce15741e483dd08d23efc175856b192611d464f415782823ebc7d98f2d059602141d680411f0e17a42f385a70b3605fc0ab8f5b006606ec1e483dd08363ec42348fbf023204e438287f50ff221543ed87cf07264da421c8f411f6a258478781a102120774c2f84e1000a0d24041824f1f31055e0208f8707b602162b185610bce17a40428fbd08d102167d981411f5e15842b183a91f6202147da84eb0872055c6a48f0f00823e1c0248da91f72)) (q (ReplayFast.packedGroup 6 0x3e2a118d7a9041219547f9410f806a00cc7ab40598c96191c7cb4007800e043c15a828506ba02d43788058821f0a1415a83d506ba02d4378919a800f08c41ea8231021e001c15a809d051a3f2c7ae8fc31f36022401981bb107a21043da87dd262a4da47888f751e860e3602f8210851b0f24118c10f000e0ad4142835d016a0eb411883c724a108c615a809d1f963e6c7c4808904925a6a087c28d021e001c15a809d075a00cc11883c9079a0f1c7ed8f8b1fba022432a967485270f441e78fdc84630ad404e8fcb1f86022441e9309038f0eb41ea83d91f1208c47e6410f800e0ad404e810f09d60a3401981bb05263f2c7e28f75011221043ee985f26d204247a181c71e210a4e0dd803309d611b411382b5050a0d7405a83ad071a3f8c1498f81081e10dc1e483cd05f23e547fc8c490caa0fd441288711ea24f0c0ee97db182d0e360dd803309d611b415a809d050a0d7405a83ad061a022441e884126121f74c2f936906de58841e48f8d05f23cf41a48c44851b001c15a809d075a3d747b4808907920f3441e8f571ed64c24b4042318caa0822087c007056a0274146867d021e3d747b48f65061a022441c884b06e6095c1e48f56821f0ad404e83ad0066246c0dd810f086e0a4c18680890462210441c8fc50fba212c9b483731e86091c1a6c40505e70d24b3242938ac2158c1a6410f837600cc23682b5013a0a141d685e90bce125408792e9110221fc4428469072a0c14186830b261220e43ee8f510526617cb3286110212082479182611f290a362f4846d000e0a141d685e7051a0bcc21b8469072a4ba4182830d061609140348f5085e70eb448d85610ac60bcc186834d9f965c7c7f142f383760eb448d803308da0ad404e828506ba02d41188fcb1f8a022442087dd30be4da40848f431e220d24622844705f10a3623680071eba0a141ae80b50792625a118c5610ac60ffc1d5405985fe0c62003c059087a17a423685e7050a0e14234810f05e63cec08282b5013a001c7ac8231051a20e442584ef06ed0bce02c843d0bd211b42f38285070a11a408782b5013a001c7ac8231051a3d5441c884b00d20bcc2758f61080a1f7a179c2b5050a0d7405a837702123c1c108988c85170d3428c4231860a0c341858f690a323cea087c46d056a0274142835d016a0eb40dd8c4b05f2082c61a810f06ca0d8cc2f8157acce1252087c2b5013a0a34974884106de593a003c5e70bd20a141c2805908da11a405a843d056a02741ae83ad060e0a3442087dd000e06ec974985f18960dbc17c820b1869001e1d682b500b210f404e8307051a20f442c87b5000e0fb41f588410fca089c2f385e9050a0e14236846906ba3d840ab8f69262a3c1c7aa819b26263cec1aa810e82af0eb402c843d060e0ad404e828d107a21643da800707d602d40ab8109020a3c1c79d8f55038f066c9894007871a0e3c00386190461055e21e8307051a21043f285e70bd20a141c2846d08d20d742b0855f02ae3cec02d80ed03921394270831909de0be410c8a57280d055e2f385e9050a0e142368469087a0d3c58b4059856a02741d682f3086e10fc02c803502ae3d7c7b083d91ed61954104882110564cc441c87e111b202247b481c71eb20924183883b26ea585479d8617069e08ac11683eb00ae1f3a0e3c09d05120d2c340840504d6146412284e11e0e3cec02981c902120c2c076415780b200d415a809d03e20eb408c8157011220f4420930910b20804104824704ae092430986150caa0e443dd83eb00a60a2c1ec81c685173e7cb3f8fd4838f3fcc9938fac82af046402c82f3087e10dc15a83ad0bce16940e381571fb63f8c7d583d904923fe4b10883b10423d4442a989307d63e040ee83f282af10fc21b828b075a11140fe828506ba02d430f82f902ad187e15a83ad2c42208441c933107b2187c7d68fe51f063d4c183961503ba0d3c30b84e107d608aa30fc035056a02741d69621105623644108855107204640f8989307d61ee418393752c2a187c30b87af00ae1fe47a48f7b1fc23c6c0cd938f1fbe0a0432c80112e4d1fe63e7834f1e9e3c143fc938f1e991fe62ae82812c2219647a5856b14191f3e27087cf03ba3d3c782938f1e9a0a0450186588f9f177c2cd860c8f733e8c79f87b91edd111608c8035056a095c1248fa71f3e3e8c79f912f069e3eb432a820910422154c4983eb08890a2e01a82b5075a0a2c12b82491f4e3e7c8978fad0caa0824410883912ee1bbc7d4428b820a0c2c15a83ad1065071e08c8059006a0bcc21f82b5013a0eb40fb87cf1fc63f3c1ec8fe50caa0824410882310722154426989307d6071c185897705223f8432c828b1fbd1f3e08c8059006a0bcc15a83ad0ff2227cb10883f10520d2c04e81f10aba101428c87cf0016014c3dd84f30a1a3d2a44fc247051120fe082830b056a20ce9ce96208ff3046401a8437056a02740f883ad1fb610141ec8ff90caa08244108823107221347c087df1ea20c2c148861f0f5e014c9938ff10517095c08282b505160dd23efc34927251f3e340834b048918862b0855f1ba1111e130965c838f3d240e38fe2888b4e4c7b740ef8cea08aa02cc2b5013a03bc02c84450d56022441e8841013a07c41d6855d07aa0f7412f8f5f1fba00cc08c844709eb14447e844478e0a216427986530f76) (q (ReplayFast.packedGroup 6 0x79c7b0930d0cca3d9c1c782cf1b8e33742618de88457091c0fc85610abe15740878f57058e095c12a8f651e0e467433e96111e763d8c04d81050cae082441487dd019a0e3c0b4c6b528b5055e003804102ae0a247ab8169048e092412a8f591e0e1a041a0965c82d3001c0208157021e0a247ab82c702d23cec0fc835d016a0eb42b0855f0402208c42683ed1eb21a041e783f5092e4d9c1814169875a055c1448f57058e001c020961b0c66125c7af8437021e0a2c7ac82490402209c4418821266207e41ae80b5060619647b28673068e15741b884eb061e125470d8d5b11ca08b41158427084a05a470e94bb177d0dc61d6815705123d5c08782c705163d64124820110562364003804103f20d74b0d80b50c66125c18186591eca192c33985610aba3d8427a84570c4a0fa434787590e610a260ab800700820a24b0d8633068e125c14583710a3213b47e78daf1ef114660fc835d2c3602d43198497060619647cf8611068e14647bc961b0c66125c1a3855d0c263f3c1878e1b1ab604bc2128bbe8c270d1c6d745199f3e184462f8c37061e10947e793131ef10dc6003804103f2055c144961b0c66125c1ae80b506060a2c32c8437055e0d1c08781bb06e21464275830f18bd146627784f50c4a055c003804103f20d74b0d80b50c66125c1818659021e0abc21b828b06e218441d6849511024c24b108f8d08ae0fa438985188c23092430e4519855e0eb42b0855d186e588421387311f2d13d6003804103f20d74b0d8157016a18cc24b83030ac2157c9b34371875a0dc47c28201104e220c277849486e3091c4c586108513055c0038041051211b416581bb06e213d412385191e7a3cfc12a868106825974782451982ae043c003804106ba02d41d6809b020a4da43ec93090a320c0c1e78f85153e3ea228cc24703f2196428c86210d0218467c282571f4d14661d683e904623e141ff95f289eb0dc4165846d02ae043c00380410d7607e41ae80b5075a15842af84f526d21f643ed9309110658847c28681079e0fd43208303086e198424a83e909d6036c7c644f588da1aec0fc835d075a15842af8f3d1e7e080434083cf07ea209c3208303086e220c330849507d213ac06d8f4886e3001c0208157021e0b2c0fc8371075a09241008823109a0fb41ae846d016a157427a83030ac213bc3c38c371ea6109c366873089eb0b2c18c437185960d7405a8f3d26d21f643da83711f2209449a2437188da19644cf428982ae043c00380410aba0a24157837103de13d479e8f8b078e3e2404d810500b60b9c08c8f930a32093c1288f0b1f2258447c784f30a764fca28cc311020a026c992805b03de4cc43d7861b2be913d615783ad04920804411884d07da3d1c17383d91e9e1e147a943ed820a0c441ba437185120abc0ab810f000e01041ae80b507da0b9c24b86bb078e0f641fa8f851f5a3e6c79f8fa90136041433c88211052208c3f088550fba213452d80cd0a763e9427a800d008a0ab47868305068a095402a83711f4612a407644f58aba14321fac68106824b6400a963504810fb615786bb03f20eb42b0855f1f163e7c18186810682196432086211faa08c433183e91fba20a47e883ff113a4ffc11f826b1e290a260ab800700820a241e789731f090f3e34083412aa623d400a979a8513055c0878007008207e42ae82890492093c1288f8b1f223c2c1ec86592c223e5c85683cf1f250a2635d81f905120fb44b98f8a87db15842af855d07b225cc7cb8f910cee196432090ad1f2619741e7cde51f1d0a261d6867305120f1c1ec83cf1e7a3d0c7a982c7040204644108855116e296cc498437094a578c1a28f48879f016433995f5105e208c42b8a5d1f123e5c08c8a5b0c2210dc7c683452bc50a267c58f47058e08049bf95f482af001c02086bb03f214641e483dd07aa055c1a28289079e3f0c7ee8f5f1faa3e7c0f981190066094433983ed1e8e026c188805b2bea20bc42b87b114b6281421b820b2bc50fb60fc86bb0a323f542af855d0ac602acb0d8633042e10dc0138a5b00be21742cc889d27fe13d21e7c157000e010416583ed07ea0f3c88c8f54879f07e435d8519079d0fd6165834507ba0f240fc86bb0a3206ec1fa861306320b8c105861504a218663c58fee8c2b30c4188878b1e9d184e7a98ff306220944622820b18610fd61d6961b0c660b8c21b83f50f123fda1fac3f50f163f221fac55d0232296c42e87bd153215ac3c585111fd10fb60ab8289000e01041a283dd07923eb47ac83f507da586a1fac1bb05960fd421b86128513097c144461380663eb47cd8f3f14b64da43ee885c87eb1854af18fad07db0b8c3c58fa882af0f541ee83c9000e01040fc86bb0a320eb42f485e70b4a169c23286330c2a105c30982cb07da3e8c7ac8f9b1e7e13ac01981bb0872055c9b443ed8596179c2f4846507ea0fb41e743f59e923f7c1fa82512f024d121f6c1bb0c323d0c21c83ed18f9186618784eb037600cc16593690fb61f744418851092a0dc421c82511f8d184e7e18fdd1ebe3f547e78f470c263e7a30ac6bb03f215842af86810682190410c95e28c270464308c3ed04a24d1498d98928a3315842af8677088b197c32043cf9e760f3c7b243f59f9e3d849b68f4887e706ec24a43cf820a4e321c7cf670a763d8a146c2c70596) (ReplayFast.packedGroup 6 0x15ac58d4141abf21662022c0450412050416583d51f3d0506104855d0a2201141188fa9041207f47ac803302ae3eac12383ad1f4a193c29d81c711f623f444c87f70fba4d441788fad03760f449b480cf18a23e6c79f8109042e04e40a08f0c84630824003804104570b8c18c4209808a3d6401981571f560eb42ae8f85058e095c12a8fa71e1a58447d28657041220ac47f81c70df63ea20e3c6a50a761b22022c24702ae001c020822b05120114118867d02d2071c12a82a305be59c2175c3ad1fd20f1c1ec86571f9252fc7fb42df88360252151cf2107b21e1479241c78cfa05a48568247233a00cc1d6855d1f2a3cf40828317054623f4414885110ba3e4c352837705be3e3cb0883c707b2071c7cb811914b6624c21b84a507d60f3c19e891285bf0b7c32786c882d307e42b0855f02d10a8e082809b006607e42b0855f0fba22741518f8f05be4d440668f97215a198435a864085bf14ec37d8f928547157411cc65d0a1508c602282890456091c0ab800700820eb41758231055e0b1c8568a0b1f220f1c1ec8f891f2e016408c87050472624c42e885f113a1f0416f8f8f0cc60a8a11cc7051e7a3c047ca8063048e17a42f385a50b4e0facb2d8243067a18943d18f8d03ce08e452d885d10be22743e082a31f1e0b7e19d856b0d161c82151c55d2c1d08e61f783f10aaa157425d8441088612f46a08d3d0ace15a42a3854911a108c614482eb00c601141158033048e001c02081f90bd215842af85a704625974121833f067a0fac0f382390c82190c151841b03d63db2151c3ad04ae082441083c707b221547e396731fe508e614482eb048e08c4b2e8045000e0104151829b093d08c614482eb008a08ac019824702ae001c020855d05be08c47ca83d91f2e0dc411c8405083a3e3418a8c670e2e31a21b8c5e90bce16942d398872cb63cf4182833d020a4da43d18f8d03ce1f741fa8851052e53cc1bb42318066091c1d68257078e0f647e382311fe60464410882910aa1f74c49936907d6621c7a642df85120bac022822b0066091c0ab800700820eb42f485e70b4a169c16f82571efa0f1c1ec819b1f8e08c47f981190e0a2084413865510aa243452d9893086e0facc43965b08660cf43ac87a31fbe079c39094f3097a04bc5fe42df8c5e0bac1238f6d03360dc411c840505be02ac505849705590b7e2f485a705bd0dc60cd85e90b4e621cb2d833d05bf079c0f54045851208ac0ab800700820eb414682df0c4a19f41d981bb05d600cc12385e70b4a0dc4c43965b060a0cf43d180451e7a3e34082936909d64cea022c5a7048e621c2f4965b067a079c2b0856304ae3d347ef936907ea1f64b289309008a082432b8fe687673e2c12b8fd486e30fac1d983ff080a3e241b88f8c87670fac12b83ff080a3f1c7ef8371887213ac1d942eb85d6095c12a8f1e85d73c2c12d8f9085bf0a24115824702ae0b7cb2e823f06e206ec1758405079d0bae275844705d63e52223c2551e460bae18a8c5e85bf0a2414685e9016a08ac1238157000e01041ae85e70b4a169c19f833d0f46079c16f824300c60f3c17583f503760dc61b88f8a85d715842b1829705d651aa1facc4918ae132460b43cf9f1a095478d42df800e010419e81570b4a179c3d182890456509405a835d05d6107416f82cb03761ea21b8c2551e290bae0fc85610abe0a6ca0c830285bf15842ae8f8b04ae4bec7ea42898456091c003804103f21574144830f06e20b7c22383cf0532623c986866907aa3f647ee8fd1059e379216fc371000e0104144830f048e0f741fa8f151e423c9416f82cf261a0bac78e43f586e20f74003804105120c3c115824704b60f540198fd91fba3f541e4919d106a3f0c7a38fd103e6046404d805509e615ac3d7889511f10dc60038041051208ac123837107ba0b2c18781f90ae6623c1e783ed9e421e2c79243cf8abe158c021963886e3091c12d83dd03760b2c01987871fe60f248ce88351f9a3d4c7f681f30232026c02a936909e64e52187c1f90ac2157c35a86650c810a261158247000e01042ae867d0512096c1ee83d51fe63f5416581bb05160b8c9868c530ad63f9a145cfd50c323fca144c22b048e001c02082890b320b2c0dd83dd1e4a0a2c171878b1e410a2e2ae930d18a615ac78e42898c4a08ac1238157000e01040fc855f0ac6010c0318221004e0b7c17180ab05320a247fa8fd91e9e0c5c0dd8105158d0a2612380070082189402182210abe158c0fc8063004e02ac16f82891e8e0f743c58f528513091c00380410c4a010c110855f0ac607e4031802705320b7c33e822b02ae04141448ff11faa0c5c0dd8ac68513091c00380410c4a010c110855f0ac607e40318027053a0a6448982df01320abc337822b02ae19141f58033075a15741e483dd08360a247ed8fc31fba1a9418b81f302321c14c49885d10be1f744759369143e2614516947f14490a2608281bb30be1f643ea885911ae0a247e596731ff10a2635283170db61e9c62f422b848e001c02083ad04560a24312867d1eca096c78383dd07aa010c7b58f5f04420b8c1454289875a001c020822b02ae091c0fc85610abe0a24783825b1eca0f741ea865f1ed63d7c32086b505171e2c7b3428983f217a42f3855f0ac616942d38043088e018c013833f067a0a8414c988f0f46)))) (q (q (ReplayFast.packedGroup 6 0x1dd42f0837517b239c4a5e8e770b820ddc9cc8d53315246d21bbc7790bc21eacc08819525e10dd62578779095231f4c6885b91ce10dc63ba877905150cee996866922390c6e3b29569077a07d422243158d12094c126876b2052292c8c8430fa39e4704195910885e31784a0842eb833a06549cc42e78642112a151c31b06424932149c19d032a108c9cc428d8b8651ca145c42307490a2620b898b2e3509ee17c8239922a0c62118c2fb122e0c6210bc41f16b10806ab185892021071e2df87470bda178433f8d4a82d3097c1de4157864a0c7489b987724cd043e12c91f881df4914940824904a2093c90f92a32a4a41b205dc48b08ea31ba04cc5632f5901662699514808b0d0cc3740078ee206acbd5844a800b0cfcc374001800a01641ae80b50002267c00081570bce16943cd83ad008a0014087805901760804411884d104221540038041013213bc2768f5f1fb63f3c7bc80ef02d23d1a077c34325f2077421b845709d2446c7e14099875a0114002810f00b202ec1008823109a055c003804101323da44c983792cb23d840848f3b1e0e29cc7aa4099875a0114002810f00b202ec1008823109a209c4418157000e010404c84372cb20fcc7ed8f4713260de47e781091e2a29cc7bc4099875a001c020804500b2001408780bb0402208c42680ef0d6a4be415680992cb2001408783ad008a016405d820110521f74411884d02ae3d447a381bb30be0dcc08482171e0a09ac61b40ef860a0dca066c19b0129000602c8007008208c40008157008a02ec003804103f215842af855d019a09ec34d869f0d2a1cc432082390d464c2c29d87851fd9033600083ad008a001408780590176080441588d902ae3fd418c8497019a3fbc338938f07b23fda066c059075a0114002810f01760804411884d02ae3fd44c98fe1019a0dd408482811e4103362f385a50f360c1420c84e28003055c02c80bb075a0114002810f040220ac47f800700822444173849704f6179c2d2879b104621344109331105207e42ae81c71ece3fd44c98fe1000208e47f480cd06ea0c1427183eb05d5033606080cc80033fd448885e70b4a1e6c44e81f905120a6c27384e303920fac0778fa9233a3d3c04d8105062e0002077c31301dd0a262ae82891fee4d4411c8fe8851315842af855d0515071e2b0855f0aba19440e382890d921a8c3c28ff90517196cc0287308513157429d82391fd5071e328855d038e1e1411c83d91fd902ee02c8157000e01041ae80bb06320a241738702851300140ab85e70b4a1e6c7ab80451f1606ec27782891946109c3d28ca0851313bc61b42098c5e4cf20b4c105019f0c5c1ba40bb86ba001402c80bb1f26033c1ec87851f2d033e05a899e817700140ab8f5700b20114003804102d219f47c282311f1606ec05d8f95062630c42f385a50f36310c277879523da3e341a18f3c81771a540b44059800a42b437d80070082001485682c71eae0abc022805901763e3c7c8855d0b4a166c4af8f970ed6364205dc6b50411016616380051f22001c02090ad0d6a3d5c14682af021e01140ab83ad019e3e2420c83d91f2e016405d82098cc61b3a05dc11903e60abc7c7856b0176217452d843704125c5205dc89d0f7a02ec28442099f1e13cc7ca9733013202ac79e82091f0a58ec02d975684133e3c2ae8f910bd2179c2d285a704d60cf478587a31f1a079c29394f32fda34aa067c5610ac6114420c83aa800b0f54002804502ae001c02085e90bce15742d185a5019e0a2415782cb04124c347af8fd50cca0c3c7e882210d0e003402188e32e663c5419e852708ca36142b582928513001c0208045019e2444171800502ae09ee1ae8702819f0f5410580cf04120c6210bc313062e3cfa104c2cb059e3f62067c00502ae001c02085a30b4a0c3c12f8686810b3d9c7fb856b1fd100161ea86fb106a01142ae800504f65a3415780851fb23d7c7e8853b019e36240978f7903362e72042c00504f61bec41a8045010a0e3c0dd8217019b157461f84ff18710216b4682af04f6010c02280cf0376021457b40058df620d40228157000a0b2c0668f071e3a3c840dd853b019d033616586fb106a011408480cd071e06ec10442178f123fa2104c31904162b0a066c2cb0df620d40228157019e06ec7b48f67019a3d8c32781c6819b00ac08488f711fa23fc99887dd10a64c5406683751eb2026c18282630cfa4cf479d40cf9876082c62840059fb23c547af8fdb1fa20b3c084802b0c9e14ec0e388fb11fa22643e687dd11f203340678005025e020a022c0070082082410b822b008908c61738318808b085c02286fb0c21085e1048045049e09240ab835d016a157410b8f570c223e547858f932c223e3c327853b038e23ec44c93511f2e0f6418198131f15085e10b846d04120114128824f02ae001c02083c907ba0a2c1f6883500865a3411887871fed08c60f782311ed23d8c7ae8f6b0cea1a94279864f038e1c149a4423183f2157c2b1803303761e2c7fc8fed0626193c29d81c718c623f414c87dd004e4da402f8f52842f01140f7815707aa3d7c7ec8fdb07920f743528675106a3f0c7ee8fd10e0a19342b584f311aa227447c420985960b3c10490ad07aa3f62104c36b05960abc022824f0492091c2ae81411eae1844785828d07b23e5cb08855d1f1e) (q (ReplayFast.packedGroup 6 0x527c37886f925464a94940864508020914922440180b619cc18898a087eb08dc3bc849d002600940ce8157051310842f0828909ba0a32144c28903d508de3bc819d0eea0e9496d83fd0802005c8da87470b860f44a554157890a08dc0ca87790eea1e6421183a505161d1c3ac84850eee179c2f0878f033610ac5b0876526ca0cec0ab838f23f240f491392230cea094c02b81e909c20c1411698a1079f20dc44393a0871f0ed48c0916522fa406c338825300ae192cc508305064a13840ee910a82af4a5c8359293248219c412980572436192cc50830502ad0a2e2e387470eea1ddc2f3876b031e5b4418d42378eea1de40ca9179046e4a9c1dc828b252108de3a387750ef2179c211818f16c21d9c1d291b5252219fc1da921f03ea19a496a419d804a0e3c0ca8779004a1eac1c78237033a004c242849d0eea17840a291790e6a04dc95383f505e10e3e0ce87ab002612143bc849d0eea17841c783cf254e0fc439a438f8ef2067424e848500261eac21883ef071d0f3e3ba87770bc21c4c38f8785254a0f3c9c8904f0b7a5184bf584f7087f4fecad743cf82aa36745bf8c0e871f2c2439a92a70e3e367421f943c833b1eac009819d071e0f3c5848cbd1a7e10fe5d38c0e871f00940f48025032a00943bc87ab046e0e3c0ce87750bc2051469f83f596363be466c8952871f00943ba85e1071e1cd4175873516120f3e26e8430871f06743d584850ef212741c783cf086213745848d3e879f07241e783f3961205521e7d391230632f40968c0e871f1de4242819d0f5600943ba85e1046e17f41c78195028a2c6c77c95271de50e3e3ba85e105d60bc60f48d3e833b1eac01284850ef212742b2871f0e6a067411b8137032a460a11bcc9503d230ac56c8cb92eee32ca0cec56502aa460c09b959482d35264aad8448804b00940b485ed29fe1784a08843082d31eac3bc849d002600940b4819d090a0bc45c88bad02aa0e3a0cec7ab174e0674a4282f1175a303a0cec77905e22fba0b4c0250ef208dc01287ab18562eb465c8cab196628f465e410f821e4922012c5e125e1004e00981691759004e2f6801302d253fc01284850ef212742f08155079e06749788734879f0f3c1c78b8f09522fb21c7c12d22a50676242871f230604dc0998b6d09522d920b4c013033a10842518013071e00941f787750bc20fc4009838f02f2128c2f681e7033a1d4c3bc849d0e6a05a496d83f30dce61e21f9c4a32e3505a60b4841687e316f49cc43efae3605e42f681e70ea65b740aa419d804a004c25185e1086a0674144828c833b00940ce81ea87a319fc28f419da5b604840098753004a10d4251819d259d0f3e64984a918510a262f681790512079a1c7c02503d50dd6144987925b50a263a98288861f17b40bc81e70ea606762e194ab26565c6a012c013090a1de424e87750bc200940ca819d061e0dd40a2873523060e3c0f487ab1a7d0e3e09b81e906f31eac61543758846004a187c4230eea06542f0814503d250f20cec7790eea004c01281950bc212a42118145033a1c64c12419d89521de43ba8025032a121424e85e1028a1cd48c1819d026e08de3d58c94833b1de43d58eb8804b004c2428779093a1dd42f0802508461eac20f8d75033a479439a87332e0a196c0a2919123be065c12c9028833b1c4cc1285c1028a15e408f9188804b17b400994ff090a1de424e87750bc212a4012811f0846051439a943d23c905162e09398804b12a42f6801329fe05c43a984a3090a1de424e87750bce178420b841f084605c48e79109004a479439a862b0e665c1432d86610b824e640a581452322477c8f08b5906560c3c19f8341046e095cc0540258e2650f4ab385c1265a15e2009c4a3090a1de424e87750bda0e941ba819d16d2004c012843129620de2012c0130ef212742428775074a128c0ce8b6906ea00940f483798f563432012c43100271de424e84850eea0e94251819d16d2129c3a38013004a0de404b8c5a86f312140d583790e3e52f49808bdc86f31d1c04b8e06804b1784978874703d260f2009c4a30bc216fc1f68779093a12143ba83a5094606745b4837506f2004c0fc898913665fac0969175087e45a2009c5e10ef212742428775074a0dd40ce84a316d20de41e78025002613dc0a896c886f31ca425187750ef2178497881e9236a339c4f189e1280d06761ba84a30eea1de42f0819d071e0f4497891b507da1ca41bc81e919ce279c4f2940686f31784251819d071e0f441f68379095a0dd43bc897f07de2794a4f8a1c87df1ca425191b50eea4ff21f6cd530af257f427b865d31325fac24c43d186ea1de42f683d10f56346a1e8c4a306ee10c21c7c3750ef20e3c60f8d190e3e1de45718d171a2634542d8958c87671784306438f86f212b425185ed0bc20e3c0f0816d25e210c21c7c77903d20e3c707949f08610e3e0aa84850ef2127438f93c716da2ef409b9183293e1cd20cec5a10bda128c1c781e1033a170c218438f8ef2167c251809719cd0de63bc8c7d093a128c1ba8d0506f22f640968485071e055421884ed236a1be48b6438f871e1de45208a430eea0ecc1e7c72927fa46d21d9c7790f5639e21c7c77906f2290452184310eea1ddcc6695fc86f317b41bbc16d03d207821bac4af0ef212a463e81a51482290c6d084a3090a) (ReplayFast.packedGroup 6 0x11e424e9299046f1cd40a28117832a5042012c00718e21de4645847900262dbc4e089bd093a1dd43bb85e70bc21d1c2e38025186e0dc46179449084631fc1c39293022e1e840ce86250e6e08dc90d805130b908de1268257248249ec1998b58833b190447086692482093490d411798fe30dc3bc8c8b0f321b8c373811718bd055e0ca83bc804b001c009842b16dd004e0bf800700261de424e8157191611e43ba8025074a10b463f83870be2327c4de877713821dd434b92930eb21e3cafe8729159e4b54337819d20d601f464c419d848e09dc90d864b2b221eb2012c01302fe17842e1947302fe004c2108007186e26f40ab85ed09ba05e46ee8acf03ce01ec1ba9883193e16fc375801b0e8e1dd42f685e1280e4c740128d528027004c0abc00718e1004e0bf80070eea1de42f08ca1191616ec23c801307e20494218875302ae30840d698a50a4612fc04b8c5e802705fc0aa801302ef04cc64f415789ba1dd42f083ef07e10476a30870300b7197432d8578804b18942f385e12b7a005c08e953880271cd424e8d972305001e2f08025289600943bc8007017612743b685e10f56004c60d8cf51a0217f40d59411085633f467c8adf03363314300807f1e26055a009c779000e004c0ce805b004a02ec24e817718de2b2463b977718e905de3bc8775074a17f40bb92cb277a205c07f8125111208da146c35d277d08de0d286050bc250442e28875101617f43d587750eda179c00d823712a22cac5938b250e8e51242158c2f0a62066c0c78af106761f1c2788da511d23e7211bc5fd0eea1de43b685e12b9651d418c8a331bfa397c721837d16665124215833a82ef2c8471d8cd91c71055e67e937319f5016e3bc80070026016c1828025017612742f385e10f561714a0881e909c205dc0ab8c7882ef0c148da80fd22720c1421586f92e724a04188924482af340459590611cbd02e6926806d84524914a1d91a51112077443982e7224900963d5802480b7129c2568e32804b004c218802500261de400380bb093a17842e1805b28e601b459083671c7638e44a58e3680db178497885c30e8e0c143bb87790bce1e3c25680b902ae1e640ed81dd00da16b48a091250a2a0c4c1148445085a13c4898913f111209fc9f884432279055e2f085c325e21d1c2f391b5227207640ab40b98e8e0c142f680dd017246d40f38177046e530c9224237862236aa05cc3050ef21ddc2f3879903b601b415180b9249a48e42168317054e0e0491d40b985460c141928311251249cc2168381054d016e009800718da2dac0b28b6b18ee31cc3468ac8804b001c2f0802518f231642e180b8804b016c012419d99e65e2c67a405b8b86001c2f0805b177602e6a4f947280b7170c2f080130ef2001c05d9473293e37dc5898df51bfa37ec0d5816514ed009621880138ef2001c05d849d0bda1d4c009802509ba05e40f387ab00b62cac05c80971c0102e63bc8e450eee0c141b384a730ee49ac94082871b620e0421a405b8bda07a4a7f40258026001c01287ab18f1009602d802500261de400380bb0f56340405c88170c722cac0728e64817317f43ba85e11016351c09280b917aa47fc1f88e68817317f44058d47024a1db40d58875147228ec3ba85e1028a39a42ab97631c0211c472f8e650172396202dc0130ef2001c0ce40258ea61de400384a300b6025c012419d8f5639120abd32b0b59016e25984a719e9009667284a91bed004e0098423061e178414640138bc21374211828c800f1de424e8013004a06740ab85e10882001c14691b50bda079c3a385c3265652aa003c4410ef212740098025033a055c1fa842d048e08dc3a38759090a1dd43bb876d0bce1e3c3cc81eb09be07742e19533295601b416e95fd0e26016c8929241249a49240038317054648ec91c827d04e20ab48fc800d003a05441c740078ce23e847ce84e9088e17f43c68923125621ac40283cf0d1e23b446b86dd0db6151c3558007177a380ca229562879f192c32491f90ff6491a02dc515048e1d64242845100b6248c49693f1112213c41e791410802192c32492270ff64aaa1e7c67306260f3c24c89030dba1b6c354854c89330c4c33988f10f6a1a3c472822d0c9640540298211223d0f3e189963b079e1002228c48508a23f4c7eb92b1227a4a4c4968675064a58ec2238891106e17f427888870dba1b6c2a386ab24de001c15680a7162e041487b42dd8d2e5fac18d405b848e1d64242805b10f221d445e888b09e20b7422183130f1a17f42fc8c6280b7091c242805b11822244278849905bb450494b84010c8a0b7224cc673062613a43c685d10bfa1262274c6450d4a1a3cb4486da88a34ac489e92930cea0c94b1d8447106e17f4443878d0d4a1b6a02dc2470ce611448a0929700b60b7436086450d1e628420088ef05464a24411927304e224149138c4d2c3a43ea16ed2b50f1a17f422382a3062249cc16e928888a3110c3c685d10bfa1144192849998b64f5c62e4451a26e44fc222844798b60e1c62e4445863a0c4c89682dd2261110e33986450d4a1a3c47688ef2662235c46e963b0db61b6418e854d225a14c415382af0d9101b69d9806c88831de424e8013004a06740ab844103b607aa220c0130ef21274242819d236a00940ab83f5085a091c3ac81eb03b205dc89c869f0dc6))) (q (ReplayFast.packedGroup 6 0x1c46316974f087d168e2e281e902da0682056c06b0b4602b42f746c981761b22383c3a707791baea51903c8dbb0124c38430f89162daa0bbc30f02ee2dba36cc48f0d93390423f8c708d6f178c23446a98d521adc16282c721f91adeb02928a8d5348a490c82cb218d1a5e2e0819726b91a3602b86732b4119e692f90e9057e4a1233bc2b5059649ba315c62b06a50ac6158867705720b148d74677a31a0acc8c542b1a32246cc15891c08cbb0c6432cc9170cb2197415982cd2411197690a82c12401196648b891d05a64a6a15bc2b7063119465f58bed20f62fa2326c0a7055516a62ce85a88c8717cc83d462b80365aba310c6012eb116162c2862121fa0ad493a462185960acc86f42b7a1860adc31082b521cd188615b92710596436a15bc2cd059e0adc869461f862248e230ec0170016056230dc009237518666ff8c59025e2eea15dd0b705751856152986f015e077a309c137025a304215dc2bb0c260b546cd4613a1720af48674611aad21a822f8c00d2bb517460d694a11b8516663348dd28ad3010c10e45678a6227b22afc297063115563ba87070f4515269d9965c8a8f0074b01440988c2564c23342378812442411b843b236114662f1944a8a171d1c284c0070f3913de312862f2b5d13d65ce84ff17410e761ce871089db26e496044e992461e3224cd87924c90aee85b921524c20aec87544718182204445a94e728e9114607180e7184e039c07181ab08e61144a3a8d3088a311cc253836728d9111e223848308de3252223cc7908e63912222d8111a1a129468d4443834a5082220c5a50d6d10fe827943727210fd6241813728c60fbe973937087db16e4453880129bd0f461a3805f079f02ac07d438f810620b4b2443758c96096495d43718ed6109cc25433b9c5a388458e8e1d18d22f14c5c8e10863707e452696a4862b11fcb3e42a38e5e354a149c7750eee501cad7428ba0ee1e148394237a212473a0e3c1f703f20d4a0cec7750eee10fa0c7c8090b1662da0c2c0b50d820bf2012c12d1609004e25c82291749001e0c28293004a004c11b847f0356001c3b685e128960c540c7819d27c64b44690887b102251d20cec4231a0e0a8c73f418f800e08dc1498025030a0c542e385e125e2512c3a38779093a004c23f81ab0eea1ddc2f384a3084646d41d2819d2ca6341c5248b61032a063c18d81c71d023a0c6db880928c5067625191b50bc24bc4a2585c70e8e1dd43bb85e727c60e1c25c89e913d633ac375842b032a063c18d8cc90516067494943158bc2512c57293e308462cc20c2c293004a004c11b847f0356001c2f0944b084633dc5918e351b86205c40594751c95043e087904a804b001c0c280251c6a28bc5188bcd05261d1c009823708fe06ac2fe85e10b860c5472781010eea1784a3993fd1bb90c565178a310eea1ddc09793010e2657f434b8e4928aa358a144d1a5062a477a012c00705260094009823703561784978812d0676061423f85fd29260a2473e807d16610cee2e187470bce0e1496d8169002e048425185ad07a246d2012c2930bc2170c0c28747002608dc23f81ab000e1dd43bb85e7131e26345ed8371004a0cec32092db02424bccab481c707fa46d21b8cbf9297a2fca19dc007030a2f6c14985e105124bc20c2c2930ef21274009823708fe001c3ba85e107d60e940c2838727c60cec5c3837102aa2fe409b917486e317849788ab90b861d1c3ba802517ee0dc40ee84df226e039c5df4371931a263c8da9291280e12e45df433b8b860e1c23f81ab025a249c8ba8169101a0554251886507da1c4c9ef4185800e28bc5188bcd07d60a4c3a38013046e11fc0d587750eee170c0c28e4f26021c4cc6741858526001c5e68165164639347258013046e11fc0d59475101e22cc4068801101203042f085c30e8e00942fe87750eda1804c5e98810a6213f488e87f3024a160c0c2430f826e04b45fc42e7801a538216ed3b3082d0a4e3bc849d002608dc23f81ab0bfa001c3ba876d0bc20a4c16e82e716862d245a08b45157216dc3008531124e50c4b6b880885cf004c11b847f035617f4003830f05ce2fdca348ec0861f3afca348bf485cf18043bc849d002608dc23f81ab0bfa1db4a3a8531101227fc3f986d11eee07ac6ee843085bb17f47288bcd1c9a3924a0d86011c9e0fc40928a0f1c962c8c0e1853100fa202478987f2852711fc2fe85e128960a4c7258e4d1646549c67b42938bc25044a25847f03561dd41498d1f297a0bac692429388fe06ac2fe876d0c0a4f8c14982a316622d14bb18531163203f425f80eb1e8a1f1ca6442a388fe17f4060952731563a04bb18e1885271dd42f08ebf1cfe52f41498eca846f001c3bc80131c8212442fe85e11d3a3a8474f8b390182549c688944b17ce047e096807d28f9045e07394da820316fc012c05b0e521daa009c00718e2009465087190ef2322c23c801316de12743ba85e1022e0e9496d811f002e00740a287352ec65044a25810118be2b3c46f80e32285045e0038779093a004c5b78c71191600942e289c1137a1dd43bb85e70bc20a8c1c38c7f02e20b7411b95690c82196c32f8117077908de6388ca10e32322c23c849d046e4aca16ec00700262dbc6388779191617843ba802505460e1c63f8ca1083e30dc3458c98854731c465087191916) (q (ReplayFast.packedGroup 6 0x2f442c68bc88173004c036830f000e5444373850b094617dc2ab80b904621f042108b8517022e345c58b7d03561804298836309e21dc442b4231802601b405c830f000e544437186e70da2142c2b281550b861d1cc0388db0e2608c424e83cb0aca04dc30c8bd315022f421e5cf5f22a6076c0ee85ad2216147c005801500ca034c80d8103213108c62fb8ab3156a162455b40b9800e5444368874729ea2e0c5c48b8d11222e2a036c0130a16128c2b281550b8604bc5d8806d01721f042108407080a0ff4a39889f0bbe12748b282290e261d9452c930122fa23340d5886919ea331c12683c48453006c2e1874714120064a2440b980da004c00395110dce1b442e198070e262964a3788cd1026522c73a8e03165e2a04739406d8026142c2518bb1000e544436885c30e8e53d49d898070e26122c52c947128de4c0446185951a1217649f8854a8027006c2e1874700260724a3985df0bc2178ca8886df0dc6107445a88da8027170c3a383cb083a109c450848b11b6527c67080130e261cac39283d907ba1d9405c806d003e00444be89951312260c06980c104524332036c5c30e8e236ca4f8ce1003617dc2b2819d27fa552c25185e10eda4bc40ee809516be08c41b7904509e2222c40592eb0ca206aca3a8bdf00da2f02118c4f5172e2e7c073913a8173170c3a388db293e338400d8ab515622adc49d80b9155d004e1e5841d084e170c3a388a111b6527c670848b00360254009823112fa26644c889892fa6260c11480e700fe404a118d5fd0df6170c00d944931b25a641e383c90dbe08c2009cab515622adc49d8aaf03561dc400994489143006c2e18747303a53d436f86e328e625e4a0285df11410f2e20e88d10916109c2e1874711b6527c670812f07961c4c1ec83dd0eca0f7ca37930122ca457c8be81ab049a35b21e5c5c3025e006c2b295fd07961bec46a88d707aa127c00f801103f2034c38082fc91b75ef4a3948d78036170cafe83cb28921bec1e388d5a3061e148bf43cb87965124008802302a5234600d85c30e8e60743bc94f50dbe1b8ca3985df0bc622d645088a787b25a9ca0248a1a7621d1ca7a801b0b8657f4b6f8c2f0032008c0be8a08913f11cc2418cf48b1304dc2c440b9894e4ff40d58771045202e2009c38500252276abb94472875224609b98d4831f06940c74231ac0e08c20c7d463031e4c1a430c007275d0dee1bd83188b130e1c961886710c2162c2c48a12910b178c0ef487982c2069409785f7278a070a437c53101d654ac2ca94ec8b1b4b2cb60858c88df11bca3694288ba7008431088168b1b206c5e99123179d0c3e241830e8a47137c1fdd44b0bc60dda1acc3fb0a460d642e98e2d1a7e12cc0d28ef901d6122c2c783671635148e1ac85d30a460fec71687a71dfe135c9708ef90da22c6c54087b48a470d642e983fb1d7238b477c847303562c6c1b380e70f6a51d4a28944087f71eac1ac43f9894e12d475d43598ba63b5c70d88791a4a0d647948bf902c206942dd93b11da23a0c4fd80eb098a1cf440b881928a6148c96b880b11b621bc6bf812502ee01cc1fd83f91c9e089c1c287b50b1a2d1c45b458d892e0e04105828313020fa21acce1b1d462fe46928359034a18142fe87711da203ac3da881b117a207c29885dd0b1a1532441c4fb0c121102440c0e70ba921e680485d31c363b5c5fc8b1b10f23a0c0bc84dd0ea637749d785e70bda53fc0f3932b0c1616b243cced101ce3b0c2eac6010b76560428b87fd27e217544a445d38ba6220443c8c0f2ec63a5c0b295431d7211cc0d58ee7163629dc3da48818ba621e443dc7a71dfd21e63d585d397f23b5c80488792a863a8c5fc8d2503563b442fe87711636174c3da4879aec63a0c26f94391aa217b42d581e71d862c6c06e87b500fa5604060972890e3039c2a8485f82da630a243c487063121660ea85ee90af22844474807900e22aa429d5cf05f52146ae885a2908b1bc4807483f814656dc07c483b8016630241ac0c10bf614c4bfa8dee9067145c0758dbc905b350474c97f31c5d20a65d4954d1429209e0d597e8904b059c39e90b48ff3039428b952a833b0674b6d47e5837e514408947e1ab46544c0f247df835651e23edc4dd033a4eba3eac4271afd1f3e003951089f31b0427c47cd872a1de44b241cd82c212cc0e647b99a16558c67f44fb89f64fda220c77908811ed676587b51a661e9c3d58ef51de61ee43e0c4dd083a142a3dcc7a71dea1ed469987ab1de662ec756949f1c46129c58d8eed01ce0d9c2e18cb10ee211cc0d58a91151e3a3427888890f7221144398e5d08920e1421394491b1233841ec806d22511ed63da8eca888306cc26b94f508824b823dcc387094a222443984488f6b1eac77987a71dea1d1c3dc8c030b86072465894730f6a122c2fe85e11d1a60f4a5695112596397437380ff1c462224213943b1b111ee63dc87a71de91ee63d58ef31962069458d842b08523bb46c4850b01ca122c1b784a30b1d1ed63a987b5095212cc756869d1c451ed65d38e5d0f56107477947af83d2529ca2544f589ea2e6a3d4c349267916061f385808ecf1d9c3d4922305ae43023d4c2d305aa43da3b3d103245e0b44957441581621162209c413082a36921f3c7fb07cd1c86206840b1b491c6605885ee8b03014484d97110b01) (ReplayFast.packedGroup 6 0x63e0d984d31195057e09b89a8826b301cabe8e6080bb05949ea40138712004c02e8135088e001c2b2815f0ade069422494630ea65d94404879d0a3603fc251818e8adf1f34574418fae0236640c7451b826a004ca428e1088935b04009805d026a111cc088e3d031d057e09a856500260e2402e84470e6a12740af81e90e3e47921c4c01300ba04d422385f70aae39140d58b2b1cca188c72f4135826a120c0af894f0026550c9d883892d8215ba1c4c48315d2343469d8cef1a6a0cee256836701ce13c43f79440826b057c4a7805d0026340459581a52a864ec4c118e013042241c72f412b8a2e4fc4a65405d82be106c02e40a19d6a2864757405d8916004c2fb85571122017473c81ab0ee23a5459a85931d1d0176448833b00ba02840098db90f9902860098ae9167a06949658771102e18845ad405d802611143c785f70aae34d45aa8eaf0c0a069496593bd0ee2205c40d80ff025604d477785d10f8e202c43a888901ca028435687df038a112418c838900ba03f42708e2506ce50ec449913280bb03940b38a93152e0c14148883d10861ecc2c7851b110e0394084955100ba4e848b0433b82be004c42b815f02da07a4a2585e303be037429180131142030419d8e1106ce3ad443b8ea88677559419d95de914305b40f4944b0bc6077c06e85231c4a3b7c2128d8b28761fbcaa0489182be253c00988910ade3432448c15f129e004caa188910026057c4a785f72a860694965881701fe202c44481c531e20c6424b889f01822c74a1d842515f5227e5aa8e2506ce038ca1d80fd2262224e1c08d8a912333bc57483671a7634d4446c0e7309a145c696433b82be004c19d48698b625eca42bc94f03d205b459e81ab0ee2512c5ad8b550bc62d3c2988621315e077a3e6c5f70aae346c69d8d350e2b06ac311c7710b2718049b9456f9d2a2cd450c8e8e8aa35f24ae644f58a2e3762227c4f51cf212b47084391966a129459e433b884a0cec1b3836f1abd0cee58e836315f5057e0098623089e004c2b2815f10d2111c43087cd1012203407f88c714b20cec42b96828677057c2278163800e5d920afc44f00264ec4bb1815f0bee155c24587cd101203fc42b8d1b1a7606ac3b886010fe614c469a415f8026113c9d897631bba1b449d784dd02f217b40f380dd0eda0eb41f5848b025e16d42fb85650aae0cec2a881ab291615bc4d5947f094e4c0440484f30b26057c0b1803102d21c5443987f303e60e4422580a128b9154659e8ea91d6a0d9c2a894672fed21a69d8844e90af2bb40e68e108f9b04bc2fb948b0386069468d46a789ba1d4c0bc97d9072a1a9cbd38d54889f004c2188013089e188e311848b1722302c55e8a191809188e00987cd178a215c5f781ab181618042fb855709161dc43114857981610043688abd06ce613c60247cd8026302c30085f70aae550ca1c848b17de1db40d58623957a4dcc602444f8026113c31195430f9a215c68647cdaa8604bc2da8013140255dc6778801095a223424584f106ce2ba2311c0132ae2111424586230f99215ec1091fe889f113c09785b50026215c73c8b351d1e3a240d597b290af04bc2da81652aee26ac3ff8eaf1d524bac9b8444f8026550c20086d1089e382474a8b3515023a3a227c0132a86135c00d877903665efca7a848b0ea21d34144812f0b6a1594a3795770e261ffc40581bf31e20c64227849726ce0f3cafd88d48f9b26ac68d46a782f21f34a16450989ba1d4c20c85088cbb17dc6ab93cf14c91946154800d0441174e96783a68b2b4ebc21844f5894e1294704444f892e628a200c4d725c10f2e3d0879f0b566222144d4f509ae16aca15406d89ae06cc23540138aca004c21482890c5a18fc03687372bf901b6008801f03f207d400395110df601b2144c0130852001c3a39741002610a400395110df21594009944d0852001c3a383cb08465eec21b95fd0e2610aca8886e72cd21b8c368850b0946171c5af828908da113c25084010b2a5d34b8886692e7a292c005984b0a3e2d842e98137031e3fec27a916722e61a9c8b745d38ba618668d091c704a640922cac2fd206a163601f8589a2c6034a200c0070b2a04dc0c78ccf199a6354665428980260f2c215944d0852001ca8886e7084659a43a395fd0dc6171c20097110cd25cf4005984b0a3e2d84b6180070e8e165424582888803004c1e595fd08561594a268429000e544437384232cd21d1cbdd86e30dbe171c20094110bbe178c15d961308d21624181829d1126034c01f9035229216522c4c0d7055216248b190348803004c2e387470aca2d7c215944d0852001ca8886e7084659a407e819b032a40d42ca8137090645ec8be916522da442c3248400879710a400395110dc616342e3842908560f2a2e9c36306de2c4a2caccc515e2359c6b281a50ff101b637b806c8b1b108c00d85c70e8e1d9461794490ac20aec1d145898942251a2a5c0e7225113d61b1836f15b90f2e00395110a16006c34c87650dde1bdca24844d08ae0c3c10f865c861f0bec36e82fe8577005c0b5953884630becba682fe81730bec32e406d81a60aec8cd40138b86004c003850b2a22128c373806d061e02e40e481a528e6177c11893b1080e0ff41148713031e2f4c5dd8bd117961dc42e94231861e001ca8886d10a16128cc038713031e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80606085fd067606ac3b895651012203443589ff1002398c1008e928b971ed406085fd067606ac2e58e0706ce129cbbc45cb83561ed406084a52ef20d9c1b784271ab90cee7598e770676383a0b4cb1b0bfa0314245949f02d2108420e87a718223aec73588a11b2505a6a4f8b1b018a122c2e587a71d323aec73584a50c2605a22e5c7b5018217f43d38e991d7606ac252977906de109c6c94383825a376a062c7a7317603140f498d716a603745d6838289f307a45d64383963638bc1b387b51df621dc77440c5b17613e40628383091617f46038c01181a0304c4087130b9e06fca3a81250bb65ae427e8471317a24ac456878d27e21b1c2e58bb88b9f202440793f11166172c53e8bb8870713e406298bb091617f41c18385870a02f62fe848b017a3b8472d8ee5018262040df8713101a203c432880111660f140c098bd14fa01ec53540bd80fa376c2dc807d153a2a6c778851701790e0e2ff897f036662ec2e1841d0e5a109ca3d9391247a10fc04a85ab024a053c0a386270c5a016442b86ed07ae04741c185cf1dc23b9406098808b9f01f42dc87e501821f3205ec18129261ff43ff88030bb206a40d393f110164bdca6d81bf0a5614b407080bd0c9263122e5c5312a2e536c36880dd01ce2f1c269837d2d1d0e16092812d2d72396c7308e6709fa0e121e1c07b00fa361c2108e8a870b030403e85b91e2d03162ff855d3176170c4b8896d157e122c44e8b2d025a2d445ab8b5d2b16145c2988077166e1d2c0bc84cf285a04046d280dd087e105ca6d8713070a0f0c45c40778b7204b424585ff305655dc2e581a9034e1ffc401873b0e861cfc40592f7020206fc21f80c50e26173c36286c30a76530403b852a913b62ec2458abf12de25fc0d9841d0e5a2cdc9c88125029e051c213947b16a22bf42d585b9113a016458f44f9b1762c6c608848b09f239ac30987b5018206fc4068801030201f477444f9b17630442fe848b1636107474c81650f6a3ba4060807d28061ffc401880b115e1fb4a3a95f10bb20dbc1b683670a86364c6f884f91c5d02b60d980ac8a971b5c2a548a183560092056c74b01590806252820082d30e1c0b44827a9364d6a1f7c1f703f20d4202eccef1a6a2c3469d40138f4e004c02e83ef114217dc6a18b631c6240b40d28b0b2e0111ce4b1955b104d0fbe3d383ef00ba004c2fb85571d7a11cc38a43ef8f4e228402e801316c638c4816836707de304c5a980dd29210fbe097805d00260fba450c05d1142122c00985f70aae1e9c38acebd16c640b438a8efc886b0dfc21a48a18f4e017400988a116c640b4c6b8d4319b23bf2450c05d0026304c09783efa05a122c5b180c107de3baa449c5b123dd2246300951e87eb12d425b8cee871306940d58d1a80bb1e9c1fa805d00260e2243acb5714a636322c7ce7b1d6236e459f4389884610a4215838910ea122c2c7818490eb108c21483890916340c69b813701820fbc69747498df61c044d0458fad82163a0c2c1a51ae23a4459b8e8b030a51d2223c7490e8a4d9a1fac05d0026111c3d38b93034a301c43a8be5083a0fd243ac48b1b722afa223c05d00261e9c2da812f0bee111c0d294590ffe202c24581c2888f111c2108b9319a634dc4628d2e888f111c687486781820fba3f7c7ef1cf6129c705485786de0d9c6b047ef895a129470946ad85aa42a202ec05d02da004c2b281e92896178c1bb81df01ba10a435687df09161e9c1a747df82da07a4a2585e303be1d3e24c85a30856490a1a7c3051bda0d241a78339068612748d291e3238246ccc77867506de1aac82686da8d5b17dc3d38b2d16ae2d445ae871f20f6145c29897528cbb0e0418c418586de5144311415f852e061209acb37095a2c7a02ec01302be01743d381348a3706acbbc413589162fc46038abf0ee2146c40787ed026a2f942108ba306de3004311c07f2be104d655f851b1016222c4048873094a4b445eb842709e20dbc5d1405d802601743d384210cba1d3c09a841d0e3e1f7a09ac0c1025e296446688132a01017600987a70c46017438f81351c7d188ea37862308ea39ea02ec12f0916109c02e865d8d5a3ac2311d46f260206ac73d415f8f4e057a235c13707df0fbc0df415f88d6004c6038abf09160304311815f037e203446393711801188e2138ba3180e2afc06085f70aca3004b9285b100fe3c5c606446b80261594311841d02aa1e9c3a58179099e5f6421089f1083a06cc235871314b22334409812f0cba1f7c3a7848325b91d3e5a888c515f911ae210874b0b6a04bc2e1874f247a1dac34c86410efa19743ef84830bee1c7cacc886709420e1414f846a8fbf396c4628d6a8cbb36347708b571cc201fcc41462380261e9c2458623026a3a4459b8e8b142238fa09ac165278e197409a84ff1cb5188e21380950b6a04bc31184970f9a017602e80c1037e203440088c727964dc4745405d966e01745a847cd9d2236347708b57113a02041b78e2706fa417a311c12f0bee1f34a1381bf101a200446393cb0c4629923e6cdc11bc601746f445a18b4216ac3b546ad9b1a520477040ada85a02b42d646239d2213fc745458f9b7239822b7c07b3011146e0d5948b28ea301a224c7b3107a60da1facbd7180e0fd46004447972634dc02e8d2e87132cb459b96c115d501be2d693b300dd) (ReplayFast.packedGroup 6 0x6372225c05d00ee5d8c225846f0a02120c243979f1cd9140603b87a728ad112e02e9763175a07ac03b83890916028420384a908de515c2258edf1dde0394c0187e7083e55046c5444b8ee612a402e8077143251d47718809101e03fc439892f0fda5b849f0844b01ba165c14287970da214043118d8f06fe2b5a280c35d06de0d541198d8e88df0174bb1845180ee372a203cd3513ee27e45748d431a5a34ec2fd94750c061dcc2988809101e27fc3f993f111661b5436985590ab65b4c28098bc87f3222c447880b08e20fd6a7e81be87531e9c6a140a181422cf202ec0770026017477983a900ee017400983591a7e2aec43d43a9802601dc02e848b1c5a069458d89b92e01017603b87a700ba38c41d4838519dd0ea603b87a700ba38c471293b11c2238a4bbb8b1c80bb122c02e87a700ee0e141d48ef6870b05e41c243a982f201dc1d4838506ce01dc77e894b1dd50ea60bc8b63070b1d4c26e93af1bba17b4b6e81e680bb1e9c03b805d1dee34d43a981a516123bbc76f80eb0a2e0a4ca95405d8b7a157403b8b09069e0d9c060805d276248fc1c480a10a2a4164228984d1a750d3e03b8ae9169e2d6c0d280218a2e03ac01085312df1017603b945707ea01740d298230c72205c40d880b117a51d47128edf06223bba02ec07700b902860508d1a86231b5c43842938836001a10bd5b100a20bf20e6c14f028e544a0c2c217082d05a614986e8826b1d1c19d872d0e460e1203bc01300ee05a40e684230f4e122c09a842b0aba626418883a9034a10a45d68761032a2d84b9b800b0a3e19fc3e78185095e36e41a74135b1320c4421583a9034a10a45d6855d0ec206545b097370016147c33f87cf166e2c7c09a8afd06c6122c40e43a98bfe170c2c081a5085208a42458185095e4b2c40b80ff101622bc44488750bf636e4be793bd038a2cb45ae8319024a02d49f1853106fa5ae42c784fd2f261b0429e434f9d222b147134311803617fc2148bad0aba170c245831108561604c4c97390e461ca41a783a90e8e001ca88954b0df21bd40cd903513b50ea669b8d2f1a7a215c4a58cf0869f0d3c4a283858e8e001caa54311885210ac1148d3715d634bc69e8cd3018201fc1b786230fca1fa409288af20825ae20e6c16908461e9c0b48b1b0f6a122c0e68d4108520c44003951119da34e43688a80862335042148229800e60620e6cdb914323a4a0b4c7a70d862c24188848b02d210841148c111c5e364c2598815039908a62e18b0928e61784245816908421d2c18886c30bbe0f0c3da95110f3a1b4420e84a3034a101c2d6851504522e845e18d4f181108a6ac194ad1036398c6ff88bd0a625f120b4c3110d862c240b48c111c5e3a641d48a170a3505a60b483110d86170ca3985e30bc22c241e187b50e8e0e1400d95112f761b4436f86e3114e06942378be117fe2f0c4198c0882d30c442e194730bc2177c58483c3091605a43a585510f3a0ff4203822882d30c4436185c316120f0c1fc83a902d2601a1d4c82d1c5e3a64a418d9282d3170c91e94730bc22c241e187b50e8e0e1400d95110f3a57f4bdd81690df60ea452843118d86170ca3985e116121ed44fa89f3171e3504676848b0e8e54443ce8d390da21b7c37184a30a6205a4a028cff025a154c445831109e210841b18cd08aa71ed440581bf01822c6a188cd0b11161ffc45c886d09e21ee4a2285870622154a0b4c7470ed6512434c83fd02d2601a361c7a70b861b0ca3985e130322c241e18d410916154620e85508d871e9c2e194730bc2606458487b51a823a6424586139b722c6a1fcc69f084e57f4c0f83f91cd5173e4ef84638efa118c32045cb895e20722b7c48b2ad515460d28c111cd63ba40b0812d1a89146e2138e6a88df0694a4694ad1036395c8918e6287f352b460843c38bf61ed21d4c1a52596205c07f880b11125f3c0e284f1063202d41ae849706060bfc10c829d053e0c6a1c2c4a3095212bca778e76869f1e9c575433b8b7e1ca434c876a840316fc3b541e1852e15420b4d2d5140e5eea074c4a3295901de009807703d22eb407484290fbd03a624587a702da07a497885e303be078458d8429069d03162ae90b280ef05a400980c5067603a4100807707d61d2c0bc8421083a4bcc24e85150f4e025442b8385178e301c43e8c0c870b122c05e83c3024a04b44ee8e610182401203bc201018a01dc074c5fd040203a4210841d0f4e2cfc58f8abf15fa2cb4253836308dd08062ff897f0b861d1c3e082010202001cc038cd50e46552a19dc1690bfe157400980c50b860cec1fc83a900ef122c03b87a70bfa2f945f88c07181a06ac3b880c1310251d430085310e5a61b440487f3093a2f5c1c38fc080ef1e9c2fe848b00ee06ac1c2872d2722109c092856f292501de2458a671cf629a47588eab1d6e030430098810a2e01dc3968e4687f30cec2ff855d0b8603a41d4c74b02f2136420e81011b4a10fc20b8723261e0ea400797e081d30fe43d385fd09162cfc59b8b51035605942dc80e9165a1cb49c88427024a515457e43f98f4e2afa19dc4df0a1608063968b112bf905a60098b1b018a122c2fe87b5018205a410087c108421e9c7178ebb10ae0fe428d42018f6a122c3d385cb093a0cec3e786d104010cee0aa84e31cd61fbc3099178840308046048a811785)) (q (ReplayFast.packedGroup 6 0x293a002c00526220fdc0d9935290f7149c43d43f7867e0fda44ec1f90efa548a067d337019d223e3c2928a911b0b6caa7488b80be0242442c1972c0109be031826f2dd521f6017957b06e921ee01886492406567cb1e4877881a16b2067c107019d21d6c34959f0d21032e322853b019521ce331950890e32b4427f8b1a90db2b0c5b3807d187121ae3b188e090af2b4c61d807f194920ce9758642905b137c37383ca81ab0abc06a44b1905a5b8c64b84b118f920b66458ca3097a31fa413c0e719392056413881518ba129462d48279916317c25c8c7e903b207425384b5192d207662e84ab18d5205625384ad18f915660b685588feb2ae45f9807f17311fbe3f7966101c603ac5a247ef95ca348c0738cea8fd31f8456a80eb158d1f8607180e518c91f7e6128c2309fe30a23e6ccb509fe32b23e3d36f05591f0656d87b9818632d23bfcacf01ca32723b9cca10e2e327a3b0c4ab15c51d563098ab88e5f14c439744a98eaa3b3c2548eb08eab12dc2618e9e8d7b1af43bf474397f21c5c5fd473f9d461c5c752472f8c0a1f1c40b88b928251c9e0098ae50182348238ac00923c10b1e16391908d5b478435691908e2357b4413821c8dd3286476843b7a1760edc87846c59c9613fc72446c3802602fc0638b428cff1b1ca9a435185320d5cb428350828b17040a28d5285bb157416e466b9af628646be464181c638aa315ca191da5188e0d598c88c27154c57a80811681154e03e807b1af1085e0b28741168a16e428b9563042e60aa0a5c4d902da4fe40a585528bdb03046bd45d1800e16522e7c17909ba1d4cb3b45cd84160e0414145a7841e0c622c7d05f020644c202cc1b300b1161e35580570cea0c742c1c22d2fc61b6a08dc03b023501b61e387d300d90f0e2fb83c28afb28643da456fa66a2ecc2d1455b846a18aa2acc8852895154e0b684d90fc11546a8696b88a57283c530451b80fa01fc5d145158b7a17fcad880d305ce2772278c03f1555122e0d296fa8177121405d44638c922c1a228c5a7154501b63bc806c86eb00bc1ba439d8ef60e72227c5f714c9101e034983287f31b8c36f83f5803619021e9d79f07a50d3e24894bc85f717f44d742f9a1024fd408392fe85e317fc2de830305f60bae0539796828b1c2c0a242dda57e5e5a10bd81b0ff9071e9d9862a83730df4ae6413d88c61d5416e40a1917a5b4a03bcaf92da50176a4d899680271eac050801300ee01743da8e9706b2122c09e8eb903562c6c6dc94751a7e20249f887a71dfe148c77c8ee71c5a045e2988116827b122c09e80a1002601dc02e87b51d2e0d6458d8db90f4e34fca4a8efe827b0284009807700ba1ed474b83590c260bc2050c34f175a017403b848b038e07a41c4813d0a360bac0a696b909fa02846dc9475037234ea050c05d069e2eb40e381e900ee122c1c485ff014204f417c82eb0afa1cbc8fd85bd029a5f84008819d09c21c4c28d84451a6a3bbc1fa85fd0ee2600c18c85d112460df4142878d0d82085a175c077069e122c5d681c703d20e24050813d05f20174175800707531d34bdd42f980ee017428d84071b723652175c077175a071c2ff82ea827b01dc5d681c703d20d3c24580a10bfe0174222838902fe16f40098b3512d22ba45aa8b4f16b617f42b793e30ee2181496585170a625b6409285d1102e206c3e388a32d725f8445e85830ab613f401496d30a5604f41c587f4838f0d3c28a82f900ee0d3c245805d08a20ea40e384f1035601dc02e834f089e17fc2de855107f251d41b3880d1c422f144008bae8aa33bbc76f8c051b6a3892278c07700ba0d3c22785ff0b7a3abc2788e10838f006c5d681eb069e17fc2de807709be1b9c0e681c714c62a541ae84a507f113c61b383f888a33a3c73c8be31d123a542fe8771035651d403e85b90c0214c4404880d0fe620042c881888723137c0b442f980ee0d3c02e8dcb16122cd44b3896b167a0e4455e8b55169e17f43b881ab0b7260ac59581cd163a11cc18c8451024a10cc1c082f888a319ac6a342f98bfe16f41f393912fc227741ec800d06060be436582ac839b137c37395b9039a0f2a1fac0771a6a173477743a980ba01dc218434f88a20d3c5d6805d00ee365427883f503d20ea42458db887eb122c3d3807700ba0d3c27884511b2a03042fd85ff0b7a304c77e8eeb02ca500c2dc807d0ffe3c5c40583f489e31e9c74d445188a20d3e245834e87f317ec06083f909e1112ec118cef01ce34ea1a7d543069e1de42ff805d00ee121c4a7851b089606946dc92cb1dde3b7c07f856f0b9a1fe4444812506321d3444f84970289146e7478e9519b234321a7c0772a86121c4a78b1d00ee0d3c5aa44878bfe1104584411380fa044a225c0771a6a33bc1b3888d1a750ea603b83a8817b0f5c225405d802601dc05e805d2ec621ea241c37d2f25112e1ec9390817b0174225851b00ee120c00d97631b96154424380bc8aa31e9c554451b80ee017422584832ec6145603b8dcb1b2a145405ece6d00ee004c3d38c13025a02f228ac0771b96122c3d380c10bf617fc2de8ebd18263bf47758715035662042dc807d0b223c5cc6384fd07ca15ea280d78f037d121ea1680f501e606cc26c81790bfe15741ca942f0e4e1cbc2e7448389b2006c0bc85ff03d26104ad1841b02961c44a89446fa8ce) (q (ReplayFast.packedGroup 6 0x108462141b98366275c4ec817f07ca32b44a48cbb142216e42988517197e157445487230e5211540568c8929ba1ff49f894890a9a1b4406e80e718d6134c09ec37d06ad02b6267855d0b8606cc3a58179285a04f46d292f308a64cac0dc80ac8313258c24b831901860db40bf83e5083a3224656894902ca16e40c4811291d707ac6168bad197e252465688eb197528260bf807b10d901ae3a585ad1b4a01ac20b8a090a3e1894aac467f818e19fa4bfc565002604bc4bf4a85915a4b92540c6c715090f961f2890494ef22445a24a738a2e4cba17bc12f22b6563c3c282f722b10f9623683e514e625846508ecd14ee2eb40f48a8094ef32847668ed714ee2a063158d2694ef32842ac80dd1d8a3b4c27f96d3263e62f2539c3e512c21e946518ecf08da29cc76c8bad03d229c46944a7399463b3c0608ec72ade3b52538ca191da929a6767855913e603740398ec711263b52533c19326b929960608809115a06fcbb498bc91cf1ed472584431a4117d60d284ec87cb258447385f51d4a2fec7668ca101823b148db807d13d62fec2dc8ecd194217ec236849d1da6620478b83e52ed52986c658e4c925316e403e94ae9153413c9c884fd024a22a4be645f592c2239c5fd8ecd08da32842fa849714c23b122facedb0ede3b3465080c10bf622dc3638a6313d63b4c2fa988111661c4c494878c94c73b346508bfb025e219c7624a618182047c72848e792c229344b0846d0b761e9447385fd1d9e030452f89eb1daa3b1cc40807d1e2e13f4b5c83e53196394a52fc12f30c64bd252ec0bd13d518f618894eb0c7929562648a53884631fa528c1ad19151e4628b85b70c0a059c39e8791263129363d28bfc94930d6465e4a4387b257f24e8d4f313a12906aba8795300528f673e8e491d8605949e8457182ca2c021f7c1a502c20fba252c165094a15c24fbc7a514fd258600989608beb3b3453e8ed2811f17d44fb40658b7a4e2c047806100ca4bca51dc0c11d3d218e2da812f10c606fa1f7c5b51b7604bc431435187de0d440134a398bfe62ca519ca710026271a518cd25002630a2516c013183d289659c80131599287657280131581286e68f80131845285e5a0801315a128560d28d109427130c2608cea941b02049a14a07a04a471c12c918c93a32744b238e8694032d2c3ddc7bb15c927464e88a00940b2ff443c8d2894074b047404a01ac32341a0c4d44f031127ee56c8c55196629f465c47618f562de238cc4b70ec1115622a871893f317cc67147bb89862ce238ed025238a149c8e346d58f761b5438e49f78bf21ed24fad3b3282d27ce1eb85a293e312dc60c49eb86b2327a4f3d6a91c3927963d38cac8e0f003c02387068f3b18943ce4877881621da4f1c0630846171c1218625247a10a4c25865093c306ac54349df8d9a035a3cec62f0d9d194603185c71b3d0b8e35a82e30cca1942231c03108c502be2b08775015e1e723ccd26d22d215ac93a40af8f3202ba4edc121074526e686690f7200a2a3487a49af8086088a4d5c30b130516fe2df87230ed505ce0b9988493534c241ba4015802a555a4cfc00f0745264602189909333426487a856b21f9254637d8282918b2544462923a9197232c906905f04b24a124cac263132719f432f86a12ce2108c52a4991ac3e4b32472c0131585163e472858e8b070c943528582931f115cc3e40af8bde116405792d891af235c8e0498984e20c024c2d36323c1260e58c8013158d2606030936a86170c2c6d1416f8ec605ba4a8c8c512a248324bfc177179925f682b9073058640124bdc057320525e603483ce92db01a4ad6496b92da4aba15ed03d20e60af482b410f92d6043a4bbd13f210e0b5488f4973a43e4a944b8c2d521e525be3cd983f30a913de97098550f3d136e26d833309ee090a4b6d223057a49ba4b5c96b049a094c81e496ba44641c4125924892d30c24b8d87a10b3e5ce22e4d5432a461e7a180c3010b91259e57f809492c7258c65a49658b7a16024b1c7a7193525863d5895f8f4e3302482c9050f56372a065c09b0206032a4a9c6730d1d2546125905e8b1f163c871494b82321eca4a4cb7b00fa32b23e3c0b1082a1f1a48ed64b186d0d8e48e979106ce0d8c5614947959e25163d38ada92771dccbc2491d98be30dc1b28ace92371eac56742a7855e0a9a48bd7fd14360dac6ad491596462cc49e38ab8922304cc8a9431b80361b8c36f940d0636067247aca5f11e9243600d86e30dbe0fe4a0692d50ac236b230fc0fd29ea18ca185c30b225a0c1c892430b8616187a483cd810f4a360a482cb4b0f4a2d2247fd11f226e0ed488548d791ae445247ec45f0e1e0eaa447c3dd111d23ee60c87e1158d23de3d58c9a8b0719d42c146878ed61d2c216406781f2019c9a344db89b65c6a2cec59d0b3e1a1c6eb43f781560fda2acc1e90ab123ae07288928117326c64c8c9d0116327a474c785249523964729005020a4052473cca10f4a328a15bc2ff056d23960838109210d05be04880950b8e05ba033c06701f1161e89691410b0e4492471cfdd1fa215ac7af48dd9072622a46dd31506264ca246bc107205121ae33e876910d5235633e841d0d41234603196ea9197232c81e825b2445232e12b825520e1231689a82550492412a45ac3132c61229e0cd91e091434d841b9489f867a) (ReplayFast.packedGroup 6 0x1b601281bd148601b41ea81e9083a0094521846d293e1a7c00d8363070625d449f89c3136612944db41bd80da082c46f8c21078e009424f81bd16de31fc0b28acf16de26f44e08c9d193201f4a0181b90ffa13fc9f889eb2da607340738c5e841701b424f8379078e009423681e90f562b6464a8b79037a321c0b289d313aa32e4655807d094a06e41b384ff18d2073465e41bd804a006c2e793af1bba261cbb181f70d0201a44bc933d0eea56b41058381037901b6012806d148662ec1eac9a513460e0a036c497004a0f540368c2087ab0de424b806d00490f1e01289c7139223dc65983c594860e0e61783d9078e35621a7c53b0f190bee06381bf29f227ba095c12b11590bdec698a64852f4ee417d41a98ee206a210bc8c90bb214fa0e2ca7d263e566a0d4c1ab0fe50626504886d00fe2dc20afc845201904f69739474815b004c7268a1919ed01aea1685d2804b0624009846d004a3b3c035849d015a34a45a5801314e102b60098e53015a1564a2580dd0bfe3b6409b8ec726e2230c9f896d31da902b60098bfd025a2d2c056880d101e20043f68ec70b7201f4ab195b31be63a1a056c01325ba2d2a035c189002600941f2846d017a3b64035842900262812035c18900260094767846d017a2d2c76c8a6917fa04bc4338ec6804b00940c483d507ca128424e85fd002611b40af80ad035207142ff98990e26108c3b7806b143a2cc450b8b45034a4b046f588171632202c492813c80d71dbcc4c8713002603040358217037e202440980ff27e224b43c686c1052e286450142978036626439487230aba170c4f48d071a46286c28b8deb2996545c67580dd0da20a5c1be842b30a60d543af869311c1085e060871300260494b5c973713ba13f43fd800b001a003c23880f92c2624ac3c686c109061fbc84283b521050716211854c8353108c0d484ed143906a600984ed035204dc67b41a98026219c2768d1e815b11b424e84a102be004c58480ad1462069e3748b1a815b11b424e84a102be004c0568421034e287455c875507dd069e584815503d612842fe801308da03041eb88070e260bda0afc5fd00262d0c75f8e4b1a421dbc0d2834f0f6a17fc58498990e263b2431e8a411c2e2024491813d86fa10ac0e2878d12ca057a035c0131c9a336467b402587aa12741f280250ab2512cc6b85ff0e9d00961ea8025031211b403580ad00d612740d984a1055e10dc30185fd002611b41c1855d0bfe14542958455078a04f455c8b31042e2c8a09ec2af0026069c5ed8bf70ede299428b8deb27e2532ca448bbf25be0374368813c834f030430180130b7201f478190010ede069c3a0816514c2503c53241a783e201f42dc80c10026291c71a8e81025a299428b8f1711221f949f894cb2912140c0d381a9061a038422443c58706004c50b8bf31c923b04060812d037e6204c65880d101e1c4c03d886511660f1453598bc8707004c7278bf916363b0c03e8382815b25fc2b28013122a219c5f98e490e3e28f2035c60300263afc7258bf51cfe16e43a0982b2ac605942eb87fd119e145c764402587ca0624250849d0b8611b43a584cf285a523c210950502f25f6406e802500d615042ff80ac8a83004c7278bf9163646541c1406b899e05e43a585c3291e50b4009856512fe05545af806b012a3c1c7b1861309fe2fca012c5fd00262d0c75f8e4b17ea35ec03e812d004a06042ec87fd27e2536c76443d587ca10a41ea44ed8ede0694009854109da4b0440b8621168915060d28013166239f4060947509fe203440788c71166190c3c285408a9b004c5188b1b0f6a17d474143d58a9a06242fe801307ca02f41ea8ab917ea030421383d797e62fd455c8bf90b6213fc5cc807f1e2e2fda1eac0bd002611b41ea87b516363a0c76187d50b7205943a0860300262ea43fe87ff101651d476885d7281d0f562fe83d9025e0eb4009846d084e025430983d7078e0f5480c9017203a1c1432a88ea928f29644668813025e004c2369301037e06ac36188b7092e28ec51248eba92606040d381ab0ffe0e4c4058855037e2084361966a900f296466b812f119a1c9cc3047cd8a62145c46788ad0a79153620e83e488a702040dc433b8b6227e20e8c5b100fe27e20c4c9470312258c0e88ca316f60f9419d8c2d19760394229433b8bf232ec298833a83a3251c0c4896307ca1e9c5b787a70ede153464e877f193254dc460881f14aa07440b38a528a9b308421184291932327463f849d1bd6635c62f4453995a54dc460881f0fe25f6caa0845319110cee1f28559289603742ff8cad0852536c65f8c7b11721f342d8871f29c906e62dc88072f9906264a3896307ca11b40c4849d017a06e464f8ca30aae16d43018c9900fa13fc20e8c7f0e8205948de8c9c83731e9c65f85b5083a109c64484b118860dbcb7f8ba8831305fc4b183e50312328c2fc81b918e20cec5848c2102ee32645378c9c867717e40dc84a10ede26f44e0817f0a9a327c2ff8c990a56327403e88eb18fe1d2c056c33b087e1c8c05648eb8a2e16e4301874102ca53746f587fd18be4fc446784d329121e5478c454d98e24f1c63f8421186e01ecc4141b9892e0c640618c990b7201f464e89f91e2e327c27e89cc831305fc4b183e50f4e23ac0c484a118f606e42ff8cbf278e620c644807b08a7)))) (q (q (ReplayFast.packedGroup 6 0x4c06b88b7000e11b409e81c5015a069c5d685ff14ce0b740e9849d00264ec4aa187ef04162d145a08b31163216dc28b96d302ce1cf41c0420b834a004c50c94751d023864b87880883a7001c0098d230e4e287450d8a6505ee4fc436896d32ebe1e6c3f78d070e9a550c1be83a51a220e1c801810721c1071600380131d922d0c69080e5034a3afc3fc87910ea639fa09ec0bd01d203fc036846d0aca04f405681372886233440984430e4e06fa09ec01311cd03fe012894f093903a605e806d0026009423680ff0bf604f40e28b0903a629245fc8a311c9e03a428541d380da071409e80ff017a0094009846d0416170c2858229094612749d898070e260f145c380ad17ee2f6c5df81a502ce03acb7881d2878b004c66b8cf7278e341a105c0131a4e21e45fd41c5804a02f400393af0862009405e98bb093904f60368013004a02f40038759027a27ac2ca8b08827b1d6407f806d017a009423685d1027a0694a1080ac827b009403680bd00261d642e88b870eb2009424e93b126ad03fe05e802500da004c7258bf501fe3b343a3850b094612745d394f51a4103fe036801317ea009476480bd000e03fc3da8b091d7e4ebca1c8b431cfe220470b40ff817a01b40098759004a001c23688791a424ebc9ab40bd81ae00940368013116e125c09e8a43017a03fc3448a3314da295c53a8a790a2e13fc2d881ab0ee218844528528827b01b4009846d027a3b340e283d7078907160368013027a3b340128ed30a62180406b88b7092e3a9453f85fd003611b41058bfb038a29240e68ec5169238741ea8a64838b1dc40d585570bba204c6dd413d80da004c06b88b7092e11b40e283d907ca0f1c236806d038a004c06b88b7092e0f641f281a50bfa0fbc7608b45027a2c3a1f7c557002614c450c8b39168254b44618b0e87cb01b400980d7116e125c7648e9f16863afc20d85b7104a39fa1ecc1c90bfa004c58483590aae16cc1ec887917ee2f9c38b85310ee254b41c143d9834a004c14bd41b17e90716036801301ae22dc2fe849708da071414b820b1a46344439383d914620534b5c956509fa5e521ecc1ab0a6218042ab81a928450a5e0368013052e29721ead3f1022d0a5e0e2806d0026035c45b85fd092e11b42ab85650b660a5c5fb874317ce1804298877103520e0e40488c3124615b43c6853b2ac90a5e0368717128d071603680131a4207141058bf4838b01b400980d7116e125c74f81ab08da506c05e87b481af035c9c440ad802602b459140d7855e127c0e2806d052e031c1578025002611b4aa1838307aa253c06b80fd0fde0f14363908907ae1bec52143d7802618ac5a443d580da004c4c680ff17f50e0e0e2806d002600940bf84870706292453c80fe870705fc01281c500da004c236838310f20f16036801313d203fc6934383b176298c5a441c5855e071424f41a7834e28c20e2c38300da0a5c23683c5038a0f1e05e81a78026069a0e2c29707060f14012806d0026071405e8a30878b0094aa1875900da031c15780130aca0f140e486c70e2e035c07e87ef21121ac484543c5838a348cab78a1a838b253c144840117ee2ae406e86d103890e0e157849f02fe1d6414b806d00260094236848713d6031c52f4297855e01b400980251466127c07f93b11d9a39fc14b8bf50706121c3da42978026550c70b894f1686348414b950a8707004c9d88e7f069f0594a0440ff804a006c1e2406d870601b4012846d093a4ec41e380ff15b22b242858a3f089a260c5608acb159e12bc2e1893f1286512456a8713026a2c6c4988aad08560d8c9e040ff87060d3c012806d093a0f1c003846d2a860f541eb87e902ce0f94262950b01fe22245508ca107b232721f2cc6918ca0f663a3971887af0094036849d2a860d3c1e3800708da30846158c27183254441b384ad01ce1b443e1959a87ab326c6128caf18c60d9c9e0434f804a01b424e83c72762001c2368c7f19023074643850b147e113462d836701c6544436887470b8617e44d989b52892320c38981350a6255d4a76976d10de321446189230b16176c1a7856c878f4ec44a798bb08822de463c8c870bfe0594abe8a48870701b424e891b004a4ec4aa188f707060f1c3f087ab18fe327462f873d02ce131464c85b70a2e2be4a9b43c78f5630821c1c02527621d6403684fb03d210c21c0c4c515f106f627f85f314e501b6012801b00da0f1c1ea87e9037a290c05e83830d3e24fc4e189cf1396269c03f8892837b01b41ea81bd078e0e042fc87e90c0a2b3c62f8c99193a322c25f85310a2e5dfca648771035a5dd21eac025003601b40e486e707aa290c98187011b650f5603681bd004a5d8c1eb877f07a90f5e1e3806d07031eac1c041bd804a1de40de8a430dea54420dec06d004a550c3f48497276206f41eacca1159e31fc64c879119390e0664a8ad906f35ddc65c41bdaf3a1eac4fd8ad91972600c456406d80da00940de874725e2290c2f086f50f3506f60368bad078e06f46148c2b184e308c3ef85b3161e55bc46188c927e24bdcb6997cd02062b020dec02531be2eb41e3820b037a32845b78c7f193e1dcc64e8c9902ca1cf40c6420b804a148c2ac89f300be03ec2129162837b1d8401298df175a0f1c3d58ad9190e32f465c8a37195501b60de806d004a290c4e089bd0705) (q (ReplayFast.packedGroup 6 0xa6c18c429f853e0c6214cc2990631087e157821e84430abc110421d855e0872152c2af05491b2e365831886fb0df418c46cf855e1b3a155c2af05550aa615782a88d9b1b3418c429d853a0c623bfcbad27024e4200dc01b06311886b2a802687c3491483692a125460f84952457f87b60f742bf461ba20e1d6c88142cda14a0b3485842c5858a438415990d0858b0b2c15f925881ff0b1407f82cb059a4404883856b21390ad62c2861b2dde266415a91690ad649b207fc0ff05ae2eaa30dc61b0c422eaa3becacb070e2b32164d33111b90b16b778999059e45fc954856b256d086616291e123220b248e0401b803608621a8c01b06a1136e00d84da8b3b006c2ce47618036574a3afc01b1139052e00d814a8723006c1c84135803604d2223c01b088d1d5600d87da8e9f006c9dd47378036545202cc01b00b1067600d819c82d3006c0b446e980364d9a35cc01b31b11ac600d94488d5b006c9da469d8036614a315c01b2ded05ee00d817a836f006c0db45d7803650122e5c01b185d151600d940c89ab006c96a44c380361df2260c01b0d71009e00d8026886b14c432184ff0d8e534220bc12f0bad08e611c922f057249e211cc2d30582481a0e2c33d0481070e36381a39a42004c61241858cc2609a0acc62b0d59038ea6281c480471d4c0fb81fb09ba05e420b4019804a08e431f81f50046004431681fb0d62001c00c8151077a1ccca8886f901b1006600c801304721ac449f8007004a05640f489a30dd226cc0718185090a4f8c3a385cb136e1a741b389ac81c707e40fd81a3035a11a44db4019847207d40fd8a2f004a130421a815902ae26f44f481a512ae28bc31f81f5003e18b40fd80190e6612442fe850b2ca6128ca5a93e3102e295c40584d50386288c07b812501c623fa260c025145e07d4011801103f605448a4843503d512f637f8300847312f411c89e9086b28bc011801102b207a40a889bd004a07a44ab898d025a07d4008801f03f628cc06980c1211e425c1d79098847312f421a89f7097a08e42609653137a28bc21a849112ae17d451944c1937a28bc5d3898c897b1e9c21a44ab81a60c020accbad004a07d4011801103f6056439b83bc847308e421aca830026275a11cc1f903f60094251846101b208e452b84bd0982130c5228a2313d205e4bec874b07f610d211cc1f903f600942518461002612ac4db40d9804a08e4008801f0ba2036211cc1f903ea151411c47378c7e18b439b474398b2004c6fc4729abae087402482b68c2b185438a472389ca27448e147199d463a7427f8e9e896f1c646748e13096e383238cc7190966598a38cd6371a391c362d88165025e01f4aae46e983f607d4211841b2e9e1ac401281572acd061600987ab13a505c63a981710b8215740c246d99d4a004c64a46b1945e004c4d8468da4a6092c83c46559992004c60a463d9ab6004c618463998be328c2658c208c6f18dc84182d7224118de16982d1211118ae31582d305a242c2315d09f05ae4662310c2b3212615ac86b461b85960afc8b3856b24b9185649e82b30c350b1630a82c505a6472230ad18d059a46622cbd0a521520b1484f4537a9aa1b5c2cb8ae683834bac40581c10a6e113a2eec1a52f6d176e47d87e101ce309a0bec83b0a8e05f2241c4830bb50c0e02895b1060514a62d9871b026e5832241c48315ba131c29445db966e2bac2628b1e893717f409b871f0935176606e855889071324294420f8c4e083c24145d782ca28322e9c99f2299174600f801101a615122e7c78920f90bfe50382ff203e096c8cb45bfa29609448ab459b8f1240c22cac0e50f21056e097815a8a9b18a41d3454b8e1a5cc22a0c23f047a18c429fc017074d14a658a84cb15c1140e128902085ff281c12b8255205d086618182ff04324ea2088c07f022113d6c6a96bb09e90806100943509d913ee429830289db1d0426398be881318dc204449d80261272267c01308fe3a9225fc01308fe3a8a257c0132c551296009847f1d391286009847f1d3d127e009847f1cdd127623f8be6892f5dc417e448780264f2c73f410b862e042a241c6cd2d8911c6b3496930e0506fe05f8493037d06a62fe81a8815b1f4c056446d8b82299a22ac7190f75113612788da889309ac468444384da21aa105c5a50415046e1dc811a88035cd499a43f18bfe25921f7c2af122d0fa61a088f487cb004c40e43d984b621ea1ebc02520fd0f5600997dc878f0cfc4bc43c5866a25b21c0c7450b7d0dc6012940085fb00941f441cd8036073215dc56305750bde129868c8417166c1b841418282575a100c4c70a95074e05d86d881e30c3407841cf8bfe0fc20e2c01b2a25069e61680131a5104f62558a1281ff45cc946856b251d03a62b591c481af1cb410040bd99862a22056d5e30c2a16ac4b7406d8bc21fe2012c06d004a02f400380d7002611b445b80e90b8a03fc09e81c5015a073c0d3855d175a17fc53382dd03a60f5c3a3850b0f9e08a421597410dbe1be44b287c705f9073e0568013039e0f5c285822909461fbc0d29463277218e20e7c0131a4e348c50e87cf045210ac3688ceb19920d94c2741c5827a02f407480ff004a01b40098ec91686348476680e5034a142c3e782290856127425186d11c2e35ec9d881cf108e39fa09ec0bd01d203fc01285c500da) (ReplayFast.packedGroup 6 0x3cd24a9c0c709263cca491cf6b1e7206ec7ee48db84ee23d2424cbf900262dda0f7c1ef03e207cc91b42c5858a43c2159c2b3219120d641a90dc8a9b43642a690f68567432c15990cc906b43b415990fa901b1f4c406889d015620b21dec3ff2cdd0bf617e83bd02bd1e660a695488f07431416990fa85a348ac87f82d125491d568f482d721551c3e3d0879f0b3e0eca385d105256a0b449194707a46a441c16892b68d8b15742ff84e88c83190469e80e719e1116635f845909d108e611c896a8d6741c43ad90768c6f2424b8645e3897a09ea2c8c6b50cca1b3a2a6c2b321d1152e161879889d31afc422936f0549075e31b8976835f087410f800f0a99057e0e98e4d02be1d0c27480e703a6392c63880c11c925b4c45c88c1115e1fc4c5e84fd0d8a393c5d696b9024a63746f08bcd03d233da0afc1d31c9631c42748e4d1c92057c28b81af19ee122c2c88376835f178c0e98e4918e213a472580c10bf60094a2581b3035e2f34720807d0b7246dc78b8e4f09fa2eb428a852b2b8a5ae40eb9005261e401c21c900286ef17ec0d2883514321e0c397415f83a639347258c71004a39240af854b19ee635ca2581e906ee156436485ff0672393c4cd86c523b9152e28b84e903a6369c245807f02ce358c20f8e3482bf074c7248e4d18e213a472580c1004a2f3403e8da7067633dc72785150a5640143648025200a074caa184d31ca6401c3ca878902bd13a60e98b22895b152c2614329849a254a193c0b10d6602e2185c6c109d1074e0098ac9002631dc63a85310026074c60d80e50616001c3d5977718f231bc3a393b129da059c636430b80261e9c63d41d380261c1c636802515921e9c63a8c7b000e50e462c8c77095a039c185891531d2030c49181d3210e43cc143804521a50c2e0098ac90f4e31ec003943918b231dc0738c7506ce1c1c63684ad004a1c2c3d58c7931761f3c36486d12b3623044249129064e0ca46198285044e197415b92c706151c2e00380190d9a1b2c2a297408e0f004c3d3886118f518fe46d94a88c73004c4d689a28b2f18fc2cb40658bfe019225ac4b50c71083e32e820e89b701243834337866e136a328c4230ca118d6c3a827a8ab7581c05c454b8c6a156a17bc03105ed008e011875488bf1c3c22f403d807a5e8a201c4030a9507ee0fd870b07e922a62dc88a88f9b18043e640058156001218dc1f906350bc601282f09363124c54042fb89260bea383c3ad0e0d136e0fb84da815f1d34057416f850205ba2e4c6e70b91194613586508c3f0d1c30f490d83ee24324cdd7830a2254644d0444b89fe22b4461899b0c8504ae27f844b0212041c09592e49167232451a88c91166230c9f884ff0be64b9408196d2935b13fc65b444b9126041419d40eb88962d6c57480eb16390de60098ad918560de436c46b78bc21ada32cc5ff004a5ae44ee97370ff64ce4181463b8c5a07d431d86cf0cb1269e3d28ec4934b3b0403e8bf693473b040098ca6933f38340738ea0886310cc1038430904f209c62f499d86b2324a0c4c5cf002606222adc6310c4a0dfc2ad49979d8a004c65547f58e2e06fa35ec485186d173e30987f488bf117c35e4371899a0dc2145c28b0f0e173a4c6c491193525fe2488c9892f30b4c863497599463b64a948e5292df1e9476345978bae0e7225ac013096a27c463544b5896612d40d34145832a4e441e68144858f25bc2cb82cb058d25be2cb91c105a246324b6d021204a092480f4965913a08aa4b1c1b708d125562cf9800929309dc2b4494782f2276a4a1cb1b168213fc5a1487d802621f22a0c3ff0a8124c64988356838f1b340e386e8927b18045944931880a0d52496c01316f520ce35a86ce837b545c0de88b90f0a20ca0dfc12f14b24b9c0df44f58a6227b436084f4893b12745b7492398de004c720491b8c8a19cc129869088fb124c244847d1915245e1ed83c929890bde324852705ed24563e998a2855f0abc999464d855e1932484c2af26f91ca615787288e230abcaf44319855e1c42181c3030631083e107831891f7565c18c45d18ba20c6227dc4fb0631125e24b83188f3b0abc3ce4409855e1022056c2af01590d461a8831889ef0abc27b48f7855e412247ac2af2d1523ae157969c8b930abc2e44005855e00121f4c2af07d1239e15797de91bb0abcc07475f855e1d7a02ec2af00b917362e6831883c3078418c42f185e20c62223c4470631063e0c78318861f0c3c18c423184620c622b4c2af0ad1236e15796b491a30abc4cb4599855e1662467c2af260905061578140916f0abc5814045855e01121ebc3d7063122961578a0a913b0abcb994889855e25521e9c3d3063122061578e5490f70abc4ce46e98dd20c6243cc2af279921ae15791f490cf0abca4b4865855e526a13ac2af04e9214e15795ec908f0abc6e947d3855e1f4a422c2af30a91a7634e8318904b0abcc3746bf855e1afa290c2af0a4120761579572901f5e7c18c480d855e5c52403c2af274d1ffe157968c8fe70abcb4f47e5855e578a3f0c2af2c351f7e15795028fb70abcaeb4525855e14923eac2af12111f1e15793828f870abc9d547bb855e4c323c8c2af25d90bd617a831885df0bbc18c420d841a0c62112c2af04490b86170831885db0bb418c42e985d20c6216cc2d906310b6e16d83188537))) (q (ReplayFast.packedGroup 6 0x1abc05c4011820200440af808f003e1d1c2e18025038e2d7c58d813510c25134c03813b02aa61b4099917522f61df40098942826b071c00882290a16023c00f84e1084604d20e3c101002208a4047801f0e8e170c01298bb143a03f40d48b1b16be285c89d894309fe004c56941a98fde004c3f4413582be009409d8b0903d605544888b1a8023004400f893f0026255a008c08f003e10a420e842703522894008813b293e071c38981351636285cb658ad315aa2b2c561887102ca114a0e3c1a90b860094afe86b10d721bec37b83c90dbe156a0d4c747303a1b8c36f85d70b2e06a2047c1c731760044047849102bd071e047801f02fb11fc512408f811e62ec0be84850022057a0d4c5cb2bf905f600f8ace811f007c5668475159d007e080801f002605f40d4808f090a074c00898bb293e32446498c8d191e3174298811727e2112a0bec01f00261d1c2e1810116be00940be98bb147e60742ed80fd22764b141b386f9226105f6080808f003e06a400987470b862d7c0128c91136e324c6468c8f025613fc35692832bfa611c1428713086a0df200fc7470b8604045af8025003e62eca26817d02be1f3c430815502ee1b44c03871330da0b048bd91750e32071c1c381ab17b63a0cc648e7e858311e42488c8a82fb040400f98bb289a527c3a385c316be1d643c7841d084e062404a817d093a0bbc16084bf093e12bc20b84a485df128464d417d811e009483787ad0e3224e4984817d200a0bbc5fa8c9b1cfe1ed475f81ab0e190bbe06082c1993a209c64f8893193105f61d698e9007a40f417a83dd0515007e00f80118b860044177951080231b8c36f817d0dea009400895fc82fb1b7c37187470b86009437786f32c161b3cafe85d10e4a1ba200fc7cf0de208a43f787cf0da203f40af87470b8604045af87590f1e007c0be955505820554026842b25c50b0601287ad127222640e38491221644fc843913b026e23e20e3cc9d1936327c0de8c9882fb007c11487ef0f9e1b7c07e815f0a16006408085c3004a05f44d0855b016a029c22b92b90d6223fc389897f131a1e242489535193d05f637c87ce803f1f3c012801f0df202e200fc7cf004a007c0f5842b02fa1be415b417dae9a1b74afe401f8f9e1b8c00c87470b86009497898470bbe1ab415b95fd10765d3428f842b084205f42d6401187ba175c00f801103f212aa0d4c4750e8e170c012810105820c940e381a8864b170c19242c18b860b04192d819293e08a4177c5e1085251ca160d8470b86040423a8013004a0a163a38b5f0df21f3c3d0841d084e36bc2148189012a338483a906f202a412c19292c482031d1c2ff810128f610fc00c8134838f11d4009808f16be071c1b384a725024a0c6d7913101ce18e465741c7a58a318c6328c6118ce04ac94141a980261d1c2e18025308e2d7c8e091dd06ce4b1209dcab900262ab208dcb4900262b6204cc7a7159e1e9c5a1811b168a14c42ff89570132170c09d8ab928e606a40d58b39050a2c640e38f7f28f6051c0a785ab00b1071e2ff947309a61574012815f0a2a04b417d837d0abe063c47d82b70ef656fca5981c6850b1e9c09d8ab916822d143b78b43013237ac36b8b312a2e107421088bb02be184c400905283531e9c09d8ab902362d045a28b430bf21dbc04c81a9130637ac36b8b3113fe1074404892702bd06a65a08b45168626c455c85b90bf2255c1be81a907020a1422380d702be60ac248812d1662524c21085ce850b0df434e82f10b4e0fc20d4c5ff0b86009434f86fb07e20c0c27d413b8f4e046c5a08b45175a17fc3b78b4301320094a25842908da28740af81a5092226c409d8b1908560df457a83f111961bec178413b899614da08dcb1b0aae1e9c5a180990c062d145a089430a6206f42d887930dae2c6409d815d02362b94567814127e206a4b698b3901ba630a0a0c5f9172904ee2d885570bf256243e688c31549046e0b381611662108c55c40998f1e2412042c6bb0e0501e64ac80131281010603c8271269a0bb438883c900920884313808514421f7c020847d1fb1010603c82ed04e201241108627269a1c441e480850c9a010444097211452157428882c111c63f747e18f5f1faa3d1c08c8fd1023602640bf80951e290266279803b08c60e2c44a40858bd2179c2348465065a223203cc02500f215742b180992fca021204cc669309502162ae851104e201e409d85e90bce15842b1808512a602641d382d91db904ee3ed82ee80f309c42ae85110bd2179c1d6802507b60f241ee808505de04ec020846900f2004c49182851fa2238c7998fc31ebe05043298d7f018e0464761808111350a16009855d057e11ec79a87b71e4d04ee33282ef044200342f485e705c62274196846480f3199411080290bd2157428885e703e20a14234853b1fa2238c7998fc31ebe05042798ca9187e027408c8079010204ea29dc55d057e3cd47938f391e5e15ac4cd40858bd2157428885e712a60b640208469010a14ec4bb8fdd12463f3421e8c8e810b15747ec896b1f9202144cdc43d192525de2ae853b0f16238c3da496b9e6e3f640dd8f668a7725ac29d8fed0f163f424b5cf330f163ce24a9c95312ee238c042896b05ae3ce24bbc55d0f6a327c36384891fb1254e2ae892312d6254c3da496b91c6021416b8f270ad6) (q (ReplayFast.packedGroup 6 0x66c0f541d186560cb4198837d04361b0c012837f03a2124c85d90f3219a43ec37f87010f2a1d9c1268d82843700941be8acf1936030c25e8331065a086c0e88ca2843700941be86ff05a21e543c1870a84272b3c0ffc0c3193507f63d387c083cf0cbc11441df86fa5f2c23e41b18912112a0cdc04106fa550c23e98e90dce00941bf86ff03a21eec0cd85e10c121e7c196871483370104a08819b000e07f41be98e903a219a41bf8799019a06c20e8c6ff004a0a141be41b18e021bfc020837d2a8611f42918011004a0dfc18281b1065a0cac1f082130d6663a4aea86c310ae1eacc4e41b18e021bfc020837d2a8611f4c748523002200941bf8305035e01641bc81e70f56084a02cd8e900b1066e38086ff00820df4aa1847d31d2148c00886e703fa00941bf83050f3e0cb419983010f7619a446881af03360de402cc7732d5a1b0caea81d08083010402c81e90a3206c202cc37f03be0df43dd81fd0cbe02543348665008263a43168025060a10b421989170436170c3b585ab00b211f422284b103ce07fc5678c9b01860af20ffc37f06fa009402098e903be07f432f8095085a086c48b862d0cd210cc2e1876b0b56016423e84450cca1e9c1458cad0a362b6a0f3c32b066643520efc6ff03fa0dfc0ef86990865077e1bf809503be0df4c74802506020cac0f3849308f5077e1be98e9004a0c043b3832b06fe0bbc222847a836305b40ef8339296103ce0d880f303bd06be95b92ad21fa247c93a4041857207f4012837d06fe1bfc38081af085e10ccc748041086a1d9c1808961120a0cac11c82be808310ccc7485c50c4a18a43ab842f0e021bfc02088810436259c24041af8e021bfc15c81fd0c4a00941be837f060a07fc19b87bb1102105c0af81af0ad20874247800b04860f841ea848f08ba23a422f825320360ee4835445f8f0a4aba22ed2b320ee094c9274417b1d2170c21483c903d651cc20b941f13a10cde2e1876b0b4a19b43bf98e9086a2ecc18082fd0162117c22e85ef0c1205620ffc1fd0c5a189c312837d06fe19a42eb815f03fe10b20e8c1d116910ae637f837f057210cc2168b0903fa1cac34c832d004a0cdca8d8300866f0ae41bf8433085a170c272832d004a0f2435b947285730e9c15c4319891e057a15cc32d03fa009415c86fd0cbe0c0215cc333065a00941be837f060a0ae421785c7097a057c3dd87db10a60c642b488e7091e0af436198f9091a1c7c95b42bda1f21b1c4dc42b989ca0cb401282b907921adc1bf837d03fa19942148025110212040cd941085730cb4114c025097907f615e837d06fe0884026800b11ea087c3dd81f503fa1c0437c83a70dfe08a4012830505725f2c1c883370b3a0f742bf837908fa11a4aea89991dad11a63618acf08d2326a1bcc47d06f21eacc784379abaa0de44dc448d8a9663e215cc2bd06fa0dfc110804d11ea1c041d386ff057208a401284818f7623442d182d288f330dc6bf8d791af65ab433f42d3920a25841698655123a114e6be8cd91af50b4e4b0890503a225bc03f868b201641c416b9078857b1c041d386ff057208a4012837d06fe0c043b38285065a0cbc19582d10ab227444828961057e10bc11cc23931320af215fc961120d0af60e8875b0d161c1c3638ebe83a363c47628ecd1da6074476b423992c20f34a0f94110336241c08781e784721e240f342b984520dfc219423985a608e4195868d04b20934828423985a60ae40fe823904b2416a114c2bf04520df4229848908f210a40fe802506fa0dfc37f8701012a043c19582bd04b208e223cc37f08f111ee1bf891c88f3004c008964a88a70094114837d06fe11e457a8d7b08a6030c36384290dfe43e431f85cf20e511e611482bf0dfe10a401281fd06fa0dfc23c847b2d9e0cac04a82ef0ece1d942e7828a88f700941be837f0c7e1c042e782bd20e20cac177447986fa0dfc15c82d30b9e025482d832b0e0241441269078857f08a4012837d06fe11e415f88f50852173c1ee86ff05150afe1bf837d004a11ec1d3848105ae0afc21485cf012a410c419903689030dfc21485cf012a3ffa23dc42908f6173c04a903c88f71eec47588f50442234402685cf203641bc80283dd088a63f483b4479804a0df41bf801309121e9c0088adb196a1bfc234c0c30d8e489447590f888a7124c61b422986fa0dfc0af821f085a08a40ffc46903fe057c012837d31d2114c23c8acf1936030c24790ba88f3123436190ba88a70df4c74822902be0094009848108a642ec3d387b888d30dfc231837d31d200941bf8d831ade2bd461b8d7b091a17d432a86ff0ab20cbc18044638026592a229c01304522512225c4931941111600986c30b9e401220bc75523b50f5632a83d51ade13246c142d185a2105c16b82d3217910d623e89d112e5105e4b8921e874f63a41be438b801a08821c3c09916950c9604c8b4b00262b6a142c70106fe5d8caa186e7060a0c043b3832d065e0cac2e491b503ae20b4006870f22c611f421981950a9e0f8414282ef8dd60964126904a850b19548958af5225658b20f3d1fd245e094c821406b83ce01ac4a342138426111469384bb1d09084e2228ea483a703ac0eb41c78ec21e7c1098006826b182417c40cba0be438c94392852262032c9414101a0ce1e2482f408f833607aa00fc55b0d76) (ReplayFast.packedGroup 6 0x6fe00987f5037e04bc4cb8ecd1da61e142b34219802602645a4813b050a506a10ac21531d2124caa1802500261b0c07e87ef210d0856012891481771b2405d82c084271c84b9c41f9804a477a0e9c01308ed070e0128614836300941584153b1d204f601289a10082085409e81c30df21c04970896103be054c0d889e721f5070e012813d1342085c10a827f0ece07e401289a1008208540e980fd0eb6075c38381a98352070a0fcc02509ae25840ef815303622cec7664153804a1d9caea875b12f2186a09ec0251342010418087e5054a209442286c5001a007409e84e70ab2054c17e83fd043104f601289a100820c041538627054a00343628513104a075c00e81f9042a0b440ce8905042612dc09e8640842700942ac83e508fa054c10940eb8fde1eac0754159804a056210cc45724ee0a9a0e9c0251342010407e81d2842b0094c7489a100ba109c10b41ef804a08620dad3f10281066e020958681ff4e1c14740c384ee26ba038c04b100d0176c748071008201742e18011004a03fc10b8421018615742ff86ff0af64e4418087390d8a06d422c800d05a210240d9819a8187057c07f848f0022030c0af802503de004c3d387c116f65f4484c41ef83be05dc84c40ff81fe01c410b84210d3e010402e8011004a15742ff86ff07020c0495e84e908b20b440cd944b03660b9c40e419b804a03f424181d70fde1e9c32040ff82aa030e038842b042d01c602e815f004a01c42b298e913422424c06871f0d5101c602e8019004a01c4484879d0186198c1fa86b510e609ea061c05d004a030cc74827a818701c4484805d02be170c00880250d6a1b3c330960b209e1d2c3da848f01fe1aa406184030336031c64f87a7197d066e85d83c12131030e3da815f004a2c6c06183b681ff009426d880680e3017401298e9134101760af802500ba21944a4807110f2239c3ed871110a60874381872901fe1f841544071b1d2170c02e82710d3e10ac0cd923d002207bc33286270e061bb410a876b0b5616a412f89490032009415b87e1068a01c4260815504490aa658d848f0b1d0896432805d004a03fc58d813528e507be2e1869f00ba09c4215819b0ed6097c123886502be1d6400c802511ba0894423874f001e1a8cc8080850d6a161416b82b503de191c58d87b501860afc15982c506da1c1453d82a90d5e20d2154c67511a64d52042c085056d066e02e802512b64fa4c0b85210cd2612c2cc86cf0e12003415b870305520aac1a2941f033606cca39421d84e2085a0dac01d0d7e13a43c881b50bdd073e2de85ff004a157c47d95c107420e7cadf81cf2b8e4de410e4371873a0fd219bc1f90c750cce31388ea85af153433b8678859b0b348f091c9059642c2166c33305ae0b32199d1c1059e42a2177c3bf07824892169c03f05050afe87090ef0772425215ec27d042d0ae632e8d5a850b0a140d58a14850b29446104087997a004c76b40318c8a19cc02b80310a4e246c47688ef11e64cc444b87d12c821414283808702ca14e4a74427580260dbc61d8c39187e30f42fc812a8473167c08e8544845317b457a421f9d9a004c6594199833254e210ec301056e14941bd973a8437097cb9d4217808214d20edc0c10bf621a49b884ff042d0746a67844e83731bd4315975e835f07d40fc80b883375df42f740bd84c259ba04cc38701322c6c5678011169202f44a7813b25ea23343e293b127962cc205ecb3901322c6c0088b490b662b3c0be81ae813302645a580bd070a2cc205ec5ff0882004405e8b4882c72ce456780bd1662066c0dc8ae50eb206ac20d8b43120a001c0b18753163221bc5a241b98eb2255c0f4814b157624120cdcacf02fa06e459c40bd96720094567817d017a066c0dccb1b0b6606be38b8b1b0aae1dc42fe81ab16862d144488382817b1dc456785fd035604ec05e8b1b0aae1c5c52c88c314ee2d0a05ec13b02ca16ec1f58771159e17f40d589570aba17fc2de8b09175a02f4c15812516464e44b5c82a309fa0e1c1c88b19033a12e45a1987b08022d041f39737168a076c2398749001606e4ada85cd0101066e2e083eb16721dc456785fd02fa255c2ff8bad03d22b943d28dc31a9a2d2c40b8b23124a0534c7182a30e2606743c684e10d820f9c0e8865880b317ec0608de12fea0494456855080831bfc0e880592aaa06bc02c837f06fa074402088890836066c0d740418436550c020421b80b20cbc0d7885f0846106c9d8837d03a20dfc2b48275004a1eec46882d2835f0164195832f065a0dfc1be8025012a06bc10d942d03d60874247815f072a2554a0f860c843b0204814421b80b207441bf837d111255543dd88d1004a5d8c440841d07ba11f44b0821393d626640efc6c3042506be02c832d06620dfc02091b50865016637c837d31d2086c0ef837f06fa0744012830503365d8c3dd88d1043a108c10f8669035e258402c421f8836087a10ec41b10f1086e0ef837f06fa009404a808131d225f2040c1890b9e04ec50b8013010221b20efc37d03be0104247847d06e2057a0f3c4552cf628020e8c3a703ce07441148331065a086c020821d0846258210ec37d004a08740f586ff02b108761be802503a208a40f38331065a086c020832b00260dfc0bc942b012a11ec23e8701021d074601281d10979086ebb1882d0e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x182c01b9073005e013a01bc025000a0a9c10b86ab005600dc925867512020e3489f4037800a010cb84402f804a0014153821705da43e47ec802f0206492c89f833513ea076407e402f804a00ac00282ed08b6027487c402d819200dc112402b80560a9c12380cc805700940158005005a00bc16c9270805f0094002802b048e00bc89f808320e643e408183210082260a016c247042d00ae012802f227e091c00292870056014c8398055020e096c1588079255e0b84187865f145649c41e4917f03e2027c9cb9295005a02da029c247012a00140159555004a067c1238005005601241ad9287005e1b447ec8053255e094492580630a9224c4ba54053804a067c1238005005601241ad8fd90cbe05bc308402b804a00140159073008600bc89f928721f20414123805700ea030cb9e83ad079245fc94a80530026026404791e080a704640f98033020a01e404d93690fb21fdc3d9813900a605fc0464075804a0014017913f250e43e4082802b20e6015c32f92af271a492c03180718422478202bc02521f24a1c1b481de80570094017913f250e43e408282b7062e091c00286d100aa096c127802b255e492c32f867d113e623c515805704420da43af800b2cfe61241c34057804a45fc123802f227e43e404d800503ea1b444c1855f05360fd402b83c907fe174a02bc025254a01e494a81f302321ec43f180ed0392079c2aa8d58805f00941238005005e41cc02b8071250e06fc15b4071804a0014017907300ae43e4123807100ea09a4925821705b249c4355809d063a0a444218887019e4ddc95240cf804a261203ac025005e41cc002805721f200ac12392af04a6492c19a9317282e101c15a92710c4a4a9494a846124d207c4355809d2e7a0c7c58b8295143e45fc03a80b7929620f202bc025048e015c9438083842e0bb202bc025048e096c12792af2496197c36e806911aa59fa017c005048e010c0679726800b0094912802f000a015c839805f0106268418080ab065e03ea041c2472dd5015e012825904aa092c0414005804a00bc00289a100ae57448394057804a02dc9258005134263a402b40b7804a001401783c70171015e012800513424a1c912931526fe02da002c02523c2009408a9073005e049c099830100e204ec002924b00ae1f1c3519363254a0c8c1168837110e1d2449092ae800b009435f88b701563f64c7087d5000a18249f64071804a19d43388070827700941558025022a41cc912837510562364325802f02660c0405581270d2203ec293938f00164aa439c92b682670094093811520e600bc912886b016e0b6c410927105920f149254127804a0c1408a9073005e0cd49259649065e20dc44392710d560ce49528921055504560128114819f00944534083a50e01c695782692495013e4728af4805f009489f8127250e07b48398107244a09540178055009e01c40bf82b30106492c3e58823040602da038c025227e049c94381ed20e6041c9128255005e013c05c80a70276033c03892a90cae080c92582e50f8600948bf81332d722c6a101c025024e4a1c89f81ed20e6013c05c807125520f64957867d04da054c32d87650d41033e012928704aa033c05bc02506ea081405b92ae83db00940939287009e48940f6805300c6492c12488b5105e208c132820525524784068987b09e24abc95b917f05de080a132c025007e201c05c41ed809e049c368870305025baa093c025009e049c83981ed04c9099e224924a84cb19742c641ed804a049c15e9072824f0094027913f244a63a401282db24e24e5c41e930906ea0aaa05bc0d12551013e012913f13421c040128301134248947ec92af009e091c12c824d20e602dc925404f804a013c95492af0ce2489432590f9024e41cc2938874824f009418089a11fb2049c13380b78656596c05b8720824f009491292af21f200d44d0924b2c7620bc41182bd298d013e01292af1342013c839811584fa03348f0404f804a48944d08259009e1f243e59331104658ec1ba924b04ca085a027c02521f2040c03c922504b20154325809b13422a2c0bf804f22fe04549258265042e0afa08ac035013607b4b1d82e5105e049c3d8404f804a489412c90f9151605fc0818055006a01e4325809b03da013c2bb82c1249658ec172882f075a04543d842c1804a489412c90f9151605fc081809b134209940a982bf90fa173a15ac3c90a8105463f982e0822b04540a842b3849e015c189838e8563009412d8255255e1fcc91242ab8e024aba153c02523c109fe01292af05ee08963fd92a8837f0094127825b2496467495740bd808602f4130862504410116012821508fa06fc1ae801100261e3c0ef98e90bfa3cc402285e10eda1ddc30682a706d609fc36786fb044a1984aea880d07123b34769872f1a4d09fe01280070bc20cdc00982b7134221141f3819b0c5611e2022c02531d2004c0ef821508fa0d7413f82b713420aa43cf8703008a1fec3ff88d121ea163c4a142a98dce1f9213fd8e9042a11f400981df04fd0a9e00980991692058c0f5427f804a3ccc1ae80110f1e089446785910c120b1a112c0250de243ec37d90f70ce2178c86986650ff61aac18686cf11a243d436d97231286240c87e836b11e24e3a0dfc2150022004c2e285bd13d617dc23e8219037e2fdc5fa812b17e5) (ReplayFast.packedGroup 6 0x5752133c02504f509960128f3084c70094866425d804a3cca129c02521f9091601292a2845f0094879422d804a4912113c02521e9089601292a0844300949414219804a43ea10ac0252301084e01291e28423009494b420f804a457a101c0251f1507ce01290ba83e3009491041ed804a46420f3c025207902e601280b883b3009484c41c7804a3d7a0dfc02522d106e60129182834300948bd417d804a454a0b7c0252525058e01291ce827700948b64139804a406a09ac025252104ce0128f78824f0094789411b804a119208ac02524f5043e012906c81db009494240eb804a4832067c0252009033601290a8819700948be40c9804a490205bc025234902be012904a815b00948e040a9804a4592051c0252051028601290e28137009482f4079804a447a038c025210d0186012846080bf009492d4057804a445202ac0252261014e199864c809700940d984d308cd011e2e281a0808b29fc00989d280631dd41d4402980520c94008811a80530c943d5875901322b3c014816302fa2c2410c8b1a805302645728b45159e2d0caa193b113061fbc59884c50bba206c0508a16803f00944624009804a004402280530052011c00489a1060200c432e4009804a011c014800900a6011400898e9258e197427d801f007e0a240759014808f009401486e30dbe00240298045002207d4023865d0b4e081c10683f9033a13542b0804b056e4b1c2a380a50a6617fc39a8d5900aa03ac26b84dd0745015601282772029012e00880b1015e17fc39a831b1ab200744c74047804a00a4029804500220014c748271056e1f8415487d301d6421c1679130805300940048053008a00a40fa81c7008e63a4025827300c225f2025c025008a014c014804731d207d40e38061056d011e32e8207041a36a43814029804a00240298045048e004400280550cba13ec17881af0e06268405c800b001a003c014804b008e18ac34a869b03724b1c01f824520de1e7c3cd8545202a41d481e904b0c9e2464b91989b05c9015601298e900be2682018c7e10552075c3e980ea801300940398053008a002437c81af00aa00c41f48057041e169c9d889a11076530a02bc0b107f2243430380ae80630094039800900aa1be40d7805700a6011400282830ff6555401887e10552163c10a8983159e0d7c0654031804a01cc14180b10dbe091c00885a7040e0fe42a2815f015e187c2ff81350e6a366492792ad00624aca02ac0250df206bc3718053008a0adc05c98e9258e151c41d80490b4e009c05283f909aa02a42b085ef0c12181c46b890d1355002602b8053008a091c3c780050e061974c74805f03ea09740e387fb00c201e402a807101fa07740044079804a4334161923880ab009402a858325564ac4939864f0a4e08ba038c0250b0d018601283090022116430480ad01fa03ac88a405f804a0c240088301027a13dc22c85ff0c125c8c05687c701d6075a02bc025008a004434d86f50e0206bc31581b90f361d342a28057134202e4c748547014e0a7c17883ab25721cc417e405784f20112029c025008a1b9c0cd80412ec61a5434d81af02d20e4426a80530f36015c2a2829b31d209e43a44045804a0044002805f00f20114373819b00825d8c184806100e2028c825923b010209542e291f90cbe1a84a52809a8147009433e967f0d4220ec32f874880e30094008807120be092481e865f08661a84a5285c5013719ec9e48b610765018604a858d0b8a0182038c025049e092c906888f085d0116012805f01fa00440758071202a3d1c03c80810b8a011489e82530426449203cc655013601d657a866b186d0116012805f01fa00440758071202a02042e28f470dea1c048a0913106c60114009844d224a11c4209896880c3009400886e703360c243a480430cbe0244030861080e3017c8b19625004a033488a405f8022017c2ac89870865017e0388011258e017c10b80790866008c430807507ad01e6963801128962aec2ff96650e02490c01285a3085e0f7c1ed810f01365ab403c90fc8137004c041c7ab188101e61148c3680bf009403892c700220adc4d083cf00be01d421985a307b610ba03ad3b10c663772038c0112ec6148c2194057804a02e415b83551076098cb3f4053804a0d0c41f82b680573b245a18d211d7e36fc5fa4005804a00ac00292b500ae0e1c373805280af00ac00987a715b600448bb4053804a00ac04c80fd0fde44fa027c09906be260a017c035298d00ae012802b250e001495a802f20e6041c084913f21f200de01280a301a64b1c0248347017100be012802f007e00acc74858d04ee13ea017c02500564a1c00292b521f20adc08283d1227d00b601289888057009400286f925690016012802d20e600bc943802b021243e4083913f0146001402480d2805700940169073000a00ac13c825f04fe492a015c02b009d00b60028277005a0014021888a805b0094017802d056e099c012913f250e49c418686ab0056001436882270cea0d544808277006d00b6012802f250e00ac002805305c243e402b924b0cea09dc038913f2bea041404d882f0fae00b2038c02500be01c202bc00500860984b834053805e00143ff955e806f0fbc577402f800a00bc10e82d8805f0094002927104e200ba016c0250056001457a8013005900be01282a70056)) (q (ReplayFast.packedGroup 6 0x124401781771076163400f84232cfd00be107813b038e095412481390152110c211802e80f317c495c40678026034405a815f1af235ec2e1805d00ce01d42358d7e80eb17fc82786fb05d608c2032c00300ca004448e406580ca01d400889e480eb006403280030b1a0104014807f06de1bec0804065993200440018c3700ca01fc1c3406580321bec00c80030b1a1d94145402f807e5a8a00cc05d00060134020815f003200bc22386cd00ca02ec2af826700ce170c3b58075085a151c9c282c925e221cc2c6819505ca447203ac0410de209b2033c4910d79019601786cd0032111c2e1876b30960104001804d002201942118067301a18c40c882b100ea05b42d181990ab1019e2ff869728960ac403a4065805e1b3400c84470b861dacc258041000601341828011085a0fac03283810bfe031437482b101021c843378463013658cc05740658e260104c06870900ca02541584065805201d4231891d031e35fc5cc8d7b0c4635ca017c003009a0104008815f04e602e4381806705320d1417892b92b3a0ac411280748007013434f805d005e013402080890856000c075805d0b861a7c0af8019088e1dac03c83810dd208d4032828280f305540c2813b076a0452001c089084201742e1869f048e01340af80190eb201e400183b5007200bc22386cd0ed60214c36818505da2c22042c30502de192ca63882b10462364426832926aa4e940648211069604d2001c0790d3e0104044805d0b86013400880190eb200a4042802f088e1b2c366876b04160bb4b96800302aa0b9c0528575175a0b442f78a0f03aa0aaa001c003019500be020827301721c0c15b834105a5000e12380030de20852001c64b00064d540df88ef05d2208c01781d8810b0fcc0f5817c80f31a7c020808900ba170c02680110032034c1398267010a07cc223855f01621dacb9682030052030c082807903da182442c40d38022057c052820f01a627740bb40d3841e004c3d38b7b13ba5f42061c1eb03d9029617392b881130c6434f8067048e0134020830502be1d6405d842b086e157c133808910e6030c41e88392612212c99180a5075e0eec10280e28187099c06183af0776034c0719323109e23c4077937b230e4614001916a81df4a7494f864b26a9038e8b7937b24f9034e32b82051056208c46c884d2646034c34786170ce20a3c93140d3a2e24dec93f40c3814a030c27788a101a648c49058649051e185c34740d3ad2e481c324935481874814b4b922c814b099c9099201242e1aac338828f107a23c4347864910e64842044c6f100cf013402080b90632157c05d40038c964d5447688ef1072208c0448003298d01461ff853f04850136028805d0032170c02685ff0b021a7c2d383810d390136028805d00820044026952500861c0c06185a70b1a02544f1888b084609f42ac855f068a274405d80ef00e901362e1805100ba010400c80671b9e05542f8861d009a034c013827d02d6157c0ee85ad043619ec15d40678a22170c028805d0082004400c875900ce091c34f820d0b4e1084381869d0dca1b8401485610e8a10ac3b5825f03f61c2408782ed01c602ec15582a9014a1824299410f860a51cc17780bb021d019e28885c300a20174020801102be019c2d2873b0e8a1d2c0ee8231052a09f415987030d0e029436886e10b46547401b8547107600a430483510a66128c3b6829b053e09142428274853f057c24282751af90a6e368802902be01d4122827500261e9c1b7829f197d09d61678797126624d449b92eb117a4f0cbfc8c211a4a126c68f4245934608b603f828a80eb1954231807483bb014402e80190536157c170874f0d32086a033c5c300a20174020815f0032077414d855f05320b8410d86990d260fd405d856100520aac0338343044b0fec116421b80821c0c1a3802901760aaa0eec231052a1daa028c05d0d9a0144061822480a3170c02e822b0d9a01042ff8bad00a21604bf086f1087e10ac1f9821b06aa07741a9422585fa017417a8041044a5cbc005800d009a09142d1802901f20aaa122c2fd044a5cbc026822d02bd019e03382aa845b010401480810272026c13a8176844b017428885c304560bd43668019088e010418280110eb2091c34f820d085610843b5815504be4fa4180810f01c60aac014410f93a21394122822d044a043c324897a86030bb4164947285fb170c02e822b0d9a006422380bb05fa1a7c21582ed0ed62c24a3993e905910bf60af932d07e212440af82f70022121448e802900fe01044c68c9f0be613fc831812b19390bde242897e85df157c16442ed89a6157c256818e810b1b2c04242e58ac218c44709034838728840e14025804a178a166c02505990216012808485af009416b41af804a06ba080c02502010b1e01282c685b700943a4428b804a0a2a0ebc02503ad0b460128326859f00944ba42c9804a1ada162c02512c5063e012818e858700942e842c1804a569a15fc0250605006e012801a857b009447d42b7804a13ea159c02509b50ac601288ca855700942c742a9804a235a153c02513310a7e01296ee852b00941874231804a08c2148c0250ecd0a06012863481df0094077427f804a54a20abc02502ad09f601282b6846f009411b427b804a408a13bc02525f909ce01289a084db00944fe4269804a) (q (ReplayFast.packedGroup 6 0x11676685fb1da601d402c80991dad00de02380132a860e1c02380131d9a010401b95431db603040258ed3008a349c26983570abe63a4876879521c9012e02380131d9a012c69380451da5012e06e804700263b3426993b717f63b4c025853127e2536c03a404b81821f9c0898074808b5fd4a194037806e63a402380131d9a031c020844b014100de02380131d9a3b4c37280410abe1b440228b4901825db469381b309a6012c15e877b09861ba405c827d006e15cc0354047994200ae009954312bd0026042802300ea00ac2de85ff0bfa011c69087271a4614c40048d110ef2550c16e80fd0fde01c4b6987892a61002623f9565144e0022023c02300562c240148085002201d40d2804700b23b342ca8e7f0ea60a4c3fc40478052021476480c1008e4ec4bb18ea131563862023c085004600ac58485ff175a11b40ca8a75005217fc2ae96b927225cdc4ee87fb0cce002c0068025033a03e420a84e11d42010423f82aa80570214008802300ea00ac01481eb008e06940368ed31d923b44294815f161e232497b904700bd01b601483c3002201b404387b50b2a369c741807f011101b6014801101323b342ca8e7f27621d4c38b8e9f094236dc3b8830b0011011e008804680570214008802300ea00ac023cd271a421c9c691956f1a4900ae0148085002201d40d2802b1da63b2476880c109fe2c3c4639464805700a404283c3002201d40158ed701323b32015c0750a2e021401481a50786008c2ca8dbf0056369c2458de1013201cc0ae8125008e2122015c02900ea00ac73f94110ea601b204cc0c12fea13fc54240858046021403a4089883e0192042cc9b193a14c428b8c2100223284567972b0b2a230463f881f27625d8c6458dd518bd017e21280648047021402f81ab0106004423f80231da63b34298809900121b04543404f8a62155c2d884ff11220502011c05f010a11fc0d58083009e02242de85ff01320024360946100463a045538e7e8113013c02f808508fe06ac0418075011239fc3da87af052d0226008808906b22c3c466881328ea0262027c05f010a11fc3b881ab0bfa020c00880750152013c04483590aae2c3c46188cd11221f145fb958101310226008944b0ab2148c2f092c701320024ba080c10df61d34b868268809f11fc21b8a330f6a3b2438b860101122fd4a2585590a46178470b80092e821bfc97c874d0ea2013c37440a980be021423f8771035617f404180750b7a17fca25809900121b04a30843f0e261e344958811100a51d4ac08bf480bf020c00880751942326c64e805f18fe02a42ff944b01322dbc03e851d0ffa4fc4b6980dd105a209a054cca10e7a1dcc64f8643031a230c0b293f116de1764b69405f8106327464d8011194201d43d78ddd070a1b4449d89ea809f0a1c02f8361009d021603a8883144a004436c8085191602a45f3807d1916004436c8e9f1d42030419d89eb070a39bc2ea80dd105a267a054c07503d23a7c7508bad018255bc751408591060212052cc9b090e2fd204bc07f00c9022609781650e7a061a042c0110f561b62041c7ab0022004c65c807501061b6400984750ee2145c56c800919661b0429880851172522408b96d30da231a406e84df079502162fc88af124a14f43c684fd09fe1c4c8278cbc8107004c56c894f16f2550c9d8828918d2321c06e83670ae101d6041801100ea1eac4cb4083810601d40098cac81071e9c03aca17010a3b1c4d38c991d7e03040448ec300ea347c0418305012e392409b80a517e6156417b8499258e0762052c0891d86326404b8e49026e05fc0aa80a51cfa10840c4809505ee04e2052c0971c9202249e38ec2812f02140448ec31d8e020c2148bf30b6a10742138e7d10520192044c5ff00ea347ca258bf301120214763876f01061e94762841d1346109c73e820100c902260428ec701063264724812d05ee3afc4d180c101ce1b5c280959a810b01d468f8c991d7e268c2fd80c1010a3b0c2ab808917e6253c74e84a503561dc400486c1269d022664c80851d863afc0608011132e01d468f92f514be233417b84a50f8a392435393cb1cf9021675f89a30a6201d468f8c990aba17fc13b8e9d094a002436089e0810738540428bf30106347c64c8a6d00820224763801109be550c3738097033a50e44cb8e9d0c4e178418a82391d85022675f80831a3e268c64c8085168203042fe87a50ede3b1400180891d3a12940d595651012109c4488189012a049a044c0031d7e2d045f98c9914da134c0d9841d1cfa02247618f7f28f6053c0a385ab0e6d02260b28003018217f40978427031252743c38862810b020c68f85231d8e1e940338ec48107285c03acc991d7e33644d140678852000a032c0670026019457a80750bfa35ec11487a51b0235f46bc85530b72020c78b833b0c7a13f46bf89cd0005020e0098af50622039c46087f104526372040c12f03b501d6033801315ea01d4664801308a501d603380131af235ec5cc81e9175a15646bf80dd1afa16c427f96d30a6206d2032c067002635e46bd8d83002236046be822915ea55bc6bf805919920e140324067986e592c61b8011010501962ff944b086501368e680e9229d00be01f804304e50066c7482668007006402682db0032000c026804100ca03442e1805d00ea01e4033801302be) (ReplayFast.packedGroup 6 0x30c7648cdf005100260148047008a0c1400980c300421fbc30281a501423b440678e4d01da00245fb94d927de205c3c081c11d91002620d800881db0024023830501fa004c3f7925700ad033e0d2875d0922518c2c594d6814300a40238045060a03f400987ef001217fc0508bf7083639342488057019e3b5400884d1028a05c2067c047008a030c0d28013316a205c40594751d9102862de85ff008e05fca394047808a002401180af008e1e9420e8014810f004c0504047808a011c0148013134a01d47268bf71d9203040408ed10a56145424880ce808f011400483050026523c0f481d308462eb42ac8ec9258e00a476887350ade126406082a6808b00a403a8087002a03fc0768cd9008a03043d28013008e55bc52684f91db1021e07680090052039c060842100ca0d94014808700ea0434a3396d281db00a400980ff1d9e002403a831111821fc43d280150842044403240098026002408581130052004c07681e90bfa043c73f8e870f4a5c5c00a88b927ce0494741410f822600a4009810f1d9e1dbc2768935117a04aa087c10b01da07a42fe81130052004c0878bad1db2045c45c8125818222bc972811589fe01d2087c76f2e2e502c27640ed8226045407681a7021e068a08ac1130052004c08a950b103622f408b8ecf0dae1dbc4ae4117822e01d208ac1130052069407380131cfe3a1c2fd85310dae1dbc49e98b0822701d408980ff015d044e01480130f1e3b24060810b060a044c0f494cd258e2eb4768856f2a5d044e0098ec901823a0426387410ede0c143f780c3034a5fcc0b3895d2ec22064189945e8217004c07f8115024e3b547408ec90ede05943a084c700ea16e40968ed1005203044d2810b0306558c092815f1efe560400a410b8ffa200c49787ed0f2e042c089412d80263b240408028824f03fc00981271cfe3b3c3a084c70ede1b5c3cb8935117a00a4095c31100e9049e08a8075008f00a40608046822b03fc0098bdb17fa02c45fb810f8ede37ac03a402d892600b2081c0c103a24b92080c5bd00fa14c434480ef11761fac45895170a86044c368828c81ff004c00440f98b2a01d2077c80107da53f40c040d7a31a407c083910c80ef145c03b40bb84d6449a045c419017501b62b986cd017100f64b2838b0455006605c826713be04040778003003210a43a780f90d26170c3b583cd0592018426994728033099c00180b91076040c2148305084e107403294a900321bec81a401984ce02e400c883b295201942e185470202111c1d68029048659fcb428631247a035c1d5871330f6021c01e9039207e40dc81d84ef087a1c6201ec06d20c641a482e9055007a1aac21e80fe80db01d42778257011601b424e41038852109c20e80652952007e1589327003d040647b82c281f3175c3a7837081df02e413398e90d9503b660e80131a0d03ae0bc85a10865026e05680a304b607e2038ce6f002631f2016d8e90059013e63280131c3100b60278071005a026c00282db052201d4293822705aa07c2027c21d009d032625481a280e3026c0278217000a01c4027402d809e026c002821731d200b4038c0cf05aa09c40f3402db1d2013c10b809b005a0324c74804f042e091c04d800501d61afc12e800501de1fec005800d027a0f3c3c882a5283a01c42ff85ef036606a2075c30506560cb4198832f04c608bc10c80710d4a19d4418963a819363a402782170052026c08180c904e2075c0ac832f26c61f8427b80ea8193026cc74804f005a085a04dc6ff009f63a401482ab009e09f43f0827301361c0c13c8086809f00a415580c904ce219c16d804e819300a42c8809b0df60b5c03a87fb0192149c08482268137026c067836d017e07fa064c09b019203b2077c7fb2a761ce40a940eb805202fc0fe81de81d3027c1f140e3867e034e17c802881a3070c0d840cb82da0312064c5270441031e0f6825703f103160b986208187348c0098c26816b010415c40b196e6004c5fa40af9976004c76a40a181420052054c5a30286052401340a193d61e9404bcca317fa020481640898f4a0052043c029012e01d2042c40509c5020e0fb81f5009d01b62508081097d01aeb9e800f044661741e483972122125a027d03505060192022c7a5034d00de0fb973902f601ba015c4290029008664880131d41005602280150056004c6348037096601ac03a821f15b2145c010977f035a059c027406b8056004c4af404f8db24ec464340378056004c615802312bd00ae5a48037005607a45fd8ca1043e030400a8e1d00ea0114023c0e708de045a015c045043e32845d680870bee005470e8075001204ac4878eda802b01140238ca100562d2400a8d271432087a00ac023002900ae0238ca10056133a025c047194217f401586d90ee206ac0278bad010d011e014802b0db2004c00a8045043e5ddc0418c2a808b32e40098ed2802b01144b08ca10bfa00ac36c81ab099e1dc410f8ed3070e03042c9855704ca021c2de85ff2f2e01d4a25801517f601f4093404592c22d2401bcd27008a3282015c0370056328476685fb008e349c7698b49009601d409580870b7a030426993b717f616e403e8f1709fa15ec09285790a620bec1e981ce809700ac6508ecd008e349c769853109a64edc5fd85e10bfe063c76b812f05f5011e0158ca11692)))) (q (q (ReplayFast.packedGroup 6 0x18940198047007700ec12d8502808f18a43128050807746a4127902e8067003c1238033077a16fc01a83bf02bd00d605b825103f100ce0cb937a801f091c05691c7001e18648d0824d231a292c02191cd00660f24b9780b28067471c0078619234200cc182824d231a292c8e68247007600d433288db045500d60078619238e00d48d0403ba37e02b406891af058202cc5108665214a5cf404e85e5229d00ce126918d1496473402180ad048e00ec01a8a210cca5cbc852973d075a0f248a791bf0582046401981bb14b621743de813f0aca27140264035849a00d48c6403b85c600d6525921c801f471c0568247001e00e48df804707d610142058061238610e401092c900760bfc8c680632c8a5484038803503160b1a01ac0ad075e10e417490a5096a00d400481bb2f521d0c8a7882107be2154b2191cc80e31124139403b815a0b8cb5091c907ee034c525803a808f003c05682472cb608f4b3282ff01a6002c510985d239200ee3c591cc8073091c1ff81172cb60bfa007cf73048e003c01c83ff07924cb4216842f0ca203aa01cc0ad237e00e40108107087210148e14039808e453c05691bf0762003c123803900760af42af8349011a47240af803f8f160f748e6403b817a1eec0754039886e453c8df8119015a0ec412383eb080a216c15e885d0f760abc3de91c5009a00ec249813e801f011c0fb91c7015a0bfc031800f07fe10148df8061014210e401082bd05420b1c01f81b7008a009a007d14f015a46341dd803900c63dcc123966f2d0a18c48e5807101d20eac00781212766587c0cf843281d34634182843701d2157c3ce81ee81d303448d797a9270e5a5a038c247229e02b48c683bb007246fc08c8107086e01c419e834901a246bc0749110820f46fc0568247004200f421c833d2385011e123804705fe018c4424047815a220408383ff080a46fc8e182bd008d041eb9e862507b64cb4b3780eb8e3a01d2059c78b239102360fb82f501a6018c0218281058a06dc2f580b3004e0e6c046405381d601840688053004213341a481072cde1894341810b0892099a085c06303ee010c16281b70bd611240598027132201aa083c0d301360bfc024985d14420416819825b23e603c63c591f081d701840298021099a0b24b3880cb1e12110ca088432819700a403f8074818b1bec05c405380c210dc029408580c2014e202803d80c20bcc01e802100a6015c21e910e80a700f4030802105820214029827a810b0084b3880852fe207e2042d67100c62ed40fb844901a2099c0218a4b010a428c04fc10500510216010843d013e084c078878f09ca032c07580c4807b01845da80d100420b040b191b123ae00f41a69113010a027c0298107272e08ec81390a7108204143ee985f110a4542030c23700c20082083c0530892409a042d113237e1014b37902700a7041c014403d801a46c48df8021046e0d3488980d1007a101411f403d813e1a0433e91d723a603c43c78084801b003419f820930ed00360108163007a014c8e9800d23a201be19e80ba80a7014c01ec03d00c9014e137899505b500f68df902701a60954029918e801b128c11b843708fa10e40378065007a0b648c7800d04b2409a006c32b1eea018cb2e965b275a1a14156800d10ee022e0cf808c80df10dc23e865d007b01bc21c91bf094608dc21b808b0466019412d8257204e463c525803d23b21e2c8ea408b887246fc251823706820cfc21b808b00ca096c813966f0d0603e2045d1bf060a13ac23e824701160dca037c439237e13ac2518237086e11f403789130216022e135825f109e409c4d4918e80df10e48df8f75081a102c045806500de096c12b9027231e018c0cf80430125022e21b808a8217244c40a824700120dca07cc43708fe11d463f84b109761e8c0f18c208143479c8c98257238501c615e8061065621ec163404b881a0ffc202840b2956445c43b85e902663dd408d80478872008603885bd0bfe00a4010810f009601d403e85b9014200542fc804719160024060812b1e2e4d7c0014047808e049a050c0470f4a0282038c10f0052011c050804b025e1e9c645808100e9011e023802880b71cd40dc404780220054025817f025a03e4023899d25ea23343e293cb02b601c42848064808f16f42ff8047025a002409580f909be05a402d9461033503e60968011009605fc08581eb175a004c025817f133a1cfc9f7404b81f2012c050812b001204b66458011021b1eac00a40f9821a008402580a10022005401497630a4601c407c810a809701d408680210a2e04b4087813503d21e94033804a826b04d4038878f0052042c4e888be825b04ac004812c826b04343d38c8b001204ac3b7810f004204d40978557027213641fd4139991617ec014810b050a1cba09ac10d1916002409580470052016468881e9029504be64980131d4504b63d38c8a825731740098e0c824f1e9c05041258b6222ca081c5fb0205048e1308548813317ec04c40e38656038a068c0d131d500f6332803c822f097c15a405380a60b82089c7ab1d9d044632f8a2a821f3a7c0098c8e821b2f9c0098b6c821728b468840ff97ee004c5ba40ed9d9e004c65a40cf925a2ff2061ce8700263222050cea70026325a023ca57002626da00dc1af003501160ba81228013002402380450026) (q (ReplayFast.packedGroup 6 0x7ac012807500fa02040178013175a3b42017c029000a004c6d38bad1a4900960098ec9005200140bf81eb002634840b081a5004a336c40c8801005e2eb43da402f800a004c6908161002a00a4b26806502fe1064052402b80263b22012c0750b7200a40028011002634840068ecf034a009473f87bf00350096014807d000a05fc0f58427005e02540514023a7620082002c005005100660048013177e386c0408e16800b00140f48019008203642e2842502da03cc2ac83fb01ea0d0c05495d10122010c0124019800a07a45d680090026385c70d80c10056005c0098009006e385a002c019002a00142fe80230072010406c8035039a00ca01ac013004600d402080d9039a1e947434035808203642fe80130f4a073476a8035022500e60048013177e385c7028017006b03042dd85ff00ea560403e851710064bdc080852c800b0054011800900260d640028bbf069e3812002c359002a004c38b8035092602fc3fa98e917ea094c3638637000900d61ac8015002600d4010831517ea03fc0608037aade01d201ac0410abe01b403a804101b20e4404340338f4a033a00cc033084e019401b872d006a1d94020802d084e01941ee82b1003211fc2af8020806f004c00d8009006e2efc01a807b115201d201bc03700ea01fc37d828a806f010401685c30ed6020c223822d00e900d6009801b00122efc70b8e1b022a040a019c4270129008e20e8022805f124c23f802e8047008c01480150836004cbb185fd0f4a2ff476a80ed0b76030403a809700fa0d6478b84fd2a79008e00480130046597a017c80f0041006e00b80030052006c07f85c31d9201d4040807d1da23dfc2ff872d029e109c2bc80950a1e0a2c01686cc804f006c07f81c903d62eb403a8ed101023b2200ec3ad0005006e03380178012013a007c0d304ce02ac007827300022544032400f867e01a407d400d9c2e002464d4001801e006c00b82470002034400680ad003a0a5401f91c8803b1bec007400d801e006c006824f003a1bec8d5401d801a003c00d8017000202dc12380d10d820a541ee878b2359006e123800101a2003c37d80b9052a09f43078589004d0006006800f048e000400d8151003a028c8128ffd059608ac013c59b014500760008247001e003400d8151003a4684850810900510076123800f001a000400d8151049e007437d82cc803b0004006801b0456007200dc96d002f005c125824f2319005e0068bb723410006000800f0df60b6c01795ce8003003ca92824702a2044400b8001004e010c1ad801a804f1ffc3b4819f0861006ea9280430cbe55a435087630852260404940019ee600047954017801e091c16f9524801b003c12380171326005c123800f0036034c0a8800d008e01840298a4e8037006c010800f0cfa091c4c5919d2f8e09b499e401b802e003c1238437004e467400d4027886e005c007824701a6054400dc0470109003600b8247001a006c0698a21003b47243c480ac8037003c00b867d048e46743d4804700c100360568017001e19f4123967100c659743ff9525101e008400e815122ba071400d91c30732003200ec0ad235e0b0421d840f2385005e00e80ad001e19f4123845100664674013889f2386079400b800d0abe59740659024802f0ffcaf98243047e078400b84110e4623f43d14033818a003a00ec00f018a003c16d8247001e19f4053801d2b6e090a00ec033067a00d4123800f233a00dc01480d705520ffc00e403784de003a019c0a7048e003c33e8032806b003c013855f0cfa091c0538033ab6e0902013c00f0df607ba00ec255001a40aa007c00f003a00cc6278027003a099c17f800f00661124627403384a209248cb4027801e007406382ff048e018c013803300de028401a800d067e02acc4393ed01ed00d61238033003a0bfc0318073001e031c05084eb001a157cad2965b2cba5914a908685096a012c00485af033e013c6758bbf313e00a2006c02108720032019c00f003a031c17f8247077a036c1ff80390d061a0405098870abe03e40104027801e0dac014401d848e00cc01a801d1442199401380d1114a236c0694027848e08ac0308405080e023401e401d807600d4019800f048e012400e82e100c2014c05d401d809200ec01a8033048e09f402280cd00a2596cb2e86250266018c02181f5081a102c013801d006e0134b0f81b700d50146007833f013e015a026d3ad0559009e0998063008607d401382990116048a022c27d00c6010c52581f500a210140228027053a0132028c27d1496596c2af833d0099011613e80630086292c0fa80510abe06dcb2e80450c4a5cf2028c40504fa0136010800d087247ac3c591e8809300d400782470136012413e80e301a6621c99e83f70c5e4fb4c3b4049848e0124c2e81048077091c06882cd014e012406a4035801e00cc01a803b1496013402840358076292c0288043006a091c51086652e5e5cf446d83ad0b7e08ac0388251215e46e48e9809d060e10f42f24071a34642848cf8705023202740dd843d0726217442a87dd10fe617c1b784948067003c12383c9008e00ec525804300a215a4b97803280a346b412891f2808f0f241ff8047121500ce1e4800f048e00cc13e804d0a820ffc2af85d2809b00d4078803504a21e2c8d54033848e0f2400780490446) (ReplayFast.packedGroup 5 0x2ebc061402f8fd65eba010d543004100b6287850d0cce17fc2de8bad0516354c0c98094805700543d28961001900060008826804f000425a40258002237a00fc001193900760008c7e8037000465f40198002326a00bc00118d5004e0008c9e801f00045b7400d8002328a005c001137d002600089ba800f000462f40059842000600585fd000a17fc2de800102be12443068029001e005400680071612002402086e72a865d8c08e8031074a1ccc0ab87fb209d00260048013002e016467540078002001c2ff802928962184a1c8038801f17fc01480c100ea00040af80090026006c001805919d6512c08f8bbe801b00040af85ff092200a4060807500261e9476a8059034e512c08f8bfc8017007c009800d0002392c00e8015000e550cbb19439004239fc6a68d20800b00040af84910016003c002800102be0024009801f0e6a006c00180191c3600a42ab813701820ddc0ec8ceb0be2187407d85588017003c002801f0016094c0608028801700040af80090026365c38f800a803f0004009800d01da000c044400f800a00040af8013002200546cb873504a6003c01480c1001a1ed429185b30eba3482007c00100221cd40af815504fe003a002c00102be004c002815502ee003c00c80150e36016a00cc0290002000c00c8074801f0004004801306b2002e0018e1a800b00a4005800f000a21442ac400f80ea002c000815f026e0024009827f0e6a5c7400181a109fe385a005c00100f100160098a310afa3b42000c001005263a405f8493005a001404780cc800301d400480130002091c05a80270bfe16f4002802b004e5ae42de85ff0546000410380050a1e56c49c5800f084a07aa000c0270bfe16f42ae80050012004c0328025000207ac51c8799029a0054151850f01b2002c30795b12716099c20d87a5003e11fc010855f082a067470f4025804e17fc2de8005004a00ae0a69472804b0d740328029004a009c7bf801523ee010400b4025800a00240098ceb0082009c002802500262e1c51c80150b7a17fc3cc814d05461094032868b005201fc690850f018256c415f938b1299009e0128029000a004c0138b871a4a348c69080c1067601fc02f4027804e005401780650d1600a403f80050012004c01987170a5e00ac70b8595287e39fc451880f2ec60324c01403380261ed46d38ed0805f0094014842500262fe4058809901fd009e213802f0012004c013841d1c09009e0328033005201fc0098da7004d00ce012801300ce2fd2017c011005200bc0d2801300561ed46f38ece805f059c0148013005e072c013402f80220094009842917f90096014800502fe))) (q (ReplayFast.packedGroup 3 0x7c00c85312da62304018881f002600ac51c8003000e009c36b9842804b005c00f80190a6207240128bad00ea004c01896d2805f01d400dc017003e006429880292da601f445d8031002616f42ff80ee802f04343d38029002202bc01780cf002e03740728559034d005e03a80110f4e00bc06780ed005202bc29896d311821fc4018801b175a28e40f4815f00060174aa08485002e03f403283670cba0152018d3f109fe16c40a0402f80ea00a43d38011015e170c03e8031003617fc0168003002e03bc073802e805b1cb47bf904f084e053ca9d802c806300a43d38011015e145c0768a111252057c455841d0f8a) (q (ReplayFast.packedGroup 2 0x5d8c00e873d0012003c291800501ca059c25d80768013000c00b801f005236fc00d800501ba20b2001c0170016002400c801f0052003401380dd0002039406f80e1008200142ac800f00ea01f42dc802b000617e4016801309fe13d40de81250ada04c409486d30da9009e03a8017005e003c0128005001a) (ReplayFast.packedGroup 1 0x1d40018011002a005c00f80190052002400080072da6006c460800f103e009400285951baa008c00e40098006004400a85b7002e006400f80290042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38023 : (runProg 6 (evenMask 217) (s38023,get4 s38023 0) p38023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6583 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h92 h96 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u120 (R u112 (R u104 Z2083 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2089 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2092 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2095 104) 112) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,Z6718,(R u1 Z3 1)⟩,⟨Z904,Z4256,Z7411,Z904⟩,⟨(R u92 Z1389 92),(R Z5028 u100 100),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5518,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z161,Z3601,(R Z6885 u16 16),Z161⟩,⟨(R u92 Z1035 92),(R Z4580 u96 96),Z7652,(R u92 Z1035 92)⟩,⟨Z1530,(R (R Z5130 u78 78) u102 102),Z1530,Z1530⟩,⟨(R u113 Z2614 113),(R (R Z5665 u96 96) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3818,Z7018,(R Z352 u103 103)⟩,⟨Z1146,(R Z4800 u72 72),Z1146,Z1146⟩,⟨Z1743,Z5244,Z1743,Z1743⟩,⟨(R u120 (R u104 Z2885 104) 120),Z5895,(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4064,Z7262,(R (R Z586 u16 16) u28 28)⟩,⟨(R u120 Z1240 120),Z4923,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2206,(R Z5379 u96 96),Z2206,Z2206⟩,⟨(R u62 Z3165 62),(R Z6282 u16 16),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R Z6765 u16 16),(R u65 Z30 65)⟩,⟨Z932,Z4380,Z7454,Z932⟩,⟨(R u92 Z1448 92),(R (R Z5063 u78 78) u96 96),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u49 Z2502 49),(R Z5556 u100 100),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3649,(R Z6918 u16 16),(R u1 Z213 1)⟩,⟨Z1082,(R Z4652 u103 103),Z7769,Z1082⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z5154 u78 78) u96 96),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R Z2678 u100 100),(R (R Z5710 u96 96) u103 103),(R Z2678 u100 100),(R Z2678 u100 100)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,Z7078,(R u65 Z446 65)⟩,⟨Z1164,(R Z4826 u72 72),Z1164,Z1164⟩,⟨Z1840,(R (R Z5269 u96 96) u102 102),Z1840,Z1840⟩,⟨Z2970,Z6014,Z2970,Z2970⟩⟩,⟨⟨Z613,Z4120,(R Z7308 u16 16),Z613⟩,⟨Z1293,Z4946,Z1293,Z1293⟩,⟨(R u107 Z2230 107),Z5428,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3262 u111 111) u128 128),Z6367,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,Z6788,(R u65 Z63 65)⟩,⟨Z985,Z4470,Z7513,Z985⟩,⟨Z1478,(R Z5085 u78 78),Z1478,Z1478⟩,⟨(R u113 Z2521 113),(R Z5598 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,Z3688,Z6941,Z262⟩,⟨Z1104,(R (R Z4751 u72 72) u78 78),Z1104,Z1104⟩,⟨Z1587,(R Z5191 u78 78),Z1587,Z1587⟩,⟨Z2734,(R (R (R Z5754 u96 96) u100 100) u103 103),Z2734,Z2734⟩⟩,⟨⟨Z485,(R (R Z3979 u72 72) u78 78),Z7142,Z485⟩,⟨Z1187,(R (R (R Z4859 u72 72) u96 96) u100 100),Z1187,Z1187⟩,⟨(R Z1966 u40 40),Z5302,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u43 Z3018 43),Z6118,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4152 u78 78) u96 96),(R Z7334 u16 16),(R Z693 u16 16)⟩,⟨Z1327,(R Z4971 u102 102),Z1327,Z1327⟩,⟨(R u107 Z2272 107),Z5453,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3328,Z6497,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,Z6821,(R u65 Z116 65)⟩,⟨Z1018,Z4532,Z7574,Z1018⟩,⟨Z1513,(R (R Z5106 u78 78) u100 100),Z1513,Z1513⟩,⟨(R u113 Z2553 113),(R Z5631 u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z307,Z3763,Z6971,Z307⟩,⟨Z1127,(R Z4772 u72 72),Z1127,Z1127⟩,⟨(R Z1619 u96 96),Z5219,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u120 Z2817 120),(R (R Z5795 u100 100) u102 102),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4024 u72 72) u103 103),Z7195,(R u43 Z519 43)⟩,⟨Z1204,(R Z4893 u72 72),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5339,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u92 Z3082 92),Z6202,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R Z773 u111 111),Z4206,(R Z7366 u16 16),(R Z773 u111 111)⟩,⟨Z1350,Z4996,Z1350,Z1350⟩,⟨(R u109 Z2316 109),(R Z5478 u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,Z6614,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z6724,(R u1 Z18 1)⟩,⟨Z908,(R Z4280 u100 100),Z7419,Z908⟩,⟨(R u92 Z1393 92),(R Z5036 u103 103),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u112 (R u104 Z2476 104) 112),Z5529,(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩⟩,⟨⟨Z166,Z3614,Z6897,Z166⟩,⟨Z1045,(R Z4600 u100 100),Z7657,Z1045⟩,⟨(R u62 Z1534 62),(R Z5137 u78 78),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨Z2628,(R Z5677 u100 100),Z2628,Z2628⟩⟩,⟨⟨Z365,Z3830,Z7039,Z365⟩,⟨Z1150,(R (R Z4804 u72 72) u100 100),Z1150,Z1150⟩,⟨Z1756,(R Z5251 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2924 113),(R Z5966 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4074,(R Z7293 u16 16),(R (R Z590 u16 16) u28 28)⟩,⟨Z1267,(R Z4928 u100 100),Z1267,Z1267⟩,⟨(R u43 Z2213 43),(R Z5391 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 (R u62 Z3173 62) 64),Z6306,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R Z6770 u16 16),Z35⟩,⟨Z941,(R Z4392 u102 102),Z7459,Z941⟩,⟨(R u92 Z1455 92),(R Z5067 u78 78),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u113 Z2508 113),(R Z5569 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3656,(R Z6923 u16 16),(R u65 Z227 65)⟩,⟨Z1091,Z4726,Z7778,Z1091⟩,⟨Z1575,(R (R Z5159 u78 78) u100 100),Z1575,Z1575⟩,⟨(R u49 Z2693 49),(R Z5722 u100 100),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z463,Z3877,Z7092,Z463⟩,⟨Z1173,(R Z4832 u72 72),Z1173,Z1173⟩,⟨(R Z1858 u40 40),(R Z5276 u96 96),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2986,(R Z6037 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u45 Z627 45),(R Z4130 u78 78),(R Z7315 u16 16),(R u45 Z627 45)⟩,⟨Z1305,Z4954,Z1305,Z1305⟩,⟨(R u107 Z2238 107),(R Z5434 u100 100),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3271 64),Z6386,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3543,Z6794,(R u65 Z67 65)⟩,⟨Z990,(R Z4476 u96 96),Z7534,Z990⟩,⟨Z1489,(R Z5090 u78 78),Z1489,Z1489⟩,⟨(R u49 Z2525 49),(R (R Z5608 u96 96) u100 100),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z268,Z3712,Z6946,Z268⟩,⟨Z1108,(R (R Z4755 u72 72) u78 78),Z1108,Z1108⟩,⟨Z1591,(R Z5198 u96 96),Z1591,Z1591⟩,⟨(R Z2757 u56 56),(R (R (R Z5761 u96 96) u102 102) u103 103),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z499,(R Z3988 u72 72),(R Z7173 u16 16),Z499⟩,⟨Z1191,(R (R Z4865 u72 72) u96 96),Z1191,Z1191⟩,⟨Z2015,Z5315,Z2015,Z2015⟩,⟨(R u107 Z3033 107),Z6138,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z724,(R (R Z4160 u78 78) u102 102),(R Z7339 u16 16),Z724⟩,⟨(R u92 Z1335 92),Z4979,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2297 45),Z5458,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3351,Z6518,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,Z6826,(R u65 Z126 65)⟩,⟨Z1022,Z4551,Z7584,Z1022⟩,⟨Z1517,(R Z5112 u78 78),Z1517,Z1517⟩,⟨(R u113 Z2557 113),Z5640,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z318,Z3773,Z6977,Z318⟩,⟨Z1131,(R Z4781 u72 72),Z1131,Z1131⟩,⟨(R Z1623 u96 96),Z5224,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨Z2828,(R Z5806 u100 100),Z2828,Z2828⟩⟩,⟨⟨(R u43 Z532 43),(R Z4039 u72 72),Z7218,(R u43 Z532 43)⟩,⟨Z1212,(R Z4906 u78 78),Z1212,Z1212⟩,⟨Z2174,Z5346,Z2174,Z2174⟩,⟨(R u92 Z3098 92),Z6222,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u112 Z810 112),(R Z4214 u96 96),(R Z7373 u16 16),(R u112 Z810 112)⟩,⟨Z1358,(R Z5003 u100 100),Z1358,Z1358⟩,⟨(R u109 Z2324 109),(R Z5487 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3393,Z6638,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R Z6732 u16 16),(R u65 Z22 65)⟩,⟨Z923,Z4320,Z7427,Z923⟩,⟨Z1401,Z5046,Z1401,Z1401⟩,⟨(R u49 Z2491 49),Z5539,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3619,Z6903,(R (R Z190 u72 72) u100 100)⟩,⟨Z1065,(R Z4628 u102 102),Z7697,Z1065⟩,⟨(R u62 Z1538 62),(R (R Z5141 u78 78) u103 103),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R Z2651 u56 56),(R Z5686 u102 102),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3849,(R Z7056 u16 16),(R (R Z378 u16 16) u40 40)⟩,⟨Z1154,(R Z4812 u72 72),Z1154,Z1154⟩,⟨(R Z1781 u100 100),(R Z5258 u96 96),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨Z2942,Z5986,Z2942,Z2942⟩⟩,⟨⟨(R u92 Z599 92),(R Z4086 u100 100),(R Z7298 u16 16),(R u92 Z599 92)⟩,⟨Z1278,Z4934,Z1278,Z1278⟩,⟨(R u43 Z2218 43),Z5405,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 Z3213 64),Z6330,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R Z6775 u16 16),(R u1 Z39 1)⟩,⟨Z962,(R Z4432 u96 96),Z7480,Z962⟩,⟨(R (R u92 Z1462 92) u96 96),(R Z5074 u78 78),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u113 Z2512 113),Z5585,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3674,(R Z6928 u16 16),(R u65 Z239 65)⟩,⟨Z1096,(R Z4737 u72 72),Z7788,Z1096⟩,⟨Z1579,(R (R Z5166 u78 78) u102 102),Z1579,Z1579⟩,⟨(R u113 Z2712 113),(R Z5731 u102 102),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z474,Z3881,Z7109,Z474⟩,⟨Z1178,(R (R Z4839 u72 72) u96 96),Z1178,Z1178⟩,⟨(R u45 Z1892 45),(R (R Z5285 u102 102) u103 103),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2993 u126 126),Z6065,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4138 u78 78),(R Z7321 u16 16),(R u109 Z659 109)⟩,⟨Z1313,(R Z4958 u102 102),Z1313,Z1313⟩,⟨(R u43 Z2244 43),Z5440,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3319,Z6406,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,Z6802,(R u65 Z71 65)⟩,⟨Z996,Z4490,Z7549,Z996⟩,⟨Z1497,(R (R Z5094 u78 78) u102 102),Z1497,Z1497⟩,⟨(R u49 Z2529 49),(R Z5614 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3719,Z6960,(R (R Z294 u72 72) u78 78)⟩,⟨Z1112,(R (R (R Z4759 u72 72) u78 78) u100 100),Z1112,Z1112⟩,⟨Z1611,Z5202,Z1611,Z1611⟩,⟨Z2787,(R (R Z5768 u96 96) u103 103),Z2787,Z2787⟩⟩,⟨⟨(R Z506 u78 78),(R Z3998 u72 72),(R Z7177 u16 16),(R Z506 u78 78)⟩,⟨Z1195,(R (R Z4875 u72 72) u100 100),Z1195,Z1195⟩,⟨(R Z2021 u40 40),(R Z5319 u102 102),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u107 Z3042 107),Z6158,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4168 u78 78),(R Z7345 u16 16),(R Z749 u16 16)⟩,⟨Z1342,(R Z4983 u102 102),Z1342,Z1342⟩,⟨(R u45 Z2301 45),(R (R Z5465 u96 96) u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3357,Z6574,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3578,Z6851,Z139⟩,⟨(R u92 Z1026 92),(R (R Z4558 u96 96) u102 102),Z7601,(R u92 Z1026 92)⟩,⟨Z1521,(R (R Z5117 u78 78) u96 96),Z1521,Z1521⟩,⟨(R u49 Z2576 49),(R Z5654 u100 100),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z324,Z3795,Z6983,Z324⟩,⟨Z1138,(R Z4786 u72 72),Z1138,Z1138⟩,⟨(R (R Z1646 u16 16) u28 28),Z5234,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z5822 u102 102) u103 103),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4047 u72 72),Z7233,(R u107 Z548 107)⟩,⟨Z1222,(R (R Z4912 u78 78) u100 100),Z1222,Z1222⟩,⟨Z2178,Z5362,Z2178,Z2178⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z6242 u16 16),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4228 u103 103),(R Z7388 u16 16),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1373,Z5011,Z1373,Z1373⟩,⟨Z2329,Z5498,Z2329,Z2329⟩,⟨Z3399,Z6678,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,Z6753,(R u65 Z26 65)⟩,⟨Z927,Z4328,Z7432,Z927⟩,⟨(R u92 Z1441 92),(R Z5059 u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u49 Z2496 49),(R (R Z5544 u96 96) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z194,Z3635,Z6908,Z194⟩,⟨Z1071,(R Z4640 u102 102),Z7703,Z1071⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R (R Z5148 u78 78) u96 96) u100 100),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u120 Z2665 120),Z5697,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R Z7064 u16 16),(R u1 Z414 1)⟩,⟨Z1159,(R (R Z4816 u72 72) u96 96),Z1159,Z1159⟩,⟨(R u43 Z1793 43),Z5262,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u62 Z2959 62),Z5997,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4094 u103 103),(R Z7303 u16 16),(R u92 Z607 92)⟩,⟨Z1284,(R Z4942 u96 96),Z1284,Z1284⟩,⟨(R u43 Z2225 43),(R Z5422 u100 100),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3252,Z6350,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,Z6781,(R u1 Z43 1)⟩,⟨Z980,Z4457,Z7492,Z980⟩,⟨Z1467,(R (R Z5079 u78 78) u100 100),Z1467,Z1467⟩,⟨(R u113 Z2516 113),(R Z5590 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z256,Z3682,Z6934,Z256⟩,⟨Z1100,(R (R Z4741 u72 72) u96 96),Z1100,Z1100⟩,⟨Z1583,(R (R Z5175 u78 78) u103 103),Z1583,Z1583⟩,⟨(R u113 Z2719 113),Z5740,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z480,Z3889,Z7137,Z480⟩,⟨Z1182,(R (R Z4849 u72 72) u96 96),Z1182,Z1182⟩,⟨Z1960,(R Z5292 u103 103),Z1960,Z1960⟩,⟨(R Z2998 u126 126),Z6094,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4148 u78 78),(R Z7327 u16 16),(R Z665 u78 78)⟩,⟨Z1317,Z4965,Z1317,Z1317⟩,⟨(R u43 Z2251 43),(R Z5445 u100 100),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3324,Z6430,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3557,Z6810,(R u1 Z99 1)⟩,⟨Z1005,(R Z4516 u96 96),Z7567,Z1005⟩,⟨Z1506,(R Z5102 u78 78),Z1506,Z1506⟩,⟨(R u113 Z2549 113),(R Z5622 u100 100),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3737,Z6966,(R (R Z298 u78 78) u102 102)⟩,⟨Z1122,(R (R Z4765 u72 72) u78 78),Z1122,Z1122⟩,⟨Z1615,Z5211,Z1615,Z1615⟩,⟨(R Z2808 u56 56),(R Z5778 u96 96),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4011 u72 72) u96 96),(R Z7184 u16 16),(R Z510 u78 78)⟩,⟨Z1199,(R (R Z4883 u72 72) u103 103),Z1199,Z1199⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5326,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3052,Z6178,Z3052,Z3052⟩⟩,⟨⟨Z755,(R Z4188 u78 78),(R Z7351 u16 16),Z755⟩,⟨(R u92 Z1346 92),Z4991,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2310 45),(R Z5472 u96 96),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3375,Z6586,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z151,Z3594,Z6874,Z151⟩,⟨(R u92 Z1030 92),(R Z4566 u96 96),Z7623,(R u92 Z1030 92)⟩,⟨(R u62 Z1526 62),(R Z5124 u78 78),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u113 Z2603 113),Z5660,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3811,Z7005,(R (R Z348 u72 72) u103 103)⟩,⟨Z1142,(R Z4793 u72 72),Z1142,Z1142⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5238 u100 100),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 (R u104 Z2876 104) 120),(R Z5840 u103 103),(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4054,Z7257,(R u107 Z557 107)⟩,⟨(R Z1227 u56 56),(R Z4918 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2202,(R (R Z5373 u96 96) u100 100),Z2202,Z2202⟩,⟨(R u109 Z3147 109),(R Z6258 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4243,Z7402,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1383 u28 28),(R Z5015 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5511 u96 96),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3417,Z6702,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3436,Z6720,(R u1 Z4 1)⟩,⟨Z905,Z4258,Z7414,Z905⟩,⟨(R u92 Z1390 92),(R Z5030 u102 102),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5521,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z162,Z3602,Z6886,Z162⟩,⟨Z1038,(R Z4586 u96 96),Z7653,Z1038⟩,⟨Z1531,(R (R Z5131 u78 78) u103 103),Z1531,Z1531⟩,⟨(R u113 Z2616 113),(R Z5666 u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z354,Z3821,Z7027,Z354⟩,⟨Z1147,(R Z4801 u72 72),Z1147,Z1147⟩,⟨Z1744,Z5246,Z1744,Z1744⟩,⟨(R (R u120 Z2888 120) u128 128),Z5953,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4066,Z7263,(R Z587 u16 16)⟩,⟨(R (R Z1248 u72 72) u96 96),Z4924,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u43 Z2210 43),(R Z5381 u96 96),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u62 Z3167 62),(R Z6286 u16 16),(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R Z6766 u16 16),(R u65 Z31 65)⟩,⟨Z933,(R Z4382 u96 96),Z7456,Z933⟩,⟨(R u92 Z1449 92),(R (R Z5064 u78 78) u100 100),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u49 Z2505 49),(R Z5560 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3652,(R Z6919 u16 16),(R u65 Z221 65)⟩,⟨Z1083,(R Z4664 u103 103),Z7771,Z1083⟩,⟨Z1572,(R (R Z5156 u78 78) u96 96),Z1572,Z1572⟩,⟨Z2681,(R Z5711 u96 96),Z2681,Z2681⟩⟩,⟨⟨Z455,Z3873,Z7083,Z455⟩,⟨Z1166,(R (R Z4828 u72 72) u96 96),Z1166,Z1166⟩,⟨Z1841,(R (R Z5270 u96 96) u103 103),Z1841,Z1841⟩,⟨Z2975,Z6018,Z2975,Z2975⟩⟩,⟨⟨Z618,(R Z4122 u78 78),(R Z7309 u16 16),Z618⟩,⟨Z1301,Z4951,Z1301,Z1301⟩,⟨(R u107 Z2232 107),Z5431,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3263 u111 111),Z6370,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,Z6789,(R u65 Z64 65)⟩,⟨Z986,Z4472,Z7514,Z986⟩,⟨Z1479,(R Z5087 u78 78),Z1479,Z1479⟩,⟨Z2522,(R Z5600 u102 102),Z2522,Z2522⟩⟩,⟨⟨Z263,Z3707,Z6942,Z263⟩,⟨Z1105,(R (R Z4752 u72 72) u78 78),Z1105,Z1105⟩,⟨Z1588,Z5193,Z1588,Z1588⟩,⟨(R u62 Z2742 62),(R (R Z5755 u96 96) u100 100),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z488,(R (R Z3980 u72 72) u78 78),Z7143,Z488⟩,⟨Z1188,(R (R (R Z4860 u72 72) u96 96) u102 102),Z1188,Z1188⟩,⟨(R Z1967 u40 40),Z5311,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u43 Z3019 43),Z6126,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4154 u78 78) u100 100),(R Z7335 u16 16),(R Z694 u16 16)⟩,⟨(R Z1330 u28 28),Z4973,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z5454 u96 96),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3337,Z6498,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,Z6822,(R u65 Z117 65)⟩,⟨Z1019,Z4542,Z7575,Z1019⟩,⟨Z1514,(R (R Z5107 u78 78) u102 102),Z1514,Z1514⟩,⟨(R u113 Z2554 113),(R Z5632 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3765,Z6973,Z308⟩,⟨Z1128,(R Z4773 u72 72),Z1128,Z1128⟩,⟨(R Z1620 u96 96),Z5221,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u120 Z2818 120),(R (R Z5799 u100 100) u103 103),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4026 u72 72),Z7200,(R u43 Z521 43)⟩,⟨Z1206,(R Z4902 u72 72),Z1206,Z1206⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5342 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u92 Z3087 92),Z6206,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z774 u111 111),Z4208,(R Z7367 u16 16),(R Z774 u111 111)⟩,⟨Z1351,Z4999,Z1351,Z1351⟩,⟨(R u109 Z2317 109),(R Z5480 u100 100),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3384,Z6618,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z6726,(R u65 Z19 65)⟩,⟨Z920,(R Z4284 u102 102),Z7420,Z920⟩,⟨(R u92 Z1394 92),(R Z5039 u103 103),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u112 (R u104 Z2479 104) 112),Z5531,(R u112 (R u104 Z2479 104) 112),(R u112 (R u104 Z2479 104) 112)⟩⟩,⟨⟨Z167,Z3615,Z6899,Z167⟩,⟨Z1057,(R Z4612 u100 100),Z7658,Z1057⟩,⟨(R u62 Z1535 62),(R (R Z5138 u78 78) u96 96),(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨Z2648,(R Z5679 u100 100),Z2648,Z2648⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3842,Z7044,(R (R Z375 u16 16) u40 40)⟩,⟨Z1151,(R (R Z4806 u72 72) u103 103),Z1151,Z1151⟩,⟨(R (R Z1778 u100 100) u102 102),Z5252,(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨(R u113 Z2928 113),Z5970,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4080,(R Z7294 u16 16),(R (R Z591 u16 16) u28 28)⟩,⟨Z1270,(R Z4929 u102 102),Z1270,Z1270⟩,⟨(R u43 Z2214 43),(R Z5394 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 Z3176 62),Z6314,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z6771 u16 16),(R u1 Z36 1)⟩,⟨Z958,(R Z4396 u103 103),Z7464,Z958⟩,⟨(R u92 Z1459 92),(R Z5070 u78 78),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u113 Z2509 113),(R Z5571 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3660,(R Z6924 u16 16),(R u65 Z232 65)⟩,⟨Z1093,Z4728,Z7779,Z1093⟩,⟨Z1576,(R (R Z5162 u78 78) u100 100),Z1576,Z1576⟩,⟨(R u49 Z2694 49),(R Z5724 u100 100),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z466,Z3878,Z7095,Z466⟩,⟨Z1175,(R Z4835 u72 72),Z1175,Z1175⟩,⟨(R Z1859 u40 40),(R Z5279 u100 100),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2987,(R Z6038 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R u45 Z628 45),(R Z4132 u78 78),(R Z7316 u16 16),(R u45 Z628 45)⟩,⟨Z1306,Z4955,Z1306,Z1306⟩,⟨(R u107 Z2240 107),(R Z5435 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6390,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,Z6797,(R u65 Z68 65)⟩,⟨Z992,(R Z4480 u100 100),Z7535,Z992⟩,⟨Z1490,(R Z5091 u78 78),Z1490,Z1490⟩,⟨(R u49 Z2526 49),(R (R Z5609 u96 96) u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z269,Z3713,Z6947,Z269⟩,⟨Z1109,(R (R Z4756 u72 72) u78 78),Z1109,Z1109⟩,⟨Z1592,(R Z5199 u100 100),Z1592,Z1592⟩,⟨(R u120 Z2764 120),(R (R Z5762 u96 96) u102 102),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z500,(R Z3990 u72 72),(R Z7174 u16 16),Z500⟩,⟨Z1192,(R (R Z4867 u72 72) u96 96),Z1192,Z1192⟩,⟨(R Z2017 u40 40),Z5316,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u107 Z3035 107),Z6142,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4162 u78 78) u103 103),(R Z7340 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1336 92),Z4980,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2298 45),Z5461,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3352,Z6522,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,Z6830,(R u65 Z127 65)⟩,⟨(R u92 Z1023 92),Z4552,Z7597,(R u92 Z1023 92)⟩,⟨Z1518,(R Z5114 u78 78),Z1518,Z1518⟩,⟨(R u113 Z2558 113),Z5642,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3774,Z6978,Z320⟩,⟨Z1132,(R Z4783 u72 72),Z1132,Z1132⟩,⟨Z1627,(R Z5225 u96 96),Z1627,Z1627⟩,⟨Z2831,(R Z5815 u100 100),Z2831,Z2831⟩⟩,⟨⟨(R u107 Z542 107),(R Z4040 u72 72),Z7220,(R u107 Z542 107)⟩,⟨Z1213,(R Z4908 u78 78),Z1213,Z1213⟩,⟨Z2175,Z5351,Z2175,Z2175⟩,⟨(R Z3099 u128 128),Z6226,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R Z4216 u96 96),(R Z7375 u16 16),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1360,(R Z5004 u102 102),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R Z5491 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3394,Z6642,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,Z6734,(R u65 Z23 65)⟩,⟨Z924,Z4322,Z7429,Z924⟩,⟨Z1403,Z5055,Z1403,Z1403⟩,⟨(R u49 Z2492 49),Z5541,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3620,Z6904,(R Z191 u100 100)⟩,⟨Z1067,(R Z4637 u102 102),Z7700,Z1067⟩,⟨(R u62 Z1539 62),(R Z5142 u78 78),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u120 Z2659 120),(R Z5687 u103 103),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3854,(R Z7057 u16 16),(R (R Z379 u16 16) u40 40)⟩,⟨Z1155,(R Z4813 u72 72),Z1155,Z1155⟩,⟨(R Z1782 u102 102),(R Z5259 u100 100),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2946,Z5993,Z2946,Z2946⟩⟩,⟨⟨Z602,(R Z4088 u100 100),(R Z7299 u16 16),Z602⟩,⟨Z1279,Z4936,Z1279,Z1279⟩,⟨(R u43 Z2221 43),Z5407,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u64 Z3216 64),Z6334,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,(R Z6777 u16 16),(R u1 Z40 1)⟩,⟨Z967,(R Z4438 u102 102),Z7483,Z967⟩,⟨(R (R u92 Z1464 92) u96 96),(R Z5075 u78 78),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u113 Z2513 113),Z5587,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3675,(R Z6929 u16 16),Z244⟩,⟨Z1097,(R Z4738 u72 72),Z7789,Z1097⟩,⟨Z1580,(R (R Z5169 u78 78) u102 102),Z1580,Z1580⟩,⟨(R u113 Z2713 113),(R Z5732 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,Z3882,Z7110,Z475⟩,⟨Z1179,(R Z4843 u72 72),Z1179,Z1179⟩,⟨(R (R Z1939 u102 102) u103 103),(R Z5286 u102 102),(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,⟨(R Z2994 u126 126),Z6066,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4142 u78 78),(R Z7323 u16 16),(R u109 Z660 109)⟩,⟨Z1314,(R Z4959 u103 103),Z1314,Z1314⟩,⟨(R u43 Z2245 43),Z5442,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3321,Z6414,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3551,Z6803,Z88⟩,⟨Z999,Z4492,Z7557,Z999⟩,⟨Z1499,(R Z5096 u78 78),Z1499,Z1499⟩,⟨(R u49 Z2530 49),(R Z5616 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3721,Z6962,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1113,(R (R (R Z4760 u72 72) u78 78) u102 102),Z1113,Z1113⟩,⟨Z1612,Z5207,Z1612,Z1612⟩,⟨Z2801,(R (R Z5771 u96 96) u103 103),Z2801,Z2801⟩⟩,⟨⟨(R Z507 u78 78),(R Z4004 u72 72),(R Z7179 u16 16),(R Z507 u78 78)⟩,⟨Z1196,(R (R Z4877 u72 72) u102 102),Z1196,Z1196⟩,⟨Z2022,(R Z5320 u103 103),Z2022,Z2022⟩,⟨(R u107 Z3044 107),Z6162,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z750,(R Z4178 u78 78),(R Z7348 u16 16),Z750⟩,⟨Z1343,(R Z4984 u103 103),Z1343,Z1343⟩,⟨(R u45 Z2305 45),(R (R Z5466 u96 96) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3359,Z6581,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z6852,Z141⟩,⟨Z1027,(R (R Z4560 u96 96) u102 102),Z7602,Z1027⟩,⟨Z1522,(R (R Z5118 u78 78) u100 100),Z1522,Z1522⟩,⟨(R u49 Z2579 49),(R Z5655 u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z3799,Z7001,Z340⟩,⟨Z1139,(R Z4788 u72 72),Z1139,Z1139⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5235,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2870 120),(R Z5825 u102 102),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4048 u72 72),Z7234,(R u107 Z551 107)⟩,⟨(R Z1223 u56 56),(R (R Z4913 u78 78) u102 102),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2179,(R Z5363 u96 96),Z2179,Z2179⟩,⟨(R u45 Z3121 45),(R Z6246 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4230,(R Z7390 u16 16),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1374,(R (R Z5012 u96 96) u100 100),Z1374,Z1374⟩,⟨(R u45 Z2334 45),Z5507,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3401,Z6682,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,Z6755,(R u65 Z27 65)⟩,⟨Z929,Z4376,Z7435,Z929⟩,⟨(R u92 Z1442 92),(R Z5060 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u49 Z2497 49),(R Z5545 u96 96),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,Z6910,(R u1 Z195 1)⟩,⟨Z1072,(R Z4645 u102 102),Z7708,Z1072⟩,⟨(R (R Z1567 u96 96) u126 126),(R (R (R Z5149 u78 78) u96 96) u102 102),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u120 Z2667 120),Z5706,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z429,Z3861,(R Z7066 u16 16),Z429⟩,⟨Z1160,(R Z4820 u72 72),Z1160,Z1160⟩,⟨(R u43 Z1802 43),Z5265,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2962,Z5998,Z2962,Z2962⟩⟩,⟨⟨(R u92 Z608 92),(R Z4096 u103 103),(R Z7304 u16 16),(R u92 Z608 92)⟩,⟨Z1286,(R Z4943 u100 100),Z1286,Z1286⟩,⟨(R u107 Z2226 107),(R Z5423 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6358,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,Z6782,(R u1 Z44 1)⟩,⟨Z981,Z4459,Z7503,Z981⟩,⟨Z1468,(R (R Z5080 u78 78) u102 102),Z1468,Z1468⟩,⟨(R u113 Z2517 113),(R Z5591 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z257,Z3683,Z6937,Z257⟩,⟨Z1101,(R Z4745 u72 72),Z1101,Z1101⟩,⟨Z1584,(R (R Z5177 u78 78) u103 103),Z1584,Z1584⟩,⟨(R u113 Z2720 113),Z5742,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z481,(R Z3974 u72 72),Z7138,Z481⟩,⟨Z1183,(R Z4853 u72 72),Z1183,Z1183⟩,⟨Z1962,(R Z5295 u103 103),Z1962,Z1962⟩,⟨Z2999,Z6102,Z2999,Z2999⟩⟩,⟨⟨Z688,(R (R Z4149 u78 78) u96 96),(R Z7328 u16 16),Z688⟩,⟨Z1324,Z4966,Z1324,Z1324⟩,⟨(R u43 Z2252 43),(R Z5446 u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3325,Z6434,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3559,Z6814,(R u1 Z100 1)⟩,⟨Z1008,(R Z4520 u100 100),Z7569,Z1008⟩,⟨Z1507,(R Z5103 u78 78),Z1507,Z1507⟩,⟨(R u113 Z2550 113),(R Z5624 u100 100),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3739,Z6967,(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1124,(R (R Z4767 u72 72) u78 78),Z1124,Z1124⟩,⟨Z1616,(R Z5212 u96 96),Z1616,Z1616⟩,⟨(R Z2809 u56 56),(R Z5787 u96 96),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4012 u72 72) u96 96),(R Z7186 u16 16),(R Z511 u78 78)⟩,⟨Z1200,(R (R Z4886 u72 72) u103 103),Z1200,Z1200⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5330 u96 96),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u64 Z3063 64),Z6182,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z756,Z4190,(R Z7362 u16 16),Z756⟩,⟨(R u92 Z1347 92),(R Z4992 u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2311 45),(R (R Z5473 u100 100) u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3376,Z6590,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z158,Z3595,Z6875,Z158⟩,⟨Z1031,(R Z4567 u96 96),Z7634,Z1031⟩,⟨Z1527,(R Z5126 u78 78),Z1527,Z1527⟩,⟨(R u113 Z2604 113),Z5662,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3813,Z7006,(R (R Z349 u72 72) u103 103)⟩,⟨Z1143,(R Z4796 u72 72),Z1143,Z1143⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5239 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z5842 u103 103),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4056,Z7258,(R u107 Z558 107)⟩,⟨Z1228,(R Z4920 u78 78),Z1228,Z1228⟩,⟨Z2203,(R (R Z5374 u96 96) u102 102),Z2203,Z2203⟩,⟨(R u109 Z3150 109),(R Z6262 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4244,Z7406,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1385 u28 28),(R Z5018 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2338 45),(R Z5512 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3418,Z6714,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3437,Z6722,(R u1 Z8 1)⟩,⟨Z906,Z4259,Z7416,Z906⟩,⟨(R u92 Z1391 92),(R Z5033 u102 102),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5522 u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z164,Z3603,Z6890,Z164⟩,⟨Z1042,(R Z4588 u96 96),Z7655,Z1042⟩,⟨(R u62 Z1532 62),(R Z5132 u78 78),(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u113 Z2617 113),(R Z5669 u96 96),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z356,Z3823,Z7031,Z356⟩,⟨Z1148,(R Z4802 u72 72),Z1148,Z1148⟩,⟨Z1754,Z5247,Z1754,Z1754⟩,⟨(R u49 Z2902 49),Z5958,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4067,Z7273,(R (R Z588 u16 16) u28 28)⟩,⟨Z1254,Z4926,Z1254,Z1254⟩,⟨(R u43 Z2211 43),(R Z5384 u100 100),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6294,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z6767 u16 16),(R u65 Z32 65)⟩,⟨Z934,(R Z4383 u96 96),Z7457,Z934⟩,⟨(R u92 Z1453 92),(R (R Z5065 u78 78) u102 102),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u113 Z2506 113),(R Z5563 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3653,(R Z6920 u16 16),(R u65 Z225 65)⟩,⟨Z1089,(R Z4672 u103 103),Z7772,Z1089⟩,⟨Z1573,(R (R (R Z5157 u78 78) u100 100) u102 102),Z1573,Z1573⟩,⟨(R u49 Z2682 49),(R Z5714 u96 96),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z3874,Z7086,Z459⟩,⟨Z1167,(R (R Z4830 u72 72) u102 102),Z1167,Z1167⟩,⟨Z1847,(R Z5271 u96 96),Z1847,Z1847⟩,⟨Z2976,Z6022,Z2976,Z2976⟩⟩,⟨⟨(R u45 Z622 45),(R Z4124 u78 78),(R Z7311 u16 16),(R u45 Z622 45)⟩,⟨Z1302,Z4952,Z1302,Z1302⟩,⟨(R u107 Z2233 107),Z5432,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6374,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,Z6790,(R u65 Z65 65)⟩,⟨Z988,(R Z4474 u96 96),Z7531,Z988⟩,⟨Z1483,(R Z5088 u78 78),Z1483,Z1483⟩,⟨(R u49 Z2523 49),Z5605,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z265,Z3708,Z6943,Z265⟩,⟨Z1106,(R (R Z4753 u72 72) u78 78),Z1106,Z1106⟩,⟨Z1589,Z5195,Z1589,Z1589⟩,⟨(R u62 Z2751 62),(R (R Z5758 u96 96) u100 100),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z489,(R Z3982 u72 72),Z7145,Z489⟩,⟨Z1189,(R (R (R Z4861 u72 72) u96 96) u103 103),Z1189,Z1189⟩,⟨(R Z1969 u40 40),Z5313,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u107 Z3028 107),Z6133,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4156 u78 78) u100 100),(R Z7336 u16 16),(R Z695 u16 16)⟩,⟨(R Z1333 u28 28),Z4976,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z5455 u100 100),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3339,Z6502,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,Z6824,(R u65 Z118 65)⟩,⟨(R u92 Z1020 92),Z4544,Z7576,(R u92 Z1020 92)⟩,⟨Z1515,(R (R Z5108 u78 78) u103 103),Z1515,Z1515⟩,⟨(R u113 Z2555 113),(R Z5635 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z3767,Z6974,Z309⟩,⟨Z1129,(R (R Z4774 u72 72) u96 96),Z1129,Z1129⟩,⟨(R Z1621 u96 96),Z5222,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u120 Z2820 120),(R (R Z5801 u100 100) u103 103),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4028 u72 72),Z7206,(R u43 Z522 43)⟩,⟨Z1207,(R Z4904 u78 78),Z1207,Z1207⟩,⟨Z2155,(R Z5343 u100 100),Z2155,Z2155⟩,⟨(R u92 Z3093 92),Z6214,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z775 u111 111),Z4210,(R Z7368 u16 16),(R Z775 u111 111)⟩,⟨Z1352,Z5001,Z1352,Z1352⟩,⟨(R u109 Z2322 109),(R Z5482 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3388,Z6622,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z6727,(R u65 Z20 65)⟩,⟨Z921,Z4290,Z7425,Z921⟩,⟨(R u92 Z1395 92),(R Z5041 u103 103),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R (R u112 (R Z2484 u111 111) 112) u128 128),(R Z5532 u96 96),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (R u112 (R Z2484 u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z188 u72 72),Z3616,(R Z6901 u16 16),(R Z188 u72 72)⟩,⟨Z1063,(R Z4620 u100 100),Z7669,Z1063⟩,⟨Z1536,(R (R Z5139 u78 78) u100 100),Z1536,Z1536⟩,⟨(R Z2649 u56 56),(R Z5681 u102 102),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z376 u40 40),Z3847,(R Z7053 u16 16),(R Z376 u40 40)⟩,⟨Z1152,(R Z4807 u72 72),Z1152,Z1152⟩,⟨(R (R Z1779 u100 100) u102 102),Z5255,(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨(R u113 Z2934 113),Z5974,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z592,(R Z4082 u96 96),(R Z7295 u16 16),Z592⟩,⟨Z1275,(R Z4930 u103 103),Z1275,Z1275⟩,⟨(R u43 Z2216 43),(R Z5396 u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 Z3183 62),Z6318,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R Z6772 u16 16),(R u1 Z37 1)⟩,⟨Z959,Z4399,Z7471,Z959⟩,⟨(R (R u92 Z1460 92) u96 96),(R Z5072 u78 78),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u113 Z2510 113),Z5574,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3671,(R Z6925 u16 16),(R u65 Z233 65)⟩,⟨Z1094,(R (R Z4733 u72 72) u78 78),Z7780,Z1094⟩,⟨Z1577,(R (R Z5164 u78 78) u100 100),Z1577,Z1577⟩,⟨(R u49 Z2700 49),(R Z5726 u102 102),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z471,Z3879,Z7098,Z471⟩,⟨Z1176,(R Z4837 u72 72),Z1176,Z1176⟩,⟨(R Z1862 u40 40),(R Z5282 u100 100),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2988,Z6050,Z2988,Z2988⟩⟩,⟨⟨(R u45 Z634 45),(R Z4134 u78 78),(R Z7318 u16 16),(R u45 Z634 45)⟩,⟨Z1307,(R Z4956 u96 96),Z1307,Z1307⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5436 u103 103),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u64 (R (R Z3289 u48 48) u56 56) 64),Z6394,(R u64 (R (R Z3289 u48 48) u56 56) 64),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,Z6798,(R u65 Z69 65)⟩,⟨Z993,(R Z4484 u102 102),Z7536,Z993⟩,⟨Z1493,(R (R Z5092 u78 78) u96 96),Z1493,Z1493⟩,⟨(R u49 Z2527 49),(R (R Z5610 u96 96) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z270,Z3715,Z6950,Z270⟩,⟨Z1110,(R (R Z4757 u72 72) u78 78),Z1110,Z1110⟩,⟨Z1609,(R Z5200 u102 102),Z1609,Z1609⟩,⟨(R u120 Z2773 120),(R (R Z5765 u96 96) u102 102),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z501,(R Z3992 u72 72),(R Z7175 u16 16),Z501⟩,⟨Z1193,(R (R Z4870 u72 72) u100 100),Z1193,Z1193⟩,⟨(R Z2018 u40 40),(R Z5317 u96 96),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u107 Z3037 107),Z6150,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4164 u78 78) u103 103),(R Z7341 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1337 92),(R Z4981 u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2299 45),Z5463,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3353,Z6526,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,Z6848,(R u65 Z128 65)⟩,⟨(R u92 Z1024 92),(R (R Z4554 u96 96) u100 100),Z7598,(R u92 Z1024 92)⟩,⟨Z1519,(R Z5115 u78 78),Z1519,Z1519⟩,⟨Z2574,Z5651,Z2574,Z2574⟩⟩,⟨⟨Z321,Z3793,Z6979,Z321⟩,⟨Z1133,(R Z4784 u72 72),Z1133,Z1133⟩,⟨(R u64 Z1634 64),Z5229,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2839 u103 103),(R (R Z5817 u102 102) u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4045 u72 72),Z7229,(R u107 Z545 107)⟩,⟨Z1215,(R Z4910 u78 78),Z1215,Z1215⟩,⟨Z2176,Z5352,Z2176,Z2176⟩,⟨Z3105,(R Z6234 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4220 u100 100),(R Z7379 u16 16),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1371,Z5006,Z1371,Z1371⟩,⟨(R u109 Z2327 109),(R Z5493 u103 103),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3395,Z6646,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z6739,(R u65 Z24 65)⟩,⟨Z925,Z4324,Z7430,Z925⟩,⟨Z1404,(R Z5057 u78 78),Z1404,Z1404⟩,⟨(R u49 Z2493 49),(R (R Z5542 u96 96) u100 100),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3632,Z6905,(R (R Z192 u72 72) u100 100)⟩,⟨Z1068,(R Z4638 u102 102),Z7701,Z1068⟩,⟨Z1540,(R Z5145 u78 78),Z1540,Z1540⟩,⟨(R u120 Z2661 120),(R Z5690 u103 103),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z406,Z3858,(R Z7059 u16 16),Z406⟩,⟨Z1157,(R Z4814 u72 72),Z1157,Z1157⟩,⟨Z1784,(R Z5260 u102 102),Z1784,Z1784⟩,⟨(R u62 Z2952 62),Z5994,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4090 u102 102),(R Z7300 u16 16),(R u92 Z603 92)⟩,⟨Z1281,Z4937,Z1281,Z1281⟩,⟨(R u43 Z2223 43),Z5418,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3220 64),Z6338,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,Z6779,(R u1 Z41 1)⟩,⟨Z969,(R Z4444 u103 103),Z7484,Z969⟩,⟨(R (R u92 Z1465 92) u96 96),(R Z5077 u78 78),(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨(R u113 Z2514 113),(R Z5588 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3677,(R Z6930 u16 16),Z247⟩,⟨Z1098,(R Z4739 u72 72),Z7791,Z1098⟩,⟨Z1581,(R (R Z5171 u78 78) u102 102),Z1581,Z1581⟩,⟨(R u113 Z2714 113),(R Z5735 u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z477,Z3884,Z7115,Z477⟩,⟨Z1180,(R Z4846 u72 72),Z1180,Z1180⟩,⟨Z1949,(R Z5289 u102 102),Z1949,Z1949⟩,⟨(R Z2995 u126 126),Z6074,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4144 u78 78),(R Z7324 u16 16),(R u109 Z663 109)⟩,⟨Z1315,Z4960,Z1315,Z1315⟩,⟨(R u43 Z2246 43),Z5443,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3322,Z6418,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3553,Z6806,(R u1 Z89 1)⟩,⟨Z1001,Z4512,Z7558,Z1001⟩,⟨Z1501,(R Z5099 u78 78),Z1501,Z1501⟩,⟨(R u49 Z2531 49),(R (R Z5617 u100 100) u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3733,Z6963,(R (R Z296 u72 72) u102 102)⟩,⟨Z1114,(R (R (R Z4761 u72 72) u78 78) u103 103),Z1114,Z1114⟩,⟨Z1613,Z5209,Z1613,Z1613⟩,⟨Z2804,(R (R Z5773 u96 96) u103 103),Z2804,Z2804⟩⟩,⟨⟨(R Z508 u78 78),(R Z4008 u72 72),(R Z7181 u16 16),(R Z508 u78 78)⟩,⟨Z1197,(R (R Z4880 u72 72) u102 102),Z1197,Z1197⟩,⟨Z2102,Z5321,Z2102,Z2102⟩,⟨(R u107 Z3045 107),(R Z6170 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z752,(R Z4180 u78 78),(R Z7349 u16 16),Z752⟩,⟨(R u92 Z1344 92),Z4988,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2306 45),(R Z5467 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3372,Z6582,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z147,Z3591,Z6853,Z147⟩,⟨Z1028,(R (R Z4562 u96 96) u103 103),Z7603,Z1028⟩,⟨(R u62 Z1523 62),(R (R Z5119 u78 78) u102 102),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u49 Z2588 49),(R Z5656 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3800,Z7002,Z343⟩,⟨Z1140,(R (R Z4789 u72 72) u96 96),Z1140,Z1140⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5236,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z5827 u102 102),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4050 u78 78),Z7239,(R u107 Z554 107)⟩,⟨(R Z1224 u56 56),(R (R Z4914 u78 78) u103 103),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2200,Z5370,Z2200,Z2200⟩,⟨(R u109 Z3143 109),(R Z6250 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4232,(R Z7393 u16 16),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1381 u28 28),(R (R Z5013 u96 96) u102 102),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5509,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3412,Z6690,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,Z6762,(R u65 Z28 65)⟩,⟨Z930,Z4378,Z7442,Z930⟩,⟨(R u92 Z1443 92),(R Z5061 u78 78),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u49 Z2499 49),(R Z5548 u96 96),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,Z6913,(R u1 Z200 1)⟩,⟨Z1076,(R Z4647 u102 102),Z7713,Z1076⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z5150 u78 78) u96 96) u103 103),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨Z2669,(R (R Z5708 u96 96) u100 100),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z434 65),Z3864,Z7068,(R u65 Z434 65)⟩,⟨Z1161,(R Z4823 u72 72),Z1161,Z1161⟩,⟨Z1807,Z5267,Z1807,Z1807⟩,⟨(R u62 Z2963 62),Z6002,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u92 Z610 92),Z4100,(R Z7305 u16 16),(R u92 Z610 92)⟩,⟨Z1287,(R Z4944 u102 102),Z1287,Z1287⟩,⟨(R u107 Z2228 107),(R Z5424 u103 103),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6365,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,Z6784,(R u1 Z45 1)⟩,⟨Z983,Z4460,Z7504,Z983⟩,⟨Z1471,(R (R Z5081 u78 78) u103 103),Z1471,Z1471⟩,⟨(R u113 Z2518 113),Z5595,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z258,Z3684,Z6938,Z258⟩,⟨Z1102,(R Z4748 u72 72),Z1102,Z1102⟩,⟨Z1585,(R Z5180 u78 78),Z1585,Z1585⟩,⟨(R u113 Z2725 113),Z5751,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z483,(R Z3976 u72 72),Z7140,Z483⟩,⟨Z1185,(R Z4856 u72 72),Z1185,Z1185⟩,⟨(R Z1964 u40 40),(R Z5297 u103 103),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u43 Z3009 43),Z6110,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z689,(R (R Z4150 u78 78) u96 96),(R Z7330 u16 16),Z689⟩,⟨Z1325,Z4968,Z1325,Z1325⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z5447 u103 103),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3326,Z6438,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z113,Z3560,Z6818,Z113⟩,⟨Z1016,(R Z4524 u102 102),Z7571,Z1016⟩,⟨Z1509,(R Z5104 u78 78),Z1509,Z1509⟩,⟨(R u113 Z2551 113),(R Z5626 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3741,Z6968,Z300⟩,⟨Z1125,(R Z4770 u72 72),Z1125,Z1125⟩,⟨Z1617,(R Z5214 u102 102),Z1617,Z1617⟩,⟨(R Z2812 u56 56),(R (R Z5790 u100 100) u102 102),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z512,(R (R Z4016 u72 72) u100 100),Z7191,Z512⟩,⟨Z1201,(R (R Z4888 u72 72) u103 103),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5334,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3076 u28 28),Z6190,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z758,Z4192,(R Z7363 u16 16),Z758⟩,⟨(R u92 Z1348 92),(R Z4993 u100 100),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2312 45),(R (R Z5474 u100 100) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3378,Z6594,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z159,Z3596,Z6879,Z159⟩,⟨(R u92 Z1032 92),(R Z4568 u96 96),Z7636,(R u92 Z1032 92)⟩,⟨(R u62 Z1528 62),(R Z5127 u78 78),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2605 113),(R (R Z5663 u96 96) u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3816,Z7007,(R (R Z350 u72 72) u103 103)⟩,⟨Z1144,(R Z4798 u72 72),Z1144,Z1144⟩,⟨Z1731,(R Z5240 u103 103),Z1731,Z1731⟩,⟨(R u120 Z2879 120),(R Z5851 u103 103),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z559,Z4058,Z7260,Z559⟩,⟨(R u120 Z1231 120),Z4921,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2204,(R (R Z5375 u96 96) u103 103),Z2204,Z2204⟩,⟨(R u109 Z3151 109),(R Z6274 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z883,Z4252,Z7407,Z883⟩,⟨(R u92 Z1387 92),(R Z5020 u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5513 u102 102),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3432,(R Z6715 u16 16),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3439,Z6723,(R u1 Z9 1)⟩,⟨Z907,Z4272,Z7418,Z907⟩,⟨(R u92 Z1392 92),(R Z5035 u102 102),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u112 (R u104 Z2472 104) 112),Z5526,(R u112 (R u104 Z2472 104) 112),(R u112 (R u104 Z2472 104) 112)⟩⟩,⟨⟨Z165,Z3613,Z6892,Z165⟩,⟨Z1044,(R (R Z4592 u100 100) u102 102),Z7656,Z1044⟩,⟨Z1533,(R Z5135 u78 78),Z1533,Z1533⟩,⟨Z2626,(R Z5671 u96 96),Z2626,Z2626⟩⟩,⟨⟨Z359,Z3825,Z7032,Z359⟩,⟨Z1149,(R (R Z4803 u72 72) u96 96),Z1149,Z1149⟩,⟨Z1755,(R Z5248 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2921 113),Z5962,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z589 u28 28),Z4068,Z7275,(R Z589 u28 28)⟩,⟨Z1255,(R Z4927 u96 96),Z1255,Z1255⟩,⟨(R u43 Z2212 43),(R Z5389 u100 100),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 (R u62 Z3171 62) 64),Z6298,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z6768 u16 16),(R u65 Z34 65)⟩,⟨Z936,(R Z4384 u96 96),Z7458,Z936⟩,⟨(R u92 Z1454 92),(R (R Z5066 u78 78) u103 103),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u113 Z2507 113),(R Z5565 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,(R Z6921 u16 16),(R u65 Z226 65)⟩,⟨Z1090,Z4692,Z7774,Z1090⟩,⟨Z1574,(R (R (R Z5158 u78 78) u100 100) u103 103),Z1574,Z1574⟩,⟨(R u49 Z2688 49),(R Z5716 u96 96),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z462,Z3875,Z7087,Z462⟩,⟨Z1172,(R (R Z4831 u72 72) u103 103),Z1172,Z1172⟩,⟨Z1853,(R Z5274 u96 96),Z1853,Z1853⟩,⟨Z2982,Z6034,Z2982,Z2982⟩⟩,⟨⟨(R u45 Z625 45),(R Z4126 u78 78),(R Z7313 u16 16),(R u45 Z625 45)⟩,⟨Z1304,Z4953,Z1304,Z1304⟩,⟨(R u107 Z2234 107),(R Z5433 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6382,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,Z6793,(R u65 Z66 65)⟩,⟨Z989,(R Z4475 u96 96),Z7532,Z989⟩,⟨Z1484,(R Z5089 u78 78),Z1484,Z1484⟩,⟨(R u49 Z2524 49),Z5607,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z267,Z3710,Z6944,Z267⟩,⟨Z1107,(R (R Z4754 u72 72) u78 78),Z1107,Z1107⟩,⟨Z1590,Z5197,Z1590,Z1590⟩,⟨(R u62 Z2754 62),(R (R Z5760 u96 96) u100 100),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z495,(R Z3984 u72 72),Z7149,Z495⟩,⟨Z1190,(R (R Z4862 u72 72) u96 96),Z1190,Z1190⟩,⟨Z2012,Z5314,Z2012,Z2012⟩,⟨(R u107 Z3031 107),Z6134,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4158 u78 78) u102 102),(R Z7338 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1334 92),Z4978,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2278 107),(R Z5456 u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3345,Z6514,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,Z6825,(R u65 Z125 65)⟩,⟨Z1021,Z4549,Z7579,Z1021⟩,⟨Z1516,(R Z5109 u78 78),Z1516,Z1516⟩,⟨(R u113 Z2556 113),(R Z5637 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3769,Z6975,Z310⟩,⟨Z1130,(R Z4778 u72 72),Z1130,Z1130⟩,⟨(R Z1622 u96 96),Z5223,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u120 Z2822 120),(R Z5804 u100 100),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4038 u72 72),Z7215,(R u43 Z531 43)⟩,⟨Z1209,(R Z4905 u78 78),Z1209,Z1209⟩,⟨Z2171,(R Z5345 u103 103),Z2171,Z2171⟩,⟨(R u92 Z3094 92),Z6218,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z776 u111 111),Z4212,(R Z7372 u16 16),(R Z776 u111 111)⟩,⟨Z1353,(R Z5002 u96 96),Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R Z5485 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3392,Z6634,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,Z6728,(R u65 Z21 65)⟩,⟨Z922,Z4318,Z7426,Z922⟩,⟨Z1397,Z5044,Z1397,Z1397⟩,⟨(R u49 Z2490 49),Z5536,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3618,Z6902,(R (R Z189 u72 72) u100 100)⟩,⟨Z1064,(R Z4626 u102 102),Z7683,Z1064⟩,⟨(R u62 Z1537 62),(R (R Z5140 u78 78) u102 102),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R Z2650 u56 56),(R Z5684 u102 102),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3848,(R Z7055 u16 16),(R (R Z377 u16 16) u40 40)⟩,⟨Z1153,(R Z4810 u72 72),Z1153,Z1153⟩,⟨(R (R Z1780 u100 100) u102 102),Z5257,(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨(R u113 Z2937 113),Z5978,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4084 u96 96),(R Z7296 u16 16),(R u92 Z597 92)⟩,⟨Z1276,Z4931,Z1276,Z1276⟩,⟨(R u43 Z2217 43),(R Z5400 u103 103),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3211,Z6322,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R Z6774 u16 16),(R u1 Z38 1)⟩,⟨Z960,(R Z4430 u96 96),Z7479,Z960⟩,⟨(R (R u92 Z1461 92) u96 96),(R Z5073 u78 78),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u113 Z2511 113),Z5576,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3672,(R Z6927 u16 16),(R u65 Z237 65)⟩,⟨Z1095,(R Z4735 u72 72),Z7787,Z1095⟩,⟨Z1578,(R (R (R Z5165 u78 78) u102 102) u103 103),Z1578,Z1578⟩,⟨(R u113 Z2708 113),(R Z5729 u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z472,Z3880,Z7099,Z472⟩,⟨Z1177,(R Z4838 u72 72),Z1177,Z1177⟩,⟨(R Z1863 u40 40),(R Z5284 u100 100),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2992,Z6058,Z2992,Z2992⟩⟩,⟨⟨(R u109 Z657 109),(R Z4136 u78 78),(R Z7320 u16 16),(R u109 Z657 109)⟩,⟨Z1312,(R Z4957 u100 100),Z1312,Z1312⟩,⟨Z2242,Z5437,Z2242,Z2242⟩,⟨Z3317,Z6402,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,Z6801,(R u65 Z70 65)⟩,⟨Z995,(R Z4488 u103 103),Z7537,Z995⟩,⟨Z1494,(R (R Z5093 u78 78) u100 100),Z1494,Z1494⟩,⟨(R u49 Z2528 49),(R Z5611 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z273,Z3716,Z6959,Z273⟩,⟨Z1111,(R (R (R Z4758 u72 72) u78 78) u96 96),Z1111,Z1111⟩,⟨Z1610,(R Z5201 u103 103),Z1610,Z1610⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z5767 u96 96) u102 102),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z505,(R Z3996 u72 72),(R Z7176 u16 16),Z505⟩,⟨Z1194,(R (R Z4873 u72 72) u100 100),Z1194,Z1194⟩,⟨(R Z2020 u40 40),(R Z5318 u100 100),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u107 Z3041 107),Z6154,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4166 u78 78),(R Z7344 u16 16),(R Z748 u16 16)⟩,⟨Z1338,(R Z4982 u100 100),Z1338,Z1338⟩,⟨(R u45 Z2300 45),(R (R Z5464 u96 96) u100 100),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3355,Z6570,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z6849,(R u65 Z130 65)⟩,⟨Z1025,(R (R Z4556 u96 96) u100 100),Z7600,Z1025⟩,⟨Z1520,(R Z5116 u78 78),Z1520,Z1520⟩,⟨Z2575,(R Z5653 u96 96),Z2575,Z2575⟩⟩,⟨⟨Z323,Z3794,Z6980,Z323⟩,⟨Z1134,(R Z4785 u72 72),Z1134,Z1134⟩,⟨(R u64 Z1640 64),Z5232,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u120 Z2867 120),(R (R Z5820 u102 102) u103 103),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4046 u72 72),Z7231,(R u107 Z547 107)⟩,⟨Z1218,(R (R Z4911 u78 78) u96 96),Z1218,Z1218⟩,⟨Z2177,(R Z5353 u96 96),Z2177,Z2177⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6238 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4224 u102 102),(R Z7380 u16 16),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1372,Z5009,Z1372,Z1372⟩,⟨(R (R u109 Z2328 109) u111 111),Z5496,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3397,Z6674,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z6749,(R u65 Z25 65)⟩,⟨Z926,Z4326,Z7431,Z926⟩,⟨Z1412,(R Z5058 u78 78),Z1412,Z1412⟩,⟨(R u49 Z2495 49),(R (R Z5543 u96 96) u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3633,Z6906,(R (R Z193 u72 72) u100 100)⟩,⟨Z1070,(R Z4639 u102 102),Z7702,Z1070⟩,⟨Z1550,(R Z5147 u78 78),Z1550,Z1550⟩,⟨Z2663,Z5695,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z408 1),Z3859,(R Z7061 u16 16),(R u1 Z408 1)⟩,⟨Z1158,(R Z4815 u72 72),Z1158,Z1158⟩,⟨(R u43 Z1789 43),(R Z5261 u103 103),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u62 Z2958 62),Z5995,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4092 u102 102),(R Z7302 u16 16),(R u92 Z605 92)⟩,⟨Z1283,Z4938,Z1283,Z1283⟩,⟨(R u43 Z2224 43),Z5419,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3237,Z6342,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,Z6780,(R u1 Z42 1)⟩,⟨Z979,Z4448,Z7490,Z979⟩,⟨Z1466,(R (R Z5078 u78 78) u96 96),Z1466,Z1466⟩,⟨(R u113 Z2515 113),(R Z5589 u100 100),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,Z3680,Z6933,Z255⟩,⟨Z1099,(R Z4740 u72 72),Z7792,Z1099⟩,⟨Z1582,(R (R Z5172 u78 78) u103 103),Z1582,Z1582⟩,⟨(R u113 Z2718 113),(R Z5737 u103 103),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z478,Z3885,Z7119,Z478⟩,⟨Z1181,(R Z4848 u72 72),Z1181,Z1181⟩,⟨Z1950,(R Z5291 u102 102),Z1950,Z1950⟩,⟨(R Z2997 u126 126),Z6086,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4146 u78 78),(R Z7325 u16 16),(R u109 Z664 109)⟩,⟨Z1316,Z4963,Z1316,Z1316⟩,⟨(R u43 Z2250 43),(R Z5444 u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3323,Z6422,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,Z6809,(R u1 Z91 1)⟩,⟨Z1002,(R Z4514 u96 96),Z7564,Z1002⟩,⟨Z1503,(R Z5101 u78 78),Z1503,Z1503⟩,⟨(R u49 Z2532 49),(R Z5619 u100 100),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3735,Z6964,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1115,(R (R Z4762 u72 72) u78 78),Z1115,Z1115⟩,⟨Z1614,Z5210,Z1614,Z1614⟩,⟨Z2807,(R Z5776 u96 96),Z2807,Z2807⟩⟩,⟨⟨Z509,(R (R Z4010 u72 72) u96 96),(R Z7183 u16 16),Z509⟩,⟨Z1198,(R (R Z4882 u72 72) u102 102),Z1198,Z1198⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5324,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3047,Z6174,Z3047,Z3047⟩⟩,⟨⟨Z753,(R Z4186 u78 78),(R Z7350 u16 16),Z753⟩,⟨(R u92 Z1345 92),Z4990,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2308 45),(R Z5470 u96 96),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3373,Z6583,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z150,Z3593,Z6854,Z150⟩,⟨(R u92 Z1029 92),(R (R Z4564 u96 96) u103 103),Z7608,(R u92 Z1029 92)⟩,⟨Z1525,(R (R Z5120 u78 78) u103 103),Z1525,Z1525⟩,⟨(R u113 Z2602 113),Z5657,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3810,Z7004,(R Z347 u72 72)⟩,⟨Z1141,(R (R Z4791 u72 72) u102 102),Z1141,Z1141⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5237 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2873 120),(R Z5836 u102 102),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4052 u78 78),Z7246,(R u107 Z556 107)⟩,⟨(R Z1225 u56 56),(R Z4915 u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2201,Z5372,Z2201,Z2201⟩,⟨(R u109 Z3145 109),(R Z6257 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4241,Z7399,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1382 u28 28),(R (R Z5014 u96 96) u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2336 45),Z5510,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3415,Z6694,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R Z6764 u16 16),(R u65 Z29 65)⟩,⟨Z931,Z4379,Z7453,Z931⟩,⟨(R u92 Z1447 92),(R Z5062 u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u49 Z2500 49),(R Z5550 u96 96),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,(R Z6917 u16 16),(R u1 Z206 1)⟩,⟨Z1077,(R Z4648 u102 102),Z7715,Z1077⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z5151 u78 78) u96 96),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u120 Z2672 120),(R (R Z5709 u96 96) u102 102),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,Z7073,(R u65 Z440 65)⟩,⟨Z1163,(R Z4825 u72 72),Z1163,Z1163⟩,⟨(R (R Z1833 u100 100) u103 103),(R (R Z5268 u96 96) u100 100),(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,⟨(R u62 Z2965 62),Z6010,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u92 Z611 92),Z4112,(R Z7307 u16 16),(R u92 Z611 92)⟩,⟨Z1292,(R Z4945 u103 103),Z1292,Z1292⟩,⟨(R u107 Z2229 107),Z5425,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6366,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3522,Z6786,(R u65 Z62 65)⟩,⟨Z984,Z4468,Z7507,Z984⟩,⟨Z1477,(R Z5082 u78 78),Z1477,Z1477⟩,⟨(R u113 Z2519 113),Z5597,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z261,Z3686,Z6939,Z261⟩,⟨Z1103,(R Z4750 u72 72),Z1103,Z1103⟩,⟨Z1586,(R Z5182 u78 78),Z1586,Z1586⟩,⟨(R u113 Z2726 113),(R (R (R Z5753 u96 96) u100 100) u102 102),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z484,(R (R Z3978 u72 72) u78 78),Z7141,Z484⟩,⟨Z1186,(R Z4858 u72 72),Z1186,Z1186⟩,⟨(R Z1965 u40 40),Z5300,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u43 Z3015 43),Z6114,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4151 u78 78) u96 96),(R Z7332 u16 16),(R Z692 u16 16)⟩,⟨Z1326,(R Z4969 u96 96),Z1326,Z1326⟩,⟨(R u107 Z2271 107),Z5451,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3327,Z6442,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3561,Z6820,(R u65 Z115 65)⟩,⟨(R u92 Z1017 92),(R Z4528 u103 103),Z7573,(R u92 Z1017 92)⟩,⟨Z1510,(R (R Z5105 u78 78) u96 96),Z1510,Z1510⟩,⟨(R u113 Z2552 113),(R Z5629 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z304,Z3756,Z6969,Z304⟩,⟨Z1126,(R Z4771 u72 72),Z1126,Z1126⟩,⟨Z1618,Z5216,Z1618,Z1618⟩,⟨(R u120 Z2815 120),(R (R Z5793 u100 100) u102 102),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4020 u72 72) u102 102),Z7193,(R u43 Z516 43)⟩,⟨Z1203,(R Z4891 u72 72),Z1203,Z1203⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5337,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3080,Z6198,Z3080,Z3080⟩⟩,⟨⟨(R Z772 u111 111),Z4200,(R Z7365 u16 16),(R Z772 u111 111)⟩,⟨(R u92 Z1349 92),(R Z4994 u102 102),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2314 109),(R Z5475 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3380,Z6610,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z160,Z3598,Z6884,Z160⟩,⟨(R u92 Z1033 92),(R Z4578 u96 96),Z7638,(R u92 Z1033 92)⟩,⟨(R u62 Z1529 62),(R (R Z5128 u78 78) u96 96),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u113 Z2613 113),(R (R Z5664 u96 96) u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3817,Z7012,(R (R Z351 u72 72) u103 103)⟩,⟨Z1145,(R Z4799 u72 72),Z1145,Z1145⟩,⟨Z1742,Z5241,Z1742,Z1742⟩,⟨(R u120 (R u104 Z2882 104) 120),Z5861,(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩⟩,⟨⟨Z565,Z4062,Z7261,Z565⟩,⟨(R u120 Z1234 120),Z4922,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2205,(R Z5376 u96 96),Z2205,Z2205⟩,⟨(R Z3153 u126 126),(R Z6278 u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z894,Z4254,Z7408,Z894⟩,⟨(R u92 Z1388 92),(R Z5023 u100 100),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u112 (R u109 Z2356 109) 112),Z5515,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3433,Z6716,Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38023 ok38023)
