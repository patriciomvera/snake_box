import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31344 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 31871310509) (lf 16377557605414) (lf 3589)) (node (lf 20574972553) (lf 211297) (lf 20574972553) (lf 20574972553)) (node (lf 25146254995) (lf 55617564) (lf 25146254995) (lf 25146254995)) (node (lf 10892384785) (lf 55638100) (lf 10892384785) (lf 10892384785))) (node (node (lf 9804452359) (lf 66973415) (lf 9804452359) (lf 9804452359)) (node (lf 84517) (lf 17480961031198) (lf 84517) (lf 84517)) (node (lf 24474898584) (lf 6556685278144552) (lf 24474898584) (lf 24474898584)) (node (lf 108231) (lf 29974151206) (lf 108231) (lf 108231))) (node (node (lf 7189451020506244) (lf 216327) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 46486153) (lf 21244165136) (lf 46486153) (lf 46486153)) (node (lf 13150432353438) (lf 28499814446) (lf 13150432353438) (lf 13150432353438)) (node (lf 59095765) (lf 16798746208360) (lf 59095765) (lf 59095765))) (node (node (lf 28093784713) (lf 202035) (lf 28093784713) (lf 28093784713)) (node (lf 14910510631) (lf 39878680) (lf 14910510631) (lf 14910510631)) (node (lf 8177645701663880) (lf 27429214266) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 64342725) (lf 16239308101644) (lf 64342725) (lf 64342725)))) (node (node (node (lf 71303) (lf 34288293551) (lf 13492950173746) (lf 71303)) (node (lf 15482395) (lf 199021) (lf 15482395) (lf 15482395)) (node (lf 21181182003220) (lf 11978427882526) (lf 21181182003220) (lf 21181182003220)) (node (lf 30253883025) (lf 14521856968712) (lf 30253883025) (lf 30253883025))) (node (node (lf 22722974343) (lf 32831035) (lf 22722974343) (lf 22722974343)) (node (lf 30783396517) (lf 51211318) (lf 30783396517) (lf 30783396517)) (node (lf 50165403) (lf 8951009304419368) (lf 50165403) (lf 50165403)) (node (lf 23368217) (lf 32807665780) (lf 23368217) (lf 23368217))) (node (node (lf 27821153931) (lf 220433) (lf 27821153931) (lf 27821153931)) (node (lf 25144153739) (lf 23391656976) (lf 25144153739) (lf 25144153739)) (node (lf 5840188786643076100) (lf 7191379980619828) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 15491736383696) (lf 5850794512885768) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 47003283) (lf 220475) (lf 47003283) (lf 47003283)) (node (lf 23533014671) (lf 33325903896) (lf 23533014671) (lf 23533014671)) (node (lf 5984586550283113540) (lf 26876088384) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 60657319) (lf 12116139991054) (lf 60657319) (lf 60657319)))) (node (node (node (lf 18094597) (lf 65922739) (lf 6274247689784356) (lf 18094597)) (node (lf 10069194215795726) (lf 211321) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 64318101) (lf 13765120655390) (lf 64318101) (lf 64318101)) (node (lf 124627) (lf 14522663326732) (lf 124627) (lf 124627))) (node (node (lf 19682827) (lf 17557085609182) (lf 19682827) (lf 19682827)) (node (lf 31052357287) (lf 54085198) (lf 31052357287) (lf 31052357287)) (node (lf 48851116) (lf 7472853885685804) (lf 48851116) (lf 48851116)) (node (lf 63069) (lf 14526159816742) (lf 63069) (lf 63069))) (node (node (lf 74257) (lf 210207) (lf 74257) (lf 74257)) (node (lf 14642600461) (lf 7472850127589392) (lf 14642600461) (lf 14642600461)) (node (lf 54366919) (lf 7894105623393334) (lf 54366919) (lf 54366919)) (node (lf 118501) (lf 6203875186985992) (lf 118501) (lf 118501))) (node (node (lf 28635902613) (lf 211273) (lf 28635902613) (lf 28635902613)) (node (lf 8737021481) (lf 11980286482460) (lf 8737021481) (lf 8737021481)) (node (lf 8318658068976836) (lf 65073216) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 33481396905) (lf 11703824700436) (lf 33481396905) (lf 33481396905)))) (node (node (node (lf 3936775) (lf 17075377129652) (lf 8315628749348902) (lf 3936775)) (node (lf 30241275545) (lf 51195928) (lf 30241275545) (lf 30241275545)) (node (lf 50163351) (lf 8951420279105566) (lf 50163351) (lf 50163351)) (node (lf 8600134121530516) (lf 29972572180) (lf 8600134121530516) (lf 8600134121530516))) (node (node (lf 6047408653) (lf 26405222006848) (lf 6047408653) (lf 6047408653)) (node (lf 14105727497) (lf 66649155) (lf 14105727497) (lf 14105727497)) (node (lf 17062196767) (lf 7190417102631982) (lf 17062196767) (lf 17062196767)) (node (lf 128723) (lf 14526162962482) (lf 128723) (lf 128723))) (node (node (lf 21647138445) (lf 207143) (lf 21647138445) (lf 21647138445)) (node (lf 31855037069) (lf 10878095211544) (lf 31855037069) (lf 31855037069)) (node (lf 5912387943877872648) (lf 27696602166) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 30724709) (lf 8387367857063944) (lf 30724709) (lf 30724709))) (node (node (lf 41759383) (lf 206161) (lf 41759383) (lf 41759383)) (node (lf 12186746441872) (lf 17066889341980) (lf 12186746441872) (lf 12186746441872)) (node (lf 32132931275) (lf 30118297676) (lf 32132931275) (lf 32132931275)) (node (lf 62248619) (lf 12116681580580) (lf 62248619) (lf 62248619))))) (node (node (node (node (lf 5639) (lf 16317982808236) (lf 13491876431914) (lf 5639)) (node (lf 21649238665) (lf 220075) (lf 21649238665) (lf 21649238665)) (node (lf 32664020627) (lf 63516) (lf 32664020627) (lf 32664020627)) (node (lf 13040392777) (lf 58783840) (lf 13040392777) (lf 13040392777))) (node (node (lf 9804456457) (lf 127609) (lf 9804456457) (lf 9804456457)) (node (lf 13569905189) (lf 15419379335208) (lf 13569905189) (lf 13569905189)) (node (lf 33333792920) (lf 24203257896) (lf 33333792920) (lf 33333792920)) (node (lf 102039) (lf 29976772656) (lf 102039) (lf 102039))) (node (node (lf 73231) (lf 198925) (lf 73231) (lf 73231)) (node (lf 87595) (lf 7048438636105744) (lf 87595) (lf 87595)) (node (lf 17480430476446) (lf 8952247060316206) (lf 17480430476446) (lf 17480430476446)) (node (lf 49759) (lf 5005819820644360) (lf 49759) (lf 49759))) (node (node (lf 7330463521249416) (lf 211253) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 5444222897855679502) (lf 7472851201331224) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 20747787) (lf 28502960186) (lf 20747787) (lf 20747787)) (node (lf 29151847) (lf 6203738284902412) (lf 29151847) (lf 29151847)))) (node (node (node (lf 75403) (lf 17486886587598) (lf 16379168218162) (lf 75403)) (node (lf 49100435) (lf 197999) (lf 49100435) (lf 49100435)) (node (lf 64318131) (lf 8738115021727774) (lf 64318131) (lf 64318131)) (node (lf 30253879953) (lf 15348101308424) (lf 30253879953) (lf 30253879953))) (node (node (lf 27015844485) (lf 66975419) (lf 27015844485) (lf 27015844485)) (node (lf 8034429471640226) (lf 17067437518906) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 65894067) (lf 15415743922216) (lf 65894067) (lf 65894067)) (node (lf 65385173) (lf 14523743364132) (lf 65385173) (lf 65385173))) (node (node (lf 27824824975) (lf 206101) (lf 27824824975) (lf 27824824975)) (node (lf 8245123388097674) (lf 12388865697808) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 30791799493) (lf 27427641396) (lf 30791799493) (lf 30791799493)) (node (lf 15491735330976) (lf 11703821554696) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 11415071251) (lf 213313) (lf 11415071251) (lf 11415071251)) (node (lf 32123999887) (lf 11566088993820) (lf 32123999887) (lf 32123999887)) (node (lf 31864494795) (lf 27412961344) (lf 31864494795) (lf 31864494795)) (node (lf 12674634408839240) (lf 16789064443918) (lf 12674634408839240) (lf 12674634408839240)))) (node (node (node (lf 37032581) (lf 16808995381) (lf 6204153822991396) (lf 37032581)) (node (lf 5155429569463331854) (lf 199555) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8470160919) (lf 17063668121630) (lf 8470160919) (lf 8470160919)) (node (lf 15727897109) (lf 14521858541582) (lf 15727897109) (lf 15727897109))) (node (node (lf 53287563) (lf 8989227831901374) (lf 53287563) (lf 53287563)) (node (lf 8104935117636742) (lf 28505339988) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740697647) (lf 27693980716) (lf 8740697647) (lf 8740697647)) (node (lf 42523) (lf 16383598976038) (lf 42523) (lf 42523))) (node (node (lf 6581132809) (lf 218399) (lf 6581132809) (lf 6581132809)) (node (lf 31856089771) (lf 27686640656) (lf 31856089771) (lf 31856089771)) (node (lf 54365831) (lf 8949636793922614) (lf 54365831) (lf 54365831)) (node (lf 117411) (lf 8174200038640648) (lf 117411) (lf 117411))) (node (node (lf 14592728181394) (lf 221513) (lf 14592728181394) (lf 14592728181394)) (node (lf 8737020433) (lf 23370685468) (lf 8737020433) (lf 8737020433)) (node (lf 8318657665534092) (lf 17488066179136) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 8741766846058664) (lf 13490531108884) (lf 8741766846058664) (lf 8741766846058664)))) (node (node (node (lf 4722237929827078151) (lf 17075373451444) (lf 8176265649489958) (lf 4722237929827078151)) (node (lf 30107057304) (lf 28505319452) (lf 30107057304) (lf 30107057304)) (node (lf 24608853655) (lf 41482270) (lf 24608853655) (lf 24608853655)) (node (lf 45639) (lf 14523739169812) (lf 45639) (lf 45639))) (node (node (lf 10346576397) (lf 201607) (lf 10346576397) (lf 10346576397)) (node (lf 46486183) (lf 34142485628) (lf 46486183) (lf 46486183)) (node (lf 17062190623) (lf 12805209093166) (lf 17062190623) (lf 17062190623)) (node (lf 128667) (lf 16383602121778) (lf 128667) (lf 128667))) (node (node (lf 23794622089) (lf 203051) (lf 23794622089) (lf 23794622089)) (node (lf 6589011495) (lf 7470652178059288) (lf 6589011495) (lf 6589011495)) (node (lf 28104298121) (lf 33333768246) (lf 28104298121) (lf 28104298121)) (node (lf 28625477) (lf 8599298724896776) (lf 28625477) (lf 28625477))) (node (node (lf 48049811) (lf 217429) (lf 48049811) (lf 48049811)) (node (lf 91699) (lf 26862452764) (lf 91699) (lf 91699)) (node (lf 32132931215) (lf 34144844876) (lf 32132931215) (lf 32132931215)) (node (lf 61707947) (lf 14315704852516) (lf 61707947) (lf 61707947))))) (node (node (node (node (lf 34315) (lf 122479) (lf 16790411339818) (lf 34315)) (node (lf 42283657) (lf 202083) (lf 42283657) (lf 42283657)) (node (lf 8527424074368146) (lf 11566095290398) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 11827525788405776) (lf 65075320) (lf 11827525788405776) (lf 11827525788405776))) (node (node (lf 4758336132710927364) (lf 65400565) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 5263725831013024772) (lf 14594748753972) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8471209499) (lf 14178781265960) (lf 8471209499) (lf 8471209499)) (node (lf 25473621) (lf 29980442686) (lf 25473621) (lf 25473621))) (node (node (lf 10611335695) (lf 197903) (lf 10611335695) (lf 10611335695)) (node (lf 5370334616419582986) (lf 22586347536) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 35395) (lf 17065816682542) (lf 35395) (lf 35395)) (node (lf 115423) (lf 7327988395808776) (lf 115423) (lf 115423))) (node (node (lf 75283) (lf 220469) (lf 75283) (lf 75283)) (node (lf 32124526251) (lf 14039206893592) (lf 32124526251) (lf 32124526251)) (node (lf 54367883) (lf 33334816826) (lf 54367883) (lf 54367883)) (node (lf 29150759) (lf 6204150601765900) (lf 29150759) (lf 29150759)))) (node (node (node (lf 6836920372497540) (lf 17486885526702) (lf 16793095694398) (lf 6836920372497540)) (node (lf 12489861645) (lf 209263) (lf 12489861645) (lf 12489861645)) (node (lf 92837) (lf 24469072926) (lf 92837) (lf 92837)) (node (lf 15421268398224) (lf 15352396292104) (lf 15421268398224) (lf 15421268398224))) (node (node (lf 7048438653193348) (lf 16809519725) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 85543) (lf 34368) (lf 85543) (lf 85543)) (node (lf 25684694683) (lf 6345167264046124) (lf 25684694683) (lf 25684694683)) (node (lf 59093657) (lf 15971281588260) (lf 59093657) (lf 59093657))) (node (node (lf 23529856647) (lf 217369) (lf 23529856647) (lf 23529856647)) (node (lf 6588487205) (lf 12801166832656) (lf 6588487205) (lf 6588487205)) (node (lf 8036632798268098) (lf 15417354534964) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 51779) (lf 15964429144072) (lf 51779) (lf 51779))) (node (node (lf 11422415381) (lf 222127) (lf 11422415381) (lf 11422415381)) (node (lf 32128196239) (lf 13765120637980) (lf 32128196239) (lf 32128196239)) (node (lf 31864494789) (lf 27681397824) (lf 31864494789) (lf 31864494789)) (node (lf 12674634408824872) (lf 8174200843947022) (lf 12674634408824872) (lf 12674634408824872)))) (node (node (node (lf 39131781) (lf 6705586425683814452) (lf 8315628480913444) (lf 39131781)) (node (lf 25677346447) (lf 215421) (lf 25677346447) (lf 25677346447)) (node (lf 10915272581735462) (lf 26885001246) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 6128983214411523092) (lf 14525348215822) (lf 6128983214411523092) (lf 6128983214411523092))) (node (node (lf 53302923) (lf 33354337) (lf 53302923) (lf 53302923)) (node (lf 5513169417) (lf 17072546181216) (lf 5513169417) (lf 5513169417)) (node (lf 8740695583) (lf 34136456236) (lf 8740695583) (lf 8740695583)) (node (lf 6237280849675981850) (lf 14525355555882) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 10876099081) (lf 202021) (lf 10876099081) (lf 10876099081)) (node (lf 62216875) (lf 33323806736) (lf 62216875) (lf 62216875)) (node (lf 9816541705) (lf 15417615614006) (lf 9816541705) (lf 9816541705)) (node (lf 118435) (lf 8174474916549640) (lf 118435) (lf 118435))) (node (node (lf 77335) (lf 218445) (lf 77335) (lf 77335)) (node (lf 10699422554935312) (lf 23386414108) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 14919441935) (lf 28506630216) (lf 14919441935) (lf 14919441935)) (node (lf 29153899) (lf 16789066016788) (lf 29153899) (lf 29153899)))) (node (node (node (lf 43851399) (lf 33353271) (lf 6697148158074922) (lf 43851399)) (node (lf 18979) (lf 51181596) (lf 18979) (lf 18979)) (node (lf 65367733) (lf 23129511976) (lf 65367733) (lf 65367733)) (node (lf 42519) (lf 16246155302932) (lf 42519) (lf 42519))) (node (node (lf 4830535840239196676) (lf 205711) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 61166247) (lf 10877012555792) (lf 61166247) (lf 61166247)) (node (lf 34275686071) (lf 14591905005614) (lf 34275686071) (lf 34275686071)) (node (lf 32817757) (lf 16383605267518) (lf 32817757) (lf 32817757))) (node (node (lf 28097979023) (lf 216367) (lf 28097979023) (lf 28097979023)) (node (lf 8468586023) (lf 24199063576) (lf 8468586023) (lf 8468586023)) (node (lf 31329718981) (lf 13768878751802) (lf 31329718981) (lf 31329718981)) (node (lf 26511909) (lf 11015017211916) (lf 26511909) (lf 26511909))) (node (node (lf 6414433838244998) (lf 214359) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7933290003) (lf 33317486620) (lf 7933290003) (lf 7933290003)) (node (lf 32132402831) (lf 30118821966) (lf 32132402831) (lf 32132402831)) (node (lf 14657821229) (lf 16789606033444) (lf 14657821229) (lf 14657821229))))) (node (node (node (node (lf 71301) (lf 12885122300288046) (lf 15966582919216) (lf 71301)) (node (lf 8141339) (lf 201065) (lf 8141339) (lf 8141339)) (node (lf 15717393957) (lf 23126890526) (lf 15717393957) (lf 15717393957)) (node (lf 30253883085) (lf 28362980900) (lf 30253883085) (lf 30253883085))) (node (node (lf 4758337233298133508) (lf 65393369) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 30781297317) (lf 15419383005238) (lf 30781297317) (lf 30781297317)) (node (lf 11056284949046298) (lf 22581116968) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 25473609) (lf 31733923948) (lf 25473609) (lf 25473609))) (node (node (lf 4865508142411944966) (lf 211217) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 5372024291182003210) (lf 6345026066995216) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 104131) (lf 47218740) (lf 104131) (lf 104131)) (node (lf 115297) (lf 6202225919532040) (lf 115297) (lf 115297))) (node (node (lf 39660179) (lf 219447) (lf 39660179) (lf 39660179)) (node (lf 25682075279) (lf 8740313239693336) (lf 25682075279) (lf 25682075279)) (node (lf 14651005509) (lf 14045636759616) (lf 14651005509) (lf 14651005509)) (node (lf 61197991) (lf 8315625259687948) (lf 61197991) (lf 61197991)))) (node (node (node (lf 9703941) (lf 64875251) (lf 16795511613520) (lf 9703941)) (node (lf 19528687039500) (lf 205173) (lf 19528687039500) (lf 19528687039500)) (node (lf 64318117) (lf 25005945886) (lf 64318117) (lf 64318117)) (node (lf 58963) (lf 16383591111688) (lf 58963) (lf 58963))) (node (node (lf 71179) (lf 33349183) (lf 71179) (lf 71179)) (node (lf 5299825684777029154) (lf 34142485568) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 48851116) (lf 24204306476) (lf 48851116) (lf 48851116)) (node (lf 8741146621743256) (lf 16795915315236) (lf 8741146621743256) (lf 8741146621743256))) (node (node (lf 7259957204161670) (lf 215325) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 14641550885) (lf 14175560040464) (lf 14641550885) (lf 14641550885)) (node (lf 8036632797480068) (lf 17478939375668) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 58987) (lf 6203737748031496) (lf 58987) (lf 58987))) (node (node (lf 24333593235) (lf 204101) (lf 24333593235) (lf 24333593235)) (node (lf 8386960926002318) (lf 17475986537500) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 31867640517) (lf 17070915889216) (lf 31867640517) (lf 31867640517)) (node (lf 31333388969) (lf 8316587600804878) (lf 31333388969) (lf 31333388969)))) (node (node (node (lf 51718789) (lf 33484556981) (lf 6697147621204006) (lf 51718789)) (node (lf 7824008820896910) (lf 205185) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 48064167) (lf 8951007962242078) (lf 48064167) (lf 48064167)) (node (lf 29718055573) (lf 16246153730062) (lf 29718055573) (lf 29718055573))) (node (node (lf 6047406603) (lf 32830017) (lf 6047406603) (lf 6047406603)) (node (lf 14103629321) (lf 65111672) (lf 14103629321) (lf 14103629321)) (node (lf 17062723103) (lf 24473267246) (lf 17062723103) (lf 17062723103)) (node (lf 113307) (lf 16246161070122) (lf 113307) (lf 113307))) (node (node (lf 9575653213215756) (lf 197927) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 62218925) (lf 20417886232) (lf 62218925) (lf 62218925)) (node (lf 14112033289) (lf 17479207780406) (lf 14112033289) (lf 14112033289)) (node (lf 124611) (lf 7330599735944200) (lf 124611) (lf 124611))) (node (node (lf 8138259) (lf 216399) (lf 8138259) (lf 8138259)) (node (lf 23802499729) (lf 17066620905500) (lf 23802499729) (lf 23802499729)) (node (lf 6020121941324106766) (lf 34143796296) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 28087851) (lf 8174201649253396) (lf 28087851) (lf 28087851)))) (node (node (node (lf 6977933276680327) (lf 65400551) (lf 8387373225773104) (lf 6977933276680327)) (node (lf 84643) (lf 42810398) (lf 84643) (lf 84643)) (node (lf 47534745) (lf 7893279110618152) (lf 47534745) (lf 47534745)) (node (lf 111315) (lf 28363014180) (lf 111315) (lf 111315))) (node (node (lf 27560059533) (lf 209815) (lf 27560059533) (lf 27560059533)) (node (lf 31319216805) (lf 17061789054992) (lf 31319216805) (lf 31319216805)) (node (lf 25683648159) (lf 23386423342) (lf 25683648159) (lf 25683648159)) (node (lf 24422941) (lf 16383606840388) (lf 24422941) (lf 24422941))) (node (node (lf 23798817421) (lf 204081) (lf 23798817421) (lf 23798817421)) (node (lf 14914708015) (lf 25004373016) (lf 14914708015) (lf 14914708015)) (node (lf 8177645701663940) (lf 48791610) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61196965) (lf 12116139466764) (lf 61196965) (lf 61196965))) (node (node (lf 19253271211028) (lf 215387) (lf 19253271211028) (lf 19253271211028)) (node (lf 5516420680164066322) (lf 52465692) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8389164117101710) (lf 17482429036622) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 12815647313020972) (lf 13079022697510) (lf 12815647313020972) (lf 12815647313020972)))))) (node (node (node (node (node (lf 5637) (lf 31869737645) (lf 16789874468902) (lf 5637)) (node (lf 40185493) (lf 213345) (lf 40185493) (lf 40185493)) (node (lf 32664021683) (lf 28486707228) (lf 32664021683) (lf 32664021683)) (node (lf 13040393801) (lf 34146942036) (lf 13040393801) (lf 13040393801))) (node (node (lf 3359904261) (lf 66973367) (lf 3359904261) (lf 3359904261)) (node (lf 6050564613) (lf 11979780283432) (lf 6050564613) (lf 6050564613)) (node (lf 33333799080) (lf 12392071194664) (lf 33333799080) (lf 33333799080)) (node (lf 126675) (lf 28364587050) (lf 126675) (lf 126675))) (node (node (lf 14041896524426) (lf 201993) (lf 14041896524426) (lf 14041896524426)) (node (lf 61170345) (lf 6063276210278416) (lf 61170345) (lf 61170345)) (node (lf 17480431529134) (lf 30110433326) (lf 17480431529134) (lf 17480431529134)) (node (lf 59095757) (lf 16386966215788) (lf 59095757) (lf 59095757))) (node (node (lf 28097987217) (lf 205107) (lf 28097987217) (lf 28097987217)) (node (lf 8468059663) (lf 17062862815256) (lf 8468059663) (lf 8468059663)) (node (lf 8177645701662856) (lf 14043770296378) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 64342693) (lf 16376747056140) (lf 64342693) (lf 64342693)))) (node (node (node (lf 75399) (lf 34288291535) (lf 14317583900722) (lf 75399)) (node (lf 41760403) (lf 203117) (lf 41760403) (lf 41760403)) (node (lf 92851) (lf 6415946446563358) (lf 92851) (lf 92851)) (node (lf 30253882057) (lf 15346490689544) (lf 30253882057) (lf 30253882057))) (node (node (lf 27017941639) (lf 33355323) (lf 27017941639) (lf 27017941639)) (node (lf 30781295237) (lf 15419384053818) (lf 30781295237) (lf 30781295237)) (node (lf 65896123) (lf 28498241576) (lf 65896123) (lf 65896123)) (node (lf 31765017) (lf 14522132745252) (lf 31765017) (lf 31765017))) (node (node (lf 21378702983) (lf 210195) (lf 21378702983) (lf 21378702983)) (node (lf 31590276779) (lf 8737700825816080) (lf 31590276779) (lf 31590276779)) (node (lf 5840189336398889988) (lf 7472854959427636) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 7931769028452512) (lf 7328538151626760) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 7400970914441363) (lf 197951) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32123999911) (lf 39909400) (lf 32123999911) (lf 32123999911)) (node (lf 5984022775292528652) (lf 14183613110336) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 8671741968485542) (lf 12253578945550) (lf 8671741968485542) (lf 8671741968485542)))) (node (node (node (lf 9710085) (lf 8813030826419378) (lf 7329778860313636) (lf 9710085)) (node (lf 10069198377858070) (lf 213369) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 32930876053) (lf 14039999610910) (lf 32930876053) (lf 32930876053)) (node (lf 108179) (lf 14523737072652) (lf 108179) (lf 108179))) (node (node (lf 37558923) (lf 17557085600958) (lf 37558923) (lf 37558923)) (node (lf 6415535501558918) (lf 54101582) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 92332) (lf 26888671276) (lf 92332) (lf 92332)) (node (lf 47643) (lf 14527770435622) (lf 47643) (lf 47643))) (node (node (lf 2285640201) (lf 213279) (lf 2285640201) (lf 2285640201)) (node (lf 14641547789) (lf 26881331216) (lf 14641547789) (lf 14641547789)) (node (lf 60658375) (lf 25012237366) (lf 60658375) (lf 60658375)) (node (lf 120549) (lf 6274243931687944) (lf 120549) (lf 120549))) (node (node (lf 28635900549) (lf 213321) (lf 28635900549) (lf 28635900549)) (node (lf 6589010449) (lf 12530044393500) (lf 6589010449) (lf 6589010449)) (node (lf 7754883078391948) (lf 63552) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 17073763371208) (lf 12116141563924) (lf 17073763371208) (lf 17073763371208)))) (node (node (node (lf 10228231) (lf 17075377121460) (lf 8175028698899494) (lf 10228231)) (node (lf 30241275537) (lf 26213891100) (lf 30241275537) (lf 30241275537)) (node (lf 48058007) (lf 30106239006) (lf 48058007) (lf 48058007)) (node (lf 8599858840176788) (lf 14521860114452) (lf 8599858840176788) (lf 8599858840176788))) (node (node (lf 10342375949) (lf 197891) (lf 10342375949) (lf 10342375949)) (node (lf 23800925861) (lf 66684542) (lf 23800925861) (lf 23800925861)) (node (lf 8470158879) (lf 7471892081439790) (lf 8470158879) (lf 8470158879)) (node (lf 108187) (lf 14527773581362) (lf 108187) (lf 108187))) (node (node (lf 23794622093) (lf 208167) (lf 23794622093) (lf 23794622093)) (node (lf 62216845) (lf 21246262296) (lf 62216845) (lf 62216845)) (node (lf 28104298181) (lf 14180672379958) (lf 28104298181) (lf 28104298181)) (node (lf 27576901) (lf 8177086256685064) (lf 27576901) (lf 27576901))) (node (node (lf 40185479) (lf 211285) (lf 40185479) (lf 40185479)) (node (lf 23802239120) (lf 24981304348) (lf 23802239120) (lf 23802239120)) (node (lf 28105873039) (lf 15420575760460) (lf 28105873039) (lf 28105873039)) (node (lf 65920747) (lf 12254120535076) (lf 65920747) (lf 65920747))))) (node (node (node (node (lf 9735) (lf 31871047852) (lf 14316510158890) (lf 9735)) (node (lf 42283669) (lf 221537) (lf 42283669) (lf 42283669)) (node (lf 6556824359486610) (lf 66649116) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 10891858449) (lf 34150087776) (lf 10891858449) (lf 10891858449))) (node (node (lf 9808650761) (lf 31779433) (lf 9808650761) (lf 9808650761)) (node (lf 13566757381) (lf 15419380908078) (lf 13566757381) (lf 13566757381)) (node (lf 33333268632) (lf 7260510164118568) (lf 33333268632) (lf 33333268632)) (node (lf 126615) (lf 28366684210) (lf 126615) (lf 126615))) (node (node (lf 4165213703) (lf 203021) (lf 4165213703) (lf 4165213703)) (node (lf 6320051723) (lf 7259544870211600) (lf 6320051723) (lf 6320051723)) (node (lf 8949980942916766) (lf 33331671086) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 48719) (lf 11013942417416) (lf 48719) (lf 48719))) (node (node (lf 7330465535302796) (lf 212277) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 23802500775) (lf 26883428376) (lf 23802500775) (lf 23802500775)) (node (lf 54368971) (lf 30113579066) (lf 54368971) (lf 54368971)) (node (lf 31248999) (lf 8314800625960972) (lf 31248999) (lf 31248999)))) (node (node (node (lf 99979) (lf 17486886587566) (lf 16791485081650) (lf 99979)) (node (lf 49100427) (lf 201071) (lf 49100427) (lf 49100427)) (node (lf 47539877) (lf 12390744746014) (lf 47539877) (lf 47539877)) (node (lf 15421268400328) (lf 14523736024072) (lf 15421268400328) (lf 15421268400328))) (node (node (lf 27022140041) (lf 65922747) (lf 27022140041) (lf 27022140041)) (node (lf 8033879178167428) (lf 30115938368) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 49108635) (lf 33330098216) (lf 49108635) (lf 49108635)) (node (lf 56994457) (lf 14525353983012) (lf 56994457) (lf 56994457))) (node (node (lf 27829019279) (lf 211225) (lf 27829019279) (lf 27829019279)) (node (lf 8245948021818506) (lf 12526288923664) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 28641168005) (lf 27696077876) (lf 28641168005) (lf 28641168005)) (node (lf 52837) (lf 12116138418184) (lf 52837) (lf 52837))) (node (node (lf 7121154581) (lf 215361) (lf 7121154581) (lf 7121154581)) (node (lf 25681546895) (lf 11840967949340) (lf 25681546895) (lf 25681546895)) (node (lf 31863445189) (lf 17482160576576) (lf 31863445189) (lf 31863445189)) (node (lf 12674634408839208) (lf 6696319766251534) (lf 12674634408839208) (lf 12674634408839208)))) (node (node (node (lf 39129733) (lf 16271059509) (lf 8315216164049956) (lf 39129733)) (node (lf 25677872795) (lf 201607) (lf 25677872795) (lf 25677872795)) (node (lf 15988452915) (lf 21238939678) (lf 15988452915) (lf 15988452915)) (node (lf 15725791765) (lf 14522126978062) (lf 15725791765) (lf 15725791765))) (node (node (lf 44899979) (lf 33356409) (lf 44899979) (lf 44899979)) (node (lf 8104935922943110) (lf 17483252431956) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740697631) (lf 30109909036) (lf 8740697631) (lf 8740697631)) (node (lf 63051) (lf 16795915839526) (lf 63051) (lf 63051))) (node (node (lf 10876100105) (lf 220447) (lf 10876100105) (lf 10876100105)) (node (lf 45438629) (lf 14175572106256) (lf 45438629) (lf 45438629)) (node (lf 8106588688450694) (lf 13768341880886) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 120551) (lf 6204150064894984) (lf 120551) (lf 120551))) (node (node (lf 7471476828873860) (lf 211277) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8737018385) (lf 14591904996380) (lf 8737018385) (lf 8737018385)) (node (lf 8318658068973708) (lf 7473132521691208) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 17073763356840) (lf 14315164835860) (lf 17073763356840) (lf 17073763356840)))) (node (node (node (lf 37556871) (lf 126583) (lf 8177090283216934) (lf 37556871)) (node (lf 30107057296) (lf 30115938332) (lf 30107057296) (lf 30107057296)) (node (lf 8668436843023510) (lf 34132786206) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 61017) (lf 14525349788692) (lf 61017) (lf 61017))) (node (node (lf 4829408839209325572) (lf 201987) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 23800925833) (lf 7469551592681488) (lf 23800925833) (lf 23800925833)) (node (lf 5733016363415923758) (lf 8949635720180782) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 8811378329097370) (lf 16795918985266) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 28089589385) (lf 204075) (lf 28089589385) (lf 28089589385)) (node (lf 8468586027) (lf 22588444696) (lf 8468586027) (lf 8468586027)) (node (lf 31325523593) (lf 47773750) (lf 31325523593) (lf 31325523593)) (node (lf 28625445) (lf 11014211902476) (lf 28625445) (lf 28625445))) (node (node (lf 41758343) (lf 218453) (lf 41758343) (lf 41758343)) (node (lf 7933291059) (lf 27669331996) (lf 7933291059) (lf 7933291059)) (node (lf 32132404935) (lf 8953900354302028) (lf 32132404935) (lf 32132404935)) (node (lf 8812479994762410) (lf 15964972306468) (lf 8812479994762410) (lf 8812479994762410))))) (node (node (node (node (lf 34323) (lf 17074804303) (lf 12255731147824) (lf 34323)) (node (lf 56967833) (lf 207203) (lf 56967833) (lf 56967833)) (node (lf 8527424342803602) (lf 7259546749259806) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 11828556983734288) (lf 34156379256) (lf 11828556983734288) (lf 11828556983734288))) (node (node (lf 4758337232222555140) (lf 65400553) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5263726380768838660) (lf 47269428) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16525325875) (lf 14591099699240) (lf 16525325875) (lf 16525325875)) (node (lf 23374409) (lf 28371402820) (lf 23374409) (lf 23374409))) (node (node (lf 10615529999) (lf 200975) (lf 10615529999) (lf 10615529999)) (node (lf 5372024291182269986) (lf 8737288508952592) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 36419) (lf 17478134069294) (lf 36419) (lf 36419)) (node (lf 114383) (lf 8172413332232200) (lf 114383) (lf 114383))) (node (node (lf 6040083) (lf 210231) (lf 6040083) (lf 6040083)) (node (lf 25682075303) (lf 27688737816) (lf 25682075303) (lf 25682075303)) (node (lf 8247326714725514) (lf 48822330) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62771943) (lf 8315212942824460) (lf 62771943) (lf 62771943)))) (node (node (node (lf 68101) (lf 8953285932850350) (lf 16244145182788) (lf 68101)) (node (lf 19520230533132) (lf 218023) (lf 19520230533132) (lf 19520230533132)) (node (lf 92821) (lf 8738252460682270) (lf 92821) (lf 92821)) (node (lf 15421267873936) (lf 15971274248200) (lf 15421267873936) (lf 15421267873936))) (node (node (lf 7048439726935172) (lf 32828013) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 7394316839) (lf 99904) (lf 7394316839) (lf 7394316839)) (node (lf 33738815147) (lf 23398997036) (lf 33738815147) (lf 33738815147)) (node (lf 65385161) (lf 15972892200996) (lf 65385161) (lf 65385161))) (node (node (lf 27829026447) (lf 220441) (lf 27829026447) (lf 27829026447)) (node (lf 6588487181) (lf 25002275856) (lf 6588487181) (lf 6588487181)) (node (lf 7473132551373956) (lf 33333243956) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 54887) (lf 16239307053064) (lf 54887) (lf 54887))) (node (node (lf 4974933052512019460) (lf 198981) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 6697148857535630) (lf 41434140) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 28105345677) (lf 17482429013056) (lf 28105345677) (lf 28105345677)) (node (lf 12674634408300584) (lf 6696732083115022) (lf 12674634408300584) (lf 12674634408300584)))) (node (node (node (lf 43326085) (lf 6705727163172169780) (lf 8177090014781476) (lf 43326085)) (node (lf 25677344399) (lf 210303) (lf 25677344399) (lf 25677344399)) (node (lf 10915272581735446) (lf 27421874206) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 6128982939130169364) (lf 14526153525262) (lf 6128982939130169364) (lf 6128982939130169364))) (node (node (lf 7118946179815563) (lf 33354305) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14103629349) (lf 30115952736) (lf 14103629349) (lf 14103629349)) (node (lf 17062723127) (lf 7471479764576302) (lf 17062723127) (lf 17062723127)) (node (lf 113363) (lf 14526160865322) (lf 113363) (lf 113363))) (node (node (lf 10884489741) (lf 204069) (lf 10884489741) (lf 10884489741)) (node (lf 31855040141) (lf 37812240) (lf 31855040141) (lf 31855040141)) (node (lf 14112034313) (lf 47743030) (lf 14112034313) (lf 14112034313)) (node (lf 124651) (lf 6697143594672136) (lf 124651) (lf 124651))) (node (node (lf 8139287) (lf 210255) (lf 8139287) (lf 8139287)) (node (lf 10700453750265872) (lf 17478134029340) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 14918915599) (lf 15420038889544) (lf 14918915599) (lf 14918915599)) (node (lf 28628523) (lf 5851895635134484) (lf 28628523) (lf 28628523)))) (node (node (node (lf 52240007) (lf 31247927) (lf 8315629286219818) (lf 52240007)) (node (lf 20003) (lf 14594742986782) (lf 20003) (lf 20003)) (node (lf 48059033) (lf 6345166727175208) (lf 48059033) (lf 48059033)) (node (lf 36375) (lf 16383594257428) (lf 36375) (lf 36375))) (node (node (lf 23257750155) (lf 206083) (lf 23257750155) (lf 23257750155)) (node (lf 31317118601) (lf 12801165244432) (lf 31317118601) (lf 31317118601)) (node (lf 25684696735) (lf 15416541872174) (lf 25684696735) (lf 25684696735)) (node (lf 25475613) (lf 16795922131006) (lf 25475613) (lf 25475613))) (node (node (lf 21647137417) (lf 198961) (lf 21647137417) (lf 21647137417)) (node (lf 6589009423) (lf 12527362665496) (lf 6589009423) (lf 6589009423)) (node (lf 31325522569) (lf 14043757707322) (lf 31325522569) (lf 31325522569)) (node (lf 62247653) (lf 11291505739788) (lf 62247653) (lf 62247653))) (node (node (lf 78361) (lf 217431) (lf 78361) (lf 78361)) (node (lf 15449482771) (lf 32538652) (lf 15449482771) (lf 15449482771)) (node (lf 8389164252632262) (lf 33340059726) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16805841485) (lf 11704633152550) (lf 16805841485) (lf 16805841485))))) (node (node (node (node (lf 75397) (lf 12886153764576302) (lf 16241460828208) (lf 75397)) (node (lf 7616019) (lf 202089) (lf 7616019) (lf 7616019)) (node (lf 15717393941) (lf 11978412153886) (lf 15717393941) (lf 15717393941)) (node (lf 28105874065) (lf 28364553770) (lf 28105874065) (lf 28105874065))) (node (node (lf 20573393543) (lf 17144231350488) (lf 20573393543) (lf 20573393543)) (node (lf 24337795717) (lf 47737891) (lf 24337795717) (lf 24337795717)) (node (lf 11056284949042202) (lf 7472853348814888) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 31769177) (lf 31999213678) (lf 31769177) (lf 31769177))) (node (node (lf 4866635141830415366) (lf 213265) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 25144679083) (lf 11839094151184) (lf 25144679083) (lf 25144679083)) (node (lf 100933) (lf 17066620911668) (lf 100933) (lf 100933)) (node (lf 12391577405141072) (lf 7328125834763272) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 40708755) (lf 210235) (lf 40708755) (lf 40708755)) (node (lf 32128197295) (lf 30104666136) (lf 32128197295) (lf 32128197295)) (node (lf 10891856397) (lf 14595394670656) (lf 10891856397) (lf 10891856397)) (node (lf 62770887) (lf 8385994004389900) (lf 62770887) (lf 62770887)))) (node (node (node (lf 18092549) (lf 64349875) (lf 16386952846444) (lf 18092549)) (node (lf 19528687036428) (lf 207221) (lf 19528687036428) (lf 19528687036428)) (node (lf 64318101) (lf 8738527338591262) (lf 64318101) (lf 64318101)) (node (lf 42515) (lf 16795907975176) (lf 42515) (lf 42515))) (node (node (lf 3938827) (lf 6885977045520137278) (lf 3938827) (lf 3938827)) (node (lf 5299825134215644166) (lf 52512328) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 48851116) (lf 24472742956) (lf 48851116) (lf 48851116)) (node (lf 48733) (lf 14522670142502) (lf 48733) (lf 48733))) (node (node (lf 7259959083474570) (lf 217373) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 14641550861) (lf 37781520) (lf 14641550861) (lf 14641550861)) (node (lf 101959) (lf 12806267106358) (lf 101959) (lf 101959)) (node (lf 54851) (lf 7329637663262728) (lf 54851) (lf 54851))) (node (node (lf 28635900563) (lf 206149) (lf 28635900563) (lf 28635900563)) (node (lf 8386960790473870) (lf 22565376028) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 29715958413) (lf 28486707264) (lf 29715958413) (lf 29715958413)) (node (lf 33481411273) (lf 8386956345506830) (lf 33481411273) (lf 33481411273)))) (node (node (node (lf 51726981) (lf 33484548789) (lf 6908253855309862) (lf 51726981)) (node (lf 7824008820894862) (lf 42803216) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 48064151) (lf 28495620126) (lf 48064151) (lf 48064151)) (node (lf 32939281045) (lf 16383592684558) (lf 32939281045) (lf 32939281045))) (node (node (lf 10342373899) (lf 32817729) (lf 10342373899) (lf 10342373899)) (node (lf 6587435529) (lf 83580) (lf 6587435529) (lf 6587435529)) (node (lf 8471211551) (lf 8738254608165934) (lf 8471211551) (lf 8471211551)) (node (lf 114379) (lf 16383600024618) (lf 114379) (lf 114379))) (node (node (lf 9575653213215752) (lf 200999) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 31856089741) (lf 39860248) (lf 31856089741) (lf 31856089741)) (node (lf 14114132489) (lf 26891292726) (lf 14114132489) (lf 14114132489)) (node (lf 8530729332999330) (lf 8175024672367624) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 8138247) (lf 218447) (lf 8138247) (lf 8138247)) (node (lf 23801975441) (lf 17478939338780) (lf 23801975441) (lf 23801975441)) (node (lf 6020685853485732878) (lf 17481623730248) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62773995) (lf 8596414117465108) (lf 62773995) (lf 62773995)))) (node (node (node (lf 70153) (lf 65400503) (lf 8177091625394224) (lf 70153)) (node (lf 85667) (lf 41453086) (lf 85667) (lf 85667)) (node (lf 65366697) (lf 23397948456) (lf 65366697) (lf 65366697)) (node (lf 111303) (lf 22053699108) (lf 111303) (lf 111303))) (node (node (lf 27560057477) (lf 220075) (lf 27560057477) (lf 27560057477)) (node (lf 44386953) (lf 19359873040) (lf 44386953) (lf 44386953)) (node (lf 34275684015) (lf 17478134038574) (lf 34275684015) (lf 34275684015)) (node (lf 32815693) (lf 16795923703876) (lf 32815693) (lf 32815693))) (node (node (lf 28093784717) (lf 207153) (lf 28093784717) (lf 28093784717)) (node (lf 14911036943) (lf 8738526533284888) (lf 14911036943) (lf 14911036943)) (node (lf 7614145052117128) (lf 17067426218042) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 64346853) (lf 13078212148236) (lf 64346853) (lf 64346853))) (node (node (lf 9857674860046344) (lf 218459) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5516420955041973266) (lf 53516316) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 107089) (lf 30120394836) (lf 107089) (lf 107089)) (node (lf 12814616116631596) (lf 13491339560998) (lf 12814616116631596) (lf 12814616116631596)))))) (node (node (node (node (node (lf 9733) (lf 31871060172) (lf 12117486886954) (lf 9733)) (node (lf 42283671) (lf 215393) (lf 42283671) (lf 42283671)) (node (lf 25146779283) (lf 58769436) (lf 25146779283) (lf 25146779283)) (node (lf 10892382737) (lf 17483234342996) (lf 10892382737) (lf 10892382737))) (node (node (lf 9802355205) (lf 64868023) (lf 9802355205) (lf 9802355205)) (node (lf 13567808037) (lf 13425306530856) (lf 13567808037) (lf 13567808037)) (node (lf 33333799064) (lf 7190003980462120) (lf 33333799064) (lf 33333799064)) (node (lf 108183) (lf 29975199786) (lf 108183) (lf 108183))) (node (node (lf 14041895736452) (lf 206089) (lf 14041895736452) (lf 14041895736452)) (node (lf 61166217) (lf 6555857423192080) (lf 61166217) (lf 61166217)) (node (lf 17480431529118) (lf 8741140826210350) (lf 17480431529118) (lf 17480431529118)) (node (lf 58043085) (lf 16799283079276) (lf 58043085) (lf 58043085))) (node (node (lf 6203464102779016) (lf 207155) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 14910510607) (lf 20433633304) (lf 14910510607) (lf 14910510607)) (node (lf 104011) (lf 27697650746) (lf 104011) (lf 104011)) (node (lf 60132005) (lf 16789063919628) (lf 60132005) (lf 60132005)))) (node (node (node (lf 83591) (lf 34288291503) (lf 15966851354674) (lf 83591)) (node (lf 41760395) (lf 207213) (lf 41760395) (lf 41760395)) (node (lf 47539877) (lf 12390729017374) (lf 47539877) (lf 47539877)) (node (lf 28105347729) (lf 14522125405192) (lf 28105347729) (lf 28105347729))) (node (node (lf 20573393541) (lf 66975475) (lf 20573393541) (lf 20573393541)) (node (lf 30783392389) (lf 48842298) (lf 30783392389) (lf 30783392389)) (node (lf 49112747) (lf 8951421621282856) (lf 49112747) (lf 49112747)) (node (lf 59093717) (lf 14522669618212) (lf 59093717) (lf 59093717))) (node (node (lf 27821153927) (lf 198933) (lf 27821153927) (lf 27821153927)) (node (lf 6556273527833738) (lf 11976548834320) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 5840189336935760900) (lf 26890768436) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 15491736383648) (lf 11291504691208) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 76309) (lf 209815) (lf 76309) (lf 76309)) (node (lf 25681548943) (lf 34131213336) (lf 25681548943) (lf 25681548943)) (node (lf 5984586550283113484) (lf 53516352) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 119401) (lf 13078212672526) (lf 119401) (lf 119401)))) (node (node (node (lf 18098693) (lf 125557) (lf 8174203796737060) (lf 18098693)) (node (lf 10069198377858062) (lf 215971) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 93751) (lf 14177439088670) (lf 93751) (lf 93751)) (node (lf 109141) (lf 16795909023756) (lf 109141) (lf 109141))) (node (node (lf 40704651) (lf 17557083503806) (lf 40704651) (lf 40704651)) (node (lf 8104935923207842) (lf 15421668114516) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 97855) (lf 7473128763594796) (lf 97855) (lf 97855)) (node (lf 48667) (lf 15971282112550) (lf 48667) (lf 48667))) (node (node (lf 6581132813) (lf 215327) (lf 6581132813) (lf 6581132813)) (node (lf 46488235) (lf 27418204176) (lf 46488235) (lf 46488235)) (node (lf 52792967) (lf 8738530559816758) (lf 52792967) (lf 52792967)) (node (lf 124645) (lf 6696456399899656) (lf 124645) (lf 124645))) (node (node (lf 12389946041476) (lf 214345) (lf 12389946041476) (lf 12389946041476)) (node (lf 8737021457) (lf 45111324) (lf 8737021457) (lf 8737021457)) (node (lf 8317833031813260) (lf 66649152) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 17073763371176) (lf 12253580518420) (lf 17073763371176) (lf 17073763371176)))) (node (node (node (lf 6036999) (lf 8742593090398388) (lf 8597241167111206) (lf 6036999)) (node (lf 30241272465) (lf 42762268) (lf 30241272465) (lf 30241272465)) (node (lf 64843431) (lf 8741138678726686) (lf 64843431) (lf 64843431)) (node (lf 8600133718083732) (lf 14522128550932) (lf 8600133718083732) (lf 8600133718083732))) (node (node (lf 10346570253) (lf 199555) (lf 10346570253) (lf 10346570253)) (node (lf 44388005) (lf 33337178232) (lf 44388005) (lf 44388005)) (node (lf 17062194735) (lf 25010140206) (lf 17062194735) (lf 17062194735)) (node (lf 128715) (lf 15971285258290) (lf 128715) (lf 128715))) (node (node (lf 28089589389) (lf 197931) (lf 28089589389) (lf 28089589389)) (node (lf 8315629705185420) (lf 8736602387921944) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 31325523653) (lf 28501911606) (lf 31325523653) (lf 31325523653)) (node (lf 27576869) (lf 8317823746088968) (lf 27576869) (lf 27576869))) (node (node (lf 48050839) (lf 212309) (lf 48050839) (lf 48050839)) (node (lf 23802237072) (lf 48788508) (lf 23802237072) (lf 23802237072)) (node (lf 32132931271) (lf 33339535436) (lf 32132931271) (lf 32132931271)) (node (lf 62772939) (lf 13078754262052) (lf 62772939) (lf 62772939))))) (node (node (node (node (lf 34311) (lf 16317982808236) (lf 15965777612842) (lf 34311)) (node (lf 40184457) (lf 197987) (lf 40184457) (lf 40184457)) (node (lf 8527424343074466) (lf 33318563868) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 13040392721) (lf 17072527568992) (lf 13040392721) (lf 13040392721))) (node (node (lf 9808654857) (lf 13237654830239832) (lf 9808654857) (lf 9808654857)) (node (lf 5262036981152760836) (lf 45696558) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 95803) (lf 24471694376) (lf 95803) (lf 95803)) (node (lf 8670640303869078) (lf 29977296946) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 10607664647) (lf 206093) (lf 10607664647) (lf 10607664647)) (node (lf 7931188747) (lf 7470651104317456) (lf 7931188747) (lf 7931188747)) (node (lf 17071665) (lf 45676590) (lf 17071665) (lf 17071665)) (node (lf 65119) (lf 5850244757067784) (lf 65119) (lf 65119))) (node (node (lf 7330465535302792) (lf 214325) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 25682075307) (lf 7473126079240216) (lf 25682075307) (lf 25682075307)) (node (lf 61709003) (lf 8741142436823098) (lf 61709003) (lf 61709003)) (node (lf 27577927) (lf 6203875723856908) (lf 27577927) (lf 27577927)))) (node (node (node (lf 83603) (lf 16455422287022) (lf 14319194513470) (lf 83603)) (node (lf 12803069781130) (lf 203119) (lf 12803069781130) (lf 12803069781130)) (node (lf 47539861) (lf 6556821374921758) (lf 47539861) (lf 47539861)) (node (lf 14390073069712) (lf 14525346642952) (lf 14390073069712) (lf 14390073069712))) (node (node (lf 5921439234722948) (lf 65918651) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8034428933981316) (lf 32803) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 65894059) (lf 44103720) (lf 65894059) (lf 65894059)) (node (lf 59093705) (lf 14526159292452) (lf 59093705) (lf 59093705))) (node (node (lf 23529856651) (lf 213273) (lf 23529856651) (lf 23529856651)) (node (lf 8245948290253962) (lf 24465402896) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 30791801541) (lf 28501387316) (lf 30791801541) (lf 30791801541)) (node (lf 54885) (lf 12253577372680) (lf 54885) (lf 54885))) (node (node (lf 11416121877) (lf 217409) (lf 11416121877) (lf 11416121877)) (node (lf 32128196263) (lf 12528165338140) (lf 32128196263) (lf 32128196263)) (node (lf 27567950477) (lf 54041664) (lf 27567950477) (lf 27567950477)) (node (lf 12673603213496360) (lf 6203875992292366) (lf 12673603213496360) (lf 12673603213496360)))) (node (node (node (lf 43324037) (lf 16807930421) (lf 7330466055086116) (lf 43324037)) (node (lf 25677872791) (lf 212349) (lf 25677872791) (lf 25677872791)) (node (lf 7395364375) (lf 17475986554910) (lf 7395364375) (lf 7395364375)) (node (lf 6128983214411523140) (lf 14522663851022) (lf 6128983214411523140) (lf 6128983214411523140))) (node (node (lf 53288587) (lf 33356385) (lf 53288587) (lf 53288587)) (node (lf 86569) (lf 58803808) (lf 86569) (lf 86569)) (node (lf 17062723131) (lf 33331146796) (lf 17062723131) (lf 17062723131)) (node (lf 38427) (lf 14523476500522) (lf 38427) (lf 38427))) (node (node (lf 10884489743) (lf 198949) (lf 10884489743) (lf 10884489743)) (node (lf 31855040165) (lf 28491950096) (lf 31855040165) (lf 31855040165)) (node (lf 102985) (lf 14043220836406) (lf 102985) (lf 102985)) (node (lf 124647) (lf 6696731277808648) (lf 124647) (lf 124647))) (node (node (lf 14592727393412) (lf 212301) (lf 14592727393412) (lf 14592727393412)) (node (lf 5478632320136138768) (lf 45636636) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 106063) (lf 27432884296) (lf 106063) (lf 106063)) (node (lf 17073762832552) (lf 16239310198804) (lf 17073762832552) (lf 17073762832552)))) (node (node (node (lf 39654023) (lf 31780407) (lf 8319477040074790) (lf 39654023)) (node (lf 15414813339792) (lf 83484) (lf 15414813339792) (lf 15414813339792)) (node (lf 48065193) (lf 17063669198878) (lf 48065193) (lf 48065193)) (node (lf 45591) (lf 14526155098132) (lf 45591) (lf 45591))) (node (node (lf 4830535838627795972) (lf 203659) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31319216807) (lf 20438855696) (lf 31319216807) (lf 31319216807)) (node (lf 5733016363415919646) (lf 14042147094574) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 113245) (lf 15971288404030) (lf 113245) (lf 113245))) (node (node (lf 23798817423) (lf 207147) (lf 23798817423) (lf 23798817423)) (node (lf 6589011471) (lf 23393754136) (lf 6589011471) (lf 6589011471)) (node (lf 31327621829) (lf 34139077686) (lf 31327621829) (lf 31327621829)) (node (lf 30722629) (lf 6202226456402956) (lf 30722629) (lf 30722629))) (node (node (lf 48053911) (lf 221525) (lf 48053911) (lf 48053911)) (node (lf 15449483827) (lf 28476211228) (lf 15449483827) (lf 15449483827)) (node (lf 27836386959) (lf 17482160601164) (lf 27836386959) (lf 27836386959)) (node (lf 121453) (lf 16239850215460) (lf 121453) (lf 121453))))) (node (node (node (node (lf 4650039322884967428) (lf 17074789935) (lf 13492681738288) (lf 4650039322884967428)) (node (lf 7610840062175368) (lf 209251) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 92725) (lf 22590017566) (lf 92725) (lf 92725)) (node (lf 11828556983210000) (lf 66649212) (lf 11828556983210000) (lf 11828556983210000))) (node (node (lf 4758337233296296964) (lf 65399529) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 5263726381305709572) (lf 51210292) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 7932237339) (lf 15415736565800) (lf 7932237339) (lf 7932237339)) (node (lf 31765077) (lf 31193907304) (lf 31765077) (lf 31765077))) (node (node (lf 10611334663) (lf 206095) (lf 10611334663) (lf 10611334663)) (node (lf 5372023466279846922) (lf 11564231970832) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 101059) (lf 24474840116) (lf 101059) (lf 101059)) (node (lf 130783) (lf 11014210853896) (lf 130783) (lf 130783))) (node (node (lf 13380115) (lf 213303) (lf 13380115) (lf 13380115)) (node (lf 23802498703) (lf 7895888303269912) (lf 23802498703) (lf 23802498703)) (node (lf 105037) (lf 34140126266) (lf 105037) (lf 105037)) (node (lf 64869095) (lf 7330462833860620) (lf 64869095) (lf 64869095)))) (node (node (node (lf 3412485) (lf 124531) (lf 16793901000772) (lf 3412485)) (node (lf 9998687764228108) (lf 199029) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 125621) (lf 8949358694788126) (lf 125621) (lf 125621)) (node (lf 108115) (lf 15972884860936) (lf 108115) (lf 108115))) (node (node (lf 7048439728771718) (lf 13378667733375068) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 7394315783) (lf 33337176128) (lf 7394315783) (lf 7394315783)) (node (lf 8809174868251802) (lf 12392608065580) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 56988313) (lf 16246159497252) (lf 56988313) (lf 56988313))) (node (node (lf 6132957785691270) (lf 211229) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 14642600491) (lf 12801182561296) (lf 14642600491) (lf 14642600491)) (node (lf 8036082504795268) (lf 47249460) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 58983) (lf 16789062871048) (lf 58983) (lf 58983))) (node (node (lf 4974933053048890372) (lf 200005) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8386960926004390) (lf 17063668104220) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 31867642573) (lf 15421642156096) (lf 31867642573) (lf 31867642573)) (node (lf 33481412297) (lf 6697144399978510) (lf 33481412297) (lf 33481412297)))) (node (node (node (lf 51714693) (lf 33484564181) (lf 6204154091426854) (lf 51714693)) (node (lf 7821947101064334) (lf 211867) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 10915272581729302) (lf 14040012199966) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 6128983214008076308) (lf 14527764144142) (lf 6128983214008076308) (lf 6128983214008076308))) (node (node (lf 72205) (lf 33342017) (lf 72205) (lf 72205)) (node (lf 6587436553) (lf 17484863044704) (lf 6587436553) (lf 6587436553)) (node (lf 8740691487) (lf 24204830766) (lf 8740691487) (lf 8740691487)) (node (lf 113355) (lf 14527771484202) (lf 113355) (lf 113355))) (node (node (lf 10884489737) (lf 207141) (lf 10884489737) (lf 10884489737)) (node (lf 46488229) (lf 34129116176) (lf 46488229) (lf 46488229)) (node (lf 14114132549) (lf 17066889347126) (lf 14114132549) (lf 14114132549)) (node (lf 120515) (lf 7330462296989704) (lf 120515) (lf 120515))) (node (node (lf 6565383) (lf 213327) (lf 6565383) (lf 6565383)) (node (lf 10700453749739536) (lf 24175994908) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 14918913551) (lf 33338486856) (lf 14918913551) (lf 14918913551)) (node (lf 29152843) (lf 6203876797598740) (lf 29152843) (lf 29152843)))) (node (node (node (lf 43855495) (lf 65400563) (lf 8316592164207664) (lf 43855495)) (node (lf 22051) (lf 15419376713758) (lf 22051) (lf 22051)) (node (lf 65367721) (lf 11979754331176) (lf 65367721) (lf 65367721)) (node (lf 60951) (lf 16795911120916) (lf 60951) (lf 60951))) (node (node (lf 27560057483) (lf 207763) (lf 27560057483) (lf 27560057483)) (node (lf 46486181) (lf 19344144400) (lf 46486181) (lf 46486181)) (node (lf 34275686063) (lf 45645870) (lf 34275686063) (lf 34275686063)) (node (lf 24422989) (lf 14527778299972) (lf 24422989) (lf 24422989))) (node (node (lf 23794621065) (lf 201009) (lf 23794621065) (lf 23794621065)) (node (lf 14911036967) (lf 7471614250740760) (lf 14911036967) (lf 14911036967)) (node (lf 31329723081) (lf 14181197185082) (lf 31329723081) (lf 31329723081)) (node (lf 64344805) (lf 11428944694284) (lf 64344805) (lf 64344805))) (node (node (lf 19244814706696) (lf 210267) (lf 19244814706696) (lf 19244814706696)) (node (lf 5514450355327091730) (lf 34124365852) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 7825252091006094) (lf 54065230) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16805829165) (lf 12116950016038) (lf 16805829165) (lf 16805829165))))) (node (node (node (node (lf 83589) (lf 12886153763527726) (lf 16791216646192) (lf 83589)) (node (lf 7616011) (lf 207209) (lf 7616011) (lf 7616011)) (node (lf 15717386773) (lf 7259959066123294) (lf 15717386773) (lf 15717386773)) (node (lf 30253883081) (lf 14518904167432) (lf 30253883081) (lf 30253883081))) (node (node (lf 22720877191) (lf 128635) (lf 22720877191) (lf 22720877191)) (node (lf 30783394469) (lf 47793718) (lf 30783394469) (lf 30783394469)) (node (lf 50165427) (lf 26887622696) (lf 50165427) (lf 50165427)) (node (lf 25473561) (lf 32002359406) (lf 25473561) (lf 25473561))) (node (node (lf 4866635143709728266) (lf 215313) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 23533541003) (lf 7189451003418640) (lf 23533541003) (lf 23533541003)) (node (lf 11428729413) (lf 24191729716) (lf 11428729413) (lf 11428729413)) (node (lf 30257029793) (lf 8172550771186696) (lf 30257029793) (lf 30257029793))) (node (node (lf 47000211) (lf 212283) (lf 47000211) (lf 47000211)) (node (lf 32124526223) (lf 8741137873420312) (lf 32124526223) (lf 32124526223)) (node (lf 14651005453) (lf 52465728) (lf 14651005453) (lf 14651005453)) (node (lf 62770855) (lf 11015017736206) (lf 62770855) (lf 62770855)))) (node (node (node (lf 5511685) (lf 65924851) (lf 16799269709932) (lf 5511685)) (node (lf 81439) (lf 209269) (lf 81439) (lf 81439)) (node (lf 47532693) (lf 12803061609502) (lf 47532693) (lf 47532693)) (node (lf 109267) (lf 14519710525452) (lf 109267) (lf 109267))) (node (node (lf 11278859) (lf 34291445439) (lf 11278859) (lf 11278859)) (node (lf 5299825683971458054) (lf 53560908) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 95412) (lf 45121580) (lf 95412) (lf 95412)) (node (lf 47699) (lf 14523743888422) (lf 47699) (lf 47699))) (node (node (lf 7259959083474566) (lf 218397) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 6588484109) (lf 17061789073424) (lf 6588484109) (lf 6588484109)) (node (lf 20746823) (lf 7190418176373814) (lf 20746823) (lf 20746823)) (node (lf 58947) (lf 8174062599686152) (lf 58947) (lf 58947))) (node (node (lf 24333593221) (lf 209221) (lf 24333593221) (lf 24333593221)) (node (lf 90673) (lf 44060700) (lf 90673) (lf 90673)) (node (lf 31863442061) (lf 58769472) (lf 31863442061) (lf 31863442061)) (node (lf 33481411241) (lf 11291507836948) (lf 33481411241) (lf 33481411241)))) (node (node (node (lf 6907426824589445) (lf 32943483573) (lf 7330466323521574) (lf 6907426824589445)) (node (lf 7824008685366414) (lf 15419375140888) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 64843443) (lf 8740314044999710) (lf 64843443) (lf 64843443)) (node (lf 8600134121530564) (lf 16795909548046) (lf 8600134121530564) (lf 8600134121530564))) (node (node (lf 10346568203) (lf 31769153) (lf 10346568203) (lf 10346568203)) (node (lf 14105727525) (lf 99964) (lf 14105727525) (lf 14105727525)) (node (lf 17062196791) (lf 12530331184174) (lf 17062196791) (lf 17062196791)) (node (lf 128735) (lf 16795916888106) (lf 128735) (lf 128735))) (node (node (lf 9575653213214728) (lf 202023) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 45435533) (lf 17062862796824) (lf 45435533) (lf 45435533)) (node (lf 5912387943877872708) (lf 27428165686) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 117349) (lf 7331424369671176) (lf 117349) (lf 117349))) (node (node (lf 14433815) (lf 221519) (lf 14433815) (lf 14433815)) (node (lf 12186746441872) (lf 24444431388) (lf 12186746441872) (lf 12186746441872)) (node (lf 6020685853485730830) (lf 27702369356) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65919723) (lf 11429486808100) (lf 65919723) (lf 65919723)))) (node (node (node (lf 3359904263) (lf 66973427) (lf 3359904263) (lf 3359904263)) (node (lf 87715) (lf 51199006) (lf 87715) (lf 87715)) (node (lf 65366681) (lf 8737704047041576) (lf 65366681) (lf 65366681)) (node (lf 126681) (lf 29973626916) (lf 126681) (lf 126681))) (node (node (lf 11839114384516) (lf 222127) (lf 11839114384516) (lf 11839114384516)) (node (lf 61166245) (lf 6062589015505936) (lf 61166245) (lf 61166245)) (node (lf 34275683999) (lf 7191379175313454) (lf 34275683999) (lf 34275683999)) (node (lf 24418845) (lf 16248990390376) (lf 24418845) (lf 24418845))) (node (node (lf 28097979021) (lf 197939) (lf 28097979021) (lf 28097979021)) (node (lf 8468059687) (lf 14039194304536) (lf 8468059687) (lf 8468059687)) (node (lf 8177095005538440) (lf 24997036090) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62245573) (lf 13490529011724) (lf 62245573) (lf 62245573))) (node (node (lf 19253271211016) (lf 221531) (lf 19253271211016) (lf 19253271211016)) (node (lf 5516420955310408722) (lf 17069842143260) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 10892384841) (lf 8741145926484052) (lf 10892384841) (lf 10892384841)) (node (lf 6561611424266754092) (lf 14315973287974) (lf 6561611424266754092) (lf 6561611424266754092)))))) (node (node (node (node (node (lf 34309) (lf 31871060140) (lf 12254925841450) (lf 34309)) (node (lf 40185481) (lf 218465) (lf 40185481) (lf 40185481)) (node (lf 32664022707) (lf 65073180) (lf 32664022707) (lf 32664022707)) (node (lf 13040393745) (lf 33344778336) (lf 13040393745) (lf 13040393745))) (node (node (lf 5509489161) (lf 8953906156129462) (lf 5509489161) (lf 5509489161)) (node (lf 7124306437) (lf 14591120418856) (lf 7124306437) (lf 7124306437)) (node (lf 17066905129112) (lf 7471478959269928) (lf 17066905129112) (lf 17066905129112)) (node (lf 126663) (lf 28366159920) (lf 126663) (lf 126663))) (node (node (lf 14041896524420) (lf 208137) (lf 14041896524420) (lf 14041896524420)) (node (lf 8174891678910600) (lf 11564216242192) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17480431525022) (lf 15416549228590) (lf 17480431525022) (lf 17480431525022)) (node (lf 30122813644) (lf 16799551514734) (lf 30122813644) (lf 30122813644))) (node (node (lf 7329364009621640) (lf 208179) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 14910508559) (lf 17475181248536) (lf 14910508559) (lf 14910508559)) (node (lf 20748875) (lf 8951011720338490) (lf 20748875) (lf 20748875)) (node (lf 118375) (lf 5992632050796556) (lf 118375) (lf 118375)))) (node (node (node (lf 99975) (lf 34288279215) (lf 16241729263666) (lf 99975)) (node (lf 49102491) (lf 209261) (lf 49102491) (lf 49102491)) (node (lf 47539861) (lf 24200636446) (lf 47539861) (lf 47539861)) (node (lf 30253882001) (lf 14522662278152) (lf 30253882001) (lf 30253882001))) (node (node (lf 22720877189) (lf 66975467) (lf 22720877189) (lf 22720877189)) (node (lf 6345029317903492) (lf 51213370) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 49112731) (lf 30108860456) (lf 49112731) (lf 49112731)) (node (lf 56994505) (lf 15348108648484) (lf 56994505) (lf 56994505))) (node (node (lf 23529857679) (lf 205077) (lf 23529857679) (lf 23529857679)) (node (lf 8245948290520738) (lf 24196966416) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 28642218693) (lf 7473129837336628) (lf 28642218693) (lf 28642218693)) (node (lf 15491736379552) (lf 11428943645704) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 3898878483) (lf 211265) (lf 3898878483) (lf 3898878483)) (node (lf 32128196267) (lf 17475181279256) (lf 32128196267) (lf 32128196267)) (node (lf 5984586550283110412) (lf 17069842143296) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 16267907625) (lf 16239308625934) (lf 16267907625) (lf 16267907625)))) (node (node (node (lf 18106885) (lf 16808995413) (lf 8596416264948772) (lf 18106885)) (node (lf 10069198377856014) (lf 221561) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8470160935) (lf 41451550) (lf 8470160935) (lf 8470160935)) (node (lf 15726848533) (lf 14519711049742) (lf 15726848533) (lf 15726848533))) (node (node (lf 44898955) (lf 17556546632894) (lf 44898955) (lf 44898955)) (node (lf 8104385361822854) (lf 55674452) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8740697655) (lf 27425544236) (lf 8740697655) (lf 8740697655)) (node (lf 42571) (lf 16246160021542) (lf 42571) (lf 42571))) (node (node (lf 10876100109) (lf 217375) (lf 10876100109) (lf 10876100109)) (node (lf 23801976461) (lf 8739762410133520) (lf 23801976461) (lf 23801976461)) (node (lf 60661447) (lf 12806282834998) (lf 60661447) (lf 60661447)) (node (lf 117443) (lf 7329775102217224) (lf 117443) (lf 117443))) (node (node (lf 14588969297028) (lf 216393) (lf 14588969297028) (lf 14588969297028)) (node (lf 6588486161) (lf 17477865592860) (lf 6588486161) (lf 6588486161)) (node (lf 8318658068976780) (lf 33318563904) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 16042568028328) (lf 13078214245396) (lf 16042568028328) (lf 16042568028328)))) (node (node (node (lf 10231303) (lf 16868812368052) (lf 8175853332626470) (lf 10231303)) (node (lf 21650550928) (lf 28496930844) (lf 21650550928) (lf 21650550928)) (node (lf 25683650215) (lf 33327476766) (lf 25683650215) (lf 25683650215)) (node (lf 48729) (lf 14522665423892) (lf 48729) (lf 48729))) (node (node (lf 10342373893) (lf 199939) (lf 10342373893) (lf 10342373893)) (node (lf 22726658697) (lf 34134097020) (lf 22726658697) (lf 22726658697)) (node (lf 17062194719) (lf 8738529486074926) (lf 17062194719) (lf 17062194719)) (node (lf 104091) (lf 16246163167282) (lf 104091) (lf 104091))) (node (node (lf 21647138441) (lf 199979) (lf 21647138441) (lf 21647138441)) (node (lf 89647) (lf 10878110940184) (lf 89647) (lf 89647)) (node (lf 31327621831) (lf 30112530486) (lf 31327621831) (lf 31327621831)) (node (lf 30726757) (lf 8388192490790920) (lf 30726757) (lf 30726757))) (node (node (lf 41758355) (lf 214357) (lf 41758355) (lf 41758355)) (node (lf 23801712784) (lf 24997032988) (lf 23801712784) (lf 23801712784)) (node (lf 28105870991) (lf 53540940) (lf 28105870991) (lf 28105870991)) (node (lf 62772907) (lf 13491071125540) (lf 62772907) (lf 62772907))))) (node (node (node (node (lf 9739) (lf 31869474988) (lf 16240655521834) (lf 9739)) (node (lf 56963733) (lf 200035) (lf 56963733) (lf 56963733)) (node (lf 8527149196461202) (lf 34124396572) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 13040390673) (lf 17484844955744) (lf 13040390673) (lf 13040390673))) (node (node (lf 4757210232804084740) (lf 33485089513) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 5263726381306497570) (lf 51207214) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8471209515) (lf 25008567336) (lf 8471209515) (lf 8471209515)) (node (lf 111193) (lf 28369829950) (lf 111193) (lf 111193))) (node (node (lf 6316368399) (lf 208141) (lf 6316368399) (lf 6316368399)) (node (lf 14376787499) (lf 7892863572529168) (lf 14376787499) (lf 14376787499)) (node (lf 42966744112) (lf 34136980526) (lf 42966744112) (lf 42966744112)) (node (lf 48671) (lf 6202088480577544) (lf 48671) (lf 48671))) (node (node (lf 7330465535301768) (lf 219445) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 23802500751) (lf 27420301336) (lf 23802500751) (lf 23802500751)) (node (lf 53843595) (lf 15418159841338) (lf 53843595) (lf 53843595)) (node (lf 27577895) (lf 8174200575511564) (lf 27577895) (lf 27577895)))) (node (node (node (lf 99987) (lf 17486886575278) (lf 16243339876414) (lf 99987)) (node (lf 3899402765) (lf 205711) (lf 3899402765) (lf 3899402765)) (node (lf 64318131) (lf 12528167971870) (lf 64318131) (lf 64318131)) (node (lf 15421268400272) (lf 14527762571272) (lf 15421268400272) (lf 15421268400272))) (node (node (lf 7047339141565572) (lf 32831085) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8034429470852228) (lf 83520) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 25684698795) (lf 34135407656) (lf 25684698795) (lf 25684698795)) (node (lf 65389273) (lf 14527769911332) (lf 65389273) (lf 65389273))) (node (node (lf 27824823947) (lf 214297) (lf 27824823947) (lf 27824823947)) (node (lf 88621) (lf 12526304652304) (lf 88621) (lf 88621)) (node (lf 28642216581) (lf 30112006196) (lf 28642216581) (lf 28642216581)) (node (lf 58981) (lf 14315161690120) (lf 58981) (lf 58981))) (node (node (lf 11422413333) (lf 219457) (lf 11422413333) (lf 11422413333)) (node (lf 32123997839) (lf 21223193628) (lf 32123997839) (lf 32123997839)) (node (lf 31863445133) (lf 17070110579776) (lf 31863445133) (lf 31863445133)) (node (lf 6489412817325690920) (lf 6696457205206030) (lf 6489412817325690920) (lf 6489412817325690920)))) (node (node (node (lf 51712645) (lf 6705727369736931380) (lf 8174890991509540) (lf 51712645)) (node (lf 25677872783) (lf 213919) (lf 25677872783) (lf 25677872783)) (node (lf 10911423350197270) (lf 7472852006637598) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 6128138514200037396) (lf 14523737596942) (lf 6128138514200037396) (lf 6128138514200037396))) (node (node (lf 44906123) (lf 33356353) (lf 44906123) (lf 44906123)) (node (lf 6587436581) (lf 58820192) (lf 6587436581) (lf 6587436581)) (node (lf 8740695599) (lf 45152300) (lf 8740695599) (lf 8740695599)) (node (lf 63003) (lf 14523744937002) (lf 63003) (lf 63003))) (node (node (lf 6581131785) (lf 199973) (lf 6581131785) (lf 6581131785)) (node (lf 45438605) (lf 30102568976) (lf 45438605) (lf 45438605)) (node (lf 14112034373) (lf 14592978747446) (lf 14112034373) (lf 14112034373)) (node (lf 118467) (lf 7330049980126216) (lf 118467) (lf 118467))) (node (node (lf 14592728181380) (lf 216397) (lf 14592728181380) (lf 14592728181380)) (node (lf 10700453750265896) (lf 17065815596060) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 10892381711) (lf 27701320776) (lf 10892381711) (lf 10892381711)) (node (lf 120427) (lf 16376749153300) (lf 120427) (lf 120427)))) (node (node (node (lf 43848327) (lf 31254071) (lf 6274935689863210) (lf 43848327)) (node (lf 30107054224) (lf 99868) (lf 30107054224) (lf 30107054224)) (node (lf 48065177) (lf 17475986585630) (lf 48065177) (lf 48065177)) (node (lf 42567) (lf 15971277393940) (lf 42567) (lf 42567))) (node (node (lf 4830535840238408708) (lf 204035) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 44387977) (lf 10464720334864) (lf 44387977) (lf 44387977)) (node (lf 25684700831) (lf 14179586572334) (lf 25684700831) (lf 25684700831)) (node (lf 25475661) (lf 16246166313022) (lf 25475661) (lf 25475661))) (node (node (lf 28093784719) (lf 208171) (lf 28093784719) (lf 28093784719)) (node (lf 14911036971) (lf 12389923711000) (lf 14911036971) (lf 14911036971)) (node (lf 28104297097) (lf 17479207811126) (lf 28104297097) (lf 28104297097)) (node (lf 30722597) (lf 7328126371634188) (lf 30722597) (lf 30722597))) (node (node (lf 48049799) (lf 210263) (lf 48049799) (lf 48049799)) (node (lf 7932765715) (lf 32796) (lf 7932765715) (lf 7932765715)) (node (lf 32132404879) (lf 28508203086) (lf 32132404879) (lf 32132404879)) (node (lf 16805844557) (lf 16377289169956) (lf 16805844557) (lf 16805844557))))) (node (node (node (node (lf 69253) (lf 12886153764588590) (lf 14317315465264) (lf 69253)) (node (lf 79387) (lf 199017) (lf 79387) (lf 79387)) (node (lf 7126927893) (lf 11566111019038) (lf 7126927893) (lf 7126927893)) (node (lf 28105874121) (lf 17488066181240) (lf 28105874121) (lf 28105874121))) (node (node (lf 4758337233298133510) (lf 65399513) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 24338846373) (lf 26219706420) (lf 24338846373) (lf 24338846373)) (node (lf 16524273195) (lf 44073000) (lf 16524273195) (lf 16524273195)) (node (lf 23374361) (lf 31730778220) (lf 23374361) (lf 23374361))) (node (node (lf 10615537167) (lf 208143) (lf 10615537167) (lf 10615537167)) (node (lf 5372024290913567754) (lf 8948394743058448) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 102083) (lf 14592710311988) (lf 102083) (lf 102083)) (node (lf 114335) (lf 5850382196022280) (lf 114335) (lf 114335))) (node (node (lf 4938833749578622995) (lf 214327) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 32124526247) (lf 28494047256) (lf 32124526247) (lf 32124526247)) (node (lf 14649955909) (lf 17479744682042) (lf 14649955909) (lf 14649955909)) (node (lf 61198023) (lf 8174887770284044) (lf 61198023) (lf 61198023)))) (node (node (node (lf 5509637) (lf 30729779) (lf 16245755795536) (lf 5509637)) (node (lf 19528687039508) (lf 202101) (lf 19528687039508) (lf 19528687039508)) (node (lf 47532693) (lf 12803045880862) (lf 47532693) (lf 47532693)) (node (lf 43603) (lf 16246152157192) (lf 43603) (lf 43603))) (node (node (lf 7048439728771716) (lf 130687) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 5298136284355380230) (lf 51181632) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 49113773) (lf 7190004517333036) (lf 49113773) (lf 49113773)) (node (lf 65385113) (lf 16383598451748) (lf 65385113) (lf 65385113))) (node (node (lf 7258857692533894) (lf 212253) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6051088909) (lf 14038120562704) (lf 6051088909) (lf 6051088909)) (node (lf 8036632260609156) (lf 34138553396) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 52803) (lf 5851894024521736) (lf 52803) (lf 52803))) (node (node (lf 4974933053049678340) (lf 202053) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 8386960926004366) (lf 21238922268) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 31864494733) (lf 55617600) (lf 31864494733) (lf 31864494733)) (node (lf 33481412265) (lf 7330463102296078) (lf 33481412265) (lf 33481412265)))) (node (node (node (lf 43330181) (lf 33484557013) (lf 8174478943081510) (lf 43330181)) (node (lf 7824008820896918) (lf 203137) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 50163379) (lf 27690310686) (lf 50163379) (lf 50163379)) (node (lf 32941386437) (lf 15971275821070) (lf 32941386437) (lf 32941386437))) (node (node (lf 3896777227) (lf 32830049) (lf 3896777227) (lf 3896777227)) (node (lf 14105727527) (lf 65095288) (lf 14105727527) (lf 14105727527)) (node (lf 17062723119) (lf 12392892229678) (lf 17062723119) (lf 17062723119)) (node (lf 128733) (lf 15971283161130) (lf 128733) (lf 128733))) (node (node (lf 9575649051678728) (lf 208165) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 46488205) (lf 17474107537424) (lf 46488205) (lf 46488205)) (node (lf 10890807817) (lf 24460165174) (lf 10890807817) (lf 10890807817)) (node (lf 120483) (lf 8174887233413128) (lf 120483) (lf 120483))) (node (node (lf 14430743) (lf 215375) (lf 14430743) (lf 14430743)) (node (lf 23802501777) (lf 47212572) (lf 23802501777) (lf 23802501777)) (node (lf 6020685853485732934) (lf 52492360) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29152811) (lf 6274245542300692) (lf 29152811) (lf 29152811)))) (node (node (node (lf 52252295) (lf 66974455) (lf 8317004481071152) (lf 52252295)) (node (lf 26147) (lf 41436702) (lf 26147) (lf 26147)) (node (lf 65367705) (lf 7259960408300584) (lf 65367705) (lf 65367705)) (node (lf 6165082517612825622) (lf 22053692964) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 23257750149) (lf 208131) (lf 23257750149) (lf 23257750149)) (node (lf 23800924809) (lf 37763088) (lf 23800924809) (lf 23800924809)) (node (lf 34275686047) (lf 17065815605294) (lf 34275686047) (lf 34275686047)) (node (lf 32815701) (lf 16246167885892) (lf 32815701) (lf 32815701))) (node (node (lf 28089588361) (lf 203057) (lf 28089588361) (lf 28089588361)) (node (lf 8468585999) (lf 24467500056) (lf 8468585999) (lf 8468585999)) (node (lf 31327621769) (lf 14593515618362) (lf 31327621769) (lf 31327621769)) (node (lf 61196997) (lf 11703822603276) (lf 61196997) (lf 61196997))) (node (node (lf 9857674860046344) (lf 212315) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5516420955310679586) (lf 14595394670620) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8389164252632206) (lf 34145369166) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 12815647313021004) (lf 12254388970534) (lf 12815647313021004) (lf 12815647313021004))))) (node (node (node (node (lf 99973) (lf 34288293583) (lf 13080633310258) (lf 99973)) (node (lf 15481371) (lf 209257) (lf 15481371) (lf 15481371)) (node (lf 21181182010388) (lf 23395327006) (lf 21181182010388) (lf 21181182010388)) (node (lf 28105872017) (lf 14519709476872) (lf 28105872017) (lf 28105872017))) (node (node (lf 27015844487) (lf 33356411) (lf 27015844487) (lf 27015844487)) (node (lf 30780246661) (lf 47744566) (lf 30780246661) (lf 30780246661)) (node (lf 50165419) (lf 7473128226723880) (lf 50165419) (lf 50165419)) (node (lf 31765065) (lf 32804520052) (lf 31765065) (lf 31765065))) (node (node (lf 21378702987) (lf 216337) (lf 21378702987) (lf 21378702987)) (node (lf 31587130027) (lf 11976533105680) (lf 31587130027) (lf 31587130027)) (node (lf 10353936901) (lf 17478939344948) (lf 10353936901) (lf 10353936901)) (node (lf 30255981217) (lf 11015016163336) (lf 30255981217) (lf 30255981217))) (node (node (lf 47001235) (lf 219451) (lf 47001235) (lf 47001235)) (node (lf 25681548967) (lf 15413596438552) (lf 25681548967) (lf 25681548967)) (node (lf 14649952781) (lf 17069305270336) (lf 14649952781) (lf 14649952781)) (node (lf 64868007) (lf 11291506264078) (lf 64868007) (lf 64868007)))) (node (node (node (lf 9705989) (lf 64874163) (lf 6203878945082404) (lf 9705989)) (node (lf 8463855119) (lf 203659) (lf 8463855119) (lf 8463855119)) (node (lf 64318117) (lf 8949633572697118) (lf 64318117) (lf 64318117)) (node (lf 108227) (lf 28361955340) (lf 108227) (lf 108227))) (node (node (lf 11279883) (lf 34290392767) (lf 11279883) (lf 11279883)) (node (lf 5299825684776764422) (lf 27431598156) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 95404) (lf 7191378906877996) (lf 95404) (lf 95404)) (node (lf 47691) (lf 14525354507302) (lf 47691) (lf 47691))) (node (node (lf 7259959083209862) (lf 220445) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14642600485) (lf 19359891472) (lf 14642600485) (lf 14642600485)) (node (lf 5876288089845695494) (lf 7471893155181622) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 6381115388755739682) (lf 5992768952880136) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 28628560517) (lf 206151) (lf 28628560517) (lf 28628560517)) (node (lf 8737021485) (lf 22581104668) (lf 8737021485) (lf 8737021485)) (node (lf 31867640461) (lf 17072526508096) (lf 31867640461) (lf 31867640461)) (node (lf 31332864681) (lf 11428946791444) (lf 31332864681) (lf 31332864681)))) (node (node (node (lf 69127) (lf 17075377129684) (lf 8174891259944998) (lf 69127)) (node (lf 21650813585) (lf 42807320) (lf 21650813585) (lf 21650813585)) (node (lf 50163367) (lf 14589768017950) (lf 50163367) (lf 50163367)) (node (lf 7755433910044820) (lf 28361959444) (lf 7755433910044820) (lf 7755433910044820))) (node (node (lf 3896777221) (lf 26405223067712) (lf 3896777221) (lf 3896777221)) (node (lf 14103628297) (lf 66649123) (lf 14103628297) (lf 14103628297)) (node (lf 8471207455) (lf 8949360842271790) (lf 8471207455) (lf 8471207455)) (node (lf 108235) (lf 15972895346736) (lf 108235) (lf 108235))) (node (node (lf 19499129481) (lf 204071) (lf 19499129481) (lf 19499129481)) (node (lf 62216869) (lf 20433614872) (lf 62216869) (lf 62216869)) (node (lf 5911824443228325896) (lf 14043233425462) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 28627557) (lf 7331836686534664) (lf 28627557) (lf 28627557))) (node (node (lf 40185491) (lf 203089) (lf 40185491) (lf 40185491)) (node (lf 23802239144) (lf 47737884) (lf 23802239144) (lf 23802239144)) (node (lf 6020685853350202382) (lf 28507678796) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62248651) (lf 11704364717092) (lf 62248651) (lf 62248651)))) (node (node (node (lf 9802355207) (lf 64874167) (lf 9802355207) (lf 9802355207)) (node (lf 91811) (lf 26213939230) (lf 91811) (lf 91811)) (node (lf 65360537) (lf 11979770059816) (lf 65360537) (lf 65360537)) (node (lf 111255) (lf 28363538470) (lf 111255) (lf 111255))) (node (node (lf 14038137640068) (lf 214279) (lf 14038137640068) (lf 14038137640068)) (node (lf 31317117577) (lf 10877021469712) (lf 31317117577) (lf 31317117577)) (node (lf 34275679903) (lf 14179598638126) (lf 34275679903) (lf 34275679903)) (node (lf 32815645) (lf 16386429344872) (lf 32815645) (lf 32815645))) (node (node (lf 23798817417) (lf 199987) (lf 23798817417) (lf 23798817417)) (node (lf 6319525391) (lf 14588952215576) (lf 6319525391) (lf 6319525391)) (node (lf 8177644761352328) (lf 26892341306) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62245541) (lf 15964430192652) (lf 62245541) (lf 62245541))) (node (node (lf 19253271209992) (lf 207763) (lf 19253271209992) (lf 19253271209992)) (node (lf 25146780339) (lf 54041628) (lf 25146780339) (lf 25146780339)) (node (lf 13040393805) (lf 33341632596) (lf 13040393805) (lf 13040393805)) (node (lf 12815647311435820) (lf 16240118650918) (lf 12815647311435820) (lf 12815647311435820)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x406624b893a24a7af62533f885fa7b185ca7a38f1e88a85327ac859a20a854a7aa84f21578e863ae8efe3c28f067b29ebe7b48a2241b941e7a7a252063865607e893e0a09eba1e8888e4bb8572895d1da4ae625313c855e3c29ebe3bfa24b7b2a21f7888b8a2cf998d507e23a3e992de39f91f250a4fe320a854a7aa84f21978fe28879e9d3f8c65e17e9ec61729e8e3c7a22a14c9eb2166882a13ca24a3f89ece894855e3a18eba3bf8f0a3c186567b29ebe7b48fa2288906e39f893e5079eba474888e4ad8571894c65e1529eaa029853e78886827b2a24f3f0900d3f8c82a892865e1729e8e88a85327ac859a13c8fce19487521d39e367ae80ce223856e4ac92b647291d24d9942e47392fe5078fe2157806602980b602b9e227af9e4605d8a220ca80293f8c5fa7b185ca7a38f1e14c9eb21668eba3bf8f0a3c19eca7af9ed2288906e3d58e7e1fe90963f8800a292624b197854a7aa84f200c818e1579e223bf86827b2622b152a22a1728f9988ac6ce1529eaa13ca22a7ae85ca7a386ea1b99ece78d8fce065893e19662471059e5d88dca2e0398be23cd8a9588ac54a7aa86e21729e8d14cc82a13c853279180ae88d855e3a2a22a83f624319aa23f2529e9d88ac33a20aa22988ecfa6189623714c9e46166882a15284f21a59e9e17285fa8899e8e3e69ec6222a2223c7a0fe4b290764729ed250b8ec23d5911279784162424fbf4028fba3ef8dd5888c65e152a2227aa48cf7a79eaa3e686d62339eb9889de9e197859a152a2267aa62334ac94924b9622b239838914cc5327a7869620a84f288a8e863a2894a2088052195622b20a84f2157803200d894a2088ea619561f30299e2200c854a7aa84f21a09eca86bc94a87c453320a854a7aa84f214ca1ae887c66619a9e227b280a63bf855d86bc82a887888a14c85fa7b1861215285ca3e69e8e1669eaa13ca22a3a28efe3c2853e86b881e7b29ebe2ca80523e98b3e1899e224b28202472828288bd2e61e8622b20aa22a7b48ec23c784f2157803601980a602d881e7889ebe3a98a2286d8b2a2cf901a7b2622b13c8f0641d855e00d881d14cc612166882a152865e14c85ca17e9e8e3e69ec63c786be7b28fa63af86264b291ca50b94423d5a12644490927b49076430621f184859a1529eaa887865e889c5ca17e9e8e3e69ec63c785724ad91d24b3a22388586267888fa61b09ec9887c82a886c612166854a7aa84f217285fa7a38f9a7b18f1e15c92b647492ce8859e22029855e3bf9eca3e9866a189621705e8666188454b1aa8549884d2b6883d4964b3620b00b80321638e96194620742892fa5249469880c32a1fa61ff05e86323e78fa64039ec9478d1e24c1521387b921187eca2a02d8f0a29a61f728a80b63c28a6d87ccfc2195525347a925187bd4924b261eb15c87ee879d2b6878d4964bf4b9701086512e2cb9636a8b89877d3fe48661db485a1cb51f936d152c5ea13ca1c27afa1ca152a1d72188551873c71a192454b02b9e460299e22019803600c8a2213c8e863a28eba3bc8efe3c1854a7b19eca7b48b3e3258a4a4d991ca4ac92ca506a1ce7a784ea3e9817a19d862e874c91a26061cf19486ce1c8871e1c59ece78d9e8e3e88f1203384e639f857e41b888a2079eb1872c5ea871c4f2218854d870c4f202d8f0a15561bf51f92a186eced6021852986dc17a86c91ca4ac92ca15c862222287d624688167ac61b34849366077836229261af3ae8efe7b28fa6189a1ab3fd92ca524944158ede221de9e360c4828a58e50174058e8640761a71ac900d868c4ea03386fe15d619f1cd87c5866d232865d4aa4a061931de82b509eccee4a2948a4f8427709d804209e5e9b63396a20889be56e6db9a7a6968a2fe96916e6d6866e68c026e75ea746591b26e25e9b3058c0a6ee5e970318f1e15d5e8b7a29e7e7a586e27a65e8b7a99e8a1b59e817a9c6fa1b49ea54e3d4664e34f9b7a39eaa1b49e9d3e5cf9a3a08f95863c78a5b6618b3888c7a3528d1979ec5ae1679e79861ce223578e49860ce2230c8b162fa617f1d1a17585ecae22b28d1985dcfce416510f3f1905141ecd1a375907a3ad914e443617345691563ad616f84784ba2c1c44a0184afb2c18cf62be4fcb28a8cb63c08a713f1cfca3f18dd53d9d49e4f24f633d98e563d8616b11281a5859cdf2327846a858d3ce857d48a49c615b2c38b45855dfce17aa0294eddee617a9ef145ece2a346917a37551f747d93b5854cd5a3888c3a8528daa390614f3898a822c58c2e2fa614b2a0a1473888c3a2fa6143454918984fce223118e0639050633f38659417d0623a5905d84ec3fa84dd28252a9255283d106283613310f893184bcfd2375612b255819e19561273e98ff1848cf123eb9031847c3ce11184b9846c75e16561173ba8f85844ce1e10c8d75843c44e12b610b263a1071f588a5840c7d620f4d772688191333cc6e3338d7632841930ee8485062c18a0648dd583fc33a20760fb1388521) (ReplayFast.packedGroup 6 0x3c78e8a15c888a20751db2dc9eb2006817200ca2421528f9a7a784ea49284f24ad91d24b3862a3e99eca3bf884a1574b73006817200ca2421528f9a7a784ea49284f247692b647492ce18a8fa67b28efe2dc51db05c941e006a28e00ca2421528f9a7a39e9e13a924a14f859a14c84f215c8576868888a223801678d9eba09687627b38fae18a92ce4b491d247694564c0902e45b8a0a24687f687a906e1578f067b4401b7a3853e8a4a2421528f9a05c801a7aca2a24b491da4c092ce47494564ad92ca472942e4b9a28e7a39e9e13a924a14f859a14c9eaa15c8576868888a223801678d9eba09685fa1d89ec67b38fae40b879e45b8a0a24687f639791a63d562a38909e9e13a924a18aa29f3e986be7b262274b4a256868541f7a3a29214f401b14f8172014a2421528f9a7a784ea49286be7b28fa618a92ce47492b6006888a889401b1af9eca14f852e890854a3e69e8e7a7924a16684f2205881e246906a41d9ed23b3a29213a8576006941d8a3c53e890854a3e685328a3852e66a629b14f852e890854a3e6853266a62973eb9ecd8a4cf1e17e9ec58a3e2421528f9a8a251c747180298a2d24a14c886265862870a287998a0c6f21e75633788924a14c854a7aa9e360c4828a58c6243218a24189fd1ce00a627b0c4828a5935973212924a14c997189dc49e797624349285321a5997187ac53e1729e8e139853221c886e7b49e4641b832a1fd474b13986ce15c857622380ce7ae874a78d524b14f859a14c854a7aa84f2197924a3a18ef23bf8f067b19eca7b4868219a9e227a7818e19486561b3891a890893e7ac9eba13b906e1729e8e3c7888e87a524b19784f249280662dc524b197854a7aa84f24929eca1a0a275492c65e13c924a89dde220298b7189cc0a689bc4f22dc626b28aa2672de8a7187cca223b68c96292524b197a1d6791924a7b4887e26161d713c80ae21e855d492c65e1529eaa1999e9e13c8fc24928b73218855d2d5cb722d58dd5492c54a7aa86667a7865e14c84f200c80b687c86567af9eb22468a223b68c9613b906e0ca87f64be91ca49293660da81d2292453f13c853e197a1d614f854a7aa8efe7b28682788a263218a1b5897d4924be51fb47e926551dd25251d625b4c0947e4b462538918915892c75678d621b28a8a71874c0ee34661ab3c98f8d65bcf263e24b8b2888a4a42993721a6d45e51c453f218869a7b4853258e9ebe3b6a1aa3bf9eca86d9e222e28b3e65b86967a7853e15161b713c80a61ae854d151cfa613a817a2cf854586ac69a7b4963a7af8eda28884f2154855a1a586ba1af806602b9e9e14f9e227b29e4613a817a3e98b3e325862a29292ca52493651a6c4f23c1869a21f86961544fe3038858d233c58616280423a586591f6cf0613c87d91a6cf0613c869a1f6c872154469b7a786be7b28fa614f84ea21f86ba58e9e227af817a2cf8ed2151e1aa18a453f7a7854a7aa8f9a1b6853e0389e3514fde9e1529eaa13c86ce3e686de1638f3a7b345338748fe219785327b486be14f453320aa1d213c854615680ae79180a6788806600d8fe2197963a7af8a221a68532246854a3b688367ac88161a586be2339e9e7b287da05e8b3e18aa1ee86c45473f8a2163f8865e8748efe86d9e9e1529eca3c19ed21f685463ae8e8220a963a7af8a221a684f2020817a2cf8ff6510944647291da4b2936e18a8a4a1b38f9a3228c961639e4601183993f8e1d220a854a7aa84f2154854e3bf80a67b2a21a3f861d320aa24a1a6a1d214c624b166869a14c891a20a854a13c865e1a59e9e8929eb217285fa7a38f9a7b18f1e1ae86be7889eca05e8fa63afa22618a888a4b2881a472907650b94427b48f56424a125892c6967a7865e1a685321f586ba1af9e227b2817a3e9a22588aca9a29b62277a7859a15285ca17e9e8e3e69ec63c785728848629888d1f2513621f52492b11a6c4e67a385ca13a9e9e20a84f2887a1b63bf869a154621f13b9eb213a9e9e13c865e87c854d86dc6963f8453320a854a7aa84f214ca1b619785521538efe0299eca886c68278861b720a853213ca1b63bf86be15461b714c853e7b48fe21a59e9e1f69eca3b3882a58e9ebe86da2171ae9e2186dc17a2cfa1aa18b563b13c80b63c2855947acece28880822cf8a4a4268ff93f8deca20a84f2870854e7af80a688747db7b2882a1529eaa13c8f9e3e88fa67b39e9e1a5a1c21539ebe00c80a61949e222e287522cf963914fdeca20a84f23c18552156806602980b602b9e227af9e461f68fa614f47db7b28ed22cf8a223fd944651291da47a936e4868a4a0d881de05e853f1a59e9d14cc53e1a5853e3f885fa7b185ca7a38f1e88a85327ac859a7a7a22688887da4b391d24ad8576006a1b67b28ebe50761b71af853f3f885fa7b185ca7a38f1e88a85327ac859a20a854a7aa84f2894803601980a602d853e02b9e227af9e462888ec68929e9e886a21686d87da4b48b2a2cf91da7b2942239f8f9e)) (q (ReplayFast.packedGroup 6 0x34680622a280e629a8b5a375894e116881622b84b5208c33a13f801a79d84e283f8822222891a252856e7a792b68838621639c8460069e763b79ed241d98e5641c4fe0069e76197867a198867e7889e9e7b2818e86b58e70069e763ae8eca4479ec529ccef60069e76019808e021807e7af9e467888a2a32da265234de8e7aa88d22118a7151cdeca7b38fa23fc524b05d828a07548d34b292b213f801a79d84e222288d215b8e663c880120339ece78d924a18a9e9e3f38752065894a196524b13f801a79d865e19e86627889e9e063894a1d4864929cde8e7aa84fe0069e7629c8816639801a79d891a138a23e3fed2ca4ac86261888e66004857529cd2ca7a39eaa13f801a79d84e20148036017833a79180863fe924a2068e8a3a9906a41d9ed23b7883a14992a24a9947e517944651c990264186561a89eca29c91664294a730069e763b78c8a3259ebe29c996b2ca8ff5641c01a79d84e220e92ca4ac9e9e2dc862618a8f22004817a05f9ece15b9e2278d99060069e7602184e220e8ede14992a251f94461b19eca459a125641d9621d89eba2639969640c01a79d865e19886567a7524b0069e7649298e7198a23d492c91a0069e76138862688f4ffb0069e764b292b27a39eaa1388e6615c857600480ce78d8ffa246a23e474c4e219886213fecf9e0069e760ce9e460cf80527aa84fe2068e8a3a6908241f90767b4883a3fe9eca492860e63999024749e9e3eb9ece1d89eba26399053fecf9e3e98ffa65cc65a7a7524b0069e7620e8f9e7179c62492865a7a78fae7b3905a2f88d1a44c8f8685e8d4e7af8c96669524b0069e761388f9e71891d27a78fae1989ece18887627ae898e26e918668f51d31a886553fecfa63e89e9e1d49ecd234c01a79d84e222288b27a3859e15c454705e801a79d807e7ae84e24a6854618a86223968fa6246891e83e852a7b29eb2166882a1ac84fe7aa85ba1679ec67a38f3222c85920118815151d29a0069e7601f84e21519e8e3fe852a1468ed616788d27b24ffb1519e8e4b391d24ad94424d9929a0069e7601f9eba7179c6220a924a7b28fa63b5a0fa16685a67b196327b4883220e91ea7ac9e467af8a2a3bb80b265c91264598ffa2ca8a6a85e88b6101890165cceee241891622d88ba107a17a3468f2e3e456337a3801a79d929a01f8ed683e85a67b1859a20a912a3ba890624583ca58c9eb2235882e44290fe791a2424328cb67af56333ba9631492c82a0069e7613899727b48ef6492a0fa3958eca15c9ec622396327ac524b006924a79d61eb3538d1965cc01a79d8ede83e924b16788d31ac9ea9151d29a0069e7601f9c5e71884f61519ec63cc924a7ac88d220a997283e859a87a9ebe8909eca89d9ed220e9e4622c859283f80ea03b907e346913224162773b99631890ca220069e764a6807e83e859a51093663e98b3e47a8a427b48a9a3ba8f8d885c8b224161eb3bb882a3cc84f60069e767179c6287a9ed220e9e4622c859283f80ea41fa17a3e361eb3bb882a58c597320a801a79d8eba3b79ed258cd076447d12a43048d33cc84f60069e761389c5e718852a1468eba3b78ee21669ed27af8f8a3e3911e85e88d203a8591492c5467b18f324a6801a79d807e138924a14a851a3ae8ede1669ed251ed12a3e2524b1519ec63cc93660069e7620a882e20c9e467b4912a1788eea3e48a9a4929ebe507ccb6434524b0069e7601f8a223b88a4632290d1151d4424a6801a79d807e1388eca83e852a16685ba7aa86b21519ec947cc54a7af45473e9882a7179c623fd8ff21518b2a7af854a7ac88b2241890235b91ca4599ed1476c0ee16451cb22c84f641d912220780460cf85922e6cf42346454b0069e7620b88327919ed214fc0b23f2401b14f85ca006453347c9479008c62a0088e7d115d47e50d426f1158452018401b006853e166924a8909e9e7a3854a3e685fa7b18f1e09b8b72472944250b86be1ae9eca7888ebe1518f5a3fd9ebe2a68b2a87e401b65c801909bc01a212a2421528f9a49285327aa826e65891da7ae8a1a65a426f890a29e7a7401b7a3853e17e9ec63c7a2421528f9a7a784ea1669eb250792ce47492b615ca1a22239e367ae801a3eb9ece1d8a29a8a2401b7a39eb214f859a8909e9e13a854a3e685fa7b18f1e50792ce47492b615c888e7aea1a278d857602f94564b291ca4b9801a4929eaa2e6826e8a64b9b890854a3e6a28a7a3853e166a2427a784ea1528f9a17e9ec63c7941e4b391d24ad85722239eba8689e3615d80be51592ca47292e6006924a7aa826f1d89ece1e890320a08b9a89d826d507de8e14f85fa7b18f1e890854a3e69e9e492859a14c941e58c891a2188975476e2427a784f23e98fae7b29ece3bf91d958cc4ea189862239c8012007857687987f5507e2427a7a2a205ea215476c55e1d880a658c4b7313a92b24b285760048629006d1da2dc9eb2006805200ca2421528f9a7a39e9e13a853e16684f217e884a7b1855e) (ReplayFast.packedGroup 6 0x1989eaa1cc873678d9ece05f8fae3c8a22618c596388f8946250891a1d29e9e1b380227ac801a79d84e22dc8ffa20b88325249e467b4929a6588a72148623f47c8b72883c82a25e4b731d29e9e0069e761478f9a4a69e3652487622dc9ecd47cc65e25f400f0038e7d1d2c0227ac801a79d84fa1c6874e7aa9ece3c8874a4ac9492510929a47c867a19f9e227b2893e86b51f37b380227ac801a79d84e2147882a24fa1ce7b28ed63e88ff61488b2a02391f1873c6a225d451f0069e76138851a1478066023808601f8ed63b79ebe7919e227b29ed22de8fc986bcfc206386a619561273bd9019658c01a79d9c5e718996168fc18e873420f1cda2960069e7613886ce1cc862a05f9e35081c20600c820d669cd6634659633b88ed67af9eca02c8b563f24b973ce8fce2e58595639cee63cc85da3e24b733eb8b7158cdece78d936f3eb870a05f862947ac72a3cc85da3f84f9b03386fe13891ea15d8e56399851e6418f9947ac4e24ac92b652494964a692ce1478e5a3e6c17e1bf86292dcc7023c88b71260cf2240b495f1278a01243ce0233048d303b858d22ec6061f24547399857d0d0ca222cf8a49008c34222c88ae23488ba22d87fe2468022639894a7a7890e2609eca1519e221ab8985151c01a79d84e27ae9e8e1bea23a4b7934a51392da4ff921a4b4947e4db92a24b294923e99c5e718807e05e8546257852258c85a67b49ec620e91ea7919ebe3e68a2a02ca17a3bb828229a93772ca81d9243c34223487fe213c65e2614343234801a79d93767b2834219ca23d0d0d3767b2801a79d83426119ed23b788d2246802213f84e22139e2201f8846252893a7a79eba3e9817a243862e25792d220e947e79192a2148859a8918901213c0221ab801a79d99620219e462138985658d96265cc82a26159630069e760d098467b48ede23484e214aa23e4a694924b293767b2801a79d88d224680221388fa688e862e1b3817e78d82c61f1590787b9299611c4fe2149076207490f1c186fa2439e360389e8d4ddc0222118981472d3fe4dd50833b9900941fe21e4a64f9b0069e7613887ce1f1859a18186ce7b186223b292d286f85210d0c8d20069e767179c6201480360d08f9a197894a2549e9e19b86727889eca0828b5f2d78b7e3754f9b0069e760ce9e4602188d22008046246802213f84e27179c62639894a24e9e9e7ae890e257883a7b489827b2a23a4b4947e4a88522166890644a912e7b191ca32cc5a67a349831ac8985257c01a79d84e214a929a52492ca88e86261889eca3eb817e1ac9ece78d873a658490f1b386fa7a385d216148d32118979208c5d216448171978981204c7321f248071b387c9107ca8a018402313f801a79d84e27179c627aa8022166859e16e9e8e7b188b23cc8592010804603b80ea1078816209882a21388523a28ea641f9e467b4990234680863b7852a44c92aa3e493fe2a6a17a4dd9ebe1b8ca223258a45107deaa0069e76008859e7a3859a22c84fe16e9ec63cc859203a80ee0119c5e718895e3a2907e2018d1a44c890e35a8f91008deaa13f801a79d84e21b888b2208891a23486ce6119e9e198841e3e68592178884663989527b190823ac906a20490767b48cb24a694924b2941a474802205f9ece1d79e3532cc01a79d84e27179c62147852220e8066023807e79180627af9e220628cb20e650830069e7619886ce13f84e283f90827919ece021875e1489e364a6817e52492ca1884f9b0069e763a68f3a3cc9ece7b18eca420441f2469c5e718802e01180ee03a80e23e69e3641f90762018d1a1079ed1611c94a20848d324688b213f801a79d88d23e6858616585e23ce9ec67b38eca88f908313f801a79d84e219886de3eb86264b4947e4a8851e148882a021a0fe7914f9b22c84fe011895f211881d253c17e47448d324688b213f9c5e7188e9a204907e41d88061659ed200b80ee03a80e23469e3688f841f0069e763b784e21b6866205f86224b4947e4a8851e20e9e461078389208c6e222c84fe208894e3a688d2165494f13f88b225348231b888b213f895e20888d301188d1257c6e222c84fe3a6894f2118819208deaa1b888b220884fe0069e761389c6216485e27b18eca2539e9e1988846206881641a90760d0833e0ce9ed2791808620e851a4a6929e52494964b2941a4ba80227b3875a1d79eba12e9e3605f91d21e789962639845008cfae3c48021253c6e225388b21d09eaa78d84fe0069e76211881a2058ea641d833a1959ed2791869e20ea27a788494f22c84fe01488d32118815208c4fe1b3882201080521658e9a20948231b384fe208859601180e22099e363a986da65c48231b38e963ce865a7b386de7a746e37aa84fe7a388221b386e63e686ea1b89e367b39eba0658fce2578659208de8e7aa84fe0069e761389c5e71888d2524929a211990663985220198002001808e021807e7af9e467888a2a0ce838a0e6841e101841632c88223a2908241f818a))) (q (q (ReplayFast.packedGroup 6 0x7b4906e0069e7620c800e7ae86ce138888e1fb930651792be4b5850a78d873a7b38fae3c8820d142c17e033854618c45070089eb21019ed241b801a79d88320039eba1b384e21c787161c89e367a39ece22380ce3c887ee879857d101c01a79d88761428eba3b59eca1018692893440721d850a0039eba1b380227ac801a79d9e9e247850678d872a7a3840622392d251f8511101c00e7ae80227ac891e0069e7621d850a3b29ec63b59eca39586ce138862619b840678845133978e5613892ba4c0857214487ed141c00e220801a79d88761428eca7b18ed67b282121418775220c8761428e560039eba1b380227ac801a79d84e21c8872e1ce9e9e7a39e36247888e033817e15fa21218c48770039eba1b380227ac801a79d84e23e78e661459e8e22388767b387221ce8b5a7a79e367b2891e033817e3bd857e4ad94964b38622197900d21dc0227ac800e7ae85167a3888e3998e763e786ce0069e761388fae3e89e9e7b284fa1c7869229c9e36033857e4ad94964738876246865605c802a0ca9e46220a1cd21dc6ce0069e7613885167a38e660089eb20039eba2238fae7a7871e78d80ce15f92b652592fe3e89eca1a48e7265c87ed145c7161cba2967a7450b0039eba1b380227ac801a79d84e21428516222888e7a387161cb872a1749e9e7b39e362478f1205f9ec618c912a4b498e651f9eca4a8867221d45173c3800e7ae86ce0089eb20069e7613885167b387221cb873a7a79e8e78d891e3c780ce05f9ec618c8eea4b4947e4ae856e1669479145ce6a0039eba1b380227ac801a79d84e23c88f127a39ec61c5872a1769e9e78d891e05f86324b4947e4c087fa1fb832a20a9e4644aa251142c50a7b28b5a1459ecd2d6c00e7ae86ce0089eb20069e7613887221cb873a7a79e8e78d8b7222380ce4b4a25615f45171429eca0039eba1b380227ac801a79d84e22d694964b38b727a7871e1c59e367a380ce223851615f4b73138891e19ca2392d6c00e7ae86ce2d6450b0039eba1b380227ac801a79d84e23bd86b28939e9e247850a7a3872e1ca9ece78d817e18c92ce5258b5b51587e345c902d142c00e7ae80227ac8ef61429ec629c86b28939e9e24786ce0069e76138888e16985724ac92b652494964a692ce149a1fe18c882e788817205f9e4678d80a21c6c2c607e45174ae917251f945a40b450b3bd8a720039eba1b380227ac801a79d84e21ac900e3a98fc27a7891e1019e2219ba1fe4b4947e4a8852a20a911d101c6b23bd900e3ed8fba3f090167179c622df818a1019e8e141d12a63944070039eba0089eb27a7891e1b3801a79d84e2158888e1dd82c607e80a2791882e880930651792be4b5820f15f801218c400f1b3801a79d84e2101859a0839e9e003865e198867219b850a7aa9eca78887261cc87367a39e367b385a6033817e3eb8f227b1850618c92d251f92ba508857e2228b720089eb20069e761389ed2145906e39f45070069e760839e9e00386727b286627aa84061c99e8e1699ec61cd9ece3c88fae1cc9e3605f80ce19b9e22142850619786ce0089eb2138891a2d69ed241b851639f942a4d292c647b857e1f88029145cee62889ebe2de901d083c4060069e761c6873e7aa859e7a3400f101801a79d84e2003947e4b4820e7aa859e7a3875a1d59631003c40616686ce0089eb20069e7613892a24ae94221458fca1c987321cd9e8e78d9ece16980ce3eb8f227b1857e222800e7b4912a21d89067b2882a29c8529003c4e220c906e003852921dc01a79d84e244a88753f2c5164a88406166801a79d84e27aa859e16e9e8e7b1875a1d58f327b39e364db92de4d2944e3f29eca51c91667b4907b44a8ffb3ba8f8921dc90620a887686e9e453f2c0227ac801a79d84e23f29ed220c852a021807e7919e2221986c62614fcb22f801a79d84e244a8a7214a882a24145174c091d6101859a0089eb20069e761388e5e3b78eca1449ed27b18516791832a1fc888a2dcd12a21a89052d6c6b221a8975145c01a79d8ede7b48ed67b28ee27af84061458e6239686ce13880b232d8fca2ca8b7a788817a18a92da4ff921a0768b5a7aa87261cc9e8e78d80ce00a88760c883992d6c4060069e76167828a8929e8d101c0227ac801a79d84e21019e8e1c9873e1d687567aa9e9e7b39e361988fae4db92d24b7947e4d292a2513851e20a882e20c9e467b4874a3ae8ee23b28ae37af9ec632d912a434474b0089eb20069e7614788327b4882e79184e214880660238a727af9eca65a8fc9101c6ce0089eb20069e76138874a7a799627b28ed63e986722dc882a20b88327919ed210187d62b2947e4b4862a0018012148907e15b4acb13892a24ae8522000856d101c01a79d86723b584e27179c6288e8ffa4b4949251f929a4ae85220198002023807e15d856e7af9e223c38f1e2228a2a3c08cb63f28b767b18a6e0e78b5a0e6912a2b88aca101805a0cd9079658c74a7a786ce0069e76138a23e2469962) (ReplayFast.packedGroup 6 0x843454b29e8abd148cd3a38d451f0238521144ce0a2938cbd142cf423cf8d19101d152083d10646140273b091163d5402313d8f42476401f13d801e2328d1a3d088d1007c4f6162890643c8b99001c0227ac801a79d84e27179c620839eaa1018006197866219f867a7a79eca78884fa3f0a1ae063a12a2568b5e0039e46021882e0ca801e00985264a694924be87f641ba1267b440277189c5e0839eaa0069e76001867e7b286627a7865e13e8fc284a867a788a1ae2568b5e3ae9019007c20e7aa801a79d800619f9eca16e9ec61979c6271786627a784fa3f0a12a19e9e2286b895a2d78515003c0a20824007101820e7aa86ce0089eb20069e76138850a0a0800615b9e8e1449ec616e8eca147929a52492ca4be941a00387f6009801e0ca91d27919e9e1d187427b39e363c4828a39f9e223e8818e0289eca1a881f9003c0060839eaa0069e761449ec616e851e4a8947e511929e52592ea4a6949251492fa4b2856e7a384060039eba1b380227ac84e239c8e6a1899e9e1d19ece40b879e269a202791800615b9e8e1428282101820e7aa86ce0069e7613886267a7874278d828a78880a206381fa07f86a62ca9eca3b58ff5144c00610180227ac801a79d84e21449ed23b7906e152886679180860ca87dd152c0060839eaa0039eba2869a31144c00615b9e8e1788f3241e40070089eb20069e7620a88327b4854a7a385122228006178912a24140070069e761428282101820e7aa800e7ae86ce1389ec616e8eca1c792ee4b9947e52492a24b28522019800601f91d27889e9e1a7818e07e45131529e8e0089eb20069e7620c9ed20839eaa0039eba1b384e21448a722089ec616e8eca148929e52592ea1c748233bd8f321789479144c54a7a380227ac801a79d88327b48822178912a1449e5d208c01a79d9eca3b580227ac88327b4882e79184060839eaa1389ec616e882251f92a24c094361488066002808e1fe9ebe39a8a2a3c08cb688a8f59208c20e7aa9ec60069e7616e800e7ae86ce4bb871f286879d152c0227ac801a79d88327b484060839eaa0039eba1b384e2223859e1c79ec63b28f1e2b2857251f92b24ad944652494964a692fe148800a0238a721fe9ebe7b28e7265a85491c7c00e7ae820e7aa8a1a0089eb20069e7620c9ed244a859e223882e791882a1b3871e7af8ee22b2947e4bb879d142c20e7aa800e7ae8a1a142481718d898515bc20e7aa801a79d859e0089eb20039eba22384061b384e2147929a52492b24be856e00587e91f7c52a1fd87738979299144c0227ac801a79d882a20b89161059e45142c4060839eaa0039eba1b380227ac801a79d84e21429e361449e8e1d787427b39e9e3eb86264b394964ba87a5144c88e167879a4bb947e1448ac9142c20e7aa800e7ae86ce0089eb20069e76138850a7a3888e16780ce1e6a23215b471f3c0941d1a4cee63e2450b101820e7aa800e7ae86ce0089eb20069e761a4882a20b9e4614292e64bc949251792ca4d194b22539e9e1d19ece45c89d6276888a11e9e5e105890a134911238c91c11a4c4060839eaa0039eba1b380227ac801a79d86927b387467a7817e47492ce52592ea142469313891721e992ee4b9947e52492a24c094521a4852a00287f639c8e6a40b46933958e5a40b450b0839eaa1b387a5101c00e7ae80227ac891e7a784061d0820e14283127aa801a79d9e2219e9e360a2869216685ba7b18f321c79eca3b5807e24686ce13887721e992ee51f92a288385291dcc00e7ae820e2869ea91d2ceee85e8f911c7deba0089eb22479e9e13e891a7188fc21a8a12a195804216488c612e95fa26596351a4c20e7aa800e7ae80227ac891e7a784061d09e361429e220a2801a79d807e19e831213886921488ed63b29eca7b186a217896051a4c20e7aa800e7ae80227ac891e7a784061d09e361429e220a2801a79d867a1b385474a794964ba87a1145cee6404450b0039eba0089eb22479e9e246869e25f44070039eba0089eb22479e9e13e891a0839eaa1b3801a79d84e27a3888e167840678d87527b38f2215c92b252494424a6850a788a1ae1419eca3e78ed619f8749142c01a79d859e0089eb2138867a01f851e148882a20b88323ae8ee23b29e462b89ed1101c20e7aa801a79d9e8e16780227ac800e7ae888e2479e9e24686ce1388212033877215b8fce4ac92b652494964a691ce101851e1f78506788807e05d85223988029141c4fa063869e195440713e801a79d867a640818e788420f0039eba1b380227ac801a79d84e21019ed220c8ede41b820e246891e7a7871e1c5872278d9e8e7b380ce2238f2215f92b24ad9492525929a4bf87f2002832a14a9e462198815083c0227ac84067b4906e0069e763b788321b384e27179c621419e9e0839e8e13d872e1ca85167b39e3605f86324b4947e4a8930250887ee1fd888a002802614a8e7e19c8f0e3c49eca2089ec663980ee03a912644c8d19083c5067a780227ac8406)) (q (ReplayFast.packedGroup 6 0x149c4e2149451b13885194d0d3624d053234d893214dfd4124df527b5049279475d47e475520751f92054fcd49689f536b52593694a7d4964a740d351980d14e7d4664e7523f519923d47fd48a47f51ef52291ed4c6d48a4c6520352792014e6d49e4e653175279315491d4aa491432f52a832d4cdd4aa4cd534b4d294614fbd34a50f537b4d2937929fd3fe29f53c34ff93c148ad3fe48a520b4ff9209493d45e4934e7f5248e7d471d49247153eb5249451488d4924884e7f5068e7d4f9d42639f4da34fe8da14f8d3f2368537f4fd8da1491d3ea36852034fb8da133bd3e633b51ff4f88ced29fd37e29f432f491832d034d20203451ef47f80d100ad1ee00a51df4778029475d1d600a62e73c7857b13985798b8c3ba121ce1e12162df34e8e373848e358b6c85241d833e22d881d32ecd4e3828cb98afc3c212b4d773878d7521dce2a21d5437388943587cc08a87c536f13a936d3f8c4f63f8617f3cea17d850ce2a850506313e9061157c4f2157455b13c8559298ca2a2984a6f28a8a6d421cc8242143473218345154c4f2154455713c8555153c4f2153459313d8591165c4f6165464b13e8649393ce223934e4b3888e49391ce223914e433888e41163c4f6163458b13d8589161c4f61614ccb31e8cc932fcc7a32f4cc731e8cc52c9ca322c94a6728a8a6529aca2a29a4beb3898be9394ce223944a9728b8a95196c4fa196464f13e864d195c4fa195465313e86512fbce262fb4be73898be52fcce262fc519338a9191460ce2a460518b38a918979dc01a79d482713f8825207c4fe207481b13f881983fc4fe83f44b738b84b512ace2e12a44af38b84ad12cce2e12c518738a9185463ce2a4635eab356a2bd4bfc9de7aa50fb43e92fd47ac4f647a613f356a13d847ce2e84744bb38b84b98b5ca8634662d31208d9a2ec54230eb852334e8e120fe942214862cf02481598b2c30205a487744088758b1ce262a08d198b0d33a4a1444b38b84498afce223818c4639162bb37f92a14f2d3ca527925a0fa62b7426a2b54e8d4124e8423f08f82460185e233518dfe78862b737f88818acc3c251e62af49b83e98aac4c22e6456f38884c215b62a731384cd8a8c866240629f38783a6121629b37c835a4a8544f13c944d4e2c34a0fa52935229389327cc6e0d692a28588c9d3cfd2923cf8a1d8a5e24228752674998abe4d8939149fd36249f629337c835a0fa921a4a8628f4d38a1d4c0d47e4c0628b49c941e0fa627b45189ba52652f338b8a8230f92f189dc786899c5667fa420f38b89fa083625731b8c9d894c1c611c624b37ca2470d6894d890c79e4d4623f29e8ac188ec3fe48c5e8f37e9e8d220c36222062330d8846d479c02a4ff91e588acee63ad62270e983f1884c10e0fe419338789ce064440738a8405883ce1e271819187fc79e48d53d750493d5490d36249061cf0fa93a750792390ffd4aa4e943eb0ff8cda0fa590338884c26404d833678d8211b61af5079355857ccda33588a984dcc6e34a83624258df23284cbb31e8cb984ac1c630082b1144cc7a14461273d38d3e0458a7a3028ac1843c7822678a1d82cce2a43b91857b4c24e1375ecf159a0b152ccd2e52c52e351992e17b2c35a11b4cc331e8cc17afcdfe0d5945a7aed21a0fc525f37e81c6497a15e11a5e2331b835a7885eb30e183760185eab38b83da11384b97a7c43e5165e8f0718469791cb163755e370d88df24258881788d08e3284b9b38b8b99718cdfe351908e4075c5f388990165ccbd209d596b0528136018532b4ca933b5279339658cc6e28e8c994c9d4aa4c959033588e4958dd04258c53df52a93de33b563343e91023ad53b351993b1581cc86211834557ec1120fe54b30d683f1529d0da841549b1f5a13151ece2e27ba10d330c38233054733208dd551bcf323e3545b0d5846d515c1120fb544f3bc855134ccd323078e35510c256853490f31e890d4a5d3624a554373818c4e391542b4a288a64cbd48a4cb5423502941f522925d503d09a25353cf43c90ea3ad534733b925652a93dd4a0d47e51b4f433d092814c1d14e4528eb54bfcc8245290854bece2a45489ee46452f30948be94bbcc7a3828cc14b3cc7a3304cbb2938cb94b2cc7a32e52bb504940d4acc84625c52a310f846d49bc46e486c79e496469f10c83a61a78485476e1360fc416f0e98ac905ac16a00b816d474cf26473cee63e351c3410904a3ad511f0448abd407c35a220cc6e2204fcb3ba90cd3d0d4aa500444b112823e12a494f34b8c6e2534f3f504935d38cd4aa5294cb70a184692e6c9de0f6a10d101c9e21014b7f110914238783ba1f589b624c933a52792861214b5b2a08b012b8d49e5264acb3878996110848529cd3ca5279385276d48a4f349d721a8985253cca20fc88d34f2949e496488332893ce522927211b48773c99181208cc7a42b8fc63ad47df50492911e7d49e49b471f4a094aa4d346a710ca1121a7c46e189d28252a926915bc3c2) (ReplayFast.packedGroup 6 0x97cd120f383d62fa825e01864b302aa4af06181fd92ad43a3d664a702b8cc9928c0ae02d8cbd927ce9e3aa9059926ce86416649716591023ce9191924d28e4ec928a387822229e91fe363cd8e2ec648f413a141921cd460fc60ff3528e020ce907683fa485922cef643064834b2a4824b364874308f0232f433b4b392ca0cea48302c838991fcd120f58bea2c8806191ecdce12e4513353851191dc0a202a8cbd2c1c4462c164734ec8ced2c1c23e11184b612c83d62c1646f58c918d04ec14e04e806191ac18609c64674c19637461963646264633d693ee4ab645f11384b1916d40a86c52274da9225111c4460f384ad915e3ee29062f3111a2f190cc1be90c5ebb0d58de67ae9e9d914cbd2317644f02481fd521cb0e2ed47df52187de8e2494f0d7894d8c2c3d68c26427381a425476c35a34b8432476575b0eb83a65d6644b3568c5239464473109059891cdf20eba245909cc4e393631f35181128c754870ee94858bbca7a8bb53d70d793d58dccb2637547df1f793315cac22e529e426124548f37491852d3cdea28e8b4d521c9b6529494f37b894d476c3ba476a2e1520ca7a8dc531f328931e20f511b36b918534dccfe3924ccf0cc83e12a9cf061574a9f34d97290fdcc6e2a793c64f68f664f791fa52183f62a99119329c3a6476a29d2a8c0b28864a9f31b8cce3298aa20fd925647e93de5238a9d2a8caa22ac93de52091198dcc1128dc56cb0ee83ae5b2572b34a8d465ca644337a8ca12bacaea2b38d196fecd723cbcf2e3ca8d195ccd73234e9bf9285ce2e38a8a1589ec3ae0fc540f28ea2554f5cdee503532b05f86da188531f4f5931d229c3ae1f589ba438a27a4ca88a590fc43e37f84717b5ded678a829e7d0643b0d583f14cfc79e11c439f49e933d0e4c39e00d8391503c3ae5034cb70e9843234b835a37c88d232893c64f6a19649f8cb61206437491926990cc1c606b8a424de802990bcbd2318642b3f3874619464278cf8bb9908cdaa39062cf037a2cd907ca32375641b3c190bd2a7ca9e446641704582b5904ca362e1640f3c99305902cd1612e6407271821e1236403865a2e126fc9be12263ff029855d3dccf723df8eb58fecfb63ad53e74f991ca29063f71d790598e1c2228e18bb58fcc22212063ef4de92ad8fad04640f8eb58f9cd1646163d74609186408898a8f58bb9064c43206463e30ff8bb18f7c43212163132a58d192d3cc9a8c48b4d8f6d14249163d74ee929612263d349aa1960ffa38f8e384818f3e19612263cb3a690c18f1cf0229863c306181f98efd15246463bb2a08be58edc43211b50eb1d4a175421d0ea42163b302a8a658ebcf0229b63ab08884898e9ca7a86e63a329b8efa2e3639f12e825a09880614d8c0e24d84f433d08e358e6d0ee460639720390853decf7a3ad63933c2a2198e3cce62ec638b26d84428b8638736684818e0cfb6404549335294918dfc1120fa637b071a3358ddc9fa12b63730e982220fb941e517420306182018dbcd1612b636b29e82228da945d234c8d2328636b4a48ac18d9cd5a392636337b835e4268ca18d7ca360d28cbd0fecd424228cca28d83fa2af635b35390ae29492c98d5c1aa2e4635344189fa464634f4e79275057c0d6057634b27ba34745491858d0d186460898a408848e2eda33f4ec928d8cec35e253633737e879e4e6a33311aa32f3668b454d1d3460fb632b11384b98c9c0960576323014838929cca72326545f4a293ae51743fb33983f92f7cfc62f78b258c7c3ae0fe631b29e8bb151fc09e29943df0f7947d8c5cd5e39063134e793d18c3cbc2375630b0f380618c1c4aa1138a058c0c1a601862ff3c08a69434cb162f950c74348e8a43162fb3578e518bdcd9a2ec62f30f383458bbd3de4f1616737e835a85962eb47993e58b7c7721fc62d33568e4189fceee29a48d323483ed882ce023528e41880c0b63c2855d86ecb0e2eb61b3379a2dd869d2ca4b3838629a616f02c8a69527d49e076616728ea2564f691fa52c611b2d48dd57a5ce063905e7b0eb94b168fcdf28b7940a52ad41e52c549f4759215525ca822bc54933808e49522c0960278cbd51fc3d201854672d08bae0ff9395208d0aa2085463288a1b1517ce168b4488337c88811a7ce1e1a7501f37c901d2e2ceda2e2545b38ba16d514cc6e8594e1337f94591f8cf121f84d333848d31147cee214748cf13e88cd50fc68e68f43433b483412e5c4fa2e554273eea1a5506c5aa79e541313ba2014ffc5b27a553fb13ea2094fdc4e286e448b38784894d8c4f684647fb13b87f91fcc4ee1fc47ef13b87ed1fdc4ee1fd47eb13b87e915dc4e615d457f139857d15cc4e615c462b13a8629188c4ea188462f13a862d18cc4ea18c4a432888a41291ca222914a4b2888a49329cc6e329452b13885292ecce162ec4ca331b8ca1326cc6e3264cab31b8ca9124ce1e12444833878481123ce1e123517738691752efce162ef4bbb3858bb92ebce162eb4bb73858bb5)))) (q (q (q (ReplayFast.packedGroup 6 0x98d664f3f48b25856cc028564ce31e282b1337c2222c38df6387844226591421228cde4a18ce2480664b3008bb1991cd06460490f352890d28bcd5a2a08c3a2bd441f28b841d447cc16447664344189f6464663f86682b1337ce1e33765c74419181337cb0e0888c029718482337a63b480928598dcc3a39066333b98f8598bcb0e29c662b4828125989da061e0994d4b0d1e64b066234728a45987d3b24f4661b2c383fe4918cde86e66170c78bd20c263cb3a0a3c92a3c5962a38f3a2fc56d33a38e9e3e155d75b48116575639302da391984cb0e29e93e347f93e14e9d3a60ad660f21ba60b02b8559979c0ae9796607161858a03a8509980cd4a243a2fe96343df0f78d1987ac1a21964a8b2a2a1e997fcfc2195627f2b6a27d3bfcefe15665ef0888bb1922e5ee92265fb035815997dc0aa88665f3441918d97bce8a3a9900997ac76641663db387a3d9193cfc219365e73bf855d978cf0615642570958bed977ce262a0a1e9976c6361da64ab3c2a3fd289ca2692a65d73fa81ca2d265d354e95420184aa33be8aa1973ca8209065cb04483f961fc21e122585b26889966a454cf61694ce61f426b00b803209a4b5b3568c3a2d665c72c38222120a5c38cf8bb196fe5be424908e68b65bf68e90966dd65bb28b8c7e34665b707981ee01850131a48ee640465b31cb872646465af17e8ada02e65ab20083450efccf234284290d1c3be0d1586b0f180f1534ca8a03c54cf26598692aecb022bd8eee8864a7331b8dea480413353394d2018412f29c8ab9000c12e00081318f6c4428f641470f1814610a65a7279a45d34dc4b212d8db234d652b0f689f212d64e73108e4633d8cfe2fa8dce12a540f37a940d61ac98e266986990ec4f694a494f426894d894cdfa89464070eba43961bc9a661b63b7199a4e52b5ccf62b557332a7973131dc3ba9014a7f379a3b50cbcc760cb4a272898a7d7abce2a7ab62cf175a2cd934cf261a44403381a4d1036c0da10047233f387217aec09a7ae63770f6a3758d8cd2e8d8451f138851d50fc4fa50f434302083412e5c7462e5658f352a58d968e18a8828bce965cf3641661eb31ea1e9937e18a3cd8bd641663ab8658e1e4508aca1108ce24914bdf375819a2f754672c39465822c44e12a55cb2c3a4dd55ad5ca46d91ae55a55cb55b91ba5725eaf31f8a2e35b90ee3465e933528e024b25e6f28a8a323818c4e2e04eb33818e490e0ca2a3ac8e8e3558cbe4b28382430541b79b9eae506a08a16d9e91258c96237560bf441a595827c9c28ea5eaf79b9eae82785a282f659f3548cbd966cd6e31f8a2e43da5970f28d19964c36237c86a5090c2422c88be93eee07e4028fba4604ae31e78ae23609169963ce0232f4f7b27aa3453dbcf6e3de501f34b901d93ac1963f3a4e989ac0aa3bea269962d19a6e3658700b803209f65833f58eb54ffc4e64ff47731dc87f58b3c2ea8b35c530378159711dc4671464db029a4d995fc8f61ef657b0b6873209d657722fa55f3cc8589955d06e1fd629f110a29d155cef217f809a15545e7179a55d76fc126759d20a4aa50133a5901165fcb3e65f5d4f3b7a555677e50e38a8e226779c6b70a91aa7045c477119c6a16d9d65711c5ba7115c537539c5216f9dbd95ccf32164656f10f9c6169dc9c269d656b21188d5959d36e4b4a1be4fd656341b832a1fc655f3cc80de164655b3e986298b7d06e0caa2de14a5c471709c45955c07e14a655340a9be9953cf3a162654b0388585677ce2a38899de94391b670559df467a50d58fd9de088963d951cfa23fd5a1346d919e68459f7679919a67d652b3cca529950c0de163653f037858594ecf321636537030812594cc286030811d41fd07e945652f3b7906e427585b26c89a6266985994ac58e0138eb561bc9ce26e986d941c0c694165273ce858d1e6ca1a1e665230318579707d1a646e91b2707651f3eb8629946cf123d66517033870e94165132368595943ce2a388a50b6e29b864669b79941cf2215d65034008eb593fc19641864fb3d692c74fb92c5333cf3a3f848a301f8519227c8a233a889d100c40233364f7065874219464f303b80e22fa64633c48eca918a4ed8fdcfb63ce8bd28fd64ef01fa0f993ac7521944e573958e663fd520f4de920d939c17a1b48629938cd621329435937ca7a3018bb192bc2664bf60c702482be92b607f3ed90097adcae63bb809e29b4ad73448ad610a4b4f3498b4d7a0cee63bd913579cc0e29254a6b0278eee2b98a691c8c7221945e6f79c85ba16b85c279b5e7379c85be1699e8179ce07e79c5e877ad85be1699e857ade0c61689eb5812dfc67fb85a6812404b012804e58c64db3bf8555935c1c60ae64d330c8e41933cf0615464c7425a4c54cfd33e4a164cb496879e11964c784d83624f6932221064c31c8a4bf3f3864d92ec6727e6607f16ca07d87fe1fe0ac5ebb17b854d78dc3ae34e9eb94d8cd2a78d44773ce9361119c466361847592dcbb635f8e35) (ReplayFast.packedGroup 6 0x3e48ee680d41b35688cfa34591263ca88ca06c842a2445a0b4aa8c969884f2b5689f7e7fa9a0a3ca5a2320e93f53cade4e01b8f2a44986927ff8d0e33e8f963e28a9a3ae8ef23bb8eea7ee9ff62bda00620e8c9629191ca4aa93f619786867ba87230be87cd063c6927ff8f963e28a9a3ae8ef23bb8eea7ee9ff6801883a3258a4647292aa4fda7d619786867f99eea0638721682d5a24498f2a6829ff61a49ffe7df8cfa3e28eea331a0064598c9670055a318185e27fa556b55a955656991b25685a0b2b9a7b967bda2267b9a0a46c99e567bd1b646b99ed688da2268391ba67c507f41f85259f5c6724fd5373022a00e80891662e251df1ac87cd058c04200c8161138c04200c815906cc8ca179402b20e8c961388eda288a7d614a81b200a91de4de924e87c81bb074836906cc1b206e93720da67d73258a224a692a64aa91c649391ca0da81b687c43670ca83659f4d06e1fc67cf3b7883a0218525759c07675981259f2c17e4db823648a92d99d6c3da9d6a7c737484b99f0c9b21a767bf131a4499eeceee3e462d3314a2d19edc4ca71755fb35095f99ecd3ca50367af0d793ca8d867070ffa19610ca7058d3cdfa2439e920d28a368d3846587acc4287a54770ca8c9641b836651d90a59eac3664dcd3722924b8b325906e2e2649f590879667a5c1f011805209c5b931d784763ce8276927905e416820e3a19305616db926169c0d468dc1e6e291a26de5b936e49b7d9e9c02e011839a051663b2c3a639759dd6614767a337e8dfe6f15c47981858a3cc9c459e7c196196679b27b844e8d1a142345a4ea12e520f3b18ab2000920e2906797026855b3bc85599e4d02a800678f06586499e2cc8631e83999e1d076206660b221a6099e0cebe3c78ab63d6677f3b193fe290936a4ad677b1808422056649784d8362902d3da79cd27e1194d5700c82712f7cbde90243d79259e720f584b9330cd563305b9f3039b9d9ddcdee6d947131598711430d0ce96790c19dcc872978676f16ea4ed9dac0ce1b985759d9dfe27de8c967f36313142a3119d8d0e222a638f0d5869d525c3fe865a38d30bcc2e525623b2c38c020898bb684ae23a84a43370cd83899d5cc7a9d5675f8b1a5de9d5cc82433630713083c28c1a7559d6d10646461eb094a1ea1318daa36c8bea34484a99d1cd92124448f303a7468e5940212367570f084c212d673f4549181518ced22cf94619c8c06a3af8b3e9c4cab229064e70a0a7226de488310f88816d9c35a1a75b0f11089961225aeb4669aad3dacf763da9305361cd8627089966d94d876ba89b26c3448f123848a3368d8592dc3fe865a711905c79690563974a3a4b64ec8cd22ee6387088a1960ffa72e262918e408a385616d1b69cf54cf61694cd87ac4c693950ff43fa395503cd26503414735a81453f4cfd287a43f735083f5518c0825184ae337f8ae1924cc0a924647f0f3a47d9d4c3ae7af616734ba165234cd2e2345b9f3079b9d9d3e6be2e1410b0428abd66dc9a226a99b59d2c11688f6747303a72d9d0cd924f7673f6e391aa70b63bf27aa3bd586d61a04499357dbcef64334a5b2a98a5a1575edf7b7829e7db673b3218c82207658b6b0822e66c5b939629b919cdd8ea08b99219bee6fa6ce673335492ed508c11a508672f0ffa196088a2f7123848a339a2f59cac78a5964ce30878ce1973cc3e97367271e299c9907cc7e90767236ce8c1e59d671f2c58bed921c3a6921537349393719c6cc0e6b05e473899e45297ca5e32f569708b96959c5d36a50c6713088a3878e18ce62ee49bf11089bd9c3cb1630ba3b99c2c9ea58d54733ada17251c4d873618e359c1cb0e8e3c2228e364b74a3a1964ec940292d49bf08789bd7b1dec682985a283567030d68ca19bfdaee26d9a9d016c03a01683891edc1561eda6859becc066d666f73bea2199bcc0ae0e666ef3c28a6d96ac34a4a862ff32fa2fe4b343730dca5a99bac4fe13d88d59b9c73a990585b26c98599b8c8da11d66df37e869d9b6c4320d58ca59b5c5aa94166d38658ac99a1cc4a9a166cf413a3b985fd106278a3be235a17e25a66cb4e3a23d9b1cefa3bd92c99b0c0a20e366bf3be900d9aec77a0c762c38b089359adc0d601866b301c852596ac45296a63a38e88b859abda1a1e296a59aacd7e11c63b32d9a3b19a9cdfa074847167fd9fe088964998fe63e122431704da5b60c566a31e282b5332d10627d9185296ca5a3324c372c58c362e3669f3b285299a6c7f63978529827c442827669707084719a4c8da163668f91d81fd9a2c7825de63a72fea3a5863e18e576634f2c3a34e2d1668707c831d391cc3239166832969e9199fc9aa26899b98f3e3ce4d3667b0e9894d8f4c2222c3a3d211c667718d86c947dd1f64d7667334a909610c888199bc9a26a15a772739a7599aca3a99866672c3a649998cd2a37a8c992a2c3c62a262d7442a2d5997c796653665b44189e28ef66573be8a61994cb0e29e8bfa08b8bb198dcd5a)) (q (ReplayFast.packedGroup 6 0x7ff86923b99f867ee9cfe74091320638f8e3a68f2e22d833e194c846207418f44aa00620e91321948846801883a3b9818e0cf881e1ac8ea6403418f8019cfe740818d194d12a801913273f9d0223888b6063e17a7fd8cc63259a59011cf3201191320c399de063864b98888b27f1430f74588b2211a739063d13244a8f3251a8d1a98880ee22c88be238858e815a03e1cb883a814918e45c9a6d011d1ea3cc98e67f6a04e74b9d327d3808622c946a179858a95c81fe1d29e661b387161cb804602fa06e819a01e81d98462ab82963b8817e2e8a07a08d92261b8402b7e19cc272f9f7a7e29f7e22c8f32988802a44c98e67e6402356881b23ca9f860089cc272f9f7a7df8f3247a946a7ce818e7e68ee663991323e38d1a988a2c62b380ee22f9f96394858e1cb9f9e4638ba21dd418f47a9f3a72f9cc23cc946a3b5802a22f818e16380de03b9e3e346807244c81fe1d29f967e48aae0a58b32290a1ca4ef83427e78f8a3a190564168bea3729185063c02a22f9f8e3b59cbe7308f3251a86ce1c5872e7e09f9e19c8b724b492de4a0a222063911244a9fa241b883250f418f72f9cc207f874a7e59f922cca54500ad1ea7ce9cbe7308f3251a85e6162a5729889e3e1b387161cb80be44c9f827e781fe19c9f960a58ba29f2402356881b23ca9f86063830e00a80223cc8ff9186c82e0ca84ee9f5929a89787ea1fc861a39e91c50d9df3e7f287067ef43432e88c2100ac30e00891ea3cc832a13b942600a9d3e7f89f52750946a1d280863b5a06a28881fe81c8b320d09e6a0308aae2909366472a25e47192aa05c817e4fda0221978716192858a246888a50443433cc85e603788be16386ce1c5901107fcaea3e5402b509830e00891ea3cc832a3b3802a162858e95d888a231802e01080de9f4930a89791ca4a681fe0d093f619786523a18f890d0dcfa73c9e4a1d2806e9d99fce29283422ca9ee61a3820907fd06e509832a1f481fe9f59f3e7f287060d941ff7429d061d29372804402b3b3906e00891ea3cc832a1b387261c583662de9d0a741946a1d2a012325802a222a7d24c2930e89791ca14c929a87c90a63fa93f500add067428f3251a874a80480860caa57200b804202f802a7bb91662e28b2a2cca0160be81fd51accfe231a6214dcd3722ca8b3e2cc9eee80586ae50dc2fa0814b7b9f58fa619c929a87b8b7218a817e7d243677cf9fca7ef8fa62de40233cc911244a913250991be1b387261c590122d7888a008a57203a8365404d4267f8a062808a7d66418b712d7c32a41b946a9f44367509832a0d9943641b946a404891e4598b5e7ef546b3b3930e14c943f459909d50ddd3e7508d1946fd13244a8f32162858e95d88c623880ee46f542720b88367f851bf0d994263468e2a46f9d41509cdc274f918646fd16669c9a3a26b99ad0d9dd227478d190c3c3660c350131fd87ea41b888a74f9d429884fef4b4a1be4c0a6990d9d1ea3cc832a3ae8eee3ba8ee6819a07a7f69f4e20e906e0d986ce1c987161cba05e807a0763eb8b7b05f891e18ca25a1fd436720e8c96022832a162858e22280de9f49e664c2a25e47292524a68a460d9811a9f3430f3cc832a0c39fda20b8f8a47a9f4e74c9d2e3cc912a44ca07a988888a23888c622fa7d2007a05e47886ce1c5872e4b5a01e81d8fae05f891e18c430f1ac830e4054b5f8089d0a741a52e988946a222a25e9f447776d69be246a9bed0c3d1de3cc8f8e31298e644c86b247a87760c385e623889851ddcc4a1ac8b7a0ba8af626188e2008418f5688f2a7e19fba0639ffe3b991de1ac87be1a4913240594361ac942673f9d024038fc23ed9fe61dd9eea19b999e65e91b666547771ac8b5e0b18776250897d1a4c6b23b994263e586924049eaa21d91a1063cf2a56881b27e19fba20b87d246f818e8018eea21a8906245888a0f983ca2358fee9f593f67f9868624f943e7ba4fef20b80860ca929a4a9a25e49387f20d9906a32290c9063d5a23ca9f867ee808646f818e8008fa23b5882e52b92ae88891663fb8ff152bdf867ee808646f818e3b5882e4fd8fef19786867ba906e8008fa20ca916625f891a1fd930e88885323fb90a62ca8c8a3259ff63bba5f546fced620b832a444912a801906e459909e51a869a4a0a25e4a994ae9f487f69f593f62469fe619786869309eea800943e7fc917226391bd468d1a2616418f3c9818d7e1cef2744c6aa2188551743c17a3e9862d3cac1b25689f867fa8f2a3bc8f323e28f327449d0e444912a44ca03a988888a22c88e2809963a20d832a41ba02a9f48eda325a2053cadfea3cc9d127439f8606c95a27f080863ca912a44ca03a3b7883a988888a22c88e2809832a9f4a25e4a6884e14a6623008859203a8d193cadf867f09fea3cc81b25688f2a164814724481463e54f2b3cc9d12743888a23188b21d2a02680a8f2a3fea0393cacee20ca882e0218c9641ba7d24c2930e89791ca14c929a87c8a46429852a2a68fea) (ReplayFast.packedGroup 6 0x5ef41af0d29e8d034daa60349d026b3410b3cb8f8d034d7be042965a03483c2130947a6a19ad61a39c5e2fd8db238184ae12a9aba27f821207193ba87fa43d042d7be03483c2130947a6a1843e6b591421a38bf69389aba87a9ac22c38e1613083c29ed94929128db26b29ab612a8a7229e82124ea8bb1034d7be54f95366189be26b39aa66779a86034965a93884ca6ae8dfa6b5914246c9ad28bea186524a44a2fd8c4236b9aca6ad9ac28e68c6e29e81b628e90223fa9465034d8626779a866f89ace35897be0348bf63908daa3819ad66ae81c63008c167429ac26ada6ce66c40d35ef9aa667798624a09be26b38d6210c80d204299b27a59aba37e81c611c9a3649a9ac2865904e12282129088bed042d7be10c8ce20719d39034c2825ef9aa66779a8661892826f89ace10c80d21b3821e26f878a3388a024a1928e06f81c2071879e4ce93b248f99766aea6a23118c326ad9ac209d8a7a03f9f6a97b86b21aa868a3658d7e7dc9f567d9893218692a1034d7be6a999de6a198624a09be26b3843245b953e54d810a06f81c207181ae6ae8c4630c9ab66b08a7a088a72e6c3926a4a1928e4ce93b22eea5ee3ea8d9635f893624c92a218a832a4b492de475934a03f83b626080d1042daa66779a8661892826f89ace47c9ad65ef843254f953637f914290f926a49ca1964cda72e8ea92921228aca24d9ac20608fb20858cda33983b218a8c3230e92d26ae9ab64758a3e04251f367791f1744e29611c59df6779ad5338d87e8668ce1677dd226189aa66f89ace35899dd68dc4320718c028f459df5ef8dfe596915210c99de6b084026ae81c611c926a865987e68d9d1266c59df59699de2fd8c0274ece423819ab9677d9de596822245497be10c90ee8e68f7a8f5902266c93ba29ea23a6ad9d3384f9ab9748d1525ef98626a99be26b384321329ad646c9ad243b8f7a1a3a44a2fd8c426ad9ac29628a7a8f55d134139189742c9be189a43d740d1b66b55be36b59b7346d9aa56a2d0aa42b91c161fc9aa61f5a375ef843226289ea122821e66c5a0b46a9ad9677d1b26b459af093a5a5396c3a639659a746d9acd665ceee44d59073a08f264339135639cdf24a09b6552ad4aa49c58bb1e7985b8ae9ad5614cb6692c58472f4905d5cacf06982511b43b911a86157133b1a7115a0c6063e3561b586a08616c9ec5586c50216f9ec5575cb0e84a8bb1568ce0a2938b81344c9fe09991923728dd22fc8d1212e54af524841624347131e18711529c0e21d0858546bdb8246b9b8551acc5e32e8c6150fc9a22659a89509c4fe13e8969504d0da0ee89b634f8222110849392484914f9da161e296a14eee72a66c537356e91b256c536f61398721f59861424d092614419b0668271424d092636909a62e5093424909662f53437bc82867955283265a66d489ce2a82f51bf19da091432e5be6e39b724269a3541dcede9ac50573468fc69655013350a279234ca7a3858d4231b835a37c88d20fb908a49592624f7938e435a23e3d2913535ec3ae9018356495925a4f7879e3648d7a11b4ffb3e38f8a43d99a53cacd2e10c83623294e7b1898c21396c10e34ba13a8a745f317c944d391ca7a30282225294d6b10ca2b63088cda9b49269308cdf288c4b7b12fa2b12dccd6e43b83c238b84c27178da636b8db2346a39a88d84a92b5c4c21a34acf127a57925cc5e295c4427109840a346490717a9d1122dc6aa7ae401f98188c600747ff0f084c282247eb3818e451dcc0960e6474b29e97291c5d14284c469338793ae4ee91fe4a5a7450c9cc329c7422b23b8a0906dc9962c38dfa10c8e1e4918da2480926a4a593424ea84724a89b0e2b289368e9807a06d832608a936e47992d9192cd5e43b9135150cf3e8b841f71ff896907ac54240186ca07a81f601843cb12b9ed212e433f28893e50c3d0ee46341ff3968e721dc852906cc7423cc8fe1063cc7e3208dbe370a581046c18e586811a0439681063d5d65c441473bb8a6d011cb322ab8a4100ad5a206c8f2a7e1802200a8046063830e05181fe3cc912a44c83ca20ea056750833d0f2dcfa192433f22ca62107fc14620a81fe8859fc507fc82a0c38f3220e891624183ca22c9d1a8158eea0cf8f91051c69207f814695c41ff1a4830e47a8f3222c88c67469fc67d181fe1d280863b5a0468108b321c5858e01080de7968aae0a58a42472a1ca4aa93be4fda7d60d0865e803a42a81447171c5872e22d46930c391ea3cc912a44c91be1c987161cb918e1fa869298888b27f19f4622de00e814867295946937509d3a74891661a447eb23899de988418f011802a7fb884606347072b68a611a4d17269c418f063912a8019f867ee883a801916669a468f3588e510cfcd6a2b58d19063df867ee9cfe7408f962a6868e80186920639ff63bba17a3e288b60cf8e9a194469319786727f9884625289711a3cf963baa2da21490763e28f2e35390c9063ced60219a0a688404700a9f860119fee))) (q (q (ReplayFast.packedGroup 6 0x5ef83266ae81c606b800603496ee1488b4a6b28d2e902a4412d2c1ae33a9ad21a2cd5e38090b6152c8664b3452335780d25bb97be0d2835a6b28e0242d92cd120c3560fee28a11943276a983261a29ad10c9c1ae84f9ab60fe9aca35284026b08a7a59680d25bb811238183266a997be11a9a2a0d583ea496879e6b5919e8ae9ada3ec9a8511acd4242d81b64b2834a28d91610fed65a03496ee06ba13e6ad811235080065ef8df20d693ca9c0432706b800659680d25bb97be61884ce32d94926b242af471936629241b742da73106bdbe26b340075ef80d25bb965a06d98620e9843206b80060ab9ace379a1b25009406865879e120828611c42af59680d25bb80060449ab603d81ae06d98624229d325ef843203496ee07183266b2835a34b94520ab8a3649a8a2e9c19ac10c9d7be0718dfa10c80d25bb83a67a4890e28d834a8de9e8e4a1927615284824e79ac20848b462c2a149001c1ae5ef81b6618843203496ee0e9908a59683266b280066ae8dfa07183fa7a4890e28d834a8de9e8e4a19386496927615284820fb939e6b082123508b462d29ab62c2a1450fed7be0019aba37e81ae06d986203496ee0e985226b3400759681b661881ae0c99aca03496ee0e9908a5ef8cba6ad8d4200183ee0d2890e0fe9ace4a4a459001d65a06d986206b83266b2908a32e97be10c80d25bb83a6495941e865940a8fc848286c9ac2084821e6b3a18230c99b22438a928c980050c9d7be10c80d25bb83a637c835a34b83ee495925a507a1961e78f66502a3f20ab9e8e895a1b26b081aa6ae8a366b38b163818c322e141af5ef81b6618843203496ee0e9908a59681ae0c99aca0d68d2e0fb9256496a1961e784820a382ad0c9d65a4228bf62fba20a6b341af5ef843203496ee0e981120a882966ad84824a1879e0ab9aca2fb8cba6b39aba06b890d0abcdf20d6846906ddaa606d9aca422965a6b5908e6b499a63578d9626f41b706d821242297be03496ee59683266b382ae0998bee86c940a5059aa64a4941e49093ba0fe82b20719ab92fbcc1e3068bed0abc0d25bb9ace42297be5969ac29c6946a86c940a50792660d282ae6ae8cba33842af03496ee5efa1b25059242501939a50083fe0718b0e28fa64a57282ae28d8a766ad80f63538af5499c0d25bb97be9c6a1b2502941e4a494064e694020ff9ac242283fa6ae8a3e5728a366ad8d4e33143fb42280d25bb8cba38283f90c9d08a7a4890e0d28a363808d4a06d82125ef965a0c9846649d854a48f9ac20999aa64ee82b22fd8e410c9d08a243834a5ef80d25bb965a0719aba32e9ab6044a28a42297be243834a6b58dfe11b8d9a6a9965a422890e5ef81c66ae8cba6ad834a06d965a03496ee04482120fa925649883fe48f83260999ac2234cc0a8c6432759699b2447a6a106dd08a06d8326234516349983e933adaa61a2d1b26b5432759683266a19e92243834a28d8e02352868a49c854a5079ac203496ee3908c3a338e37e6ad468b5ef890e0d298590c9c90e0d29e9228d8e025ef80d25bb965a54e9542113868a1198d820719aba32e83266ad9ac235081123028a7a2af93824e1939238c91fa33883ee8ca8cea26289ee2799ada66c902a45d468b1139aa67a48a363808c7a38b965a54e954249d939e1529ac20c99aba1a2911f2fda2091a2d7be0718dfa2d18b0a37591521a29ad92d2c0d25bb8a762a09ab6350911d0c9ce0231ea6820c99e468608f3685c454b49d939e49c929203496ee5ef8a3e6ae8cba6ad8d420448c0a1524a3f37e81c685648d306d97be03496ee5969aca31b8df20d688d236a8e066b59aba42381c66b4846649a927249d89da4e7940e6ada14a6b08e163008b0e2d29162491843e6a18a3e3ecd0ee8d24a3f3819aba36a97be03496ee0d681c61199272276940e6ada14a6b08c023ec9ad9234c1b66b29aa6422965a28f88d26b451f33d2a6c9234cd5e3908bf65ef80d25bb835a3659ada47c9ab6044a2920faa7b26a192626ae923e30c9ac223483a28ca89e666c82269a851f33578e422fd97be03496ee0d6a13e30e9aba6b081c62c38faa6a184663ecc0d25bb97be49a92720ff941e52c83a2339a32a86e89e640a99b13eace1a37c8c6e10fa29a451a435365c0d25bb97be43ba34a44d9a868a481120439ab63e0991928fdaca4239ad506dca3e6b2965a6b3827606d9a865ef80d25bb8de634e8e36502941e137a08a0e894b106dd7be03496ee0d68de634e8e3606d94050fedab6044938a0fe4a3f28f9aa5338c3a233f97be03496ee4b292ce28d834a0fba37a0448bef6ae8cba6ad4a3f6b3965a09d97be03496ee3798d3a38d940a5079292501879e1378a3e6a1844e12c89ee6824a3f42297be03496ee10f92a2894834a6ae8cba382a5ca6ad40d30349ada1a29aa5274e1968f749bf4679ad909dc2763079ab51a3c4ca1a349834a58c6e368468b4679ad5186c21e08543b342d8cc109dcc1a9c6a14e6ae4217274848906dd8ba) (ReplayFast.packedGroup 6 0x17b8f1e213800e19d9ee60808f4a3b48fa619782ea02487ba1b387e67cf820607e8b2a13883221069f790c8c0ce05f856228884ea0cf8a4241a936688791c6868857e0c8832a812865322286511c6e3c27cf45ef213800e19d9ee6080865e01980760229e4a7de82ea07e841a1384203003884e080807617b871a1809e491c6c5ea17bc66a7f085cf17d9e55080c00e19a884e0808f1e1c685ea21382023c785cd171d4367f44203003866a21385c608085ee1c6dfc21729fe917bc5ea21385c608085cf1749fb9171c59a0d48ed20038676213865e868871a50c943a4da920a2908b2a17385ee03081260a0887a17182067b9487b0819ee9173c59a003866a2139fc27fa93ba173828294d9e551c6c59a21e45ef17b9e4e1719e4917bc5d617b9fb90d4ced293e4203166820215e800e19d866a213865e0d4871a17b9ee67cf87e702482ea8f0471b1979fc27bc9f420269539080c59a3b4800e19d8fa619a84ea213865e18586fe1c0832e0d48f5a50c936a2908b2a2cc82024ee9ef20bba02d080c5ee7b99f3e02482ea08043531979e4a7959e1678a80a61c6432f3b48a22031887a50b943250ea21e39f91c64da920a9488c720119712291812a04983ae1f990de2cb8d2e0d482b248c923e0ff832e2ed8d8a2898ced21eced23d6457b3c78ab23b4a4fa4ff400f296a0123b4887a2139fbe3f6865e218945215e85f617a85fa7949392806953e4e2800e550457b80888623b48a9a153a1b6154802e00d80ae0269eee3a08e8a3bc9f827948b3e8068c961b89366887a25e15ea0222dd85b27f9859222288b2958a00d2ddd90a32e990d003d4327e080a600346e302286e1296c84e7ef80b61978f0a89b487b2139fbe21e85ea296400f4da800d296c87a2139fbe1978a5a806886217c4a5b2139fbe1978a5a21bc0ae21b854d296d48a794884e7ef865e870a0122ac9f822969eee2cfa7224d9a21e8718036218a4ce154a0223a28c962dd857b20da00e207888a22c9fe60318f1e16c85792ddda466908e0a4904a5b029a1c521ec84e7ef8fda19793924e280a6871865e2139fbe3f693924e280a621fa0223b3948a7948a5a875887a3bc8f0a806a012572800f01d8ab229197123228b2a0e680520034a5b197884e7ef8fda4e4938a029948a7949f8254fa01287ea6ee2dd8862296553f197884e7ef8fda4e4938a029887e8088ece54f95cb472943a55055a33bca3fd550c59a17285fa7f9a01a3c78ab23d6553f01b865e2139fbe3f693924e280a621fa0223b386e22ac85fa806548b2139fbe17d948954ec2be8f0548b197809a871546f2189eb9213c65e19f86721a1a00a7bb884e79494670ba941718087cd502c09205881f9176c5da51b484f1978fda19f8672519948a50289d6505883a9f3929a897884e211a00e5259537246897d525c32a955548b1979489519d466522c866261546716f85a200aa0191c6c1861c65453197a4ce3c1a3fe51485ea4e4545317a9389505e02219ca079502e4ba7e04f533b091163d451df18191dd4f2cb3e3259719072d3ca07081ca5fe53cb5a381d257c53bb2a9a00a7bc866e7f0865e21889852a9c65e081487f21f8aa54e4d3921a086768025393807866680d538b7bc9f0219a9eed48dc22210c81c21e482b248c9236525879e9aa538746c9bd941cc4c641c4b9b1318b994a5e1ae28752933568c3a908a3b94a0d3aa4a1a2f5499cee2291a3ee1474ce3338940d490c0b692951db8dd8dd208351638dd8dd28d45073093a5293cfc4de13583c28ca4d9726891d9353cdf20d689961a74ceb2658f3e8e244930ee90e227384912eeca7a3028bb932dcdc28e64baf4ea93ae3d9932e2d6e15e32849bf2c3a5d509dc9e615b41af1df8a1d034c35a89540076b582766b58bae6a99ad606b9aca2d68dae3819aba32d89be5ef80d25bb835a001a39a912a2fa4089ab6310940e6b08ce34f183fe8e94cb75ef80d25bb81ae6b2835a6b58dfe00184c66a998629dd98e69f0898a2fb9ad9307c98a2fbd0ee8d14b5b6b58b5a2ebdad246c9aa52d6c0068b49ab606b9aca03496ee5ef8d5e3928e421318c4e6189aba0e9a16506bdad600180d25bb97be06b8e028b4a20a5249ab631384c63509aa6618919e46c83a610c9ada6b490ee2d69ebe68a4b5b3808d4a42d9e92665a1a52d2c4327af43270d281b509ddb726b3400754e954259683262fd80068829ace09d8c1e306a71a2fb9ab66ae8b162a0a70e2938d4e1448e0a5688c2e2bd8b863bd8fb63c9948a03581863ada5d27ac90720cca75d001daca06b9ad603496ee34b80065ef8df20d68ca227694a24f6927e0c98bf65968d82119916a06a81c63f69aba381a13e2e39ab62c58c0a6b0452337ca7010c9daa606b97be03496ee59683266ae81c633a9ad2357852268a8356119926a49c92761e783fe507939e4d483ea03d81120439ab66468f822d69ac22c38a3e28d8afe29da64a2eb82924088a1e26291720c39ad9148ccea6b4965a)) (ReplayFast.packedGroup 5 0x2eb24e884620642c72b69681080d9ea68181fb46d9a19048d8fe63a91b663c40af2d9a27d00ac72e949400f0be81f9002c0ae003867619a884e197800a00a9efa4eda1c100ac8628ffa1b63c2a155002c02a7f09ee67f381220029fd207ecb66081400b048800a5059e49002c12202a8ebe3e9871a03d821205f80c20a58009048cebe3e982820ba82c60be9e4a7cf9fd205f80c2002c00a7f7870a2e8a1220d48235002de4a7cf8ab607e9fba17480c205f9cee73d9cfa73c872e3cea54e163888a23288b223188be03b9fc67f28366346891e34786324b492da4c08456481922a08d82322e7847e0808e6a3c587fa4f7800a0ca92560fc8121080cf520cf41fb3c785b23d692c6868402b3e981fa0809fc27b99fd67f386063bb87227f4898620a886a21988467f89f7a00a9fc603187ce0a082c67cf817e1bf87be15e9fde3c987363e29fca444888e2d7457b3c88ba208d90320d4d34a48b4203218857a80aa4aa7bc40af003867619a884e19780ae0808352218857a7bc95a280c457b21885ea17ca1b67bf435301d8ed23e99fc27b99fd618187227f48b322ab80464d9a1ca87b93be1f387be0a082c61b39f3e05f834218c9fde24687367f2891e4ac9fc50cfc9d67f8432f13a817e03091c50c8cc963b4832a51d8fea9ea4203003867619a884e19781fb0809fc27b9946679240af003867619a884e19780ae2a68ab22aa81fa080c862080a1b6153809a785420317a85cd07edfc27b99e4a07e860250241fb0ba82fa79740af003867619a884e08080ae7f0a2627bc40af08081fa898800e08081fa0c886ce3b486763e98fda1978862514854e22d9f0a02b9e167b886e24d9a21e4fa93fe7ba87261cb9ef61f89f050c8c65e1ef41fb080800e19d884e1979ee607e9fba0c89f3e0cf832e0d4870a0d99fde138c8be95343530cb8f4a28d87ba0ba82fa7f48afa2cc99f90cbc3521b387261cb9fca7f7832e2cc85c50cbced20cb8a410d4c07679282ea081433f213800e19d9ee607e9fba3b48b2a0cf86ce1c9872e7f29fde0cb8a4201d808a7929f7a106a2cd0cbcfa60cb93650cfcb2a003884e197820219d9ee607e9fba0c89f3e05f8fa60cf82820ba82fa7929fd201d97124d9a1ca87b93be0d09fde95388be25f836624686310cfc65e08087b90cbd3ea1f843230b1872a1f041fb00386763e9866a13a884e3c785ee07e9e4a16c835215ea1a218587020cb41fb))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,93238),(2,22859012653),(3,14388858017933),(6,14315832778760),(7,4006810748771192999),(8,8208973690593318),(9,24754742676520),(10,16447755603590),(17,5840507096467247620),(18,17556679805063),(22,24201998485),(43,16039741299332),(52,6128138514196347417),(54,12528190827145),(66,2153160793249573589142),(70,3826100923738925065),(72,15416560737320),(75,548755403131451269745732),(76,3824198903642761244),(78,3500750621911618697),(81,16040144767620),(87,7047339143139972),(88,13766481745545),(90,13766483845257),(91,19662509981209),(98,8811378329066123),(99,4295746193206367394),(100,19670830431773),(102,7261954095783558),(107,21998972984877),(108,16034633436815),(109,17139791915668),(110,1304149301464485658630660),(114,8739762410117645),(122,554657903113474080143647878),(125,4510297533218903194),(126,23379345966),(127,987947476154968187908),(128,58809390),(129,27425579149),(131,34291150495),(133,10071464107324430),(138,8953967344696473),(143,3500504125148569220),(144,14321486209675),(149,8388202044415633),(151,1922197484753781599876),(154,11978433175173),(155,6838640511356036),(157,15487026937497),(158,5174290599591316502),(171,242182544929079690695019524),(177,8213794832878257),(186,32530853043),(195,34290916542),(197,257961424124437893324021767305),(200,553523470874360902855172),(201,17139791915541),(203,7009926146103710212),(205,12390349482628),(206,4403268670215775896),(208,6056748940984852495),(209,12252776573075),(220,25146241683),(224,17072014067353),(228,28501422229),(231,161565),(236,17140733536921),(239,14521324611720),(242,4041922344110338198),(245,2356470166586377715354),(247,595841864647958124672128132),(250,37587527688),(253,572496795310984970644500),(254,1996225517576),(255,211791),(256,30255718093),(257,66942647),(263,7085755747341444),(265,8670639495398041),(273,25543392915),(274,11016496292491),(281,38125447180),(282,308780019142127994553352335880),(285,32125832847),(288,3646031140872),(289,19662099985430),(290,19662099985422),(291,1985002157303931406),(292,600553625773413312766478),(298,11016497343630),(299,13078217176214),(300,13078217176206),(301,13078217174158),(302,13078081645710),(312,16449636225191),(321,31455794829),(322,8142874722520726),(324,28642218644),(325,16317984118956),(326,10277415978813956),(327,20075359784997),(328,11970669802961433),(329,10280715587439108),(330,10280715588487684),(332,208757),(335,32936921749),(336,2291252187905562),(337,10312394461958160),(338,16797136956085),(339,12392635386500),(340,15692245061797),(341,31317904009),(342,16035841395332),(343,15692245060228),(347,15487432736409),(348,10351222040580135),(349,10351220965264902),(353,12530342776454),(354,15829952975015),(355,15828877659782),(356,15829951401606),(357,15829952974470),(374,16042292241063),(377,31320526473),(390,10071464107324433),(392,10488934797694474),(393,147229),(394,10492233332577802),(395,10492234943190538),(402,17556950864097),(403,16311526185131),(404,32527688759),(405,16105367230090),(406,16105367754378),(418,33479305909),(419,30253593233),(420,3091958432413905595406),(422,204661),(423,3241227008094740),(425,3241436388276756),(440,11407790176242197),(449,8213655246444741),(452,2787442124183145030158),(453,11056491107476509),(455,164639),(466,520199608588817691063318),(476,14592727393417),(477,34150128718),(486,5478597135764049936),(487,213789),(493,7226632157085841),(502,32928518309),(503,8322989976095),(506,15490927663776),(507,10774259678341171),(508,10774259140945426),(509,10774259677816338),(510,10774259678340626),(511,15487022740110),(513,23800651823),(516,13149220708495),(517,25145990827),(519,16654588274322),(520,603204246493442935081223322),(521,16655125669522),(539,23129574037),(541,34291176167),(543,32928516740),(544,4087445900257821),(551,21311373730854),(552,10277415978813965),(553,4472477100292633),(558,31319219344),(563,6556823552086183),(564,11757019067589134),(577,59859621),(579,32808217236),(595,8601357005334),(599,6733021364961935),(600,2309849960702910756523),(604,31320526470),(608,5174431337617331226),(623,3064414558519884536337),(628,28389473532438),(629,125612),(630,215893),(643,8703690338557086),(645,15350127750318),(651,15489718126728),(655,11686650724760081),(656,11406618723912196),(657,11406619797654020),(658,11406619798702596),(663,7755433908709509),(664,15696548434117),(665,14595962014340),(666,31326309001),(667,15696547383940),(668,7516303142908367898),(671,19529358653972),(674,8670639898833543),(675,3736100264967216262),(677,15833181032070),(679,15421656855129),(680,16315023723157),(681,27418237485),(686,1996074744839839223940),(690,19662509981206),(691,14181894275727),(693,30253596313),(696,14680488693217812),(698,4439755275993715350),(705,3501489495608205956),(713,16108059989642),(722,2254899684729696790),(723,2093475991198667276),(725,4511953607518947994),(726,1608465942420143176698900),(732,8989156283858585),(734,17548607042193),(735,8597867883039),(738,1145808495956516940292),(741,16448427742887),(742,15487029034641),(747,3091922545385173437460),(748,11757088458443790),(750,11759150042456590),(751,11759150042745870),(759,605631542721451687497252506),(761,16383207118022),(762,14321487285390),(763,34290891963),(764,16383071587470),(775,34290890303),(776,19527753808410),(779,8177645568496324),(781,8318657934729868),(797,19661164658193),(806,11970670340647492),(807,1660426737913969177),(808,11970670340647444),(809,3100489518952980),(810,11970670339852308),(812,1921456566119264700936),(813,34290916563),(814,32805067465),(815,15147331848340),(816,16797136153241),(817,16796599290004),(818,34291150511),(819,16447352950415),(823,2254584679219609105),(824,3876132708717076),(826,4474699276319),(836,8988951872102047),(844,24202299085329),(845,15487425658510),(851,2995146320525849),(853,7259957204159621),(858,2254794960011542045),(861,19662508932634),(862,1090054354851257924121),(864,38150093332),(865,8951011707747871),(867,11757294752402446),(869,2995145783654937),(872,7786519121491432474),(900,10000958728975385),(908,211839),(909,24202299093072),(912,30256771280),(913,1015996634260212034577),(914,30256771232),(915,30256767136),(916,30255718560),(917,25028546304044),(918,1533409364335669777),(926,19733912238618),(940,30255717024),(959,16310719302276),(970,2994939356789273),(971,8213862748890262),(975,7894381189472398),(976,19735533105232),(984,24755145314344),(985,213845),(986,4602520039787431074),(987,4494115958587740834),(988,4367733621030212258),(990,34290103983),(997,33347178664),(998,938299795181423119),(1002,4474266358397465),(1004,34290890399),(1006,17556546373836),(1007,4277449768890374298),(1009,8425243860378778),(1010,16868813678772),(1012,27295046827),(1016,15828877659791),(1019,2758834907231085143044),(1022,1102436881185352412123286),(1028,19251265810964),(1029,62232748),(1031,7982875423769),(1045,595922200399177536163624086),(1047,34154060974),(1048,16448965138058),(1052,15486490066577),(1053,10281883818543625),(1054,32944540840),(1055,1025597568283200200196),(1056,31871062732),(1057,17213353486002),(1060,4475042307978095134),(1072,4422057950488651924),(1073,33350330548),(1074,17070931634752),(1076,16383207119558),(1082,16454879106703),(1086,34289608370),(1087,17212682106551),(1091,2347050046295766572186),(1094,17556945861792),(1095,59091537),(1112,17555458441375),(1117,13449173917031486),(1118,1206236493492571726492822),(1120,34291182830),(1121,34291182782),(1122,34291178686),(1123,34290130110),(1124,17557085609150),(1128,66711776),(1131,65061440),(1135,1626381703966952278029),(1136,4602202692570930850),(1137,7009925527627107332),(1138,207685),(1139,16317849112744),(1140,16455825723560),(1141,7154040715702963204),(1142,34273575071),(1143,31870771856),(1144,204595),(1145,7298155903778819076),(1146,31319215759),(1147,7586527292834713607),(1148,7664323383298658824),(1149,171841),(1150,221977),(1151,7588219999861902358),(1152,7516303143849202714),(1154,207625),(1155,969825588630150713860),(1156,153357),(1158,146201),(1160,199439),(1161,8986886527348377),(1162,207631),(1165,1443935918967503377),(1167,217873),(1169,7444245549811274778),(1170,4829585862192536068),(1171,204565),(1172,207637),(1175,9892103855810577),(1177,1515747497146862084),(1179,19322528609300),(1182,219933),(1183,221981),(1184,14642206966562318),(1188,32002907849),(1189,37732252720),(1191,201509),(1192,19528694905364),(1198,220001),(1200,5316572067735800836),(1202,16797136956100),(1203,16797136956052),(1208,217903),(1211,16796599294612),(1212,14252096437905),(1214,17556546614943),(1215,25146769038),(1216,203571),(1217,8989294401258658),(1221,213813),(1222,215861),(1223,2092913248068461588),(1224,222005),(1225,211767),(1226,10488935200347663),(1227,215863),(1229,211771),(1230,213819),(1231,19734845469708),(1232,3176173276195987983),(1233,558107830107083554433032),(1234,208751),(1240,8326479100442),(1243,6556824353924638),(1244,65111617),(1245,4835074622627255300),(1246,208709),(1247,7732475925962986522),(1249,8950866227009601),(1251,217929),(1254,213837),(1255,217933),(1256,219981),(1257,9892312562015240),(1260,217935),(1264,207697),(1266,1003026004576527825512973),(1267,8777913827689634),(1269,8601357543961),(1271,7444104811786046486),(1272,295536007888346133676176406),(1273,8737700825825841),(1275,208745),(1276,7081983121665035268),(1277,10281334063778325),(1278,6133923488812677),(1279,20217631100425),(1283,23376050819604),(1284,2182526809497419281),(1286,8174891275718697),(1287,215833),(1288,1750639125022396953),(1289,17205419656858),(1290,10106032023692310),(1295,4474127646628019743),(1296,14252499099281),(1299,16035842445477),(1301,5047132827281795089),(1302,1792762621681473227908),(1303,7568867561991580686),(1304,3580634351106904037898),(1306,8600408595733648),(1307,23801711241),(1308,566865534806481813436712090),(1310,17548607307414),(1311,14595962014345),(1312,813100675710062962705),(1313,11759150178277902),(1315,34290105499),(1316,59091616),(1317,10774465836246549),(1318,5660817893913029149),(1319,184068807210786622028647428),(1321,12529940123279),(1322,19596466991638),(1323,32808217241),(1324,19252869607958),(1331,8949636802314815),(1332,7083486392946823),(1357,88123),(1370,65126595),(1397,739295614444095414798),(1406,19251257945105),(1409,12458934216851),(1414,2143575159334315774473),(1420,8989020060222626),(1421,4602483407068946082),(1422,26488164517),(1423,3717098077903404559),(1440,16042568028337),(1445,3716041170065563663),(1458,8736602387934743),(1460,33347178691),(1482,32927468181),(1484,8741145934869076),(1494,12528158519831),(1553,17486880005263),(1556,14388849352333),(1562,6977933679333511),(1563,12803062398519),(1567,10067203499766801),(1600,30256742041),(1601,2301059710283233208500),(1624,6128983214411520585),(1626,3500503712831706249),(1627,17074569463976),(1628,8423450695245967),(1631,1885176834432374691853),(1637,8777846450663621),(1643,12874072276625),(1645,4473986359383850527),(1659,33344805934),(1661,8952247060037678),(1663,3717098085956468239),(1668,8952247060038190),(1672,10281891470002709),(1677,3242401413741073),(1679,3418735993172502),(1693,6556817215749663),(1698,2356454091250584870562),(1722,12524015878198),(1753,3242811717335577),(1764,8423243598340239),(1766,14183645126737),(1767,14183081222673),(1790,600729652561356004937248918),(1799,14179604701327),(1809,523249332865300922278940713),(1812,5922471102452356),(1816,4406372983911449),(1818,34150086721),(1859,10492441101620749),(1860,1659615914115740684),(1875,10281883819592205),(1881,665327331016819347974),(1903,5280754788997532676),(1928,11971292707437081),(1933,3416945937627673),(1937,8811239547181722),(1947,16248049338001),(1948,58123888652),(1949,14311925762056),(1950,19252876425753),(1952,17144229513944),(1953,4185614698131509797),(1954,3428939870916075016),(1956,32808217284),(1957,30255718605),(1958,8739901734449167),(1959,9998691797842457),(1961,66648697),(1963,17556937978518),(1965,31328406153),(1969,2143575159334322085929),(1970,9998695281210393),(1971,1755617066013845118505),(1973,3176173414194881038),(1975,1921636923615767436297),(2011,16868814727348),(2079,32140282060),(2087,10071468409634321),(2092,34291184318),(2097,27417975433),(2110,10280714513697284),(2111,4475501975794968216),(2112,10844765995952660),(2113,5588619562386745878),(2114,5588619768545176086),(2115,21998971149865),(2116,19662508932637),(2117,17075374771400),(2118,2310120247737570400922),(2119,25543124622),(2121,11548799724179985),(2123,4511883240118245018),(2125,23380884744733),(2127,59087561),(2128,34288008379),(2130,15489718391438),(2131,27836912270),(2132,30253355662),(2135,21314999447078),(2136,174877),(2137,2995972832768534),(2138,7118946850904203),(2139,15695473642133),(2140,8847113526539938),(2141,16454879108267),(2142,4439755275991616150),(2143,2356470729881139360918),(2144,15489719176334),(2145,33479309472),(2146,16935246204054),(2147,6132545448337944),(2148,9582323297426440),(2149,211743),(2151,16449637013648),(2154,16455287541928),(2157,24203315853),(2159,203557),(2160,26486067365),(2162,203589),(2163,36648003592),(2164,4439367835572841607),(2166,166669),(2167,207629),(2168,201523),(2169,157479),(2170,30253334161),(2171,199467),(2172,22280833894933),(2173,28506688165),(2174,27432946341),(2175,10033050050370572),(2176,26488166565),(2178,59091664),(2179,19661164658202),(2180,9857677008317457),(2182,15696548432516),(2183,199463),(2184,208749),(2185,19253272785428),(2186,4367839247170372770),(2187,13654909810397200),(2189,32130567823),(2190,1984368699292531217),(2192,164637),(2193,7982882241049),(2194,7982875423254),(2195,31869458603),(2196,19526673773585),(2199,199475),(2200,44124813),(2201,3176385745946435113),(2202,31865277069),(2204,30646815373),(2205,3176385745946169873),(2206,19253279076884),(2207,16039743163012),(2208,5480287018699479080),(2209,2805059747909703048717),(2211,55314775088),(2212,5849081983496),(2213,38269123632),(2214,19527755381273),(2215,19662107328025),(2216,24471744661),(2217,7930873647545496),(2218,15487029034649),(2219,3238958593222664),(2220,17548607307417),(2221,4404105247472154),(2222,19533124090388),(2223,13078217176217),(2224,10106306902643738),(2226,7367300252774537),(2228,30256763537),(2229,4169151857939541654),(2231,553440190310051436833284),(2232,19662106279450),(2233,10351428197436934),(2234,276136600307031751799606276),(2235,3147298876980914328086),(2236,23932512403),(2238,33479303328),(2239,3970782161138690180),(2240,489323741118994167041690756),(2241,4583586235468821134),(2242,6836922120737924),(2243,2310156276534589365914),(2244,1163753641891093769170054),(2245,33479309520),(2246,11757088458445326),(2247,9859949053882897),(2248,12389946037892),(2250,13081841052814),(2251,5984022775290934796),(2252,1570446770115902140852236),(2253,7514824228755220492),(2254,4087720776577558),(2255,171807),(2256,1206513730503195102030862),(2257,34290105531),(2258,34290103967),(2259,2254563516436635204108),(2261,8318657665533965),(2262,17141943347913),(2263,15147331783189),(2264,23381421615641),(2265,30256763552),(2266,491939214894153164399112),(2267,16999254146714),(2268,1182753896725525078029450),(2272,16455824414892),(2273,7448935515048132113),(2274,38401764895),(2275,3241229961411097),(2276,28507736741),(2277,10105486972067342),(2278,34291184366),(2279,917894696594268122326148),(2280,2032968233056112547972),(2281,22967089928777),(2283,16864778488452),(2284,14596633102989),(2285,10492233734966797),(2287,17556546614959),(2289,16864779538629),(2290,33350340276),(2291,22067281671182),(2293,1206513730503194565161998),(2294,7444350964144305695),(2295,19662099986966),(2296,14536653853461518),(2297,34291154071),(2298,4602202692574348450),(2300,10068163423644689),(2301,16455819415183),(2302,4367909821669803170),(2304,28389479824922),(2305,9857678894709273),(2307,4602519352599741602),(2308,7754883078363205),(2309,4902736169602916878),(2310,17075377121445),(2311,17209723291290),(2313,30252810385),(2314,16447085301386),(2315,8424486196027535),(2316,242125811912511557938190854),(2318,4367733624648847527),(2319,19533124090380),(2321,4313690222568496273),(2322,30251761809),(2323,14038137640073),(2324,8424486197076111),(2325,10315903189158404),(2327,13081841319566),(2328,2003297547340237325),(2329,4601779719627169442),(2330,7259957204163206),(2331,4602061611485199522),(2332,6038981728046451734),(2333,15147331820165),(2334,13975596903566),(2335,1922197201079376878724),(2336,4403268670215762066),(2337,19257701970452),(2338,17075375806644),(2339,17551299540655),(2340,2649236575264828042257),(2341,8326479100428),(2342,16454885153966),(2343,11976529173545),(2344,15147331832453),(2347,14250078461599),(2349,14538715573272081),(2351,16448965138603),(2353,8326479104029),(2354,37722793996),(2356,17074570515112),(2357,4902736442195976712),(2358,16309645560461),(2359,2273263210943633775766),(2360,30252806801),(2361,15420027600913),(2362,32123213455),(2363,10280714513697293),(2364,14321487269511),(2365,16103487917711),(2367,16448965138063),(2368,2236333553466789681826),(2369,10351839440555529),(2370,66699328),(2371,114240),(2372,8104867203993222),(2373,20218434833935),(2374,12674015933009960),(2375,10492576929961482),(2380,4757210232670917124),(2382,16035036089990),(2383,12530342776457),(2384,15828877659785),(2386,12530342776463),(2387,16448428265639),(2388,14173290421807),(2390,10492439491008010),(2391,16036111405223),(2392,10774465299375637),(2394,8668436843809942),(2395,4406372991777305),(2397,16037319364775),(2399,17135489604780),(2401,14179607584389),(2403,30254925972),(2404,2995145789423133),(2406,17140997254809),(2407,17140733544596),(2408,2273263210943626161295),(2410,19536353981981),(2411,2152817777567926915205),(2412,8989227815886503),(2413,3500891359399975558),(2414,16934844335766),(2415,14592720038464),(2416,10103422970268686),(2417,34291178679),(2419,27835835019),(2420,6413607321012278),(2422,4294124750164023974),(2423,16933634019990),(2424,16860475116164),(2425,16310720350869),(2426,1130808009035187422317710),(2428,34288008375),(2430,5921439236297348),(2431,16311525660298),(2432,7931148401453188),(2433,4006810749039628455),(2435,30645766805),(2436,151314436038833220786751550486),(2437,4312736524929407112),(2438,1951464593711159725300250),(2439,174927),(2440,2273100658525699920039),(2441,7893279110627889),(2442,7298367422059514884),(2443,7516303142908893722),(2444,17074301029576),(2445,30256766665),(2446,2649308844859672271386),(2447,738988346639628114956),(2448,17557083483823),(2449,34291178707),(2451,14183645927050),(2452,11757019470257695),(2453,16315023724741),(2454,34288006839),(2455,7892857121956369),(2456,11971017158466116),(2457,11757019469455886),(2458,11971017158466121),(2460,8326479101469),(2461,4257989643979802764),(2462,8601357008409),(2463,6415529569189407),(2464,16798347274957),(2465,3700035871123251848),(2466,11553609113116),(2467,3970782161124006538),(2468,8105005583781510),(2469,9998689912501265),(2471,10281059185871364),(2473,19526677969434),(2475,11976548844081),(2477,3500503231390880388),(2478,7329364009095217),(2479,31871044268),(2480,14588969297037),(2481,16317309628629),(2485,10351839844781577),(2486,3100492473055769),(2487,2713461426762260),(2488,16448292736655),(2489,8989219360169615),(2490,16930540701334),(2492,14592731589266),(2493,16315023723140),(2494,14183081222720),(2495,3825609295454567967),(2498,4602483407068159650),(2501,185157),(2504,11407241090701833),(2505,6556259136856593),(2507,14536653850295825),(2508,17143954774676),(2509,3717099727169273359),(2510,28367743155),(2511,34290130107),(2512,7444104811782878742),(2514,3027142627266276905489),(2515,2190162296868879030412),(2516,2254899825121440793),(2517,32943220404),(2518,8988395667537550),(2520,10915891057019926),(2522,10351221367918095),(2523,5263905602373962253),(2524,32927468164),(2526,6238717058813060),(2527,969825696179090625028),(2528,6489025786398395913),(2529,16861284100275),(2530,28367202948),(2531,12805221734031),(2532,4293278463206120998),(2533,16035841395337),(2534,17548610459295),(2535,16105367754383),(2536,15420568418845),(2537,7472923698868871),(2539,8601357005320),(2541,30256738961),(2543,30251761297),(2545,17274131786894),(2548,10774465299375634)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31344,get4 s31344 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31344 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa53bf0118aae87293be0d054e35a7878a68154d71ac87c5531d9fe0879695298ca628f1999509cc1860b28bd20388271003c6ae00354bb454a70901dc0769df520f01d920d52ac4f66e4451f023851d01ac06a94c49bf37d89bd04bcdea04b48873508885499c08e49940d334b80d1011ced201154970bfa779522c67a9db448f088848d05fc66a05f44e31d684e122bc83652542eb22b82e93b6c2ca614452334b85211b8ceda1b85483178a57551dcde69e84fa70268fa51b0c6c293641a3068a64d519c7423f88e9693d5457288a4314facd4632953df454a17d4eece1698653b7182a5ad4eac9b269d5157108860d285ca1616580ea8744f433798f4129fc3ba29f50ff45590fd286ca1a8a0451f3b8a456147402b0378029333c75e333519b3b5a0f905fc6da05fa559419c07e2ce828e0764a5f3828a5d3accc5a3ac8c613cfc67a0be4eab19f82f93a7ce9e3aaa09a16ba0a53aac5a6167a0f53a7e0d682e85ba8214d13093a78d26fcc0226f4cef1d4a4fd32fc00615999592ecd47a34592f92d1d04e344441f8c2806210780f11c3c22e26a848900fc03e1c39565272cd2a31b8e1629e8ced221cc0a5204703345a349117d0da0eb93dd09fd2ca2218cbd04ccf3e917405f27b844e3de8d160f2404f8e993aa4e68dfa2c38e1628e8ce229c845e2d1403f51594fa559813255393b600f8406571403f00f805e015804e09fa5d10f8c432122427f04c954e09f95b250d93b909fd51e0138e9e1658056515827e26895b22ec8d5e38881325618eaa08b89ca280865a7d79f6615987025429f7623f906643b83e1272d58608b89ca46795c656c8eaa3a79199272d5b25158eaa3a7919a015804e09f95863aa8e9e4198a1227295d12ecd4562ec95b204c95464fa95aa51989ea278951655594d654c90ee38a94ea844a1964d3a10e54488fe52e83e23658d5256254672ec813255195b24fa8bee56a53eb2ec95562ec93e9515d56656c813255393b63ec95c5514ce06131a1852ecd5b22ec8132553421708b82154dcce0a9674bb34dc8bb250dd0ee3de53733aa8e9e2ec919b454905a8e64e8f0d6a2792eccbb246a91b65744bb355b919a55c4a3328a8a323aa8e8e3139e6e3818bb22e149cb40a89ca7dd4c9b2c38c992ecc1f24034b8b14b860d1c3d1b256e413304c9372559408b022882e2e2470b2fe8b0e29ea3a62ec870e1bd870a82a542f27ea759505c9fa08383da9f142731d78271502d0b632e4f433d0a3dd4e5d4aa8ae533f2fe8c9904cd56656e813253093a6388a59a001933e53e8b7e23e9529326cdf631b8a3a349a3da4e593c62d0916632654031e58a1d4cfc1324cf94c14fad19e569533f4cf93bb57193b746795b94cfc3c27ab413304c933e4e9d59e46d95b94cfc3e622d933e56388c6537533f35792c6384c3ae00141330f993a64ed91b604c950253a90ee4cf83a253188b623194e504cd3b646d959e4e98d5e388816e4a1879e11083e600f805e015804e22d93ba04c959638490ee54888e20f853bb35394dd4edc3e653f93b622d94e235395914edc16e865940226583a656195a634e83f255f94e23538de629f95928e3834a06d952d0fccbfe0fc53a746794fe46783e64e988b65388dde56453a746791aa56948b728a803e017a58e22d9e914e4c43249bd26e889538b1e28a1d4dace2e113a41d0e0ce020e0533f3888d5e96e45ff17fa7954b1d0f64acce2e0f6a5b9490cd268ad4dbb3708dba346522f4238b2d40ed6aa63582226fb503740d8e6640e52072659b2947dc6aa1f6506b0bd820540cc72a3f84fdb3b08ab21b84fa717da7713e4cfa68ed4d570a29e150e6c39a00b8d553e2d3b28e941f74bf844e996915293a81f62614f5327e83da0f28dd23324f230eba1053b3c73a1f144930888491364e49247f8d928fc4e7f0d7a22539acd425154ddf26c85f135dc9fa97c4cef4f793c699a4cb7302a369328cc421a34c7311b921a9214bb737c9ec92e7cdfa07184324cf8d752ddcd3e0eea49115ec22615e4b5f874a31104bcd2628e8bfa29e812d2cbc432407405b00e805a9804afb8829e923bb8ada3e34a7f10c8a7e121c6261214a5b84b896911fcdee11f4a2748683ed25dd31649648cb4c9a109231d4aa8a648b742d83890f8c04e01783e296e481b4a595f911fcd26328433f43b830e90391850bec33e11f90ee0be8f7a25f42fb0cf881a11f82fa638996665e87825e288b665d9832267871f287871e84448b743ba34a25f487b1e7a251213c9c61bf481b0cf847e10188e225d47e788d84b91f8ce2a9538cb698147c302c8a651eec3ae57e4723043a29111fc47e65e471b0eba2111bfcdfe8e346773ba90be3a68f9118cc10e8ab46178f38a1d17ccdf26d945ef37e9a35173d21a89e45c779e921a8a6457f10c8ca515ec1124e995f90bed97a0be88f6261447f667919e668445747d8a1d0fccdde38d43671e2902a88e43533508a7a35e42fb0be999d0cfd99e65e82fb46c9999) (ReplayFast.packedGroup 6 0x8fda46276d411f00385021dc8f561b2400371387760289dae3b29d9a30a807216d903a4ab93ee4aa920a41a9c9a0008012720829e58480e30b79d05004cf5a3c78f1275d827276d40031dd9d9a71385b601c903a4aa920a41a9c9a0288c2a3408cf23148c462bf8eda01c9d9a16d903a4aa920a877800e197850231e9c821b2829e2a88126000969a73380120d681d5028dd9a30a807216d903a4aa920a4a6a21e3718dc2047906a7268bce76d86ea75d85e23cc80e2164858e22f88b29909da225a818e31480a2720829e583962e2669609028c07216d903a4a6a21e2f39db61ba9d761788f324aa920a41a9c9a03884f630a8c7e321818601880a241d9ccd063dd9a01c85b640e929a88786ea75d8f3217892aa482906a72691ca003850247386ca0639d052f3c5b601c903a4aa920a41a9c9a30a91ca003865e3c98bd23c69d76031812604a82820a783e67208bce73390763df8e3a2d9cb2a2d9851e7694f7f3208c7a3df8f822b69da61b890be76e507701c85b640e92aa47290762b69da61b8907a76e507716d99393c6c5e2333411f766811e03080c603f9c9a75d8f1617884ff3339db5047ca9a7668c2a01c85b640e92ae88892aa482929a887800e197811e0a0829e0a481127209c9a02b9da63b884fe76c879a76d8f262f4827275d8e3a2ca8e563fd85763e786ce416479b01c85b640e929e4ba929a887800e19786ea2869d76768875652044ff1b1800d047dd9a01c85b640e92aa482811e3c59db63c9879a473952e98c84fe23d912a7679dba20c95251e6cc2a00385021b283e631e8da633c8e4a0bd8bce5a695ee0d69ccd1bbc00e19785e209c84e27269da21bb87993c5c07216d903a4a792ea4a6a21e003865e1ba9d761788f321e886ce1bd8fe272646eb1baa6d530acda633c8e41309c2aa16d80723b28ab641a8f5a3d88c26049800230a8f123c68f163518b0e0ea91fe4eb8bbd1dddc4e1dd859a18185d276b9d763c7807240e92ae4fb8eca2f94f5731e8a9a2ac9da62d8a6552f9cc8231e8f5a3d580262ac911276e9da63c090bd1dddc4e1dd8be540ec00e197a0fa1468ede3b2882a76e8eaa76b4fcb1b3873a1ca9db69419d752f9c7ca003872e5888be61ab9c812f9cdc234194fe0a19da24619c9a1ce9db645c995d291cf2654b472f3718dc236f8d023418d0a16f85a276b9d7647aa5b21cb87267269db62fc89d776884ba45c90391ddcda633c95291dccc7a29145273258b3e662408b31e8c86219877101dd496741400f275908a1498d0633c82fa00380764689136181808a1f39db21a18fc9022c07600389d642285263418cf246891367a0860647787be0228b6e76d8526003807636f8d0276a8be61dd8ba272682eb0b69d05022cfb63c9a3825a0944241440772758c823708d0646182ea767883246085261cd908a33c87be1668606180913671394ea41d88664a69cce8979535003c5263708d063698cf23928e420c1800e460a19e461400f1498cf23698e423928306275800e4599db247794d640587ce76b86ce2ca8b6218085d27699c4e75d8ab201d400f1498cf23698e4239283060be89d654e9db21a19c8208189860038b2a21188667699d9e0229ccd54eccf23698e4239283064228d064779dae44d91166e38e2670b4fcb3f29c8154ace4a0c18e41259c86a25949d72759db93f2c2f27414eab3208c7a3f2467f1089d05149dd9a1499dba21a89663aa9db1149dd9a0be867a19f9c8276c852616685ba16785b676b9d7671384f63cc85e695093be54b88be1db4527149882a20e951e733452754a8ede149929a897898621188667679cce54dd53622b55332119d9d54bcc8231f8ee68fe552b31e808e01f9da689a9c812dbc30674141670248d0233c816605682ee2bc4a472a68ab22ad9da68ec9da9063cc7e32184f6038818601880a27338f322db9db23b58eda09c9da60638a463ba8c9676e506b03082920494b6f1b18b6e41a55231b282f902bcc7a02a814602b8a9a76a82aa000551f028a789545c2e674154ff0a1829e7269d061cc9d99104c41274153bf0248c7e32181869ad4e3b3169b9a76a441331e8c86104838d2f3cc7a321a6c12ccc2962cc93bd19ac66a19e8682199a09519ac66a7c586627c9466b19a867e7c34bc719e868275a4acf53f9b55259cef69d548132ce9ded1ccc81212782da1cc84ce1f2951625988e6284496712787322b38bce0b684d638e8d061338d6234589662508bc5545c49e0b6873220499725458a129cf8a01545c49e1cc82da13388e61f255133499961542d8ca46d98d9539dc26389d19e70848130b6849e133881212782da2b38e2613594e63588e4236a8dae54291822f88425542cd0e45f8be5540c43298f4bdb3898d022f68dd553fd3866f54813127873228482da239881153ada6668c91b269a4bc745e8bc639054e73708d0636982da12784ce1358d621cc918265c8e41283cc3213549672838a01258ce0681f45d7259896100ac5d6)) (q (ReplayFast.packedGroup 6 0x21804676b800e1409d9a00585ba02482e640e929a887807675d85de71440773c7a76901cc01276e80860119dae000800e140807201d9d0610880a276685ba40e92ae4fb801602493be05784f62a6808e75d40a30008422140800e01c80d60119dae197860205a81662a69c821f2873a1ca9db675d85a69184077000801276e80d60218c7a027a3ae2a680760119dae3b2800276685ba40e92ae02b93ee75da51a17784fd01cc2d20af801725986c9004c00200580120b39d05004c016003865e021804676b8eca20e852a4aa91ca000801201c9da61b88aaa76a83027414073000800e3718dbe31f8c8602780ae75d84f6037a5b68c0401300580120004017003865e021804676b8eca20e852a4a6a21e000801676980a275d80ae180807102bc04676b8f1e169800202792ae4fb929a887800e1408c7a766a76a72680ae29b8a9a02340af3a48efa4ef86c901cc04676b8f1e169807272680ce9da85762019d9901cc0020278071028c00202785de037867e056408f3b285a60284017003865e021804676b8eca20e852a4aa91ca4a9924e4a6a21e0008c8231e8c86325a1f21b8969a2a6808e16686021779d9a75d8f1e9da9c9a02b815e0249c82071836a005832a8b9865276740af00085de18080461409156741408f2ca8c7a02b9699011c002003865e31e860a7ad9da60238ee2011809673380aa76e8c965a6883a14a92aa472925287c86e22ca8a9a02bc16a05883e60db81c69139c8102ac86a3aa40970008096104407319fa5f9011c0020118c7a7ad9da6741850200380020229cce7208282023865e0c082fe0b39daa1b29c9a2cd896605d9dba076a1da87c40475458001004c2fe7414003000811e02a400304780ae76a9c4e0389c9a0a580c23408dbe2fa80127668046181800201c903a585961e4aa8c0698a411f02b9daa71380e2726829603080720478a9a04a9dbe40e412b0118cf234080ae0478af63bb800e0049d9a1eb8dbe0388bea1819c4e3708c8231e8d061689d763cc948290e858e461802e417a21a4008fd5047c00e0049d9a1eb80ae76a9c4e0389c9a0a580c23408dbe2fa804601c865e3708d060479da62ab9d661689d7652085da4618ee64179db22cc9db5047c0460049d9a1818f9644a9dba3b780e27269c4e01c8c7a3bb8146176968202c9d763c99cce1689db620e907d038c01276682ea71380460049d9a47a9d76168807240e929a8878fca22e40af0049d9a0118606713807202b82e247a9d76168903a4a6a21e3f287c902bdc4e72680c2011801276686060008072003865e3718dbe3408d0a02b87ca02a9d0640e92aa48280e2769811e2a68c663188bf21cd84ba283411f01c8dc636f8d02342812a14783e62ca84da31784ba1cd8bf1038cdbe3408ada3bb82c63188f262fc40af0048b6e76640ab71380127668046181872e1f240470049d9a713807276b8eca16f903a4aa92ae48293ee02a80461dc8112720806a7268be63c38f1e0389d75011ddae713807216f903a4ab93ee3b2804676a80ae063404702a9c4e01c85be40e92ae4fb8eca0049d9a00382a20a59c8272686b676ca78201140e3174903102bddae02a8282713807216f903a4aa920a00080ae72680c204a9d060f984dd02bc0127669dae02a8282713807216f903a4ab93ee4aa920a4a6a21e3b280023f2a45209c9c8253f9da21f285d275d80c63c7a2e604a8f5e222888e0f9911254c890902adc4e01c85be40e92ae4fb92aa482a1de3b280127668002003865e02a9daa02b9db6038812603080c67269d761748f3a40c40e37138a9a1dc9c820388b2a076817672682e290b40e32a68b6e31940af71380723b285be40e92ae4fb8f122f940ab2ad812603080c6726804775d85d240c8f0e3d640137138072003865e16d903a4a692ae4a7a21e4fb92ea0049daa0aa804676d86ea1e89d761b386f2768948276b8eca2ada519011dc4e0049daa0aa807216d903a4a792ea4ab93ee4aa93c2482800e1979c3631a804676b8ab63098f6246e87a9011dc4e0049daa0aa807216d903a4aa920a31e8f26011952e13d803a75d80c60498a9a2ab81467694047713801276a807216d903a4aa920a472877a000800e1408c7a3408cf276c86ca0119da63bb80aa02b8a6e2ae83e607c84de7414013713807216d903a4a792ea1de800e14080120479dae0618f260389c9a0a4877675d84f61bb952e1b24777003865e0b2c6e61e840e300481862a680022f480e23184187713877a004811e76b9db63c582921dd9c99004dc4e01c85b640e92aa482877a003850241a9c9a0049c821b2829e04980c675d81868fd8775004dc4e16d807240e92aa482906a72680020b2801209ca4521ddddae713879a76d4273003865e2d9401316d807240e92aa482906a72692ae4fb8eca00440a33c78f59000dc4e01c85021dd9d9a16d903a4aa92ae48293ee30a80a276b8eca047906a0009c9a183818609c818f9469db5061c00e197850272086ca) (ReplayFast.packedGroup 6 0x31e860a7ad8a467298c9654340ab28080aa1279cb270e802672b860a5418a4502acda633c8e4a04888f667b409775f9c960259cfd024c32a01f866616e859e7629d7e72580aa1d89d963b7852a4a6a25e9f4888a02440e301f866620a8c7a038859a16e85b61679d8a71280aa7ad9d96760906e3b78c9614a929a4a9a1ee1a6817e4289d8e444a4d1038c28a1b6866620a854622840cb0ca807201f8066247866605e882a13d80e2778886a7798ede14a929a4a7a1ee89792ea9f4888a03286da05f862a7778a460469dd9038c32a01c807e019866620a8dbe038875a04a88a204792aa482a1de1d6866605e84ea31e88be138808617780d670e802e02f829e47981260768a222a68b2a2999ca504ac59a138411f1b682123ce807e199817a13a88a24a6a1ee897862a3e78e7639c91c61fc905a02f888a2a340e30ca807e246866605e84ea20a88be21a9e0e3b7852a4a6929e87b92ea74d80e272d86da18a8e7647180be25c9dfe046c5ba0a2866618787a1038c75625740d73ce875a16540cb728847677840932579cfd01cc86201c8066247892a24b891a199817a20a9cc6755886a22f9d7241b809228180ca1b786da75b847672440cb5209d6245b88be0289d6e95388f64459a15028cfae0038f124b7934a40b409375588be0ca807a70c8562199817a31a86ce1d6875675b9c923eb800e0a292d24b692de4c0a1de48a934a1fc924a1188092282847a08c823a02f80ca2e989724df9d624cc8f129d8902d024cdc29914073019891e246866605e8dc234188627519cc675586d221a832a75c80920289d6e00392da48a9cf201c80af4608a09028d06e0ca807a1b4891e7559c3224a892e246866605e882a31a80a24b492da4c0a1de48a87f22269cf201c8a021d89c920a280ce08d924a0768232118a63a8f7407311e849e01c9c91028c07a1b4866605e84ea956a3b675a8e7639980a24ad943202b9d622918ee63c9951a1d89c92033a76a471859a16a93663e39c422a68ae61b89d5902bc5ae00940a301e817a13a93f20339cf272480971d8895d024c6d2199817a20a888a23688e29f491e24af92d6956800e8ed9d6a75b8e669348572022c5ae75840730a280ce08c4067199817a02280662189d4673186d221a862275c92d24c088ad019c66605e882a140807e01c832a019408b218866605e882a019807a0ca807202292d221a930222b9d71022c6224ca86ce72480860039d6d021cf3a9b88fe101cc1fe3fb862d019c66605e882a731886a01f9cea3b7852a4a6a1ee019800e739406f1af82f9019e1ee897862e188932a39c86d21fb87f6222832a7238476732404748481d9003c6de94740030009d4a011800e21885fd003c0027528046026800e7668dbe3208c7a3218da676b8066769806e7208fa676e808a21885f67338efe3259db22e48b3e64f9a4e16b883675d9d9e22c881d01bc00275288620009d4a01185f686d40670009d4a3c280661aea271019cc7a0009d4a87d80462b7a39236f8da62e386be218a201011c00e76680027528dbe3208c7a3699c4e21880660f9807276b806e17080461af9c8276c829e0219da68e4a1f658e8b8e23f8c4a90696a2593969a4259db9021cb3e48340730009d4a2189c4e0039d9a36f8c7a3698ef202a85fa0059dba86d944e58ea60e00b9c821af9da62e49cce76c8b3e325993e69385aa20d9d7676788b225c40670009d4a2189c4e0039d9a36f8c7a36980723bc80aa17e801676ea1b6513963a9838066720865e1af9da62e49cce0a79db22cf8c964f2a1f2693937a0d5921e07840730009d4a2189c4e0039d9a76b85c20119c820a7806e19786be76c8ebe01c9da62aca7222cf91ca512943a3958f5901cc0027528dbe31e8c86369a39287d80b62e383963129cce576964e0d7969901bddae011800275288627138d0233ca2027698afe2ac8072259a5e676e806e73340737699c820039d9a36f8da676c8b921a0997d01bdc4e0009d4a218a2027698ab20039d9a1708c7a3258fda64d99824d985ca8879b3675d877e4ff40470039d9a71385c20009d4a21880a61ae877286d951e157887e88085ca7338eba76e9da675d8fda3c7a7163d6402b0b3a5f9005c5fa156401331e8c869bc400f0009d4a1aa8002752800e1f6800217a9d49003c0027529dba00385ea000886e752400f0009d4a0039dae3bc8905003dcce0009d4a17aa1c27698c960039c4e01b8c7a3408d0a33c8f4a2ac8afe66080120f9842a0059c8202986c21539db220a884a0c89d9d005cc7a6608dbe36981aa0059b962e183061f3401707497ed004cd0233c800e3d28afe7139da62ac8dbe31e8da60469d060bc83067209daa2e18b366e5400f0009d4a51b80021aa9d49000c0020259ccd000dd0601c9c9a021804676b800200386020bf801275d85a63c780ce40e929a887880615d401300082fe1808dbe340802a76d8bf27268dc63708d0634287ca1c9a5b2275400f000842201c9c9a0049dba))) (q (q (ReplayFast.packedGroup 6 0x1668dc63708d06342888a94f85921cf8e824649d5612e80c622b930a4c391ca4f085320279d5a038c6e23258f4e428409f31e809e29ba6f62a68ade2ca834275740c7224889631a8c7a26d892224989ba63098b23238c922e98baa4f8408f21880ca037809201e859a01d800e00084fa20a8dc63208c7e342808e95085921b387421cf888a12e80c63ad8eba0389d6e7249d5605d828a211886a2379d5275c832a9f4930a4c3a25e48a934a4b987a673c84ce0c09d5e2e8823a26c9035038c82a16e852a4a6884621aa25e772a56278040c721880ca166808e950800e000864618f897d023c862032809201e859a01d800e0008dc231e8d06038808e75b886a75c80c616088be238919275586f25e097965e997925e7896e266908e67440c73718dc23418d0a529a53e72486ce1cf828a492919275584ba87780c64bd863653387a5023c07a166882a16e884621a9dca0239e020ca929a4aaa25e877a7d2492888a5299cad038c862032809201e859a01d800e000882a3718dc23418d0a03885ba74a884621a8422772808e780832a41b929a4a98ede897869a22ba7d2246888a529a53e244873e444919277684ba42894ce26e835a5c340e33a580ca1669d6e73c8422038858222f9d561bc811a065946625b8659046dd563418dc24649d6e3718dbe3408d0a2fc9c9212e84ce0c09d5e6598ba225b8d8660e40e31088dc63428da6529a53e244873e12e84ce13483028c540cb03285ba16d9c65032dc421709d61031d7865e389ce5d540bf75585b6716409320a800e000886216684fa3208c7e31e8086731867a16e85b67379c3e06c8f327ad9c8e73681760a28ee214a92aa87781da02480af3f0a22901dc00e000886201d9cc602b859a16785b67329c3e3ce874695040af0038002218808601d9cc619e80c6723882a146929e4ba80ca73280ae25b80bd031c00e031800101dc00e0008076031e4ea25b8ced022c59e02240772188086003800231e807619780c613980e2724884675481760a280ce1a8832a75a811a16a85ae7109d627ad9d5a2888b3e527411b1b9828a05da22e03384e688791c639ba769038c65e20a859e146929a4a992ae4a7a25e1a6a2224ba80ca1a8896e211886a72c9c9e72e8ed60ca906e9f4888e728874e418803245990a63ff909e3258b2a2ce91167299caa89f9cad032c28a0b240c701d865e218808600380021a8896e3f3884621a80be7519d9675e9c9676381760a29a224a692aa4a79222897a1de48292ea22b81da4198b2a2cf9d8676080c600c809e1969c4a1b3874e16d80c28a19d7e2658231031cc7a89f8a667628a9a2b785ba41a9c4902fcf3a1d19062010a5121634077218800e000807602b8f3e75140af3ce874690a8b96010a69101dc862021800e00084fa06a8dbe31e8da601d859e16a85ae7589c4221a8a467ad9d722f180ae75a40773f384fa01d81aa36f8c8231f8c7a369886a3cf9d727588f262918eb62f19d6a3bb80af2e48526756407720a884621a80767249c9e72e867a146832a4a6a25e65e88ae9f4891a263a4be1d39ca101dc06a3c7a76a4ad929e878948a7549d720ca88ae01d891a755874e92f40ab17284e101dc88e16b8076879a7d1025c6960be40937388b3e736408f9a7852a3b79e01021c07e01e9cc5003c846003406b3b28ec275c402b2cd8811003c00e00a9cd201e866605e81aa2189d5201c92aa4aba1de4fb806a49281de0759c9e2ca82820a9829e7719c562f48092316a3f62a68aee75e808e772406b199807a05e80724aaa1de31e8d0233c806a0219dc60a981da2ca8b3a773a6f6995803a0278a462c0408701a866621881aa02180923bea07d024c6121de9521021c666184877a06a8b62548406b1998862754807a20a9dc23b8852a4a692aa472920a01a886a775406b2889d1601e8c7a325a1f20718b365a69dc60c082de7159c9e16d832e0d38069003c08600a807a211866605e9dd200392d286f807320a886221a9d5201c9dd5021c02a199817a20a9cd2739800e21288524b49cc673aa1be75340733b78529019c75e021402b199817a20a8066246891e01c807e00a9cd621a9cea3b7852a4a692ae887a1ee48893ee0039ce60249cca16786d23e68f928ed9c8e399876215c857622280c602a409305e84e21d68f3a22f85de02185962809c3e72380be11e829e1b6823100ac07201f866605e84ea20a832a00a800e4b492da86f9302146852a16e859e3978e623b787f2479888a02f886a7808972765402b0ca8072019891e246866620a8dc234180ca00a9de2764886a1679e0e2288f9a4a69cb6897a7d22229d3612780ad00ac91e24680e220a8092199882a228929a87ba21e21a802a7659de674f9cba1b4a3b612787623998a02222857100ac07e199817a20a88a24ab93ee4a6a25e87b832a13aa7d222280961b48f928ed8e7639991c6031811a7289d1e7779c5a1088026776860a291803a00a411b02a876272c9c3a046802672b411b) (ReplayFast.packedGroup 6 0x51e454f4548529151c9fa14cc8e20e7452b1138e2e27ba34a0bca141068c1a2175427f87e827d149c956147c1a2375451b35884c20f084290aec11287382b906ece06791419b0398d023758bda066417306e81725ac451736a8db2069450337a951113fce1698b44ef13b85ae16a9e2513bde1a1709f1d13ac4ea7d885c278b44eb16b85aa78e44e77879f1a16c9f2d138c2fa002c00a13984e280d44e7002a01d138c6627f6434319a8341067c19e12a43430d084e21a191bd138df1219c9f21136c4428b0a38911dc09a15344631de82aa0a49edd0cdd77a5b5991e656a56e65141b306c83368dc441341291028ef43fb0e98d3a3d043e74588cce12d43970e599590e7d0ee0e6c12a461439765391b664b436f70783990dacdfa1a9435f0d6925e52c434f45489690d0c66a828a0e619b9f310cbc1c649e93a28cba2510c8d43e619898e61d42ff1e596a10bccd062f742eb3418fc64f342e77a4a16e24342cb858940d0b1d13623da7550afcd662bd41fb07e99e90a2c03e416a466414427342e92cd095cc42095423b5cc8a9e3488d2e5ce42377a4a6822948c5908cd14a45391c291b41ff352a481078d26a33689d1075c35618c40bf5ca80bd06ec3620d596fd06cc0328c8419714288d5063d1ae6df41870d581120fe4177354817505fca86109417705a90ae44d41730d797d905aceee3ba92c9059c43e37e93ba49a9e9d058d3ba49a415f23f9911056c50a285412b4548979049e2ba0e78715048d96a10a411f46d91b2703411b42b890d038d1b25da40df0f084c212b40cb46d9a81031e2d213340c326589a26a340bf58e8f06430408b0d593e9021e74e40540779018cd63c840734cd934d01ac3da12e402b279a39d009c99e2699a1d003c06a003800201c806a01d808a20a802a218808614692ae88893ee03080c60098ed63708d064608da633c88f621a91a20328e423e880be78391663ff40273708d064608025033db8a6e191966e0402723d886a0328e663e89dfe0099e0d032ced63fc9ea66e0919e70940c7030882a00a8862021806a022851a4ab93ee01d9e060be896e0319dfa3c4802621a9e09031c06a20a802a2188086022851a4a792ea01d9e062869dde03187a20a7860a71b40c73708d0646086ce2368a05030c07600a8dc2341918202b40bf31e8b2a2cf9df23bb870502bd92e656919e657408b01d8dc2341918221a88620229d6a00a9d72459995a6e19c2a23d809f4698e25023d19e605408b022806b218800e000865e2f1808e00380022188bc63f0807619e9d6e731865e00a84fa3208c7e3408d0601a809e3ad8f4651980ae72486f663d409f19e8862003800201d802a1978bc601a809e7569cc631e8ef675c8c9665140af0279d5a75b8fc213e8dc23208c7e31e8d061cf919275580ae3ad8ef675c8c9645c994902bcfc23a0900d027cfc275b84fa3718dc236f8c8231f8d023418d0a3be8eb63d194662fc9c921bd809e160873e4649d5612e80ae2e89d5e2d8901902bd91665089ce609409f5199c9231e93fa63ba6f62e88b62757406b19e8862758800e0008bc63f09cc6197808600a807620a809e75488da21a9d7201aa6be0ca84ee1979d5a32580be4c288ae24680ae19340bf472925206e8a4902bdd5a2889d6e97f81720659c9202b9d4694580ce4b040af7568c7a7588dc63708d023418d0a33c85de1cf9c422bf919275584ba2ac94ce9bf989d027cc82321894a2368825024dce27828c9677b402b00a8092022c00e00080731a882f900ac09200a85aa167807631e8862731808a75b9c4275a9eb67568ed22cf8072511a1ca87c886a75c409302488622f14093197802a0038002218808a023cee6893402b218802a732807a01d9d92166800e000882a31e9d4619e85ba16d9d8a7129eb67608ee214a92ae88880727638fc20238b2a420408f20a9d46732807a3b8852a4aa91ca31e8a4287c8a9a765912a19d40733e88b3e3fd402b1668076003800220a8c7a024807a218808e06c8f3202b8bc601c85b602785e67ad888a02f93f600a92aa72d9df287781760a28b3e07640bf20a9dee211886a3b89dce8b79e0900acc7a7ad882a3b593f63e892ae8888ff62cf802a77a88de2bba2ca749409f20a9c7271b886a3b593f63e89c764aba2224598ff101ccf3202b8bc616681b201e882a31e9d6e724828a1bd809e51292aa4bd930a75a8fa21e980c27569eb6211886a01c9d720ca88ae9f4891a263888a02f873e23340c30308ed23fd40af13e8c8231f80ad027c28a05d807a13e8c8231fa1de472809e75680c287c81da75c8bc63bd8fc23ad40c32ca8b3e75a8fc21a88515027d22a87786f60a2817613e8c8231f8c7a7ad8eee7108eb60308fc208d8bc62e881da7578b2a1c1408f21880921668076003800220a80ca023865e19e8bc61e3946675b9d62724884621a9d5275c806a0ca906e031a7d24c2930e47293c214c80e27568efa02740c741b8d0236f8bf27249c3275b80de)) (q (ReplayFast.packedGroup 6 0x18e948221988468bca5b609194d118ed1862c18cfa34382f62bd45e33c9a1760f2897d107c466193835a5bd43cb27b844e211834d04ec03e3c989fe410824e0a2a11e3bc8eee017841e1d1850625f863a04e886602e80628c280f20f28d0e523441f178876508fc23e85a841d1c4c432175419f4188cee06742570d09521057d18637484ad032cd2e032a246407843e6a340cb0d6901e148843e4f691fa89e80c9013c04e095872e1d788fa1e887a643b812a46090220e7898a844a5924a399aa4b8821e1c4815d1e9c43243b812a460853241380069649a5617b85d6694a13e69247a343b88fa04a9182408839e262875e32285d235b984e0d887a260f878a287934e4d483fe1e7846607198a6100a13e62b865262847a30e7898a50d853261c936e04998d11e6d0221c9904e560957a391a13e55d475f32285d243b88fa04a9182408872e1d7a4e21328ca2912879a844a5924a39a526958f8a692479b61398a662b98a21d6c36233846ef3a686ed1acc6b20be4727413803e47045d335b90ee38a83c22dc84c20378ad6640a7be30e8da636c8d1a12a8ad223e836e146425701385d21d682561c9475f580a59259347271c988fa1dc87763ec875d1e3c7961e288fe63d475f07e91b61a0878a1d79a691ddc8fa1c1477346d96a51a1c98e1a1475b174804e5a788fa697875a6818772631843239e987d1dcc75a5389a0623e9a5e3ec9b161d7c43e26486e51d6c8fa69787066318757964872d1d0c12a083473f264a2951c1c9fe0e745d301385d209587061c9c6ea1c9872f23b80051c9d1b69649a691c1cb7a25e468726799c9174c04e0959a5e0d887066c58df27048d6a42698c6174868600147072de98c623e9a5e1bde5921a5c40600146871f5a1024c793123368cd6232467736c84a9115d2a2890a10d095c8fa013415b23f9951013c2561a18696576804e86396da05684ce5b1a1868be843208789aa3818bf698f81c65c7415b1a5804e86395da3ec85465bc800610f898e1b996e21bd84565c78e06861849e1268159115c5460018fb25bc898e10f8df219d415b86380065bc898e1bd96da5768d5e43b8e2a100a13e5c9971608984564089182370815a23d96da1f296d61599f59115c22626384551bdc0065b68d5e23d87ca5b587e27b3404f1a595da50d85325bc800610f898e01384ce5b1a1868b88e064a1887a5c7404f14c800650d96f2263843e53094be35790ee37c89fe2d1839e463918608c902236b8dca23d90b27a08e425b5864a2fd87963da8eee744a35601344571158bb91a5c6960d68d2e3ec86f615180060eba27a231941e67296664d5899e9c98a1d1bdcfb20d68d2e35790ee27f85322d1918e461803e412904236b8dca39080060eba27a89288c6496908a552879e192828a1198eee3da8ee606a8b9231646e359a85c659746871a186e11b9e296308468709587261c184061a18d4e17c89aa672468709586f61b986851c1c6f61b987062fb898a46d872b17c98d11bdc6e61bd86e62fb898a17c98c51c9c6e650d85321c1c00636583ae23198711bdd8c63539b151b9c4de43ba34a47680060eb88c61a09b15095c2561b98fb235784c687aa7be1b78e52446a1862fd89fa36ba39a40886f65bc804f5c997165d1971e450804d1c0e39a19288f621da49a3e346f78618dae8e6902234b835a1bda29a49c941e89e80051bddb0a6bf8ce26c046e709586e61a886e65cd46ef3a990591b9d0ee8d286ee1b986f30eb88c61a046ef0d68d2e43ba34a6c5a29a49c941e89e86e71518005095c2561b98d5e1b786ee6298d5e1b7971e3538d9617c8c1e69e46ef35786de14c84066298d5e1b7971e35385f226a99c11b9c6e61bac68663146e719e86e31a897351b7cc4e7a546bf8a592a11ade2967a742571a596c61a586a25cd8d5e43b84321ad82561b396f25d18d6a45096e21af97263108e4236b91861b0c8e228046bf1c384ff13f9285095c6961ad843238786a25cd8df231b96da14c96f25d18006450a1124a184fe48097262c2904e09546b750d84065b68006844a59286596e24d3a10e23d96d51a8d1b65d1469734b867a1a586a261c98d210fa2b6238984d1a8d8721a6c5c6001453327d85311a5c67a0d68d2e50d840660f98d200193d689e984e507935684388f660a468746d98d11a0d1b66c9467f4138256372a39919ec43237c8d2e0d6926d037c9fe6408db203746770719d1119cce16351a31e3028a7a49583fe363845d19bd1b262f466b189a111199e31e2639295198d1b2702465b2ff83f9194c2262ee464f10f847104cc9ee04c40c7031a365191c26691ea14918fc4c666b463384f9ba1188db6e6ff91b2700461f47689fa0f691063118e3e0838d7637487e636e460323f994517ac3ba1d245e730e8e51177cc5a39045db43b9e823ee45d70888a7a302a3d5174c4be47645cb10fa69516ce1ee518459f10191a1164c3a626aa3dd163c8621834583070846515ddc0246d9b6d15cc702) (ReplayFast.packedGroup 6 0x1396a1028c052028804e6f240a301383220028d6245b8df231ba13e7a584025a89b226339baa2fd9e9a6f9843e4508e1e84483ba3498e464a0923692484da48090221e790d6060918e11c8a021b38616028829e8da406701396a2708800a0f084c26408db212a82122b58bf6037804e06b81c66c8a43e019a1fd06bd9023819bc9067c052002804e93884ca328a7b61a3a44a36c8bf605798ce6c89c226f29be63269ba9057c4ca0f084aa0b581572198519051c052001800a032804e633804e00280ca0518df2358814e454843284483ba4a1a1961e7934e11c81566f281c6591a10e23c9625055e13e10096a26ea9be634985d6435a491053c9ea5a898ce85084320ee89a2408904e6f985ee3919bca84f9ba9051c00a032804e37ca4e21328ca21a3a44a2fd98ce7089bca6f99baa38784328448b0e28e928629c939a4578b41019c00a013806504ed00694040cb130a2b1024c8621b24053014804e708406723c80661e2879663e406759187825894053013811d002c04e5d0800a0138c8a01480661d0809249a927286589da148813a032909104ec052002812a332413339f921a30840671018009014c066002804e101805263340cb353859267340930d68df28a6846e10c9875019c00a0f689fa441820e35d8dd212e806695a406b0bf9955010c4c6476403327e896e07d400b013890a013974200280060138d96633400b013800a00185c66c8400b0d68d2e002804e15c84c600c80065a89a1689e878a267929500cc63a07b91521d48031002c042002804e16797421ba80533539b21010c00a01380065d08d96542400b014804e0028d760f689fa441804233388d62118915017c4de476405300289fa44188da0e64043505800b01380920108406013890a27b844e454804e002805e0f58912163806a0148bb20b381ad01ac00a27b844e454804e01783d6244858e0f2942604c814e01aa176440a34501ac2528caa45e0c095b291f403321185e1002c00a04a804e0838909002c04e002803235d80922ec81ae0b684dd00cc032002804e010809227e83da1818f961f281e6094a47a4bc404315c84de0b6863900cc0ca27f800a1ec84de00c89fe00287b2137873a01a400b0028042137804e244910627e83da0f9a569002c5fa01084de0028bb20138d766c8804e1a69741014c4de00cd18e34584ae3749189002c04213791da010805204c803233b84de002804e3b9886a21190fa55a80065d0a3ea0eb88c6554405733e8cfe057403301084de07c8042014903e3c9804e00c8ee698ca14e402403304c904e137804e00284fa418819e00c80560e8a47e2fd97422319a3e6c6400b013800a04e41331378571014cf2601084de013813243a8572014905a3ed800a2368139014c9fe410804e3c980523b995ae0a2405301084de27f844604c826209690420138f2643a8572322823a37c80521b281aa0bc95ae0a28e8a00f8f260a28f7207a9b9a05541333c98042137804e051905a85d8fb6002813204e81f327e83da12d413b322823a04e82f9051c04213789fe01ac4b212d8dd28f9405319584e1010c04e0108f9605182524bc8dce01489fa01a40530108051051c042013814609381e635d8911079cf26926996d051c04e010814650b891106bc1e64be41571e7940638d9c0d051cf26013804265b8e8641680cb3d480530138911010c04e56b80520108252032405300f80520518ee6010804e38a8c8a05581ae341910258c9306400918a38384a23ef41af3b98e2a46391823ee849e1298dc24c187b66fe415707b897d014c052051824e010804e32281ae07ba79e3f48e863a5914e3e19182462815633e8d163418d0e12784a245ea68638341ef27ba14106be79a344414701080cb50b863a013809300197420eb8209014c5fa00f8042014824e091809226289ee12984a203286ca96d88665814093463a1424628d1637484ae25f82c21b240530108d760138c8a08e863a014809226280ca04ec6ca06a841d032c04e0be834206a82f21e7935206b99ed024d18e4628d169f1405327f876d010c04e56b813a0948f26013804298c8ee6853a07d010c04e3c9813a09481f240f904e38a8c8a07b863a3f4906214192f200c805235ca116051838e01089fa45f860a98583121268bca3468092001974203286f24599c19010c05600c8042094804e51683a20f680065d0820b1bc88c66c641f314e852e14d85563e18c3e853a5ce082831107bc13a094804e322823a18e872e1b281ee06a81f2383825e27e841f0bc927250780063a397410bccdf2107425f09482f23728dd24bc84b212e96d20bd825d0bcc25238a91863458d0e0bc84b637382f62fa472f04e825225f863b8d281e727b8d168ca413b3c9813a13d84fa3ab905a27f824e1d9413b3c9813a3b98fb60a289fe416413b3c9813a416a17645381e6215852e25f85e327b844e25a41e70138f2604e905a3a18f86055914e85d803e32285e21b281ee07981f28c2a21a)))) (q (q (q (ReplayFast.packedGroup 6 0x10e84360ff879e4e3a31a1198abe2b0821a06f8ec60ab41cf39a9bb1040cd428828bf60d58e029d4a27a35e843a10d925a49890d643990de1e7938e05d84660b981ce4228ae23f98fde2cfa2ea0408abd097ce028d689e622d8c7a1138fb23578e2e24381fe0ce833225a86460ba915a85c93ce3cb8a861428f45056cfb25aa40773ec9c0501cc44e38b825d017c3aa0f5804e08f807201d815a017407701d8de61dc868246d843e263a6ae28786be4d79d120d292ba0718d320e885126eb40771dd805f01d805e13783e61a083ee46d838e1a843ef35491b607e88f69ab87e21f28cbe7fa43e713790ee27f8b461dc8682263897a42d946a8168c1a3039b9e32e9bb901cc23e01c8076056c8fa04a820e0014077017800501cc07623e877608280726c79a0e698898e1f58a1e4d393262278566056407323e9b16450898e6978a1e01c949901dc3e608f83ee53883f26c7973e10f898e0eb8a1e4d393524d593261e7941e894807657e9bc6698940a6e943f337f9b161a1843e4509d1228781c64d393526f093361e7949a4a8832669743ef43b8b4600f89fe461959a36b817608c43e708f969d0f5c00a0bf425f43d825d0eacfb201342eb0ba910e3cd8d1908fc23e0f5800a700919e0ea43d713194910e6d0f63548c7a0e643cf4d3935238c879e36091750eac23e13194920ea43cb31ea6c63ef43ab002823e70184c687a8fb2446a7be27f897a8618dae21a87010e6c8d623a801d08fc23e013407726380750c0cc12508423f0c0800a43ba34a0bf897a0e88d5243ba34a51d90b623e88f62389136001839a1f8823e1a891b61a081fa34e86866568cbe84384561e0934e4d7834a4c992ba4b38cc622783f236b8eee0089bea46188763e3849a977423f31ea34a51d8e2e6c5a62610f898e7448a1e06a93521e792a20d292ce3318daa36b8a2a29a8eee46088763e392f285e8a56416a1760f38eae08f43a36f091b66f3439b35490ee42d89fe4618dae152437b26486b50c0c00a514804e43ba34a0c0837a25e438f78d9a690dec86606d430351482ff15d9bf50bcc4f613e8765009ca360bf400b0028026389400b009800a709424709184ca0f0844a87a803e0bc42ff2c28b810bcd96a018837a14642cf349a7490a2c1c60a242cb0b29a9226499bd0b2c99e26399d50a7cc16045a4d50a2c2ca119427b4d59401060c1826b7425f4bf819b0668d19082c8fe98941f3267929679e40fb2698a1d014c35a79e921a07c402700980fa5a980526c9820a0799745094c79608ec8fe656420b8a692725079e7a00188ea1c8995903ec05207980f906bc79623f995d03ec00a01480fa467843e5d28d2e8a6a2b649c9a6e5079e7a238800503ed19e6ca40671cfa299014c052009800a03e806670a96a623e9a6a06ba6ae68689ae08298d210c8e7a186420b0d88a1e4d499021e78e0611981c66f341af09d8756634413330c90d1019c00a009805203e919e04188fa69b80661d598d5019d09a0d895be37c827615ba2aa687898a001878a28786e64d48436019879e4c58f662b8856a119884211f8caa3b59455041d19e5aa40fb0148d5e009800a06b80fa5d196a60d688e269a813263492fe08488ea656810e1e583ea49692621e7923e11982b60718bf67a59bcd03ed19e37c974a5aa95c256f835a34b88e269b909a8d8a2b64f689da9eb8d9e4c8927e03e94a2043810621084664aa916a070919906bc02600281ae70a974600196a60d689a64389e7a0eb8d96495925a50798d24c98e321e793569d881f21588d8228791761dea6ae40889e697641f316082f906bc0260028006467974a5aa93d606b9a6d07ad38a68741af5d2835a79e925a1e78466070896e66840fb47e927e11b846610e843606f91e60ea80fa0fb402700981ae079c8fa25e41af06b919e5d1805206b919e35781e63538faa1b798d26f3a1ea2c39be9079c02606b919e6c941af0148d5e009800a37c86de6ca974a6f48d4e34b98d6327a7be28e9bb1019d34e4d493263d98b59009c02623b806601480262e6800a06b81e63779745079c0520098b9a01998d106bd74e63781322389a7104cc43234b8131019c02623b919e01480262e6800a37c974a635835a34b9391009c0523578e220028c6e00986de00180661328ca29eda44a3699c2a6fa9bae3498a7a06b98d218f88fe417a6066868cbe9e441af4388e1a064819f0ee8279019c0669ef97466f3819e6eb41836f6974e0679bb5019c066269872a5d140675d38d966374027014800a4678006060806600180266878d5e1b79bd237ca1ea131a7be6fba2fa6ec8b0e2fd819e5d2a30623f88fa084995e69ba31a15983624268bad067c3ae859418318f8067635a5923659a6e23e9749014c00a013dc6a46d919e705400b019897a060800a01480ca1bd804e6334183019804e53a406700288de01941472158341047c11e70840a310ca112189a695019c0060139c220148146067806602881820138b9e6334183) (ReplayFast.packedGroup 6 0x357802a00281ce01781ea003823e07e80935cb8356696405f0569c01003c86a00188f6192805e07a8d5e08f81fa0d290ee10ca1124a1a1961e7934e11c8a1e06a877a0039b120978a020998dae38191826ef874e082a6a602482f9099e112865934e287877a08f84324a1879e11c81aa0318e4a13386de6efa6a60be826644e914e13690821848091099d18221d874e4748f8e3bc86c9097d0ee3578e22446830e46184ce3c98dae44e914e9888e421368c420b7861297a405f35781ea50d805e001423f3768dfa3928e428a99bbd017c4328449286865879e4d38a1e017969a1b79bbe9a9823b25b82f9082d0ee3579e8225841fb1a9869e5ba41eb26289962688bee69f41cf00a800a62d4023013802207381d71018979073c8e2008c02a00881ce1ba81d6013843204a800646d87728e689a2408848e6fa8542413a6ad075c04e073802a008800a0bf86ea001969e2e783a270489a204aa39a10c8dfe1a9959a567834a150a7326a294e1073c02200281ce0bf81d637987720018b9e1a983260e841d700189a2844969e23da196997a28d073c02a1ba41bf37f86a5030cd5244d40772fea319008c04e00a8076030802223b86ea10c91b600181fa99f85421e08239008c02250d8979049d8d646798d1041c37e29740c301d802200a804e0e79a5e23b9c1201390ee26286ea10c80062df85426c58f7a0824077013802a00880c21ba8de646d86a20e7807669a40c370498c637f97360e79a5e01dc98a8e3402323e804e00a80760f588e21ba802243b84d237990b635491b61a086a20019136030816e1a983fa4a1a1960d28bf61e7934e4bb8cc61938a1e29a81aa9ae402310c90ee13490b635488e246d86a2001913623d9436686a67e6568d3a8448cbe1e0928a329932e0d2802222740770f590b600a804e1ba88e200188f6268a1124a1879e4ce807650d9b167048d5243b91368ae8716566834a1f492ce33190fa36b8eee1c9a39901de112865934e268a62628740732a082bd017c78a680402b017800a00a84c25249c02174815900ac00a08f805e00a80720418076238897901dc0765a99c2a6c9974604980062299a69049c43e42d890e0d282ae6f38dfa8ab88f6043995901dc8b601d81cd041c05e01c800a08f81be075802a041812646781d637f81ea2389a1e5d29a6e1e2837907ac1d66ca412746782ca6ca974a04990b6243834a8ae879e4d481e9075c8b6073410722d8106073ce0231e8e2e43ba186073812a0e79182125849a3f1a4de37541cf38090ee05da18631e8d5e38b90b623d864a2be8ea23cb849a0cf41bf0178072002823e06f807600a81ce23a88e2097919e37f9b2a10f9a6e075995d073c076073825f4679749073c07600a919e0739b2a049da6e00183561f5898e04941cf37f90b6243834a6ca843e8ae926a49c879e4c9941e4d480060eb898e89ea2ae28795fa85780f6043877a1e49bb2158995e0be8f822e241bf017807608f810501dc9fe0e7830e42d88f64128afa19240730029c0200281be002823e017802a01c81ce01d9699073c00a1c1815901cc00a01c81bf151815b4679c0501cc072002823e5a6805e00a807737f972e0019b1268083ae1a1843e1e28a1e7449356071941e6ef95fa18c4073238800a017972e01d8266854807101dd19e00280761519c0501dcdfe002823e5a6805e00a972e01ca13e6ef81c67019b126f789fe10f914290f8c020c3926a40893b901cc00a08f969a017802a0019b126e883ae26395fa23d941e09e994500ac1be380990206f8076056802a1a28e0231e8d5e38b81ce0f689de01c89520e641cf3808d5e5a99746073a6369aba20a1009a6a6f39bae2fd835607182b9073d7465a9a6ae073a13e0ba90e22699a6a0d580fa0f3a55268641cf9ab80068829bae6869bea0eb8bf615e402b38b844e1a2833292b88ea27990f60f6a6ea4bf82125a9a18a29d825a22d8e0231e8d5e0d483ca073a35a8b5a1722618dd618d8b2625a825e3a9880a02f802a91d86ca1dea20a2fd9bce5759be90d4ce2e113868a0cca4ae23a89e643d83da9ba92fe08496a622d8e0231e8d5e84f8b5e23587d2202833a00a908a8828a5e2fd834a69a995a6eba41620f931a48e43331a296a65d18e020cc800626983ae69a9bce0d581c6119926a49c879e0ff941e4d4a4060fa95fa2878cd20a49bae999a6366fa4333357800638690e284f840269a9bae0d49be90badabe66e83666b142af8828bf642d9e923808d5e29384026eb9bea0448a7a11a421b707a11d073ce0235785dd06fdc02056d19e01dcfb201d84c25249c0501dcfb25d280760568fb270a8dfe8828bf63808fb206f9bd207181ce69b8356119927249d931a507939e0fa810e0449bb298d9bee8d389be28f908a4998841073c1c62fd8fb223890b6001890e7a4a34e0eb834a28d9bee8cd8c3a49681cd06fd5c256fa20a2fd8e023578b2a84f84026ec9bee0448d4229e846a69b83560faa2ae495925a4988d9a)) (q (ReplayFast.packedGroup 6 0x454844e5098e023528e2231e92fe441813a0f68199008c4c61a580e600880c65d18e02352800a882a2d256e98d26f395b66eb8bf63108432268a1126fa93ea4a38b0e0d293b28c6827208b94ba68640e700880c65d180c6380800a44494ea8b4835605698d1031d1b2002402335286dd002c022002800e188406b0ee942a8444023031800e040802252480e613083221329b2200198ce844a1964d3812253a8a1e00388f201a41232df9c21039c02252481220a084ce00380c68828bf63808d4a04094e66c8800610f898e24295ae0739bca89480e649c93e650795b200a81a242e8a527a441cf56b94e6352a13e10081d600f802a0a093e6287935650781a35d087ba6ea402b27f8029053c5ce4a8412300380c6008949288281026c880065a884c631396ca6338aca4a1879e2429bca37e92a2046c34a06840c7031800e53940e737e81c60468a1d031c1220318282008810200380e6032800e0a081024f9800663399b61c740e7454949238084ce0398529048c0c60a08102008800e07a82760538005031c0c600894921328121031c00e008810207da20a5248e0207e854e13380c66338c42073a1124a393b26859bca6f9a6526ea41fb524a20a31380e613341f752481ea13296a107ac9ea850904e00f9152524a20a3808d4a31e8e2207a854e13380c60c182de0bd82f252ea6c6242827e25b82fa149834107ad4928828c4e06f84cd05dc85a217890d039c44e3808c7a45489ee791821a242804b3888e0231e844e4548dd62c68b1e27b94264da8d4a05da30a018a32a039a18a01281d742ea68106fc9e61138e02454936a50989e609d844e3808d4a31e8e2245481ae37581762c7a30a8e7837606f41cf040800506fc8028bc41af83f8109059c866068410b27a88160d34103002800e1888022040800e059810905dc386297413b4bf8262096a4ae00f844e27c83da441915299684124f7a6e607d81761d4880a203813a01d8389042c10a0088d4a040800e52486de13380b253941a321a890d05dcc7a1448a5e2a583dd042c022040810a003816753981273528e02390907227c83da441812608392b29ba812a00a90ba08d41274418b4502cd10627d80b2461410b008810a52484ce380800e00896a263384326f285ee8949be649da63648f9baa239806a0a79955046d3524d7879e0cba35e119410b0088e023528e429ed8c4200f800e5d095ae00881026338e0235294e644189f6101918600a9b2204a8272265834a0424103003800a188800e6858022040800e04641030408022352800e63386de100843226a93e67a68615040c00e68580220038102046c3da539910627e820e35d8dd2453a5a212e41030039bca003811a4f98102048c00e5a8411b0088e02352800e6338e428b4a7b62fd8c426ea97426f98a7a164822e2c3a5c1042dbca9b798cd040c00e63389aa00380224479a166f298ce08781c654040fb40a8651016e2f201640b3237812901de47692886c9017cb0e01d405b0f084be112812100ac23258d4023047800f01688ee00a8022003805a0178e0202c90b604281020759a6e03e83565d2410b26c919e5d19a6a068a6d9040c53202c90b60178e025d29c2a69b83a62d28d420319bb103ed74a70a9a1e37f89aa1a7405f23b98d201790b603e984e5b190f6380a18604aa20a10184ce4608bf63109872313902262b914205998a5017c0fa43d8e0231e8d5e388805e19280c605d839e23a88c204240fb46798d502cd0f6357890e7a480b2524a20a44d84ce313a27d024e1722968eb5016c022003802a0168092001a112865934e04095ba046812603e9c29049c252380a7b65a9411b00189a210c8e020ec90ee04a94ae460a7b656d9a8a9ab8541040c0062688432380919e04085429ed81ae5aa410300181be0d2890e42aa58e28a811a844a1964d3928e4ec83ba268843238083b243b812a460a20a9ed8bf60408b9e1e6878e287410340890aa52d9a8a8fa96425a4822e1d294865a185125a240d72688541024c12638083b253e94f243b839e04a94ae05da7b6262918242a9602408a3ea6a298ae60f878a0898a1e88e934e62983fe84f8bba628405b008800e00a81020248e02001a1124a2941e01680d65d19a6a90181a335080c66eb40d7268919e5d286fe69b405b001a1124a393b222d8e0231e8d5e38890ee0e7812a861817688280c646084ce31082f60c186de3ee82e60169a8a28081a2035834a06f815b0569bad035e58e980a1fa00b86ca0d080d66639986664870a659415b844928a50790120da9721040c0220038e02357802a02498d200196c661394ee53da18688280c613398a21b78c4262998ae3858a7a0404093003868a008405f42d890e0e19e923808d5e861864a88284ce1b7a27d003c02200a800a00388ee62d8d5e5cb805e14c823e101815a1a788e2024415b26589aa671400f00a800a003805e62d88fa001815a50d9b127008b7e696415b844a1964d39a028438601003c022) (ReplayFast.packedGroup 6 0x622822660d41c357a82225f541bf07081be4819b89070d88e635899a61c41bf26c89c26bc41af5e297f63fa9811068c00a37e8dfe6d4419f0029b81009cc6e0348026368419b6bb9af64239af9065c00a57f81c6621418b1599f19060db3a28e9b4905ac00a07081d259b415f3fa8b4d024cc7a024412317b9b5d046db5a40a99e9039c35a0a2408b0eb90e2901808a9d440c768c909a6db406b46e806902cc3da27e910695a400f211a79a049400b046800e002806b46c9c11017c78a63d403351f87c2146400f00291a600340230c58319003c00a0658c6e34a80c6008800e3879c2a00c80e61328ca29129bea6eb80b229e8006436819e84440330318022003843200c80e5003c0c603998d2008805e00394ea014e7b61a38db20574023031819602880c663480e601a802213189fe0938d35008c0520318196017806a008812201096ce615987a610a29a264879e4d48a1e1e088da60b412301480c606580066c985c65d1402301480c6008819601795de594966a59286e28a689921e793522878782236962901ac0520318022065800a5ab98de5d39b2e131835a8a69272276a7be9099bb65039385014c0c6017800e01a805210c9c2a039a4e253a896e6f384060be800619aa6a5039c02203196a500ce4e21329a1a6f38ca29129bea00c9bad014c0c601a805209d98d1014c05e031806a039802201480ca63440e78aa88de61540535ab98de5739a72014a30501ac0c6065806a028c67a5d1406b031802201a98d201996a501ac0c600896ae6378b9a031802206596ae63784c69efa42606040671318571014c37209140230658df2002802211e91b219e806a01980521e597466568d6223980062e79bce100a13e039405300291b2017800e0144067017800e10194ea00180a208e405301494ea2379745014c00a46c9b2633a8005008c196002806a46c8066634800a46c80de0149b26017802200394ea5d185c68a4800604388da0cd4053037800a46c805e003840653a9746001896e014406700291b2634800a46c82829ab800a46c8df204880660f084c26408ad636c8e062fda2be12a898a0848a1e4d4935a1e7923e0ac82b607180f66c1a5aa1464067048800a46c974668680666c9415b1ab82f9048c00a46c840600180ca5d181f2686406b01f8009017c0220178122062405f01a805d053c676640405f017882a056814e25e415b00291b2634414f00280ca01fd1b270a405f0028022003862234a8df20d890964c7a4c620a839205390c6245890a25e8986166888a246865e7e8807e46c8b2a05684c6101805d056c4065ab407f4d8a49610d843a01f81da485a1be4c0a4ee39787f9053c00a469814e056882a05a8979065c022062c00e188416b002816a92581c64e191b203298a905ac022002866e008800a0328661056c14e002882a008800e1888d2a425a49622081c64e191b20509b05053c00a4698282002882a008800e053862234a8362425888246c90c66349b2635884c209d87fe1fa836e7e8414f002802200386220d8909684d93624f1842e36683fe46c882a0e482824319fa273a897a24284ce4bf821205a815a234a13e053416b3819e4604a9c29056c4066fc414f1019bb500cc70e08b80324a34143101890904ec04e942412745485e1034cdf2034412399c8009046d1ba002400f444800d042cd46117410703d9619040c99639640230089491039c00a00198d26eb9bea4368b7684440d77b593420a48d55017c05e5d34093062a68d022e742495405f002911269c98de0488acd012ce023528e2231e833a07f90fe9a084520f48092442819500cd3b20174023002802200c804901ad1a600240330029ea6008c02213084ca00291120e08e0235280c656d96a6634803233090ba237800643689a284483ba4a2932e22a806a52e9b262e79bce84f84026eb94126fa406b68688f232f403300884c203198d210c84ca5a995b600291120e08e023528c7a04a9a6a882803200190da03589a284483ba01a87de2e7877a9ab87964a287d26c99bce656932e04294ba04188aa09ba68205a8f06158814218340332fd9106489a5c64618a762f289f66fa94c68f5402300280320028102008808a0a084ce3808d4a002911235180c656e95b66c9843e0399bce37e81c60468006242898e0539d120d2a6ae09c8029046c0220319b2610f808a0399bce0718dfa0a084ce0469d122648126686411b0a084ce049a6ad039c0220319b2656d95ba0228282133800a44480e6001890a075a13e00a9bae9ab8665039c08a0a084ce187a209022c00a040800a039800a351802203198d26c98432265808a15f811a69a41230d58dfa10c8c71040d1b25d140e713191b25a94023008800a00cc032012d1a670a40337a98009008ce02002911200884ce039854e00c89ee11391523808c7a0129e4606f8219039c0221338e02002911215384ce27b91521138e223808c7a3759e462c680e606b821a07fa3ca41681ed039c9ee))) (q (q (ReplayFast.packedGroup 6 0x42c00a0098e06640988d022c03a84f8e06009a7b66408d62100808610c800a3908bf60c39b8a6ce9b5a34f8492001808a4e0a126239992d021c00a623404b29e8d3e38783ba4368d92517403b0e697dd009c04a1b78d5e009803a5ae800a5c1403b009803a002970100ec32e5ac403738583f5009c04a1b78d5e90984c6313a20a0098036188803a021800a4328b2e62440875eca67a5da4037012a426009897a1b78d5e3478cfa33c84c6313a20a381a13e388803602184064548f7a8d1a73e26289424088dd67918109021c62242381320028b2e021413337b908e04c83a68ce97b646797a904cd75e467977100dc6220508175009c04a1b78d5e0c9804a1b78cf633ca4261318c4e8828e0684f813200d804a90981ba25f8c4e88281fe1b78d5e1318e060e697de009988d06ec13207f804a1b78d5e3478cfa33ca4261318c4e8828e0684f8e2210191523dea3469cf898a2509022375810b2c2862231b91b206e85f27889c620dd988a61793c63628a7a04241bb5d682665f5975e5ee97d208b8a7a43686922ef413307f804a1b78d5e90984c6313a20a188908e04c8b2e46c824504cd1b2021d196626403b606800a6e3403704c8b16090903e411a18228c82c230d8b868e880863be803a00d896e4c1845a06e41ff0e49b8507cd896002976d05dc2620028369044c86a192408b92d91729cb404b38181763578e4a133804a02297023818d5e390861e3ec897a05981125a695ea59f837e59583ae0d341133ec897a3818d5e390861e84f81f204497de6e19af200183ae0dc83a907cc97a6d097d26b881660d49b35022c00a5ad808a00295ed022c1760128e063578e4239284ce1878bf6100a13e3ec897a00297fe5fc81fe0018d420eb81f257e90b249891f2192404b087838225e8e0605d8d5e39284ce3908bf6100a13e023800a0c39b8a6ce9b5a6e19a323868d420448a7a012808a001404b0029a320d59b5a6ce955e00f8d5e38890f627783da4bf82120f09b6e31e804a2d7908a23587d20fa897620f43c329ea36249093c6366a3e10e0c382087c21e00282525c3421f08796bd0e0c176023830e84f8d5e10083820eac00a0e3c1666db43830d68d2e31b800a6e29b3a6d68e1a0448a7a23880060eb90e24d1437b0029b8507cc03e53697fe001802a0eb821a15e8315075c3ae263881905dce0601f83a205d8c322c58402393a20a33e84ce188a34a25f838228d97de073d70203493da49f8bb610f9af105dc3a284f817607384ce52486225c097de0d681d659e9b3e6d7888662441d7075837a48b967d075c35a07c9b626d0888662541cf0e897020e89b820c3807e0e8817625e97de6e180b200f81ce07c8622075955e6d6800600a867208999e907ce56e6bc41cf84f9b3905dc3a201f8e0684f840605d84ce5248e4a1888cfa3dea346073898a5f7970217c838e624417701f915210183a2381a13e388a34a113863a07b8cfa34190d64408dd60848e4207c8b0a2fd81265f78176188970231b8d2e0e39b3e6d79aaa3858a7a8c683ae91c438f0ea9e224f6830e47e838d0ead67e6d89b4219c9aad02ccd7650594aa02c43a30c9839b46c839105dc17683f439300298110e3db3a8c780050e2d14624d43870719ae50e0cb821b18b850dfd66200295e50ded5fe00295e10ddd8820029761072c1ca7c0402710c8e1e1888b2e0099142066402731b8df20d6802611b86c649a927249189da2c2a412034437334b835a289a2b90dbde5680c85be7f043674ea83650dad70a19e98950d9d86e61743530d68dfe10f834e8ab83ae0449a950d3c35a4e543430d6a4ca52c40270099ec90ced97a25b9af10cdc95a14743331f1a035009d27249f89da00942a70a682a678442a30a89ed90cbd1b25af411f0ac811d0c9db82002980d03bcd5242a913503ae55e3cca53a03b80e90c8d0ee04e431b3ec80690c5d79a00299e90c3d5ee00296750bfc09a97842f70d199690bcd0ee8e68736461417305c96dd0bac00a5ad42e70029b490b2d92e00297790afdb7a002980903ac0ea3fe42bb3bca1a90acd5b656691b655742af2c5a4f10a7cd6e240423308c9a1268391aa689411f047a3e90a4c3a26d2428b0e5820209fc566001427b5e6a68a5f7421f087981509cd8024f596b5023d7de0239811099d7925e791b25e84263606981e46997e507ec6ea623405f01781fa927878659d405f588805e64b425f3a69905096d69e1dc9675094d702467974508dc87202f411f4e9956501ac23601a811d04cc13233d8401033db6e5c09b864f59a31027d6765aa919e5a9407f033809e01f94e5053c4c2053424f5f7980e46c9811091d7e65f891965fa423f602823b60491b65f7423746b9b7908cd9f667c420b3cc9132082421f46797dd086d5ee5e6878a5f7420b449a62107fd5ee5fc81125ad41fb1e0a49d07ddaa2679856664a41f32f490e907acdb236b89fe8db9185076cd5a179414f0f0814d073c1ce58f821e08b9671073d5fe) (ReplayFast.packedGroup 6 0x50d821a0cc40eb009896e06b901608180d260482fa46c81c9034c00e11e808e00c80d2132824e35790ee044816603a88e203b8a02461918e36b914e3c9a44639040ef387981237d867e03b97d65ac97c65ee97da2c3914211089b6260a29d03bc67e02fd6b65f298025ff914202f40eb00c824e044802635785da05990ee034808e101896e50d81ae5f78d5e03a8a6260097f20c5978a28e877e95fa0ed03ace228b48f763e08da603a87be0c5800609e977a159a0c1038c9ea92340d3003847a13388fa09340935f297fe33795ed003c00e09380925d980578be8c42912803204490ee8618dae4608876015809f4168e8623d8f8d024c24e003976600c85724768056086809e2dc97de5ad95ee0248005027c03204490ee8618dae015911a369887635791da15c8a163e087ca08680060c5a2665de405727f81ea0158e49003c00e1319765024d7ca07597f1003d7de093800e5d98032059811200988e20c384c243b809236b918626289fe08680065ad97ca60081d634b8a1e5fc93563e0941e1c69779024c4c200196b63578e4243b97ca0248c5a5fc8b4608681d5024d4de5368d5e39090ee98d8f6a3dd8f822bb97fe461802a5de827a12783161f2810e0899e31003c0320038fb25d9400f25b8032024800e5d7409302480e225b800e00c409325b803200381f1023c0265fd407f140a162894403f314868d00cc08e0029b8a009808e068800a01f80fa00c9b4a68c803e02488ee9ed868e3288e023148131024c00a09483560249b6e8828bf6310837a44f988e6d684321bf846e45c8161024c00a042909a0da403f0029b4a068803e02781c623b816d00fc00a68c825213394926db80fe4269b8500cc08e03e897a002807e0099b4a68c803e87aa7be1318b9a18f811a417a2fa5249b6e05a82526e1814e23f803242682e20b5992e0609b3a6d6812e83c85c27b0403f023800a03e9a320099b4a25e81a201f809e071803e2b5814e64084c209d8bf638098466db80920d89b8642681826ce85024f493da4e7927e8cc40930028c3a23fa7a604687ca91a805e7cd403f009800a6d281c6094803e09480260029b4a07189861978a9a024815e6dba20a2fd8c3a68c81726d6409309480260029b4a071897a11389863578e2243d89de4bf88ea4b183da9ba82120349b6e31ea20a380a35a0f2a5de862a2d62fd8aea0cd8ac685c913603ba58e02482360d286ca119877a87f40d3071800a01e846649a92720ff941e27680d228d83ea52c80f60438ce628ba66664841730d584668d3848249c9276422810e4c6939e210926628f41336239b6e10c8e1a0029b8644f800643883ba31b9b3a04c9b5903ec07e23e80f905bc08610c847249aa196064800504ccd2698440fb094808e002838e02380fa04c8026002816e05c896e65e81d20574173002836617c988d05bc00a6a6988627385f104cc0fa023802604ca1ea9ef84c6524825205ac00a6db8d2e31b8e1a00280060609b3a6d690e20eba2ee0344133094808e002838e03e808e04c815e071809d057ce120d04133023800a0099b49045c5224f6927e0d6800a407846610f816a65e896e0e1837d042c00a2cb988d03fc5222cb835a4f6819679c40fb238807d02fc16e11084fd022c1d2057407b322800a0d68171012cb0e4cf403f68c81866ce402738180269ed80fa00f808a002804a079967900fc07a022800a0128026358840200f8e063908bf6640a13e6e0988e5579b3a6d680be43ba386452914e04a938204483b23d28f6e6db82ce64b40fb0098e069ed830e01e9152022804a0098d621008e06640a13e02fc00a6e0988e6ce9b5a43b871101ec026381a7b60c380be022804a38180263588e422fd8402640a13e0029b826e2988e55695626ce9b5a6bc81be10c8a7a0889146827a72e03e92824a2928e48c926a0c5933a4ec838a24c8bba8c68612408902635f8b12172846e11c862a01e832a4b491d603f83b647b82b6158877a08a876902fce06009a7b60c380263588402022800a6d6810a088808a10c800a01280263588e063908bf684f9b826e29b3a03e831623b80062738192124a72e4a38d2648c926a4ec9b6e8c688fa35f898611b84720d281aa243a58e42a8b6223f992e02f8116864a67503ec0fa8cf8215042c10a022c04a0098d62100803e3818e422fda7b684f808a02381765f895ea53297d25f581c243b81325f18442175914a453812a23b81120ec97ba3d28f6e5f683ba5dd8d260458cb504cc40645481325ee41770098e069ed95ee0098d6210097fe022822205d808e0128026358840200f8e063908bf684f832653697f25f290ee110a3861759232452914e04aa4160448f6e5de417738180269ed830e0098d6210097fe023808a0128e060098d623908bf684f822245484060c997f200190ee04cc3ba1758d9a8d0408b38180266409765012c03a04c808a0028e060098d623908bf6100a7b684f830e6ce9b5a088804a0018406237897904cc03a)) (q (ReplayFast.packedGroup 6 0x28035037c02a02780de8d1812a25081772daa11905cc00e04e800e01a9436015416f922912e176416b01a8d52059c13a1768069058c03a64a40c7003803a031415f73c9cbe20b9d15055dcfa730882e74641538239fa620da081053d4360804147101805502fc02a02f41431189ede0a19f2904ce0ea83086fa839412f029809a0c4402300882f9049c65e11d4123197944d03bc0ee0be411f40082f9046c65e15741171aa82f9044c6ba0be410f1978551042d0060be405f197805d041c6420be410300382bd028c31a04e405b0288059008c0a200840ff02893cd03ec0a20cf40f7028947103bc0a296d40eb028826d039c0a28fa40e30288821037c0a258c40db0289305034c0a23ad40630288061032c0a210682f5031e6fa6de40bf68c800a5eb40b32a4824a61a40a3559800a537409f557800a5364093608800a5d4408f0419ec632c9e75022e2b60788c2101cc36e01c9e4a1709fd5021c1520c2831e30fa58501fc58a957a6063a090f29d5913501ec0da346407794f9c4501cc36e16e85b6798406730f8071014cd06014405f00a8985015c02a25e405333c82c5012c4ee13940430ba970100ac02a00fc00e04e402b00a803b0028033003823d00ac02a23e803100dc5766da403300c800e063402b003803600c9b7e238802900dc02a23891ad00ac00e6de970207f8de234e803a43b800e08f802a07e867a4e49b6e0d290b6354803e06d92ce33188466d28dae3bb90fa461a39a047898a1969b5900ac03600383966a983ae55982b2378803a43b8e2a8d29af20d39b6e31e90b6354803e082a2a221181b64b38cc643e9b4a36b8eee0c091868e6811e00a9b3a6d6828a85e8ada2ff849a7fe403f42d80c100ec91200dc03600c800e23d9b7d00dc8f646b4033444802701a800f003803200d812a0028026261897a1018042019803a0e7a39a50d898a250893e408804a9ed8ca200f868e3808bf662384320149b6e0029a326ce875a6d640536a69b466cc85ea676404b0e7898a04aa39a35785da0688076015804a014800a6a796fe0179a2d014c432002807a19e846e5b9a40249a404b0029a3a5c28f2a6dd403b019840600281429ed8ca200f8e0243286226239b826d29b3a001803a6d6404300c800e00d897a101812a0098e22010911243b839e8e694363ec894201280860148c7a88294923808dd63f18bc2316817e41640530029b4a6e1808e03180526db404b00284ce52480560129a9e5bf9a2e6dd805f21399e1015c00a5b081f2617984a4f598b5010c00e00d897a00c802605080be06782e60508086010a20a10c84060c3808e001a252316926a038a1968838315010c00a96f8622023805100dc04200d800e23e819d014c432002830e01f9b39010c00e002838e0038042002867a5c040430108036003800a6e0988e1318055010c036003800a00c8026010847a10c84ce524804a6ef86225bf969a44683a6894898a121404b11e84ce0028052012911a26285f25c0404b11e84ce002967a02781da012405300296fa6d385f22629119012c00a5c180e66cf404300d800e002803200983266d2988e0c397020598fb22389b6e6bc8092001403744480520178036003800a01080a2328803e1a38bf607f908e6ce9b5a022804a0ce40a30108036003802607f908e0288432002830e060a252858a661028c05e003803600c808f3588432002830e17ba2526d6926a98d92928548a828658da6413821248983160f889c6001405f003803600280a24238b2e5c040374448036014c166188404300982e60034037003800a017988e014a7be00c804287a800e0029b865c080066d69b3a423835a43683ae00d405f003800a623800e00c802602384c205580de05391da0b9805e071830d017e0c600288f295287ca001831664b805e062408f02c800e00280d265e896e0328032009808e0838dae98d818207340b3003800a034997a25b80ca00c80b2023c00e444800a0239701034c032009865e25f8206405863a07ba79a3b3814604940cb003800a00996fa045908e6d440bf00c80ca25e408f322800e0028026045819a423843e6ab808e59f409f002812259e409310f808f0eb835d00ed0da0ee89c9003c03a003803204a8026261897a024824e357839e8e685da250893e07f97ae4088d5e5fd808e9ed8ca200f8e0260097fe5fc909a8e9a61e140408f09c80773888c7a88294923808c5231083063f1807606ca2fd00ec30e0098032003803a25e808e02497660c9839e50d898a08697de287934e8658c765e6409300c800e1a58979023c4060328fb215396ba5ec981a5f08e020eb894e188400f02380d25248092093a2fa3109812003809e25b97de23e80bd027c0d2024a44a00c824e044a2fa310a18636ba39a21d897e50d809d024d7de03a80d2003808e00c83a204488fa8618dae8e6911a8be8d5e524847a024904e1b040933ac8f8202497ce60195f65af81025df40eb5f7802625b81ae405803203480ea) (ReplayFast.packedGroup 6 0x898963a3c1810e47da772025802e161801202b8a12012801600c80361b4823100dc00e08c9e8a1b585c283340332848022003804e08c803604c8566011a0b5005ca1200c803a005a0e2837888e00d401716b85aa7a8401323f88ee000a77200b858600a8f06043a75602591f658ea26244a912238aa73e0048426005812e2f28f364168f9e008891a02f800e03480060e58566012803201486da7eaa0b6830817a16c862d014c4ea7d6403379fa0ae170a0a9005e73e2f88109004e73e0c2a616042400b00f88fe003839600c800244880569cf806601a805e00a839e25083460278d6e016902201480ee00480ba3c0802224f825623f88ee44a87e2021840a38aa7561098f3600580e642a800e2f5903e03d8dda28d908a02f800a0d88caa4f693220348006210856601f4017000802a3c0a75638a8d6e027905632b8015014c8ee35b88fe1f8800244a83c601d842a014941a0b6830653480c6023405300a839e2628e2a000912223f80be003816202c8092014803a10c808a9cd848a64999228e58a8a0314013019805600a839e250834624f88ee35b88fe1f8805e008806a027800244a800e03b825600487320264013017805600a839e24f8066250834602780ee01888ee35b88fe1f88002448a73e38a806a44a800e00481a61458b22415840a026c396021c0be00380d200185667ee807f7a1882e7ec85be790406b0158d6e00a809e019805a000912223b88fe0bf814a04d840e03a8346032805e00880ee04182560b481a61458dbe36d8dca2c8896a415918228440671068416000817223f972a0a0912a23b8d6e00a800e015805e246803e1f8839e24f82ca030815a03480061599fba00880be143806a01985be79340678369f1e743817a01192da834a1de4dd853d000c0f201f80860d280aa019800201588ee23f800e105841a03e805e00880be003809a00e81f60299fe27f6916607c9aae03899f1029c5a20299e5901fc086019800201588ee23f8d6e02f802a003813a00ea50e50d841601f80b5021c086019800201588ee23f80be00380f203780ce3cc858a03ec6ce03440f323f82c9037c00e09f80d1033c152033883a20ba0c9033dfb620c9fad02ac0563ec803d021c8ee23f802a003832203340832fb803d019c056006c93a00380dd000c0020a0805e045805623b88fe00380d20e5800604e80de02885661e190ee9cf80aa1359fe9000c05e045802a23f963a898805635b800e034813a028825a1b38e2a43ba73e44d82ba17f855a00080669618086006840a2ba4047020817a7438b3e011409b00e8099037c13a036cbee01540b77ee9fee20ca00502cc03a64c40a720c9e69006c312006830d026d7ba159979101ec13a04aa39a1d8a0b101bc00e1b380d2015406b01aa0ae1689ea101ac5be1699e7d00dc00e0479aea6a8401743380da0bc86ed004cdc636f81a601b400300a8c7a000a3923408cf258e85f602d80162c08c463c28c824338d0644d8069000c02a01e80fa13c80a601e809a3408cf217f8af202580de00080223e9800e00480b2108800e0088035037cdc636f8c8604f82d6069806102cc4de00d407b004807a0ef8cf23408afe36985fa2408e4a037407b33c8d022bf8af600480a601e800e02f811200885fa3aa811a01581229ce80b203c80fe2cf8291048c8ee167411b00384d213789020b792fe01541133bc811a4ed812103fdc7a722883672140f37389e0a20d9dcd02cddf67368836770403771f9d2e7498b3e00d40a70298d0233c80b20058afd02ccd0233c85fe2bc82ee01e8aa6044407b017807900dcc7a71f9d2674f9cbe05e803501ecdbe36981120088b9101bcd0a3408c8601b407704d80b101bc0f2018401b01b801a03f807a78c406f01d806d03fc0fe1188019047c03a6ac410b2de8f7a96140ff11882a503ec5f604940e32718a7d010c0be010835600c40d30538139033c29e44d40c3166941a106890101ec29a0a39e1d01dc296050406f7b782aa0a8405300e9775008c17201b86b200a809e003813a01a8e2a43b80d2030896644b816e03e80569cf80a28d191522508b560088e0a03893723ce8f3601e8075008c00e04e8e2a0308966015806a43ba346250802a05b91522d5803a24ea73e1ac806e05c805203480fa001912e0279f6e09786ee30b80fe01d80ce23f841a10384220e583463468e9e2f8a4e60088259033c03a00a80cd01dc60e01d40ff0ab859501dc39601d941903ec00e037c14604e40c3015800e01a80d204e90ee44d8d6e030802a101803a0338005034c00e04e806a43b809e3b9912a03e8fba0478056251893a21d90860344053014859a00a809e003813a01a805638a90ee04a839e25089e29cf89023ed8d6e0599e822da8b5205d80f631e825d014c00e014813a01a816605a8cf23598c5643b8e2a00a800e0158e0e04a839e250a30e9cf4053003810a047802604e839638a809e03f8056037a73e291805100dc08287c8c964de921e077800b))))) (q (ReplayFast.packedGroup 3 0xe04e8026036800a051810208e8026036898a0008006003804229f81f9002c9ee015400323b800200a800a006a785002c05600a800200488fe9dc82fe47da262002800e00584d60c380d601e8269005c00e028401323f800a004806e1f2401301780120089522015893e0204013017800244a88fe0568012005841a01c82c9005c05e35b88fe002801201588ee0c3800e05680be00a803e055815e50d83960018202007a275004c056003800a1358fb204e400b015800a50d803d002c0562468d6e00a809e019805a0a0800244a88ee23f800e01a800a) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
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
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z689:=zu 13 0 [9,5,45] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z741:=zu 14 0 [10,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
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
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1372:=zu 26 0 [24,30,10] (by decide)
  have Z1373:=zu 26 0 [24,30,58] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1478:=zu 28 0 [30,24,12] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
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
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2171:=zu 41 0 [43,57,9] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  intro h16 h56 h64 h78 h92 h94 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31344 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 53 1 [52,37,21] (by decide)),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨Z593,(zb 47 0 (by decide)),Z593,Z593⟩,⟨Z1286,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1286,Z1286⟩,⟨Z2053,(R (R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2053,Z2053⟩⟩,⟨⟨Z150,bk107.2.2.2.2.2.2,Z150,Z150⟩,⟨Z883,(zp true [14,62] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R (R u92 Z1460 92) u96 96),(zp true [19,25,28] [] 0 0 (by decide)),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z296,(zb 2 3 (by decide)),Z296,Z296⟩,⟨(R u92 Z1032 92),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1619 u96 96),(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk109.2.2.1.1.1,(zp false [51,57] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z397,(zb 24 2 (by decide)),Z397,Z397⟩,⟨Z1161,(R (R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1161,Z1161⟩,⟨Z1888,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1888,Z1888⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.1,(zu 54 1 [52,62,22] (by decide)),(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.1⟩,⟨bk45.1.1.1.2.2.1,(zb 53 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1333 u28 28) u30 30),(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2084,(zp false [3,17] [40] 1 0 (by decide)),Z2084,Z2084⟩⟩,⟨⟨Z175,bk45.2.2.2.1.1,Z175,Z175⟩,⟨Z927,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z927,Z927⟩,⟨(R u94 Z1495 94),(zp true [19,38,62] [] 0 0 (by decide)),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z330,(zb 7 5 (by decide)),Z330,Z330⟩,⟨Z1076,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1076,Z1076⟩,⟨Z1754,(zp true [25,35,37] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R Z2482 u128 128),(zp false [3,9,18] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 28 5 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1186,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1186,Z1186⟩,⟨Z1964,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1964,Z1964⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,bk113.2.2.2.2.2.2,(zp false [17,18,24] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R Z746 u16 16),(zb 59 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u94 Z1352 94),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z980,(R (R (zp true [38,55] [16] 1 0 (by decide)) u56 56) u120 120),Z980,Z980⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),(zp true [21,35,41] [] 0 0 (by decide)),(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,⟨bk45.2.1.1.1.1,(zp false [18,33] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z353,(zb 14 0 (by decide)),Z353,Z353⟩,⟨Z1111,(zp true [7,35,41] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,28,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z501,(zb 35 0 (by decide)),Z501,Z501⟩,⟨Z1206,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨Z1990,(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1990,Z1990⟩,⟨Z2674,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2674,Z2674⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126),(zp false [18,23,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z810,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z810,Z810⟩,⟨(R u92 Z1392 92),(zp true [14,41,62] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2204,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z2204,Z2204⟩⟩,⟨⟨Z261,(R u64 (R (zl 63 0 [62,59,55,47,31] (by decide)) u56 56) 64),Z261,Z261⟩,⟨Z1008,(R (R (zp true [55,62] [32] 0 0 (by decide)) u56 56) u120 120),Z1008,Z1008⟩,⟨Z1588,(zp true [22,28,37] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.1.2.2.1.1,(zp false [24,33] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z381,(zb 18 4 (by decide)),Z381,Z381⟩,⟨Z1140,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1140,Z1140⟩,⟨Z1862,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1862,Z1862⟩,⟨bk49.1.2.2.1.1,(zp false [3,33,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 39 4 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1250 u120 120),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2025,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2025,Z2025⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.1⟩,⟨Z602,(m.conC 10 (by decide)),Z602,Z602⟩,⟨Z1299,(R (R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u126 126),Z1299,Z1299⟩,⟨Z2060,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2060,Z2060⟩⟩,⟨⟨Z159,(m.sepC 59 (by decide)),Z159,Z159⟩,⟨Z898,(zp true [19,47] [32] 0 1 (by decide)),Z898,Z898⟩,⟨(R (R u92 Z1464 92) u96 96),(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z300,(zb 5 0 (by decide)),Z300,Z300⟩,⟨Z1042,(zp true [7,19,35] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R Z1623 u96 96),(zp true [22,47,62] [] 0 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,5,6] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z402,(zb 25 0 (by decide)),Z402,Z402⟩,⟨Z1173,(zp true [11,35,41] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨bk45.1.2.1.1.1,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.1⟩,⟨bk109.1.1.1.2.2.2,(zb 54 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1337 92),(zp true [14,25,59] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2093,(zp false [3,23] [46] 0 1 (by decide)),Z2093,Z2093⟩⟩,⟨⟨Z180,bk109.2.2.2.2.1,Z180,Z180⟩,⟨Z931,(zp true [28,59] [16] 1 0 (by decide)),Z931,Z931⟩,⟨(R u94 Z1499 94),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨bk107.2.1.2.2.1.1,(zp false [17,24] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z335,(zb 9 4 (by decide)),Z335,Z335⟩,⟨Z1091,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),Z1091,Z1091⟩,⟨Z1771,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1771,Z1771⟩,⟨(R Z2486 u128 128),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z463,(zb 31 1 (by decide)),Z463,Z463⟩,⟨Z1190,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z1972,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z1972,Z1972⟩,⟨(R Z2649 u56 56),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zu 57 0 [59,61,25] (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z750,(m.conC 0 (by decide)),Z750,Z750⟩,⟨Z1372,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1372,Z1372⟩,⟨Z2174,(zp false [6,17] [40] 1 0 (by decide)),Z2174,Z2174⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zl 62 1 [60,58,54,46,30] (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z986,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z986,Z986⟩,⟨Z1574,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1574,Z1574⟩,⟨bk45.1.2.1.2.2.2,(zp false [18,54] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z359,(zb 14 4 (by decide)),Z359,Z359⟩,⟨Z1125,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1125,Z1125⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,28,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R Z508 u78 78),(zb 35 5 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1215,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),Z1215,Z1215⟩,⟨Z1994,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z1994,Z1994⟩,⟨Z2678,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2678,Z2678⟩⟩⟩,⟨⟨⟨Z113,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126),(zp false [18,33,51] [] 0 0 (by decide)),Z113⟩,⟨(R (R Z826 u78 78) u96 96),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1400,(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1400,Z1400⟩,⟨bk43.1.2.2.2.1.2,(zp false [9,24] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨Z267,(m.conC 1 (by decide)),Z267,Z267⟩,⟨(R u92 Z1020 92),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1592,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z1592,Z1592⟩,⟨bk109.2.1.2.1.1,(zp false [24,54] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z385,(zb 20 2 (by decide)),Z385,Z385⟩,⟨Z1149,(zp true [11,19,41] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1870,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1870,Z1870⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 41 3 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1254,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1254,Z1254⟩,⟨Z2032,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2032,Z2032⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(m.sepC 54 (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk1.1.1.2.2.1.2⟩,⟨(R u92 Z608 92),(zb 48 2 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1305,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1305,Z1305⟩,⟨(R Z2072 u56 56),(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z2072 u56 56),(R Z2072 u56 56)⟩⟩,⟨⟨Z163,(R u92 (zu 59 1 [58,57,27] (by decide)) 92),Z163,Z163⟩,⟨Z906,(zp true [25,41] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1478,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1478,Z1478⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z309,(zb 6 0 (by decide)),Z309,Z309⟩,⟨Z1063,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1063,Z1063⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,5,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z406,(zb 25 5 (by decide)),Z406,Z406⟩,⟨Z1178,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1178,Z1178⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R u65 Z34 65)⟩,⟨Z689,(zb 54 5 (by decide)),Z689,Z689⟩,⟨(R u94 (R u92 Z1344 92) 94),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,⟨(R Z2100 u120 120),(zp false [3,39] [46] 0 1 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z190,(zu 61 0 [60,57,53] (by decide)),Z190,Z190⟩,⟨Z936,(R (R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u96 96) u120 120),Z936,Z936⟩,⟨Z1506,(zp true [21,22,25] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.2.2.1.2,(zp false [17,51] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z343,(zb 11 3 (by decide)),Z343,Z343⟩,⟨Z1096,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z1096,Z1096⟩,⟨Z1778,(R (zp true [25,47,61] [] 0 0 (by decide)) u126 126),Z1778,Z1778⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z478,(m.conC 11 (by decide)),Z478,Z478⟩,⟨Z1194,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨Z1981,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1981,Z1981⟩,⟨(R Z2653 u56 56),(zp false [6,18,51] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zl 57 0 [56,59,49,41,25] (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z764,(zb 61 2 (by decide)),Z764,Z764⟩,⟨(R Z1382 u28 28),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2178,(zp false [6,30] [40] 1 0 (by decide)),Z2178,Z2178⟩⟩,⟨⟨bk65.2.2.1.1.1,(R u64 (zu 63 0 [62,59,47] (by decide)) 64),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z992,(zp true [47,59] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1578,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1578,Z1578⟩,⟨(R u45 Z2312 45),(zp false [20,30] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z366,(zb 17 2 (by decide)),Z366,Z366⟩,⟨(R u94 Z1130 94),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1841,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1841,Z1841⟩,⟨bk113.1.1.2.1.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z512,(zb 37 4 (by decide)),Z512,Z512⟩,⟨(R Z1224 u56 56),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2006,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2006,Z2006⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,bk43.2.2.2.2.2.1,(zp false [20,23,30] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u92 Z1443 92),(R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨bk43.1.2.2.1.1,(zp false [9,53] [40] 1 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩⟩,⟨⟨Z273,(m.conC 3 (by decide)),Z273,Z273⟩,⟨(R u92 Z1024 92),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1611,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),Z1611,Z1611⟩,⟨bk45.2.2.1.1.2.2,(zp false [30,54] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨Z389,(zb 22 3 (by decide)),Z389,Z389⟩,⟨Z1153,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1153,Z1153⟩,⟨Z1877,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1877,Z1877⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z559,(zb 42 2 (by decide)),Z559,Z559⟩,⟨Z1266,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1266,Z1266⟩,⟨Z2041,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2041,Z2041⟩,⟨Z2744,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2744,Z2744⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.1⟩,⟨bk45.1.1.1.1.1,(zb 51 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1316,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1316,Z1316⟩,⟨Z2077,(zp false [17] [40,46] 1 0 (by decide)),Z2077,Z2077⟩⟩,⟨⟨Z167,(R u92 (zu 59 1 [51,43,27] (by decide)) 92),Z167,Z167⟩,⟨Z922,(zp true [26,47] [32] 0 1 (by decide)),Z922,Z922⟩,⟨(R Z1489 u30 30),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z321,(zb 7 0 (by decide)),Z321,Z321⟩,⟨Z1068,(zp true [7,21,25] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2435,(zp false [3,6,23] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 26 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1182,(zp true [11,41,59] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1955,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1955,Z1955⟩,⟨bk113.2.1.2.1.1,(zp false [5,23,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,bk113.2.2.2.1.2.2,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.2⟩,⟨(R (R Z695 u16 16) u30 30),(zb 57 3 (by decide)),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u92 Z1348 92),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,54] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩⟩,⟨⟨Z194,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),Z194,Z194⟩,⟨Z958,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z958,Z958⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,⟨Z2294,(zp false [17,57] [40] 1 0 (by decide)),Z2294,Z2294⟩⟩,⟨⟨Z349,(zb 13 2 (by decide)),Z349,Z349⟩,⟨Z1102,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z1102,Z1102⟩,⟨Z1782,(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),Z1782,Z1782⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z488,(zb 33 3 (by decide)),Z488,Z488⟩,⟨Z1199,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1199,Z1199⟩,⟨Z1986,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1986,Z1986⟩,⟨Z2664,(zp false [6,30,53] [] 0 0 (by decide)),Z2664,Z2664⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zu 57 1 [59,49,25] (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z774,(zb 63 3 (by decide)),Z774,Z774⟩,⟨(R u92 Z1388 92),(zp true [14,38,62] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2199,(zp false [6,53] [40] 1 0 (by decide)),Z2199,Z2199⟩⟩,⟨⟨Z255,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),Z255,Z255⟩,⟨Z999,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),Z999,Z999⟩,⟨Z1582,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1582,Z1582⟩,⟨bk109.1.2.2.1.2,(zp false [20,53] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨(R Z377 u16 16),(zb 18 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u94 Z1136 94),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1853,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1853,Z1853⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk43.1.1.2.1.1,(zb 38 3 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1233,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1233,Z1233⟩,⟨Z2018,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2018,Z2018⟩,⟨bk49.2.1.2.2.1,(zp false [9,18,51] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z139,bk107.2.2.2.1.2.2,(zp false [23,33,54] [] 0 0 (by decide)),Z139⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u92 Z1453 92),(zp true [19,22,47] [] 0 0 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z289,(m.conC 5 (by decide)),Z289,Z289⟩,⟨Z1028,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨Z1615,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1615,Z1615⟩,⟨bk45.2.1.2.1.2.2,(zp false [33,54] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z393,(zb 23 3 (by decide)),Z393,Z393⟩,⟨Z1157,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1157,Z1157⟩,⟨Z1884,(R (R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1884,Z1884⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zb 44 2 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1278,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1278,Z1278⟩,⟨Z2048,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z2048,Z2048⟩,⟨(R Z2756 u56 56),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 53 1 [49,37,21] (by decide)),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.1⟩,⟨(R u92 Z594 92),(zb 47 1 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1287,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u78 78) u126 126),Z1287,Z1287⟩,⟨Z2054,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2054,Z2054⟩⟩,⟨⟨Z152,bk107.2.2.2.2.2.1,Z152,Z152⟩,⟨Z895,(zp true [19,22] [16] 1 0 (by decide)),Z895,Z895⟩,⟨(R (R u92 Z1461 92) u96 96),(R (zp true [19,25,31] [] 0 0 (by decide)) u96 96),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨(R Z297 u78 78),(zb 3 2 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1033 92),(zp true [7,19,21] [] 0 0 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1620 u96 96),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨bk109.2.1.2.2.2.2,(zp false [53,54] [40] 1 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z399,(zb 24 3 (by decide)),Z399,Z399⟩,⟨Z1162,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1162,Z1162⟩,⟨Z1889,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z1889,Z1889⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zu 54 1 [50,62,38] (by decide)),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.2⟩,⟨bk109.1.1.1.2.1,(zb 53 2 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u94 (R u92 Z1334 92) 94),(zp true [14,25,26] [] 0 0 (by decide)),(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,⟨Z2086,(zp false [3,17] [46] 0 1 (by decide)),Z2086,Z2086⟩⟩,⟨⟨Z176,bk45.2.2.2.2.1.2,Z176,Z176⟩,⟨Z928,(zp true [28,47] [32] 0 1 (by decide)),Z928,Z928⟩,⟨(R u94 Z1496 94),(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨bk43.2.2.1.1.1,(zp false [17,18] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z331,(zb 8 0 (by decide)),Z331,Z331⟩,⟨Z1083,(zp true [7,22,59] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1755,(zp true [25,35,41] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2483,(zp false [3,9,39] [] 0 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨Z455,(zb 30 0 (by decide)),Z455,Z455⟩,⟨Z1187,(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1187,Z1187⟩,⟨Z1965,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1965,Z1965⟩,⟨Z2626,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zl 56 1 [57,58,60,40,24] (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R Z747 u16 16),(zb 59 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1353,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1353,Z1353⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z983,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z983,Z983⟩,⟨(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126),(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126)⟩,⟨bk45.1.2.2.1.2.2,(zp false [18,39] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z354,(zb 14 1 (by decide)),Z354,Z354⟩,⟨Z1114,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1114,Z1114⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,18,24] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z505,(zb 35 1 (by decide)),Z505,Z505⟩,⟨Z1207,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z1991,(R (R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u96 96) u120 120) u126 126),Z1991,Z1991⟩,⟨(R Z2675 u120 120),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126),(zp false [18,24,51] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z812,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z812,Z812⟩,⟨(R u92 Z1394 92),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2205,(zp false [9,17] [40] 1 0 (by decide)),Z2205,Z2205⟩⟩,⟨⟨Z262,(zb 0 0 (by decide)),Z262,Z262⟩,⟨Z1016,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),Z1016,Z1016⟩,⟨Z1589,(zp true [22,28,41] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.1.2.1.2.2.1,(zp false [24,39] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z382,(zb 18 5 (by decide)),Z382,Z382⟩,⟨(R u94 Z1141 94),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1864,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1864,Z1864⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 41 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2026,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2026,Z2026⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u120 120) u126 126),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.2⟩,⟨(R u92 Z603 92),(zb 47 5 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1301,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1301,Z1301⟩,⟨Z2062,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2062,Z2062⟩⟩,⟨⟨Z160,(R u64 (zu 59 0 [57,63,51] (by decide)) 64),Z160,Z160⟩,⟨Z899,(zp true [22,47] [32] 0 1 (by decide)),Z899,Z899⟩,⟨(R (R u92 Z1465 92) u96 96),(zp true [19,26,38] [] 0 0 (by decide)),(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z305,(zb 5 2 (by decide)),Z305,Z305⟩,⟨Z1045,(zp true [7,19,38] [] 0 0 (by decide)),Z1045,Z1045⟩,⟨Z1624,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1624,Z1624⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z403,(zb 25 1 (by decide)),Z403,Z403⟩,⟨Z1175,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1175,Z1175⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.1.2.1.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.2⟩,⟨bk109.1.1.1.2.2.1,(zb 54 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u94 Z1338 94),(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R Z2096 u120 120),(zp false [3,24] [40] 1 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z186,bk109.2.2.1.2.2.1,Z186,Z186⟩,⟨Z932,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z932,Z932⟩,⟨(R u94 Z1500 94),(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨bk107.2.1.2.1.1,(zp false [17,30] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z336,(zb 11 0 (by decide)),Z336,Z336⟩,⟨Z1093,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z1093,Z1093⟩,⟨Z1772,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1772,Z1772⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z471,(zb 31 2 (by decide)),Z471,Z471⟩,⟨Z1191,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨Z1975,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z1975,Z1975⟩,⟨(R Z2650 u56 56),(zp false [6,17,30] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zu 57 0 [59,41,25] (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z753,(m.conC 1 (by decide)),Z753,Z753⟩,⟨Z1373,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1373,Z1373⟩,⟨Z2175,(zp false [6,18] [40] 1 0 (by decide)),Z2175,Z2175⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R u64 (zu 63 0 [62,61,59] (by decide)) 64),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z988,(zp true [41,62] [32] 0 1 (by decide)),Z988,Z988⟩,⟨Z1575,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1575,Z1575⟩,⟨bk45.1.2.1.2.2.1,(zp false [18,57] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z360,(zb 14 5 (by decide)),Z360,Z360⟩,⟨(R u94 Z1126 94),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1833,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1833,Z1833⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z509,(zb 37 0 (by decide)),Z509,Z509⟩,⟨Z1218,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1218,Z1218⟩,⟨Z1995,(zp true [35,37,41] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨(R Z2679 u120 120),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.sepC 58 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R (R Z827 u78 78) u96 96),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1412,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1412,Z1412⟩,⟨bk43.2.1.1.1.1,(zp false [9,30] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨Z268,(zb 0 2 (by decide)),Z268,Z268⟩,⟨Z1021,(zp true [7,11,41] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1594,(zp true [22,28,62] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨(R u109 Z2328 109),(zp false [24,57] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z386,(zb 20 3 (by decide)),Z386,Z386⟩,⟨Z1150,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1150,Z1150⟩,⟨Z1873,(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1873,Z1873⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 41 4 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1255,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1255,Z1255⟩,⟨Z2034,(zp true [37,59,62] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨Z2731,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2731,Z2731⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zu 54 0 [52,62,38] (by decide)),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.1⟩,⟨(R u92 Z610 92),(zb 48 4 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1306,(zp true [14,19,38] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R Z2074 u56 56),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z2074 u56 56),(R Z2074 u56 56)⟩⟩,⟨⟨Z164,(R u92 (zu 59 1 [58,51,27] (by decide)) 92),Z164,Z164⟩,⟨Z907,(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),Z907,Z907⟩,⟨Z1479,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1479,Z1479⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z310,(zb 6 1 (by decide)),Z310,Z310⟩,⟨Z1064,(zp true [7,19,59] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,5,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 26 0 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1179,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1179,Z1179⟩,⟨Z1939,(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1939,Z1939⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩⟩,⟨⟨⟨Z35,(zl 54 1 [52,50,62,38,22] (by decide)),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z35⟩,⟨(R (R Z692 u16 16) u30 30),(m.conC 9 (by decide)),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u94 (R u92 Z1345 92) 94),(zp true [14,26,59] [] 0 0 (by decide)),(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,⟨(R Z2101 u120 120),(zp false [3,51] [40] 1 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z191,(R u64 (zu 61 0 [63,57,53] (by decide)) 64),Z191,Z191⟩,⟨Z941,(R (R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u96 96) u120 120),Z941,Z941⟩,⟨Z1507,(R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1507,Z1507⟩,⟨bk107.2.1.1.2.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z346,(zb 11 5 (by decide)),Z346,Z346⟩,⟨Z1098,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1098,Z1098⟩,⟨Z1779,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1779,Z1779⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z483,(zb 33 0 (by decide)),Z483,Z483⟩,⟨Z1195,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1195,Z1195⟩,⟨Z1982,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1982,Z1982⟩,⟨(R Z2654 u56 56),(zp false [6,20,30] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zl 57 0 [56,61,49,41,25] (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z767,(zb 62 0 (by decide)),Z767,Z767⟩,⟨(R Z1383 u28 28),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2179,(zp false [6,33] [40] 1 0 (by decide)),Z2179,Z2179⟩⟩,⟨⟨Z244,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),Z244,Z244⟩,⟨Z993,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z993,Z993⟩,⟨Z1579,(zp true [22,25,41] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.1.2.2.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z369,(zb 17 3 (by decide)),Z369,Z369⟩,⟨Z1131,(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1131,Z1131⟩,⟨Z1847,(R (R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1847,Z1847⟩,⟨bk113.1.2.1.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 38 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1225 u56 56),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2012,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z2012,Z2012⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,17,18] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,bk43.2.2.1.2.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u92 Z1447 92),(zp true [19,22,25] [] 0 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,54] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z276,(zb 0 4 (by decide)),Z276,Z276⟩,⟨Z1025,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1612,(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),Z1612,Z1612⟩,⟨bk45.2.1.2.2.2.2,(zp false [30,57] [40] 1 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z390,(zb 23 0 (by decide)),Z390,Z390⟩,⟨Z1154,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1154,Z1154⟩,⟨Z1879,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1879,Z1879⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z565,(zb 42 3 (by decide)),Z565,Z565⟩,⟨Z1270,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u96 96) u126 126),Z1270,Z1270⟩,⟨Z2043,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2043,Z2043⟩,⟨Z2751,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2751,Z2751⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.1⟩,⟨bk45.1.1.1.2.1,(zb 51 2 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1317,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1317,Z1317⟩,⟨Z2079,(zp false [20] [40,46] 1 0 (by decide)),Z2079,Z2079⟩⟩,⟨⟨Z172,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128),Z172,Z172⟩,⟨Z923,(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),Z923,Z923⟩,⟨(R Z1490 u30 30),(zp true [19,35,41] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨Z323,(zb 7 1 (by decide)),Z323,Z323⟩,⟨Z1070,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z1070,Z1070⟩,⟨Z1731,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨(R Z2457 u16 16),(zp false [3,6,39] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 28 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1183,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1183,Z1183⟩,⟨Z1956,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1956,Z1956⟩,⟨bk113.2.1.1.2.1,(zp false [5,23,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,bk113.2.2.2.1.2.1,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.1⟩,⟨(R (R Z697 u16 16) u30 30),(zb 57 4 (by decide)),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u92 Z1349 92),(zp true [14,28,59] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,57] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zl 62 0 [60,58,54,46,30] (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z959,(R (R (zp true [35,55] [16] 1 0 (by decide)) u56 56) u120 120),Z959,Z959⟩,⟨(R (R (R u94 Z1567 94) u96 96) u126 126),(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R u94 Z1567 94) u96 96) u126 126),(R (R (R u94 Z1567 94) u96 96) u126 126)⟩,⟨bk45.1.2.2.2.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z350,(zb 13 3 (by decide)),Z350,Z350⟩,⟨Z1105,(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1105,Z1105⟩,⟨Z1784,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1784,Z1784⟩,⟨bk49.1.1.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z495,(zb 33 4 (by decide)),Z495,Z495⟩,⟨Z1200,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z1200,Z1200⟩,⟨Z1987,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1987,Z1987⟩,⟨Z2668,(zp false [6,30,54] [] 0 0 (by decide)),Z2668,Z2668⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zu 57 1 [59,41,25] (by decide)),(zp false [18,23,33] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z775,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z775,Z775⟩,⟨(R u92 Z1389 92),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2201,(zp false [6,54] [40] 1 0 (by decide)),Z2201,Z2201⟩⟩,⟨⟨Z256,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),Z256,Z256⟩,⟨Z1001,(R (R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120) u126 126),Z1001,Z1001⟩,⟨Z1584,(zp true [22,26,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.2.1.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 18 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1137,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1137,Z1137⟩,⟨Z1856,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2521 113),(zp false [3,24,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zb 38 4 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1239,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1239,Z1239⟩,⟨Z2020,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z2020,Z2020⟩,⟨bk113.2.2.1.2.1,(zp false [9,18,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z141,bk107.2.2.2.1.2.1,(zp false [23,39,51] [] 0 0 (by decide)),Z141⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [14,55] [32] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u92 Z1454 92),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,17] [46] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z292,(m.conC 10 (by decide)),Z292,Z292⟩,⟨(R u92 Z1029 92),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u78 78) u126 126),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1616,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),Z1616,Z1616⟩,⟨bk45.2.1.2.1.2.1,(zp false [33,57] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z394,(zb 23 4 (by decide)),Z394,Z394⟩,⟨Z1158,(zp true [11,28,59] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1885,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z589 u28 28),(zb 44 4 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1279,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1279,Z1279⟩,⟨Z2049,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2049,Z2049⟩,⟨(R Z2757 u56 56),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120) u126 126),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.2.1⟩,⟨(R u92 Z597 92),(zb 47 2 (by decide)),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1292,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1292,Z1292⟩,⟨Z2056,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2056,Z2056⟩⟩,⟨⟨Z154,bk107.2.2.1.2.2.1,Z154,Z154⟩,⟨Z896,(zp true [19,28] [32] 0 1 (by decide)),Z896,Z896⟩,⟨(R (R u92 Z1462 92) u96 96),(zp true [19,25,37] [] 0 0 (by decide)),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨bk107.1.2.2.1.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 3 4 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1035 92),(zp true [7,19,28] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z1621 u96 96),(zp true [22,47,59] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk109.2.1.2.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z400,(zb 24 4 (by decide)),Z400,Z400⟩,⟨Z1164,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1164,Z1164⟩,⟨Z1890,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1890,Z1890⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zu 54 1 [50,62,22] (by decide)),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.2⟩,⟨bk109.1.1.1.1.2,(zb 53 4 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1335 92),(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2088,(zp false [3,18] [40] 1 0 (by decide)),Z2088,Z2088⟩⟩,⟨⟨Z178,bk109.2.2.2.2.2.2,Z178,Z178⟩,⟨Z929,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),Z929,Z929⟩,⟨(R u94 Z1497 94),(zp true [19,41,62] [] 0 0 (by decide)),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨bk107.2.1.2.1.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z333,(zb 9 0 (by decide)),Z333,Z333⟩,⟨Z1089,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z1089,Z1089⟩,⟨Z1756,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1756,Z1756⟩,⟨(R Z2484 u128 128),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z459,(m.conC 5 (by decide)),Z459,Z459⟩,⟨Z1188,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1188,Z1188⟩,⟨Z1967,(R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1967,Z1967⟩,⟨Z2628,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.sepC 57 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R Z748 u16 16),(m.conC 8 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1360,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1360,Z1360⟩,⟨Z2155,(zp false [5,57] [40] 1 0 (by decide)),Z2155,Z2155⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z984,(zp true [41,47] [32] 0 1 (by decide)),Z984,Z984⟩,⟨Z1572,(zp true [21,37,41] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.1.1.1.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩⟩,⟨⟨Z356,(zb 14 2 (by decide)),Z356,Z356⟩,⟨(R u94 Z1123 94),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨bk107.1.1.2.2.1.1,(zp true [26,28,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,18,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R Z506 u78 78),(zb 35 2 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1209,(R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1209,Z1209⟩,⟨Z1992,(R (R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1992,Z1992⟩,⟨(R Z2676 u120 120),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zl 57 1 [56,59,49,41,25] (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk1.2.1.1.2.1.1⟩,⟨Z821,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),Z821,Z821⟩,⟨(R u92 Z1395 92),(zp true [14,47,59] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2206,(zp false [9,18] [40] 1 0 (by decide)),Z2206,Z2206⟩⟩,⟨⟨Z263,(m.conC 0 (by decide)),Z263,Z263⟩,⟨(R u92 Z1017 92),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1590,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1590,Z1590⟩,⟨bk109.1.2.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z383,(zb 20 0 (by decide)),Z383,Z383⟩,⟨Z1144,(zp true [11,14,59] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1866,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1866,Z1866⟩,⟨bk49.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 41 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1252 u96 96) u120 120),(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2028,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2028,Z2028⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.1⟩,⟨(R u92 Z605 92),(zb 48 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1302,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u126 126),Z1302,Z1302⟩,⟨Z2064,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),Z2064,Z2064⟩⟩,⟨⟨Z161,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28),Z161,Z161⟩,⟨Z904,(R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u120 120),Z904,Z904⟩,⟨Z1466,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2241 107),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z307,(zb 5 4 (by decide)),Z307,Z307⟩,⟨Z1056,(zp true [7,19,41] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨(R u64 Z1634 64),(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,5,18] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z404,(zb 25 2 (by decide)),Z404,Z404⟩,⟨Z1176,(zp true [11,37,41] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨bk109.1.1.2.2.1,(zp true [28,47,59] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.1.2.1.1,(zp false [5,18,23] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120),(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.2⟩,⟨(R Z665 u78 78),(zb 54 2 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1339 94),(zp true [14,26,28] [] 0 0 (by decide)),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R Z2098 u120 120),(zp false [3,30] [40] 1 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z188,bk109.2.2.1.2.1,Z188,Z188⟩,⟨Z933,(R (R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u96 96) u120 120),Z933,Z933⟩,⟨(R u94 Z1501 94),(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨bk107.2.1.2.2.2.1,(zp false [17,33] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z340,(zb 11 1 (by decide)),Z340,Z340⟩,⟨Z1094,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1094,Z1094⟩,⟨Z1774,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1774,Z1774⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z472,(zb 31 3 (by decide)),Z472,Z472⟩,⟨Z1192,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨Z1976,(R (R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1976,Z1976⟩,⟨(R Z2651 u56 56),(zp false [6,18,23] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zu 57 0 [61,41,25] (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z756,(zb 61 1 (by decide)),Z756,Z756⟩,⟨Z1374,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1374,Z1374⟩,⟨Z2176,(zp false [6,20] [40] 1 0 (by decide)),Z2176,Z2176⟩⟩,⟨⟨bk65.2.2.2.1.1,(R u64 (zu 63 0 [62,61,47] (by decide)) 64),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z989,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),Z989,Z989⟩,⟨Z1576,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1576,Z1576⟩,⟨bk45.1.2.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z363,(zb 17 0 (by decide)),Z363,Z363⟩,⟨Z1128,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1128,Z1128⟩,⟨Z1837,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1837,Z1837⟩,⟨bk113.1.1.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R Z510 u78 78),(zb 37 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1222,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1222,Z1222⟩,⟨Z1996,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1996,Z1996⟩,⟨(R Z2680 u120 120),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,bk43.2.2.2.1.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R Z828 u96 96),(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u92 Z1441 92),(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,33] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨Z270,(m.conC 2 (by decide)),Z270,Z270⟩,⟨Z1022,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z1022,Z1022⟩,⟨Z1596,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),Z1596,Z1596⟩,⟨Z2329,(zp false [30,51] [40] 1 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z387,(zb 20 4 (by decide)),Z387,Z387⟩,⟨Z1151,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1151,Z1151⟩,⟨Z1875,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1875,Z1875⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,6,23] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 41 5 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1258,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1258,Z1258⟩,⟨Z2035,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2035,Z2035⟩,⟨Z2734,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zu 54 0 [62,38,22] (by decide)),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u1 Z18 1)⟩,⟨Z613,(zb 48 5 (by decide)),Z613,Z613⟩,⟨Z1307,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1307,Z1307⟩,⟨(R Z2075 u56 56),(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z2075 u56 56),(R Z2075 u56 56)⟩⟩,⟨⟨Z165,(R u92 (zu 59 1 [57,51,27] (by decide)) 92),Z165,Z165⟩,⟨Z908,(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u120 120),Z908,Z908⟩,⟨Z1483,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1483,Z1483⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z318,(zb 6 4 (by decide)),Z318,Z318⟩,⟨Z1065,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 26 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1180,(zp true [11,41,47] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1943,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1943,Z1943⟩,⟨bk113.2.1.2.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.sepC 56 (by decide)),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.2⟩,⟨(R Z693 u16 16),(zb 57 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u94 (R u92 Z1346 92) 94),(zp true [14,26,62] [] 0 0 (by decide)),(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,⟨Z2102,(zp false [3,51] [46] 0 1 (by decide)),Z2102,Z2102⟩⟩,⟨⟨Z192,(R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30),Z192,Z192⟩,⟨Z953,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z953,Z953⟩,⟨Z1518,(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),Z1518,Z1518⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z347,(zb 13 0 (by decide)),Z347,Z347⟩,⟨Z1099,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),Z1099,Z1099⟩,⟨Z1780,(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1780,Z1780⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z484,(zb 33 1 (by decide)),Z484,Z484⟩,⟨Z1196,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1196,Z1196⟩,⟨Z1983,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1983,Z1983⟩,⟨Z2662,(zp false [6,23,30] [] 0 0 (by decide)),Z2662,Z2662⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zu 57 1 [56,59,41] (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z772,(m.conC 6 (by decide)),Z772,Z772⟩,⟨(R Z1385 u28 28),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2180,(zp false [6,39] [40] 1 0 (by decide)),Z2180,Z2180⟩⟩,⟨⟨Z247,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),Z247,Z247⟩,⟨Z995,(zp true [47,62] [32] 0 1 (by decide)),Z995,Z995⟩,⟨Z1580,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1580,Z1580⟩,⟨bk109.1.2.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z372,(zb 17 4 (by decide)),Z372,Z372⟩,⟨(R u94 Z1132 94),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1849,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1849,Z1849⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zb 38 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R Z1227 u56 56),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2015,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2015,Z2015⟩,⟨bk49.2.2.1.2.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,bk107.2.2.2.2.1.1,(zp false [23,30,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u92 Z1448 92),(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,57] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z283,(m.conC 4 (by decide)),Z283,Z283⟩,⟨(R u92 Z1026 92),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1613,(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1613,Z1613⟩,⟨bk45.2.1.2.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z391,(zb 23 1 (by decide)),Z391,Z391⟩,⟨Z1155,(zp true [11,26,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1880,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1880,Z1880⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zb 44 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1275,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1275,Z1275⟩,⟨Z2044,(R (R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2044,Z2044⟩,⟨Z2754,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z2754,Z2754⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.1⟩,⟨bk45.1.1.1.1.2.2,(zb 51 4 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1327,(zp true [14,22,38] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2080,(zp false [3,6] [40] 1 0 (by decide)),Z2080,Z2080⟩⟩,⟨⟨Z173,(m.sepC 60 (by decide)),Z173,Z173⟩,⟨Z924,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z924,Z924⟩,⟨(R u94 Z1493 94),(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z324,(zb 7 2 (by decide)),Z324,Z324⟩,⟨Z1071,(zp true [7,21,37] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1742,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1742,Z1742⟩,⟨Z2476,(zp false [3,6,51] [] 0 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 28 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1184,(zp true [11,47,59] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1959,(R (R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1959,Z1959⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,bk113.2.2.2.2.2.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.1⟩,⟨Z724,(zb 57 5 (by decide)),Z724,Z724⟩,⟨(R u94 Z1350 94),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,9] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zu 62 1 [60,58,30] (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z960,(R (R (zp true [37,55] [16] 1 0 (by decide)) u56 56) u120 120),Z960,Z960⟩,⟨(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126),(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126)⟩,⟨bk45.1.2.2.2.2.1,(zp false [18,24] [40] 1 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩⟩,⟨⟨Z351,(zb 13 4 (by decide)),Z351,Z351⟩,⟨Z1107,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z1107,Z1107⟩,⟨bk43.1.1.2.1.2.2,(zp true [26,28,37] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z499,(zb 33 5 (by decide)),Z499,Z499⟩,⟨Z1201,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1201,Z1201⟩,⟨Z1988,(R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1988,Z1988⟩,⟨Z2669,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩⟩⟩,⟨⟨⟨Z87,(zu 57 1 [49,41,25] (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),Z87⟩,⟨Z776,(zp true [11,47] [32] 0 1 (by decide)),Z776,Z776⟩,⟨(R u92 Z1390 92),(zp true [14,41,59] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2202,(zp false [6,57] [40] 1 0 (by decide)),Z2202,Z2202⟩⟩,⟨⟨Z257,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),Z257,Z257⟩,⟨Z1002,(R (R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120) u126 126),Z1002,Z1002⟩,⟨Z1585,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z1585,Z1585⟩,⟨bk109.2.1.1.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨(R Z379 u16 16),(zb 18 2 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u94 Z1138 94),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1858,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1858,Z1858⟩,⟨Z2522,(zp false [3,30,39] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 38 5 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1248 u96 96),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2021,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2021,Z2021⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩⟩,⟨⟨⟨Z146,bk107.2.2.2.1.1,Z146,Z146⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u92 Z1455 92),(zp true [19,22,59] [] 0 0 (by decide)),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨(R Z294 u78 78),(m.conC 11 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1030 92),(zp true [7,14,21] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1617,(zp true [22,35,37] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk45.2.1.2.1.1,(zp false [51,53] [40] 1 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z395,(zb 24 0 (by decide)),Z395,Z395⟩,⟨Z1159,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1159,Z1159⟩,⟨Z1886,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1886,Z1886⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zb 44 5 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1280,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1280,Z1280⟩,⟨Z2050,(zp true [41,47,59] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2759,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z2759,Z2759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120) u126 126),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.2⟩,⟨(R u92 Z599 92),(zb 47 4 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1293,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1293,Z1293⟩,⟨Z2058,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2058,Z2058⟩⟩,⟨⟨Z158,(zl 58 1 [59,56,62,50,26] (by decide)),Z158,Z158⟩,⟨Z897,(zp true [19,41] [16] 1 0 (by decide)),Z897,Z897⟩,⟨(R u92 Z1463 92),(zp true [19,25,41] [] 0 0 (by decide)),(R u92 Z1463 92),(R u92 Z1463 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨(R Z299 u78 78),(zb 3 5 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1038,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z1038,Z1038⟩,⟨(R Z1622 u96 96),(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [54,57] [40] 1 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z401,(zb 24 5 (by decide)),Z401,Z401⟩,⟨Z1167,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1167,Z1167⟩,⟨bk45.1.1.2.2.1,(zp true [28,38,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2575,(zp false [5,17,20] [] 0 0 (by decide)),Z2575,Z2575⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zu 54 1 [62,38,22] (by decide)),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.1⟩,⟨bk109.1.1.1.1.1,(zb 53 5 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1336 92),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2090,(zp false [3,20] [40] 1 0 (by decide)),Z2090,Z2090⟩⟩,⟨⟨Z179,bk109.2.2.2.2.2.1,Z179,Z179⟩,⟨Z930,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),Z930,Z930⟩,⟨(R u94 Z1498 94),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z334,(zb 9 3 (by decide)),Z334,Z334⟩,⟨Z1090,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1090,Z1090⟩,⟨Z1768,(zp true [25,37,41] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R Z2485 u128 128),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z460,(zb 31 0 (by decide)),Z460,Z460⟩,⟨Z1189,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1189,Z1189⟩,⟨Z1969,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z1969,Z1969⟩,⟨Z2648,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zu 57 0 [59,61,41] (by decide)),(zp false [17,18,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R Z749 u16 16),(zb 59 5 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1371,(R (R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1371,Z1371⟩,⟨Z2171,(zp false [6,9] [40] 1 0 (by decide)),Z2171,Z2171⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z985,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),Z985,Z985⟩,⟨Z1573,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1573,Z1573⟩,⟨bk45.1.2.2.1.1,(zp false [18,53] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z357,(zb 14 3 (by decide)),Z357,Z357⟩,⟨Z1124,(zp true [7,37,59] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z507 u78 78),(zb 35 3 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1213,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨Z1993,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z1993,Z1993⟩,⟨(R Z2677 u120 120),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126),(zp false [18,30,51] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R (R Z824 u78 78) u96 96),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1397,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1397,Z1397⟩,⟨bk43.1.2.2.2.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩⟩,⟨⟨Z265,(zb 0 1 (by decide)),Z265,Z265⟩,⟨Z1018,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z1018,Z1018⟩,⟨Z1591,(zp true [22,28,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.1.2.1.1.2,(zp false [24,53] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z384,(zb 20 1 (by decide)),Z384,Z384⟩,⟨Z1148,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1148,Z1148⟩,⟨Z1869,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1869,Z1869⟩,⟨bk49.1.2.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 41 2 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u126 126),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2029,(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2029,Z2029⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u120 120) u126 126),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk1.1.1.2.2.2.1⟩,⟨(R u92 Z607 92),(zb 48 1 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1304,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u78 78) u126 126),Z1304,Z1304⟩,⟨Z2067,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2067,Z2067⟩⟩,⟨⟨Z162,(zu 59 1 [58,57,51] (by decide)),Z162,Z162⟩,⟨Z905,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),Z905,Z905⟩,⟨Z1477,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1477,Z1477⟩,⟨Z2242,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Z2242,Z2242⟩⟩,⟨⟨Z308,(zb 5 5 (by decide)),Z308,Z308⟩,⟨Z1057,(zp true [7,19,47] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,5,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z405,(zb 25 4 (by decide)),Z405,Z405⟩,⟨Z1177,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1177,Z1177⟩,⟨bk109.1.1.2.1.2,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,18,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.1⟩,⟨Z676,(m.conC 3 (by decide)),Z676,Z676⟩,⟨(R u94 Z1340 94),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R Z2099 u120 120),(zp false [3,39] [40] 1 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z189,(R u64 (zu 61 0 [60,63,53] (by decide)) 64),Z189,Z189⟩,⟨Z934,(R (R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u96 96) u120 120),Z934,Z934⟩,⟨Z1503,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1503,Z1503⟩,⟨bk107.2.1.2.2.2.2,(zp false [17,39] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩⟩,⟨⟨Z341,(zb 11 2 (by decide)),Z341,Z341⟩,⟨Z1095,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z1095,Z1095⟩,⟨Z1775,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1775,Z1775⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z475,(zb 31 4 (by decide)),Z475,Z475⟩,⟨Z1193,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1193,Z1193⟩,⟨Z1979,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1979,Z1979⟩,⟨Z2652,(zp false [6,18,30] [] 0 0 (by decide)),Z2652,Z2652⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zl 57 0 [56,59,61,49,25] (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z758,(m.conC 7 (by decide)),Z758,Z758⟩,⟨(R Z1381 u28 28),(zp true [14,35,41] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2177,(zp false [6,24] [40] 1 0 (by decide)),Z2177,Z2177⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R u64 (zu 63 0 [62,61,31] (by decide)) 64),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z990,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),Z990,Z990⟩,⟨Z1577,(R (R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1577,Z1577⟩,⟨bk45.2.1.1.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z365,(zb 17 1 (by decide)),Z365,Z365⟩,⟨(R u94 Z1129 94),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1840,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1840,Z1840⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z511 u78 78),(zb 37 3 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1223 u56 56),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2003,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2003,Z2003⟩,⟨Z2681,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,bk43.2.2.1.2.2.2,(zp false [20,23,24] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R (R Z829 u78 78) u96 96),(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u92 Z1442 92),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk43.1.2.2.1.2.1,(zp false [9,51] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨Z272,(zb 0 3 (by decide)),Z272,Z272⟩,⟨(R u92 Z1023 92),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1610,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1610,Z1610⟩,⟨bk45.2.2.1.1.1,(zp false [30,53] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z388,(zb 20 5 (by decide)),Z388,Z388⟩,⟨Z1152,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z1152,Z1152⟩,⟨Z1876,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1876,Z1876⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,6,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 42 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1260,(R (R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u96 96) u120 120),Z1260,Z1260⟩,⟨Z2038,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2038,Z2038⟩,⟨Z2742,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z2742,Z2742⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.1⟩,⟨Z618,(zb 51 0 (by decide)),Z618,Z618⟩,⟨Z1315,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1315,Z1315⟩,⟨Z2076,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z2076,Z2076⟩⟩,⟨⟨Z166,(R u92 (zu 59 1 [57,43,27] (by decide)) 92),Z166,Z166⟩,⟨Z920,(R (zp true [25,61] [32] 0 1 (by decide)) u126 126),Z920,Z920⟩,⟨Z1484,(R (R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1484,Z1484⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z320,(zb 6 5 (by decide)),Z320,Z320⟩,⟨Z1067,(zp true [7,19,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,6,18] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z429,(zb 26 2 (by decide)),Z429,Z429⟩,⟨Z1181,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1181,Z1181⟩,⟨Z1949,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1949,Z1949⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,23,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,bk49.2.2.2.1.1,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.2.1⟩,⟨(R (R Z694 u16 16) u30 30),(zb 57 2 (by decide)),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u92 Z1347 92),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩⟩,⟨⟨Z193,(m.sepC 62 (by decide)),Z193,Z193⟩,⟨Z957,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),Z957,Z957⟩,⟨(R u94 Z1550 94),(zp true [21,25,37] [] 0 0 (by decide)),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨bk107.2.2.1.1.1,(zp false [17,54] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z348,(zb 13 1 (by decide)),Z348,Z348⟩,⟨Z1101,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z1101,Z1101⟩,⟨Z1781,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1781,Z1781⟩,⟨bk49.1.1.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z485,(zb 33 2 (by decide)),Z485,Z485⟩,⟨Z1198,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),Z1198,Z1198⟩,⟨Z1985,(R (R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1985,Z1985⟩,⟨Z2663,(zp false [6,23,39] [] 0 0 (by decide)),Z2663,Z2663⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zu 57 1 [59,49,41] (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z773,(zb 63 2 (by decide)),Z773,Z773⟩,⟨(R u92 Z1387 92),(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2198,(zp false [6,51] [40] 1 0 (by decide)),Z2198,Z2198⟩⟩,⟨⟨Z249,(R u64 (zu 63 0 [61,59,47] (by decide)) 64),Z249,Z249⟩,⟨Z996,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),Z996,Z996⟩,⟨Z1581,(R (zp true [22,25,61] [] 0 0 (by decide)) u126 126),Z1581,Z1581⟩,⟨bk109.2.1.1.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨(R Z375 u16 16),(zb 17 5 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u94 Z1135 94),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1850,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1850,Z1850⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 38 2 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1230,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1230,Z1230⟩,⟨Z2017,(R (R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2017,Z2017⟩,⟨bk49.2.2.1.2.1,(zp false [9,18,24] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,bk107.2.2.2.2.1.2,(zp false [23,33,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [14,55] [16] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u92 Z1449 92),(zp true [19,22,38] [] 0 0 (by decide)),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2225 43),(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z285,(zb 0 5 (by decide)),Z285,Z285⟩,⟨Z1027,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1027,Z1027⟩,⟨Z1614,(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),Z1614,Z1614⟩,⟨bk45.2.1.2.2.2.1,(zp false [33,53] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z392,(zb 23 2 (by decide)),Z392,Z392⟩,⟨Z1156,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1156,Z1156⟩,⟨Z1882,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1882,Z1882⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z587 u16 16),(zb 44 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1276,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z2046,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2046,Z2046⟩,⟨(R Z2755 u56 56),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 54 1 [52,62,38] (by decide)),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.2⟩,⟨bk45.1.1.1.1.2.1,(zb 51 5 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2082,(zp false [3,9] [40] 1 0 (by decide)),Z2082,Z2082⟩⟩,⟨⟨Z174,bk45.2.2.2.2.1.1,Z174,Z174⟩,⟨Z925,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),Z925,Z925⟩,⟨(R u94 Z1494 94),(zp true [19,37,41] [] 0 0 (by decide)),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z328,(zb 7 3 (by decide)),Z328,Z328⟩,⟨Z1072,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z1072,Z1072⟩,⟨Z1744,(R (zp true [25,31,62] [] 0 0 (by decide)) u96 96),Z1744,Z1744⟩,⟨Z2479,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 28 4 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1185,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1185,Z1185⟩,⟨Z1962,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1962,Z1962⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,bk113.2.2.2.2.1.2,(zp false [17,18,23] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z741,(m.conC 2 (by decide)),Z741,Z741⟩,⟨(R u94 Z1351 94),(zp true [14,28,62] [] 0 0 (by decide)),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zu 62 1 [58,54,30] (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z962,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z962,Z962⟩,⟨(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126),(zp true [21,35,37] [] 0 0 (by decide)),(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126)⟩,⟨bk45.1.2.2.2.1,(zp false [18,30] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z352,(zb 13 5 (by decide)),Z352,Z352⟩,⟨Z1108,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1108,Z1108⟩,⟨Z1807,(zp true [26,28,41] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨(R u49 Z2505 49),(zp false [3,18,20] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z500,(zb 34 4 (by decide)),Z500,Z500⟩,⟨Z1203,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u126 126),Z1203,Z1203⟩,⟨Z1989,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z1989,Z1989⟩,⟨Z2670,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z2670,Z2670⟩⟩⟩,⟨⟨⟨Z88,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126),(zp false [18,23,51] [] 0 0 (by decide)),Z88⟩,⟨Z808,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Z808,Z808⟩,⟨(R u92 Z1391 92),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2203,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z2203,Z2203⟩⟩,⟨⟨Z258,(R u64 (R (zl 63 0 [62,61,59,55,31] (by decide)) u56 56) 64),Z258,Z258⟩,⟨Z1005,(R (R (zp true [55,62] [16] 0 0 (by decide)) u56 56) u120 120),Z1005,Z1005⟩,⟨Z1586,(zp true [22,26,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk109.1.2.1.2.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z380,(zb 18 3 (by decide)),Z380,Z380⟩,⟨(R u94 Z1139 94),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1859,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1859,Z1859⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 39 2 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R Z1249 u96 96) u120 120),(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨Z2022,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2022,Z2022⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩⟩,⟨⟨⟨Z148,bk107.2.2.1.2.2.2,Z148,Z148⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u92 Z1459 92),(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 2 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1031,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z1031,Z1031⟩,⟨Z1618,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1618,Z1618⟩,⟨bk45.2.2.1.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨Z396,(zb 24 1 (by decide)),Z396,Z396⟩,⟨Z1160,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1160,Z1160⟩,⟨Z1887,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1887,Z1887⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(m.conC 4 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1281,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1281,Z1281⟩,⟨Z2051,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2051,Z2051⟩,⟨(R Z2760 u56 56),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
