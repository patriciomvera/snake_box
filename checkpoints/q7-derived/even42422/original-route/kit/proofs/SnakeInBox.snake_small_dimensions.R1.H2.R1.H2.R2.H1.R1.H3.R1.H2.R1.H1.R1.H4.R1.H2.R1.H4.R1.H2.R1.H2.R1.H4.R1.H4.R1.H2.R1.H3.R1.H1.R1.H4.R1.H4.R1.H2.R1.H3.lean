import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s32884 : Store4 := (node (node (node (node (node (node (lf 34309) (lf 197939) (lf 34309) (lf 34309)) (node (lf 7661178377) (lf 8950869717981208) (lf 7661178377) (lf 7661178377)) (node (lf 5984586550283113484) (lf 16521161138260) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 33483510501) (lf 8174200843947022) (lf 33483510501) (lf 33483510501))) (node (node (lf 27022135943) (lf 207203) (lf 27022135943) (lf 27022135943)) (node (lf 44912271) (lf 14177451154462) (lf 44912271) (lf 44912271)) (node (lf 16520780028104) (lf 15349987703844) (lf 16520780028104) (lf 16520780028104)) (node (lf 66969319) (lf 14316510158890) (lf 66969319) (lf 66969319))) (node (node (lf 9716662359303172) (lf 14039999596062) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 6697699689188502) (lf 14043220836406) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 47699) (lf 34401751048) (lf 47699) (lf 47699)) (node (lf 66974455) (lf 7330053738222628) (lf 66974455) (lf 66974455))) (node (node (lf 42284685) (lf 16520106008652) (lf 42284685) (lf 42284685)) (node (lf 30789700229) (lf 66649212) (lf 30789700229) (lf 30789700229)) (node (lf 124645) (lf 6203738284902412) (lf 124645) (lf 124645)) (node (lf 34559353569) (lf 8317830188539960) (lf 34559353569) (lf 34559353569)))) (node (node (node (lf 99987) (lf 219457) (lf 99987) (lf 99987)) (node (lf 24874667685) (lf 17475181279256) (lf 24874667685) (lf 24874667685)) (node (lf 8318658068976780) (lf 29972568076) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 29153899) (lf 11291507836948) (lf 29153899) (lf 29153899))) (node (node (lf 53287563) (lf 215409) (lf 53287563) (lf 53287563)) (node (lf 33329) (lf 44073000) (lf 33329) (lf 33329)) (node (lf 7755433910044820) (lf 34415140912) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32409246385) (lf 12668316446770) (lf 32409246385) (lf 32409246385))) (node (node (lf 109205) (lf 24470388790) (lf 109205) (lf 109205)) (node (lf 16255308313) (lf 8952248134058038) (lf 16255308313) (lf 16255308313)) (node (lf 108187) (lf 8315624722817032) (lf 108187) (lf 108187)) (node (lf 13237654558650424) (lf 8317827504185380) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 7821947101064334) (lf 8736602387921944) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 14112034373) (lf 17070110579776) (lf 14112034373) (lf 14112034373)) (node (lf 27576901) (lf 17615039779852) (lf 27576901) (lf 27576901)) (lf 209815))) (node (node (node (lf 51712645) (lf 211277) (lf 51712645) (lf 51712645)) (node (lf 31319216777) (lf 12528183700510) (lf 31319216777) (lf 31319216777)) (node (lf 8389164117101710) (lf 15348102881294) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29678157) (lf 8315626333429780) (lf 29678157) (lf 29678157))) (node (node (lf 20725263) (lf 221561) (lf 20725263) (lf 20725263)) (node (lf 63792787) (lf 17065010298920) (lf 63792787) (lf 63792787)) (node (lf 111255) (lf 11013942417416) (lf 111255) (lf 111255)) (node (lf 34557239985) (lf 16243339876414) (lf 34557239985) (lf 34557239985))) (node (node (lf 48049799) (lf 58769443) (lf 48049799) (lf 48049799)) (node (lf 17062723103) (lf 28506630216) (lf 17062723103) (lf 17062723103)) (node (lf 113357) (lf 8388192490790920) (lf 113357) (lf 113357)) (node (lf 33356411) (lf 17615852953642) (lf 33356411) (lf 33356411))) (node (node (lf 87715) (lf 7893826718952472) (lf 87715) (lf 87715)) (node (lf 28104298121) (lf 8458294947518536) (lf 28104298121) (lf 28104298121)) (node (lf 64342693) (lf 8316587332369420) (lf 64342693) (lf 64342693)) (lf 206101))) (node (node (node (lf 43848327) (lf 210263) (lf 43848327) (lf 43848327)) (node (lf 12864013) (lf 16513910210590) (lf 12864013) (lf 12864013)) (node (lf 29663821) (lf 29977296946) (lf 29663821) (lf 29663821)) (node (lf 17074802255) (lf 16789606033444) (lf 17074802255) (lf 17074802255))) (node (node (lf 21240329) (lf 221567) (lf 21240329) (lf 21240329)) (node (lf 93751) (lf 8952246255009832) (lf 93751) (lf 93751)) (node (lf 25473609) (lf 17611280620552) (lf 25473609) (lf 25473609)) (node (lf 13097123365570644) (lf 16798732839016) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 24872563337) (lf 26886312000) (lf 24872563337) (lf 24872563337)) (node (lf 101059) (lf 54065230) (lf 101059) (lf 101059)) (node (lf 34553049809) (lf 5780426305054732) (lf 34553049809) (lf 34553049809)) (node (lf 34560931575) (lf 7331429738380336) (lf 34560931575) (lf 34560931575))) (node (node (lf 48059047) (lf 15413589082136) (lf 48059047) (lf 48059047)) (node (lf 8177645701662856) (lf 8458845240207436) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 119401) (lf 12665895809038) (lf 119401) (lf 119401)) (lf 202021)))) (node (node (node (node (lf 4650039322884967428) (lf 207155) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6587435529) (lf 14176645848088) (lf 6587435529) (lf 6587435529)) (node (lf 28105348749) (lf 8953353282838624) (lf 28105348749) (lf 28105348749)) (node (lf 31332864681) (lf 8315625528123406) (lf 31332864681) (lf 31332864681))) (node (node (lf 27022144137) (lf 204137) (lf 27022144137) (lf 27022144137)) (node (lf 62738063) (lf 8951420279105566) (lf 62738063) (lf 62738063)) (node (lf 109267) (lf 15349182918694) (lf 109267) (lf 109267)) (node (lf 15195757161) (lf 16790411339818) (lf 15195757161) (lf 15195757161))) (node (node (lf 18977856170500) (lf 16518888349726) (lf 18977856170500) (lf 18977856170500)) (node (lf 8668436978551958) (lf 24460165174) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 42571) (lf 8174062599686152) (lf 42571) (lf 42571)) (node (lf 66973415) (lf 6697147352768548) (lf 66973415) (lf 66973415))) (node (node (lf 42281613) (lf 17484863044704) (lf 42281613) (lf 42281613)) (node (lf 8036632260609156) (lf 15420031537216) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 124647) (lf 6907425731921932) (lf 124647) (lf 124647)) (node (lf 17695061958880) (lf 8390123078604856) (lf 17695061958880) (lf 17695061958880)))) (node (node (node (lf 5509637) (lf 200005) (lf 5509637) (lf 5509637)) (node (lf 23800925833) (lf 7189178004557854) (lf 23800925833) (lf 23800925833)) (node (lf 14919441935) (lf 15348102357004) (lf 14919441935) (lf 14919441935)) (node (lf 65919723) (lf 12253580518420) (lf 65919723) (lf 65919723))) (node (node (lf 44906123) (lf 199029) (lf 44906123) (lf 44906123)) (node (lf 15183667753) (lf 28498241576) (lf 15183667753) (lf 15183667753)) (node (lf 45639) (lf 14527775154232) (lf 45639) (lf 45639)) (node (lf 34557255377) (lf 16241729263666) (lf 34557255377) (lf 34557255377))) (node (node (lf 14430743) (lf 99904) (lf 14430743) (lf 14430743)) (node (lf 65368759) (lf 17479207811126) (lf 65368759) (lf 65368759)) (node (lf 8811378329097370) (lf 6697693350490120) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 34559355625) (lf 8174891259944998) (lf 34559355625) (lf 34559355625))) (node (node (lf 7824008685366414) (lf 11565289984024) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 14114132549) (lf 17070915889216) (lf 14114132549) (lf 14114132549)) (node (lf 28625445) (lf 6908250365648908) (lf 28625445) (lf 28625445)) (lf 200969))) (node (node (node (lf 43330181) (lf 221517) (lf 43330181) (lf 43330181)) (node (lf 8175441434724488) (lf 27421874206) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 21274189) (lf 28361959444) (lf 21274189) (lf 21274189)) (node (lf 6561611630829422668) (lf 8599300335509524) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 54337163) (lf 212349) (lf 54337163) (lf 54337163)) (node (lf 91813) (lf 7472853348814888) (lf 91813) (lf 91813)) (node (lf 114375) (lf 6483563459385352) (lf 114375) (lf 114375)) (node (lf 9023792654426288) (lf 14319999819844) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 7656975881) (lf 62998128) (lf 7656975881) (lf 7656975881)) (node (lf 34275683999) (lf 52492360) (lf 34275683999) (lf 34275683999)) (node (lf 48671) (lf 17623897135112) (lf 48671) (lf 48671)) (node (lf 34157225194) (lf 8316591358901290) (lf 34157225194) (lf 34157225194))) (node (node (lf 26497573) (lf 27420301336) (lf 26497573) (lf 26497573)) (node (lf 31329718981) (lf 7895894745720904) (lf 31329718981) (lf 31329718981)) (node (lf 27577927) (lf 8177086793555980) (lf 27577927) (lf 27577927)) (lf 214297))) (node (node (node (lf 52252295) (lf 207763) (lf 52252295) (lf 52252295)) (node (lf 20630351136780) (lf 7191377027829790) (lf 20630351136780) (lf 20630351136780)) (node (lf 29672017) (lf 29982015556) (lf 29672017) (lf 29672017)) (node (lf 34288819947) (lf 12254388970534) (lf 34288819947) (lf 34288819947))) (node (node (lf 18702438766600) (lf 16513104905752) (lf 18702438766600) (lf 18702438766600)) (node (lf 8470160935) (lf 17477328762920) (lf 8470160935) (lf 8470160935)) (node (lf 23368217) (lf 11428943645704) (lf 23368217) (lf 23368217)) (node (lf 65399525) (lf 34421686380) (lf 65399525) (lf 65399525))) (node (node (lf 7612490269928596) (lf 27691621440) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 11428729413) (lf 33341632596) (lf 11428729413) (lf 11428729413)) (node (lf 9022690991124688) (lf 11428944694284) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 34560929471) (lf 17617733581872) (lf 34560929471) (lf 34560929471))) (node (node (lf 48057991) (lf 17475181248536) (lf 48057991) (lf 48057991)) (node (lf 61709003) (lf 8953350598484044) (lf 61709003) (lf 61709003)) (node (lf 16267907625) (lf 16239308625934) (lf 16267907625) (lf 16267907625)) (lf 197927)))) (node (node (node (node (lf 99973) (lf 219447) (lf 99973) (lf 99973)) (node (lf 14103628297) (lf 8740313239693336) (lf 14103628297) (lf 14103628297)) (node (lf 28105345677) (lf 28361953288) (lf 28105345677) (lf 28105345677)) (node (lf 33481396905) (lf 8316175283941390) (lf 33481396905) (lf 33481396905))) (node (node (lf 13766483841670) (lf 200045) (lf 13766483841670) (lf 13766483841670)) (node (lf 16378902432910) (lf 8953894180286494) (lf 16378902432910) (lf 16378902432910)) (node (lf 109141) (lf 15349989276714) (lf 109141) (lf 109141)) (node (lf 15195230801) (lf 13080364874800) (lf 15195230801) (lf 15195230801))) (node (node (lf 55913107) (lf 26213939230) (lf 55913107) (lf 55913107)) (node (lf 8739122713) (lf 13768355516470) (lf 8739122713) (lf 8739122713)) (node (lf 38427) (lf 6204150064894984) (lf 38427) (lf 38427)) (node (lf 127609) (lf 8597103459721252) (lf 127609) (lf 127609))) (node (node (lf 76429) (lf 6414433812757528) (lf 76429) (lf 76429)) (node (lf 5876288089845695494) (lf 17481623703616) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 120515) (lf 6203875723856908) (lf 120515) (lf 120515)) (node (lf 199939) (lf 17620153180222) (lf 199939) (lf 199939)))) (node (node (node (lf 9705989) (lf 209221) (lf 9705989) (lf 9705989)) (node (lf 24876765861) (lf 11566111019038) (lf 24876765861) (lf 24876765861)) (node (lf 6020685853485730830) (lf 15352397340684) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62772939) (lf 14315164835860) (lf 62772939) (lf 62772939))) (node (node (lf 20191755) (lf 209269) (lf 20191755) (lf 20191755)) (node (lf 63005352) (lf 44103720) (lf 63005352) (lf 63005352)) (node (lf 60999) (lf 16247776925758) (lf 60999) (lf 60999)) (node (lf 32408720081) (lf 13493755480120) (lf 32408720081) (lf 32408720081))) (node (node (lf 40185491) (lf 53516323) (lf 40185491) (lf 40185491)) (node (lf 48583321) (lf 55617600) (lf 48583321) (lf 48583321)) (node (lf 24422989) (lf 17616917786632) (lf 24422989) (lf 24422989)) (node (lf 33481405113) (lf 17620146888742) (lf 33481405113) (lf 33481405113))) (node (node (lf 59064985) (lf 8737289582694424) (lf 59064985) (lf 59064985)) (node (lf 5912387943877872708) (lf 17072526508096) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62247653) (lf 8597100238495756) (lf 62247653) (lf 62247653)) (lf 213265))) (node (node (node (lf 69127) (lf 216399) (lf 69127) (lf 69127)) (node (lf 61691531) (lf 32253730846) (lf 61691531) (lf 61691531)) (node (lf 15192072783) (lf 28363014180) (lf 15192072783) (lf 15192072783)) (node (lf 32274502884) (lf 12254120535076) (lf 32274502884) (lf 32274502884))) (node (node (lf 14177456166022) (lf 219517) (lf 14177456166022) (lf 14177456166022)) (node (lf 94885) (lf 8458290652551208) (lf 94885) (lf 94885)) (node (lf 102039) (lf 8594625800443912) (lf 102039) (lf 102039)) (node (lf 8813030826419378) (lf 34411200580) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 9857679021583380) (lf 65111672) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 21998972989488) (lf 32265789516) (lf 21998972989488) (lf 21998972989488)) (node (lf 114335) (lf 5991120222297100) (lf 114335) (lf 114335)) (node (lf 26130210412636) (lf 17620147937322) (lf 26130210412636) (lf 26130210412636))) (node (node (lf 60115589) (lf 32252157976) (lf 60115589) (lf 60115589)) (node (lf 29180138121) (lf 15420038889544) (lf 29180138121) (lf 29180138121)) (node (lf 62771943) (lf 17623898183692) (lf 62771943) (lf 62771943)) (lf 210207))) (node (node (node (lf 9804452357) (lf 217441) (lf 9804452357) (lf 9804452357)) (node (lf 62743211) (lf 8739489411272734) (lf 62743211) (lf 62743211)) (node (lf 30253883081) (lf 32807665780) (lf 30253883081) (lf 30253883081)) (node (lf 32409243343) (lf 15965240741926) (lf 32409243343) (lf 32409243343))) (node (node (lf 75283) (lf 41436702) (lf 75283) (lf 75283)) (node (lf 24878343847) (lf 27696602166) (lf 24878343847) (lf 24878343847)) (node (lf 65385173) (lf 12665894236168) (lf 65385173) (lf 65385173)) (node (lf 126583) (lf 5992772710976548) (lf 126583) (lf 126583))) (node (node (lf 79387) (lf 32255041600) (lf 79387) (lf 79387)) (node (lf 5840189336935760900) (lf 33344778336) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 9022690990071968) (lf 12665895284748) (lf 9022690990071968) (lf 9022690990071968)) (node (lf 9024756340350174) (lf 17620149510192) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 86569) (lf 8458013627158552) (lf 86569) (lf 86569)) (node (lf 8247326714725514) (lf 14596210468942) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 6489412817325690920) (lf 5851894829828110) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 207143)))) (node (node (node (node (lf 99975) (lf 211265) (lf 99975) (lf 99975)) (node (lf 14107824649) (lf 8742237385056280) (lf 14107824649) (lf 14107824649)) (node (lf 31867640461) (lf 14527762571272) (lf 31867640461) (lf 31867640461)) (node (lf 8741766846058664) (lf 8388193296097294) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 11279883) (lf 205711) (lf 11279883) (lf 11279883)) (node (lf 90673) (lf 7893828866436136) (lf 90673) (lf 90673)) (node (lf 6128983214411523092) (lf 14527773057072) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 12955629021863984) (lf 16241460828208) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 40184453) (lf 47737891) (lf 40184453) (lf 40184453)) (node (lf 16255315481) (lf 14180672379958) (lf 16255315481) (lf 16255315481)) (node (lf 128733) (lf 6486037360566280) (lf 128733) (lf 128733)) (node (lf 13237654830239832) (lf 17616925126692) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 10069194215795726) (lf 7188490004479000) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 60661447) (lf 27412961344) (lf 60661447) (lf 60661447)) (node (lf 8530729332999330) (lf 6485625580573708) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 205711) (lf 17624184446032) (lf 205711) (lf 205711)))) (node (node (node (lf 18106885) (lf 213321) (lf 18106885) (lf 18106885)) (node (lf 31321313957) (lf 7049402587835422) (lf 31321313957) (lf 31321313957)) (node (lf 8389164252632262) (lf 34418268172) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 121453) (lf 34401757204) (lf 121453) (lf 121453))) (node (node (lf 53811845) (lf 214393) (lf 53811845) (lf 53811845)) (node (lf 10774259140674578) (lf 14178781265960) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 111315) (lf 34421718636) (lf 111315) (lf 111315)) (node (lf 32408707761) (lf 16792290388024) (lf 32408707761) (lf 32408707761))) (node (node (lf 41758355) (lf 54101582) (lf 41758355) (lf 41758355)) (node (lf 17067308306584) (lf 63552) (lf 17067308306584) (lf 17067308306584)) (node (lf 59095757) (lf 8598474091169800) (lf 59095757) (lf 59095757)) (node (lf 8777846451450040) (lf 7330466860392490) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 22051) (lf 12527362665496) (lf 22051) (lf 22051)) (node (lf 5912387943877871624) (lf 17486992433216) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64346853) (lf 7331012589678604) (lf 64346853) (lf 64346853)) (lf 220433))) (node (node (node (lf 18619911) (lf 214357) (lf 18619911) (lf 18619911)) (node (lf 28598827) (lf 13765120655390) (lf 28598827) (lf 28598827)) (node (lf 15187876425) (lf 29975199786) (lf 15187876425) (lf 15187876425)) (node (lf 32274499788) (lf 14315704852516) (lf 32274499788) (lf 32274499788))) (node (node (lf 12852745) (lf 213375) (lf 12852745) (lf 12852745)) (node (lf 84629) (lf 8951009304419368) (lf 84629) (lf 84629)) (node (lf 25473621) (lf 6202225919532040) (lf 25473621) (lf 25473621)) (node (lf 16808995413) (lf 16795511613520) (lf 16808995413) (lf 16808995413))) (node (node (lf 21649239689) (lf 99964) (lf 21649239689) (lf 21649239689)) (node (lf 21998972989488) (lf 28508203086) (lf 21998972989488) (lf 21998972989488)) (node (lf 24202299619416) (lf 8313288797461516) (lf 24202299619416) (lf 24202299619416)) (node (lf 13449173917023294) (lf 6908804953305136) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 10351222039006754) (lf 13764315349016) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 7614145052117128) (lf 17069306343496) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62770855) (lf 11428945218574) (lf 62770855) (lf 62770855)) (lf 218399))) (node (node (node (lf 9808654857) (lf 197987) (lf 9808654857) (lf 9808654857)) (node (lf 50160271) (lf 14040012199966) (lf 50160271) (lf 50160271)) (node (lf 32401365705) (lf 15347303339044) (lf 32401365705) (lf 32401365705)) (node (lf 63299279) (lf 12117486886954) (lf 63299279) (lf 63299279))) (node (node (lf 76309) (lf 26213908510) (lf 76309) (lf 76309)) (node (lf 33200369319) (lf 33333768246) (lf 33200369319) (lf 33200369319)) (node (lf 59093657) (lf 15964429144072) (lf 59093657) (lf 59093657)) (node (lf 31780407) (lf 6204153822991396) (lf 31780407) (lf 31780407))) (node (node (lf 79507) (lf 34134096960) (lf 79507) (lf 79507)) (node (lf 30791799493) (lf 62978160) (lf 30791799493) (lf 30791799493)) (node (lf 54851) (lf 16239308101644) (lf 54851) (lf 54851)) (node (lf 8989227831901374) (lf 17623907620912) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 14103629349) (lf 7473126079240216) (lf 14103629349) (lf 14103629349)) (node (lf 14649952781) (lf 17070111649870) (lf 14649952781) (lf 14649952781)) (node (lf 32407670441) (lf 7329638468569102) (lf 32407670441) (lf 32407670441)) (lf 199979))))) (node (node (node (node (node (lf 5639) (lf 199987) (lf 5639) (lf 5639)) (node (lf 14107824679) (lf 7473263518194712) (lf 14107824679) (lf 14107824679)) (node (lf 5984586549879670796) (lf 17070916956244) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 32407669417) (lf 7330050785432590) (lf 32407669417) (lf 32407669417))) (node (node (lf 22722974341) (lf 199017) (lf 22722974341) (lf 22722974341)) (node (lf 50157199) (lf 8951007962242078) (lf 50157199) (lf 50157199)) (node (lf 16522794081480) (lf 15972892200996) (lf 16522794081480) (lf 16522794081480)) (node (lf 66969295) (lf 15965777612842) (lf 66969295) (lf 66969295))) (node (node (lf 18977856170514) (lf 14178131155998) (lf 18977856170514) (lf 18977856170514)) (node (lf 8668436978558118) (lf 14180660314166) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 47691) (lf 5851894024521736) (lf 47691) (lf 47691)) (node (lf 65400503) (lf 8315216164049956) (lf 65400503) (lf 65400503))) (node (node (lf 82587) (lf 27431598156) (lf 82587) (lf 82587)) (node (lf 8036632798268098) (lf 14045636759616) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 117443) (lf 6274107029604364) (lf 117443) (lf 117443)) (node (lf 34560667888) (lf 8599305167347768) (lf 34560667888) (lf 34560667888)))) (node (node (node (lf 6836920372497540) (lf 220481) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 22726658697) (lf 22590017566) (lf 22726658697) (lf 22726658697)) (node (lf 8318657665534092) (lf 15346491738124) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 28628523) (lf 11428946791444) (lf 28628523) (lf 28628523))) (node (node (lf 40705675) (lf 216433) (lf 40705675) (lf 40705675)) (node (lf 29655601) (lf 26887622696) (lf 29655601) (lf 29655601)) (node (lf 8600134121530516) (lf 34418286640) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34557255401) (lf 13492950173746) (lf 34557255401) (lf 34557255401))) (node (node (lf 55913093) (lf 32803) (lf 55913093) (lf 55913093)) (node (lf 10985778093510680) (lf 16517134606390) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 128715) (lf 8597099701624840) (lf 128715) (lf 128715)) (node (lf 33485089513) (lf 17620146364452) (lf 33485089513) (lf 33485089513))) (node (node (lf 7824008820896918) (lf 10878110940184) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 9816541705) (lf 27681397824) (lf 9816541705) (lf 9816541705)) (node (lf 27576869) (lf 6274931663331340) (lf 27576869) (lf 27576869)) (lf 220075))) (node (node (node (lf 39131781) (lf 212301) (lf 39131781) (lf 39131781)) (node (lf 31321313929) (lf 8949358694788126) (lf 31321313929) (lf 31321313929)) (node (lf 107089) (lf 15349981936654) (lf 107089) (lf 107089)) (node (lf 32823909) (lf 17615847186452) (lf 32823909) (lf 32823909))) (node (node (lf 10611334667) (lf 199555) (lf 10611334667) (lf 10611334667)) (node (lf 32662972051) (lf 22581116968) (lf 32662972051) (lf 32662972051)) (node (lf 108231) (lf 5779876012365832) (lf 108231) (lf 108231)) (node (lf 9023792654438608) (lf 16380778830910) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 6414433838244998) (lf 58803808) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 17062194719) (lf 30117249096) (lf 17062194719) (lf 17062194719)) (node (lf 49759) (lf 8599298724896776) (lf 49759) (lf 49759)) (node (lf 32831083) (lf 8315766725174314) (lf 32831083) (lf 32831083))) (node (node (lf 91811) (lf 12527378394136) (lf 91811) (lf 91811)) (node (lf 31325523593) (lf 8739769926326344) (lf 31325523593) (lf 31325523593)) (node (lf 60132005) (lf 17617724144652) (lf 60132005) (lf 60132005)) (lf 208149))) (node (node (node (lf 52236935) (lf 213335) (lf 52236935) (lf 52236935)) (node (lf 28598821) (lf 17063668121630) (lf 28598821) (lf 28598821)) (node (lf 15192072777) (lf 29978869816) (lf 15192072777) (lf 15192072777)) (node (lf 12886153900119142) (lf 34402811940) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 21258765) (lf 42807320) (lf 21258765) (lf 21258765)) (node (lf 8470687283) (lf 8742239532539944) (lf 8470687283) (lf 8470687283)) (node (lf 31769177) (lf 11015016163336) (lf 31769177) (lf 31769177)) (node (lf 13097123769010260) (lf 34420637800) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 29173822089) (lf 26894700608) (lf 29173822089) (lf 29173822089)) (node (lf 102083) (lf 34145369166) (lf 102083) (lf 102083)) (node (lf 30255981217) (lf 6202638773266444) (lf 30255981217) (lf 30255981217)) (node (lf 34560931567) (lf 8175854674803760) (lf 34560931567) (lf 34560931567))) (node (node (lf 60641959) (lf 16513104904216) (lf 60641959) (lf 60641959)) (node (lf 104011) (lf 8952251086848076) (lf 104011) (lf 104011)) (node (lf 16270021193) (lf 13490529536014) (lf 16270021193) (lf 16270021193)) (lf 204069)))) (node (node (node (node (lf 69253) (lf 208179) (lf 69253) (lf 69253)) (node (lf 14105727525) (lf 8951007156935704) (lf 14105727525) (lf 14105727525)) (node (lf 27567950477) (lf 17074675052656) (lf 27567950477) (lf 27567950477)) (node (lf 33483510473) (lf 17615845613582) (lf 33483510473) (lf 33483510473))) (node (node (lf 11565309168772) (lf 207209) (lf 11565309168772) (lf 11565309168772)) (node (lf 62750351) (lf 8742238190362654) (lf 62750351) (lf 62750351)) (node (lf 108227) (lf 15349988228134) (lf 108227) (lf 108227)) (node (lf 15195757137) (lf 34404384810) (lf 15195757137) (lf 15195757137))) (node (node (lf 40184467) (lf 17064349200414) (lf 40184467) (lf 40184467)) (node (lf 8668436843023510) (lf 17479207780406) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 63059) (lf 6203875186985992) (lf 63059) (lf 63059)) (node (lf 66973367) (lf 7330466055086116) (lf 66973367) (lf 66973367))) (node (node (lf 82581) (lf 17074685276272) (lf 82581) (lf 82581)) (node (lf 8036632797480068) (lf 16519547359296) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 118467) (lf 7329638200133644) (lf 118467) (lf 118467)) (node (lf 34559090912) (lf 17623909718072) (lf 34559090912) (lf 34559090912)))) (node (node (node (lf 9703941) (lf 202053) (lf 9703941) (lf 9703941)) (node (lf 31319216807) (lf 7470652983365662) (lf 31319216807) (lf 31319216807)) (node (lf 6020685853485732934) (lf 15349176102924) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62248651) (lf 12665897381908) (lf 62248651) (lf 62248651))) (node (node (lf 53302923) (lf 200053) (lf 53302923) (lf 53302923)) (node (lf 29647401) (lf 30108860456) (lf 29647401) (lf 29647401)) (node (lf 61017) (lf 15972897443896) (lf 61017) (lf 61017)) (node (lf 34557255345) (lf 16791485081650) (lf 34557255345) (lf 34557255345))) (node (node (lf 8138259) (lf 52465699) (lf 8138259) (lf 8138259)) (node (lf 24878338713) (lf 52465728) (lf 24878338713) (lf 24878338713)) (node (lf 25475669) (lf 7331012052807688) (lf 25475669) (lf 25475669)) (node (lf 34559355577) (lf 8315628749348902) (lf 34559355577) (lf 34559355577))) (node (node (lf 42286745) (lf 7048439709847576) (lf 42286745) (lf 42286745)) (node (lf 10890807817) (lf 28486707264) (lf 10890807817) (lf 10890807817)) (node (lf 30722629) (lf 7330462833860620) (lf 30722629) (lf 30722629)) (lf 204041))) (node (node (node (lf 51718789) (lf 210255) (lf 51718789) (lf 51718789)) (node (lf 8175442375036040) (lf 27690310686) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 13040393801) (lf 29972572180) (lf 13040393801) (lf 13040393801)) (node (lf 32408721101) (lf 11429486808100) (lf 32408721101) (lf 32408721101))) (node (node (lf 41754247) (lf 213919) (lf 41754247) (lf 41754247)) (node (lf 91797) (lf 8739490753450024) (lf 91797) (lf 91797)) (node (lf 126687) (lf 7327988395808776) (lf 126687) (lf 126687)) (node (lf 30729779) (lf 15969267273796) (lf 30729779) (lf 30729779))) (node (node (lf 7656974857) (lf 62971971) (lf 7656974857) (lf 7656974857)) (node (lf 66944671) (lf 34143796296) (lf 66944671) (lf 66944671)) (node (lf 115423) (lf 11014211902476) (lf 115423) (lf 115423)) (node (lf 13378667733375068) (lf 7331841249937450) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 10280713976038404) (lf 27688737816) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 29178038921) (lf 8458844703336520) (lf 29178038921) (lf 29178038921)) (node (lf 27577895) (lf 8317824282959884) (lf 27577895) (lf 27577895)) (lf 217369))) (node (node (node (lf 6977933276680327) (lf 211297) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 46487207) (lf 7261745772531742) (lf 46487207) (lf 46487207)) (node (lf 28105874121) (lf 31730778220) (lf 28105874121) (lf 28105874121)) (node (lf 32409245391) (lf 12666705834022) (lf 32409245391) (lf 32409245391))) (node (node (lf 18702447680524) (lf 17062862816792) (lf 18702447680524) (lf 18702447680524)) (node (lf 5588619561984091158) (lf 47743030) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 31765017) (lf 11703821554696) (lf 31765017) (lf 31765017)) (node (lf 65399509) (lf 16799538145390) (lf 65399509) (lf 65399509))) (node (node (lf 7612489329617032) (lf 27700010048) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 11428727301) (lf 55638100) (lf 11428727301) (lf 11428727301)) (node (lf 7931769028452512) (lf 11703822603276) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 34560925375) (lf 17618538891312) (lf 34560925375) (lf 34560925375))) (node (node (lf 60649127) (lf 7191376222523416) (lf 60649127) (lf 60649127)) (node (lf 53843595) (lf 17069843214412) (lf 53843595) (lf 53843595)) (node (lf 6489413298765219912) (lf 16376747580430) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 200999)))) (node (node (node (node (lf 71303) (lf 198969) (lf 71303) (lf 71303)) (node (lf 7663276553) (lf 14588962711576) (lf 7663276553) (lf 7663276553)) (node (lf 29717011085) (lf 29972566024) (lf 29717011085) (lf 29717011085)) (node (lf 8742248285587656) (lf 7331837491841038) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 13766483841668) (lf 197999) (lf 13766483841668) (lf 13766483841668)) (node (lf 16380783056014) (lf 17475986585630) (lf 16380783056014) (lf 16380783056014)) (node (lf 15725791765) (lf 34418283562) (lf 15725791765) (lf 15725791765)) (node (lf 15195230769) (lf 13492681738288) (lf 15195230769) (lf 15195230769))) (node (node (lf 40184453) (lf 17475986540062) (lf 40184453) (lf 40184453)) (node (lf 16257413687) (lf 14043233425462) (lf 16257413687) (lf 16257413687)) (node (lf 63003) (lf 6485625043702792) (lf 63003) (lf 63003)) (node (lf 16271600185) (lf 17615851380772) (lf 16271600185) (lf 16271600185))) (node (node (lf 113293) (lf 21246262296) (lf 113293) (lf 113293)) (node (lf 54366919) (lf 14183613110336) (lf 54366919) (lf 54366919)) (node (lf 120483) (lf 7329775639088140) (lf 120483) (lf 120483)) (node (lf 201607) (lf 8599306777960516) (lf 201607) (lf 201607)))) (node (node (node (lf 18094597) (lf 201031) (lf 18094597) (lf 18094597)) (node (lf 23800924809) (lf 8948396622106654) (lf 23800924809) (lf 23800924809)) (node (lf 6020685853350202382) (lf 15972885909516) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62772907) (lf 15964432289812) (lf 62772907) (lf 62772907))) (node (node (lf 20191749) (lf 203659) (lf 20191749) (lf 20191749)) (node (lf 91699) (lf 34135407656) (lf 91699) (lf 91699)) (node (lf 36375) (lf 34418293822) (lf 36375) (lf 36375)) (node (lf 32408720049) (lf 14318389207096) (lf 32408720049) (lf 32408720049))) (node (node (lf 41759383) (lf 53560908) (lf 41759383) (lf 41759383)) (node (lf 65368745) (lf 58769472) (lf 65368745) (lf 65368745)) (node (lf 32815701) (lf 7331424369671176) (lf 32815701) (lf 32815701)) (node (lf 9024343486091480) (lf 8319477040074790) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 30107057304) (lf 11565305712664) (lf 30107057304) (lf 30107057304)) (node (lf 5911824443228325896) (lf 30097326144) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64344805) (lf 17615845089292) (lf 64344805) (lf 64344805)) (lf 215313))) (node (node (node (lf 3936775) (lf 218447) (lf 3936775) (lf 3936775)) (node (lf 31451858058) (lf 33327476766) (lf 31451858058) (lf 31451858058)) (node (lf 25469519) (lf 29973626916) (lf 25469519) (lf 25469519)) (node (lf 16524545476812) (lf 12666437398564) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 3938825) (lf 221565) (lf 3938825) (lf 3938825)) (node (lf 94869) (lf 14041354377256) (lf 94869) (lf 94869)) (node (lf 126615) (lf 17611012184072) (lf 126615) (lf 126615)) (node (lf 125557) (lf 15970877886544) (lf 125557) (lf 125557))) (node (node (lf 9857679021583368) (lf 63523) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 21998972989488) (lf 33339535436) (lf 21998972989488) (lf 21998972989488)) (node (lf 115297) (lf 6202226456402956) (lf 115297) (lf 115297)) (node (lf 26130208839772) (lf 8601227433662506) (lf 26130208839772) (lf 26130208839772))) (node (node (lf 15690632610948) (lf 33325903896) (lf 15690632610948) (lf 15690632610948)) (node (lf 31327621769) (lf 8742243827507272) (lf 31327621769) (lf 31327621769)) (node (lf 64869095) (lf 11015017736206) (lf 64869095) (lf 64869095)) (lf 213279))) (node (node (node (lf 10760713) (lf 218465) (lf 10760713) (lf 10760713)) (node (lf 50160295) (lf 13765134290974) (lf 50160295) (lf 50160295)) (node (lf 32401366729) (lf 67217056) (lf 32401366729) (lf 32401366729)) (node (lf 63299303) (lf 16240118650918) (lf 63299303) (lf 63299303))) (node (node (lf 13380115) (lf 42810398) (lf 13380115) (lf 13380115)) (node (lf 25684176551) (lf 28501911606) (lf 25684176551) (lf 25684176551)) (node (lf 56994457) (lf 13078211099656) (lf 56994457) (lf 56994457)) (node (lf 31780467) (lf 6203878945082404) (lf 31780467) (lf 31780467))) (node (node (lf 8140307) (lf 32263430208) (lf 8140307) (lf 8140307)) (node (lf 28642218693) (lf 58783840) (lf 28642218693) (lf 28642218693)) (node (lf 52837) (lf 13490529011724) (lf 52837) (lf 52837)) (node (lf 9024756340341950) (lf 8319478382252080) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 6587436581) (lf 8739488605966360) (lf 6587436581) (lf 6587436581)) (node (lf 105037) (lf 8951426721556558) (lf 105037) (lf 105037)) (node (lf 6489413298765205544) (lf 5992632319232014) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 208167)))) (node (node (node (node (lf 75403) (lf 213313) (lf 75403) (lf 75403)) (node (lf 5335924988247821320) (lf 16513108074520) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 8318658068976836) (lf 15352396292104) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8742248285573288) (lf 8599299530203150) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 37558923) (lf 209263) (lf 37558923) (lf 37558923)) (node (lf 17064489) (lf 8456778824051752) (lf 17064489) (lf 17064489)) (node (lf 32940337861) (lf 15352406777904) (lf 32940337861) (lf 32940337861)) (node (lf 12955629020815408) (lf 16378899782704) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 55915157) (lf 47793718) (lf 55915157) (lf 55915157)) (node (lf 8739115545) (lf 14592989243446) (lf 8739115545) (lf 8739115545)) (node (lf 113307) (lf 6697143594672136) (lf 113307) (lf 113307)) (node (lf 13237654830239800) (lf 7331428127767588) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 10069198377858070) (lf 7258858749180952) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 54365831) (lf 17482160576576) (lf 54365831) (lf 54365831)) (node (lf 117349) (lf 6696731814679564) (lf 117349) (lf 117349)) (node (lf 206083) (lf 17624989755472) (lf 206083) (lf 206083)))) (node (node (node (lf 37032581) (lf 214345) (lf 37032581) (lf 37032581)) (node (lf 31317117577) (lf 7471615056047134) (lf 31317117577) (lf 31317117577)) (node (lf 7825252091006094) (lf 29972569102) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195231821) (lf 6907426805663764) (lf 15195231821) (lf 15195231821))) (node (node (lf 27417449604) (lf 215971) (lf 27417449604) (lf 27417449604)) (node (lf 21043474088978) (lf 14591099699240) (lf 21043474088978) (lf 21043474088978)) (node (lf 114393) (lf 34422242926) (lf 114393) (lf 114393)) (node (lf 34557252305) (lf 34408054840) (lf 34557252305) (lf 34557252305))) (node (node (lf 48049811) (lf 55617571) (lf 48049811) (lf 48049811)) (node (lf 97855) (lf 66649152) (lf 97855) (lf 97855)) (node (lf 115421) (lf 17618528405512) (lf 115421) (lf 115421)) (node (lf 9024343482937528) (lf 8174891796815914) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 26147) (lf 7049401782529048) (lf 26147) (lf 26147)) (node (lf 31325523653) (lf 33318563904) (lf 31325523653) (lf 31325523653)) (node (lf 62245573) (lf 8316175015505932) (lf 62245573) (lf 62245573)) (lf 198933))) (node (node (node (lf 18632199) (lf 217429) (lf 18632199) (lf 18632199)) (node (lf 11291149) (lf 14039999610910) (lf 11291149) (lf 11291149)) (node (lf 21273161) (lf 28366159920) (lf 21273161) (lf 21273161)) (node (lf 122479) (lf 15964972306468) (lf 122479) (lf 122479))) (node (node (lf 21241353) (lf 215423) (lf 21241353) (lf 21241353)) (node (lf 125605) (lf 8458840408369192) (lf 125605) (lf 125605)) (node (lf 23374409) (lf 7328125834763272) (lf 23374409) (lf 23374409)) (node (lf 16271067733) (lf 34414346320) (lf 16271067733) (lf 16271067733))) (node (node (lf 24872563351) (lf 66649123) (lf 24872563351) (lf 24872563351)) (node (lf 42966741040) (lf 30118821966) (lf 42966741040) (lf 42966741040)) (node (lf 24202299619408) (lf 8383657542163468) (lf 24202299619408) (lf 24202299619408)) (node (lf 13449173914926142) (lf 7331017421516848) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 10351220159693830) (lf 14039194304536) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 8177095005538440) (lf 8953899817431112) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64868007) (lf 11703823127566) (lf 64868007) (lf 64868007)) (lf 220447))) (node (node (node (lf 4758337233296296964) (lf 200035) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 62750385) (lf 8950870523287582) (lf 62750385) (lf 62750385)) (node (lf 32405562061) (lf 14523474927652) (lf 32405562061) (lf 32405562061)) (node (lf 34288293583) (lf 12254925841450) (lf 34288293583) (lf 34288293583))) (node (node (lf 11415071251) (lf 13765120640542) (lf 11415071251) (lf 11415071251)) (node (lf 25683650215) (lf 47773750) (lf 25683650215) (lf 25683650215)) (node (lf 65385161) (lf 16239307053064) (lf 65385161) (lf 65385161)) (node (lf 33353331) (lf 6274522567693348) (lf 33353331) (lf 33353331))) (node (node (lf 79499) (lf 16519547359267) (lf 79499) (lf 79499)) (node (lf 28641168005) (lf 34154282096) (lf 28641168005) (lf 28641168005)) (node (lf 6381115388755739682) (lf 16789063919628) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34560930545) (lf 8319478650687538) (lf 34560930545) (lf 34560930545))) (node (node (lf 7663276583) (lf 8458288505067544) (lf 7663276583) (lf 7663276583)) (node (lf 5984586550283113540) (lf 8953900622737486) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 33481412297) (lf 8174063404992526) (lf 33481412297) (lf 33481412297)) (lf 203051))))) (node (node (node (node (node (lf 9735) (lf 202035) (lf 9735) (lf 9735)) (node (lf 14103629321) (lf 8458425944022040) (lf 14103629321) (lf 14103629321)) (node (lf 5984586550283110412) (lf 8953901428043860) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 33481411273) (lf 8174475721856014) (lf 33481411273) (lf 33481411273))) (node (node (lf 27017941637) (lf 201065) (lf 27017941637) (lf 27017941637)) (node (lf 62740111) (lf 8740314044999710) (lf 62740111) (lf 62740111)) (node (lf 16522794080456) (lf 34418280484) (lf 16522794080456) (lf 16522794080456)) (node (lf 8953355324476622) (lf 16240655521834) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 9716662359303172) (lf 14182426123294) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8668436978558102) (lf 14592978747446) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 63069) (lf 6203737748031496) (lf 63069) (lf 63069)) (node (lf 66973427) (lf 8596691142857764) (lf 66973427) (lf 66973427))) (node (node (lf 79509) (lf 17070935568468) (lf 79509) (lf 79509)) (node (lf 7473132551373956) (lf 14183076237376) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 117411) (lf 6485213263710220) (lf 117411) (lf 117411)) (node (lf 34560667872) (lf 17620151607352) (lf 34560667872) (lf 34560667872)))) (node (node (node (lf 68101) (lf 222127) (lf 68101) (lf 68101)) (node (lf 31317118629) (lf 11566095290398) (lf 31317118629) (lf 31317118629)) (node (lf 8318658068973708) (lf 15347297047564) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 29152811) (lf 11703824700436) (lf 29152811) (lf 29152811))) (node (node (lf 44899979) (lf 218023) (lf 44899979) (lf 44899979)) (node (lf 57905) (lf 27424495656) (lf 57905) (lf 57905)) (node (lf 8599858840176788) (lf 34418287666) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32409244369) (lf 14317583900722) (lf 32409244369) (lf 32409244369))) (node (node (lf 77335) (lf 83520) (lf 77335) (lf 77335)) (node (lf 48590505) (lf 8953347645694006) (lf 48590505) (lf 48590505)) (node (lf 104091) (lf 17615844040712) (lf 104091) (lf 104091)) (node (lf 34559356601) (lf 8601226628356132) (lf 34559356601) (lf 34559356601))) (node (node (lf 7824008820896910) (lf 8947708622027800) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 14114132551) (lf 17482429013056) (lf 14114132551) (lf 14114132551)) (node (lf 30726757) (lf 6486037897437196) (lf 30726757) (lf 30726757)) (lf 222127))) (node (node (node (lf 43326085) (lf 216397) (lf 43326085) (lf 43326085)) (node (lf 6486041818646664) (lf 41451550) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 10892384841) (lf 16247764342798) (lf 10892384841) (lf 10892384841)) (node (lf 28625485) (lf 8316176089247764) (lf 28625485) (lf 28625485))) (node (node (lf 10611334663) (lf 201607) (lf 10611334663) (lf 10611334663)) (node (lf 16654588003474) (lf 17477328732200) (lf 16654588003474) (lf 16654588003474)) (node (lf 126675) (lf 5990982246471688) (lf 126675) (lf 126675)) (node (lf 9023792654438576) (lf 16793095694398) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 78361) (lf 58820192) (lf 78361) (lf 78361)) (node (lf 50163359) (lf 32264740936) (lf 50163359) (lf 50163359)) (node (lf 48719) (lf 17620139024392) (lf 48719) (lf 48719)) (node (lf 66975475) (lf 8316179042037802) (lf 66975475) (lf 66975475))) (node (node (lf 84517) (lf 39878680) (lf 84517) (lf 84517)) (node (lf 31327621829) (lf 14045649344584) (lf 31327621829) (lf 31327621829)) (node (lf 118375) (lf 7331837223405580) (lf 118375) (lf 118375)) (lf 211225))) (node (node (node (lf 39657095) (lf 214359) (lf 39657095) (lf 39657095)) (node (lf 28598797) (lf 21238939678) (lf 28598797) (lf 28598797)) (node (lf 25469513) (lf 29980442686) (lf 25469513) (lf 25469513)) (node (lf 12885191691914318) (lf 11704633152550) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 21258761) (lf 51195928) (lf 21258761) (lf 21258761)) (node (lf 7664854567) (lf 16515255558184) (lf 7664854567) (lf 7664854567)) (node (lf 25473561) (lf 7328538151626760) (lf 25473561) (lf 25473561)) (node (lf 65399539) (lf 16386952846444) (lf 65399539) (lf 65399539))) (node (node (lf 6484940155332744) (lf 27423184960) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 104131) (lf 30120394836) (lf 104131) (lf 104131)) (node (lf 34553049761) (lf 6906326220285964) (lf 34553049761) (lf 34553049761)) (node (lf 34560931519) (lf 8316592164207664) (lf 34560931519) (lf 34560931519))) (node (node (lf 24606232199) (lf 17062862815256) (lf 24606232199) (lf 24606232199)) (node (lf 20748875) (lf 8742244364378188) (lf 20748875) (lf 20748875)) (node (lf 16270021161) (lf 14315163262990) (lf 16270021161) (lf 16270021161)) (lf 207141)))) (node (node (node (node (lf 71301) (lf 210231) (lf 71301) (lf 71301)) (node (lf 7661177353) (lf 7895888303269912) (lf 7661177353) (lf 7661177353)) (node (lf 31863445133) (lf 17486992439408) (lf 31863445133) (lf 31863445133)) (node (lf 33483510441) (lf 7331012858114062) (lf 33483510441) (lf 33483510441))) (node (node (lf 13764332424324) (lf 209257) (lf 13764332424324) (lf 13764332424324)) (node (lf 13080367549582) (lf 16513913380894) (lf 13080367549582) (lf 13080367549582)) (node (lf 124627) (lf 34418281510) (lf 124627) (lf 124627)) (node (lf 15195757105) (lf 12255731147824) (lf 15195757105) (lf 15195757105))) (node (node (lf 40184467) (lf 17068644167710) (lf 40184467) (lf 40184467)) (node (lf 94777) (lf 8458017653690422) (lf 94777) (lf 94777)) (node (lf 42523) (lf 7329775102217224) (lf 42523) (lf 42523)) (node (lf 64868023) (lf 8174890991509540) (lf 64868023) (lf 64868023))) (node (node (lf 82573) (lf 17074693664880) (lf 82573) (lf 82573)) (node (lf 101959) (lf 17069305270336) (lf 101959) (lf 101959)) (node (lf 118435) (lf 8314800625960972) (lf 118435) (lf 118435)) (node (lf 197891) (lf 17624983463992) (lf 197891) (lf 197891)))) (node (node (node (lf 18092549) (lf 204101) (lf 18092549) (lf 18092549)) (node (lf 31321313959) (lf 8455815409192990) (lf 31321313959) (lf 31321313959)) (node (lf 6020121941324106766) (lf 14525347691532) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62248619) (lf 13078214245396) (lf 62248619) (lf 62248619))) (node (node (lf 7118946179815563) (lf 205173) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 29655601) (lf 32256352296) (lf 29655601) (lf 29655601)) (node (lf 45591) (lf 16247775352888) (lf 45591) (lf 45591)) (node (lf 32409232049) (lf 34406481970) (lf 32409232049) (lf 32409232049))) (node (node (lf 8138247) (lf 52512328) (lf 8138247) (lf 8138247)) (node (lf 33468804777) (lf 53516352) (lf 33468804777) (lf 33468804777)) (node (lf 25475661) (lf 8316174478635016) (lf 25475661) (lf 25475661)) (node (lf 33484559033) (lf 8316178505166886) (lf 33484559033) (lf 33484559033))) (node (node (lf 59064991) (lf 7189177199251480) (lf 59064991) (lf 59064991)) (node (lf 14112033289) (lf 17483234322496) (lf 14112033289) (lf 14112033289)) (node (lf 30722597) (lf 8315625259687948) (lf 30722597) (lf 30722597)) (lf 206089))) (node (node (node (lf 51726981) (lf 213327) (lf 51726981) (lf 51726981)) (node (lf 8175442375035016) (lf 28495620126) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 15187877449) (lf 14527765717012) (lf 15187877449) (lf 15187877449)) (node (lf 32408718029) (lf 11704364717092) (lf 32408718029) (lf 32408718029))) (node (node (lf 54337159) (lf 215421) (lf 54337159) (lf 54337159)) (node (lf 125619) (lf 13766476468264) (lf 125619) (lf 125619)) (node (lf 114327) (lf 8172413332232200) (lf 114327) (lf 114327)) (node (lf 65923827) (lf 16244145182788) (lf 65923827) (lf 65923827))) (node (node (lf 9855475836790792) (lf 63014512) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 34141465758) (lf 28507678796) (lf 34141465758) (lf 34141465758)) (node (lf 114383) (lf 5780013988191244) (lf 114383) (lf 114383)) (node (lf 26130210416748) (lf 8177090820087850) (lf 26130210416748) (lf 26130210416748))) (node (node (lf 44386949) (lf 28494047256) (lf 44386949) (lf 44386949)) (node (lf 31325522569) (lf 14595405162568) (lf 31325522569) (lf 31325522569)) (node (lf 29150759) (lf 8388193027661836) (lf 29150759) (lf 29150759)) (lf 218393))) (node (node (node (lf 70153) (lf 213345) (lf 70153) (lf 70153)) (node (lf 50160299) (lf 7472852006637598) (lf 50160299) (lf 50160299)) (node (lf 30253883085) (lf 31733923948) (lf 30253883085) (lf 30253883085)) (node (lf 63299307) (lf 13491339560998) (lf 63299307) (lf 63299307))) (node (node (lf 18702447680520) (lf 20433634840) (lf 18702447680520) (lf 18702447680520)) (node (lf 5588619149531696150) (lf 26891292726) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 59093717) (lf 12116138418184) (lf 59093717) (lf 59093717)) (node (lf 64342741) (lf 34422210670) (lf 64342741) (lf 64342741))) (node (node (lf 7612490269928584) (lf 28496930880) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 5840188786643076100) (lf 34146942036) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 9022690991124640) (lf 12116139466764) (lf 9022690991124640) (lf 9022690991124640)) (node (lf 34291445439) (lf 8317829114798128) (lf 34291445439) (lf 34291445439))) (node (node (lf 60640903) (lf 7261744967225368) (lf 60640903) (lf 60640903)) (node (lf 61710027) (lf 8953900354302028) (lf 61710027) (lf 61710027)) (node (lf 6489413298765219880) (lf 16789064443918) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 202023)))) (node (node (node (node (lf 75399) (lf 205113) (lf 75399) (lf 75399)) (node (lf 14107828777) (lf 8951419473799192) (lf 14107828777) (lf 14107828777)) (node (lf 31864494733) (lf 14523467587592) (lf 31864494733) (lf 31864494733)) (node (lf 8742248285587624) (lf 8177087061991438) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 71179) (lf 201071) (lf 71179) (lf 71179)) (node (lf 16380783053966) (lf 24471694376) (lf 16380783053966) (lf 16380783053966)) (node (lf 6128983214411523140) (lf 15349185540144) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 15195218481) (lf 14317315465264) (lf 15195218481) (lf 15195218481))) (node (node (lf 78485) (lf 17476666063902) (lf 78485) (lf 78485)) (node (lf 7664849433) (lf 7895480012938294) (lf 7664849433) (lf 7664849433)) (node (lf 114397) (lf 7330049980126216) (lf 114397) (lf 114397)) (node (lf 16271594041) (lf 8315765919867940) (lf 16271594041) (lf 16271594041))) (node (node (lf 15139800164492) (lf 10878095211544) (lf 15139800164492) (lf 15139800164492)) (node (lf 60658375) (lf 16520084232256) (lf 60658375) (lf 60658375)) (node (lf 124611) (lf 6204150601765900) (lf 124611) (lf 124611)) (node (lf 203659) (lf 8319482677219408) (lf 203659) (lf 203659)))) (node (node (node (lf 9710085) (lf 206151) (lf 9710085) (lf 9710085)) (node (lf 31319216805) (lf 24469072926) (lf 31319216805) (lf 31319216805)) (node (lf 32132931275) (lf 16247763818508) (lf 32132931275) (lf 32132931275)) (node (lf 65918635) (lf 16239310198804) (lf 65918635) (lf 65918635))) (node (node (lf 39437) (lf 211321) (lf 39437) (lf 39437)) (node (lf 21035421025298) (lf 13766462832680) (lf 21035421025298) (lf 21035421025298)) (node (lf 60951) (lf 16797534316612) (lf 60951) (lf 60951)) (node (lf 34557254353) (lf 15967656661048) (lf 34557254353) (lf 34557254353))) (node (node (lf 40185479) (lf 53577292) (lf 40185479) (lf 40185479)) (node (lf 65368729) (lf 62971968) (lf 65368729) (lf 65368729)) (node (lf 32815693) (lf 17617723096072) (lf 32815693) (lf 32815693)) (node (lf 9024343486091448) (lf 6486041923969066) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 18979) (lf 8948395816800280) (lf 18979) (lf 18979)) (node (lf 5912387942937561096) (lf 17074673999936) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 61196997) (lf 8315762698642444) (lf 61196997) (lf 61196997)) (lf 216337))) (node (node (node (lf 10228231) (lf 211285) (lf 10228231) (lf 10228231)) (node (lf 12867109) (lf 41482270) (lf 12867109) (lf 12867109)) (node (lf 29663823) (lf 29974151206) (lf 29663823) (lf 29663823)) (node (lf 32274502860) (lf 13078754262052) (lf 32274502860) (lf 32274502860))) (node (node (lf 12852749) (lf 210303) (lf 12852749) (lf 12852749)) (node (lf 125625) (lf 8739903070313512) (lf 125625) (lf 125625)) (node (lf 8670640303869078) (lf 11014210853896) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 16271074901) (lf 16245755795536) (lf 16271074901) (lf 16271074901))) (node (node (lf 9857679021582344) (lf 83580) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 42966744120) (lf 53540940) (lf 42966744120) (lf 42966744120)) (node (lf 12391577405141072) (lf 7328126371634188) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 130687) (lf 17623906048042) (lf 130687) (lf 130687))) (node (node (lf 85543) (lf 39909400) (lf 85543) (lf 85543)) (node (lf 31329718921) (lf 16519550525512) (lf 31329718921) (lf 31329718921)) (node (lf 61198023) (lf 7328538956933134) (lf 61198023) (lf 61198023)) (lf 215327))) (node (node (node (lf 19149321) (lf 220075) (lf 19149321) (lf 19149321)) (node (lf 46485135) (lf 8950595645378590) (lf 46485135) (lf 46485135)) (node (lf 32405562063) (lf 67223200) (lf 32405562063) (lf 32405562063)) (node (lf 34288819919) (lf 16789874468902) (lf 34288819919) (lf 34288819919))) (node (node (lf 47001235) (lf 51199006) (lf 47001235) (lf 47001235)) (node (lf 33201943223) (lf 30112530486) (lf 33201943223) (lf 33201943223)) (node (lf 59093705) (lf 13490527963144) (lf 59093705) (lf 59093705)) (node (lf 33354359) (lf 7329778860313636) (lf 33354359) (lf 33354359))) (node (node (lf 8140299) (lf 42793024) (lf 8140299) (lf 8140299)) (node (lf 30789702341) (lf 34150087776) (lf 30789702341) (lf 30789702341)) (node (lf 54887) (lf 14315162738700) (lf 54887) (lf 54887)) (node (lf 9024756338244798) (lf 17623370747952) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 7661178405) (lf 13764328984600) (lf 7661178405) (lf 7661178405)) (node (lf 14651005509) (lf 8459670142369870) (lf 14651005509) (lf 14651005509)) (node (lf 6489413298764681256) (lf 6203738553337870) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 216361)))) (node (node (node (node (lf 83595) (lf 215361) (lf 83595) (lf 83595)) (node (lf 5335924988247820296) (lf 8953343619162136) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 7754883078391948) (lf 34418266120) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 8742248285049000) (lf 17620140597262) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 40704651) (lf 211313) (lf 40704651) (lf 40704651)) (node (lf 25129) (lf 8738253802859560) (lf 25129) (lf 25129)) (node (lf 32939281045) (lf 15972895346736) (lf 32939281045) (lf 32939281045)) (node (lf 12955628752379952) (lf 16791216646192) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 76421) (lf 47744566) (lf 76421) (lf 76421)) (node (lf 16257413673) (lf 8459666921144374) (lf 16257413673) (lf 16257413673)) (node (lf 114331) (lf 7330462296989704) (lf 114331) (lf 114331)) (node (lf 13237654830231608) (lf 8316590553594916) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 10069198377858062) (lf 7469964983286808) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8106588688450694) (lf 14596199980096) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 28627557) (lf 7330050516997132) (lf 28627557) (lf 28627557)) (node (lf 207763) (lf 17624996046952) (lf 207763) (lf 207763)))) (node (node (node (lf 39129733) (lf 216393) (lf 39129733) (lf 39129733)) (node (lf 24876765833) (lf 8456777481874462) (lf 24876765833) (lf 24876765833)) (node (lf 8389164252632206) (lf 15346492262414) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16806894157) (lf 17615041877012) (lf 16806894157) (lf 16806894157))) (node (node (lf 73231) (lf 217465) (lf 73231) (lf 73231)) (node (lf 48064147) (lf 15415736565800) (lf 48064147) (lf 48064147)) (node (lf 111303) (lf 34423815796) (lf 111303) (lf 111303)) (node (lf 34557252273) (lf 13494560786494) (lf 34557252273) (lf 34557252273))) (node (node (lf 41758343) (lf 55658068) (lf 41758343) (lf 41758343)) (node (lf 8740695583) (lf 27432884296) (lf 8740695583) (lf 8740695583)) (node (lf 58043085) (lf 8177086256685064) (lf 58043085) (lf 58043085)) (node (lf 9024343214502072) (lf 8315629286219818) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 84643) (lf 7190139271932952) (lf 84643) (lf 84643)) (node (lf 27030030985) (lf 17488066179136) (lf 27030030985) (lf 27030030985)) (node (lf 62245541) (lf 8597649994313740) (lf 62245541) (lf 62245541)) (lf 199957))) (node (node (node (lf 37556871) (lf 218453) (lf 37556871) (lf 37556871)) (node (lf 28595749) (lf 14177439088670) (lf 28595749) (lf 28595749)) (node (lf 15192072781) (lf 29976772656) (lf 15192072781) (lf 15192072781)) (node (lf 17075330639) (lf 16239850215460) (lf 17075330639) (lf 17075330639))) (node (node (lf 21258767) (lf 217471) (lf 21258767) (lf 21258767)) (node (lf 125589) (lf 8740315387177000) (lf 125589) (lf 125589)) (node (lf 31765077) (lf 8172550771186696) (lf 31765077) (lf 31765077)) (node (lf 13097123769017444) (lf 16248977021032) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 24870465161) (lf 66668158) (lf 24870465161) (lf 24870465161)) (node (lf 35395) (lf 32266313806) (lf 35395) (lf 35395)) (node (lf 24202299617360) (lf 17611281669132) (lf 24202299617360) (lf 24202299617360)) (node (lf 13449173378055230) (lf 8316179847344176) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 5299825683971458054) (lf 14176633782296) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8177644761352328) (lf 17481623730248) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 60657319) (lf 12116139991054) (lf 60657319) (lf 60657319)) (lf 198949))) (node (node (node (lf 22722974343) (lf 202083) (lf 22722974343) (lf 22722974343)) (node (lf 62743183) (lf 7473264323501086) (lf 62743183) (lf 62743183)) (node (lf 32405562057) (lf 15348108648484) (lf 32405562057) (lf 32405562057)) (node (lf 66969323) (lf 12667242704938) (lf 66969323) (lf 66969323))) (node (node (lf 11415071237) (lf 13765814292510) (lf 11415071237) (lf 11415071237)) (node (lf 25683644055) (lf 34139077686) (lf 25683644055) (lf 25683644055)) (node (lf 56988313) (lf 16376746007560) (lf 56988313) (lf 56988313)) (node (lf 33353319) (lf 6485628801799204) (lf 33353319) (lf 33353319))) (node (node (lf 41760403) (lf 26886338632) (lf 41760403) (lf 41760403)) (node (lf 30791801541) (lf 65075320) (lf 30791801541) (lf 30791801541)) (node (lf 118501) (lf 34401753100) (lf 118501) (lf 118501)) (node (lf 34560930529) (lf 7331430812122168) (lf 34560930529) (lf 34560930529))) (node (node (lf 6587436553) (lf 8739763483875352) (lf 6587436553) (lf 6587436553)) (node (lf 5984022775292528652) (lf 17482429036622) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 33481412265) (lf 8314800894396430) (lf 33481412265) (lf 33481412265)) (lf 204075))))) (node (node (node (node (node (lf 34323) (lf 205107) (lf 34323) (lf 34323)) (node (lf 7663276581) (lf 8739900922829848) (lf 7663276581) (lf 7663276581)) (node (lf 28105348805) (lf 17483234342996) (lf 28105348805) (lf 28105348805)) (node (lf 33481411241) (lf 7330463102296078) (lf 33481411241) (lf 33481411241))) (node (node (lf 27022135941) (lf 202089) (lf 27022135941) (lf 27022135941)) (node (lf 50155151) (lf 14589768017950) (lf 50155151) (lf 50155151)) (node (lf 43603) (lf 15348109172774) (lf 43603) (lf 43603)) (node (lf 123505) (lf 16378094476330) (lf 123505) (lf 123505))) (node (node (lf 18977855382532) (lf 16514593382430) (lf 18977855382532) (lf 18977855382532)) (node (lf 8668024526163094) (lf 16517131436086) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 47643) (lf 7329637663262728) (lf 47643) (lf 47643)) (node (lf 64874167) (lf 17615046071332) (lf 64874167) (lf 64874167))) (node (node (lf 79501) (lf 17484854656096) (lf 79501) (lf 79501)) (node (lf 8036082504795268) (lf 14595394670656) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 120551) (lf 6696319497816076) (lf 120551) (lf 120551)) (node (lf 34560663776) (lf 8319479455993912) (lf 34560663776) (lf 34560663776)))) (node (node (node (lf 3412485) (lf 198981) (lf 3412485) (lf 3412485)) (node (lf 24876765863) (lf 7048440515153950) (lf 24876765863) (lf 24876765863)) (node (lf 106063) (lf 14523468636172) (lf 106063) (lf 106063)) (node (lf 62773995) (lf 12116141563924) (lf 62773995) (lf 62773995))) (node (node (lf 53288587) (lf 219505) (lf 53288587) (lf 53288587)) (node (lf 17064489) (lf 27692932136) (lf 17064489) (lf 17064489)) (node (lf 8600133718083732) (lf 15349992946744) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32409244337) (lf 15966851354674) (lf 32409244337) (lf 32409244337))) (node (node (lf 8139287) (lf 34368) (lf 8139287) (lf 8139287)) (node (lf 48590489) (lf 17066890424374) (lf 48590489) (lf 48590489)) (node (lf 128667) (lf 7330599735944200) (lf 128667) (lf 128667)) (node (lf 33485083321) (lf 17623904475172) (lf 33485083321) (lf 33485083321))) (node (node (lf 7824008820894862) (lf 22588444696) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 14112034313) (lf 16521157978176) (lf 14112034313) (lf 14112034313)) (node (lf 28625477) (lf 6697144131543052) (lf 28625477) (lf 28625477)) (lf 198921))) (node (node (node (lf 51714693) (lf 218445) (lf 51714693) (lf 51714693)) (node (lf 8175442375036068) (lf 26885001246) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 15187877453) (lf 34418269198) (lf 15187877453) (lf 15187877453)) (node (lf 32823885) (lf 8317825356701716) (lf 32823885) (lf 32823885))) (node (node (lf 41754251) (lf 211325) (lf 41754251) (lf 41754251)) (node (lf 94899) (lf 7191378370007080) (lf 94899) (lf 94899)) (node (lf 108183) (lf 6202088480577544) (lf 108183) (lf 108183)) (node (lf 8495820645179568) (lf 34409627710) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 7656975893) (lf 62971939) (lf 7656975893) (lf 7656975893)) (node (lf 66944695) (lf 33338486856) (lf 66944695) (lf 66944695)) (node (lf 65119) (lf 8389841758244872) (lf 65119) (lf 65119)) (node (lf 66975467) (lf 17616926699562) (lf 66975467) (lf 66975467))) (node (node (lf 10766853) (lf 26883428376) (lf 10766853) (lf 10766853)) (node (lf 28104297097) (lf 8951013599386696) (lf 28104297097) (lf 28104297097)) (node (lf 29151847) (lf 17618529454092) (lf 29151847) (lf 29151847)) (lf 213273))) (node (node (node (lf 43855495) (lf 218455) (lf 43855495) (lf 43855495)) (node (lf 28592653) (lf 17475986554910) (lf 28592653) (lf 28592653)) (node (lf 29663817) (lf 28371402820) (lf 29663817) (lf 29663817)) (node (lf 12886153764588622) (lf 12116950016038) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 18698143799304) (lf 21917368344) (lf 18698143799304) (lf 18698143799304)) (node (lf 8470687271) (lf 17065011376168) (lf 8470687271) (lf 8470687271)) (node (lf 31765065) (lf 11291504691208) (lf 31765065) (lf 31765065)) (node (lf 64349909) (lf 16799269709932) (lf 64349909) (lf 64349909))) (node (node (lf 7610840062175368) (lf 27431573568) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 100933) (lf 32267886676) (lf 100933) (lf 100933)) (node (lf 34553045665) (lf 11291505739788) (lf 34553045665) (lf 34553045665)) (node (lf 34560929519) (lf 8386960908909616) (lf 34560929519) (lf 34560929519))) (node (node (lf 31052354215) (lf 20433633304) (lf 31052354215) (lf 31052354215)) (node (lf 54368971) (lf 16520087396428) (lf 54368971) (lf 54368971)) (node (lf 15194165801) (lf 15964430716942) (lf 15194165801) (lf 15194165801)) (lf 208165)))) (node (node (node (node (lf 83589) (lf 214327) (lf 83589) (lf 83589)) (node (lf 14107824677) (lf 8458838260885528) (lf 14107824677) (lf 14107824677)) (node (lf 31864494789) (lf 17488066181240) (lf 31864494789) (lf 31864494789)) (node (lf 32407655081) (lf 8175437794537486) (lf 32407655081) (lf 32407655081))) (node (node (lf 13766479907972) (lf 199021) (lf 13766479907972) (lf 13766479907972)) (node (lf 16380783056038) (lf 17063669198878) (lf 16380783056038) (lf 16380783056038)) (node (lf 108179) (lf 15348110221354) (lf 108179) (lf 108179)) (node (lf 15195755057) (lf 12668048011312) (lf 15195755057) (lf 15195755057))) (node (node (lf 76435) (lf 21918971934) (lf 76435) (lf 76435)) (node (lf 8739122729) (lf 8739492632498230) (lf 8739122729) (lf 8739122729)) (node (lf 63051) (lf 8174200038640648) (lf 63051) (lf 63051)) (node (lf 8953906156129462) (lf 8315628480913444) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 113313) (lf 32263436400) (lf 113313) (lf 113313)) (node (lf 20746823) (lf 26876088384) (lf 20746823) (lf 20746823)) (node (lf 124651) (lf 17614234470412) (lf 124651) (lf 124651)) (node (lf 199555) (lf 8317006360119358) (lf 199555) (lf 199555)))) (node (node (node (lf 5511685) (lf 206149) (lf 5511685) (lf 5511685)) (node (lf 31317118601) (lf 8737290388000798) (lf 31317118601) (lf 31317118601)) (node (lf 6020685853485732878) (lf 15349981412364) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 65920747) (lf 13490531108884) (lf 65920747) (lf 65920747))) (node (node (lf 72205) (lf 207221) (lf 72205) (lf 72205)) (node (lf 63267497) (lf 33330098216) (lf 63267497) (lf 63267497)) (node (lf 48663) (lf 34418290744) (lf 48663) (lf 48663)) (node (lf 34557254377) (lf 13081438616632) (lf 34557254377) (lf 34557254377))) (node (node (lf 14433815) (lf 52528712) (lf 14433815) (lf 14433815)) (node (lf 33468804761) (lf 54041664) (lf 33468804761) (lf 33468804761)) (node (lf 32817757) (lf 8597649457442824) (lf 32817757) (lf 32817757)) (node (lf 34559349433) (lf 8177090283216934) (lf 34559349433) (lf 34559349433))) (node (node (lf 30241275545) (lf 7470652178059288) (lf 30241275545) (lf 30241275545)) (node (lf 14114132489) (lf 16522768597056) (lf 14114132489) (lf 14114132489)) (node (lf 26511909) (lf 8385994004389900) (lf 26511909) (lf 26511909)) (lf 211217))) (node (node (node (lf 6907426824589445) (lf 215375) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 20492642436106) (lf 30106239006) (lf 20492642436106) (lf 20492642436106)) (node (lf 21274185) (lf 34418272276) (lf 21274185) (lf 21274185)) (node (lf 16524545476812) (lf 12116681580580) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 54345359) (lf 217469) (lf 54345359) (lf 54345359)) (node (lf 64317093) (lf 8950596987555880) (lf 64317093) (lf 64317093)) (node (lf 126663) (lf 8313150821636104) (lf 126663) (lf 126663)) (node (lf 65922739) (lf 16793901000772) (lf 65922739) (lf 65922739))) (node (node (lf 9857674860046344) (lf 65095288) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8740696625) (lf 30118297676) (lf 8740696625) (lf 8740696625)) (node (lf 130783) (lf 5850382732893196) (lf 130783) (lf 130783)) (node (lf 26130210416732) (lf 8317828309491754) (lf 26130210416732) (lf 26130210416732))) (node (node (lf 60117669) (lf 30104666136) (lf 60117669) (lf 60117669)) (node (lf 31329723081) (lf 8951425916250184) (lf 31329723081) (lf 31329723081)) (node (lf 27037223) (lf 17620140072972) (lf 27037223) (lf 27037223)) (lf 220441))) (node (node (node (lf 6558215) (lf 215393) (lf 6558215) (lf 6558215)) (node (lf 46487183) (lf 8458014432464926) (lf 46487183) (lf 46487183)) (node (lf 32401366733) (lf 32804520052) (lf 32401366733) (lf 32401366733)) (node (lf 34288819943) (lf 14315973287974) (lf 34288819943) (lf 34288819943))) (node (node (lf 18702447679496) (lf 17476664491032) (lf 18702447679496) (lf 18702447679496)) (node (lf 5588619561984085014) (lf 27428165686) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 56994505) (lf 12253577372680) (lf 56994505) (lf 56994505)) (node (lf 17075377129684) (lf 34423783540) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 7612490269927560) (lf 30115938368) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 5840189336398889988) (lf 32271032416) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 9022690991120544) (lf 12253578421260) (lf 9022690991120544) (lf 9022690991120544)) (node (lf 34291441343) (lf 8599304093605936) (lf 34291441343) (lf 34291441343))) (node (node (lf 8104935117636742) (lf 7472851201331224) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 54367883) (lf 17482160601164) (lf 54367883) (lf 54367883)) (node (lf 6489131342348980264) (lf 34401754126) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 204071)))) (node (node (node (node (lf 83591) (lf 209815) (lf 83591) (lf 83591)) (node (lf 14105727497) (lf 8741137873420312) (lf 14105727497) (lf 14105727497)) (node (lf 31863442061) (lf 15349980363784) (lf 31863442061) (lf 31863442061)) (node (lf 8460291869348008) (lf 8317824551395342) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 11278859) (lf 203119) (lf 11278859) (lf 11278859)) (node (lf 16380781481102) (lf 7049403930012712) (lf 16380781481102) (lf 16380781481102)) (node (lf 6128138514200037396) (lf 15349990849584) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 12955629021876272) (lf 15966582919216) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 55915157) (lf 51204136) (lf 55915157) (lf 55915157)) (node (lf 16255315497) (lf 8458429970553910) (lf 16255315497) (lf 16255315497)) (node (lf 113355) (lf 17615038731272) (lf 113355) (lf 113355)) (node (lf 16271069753) (lf 8316178236731428) (lf 16271069753) (lf 16271069753))) (node (node (lf 81439) (lf 7047752515075096) (lf 81439) (lf 81439)) (node (lf 52792967) (lf 17069842143296) (lf 52792967) (lf 52792967)) (node (lf 124579) (lf 6274519346467852) (lf 124579) (lf 124579)) (node (lf 204035) (lf 8600957656027216) (lf 204035) (lf 204035)))) (node (node (node (lf 18098693) (lf 211273) (lf 18098693) (lf 18098693)) (node (lf 24874666633) (lf 12528167971870) (lf 24874666633) (lf 24874666633)) (node (lf 32132931215) (lf 16385202773004) (lf 32132931215) (lf 32132931215)) (node (lf 61707947) (lf 16789066016788) (lf 61707947) (lf 61707947))) (node (node (lf 53811851) (lf 213369) (lf 53811851) (lf 53811851)) (node (lf 21043474884130) (lf 14041341788200) (lf 21043474884130) (lf 21043474884130)) (node (lf 6165082517612825622) (lf 16799286225004) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34557254321) (lf 16242534570040) (lf 34557254321) (lf 34557254321))) (node (node (lf 48050839) (lf 54085198) (lf 48050839) (lf 48050839)) (node (lf 33468797593) (lf 65073216) (lf 33468797593) (lf 33468797593)) (node (lf 59095765) (lf 7331836686534664) (lf 59095765) (lf 59095765)) (node (lf 9024343486083256) (lf 6697148158074922) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 20003) (lf 24467500056) (lf 20003) (lf 20003)) (node (lf 5912387943877872648) (lf 32244817984) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61196965) (lf 6697693887361036) (lf 61196965) (lf 61196965)) (lf 218385))) (node (node (node (lf 10231303) (lf 212309) (lf 10231303) (lf 10231303)) (node (lf 12867085) (lf 34132786206) (lf 12867085) (lf 12867085)) (node (lf 13040392777) (lf 28364587050) (lf 13040392777) (lf 13040392777)) (node (lf 31871060172) (lf 13491071125540) (lf 31871060172) (lf 31871060172))) (node (node (lf 21241357) (lf 211867) (lf 21241357) (lf 21241357)) (node (lf 64320165) (lf 14178793331752) (lf 64320165) (lf 64320165)) (node (lf 111193) (lf 5780013451320328) (lf 111193) (lf 111193)) (node (lf 16807945813) (lf 16383194750032) (lf 16807945813) (lf 16807945813))) (node (node (lf 21649239701) (lf 63555) (lf 21649239701) (lf 21649239701)) (node (lf 42966744112) (lf 34144844876) (lf 42966744112) (lf 42966744112)) (node (lf 12391577405141072) (lf 8172551308057612) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 13449173917031518) (lf 8315767530480688) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 10347921624810502) (lf 34131213336) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 8177645701663940) (lf 8953350061613128) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61197991) (lf 11291506264078) (lf 61197991) (lf 61197991)) (lf 217375))) (node (node (node (lf 19157513) (lf 221537) (lf 19157513) (lf 19157513)) (node (lf 62743207) (lf 8739764289181726) (lf 62743207) (lf 62743207)) (node (lf 30253882057) (lf 15346766466084) (lf 30253882057) (lf 30253882057)) (node (lf 66970351) (lf 34403336230) (lf 66970351) (lf 66970351))) (node (node (lf 7400970914441363) (lf 21918941214) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 24878337687) (lf 32260022326) (lf 24878337687) (lf 24878337687)) (node (lf 65389273) (lf 14315161690120) (lf 65389273) (lf 65389273)) (node (lf 31780455) (lf 8174203796737060) (lf 31780455) (lf 31780455))) (node (node (lf 81563) (lf 51181632) (lf 81563) (lf 81563)) (node (lf 27567426181) (lf 33348972656) (lf 27567426181) (lf 27567426181)) (node (lf 58983) (lf 15964430192652) (lf 58983) (lf 58983)) (node (lf 9024755801373886) (lf 8601228238968880) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 5513169417) (lf 8950594840072216) (lf 5513169417) (lf 5513169417)) (node (lf 10891856397) (lf 8952251355283534) (lf 10891856397) (lf 10891856397)) (node (lf 33483510503) (lf 6696319766251534) (lf 33483510503) (lf 33483510503)) (lf 197931)))) (node (node (node (node (lf 99979) (lf 217409) (lf 99979) (lf 99979)) (node (lf 23800925861) (lf 17062863892504) (lf 23800925861) (lf 23800925861)) (node (lf 8317833031813260) (lf 15343538936844) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 120427) (lf 8319473818849294) (lf 120427) (lf 120427))) (node (node (lf 44898955) (lf 213361) (lf 44898955) (lf 44898955)) (node (lf 29647401) (lf 12529525877800) (lf 29647401) (lf 29647401)) (node (lf 8600134121530564) (lf 16247773255728) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557255405) (lf 34405957680) (lf 34557255405) (lf 34557255405))) (node (node (lf 55913093) (lf 51211318) (lf 55913093) (lf 55913093)) (node (lf 16257413657) (lf 15417622970422) (lf 16257413657) (lf 16257413657)) (node (lf 128723) (lf 8174887233413128) (lf 128723) (lf 128723)) (node (lf 13237654827085880) (lf 8177090014781476) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 10069198377856014) (lf 8455127409114136) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 102985) (lf 16520352668736) (lf 102985) (lf 102985)) (node (lf 30724709) (lf 8315212942824460) (lf 30724709) (lf 30724709)) (lf 208131))) (node (node (node (lf 43324037) (lf 218441) (lf 43324037) (lf 43324037)) (node (lf 31321318057) (lf 8738252460682270) (lf 31321318057) (lf 31321318057)) (node (lf 8389164252630158) (lf 15347297571854) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32825965) (lf 7330463907602452) (lf 32825965) (lf 32825965))) (node (node (lf 8134155) (lf 219513) (lf 8134155) (lf 8134155)) (node (lf 63794867) (lf 16515252387880) (lf 63794867) (lf 63794867)) (node (lf 126681) (lf 5005819820644360) (lf 126681) (lf 126681)) (node (lf 32407659185) (lf 15968461967422) (lf 32407659185) (lf 32407659185))) (node (node (lf 48053911) (lf 55674452) (lf 48053911) (lf 48053911)) (node (lf 17062723127) (lf 27701320776) (lf 17062723127) (lf 17062723127)) (node (lf 113365) (lf 8317823746088968) (lf 113365) (lf 113365)) (node (lf 128635) (lf 8597104265027626) (lf 128635) (lf 128635))) (node (node (lf 85667) (lf 7260508016634904) (lf 85667) (lf 85667)) (node (lf 31327621831) (lf 34124396608) (lf 31327621831) (lf 31327621831)) (node (lf 64342725) (lf 17616918835212) (lf 64342725) (lf 64342725)) (lf 205077))) (node (node (node (lf 39654023) (lf 221525) (lf 39654023) (lf 39654023)) (node (lf 28595725) (lf 14589757521950) (lf 28595725) (lf 28595725)) (node (lf 25469517) (lf 28366684210) (lf 25469517) (lf 25469517)) (node (lf 17074804303) (lf 16377289169956) (lf 17074804303) (lf 17074804303))) (node (node (lf 12851721) (lf 219519) (lf 12851721) (lf 12851721)) (node (lf 16792295131284) (lf 15415743922216) (lf 16792295131284) (lf 16792295131284)) (node (lf 23374361) (lf 8313288260590600) (lf 23374361) (lf 23374361)) (node (lf 13096848487663700) (lf 16386415975528) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 24870464137) (lf 66684542) (lf 24870464137) (lf 24870464137)) (node (lf 36419) (lf 33340059726) (lf 36419) (lf 36419)) (node (lf 34553051809) (lf 11015017211916) (lf 34553051809) (lf 34553051809)) (node (lf 6885977045520137278) (lf 17616928272432) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 10351222038742022) (lf 14588952215576) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8177645701663880) (lf 14183625169996) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 8671741968485542) (lf 12253578945550) (lf 8671741968485542) (lf 8671741968485542)) (lf 199973))) (node (node (node (lf 27017941639) (lf 204131) (lf 27017941639) (lf 27017941639)) (node (lf 50157223) (lf 8739901728136222) (lf 50157223) (lf 50157223)) (node (lf 15421268400328) (lf 15349182394404) (lf 15421268400328) (lf 15421268400328)) (node (lf 34288291535) (lf 13491876431914) (lf 34288291535) (lf 34288291535))) (node (node (lf 18969802318852) (lf 13770109259806) (lf 18969802318852) (lf 18969802318852)) (node (lf 33201942183) (lf 13768341880886) (lf 33201942183) (lf 33201942183)) (node (lf 65385113) (lf 16789062871048) (lf 65385113) (lf 65385113)) (node (lf 33353271) (lf 6696735035905060) (lf 33353271) (lf 33353271))) (node (node (lf 41760395) (lf 16520084232227) (lf 41760395) (lf 41760395)) (node (lf 28642216581) (lf 34156379256) (lf 28642216581) (lf 28642216581)) (node (lf 120549) (lf 5992632050796556) (lf 120549) (lf 120549)) (node (lf 34560926433) (lf 8177092699136056) (lf 34560926433) (lf 34560926433))) (node (node (lf 14105727527) (lf 14039206893592) (lf 14105727527) (lf 14105727527)) (node (lf 5984585725245949964) (lf 8741145926484052) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 31333388969) (lf 7329775907523598) (lf 31333388969) (lf 31333388969)) (lf 212269))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa83f204c8c4a2e69a5669e8d661278ff645990fa16a884a6938f26683836a6a1882e3658af520bcb621ae9a6e20b8cb180dc5aa6954fd33c99a0e3f49a1a13984fe68e84aa68a4fd33c99a0e5729a2a3f4a00712e9a7d3f4d5ca68a884a6938f26683836a12a84b668e999613c84f666d9a823128b9a7f38fd23f591864628fba43da0066a18b5a36583960008af5801cf26683836a60c98361c58b720e58b5e80f882e69b55cb3c99a0e0e084da68e84c2131a052665484b212a05668e484b2128f26683a03666584da12d9a29417cc5220c484b81183e23c99a0e699a07269e8b462128fca434905e16384928019a7e1359a2a12d99966a28d6e32a859a16587e620b95c9212cf26683836a21260730f8858e695845668685ce8278f26683836a0ec83ae2e680ae81c6047811858e6958f26683841e69ea09669fa0673598561811cf26683a0468199a29811c58e695a046827cfd24618fba3c99a0e0da859a1659a866728b5a01a8395826cd662d88bae1158c29825cf26683858e69583ea686a0073c99a0e12ea005212c84a0e560931708e2e1914ac725e897e2b1608f381a08b27d8c2239c60473c99a0e13584da6869a660faa045821caea0ef60831ae87f21b8607f0c98139572d5ca69b607b434905d81de00a3ee4833206883229460736a084fa66d606f11383dd81ac816294606712da03666560632e98b31817c72e011605b1ae89261b760570e18f2668384c212a84c66659a2a814da7e7fbc13e7fb484b01a806221299c91c5cb723c99a0e012807201a806269b99ca66586c224e8715813c9de26a5fab3969a55458c0d20f74f430259fa939ecf424584e6b39a897e39e510f459910d809cd3e32860233129a813c6cf1a0044f273c99a3a0dea02280960470db85ce0ec83ae2e680ae6a0850a66d60273c99a3a0de983260d85b2672a026017806e6659a6e8119a7e12ca04d811c82e81160273c99a3a0de983260da02669f84ca12c9996813da2a80cc13e0c9830e05584a631a8a51809c5b2672a026665808a16d85921689a866939a5680ca0461f9882e69b8b56812cf1e80a604760c983680f6043455918a442603f0c9830e80ecc5632b60370c699ed80cc9222499a6e80bc6c21c5c82e1c5602b1ae8b5624986e1809cf2668e84ae68a837a31684a605281aa66d60232bf8b7a69f84ca12c999668a900304f84a53e7d1864004f4b3d28f9d807ca46210601b370915f0838f3b3ce915d805d00a4598ff5804c6c21c5600f03489a9456d05a3ccd1324564f1f0798d960dd904e4168f1e3cc90023df915a15c8dbe18c8209802d1863f44f2b3ca8fd97f8cc9e315cc523158a51454c2821844ff34628ff13c9cf267f88f26454837280151531689a5680285c6454600b16c8f2610f8c6e69b85b616499ca6a1892601b9a4e079856a4008f1e3dd820d801c4d668a4f273c985b66a1456b0798569800da8a3168d6e3285fff3cc900d409d00246190257fec6c20268b861c35ff72c78ca17fcc6c20268b861c45fef31684a53c9cf266864f830db83b13cecf3a3e04f273c991531649a4d3fbd1863fb50073168ca13c9c36e16c99ca1689a560798d9617285724008f1e41391523c98c6e69b86ba2d5806e2498dbe1b78e2238b873e69e9a8a35e8c353c9c5a269585ca0db8d9616c99ca07985724018f263f583e211a9a7a2e583b17facfd67f9d18a4015fe31399a651f0c37610185ca1f0484b665831267b47c31f0800a15c483f2128a2e20f5fdf2779fdb29f8945415d1664154c6f0de809a2e183a5055cc6e05584a57f5cf2a43e8af57f4ca6e2768ad532accaa2bf8cb17f3c37202b83b57f2cf5e7f1d1ae3e85a7302a8b960ed55cb1ae80721b886da572875224999c9572da861d49a7156dd5ca5718db256d5fc337a8e3e545c6b2537d17245d90392b1ca962b28ac63b88a4621c544f545944e5388bca5375fbf4529079545d5165178bc651655172f38bd25454c3b35d8c3730e8afa30d5fbb2a5891227689a9684c3fe0f99a117edca9623687ce21d5fb30bb8341778ca9a7e047930db836a0dc9de11ddc7921dd89a9616d85a61789a97ebcc623425f6b7da83520bfc2fe01147c32e583b91edc7c225e87b57eac6c224e8b7e1c54f133b48f11318cc623178a517e9c9fa0b55fa30bc82f60115f9f27e82d92fad0da2f9d19642b4ae72fa8ae62f95f9b46590d97e5c7ca1fe5f931f788817e3c37a0df8491429ca9e26a8ec22944edb2a789aa3b68a513d1cf46429495f25a895e3ac5f8b2a687261f388d621d5f872a588e27e0c72621f5f7f1c98a9623888757deca9623b8a722b45f771f388357dcc65e27f82d90b7ceb23ec90ea46f42cb0b789820b2415305484a57dbcb8e3128cc97dac2720be83517d9cb663095f6304487b97d7c9d618c8e397d6c67a7d35f572a189b22958ab17d4c2ee0d15f4f09783357d2ca5a22f87f97d1ca8623489ca2ae5f432968a8622f9f3f2728aa904ec13a0508a51) (ReplayFast.packedGroup 6 0x275a18a3e84f3700490d23cd60db2a4a0d986ac24e0a861a703982a57d3ca921a19f4d42ec9a20b3509743a90b9412cc367714f734128f710aad1ae425429b0aa895a0a661a3834903982dc91282d4aeb2448ae9867cbd227380ee1c7889e1db619b43ba19741186b5451d14a451619326089a639b500740182d5863d0321ac618b46b903245a8f8a1ac8e3e10b82a5778c8e677861873738b313f7ca923f761831938fc1464ce3a181c606464617f68a90350b7ca8e0b7616f275a16d85ee14e38e5f9b2a39f9985dd0ea4399f4585cccee3c560072a18a5e3a0a0053e8cfa246a83362898eb185bc2a21388e39181d19645b460318089a618160f383c8e310b7c2de0cd616b08b826e859c9e60b461632438db224c615f27ca0ef09b864e83b615b0cd8fdb3f686b1855cfd21ab61537e88329853cbe645b614b37a99c9572ca862718a5e5725fdf2449fdd851c9fa0b4614324386d224a613f01d8175406d1ae406613b45b8e3933eccfa84c61378009169430d1ae430896d84cce0a3848b317f6c9127f6612f2899fd184ac91208b89e625161272a588fa27a8ad1411d04a411612346e90a345290a1847c0ea0a9611b03a9991801ceb28018ab1845c9ce844cbc638f610f031811d83fca960d6a0fd2aac9c22318aa9842cbae30b610703a8005840c13a01160ff09f868a7d460fb03a99d983dc18e01160f3258876d83bc22a0b460eb29c88f62b460e7259829d838c0ea0a760df27088ca2ab60a740c904246b90ea3e890e68298335836dfaa09390ee0cd8fb74128fb5407d17640760d7437a0d345d8f91833ca7682e4fdf3f78335832d1964648ea1831d03241091ae43a8fa243983362838ab16a1c67e6a19fed3f4cfd246a606f81b8fa1830ce8e3a28b3180fc91a3a28da13eccfb280f86ad82fc91229e894582ec91225160b71b9893d34aca5e2a19032435918e1ab8ab634a8ea182ccb6232860af244893d82ad0ea4394c032a78696049ccee3bb412304880160494bef3008bed829c95a2ac60a32f0861a39d4d0333e8d022cc609f3728dd22cc609733b8ee1821ccd23378b3181cc9fe0b458372a3983581bd1ae43558372ac90d646b8fa246a9835815c9fe4585a6f2a39a6d66dc9be24399b5814df561aaa047439a03f43a904180dc9f63058e75808ce827d59fd2801d0d6800d1ae46a5fef2a38dfe19f8eb17f4ca8e37f86863ac5fab2728ab17e6ceb26a1d1aa46b90321aa5a831a08a9269bca5e32c99ca464895646590da2ac422708982160115a671c987bd693d1663a75a2b465919142bd0ae41cd19641c50b345d90b1686c59a18259cb2a38e8232c8eb2464919646c59b724c82a242b91963e358370cd896a3ac583309982d1572ce9e2ac91677e691912fbce022a78bee2cc8e8e3348ee1458c26e0b450fb06081d9403cda63a7500b43a8fb1401c0da076500338e8ff743990ea45f4fdf1aa8fdb3e88fd346b90313f0c26e38586093c8c67a1899d5d32cce823a74bbb2a59fd12bcc9de29f89412baca7a1b9894120cc63e27582a520bcbba2ed89a91ddce163b947170df8bba45840073c99a0e0019a3a12a84c61309a2a69f999615bc3827fb44e345f83b343a8f990e4cb6230a436b2da877630c400f0e09001001c84a69383b26a18d963c99a0e2d68392699836a60c98361389a2a0019a1a0df84ee13a8cb26a099b604c849e3fd916640290fa15b857617085c60039a562bd84ba2e28b8e69fa06e69ea09a03480ce3938e6226a40071389a2a2129a4e0ec9a863658f266838392699836a174856e40391323f78ffa1c599b613e9a823128b9a001471704c80ae821849d138c84a69383b26a18d963c99a0e0e49a660da84de13584e266d9a1a6a085d202b8b9a15b9fea0ef43b33c99a0e1c583b22cd8b522d19a7e69e8d664019a2a3c99a0e1c583b22d19a7a2d4882e69f471730f87166a0883269f8b723508ca11c5c84a69383926998cb268685d22ba8af230f8f26683836a3128c4268a9a7e0e084de1c599b602b83be3f5918a3c884a604a801207985ba6724cb313584ee8089a290ecc392699884a6938f2668383b232c85d21719a1a69584d613b9a2a6a08b8e69e8e5a826a00532ccb8a3c99a0e0da8cb26a084e213b84fa68a9a1a66d8b9602b813269e849e2d98d4e3fd91663f683ae0f883ea7ea8c2932ccaee2129a4e3c99a0e0da8b9a68684d613a9a2a66d81321278ff6459900a15b48333c99a0e13888310ecc3b269f8f26683983260d84ba68a838280c84ce665483312e9a290eccf26683836a1c58b7220c9a7a8009a2a0ec9a1a13a99b604c849e3fd91663f08cb2107a03532ccf2668383970da83950ecc392699884a693883269e87163c99a0e0da85d20fc83b281d839520ccd662dc8f266838ca23169a2a20bc82e12d999520bcd662dc8ca23148caa60c98360c38831001c3be001849d0e4cf26683836a3f495ca68a84aa12e84b60e49a3a69f999613984f213d9a1a66d9a82)) (q (ReplayFast.packedGroup 6 0x7d9c92a1c69f658bdc90e1ef87b61c686ce4198be624a62f38b284e287262ef01e81197d9c6ce1eb4b132d99f662c48ddd89bc77242b892909dc27689b62cf05ba2cd8bacfaa42791558b9e2ca1389f5d8b8c96638b82a58b7c07605d802604662db31c8d318b5cdea3ac621f05ea21d878cda687861cb18ca1c921dc72621d62d305b80458a9cda68a962cf1f588398b2c25218c82a58b1cdea80162c31c788598afd0c644262bb02087098adcdb28accbc683c62af2dc8e718aacb7232862a71b3892945dc28245d62a33ab8e323a58cb62f08c72363629f33c88798a6ca5636c9f562facbea24a62977f183318a4cbe64368ab18a3d08a42d4f473d1914d854ca76854628b09c80458a1cdea8a0ce823ac627f2609fb189ec6d27666277036876589ccbc239c626f15e81ed89acb7e1c3614f853892984ec7ce21c59b726f8db2299893266d8be625aa139899ca762b5474737c89be2438db22999f5e45a916e4308be61d18929898ca22216625f09c81ed896cf36432474f1d390c1895cb6a1c351530f086110f2c3ca45447631d88e31890cbc61dc623b43da23a89086ce369894d894c3c2125624f3c68f75892cdb27d7623f0a9a0d288f62473fd8ab91d8c9621d862432f18e4188fd0de2ae623b87690f62f187622588e3d88dc7ca21562172878ea1837c676831c3c218060a730887b5820cb6a1c15f6b1c987ad7cfc62a7cf5a733698e95684c07a0208941465c282462c0c626a518729b8ad145dc27601151730aa90813e4cef63e451572a2a2153e6c9fe3e64f672278f65452ca8683151372a1a0a544ccaa27da4bef3bd8bed449ca8683751232d3a081446cc5232843fb0fe9a1115ac37615a50eb1029a710ceca920ce43af0db83ad2aeca862ae45730dd857115dc37615d43b70db83b50efc36e0ef449f0dc849d1b6c6ba1b646df1ae86dd1b8c6ba1b8485b2a2885924cc90e24c492b24389292adca862ad4eb32a38eb10ccca920cc433f2a4833d3adca8e3ad4eaf2a38ead3afca8e3af48672a28865218ca8a21848572a28855217ca8a217506b43a90693dbd0ea3db507f43a907d431d18a43151034629155414d18a4144f7b4628f793efd18a3ef50ff4629121422d14a4224f6b4528f693fad14a3fa496f45d896d43dd17645c508746590853ffd1963ff502f40b9135434d02e446506340b90611c8d0d21c84f5b4348f5940ad13240a4f7f44c8f7d433d1864334f1b4618f1943cd1864494af743f8af5433d0f22bd50cb4408af5431d0f62bd496f432896d41ad0ce25b5067431896d1c8d06a1c84f3f4198721004cf3e0044f2f3cb801188ccb960eec36e0ee4aab2a18aa988bc25e0cdca920cd4aaf2a18aad82dc9de29ea0b588ac2ee0d582660d14ebb2a38eb97d7cdf27d75f5b2a49f59857c3628576057197a0552bcc9122bc602b01ba029823c65a8235fb32a89fb17e4ca9a7e447071b087051c4c6c21c44da32468da1054c38205441ef24781ed0e9c37a0e943df0df83dd2b7ca962b74adb2a58ad92b5ca962b54ad32a58ad1253c91225349432448941252c91225247e31b287e11c2c6c21c2470f1b0870d21dca9a21d4ae32a58ae11cec6c61ce44a70e084a521eca9a21e48732a6887121fca9a21f48832a688813bcca9e3bc4ee32a78ee13baca9e3ba5a0f3c99a0d162c3861625f7309b9f710d3caa20d35f532a89f510d0caa20d043472a883450d2caa20d24ee72a78ee53bbca9e3bb61af27aa1ad80fce0a80f41570e081557dec9ea7de4227011822609882cd889c9f63058e71888c1f20ca609f3a38e8a3378bee8278e69887c68a0d4caa20d441272a7867604949472788a7e2448242251621b1ca89a9885c3322888859251cdd62515f3f09489ca2a182a68359f3d884c7ce210620f01d81151dacbd21da620b2a6872626a61fb3aa8e823c38e9e3058da639c61af2a58a7223b8ad541de1ae41d60eb468908f43a908d7ead09646850e72a5a0e941ec71e7e5876641cd0724214f9b380866a3e4ce6e39d8dca2fb493f2a19faa43990de43a917645f8f9246b476b24480f2275864287e896a25882a63e58f9a45290ea41e917e1da8e421b38da624f6207452896241e876d46bc9d619080f22f491ad2acca862ac620318b8df238e61ff1818e9d87ec91227586422f4a1f638f896645e917e45290ea41e8f9a1da829a1b381f225061f7275864203c8bd287cc2a61388e3d87bd16e38c616b193a16987aca920938335879e0d20a961e307ca0b93f4cfd21a961df40c86ad876d17641d61d78358299874e1a20a961c32559f9946be1c20a951ab46b8a8e46a8eb1825ca9e825583760d895a25582dd3d9c0ee3d961cf18ba1cb37c8e3d871caa287147772a886921dd61c71a5834541bc2aa41b5f832a8819e7e0492f243892d856ca9285661c325a8e3d86fc63a1ac4f6786781da41d91763d961bb1c7876d86dc2aa3d761b334e917286bd176450618b3808e6d3e8c68237a863a2a4824e) (ReplayFast.packedGroup 6 0x21c656f1e68b6a02087117a1c9fe08da0be7a1894995ac3628d541d322481d18a3c9b68a365672d88b72399656327088962ab655f2708ab981bc9522598aae81b8335956c9ce2f1a3f9955cc0e39c5e87381826e39c82d676fc0822da879a1c35b2f7729d363499dbd685c22e2505a0b0608f65681d14643843ff68284160ff842e6815a0b68284220fc9a15682db2e6825e4b7289cd20fc9d4d78ac02e00ca1316b2cb7a0e9406301a80720189ac9788cf7243b5e0b2368ad177dde0a79284b27885b1f7899b1e1329e4d319c1563199de70548a516dac4ba71a5b2f1029de56c1db2e6c184ba12d9b696c1de2a12f9b056cbde8677d84ce6cb655329b89da2b6654f2e98e1d952ca062ab64b7307a4b5835c9ca23280ea2aea0d68b264c3024809a250648b0978df22718686930a2479228ab1844c05287a833e28682ea0b980a625b820e1afa24d83dd0f6834a0f52bac9c6231a246844427b277a0b62ba8da607c8279176c36e0dd85d9951cfae4288faa2a481821c7896e2848859950c9d60a8653f275a45983dc9d683d9f5d878ca1e215616f1b3877183de1e20a8427b37ca16d08fc27294c9f520bb834a08f827a83d653b2778ae9021c08602389410bfc2720d3834a09e82fd94de1323bb653329f9f5209c82ee260827a0d2832a2508136023804594bc54a74c4cfb3b98cfa3ba652b3a5816a8ff65272728ab1948dee206f9b9d947c3962f7a51b4348fcd892e24a2f7651726089a21ee646b91aa22d8a4c4c677f625f295a2910bec2fa897651338e86063a9427309c9f51943ca463ba628b09ea289942c9ba27393dd41ad06a38f617b36ca17992fca7292f650727a88fa2b8650303687b193fc6d285ee17a24a628f29886d28a364ef1c7a4ed142c4a6142a4fb3a38ef193dcc8e3a864f337c8dea594541b271941993bc0ea8d864eb2828ab1506c9ba27594191e7ca6224c477f1e7877e26a4bab2ea8ba626a57ff50889ca5ff64e74218801938cdfe928e4a22ab64df09482a1936c6d224b64d77ea8cb17c7cc8e1b49f1d934cdea37c9641933c9d643da0d238f896a0a864cb03a99fd90bc6d290b64c723a8add930ca0e28282dd8ddc9ba36c8a668dd616f094a16d92fc8f62b764bb27a8ad96a5da9666a81be6ee64b71c988e61ef64b32348ab592bc67a097a4ab45286a91bdc6f608f8af1929c12266964a346a90d5927c6420398299926e0d24379f55925cdb238e649327d8c161eb609f3808ee68278eed923c01a04662bf8af8be1869c642869648b84b90d5921c8de21e620f030a20d920c6ca294647f33b8eed892d0d20044ff78928ff67d5647b03b81d991dc6ce20e64732958aad91bccea21c646b81b9f55919cdb28b9646339d8ee63bb8dd22e8a0c1917c9a60d4645b03a8bc68bc64578308ee1914d022407900a7d3d1b67d3644f37a8e39912c3c212350cb432a07a1b6644730486ea1eb6443039a43e190917e0ec82a50e6c39a027643f1908bca390643b3088e75074c18207464370608331417c7d22a0883a20d83024175f3f0399f3d33fcc1a39a4cf733f8cf62cc64331ce89a98b0c1828b0628f24aa28e202642f2989f968a38929419da2a419506b41a917d8e8e3a20cc642b2df8705862cefa86264277e88046908c16e0ca641f82a8ab1906c6620b2641709a811d904d0f638e640f0f08491902c72621c640703e826a0b3640329ea0be2508da61b387618ffca1e20063fb43da1da1d863f74219a2a8fccc7a8cfe33e1fd63ef1b49d618fac97e26982cd8f9c08e1c263e326982d18f7c9fe306866e39d62938a489318f6c7122dd88418f5c3528f4c18e06580458f3ce2e75b63cb23787ce8a763c71c7a3257ddc8de7dd60f303b8bd283c63c33bda3bf3808e758eed1062f64f933808f918edce023b863b325e89a20b562b787690f68ad63af2e1a0118eac9a60b663a709982d98e8c966216638b08aa389089c26a089498b2628a518e7ccba8e6c862217896628883318e5e0020aa8e8232e8eae25888618e4ccb63bc62a78a99fa58e3cc4e329638b19a82c98e1c0c2123638326788818dfc6920d1637b2448a52250832a02388168be407b01e83298dde17a24c6373023870d8dbdfaa3a562234218be6202892e057a2218daca8e0948dfe41a91be3ab6367215a1223ab636309381820a7a35f834a2e98d6c13605d487723988758d5c8fa29d89ea2b563530bb827e8d3c68a0d1634b1c781828baa347876876d8d0e1da1d960e71dc876e249a0e58cfca1e3a562a727d89a226987ba8a98e718cec27e385869218262e32748da625386ce1dca2e21d9633729188458ccc082046632f38586923bc632b093a32706091558c8cda639b631f4288fad8c6c96a38e63172678e758c4c64a454630f1f48b318c2c68a4546307383857e36863032878ead8bfca263ac62fb04e817584bdfc68009f4f84b9f4d461c9da4614cd71f68cd621c62a337a8e8225b906a46d919a45fa2a184ddfd284d9f5d))) (q (q (ReplayFast.packedGroup 6 0x43a456f0db80562d190ea10ae0760e544270e084a62c88045103cb820e943f72db83a50f9c3f662943af179842a2a78aa228a89760f9840e164859a165a0ba0c698ca1a685f6170989662998aa01a84260e58fba80283ae02a80ae609a58661d44272cd8b5e2d68b5265a996e023a02d103c5e610a831a632899a10a831a15b89962a78aa2619869a18384fe63a98ba62c84aa12c98a660f98d90fdd8ba12a98b10f9c5e615b842a26589760c6842660e85921668e6e39ca5d20fd83e617d840e64b583b15b842a0c685e6632986614d98b928ecb6e02283a5179c56e10a89962668676643861218283c2165a59e28e85e618d831a6314a3b26689760c682d115bca962a88a2a25d861a16985aa82e856e643864a967853628e949e264949928eca9e2a586825ba96da264e19a7d545e72a785e61a093ad179caa24c9456f15b842a0c698c915bc5a210a8a9e2a58aa21a68652264856e1798f0a642992612a9945179caa22a7869a179865226485c216a85a616384f213d994e627994a65e991a62399760798d9602b8b9a15c9fea0ef49931688992642997213184ba65184da64949932a78a963c2442b10a9846264983a28e988213084ca61e988a623983f16d983d28ed83a264984610a89962668a3a612995e97a983e615869e64f84ce63e8592979585764a84ca656583f2658a9e2a5897660f584b2658a9e2a5897664b84c21329902658996616d983f3c28f0e3578e7160ec992611842a60f9856614869e6178a3b60e859296b499310a8992265899a25d8a3a60f84f213a985a63f990d28eca3a6118a9a2a5899a2a88976612836696e84f213a84de0b598fe02e990e068992200684b612f990265884666b2584b611842a265899a6129886623990e686a5d1612d84a64d9879611c42a61185a2618988661e983e6439886192a59e14d84b6620987e13598fd618d8461689862192864e61aa59e14d98fe14084ea63b586b2a58aa20d998c9618c5a26118992265899a25d990e616990212d84c264884de64b5847168842a60e984613c9879611c42a60e984660f984b12d84da61f584710a84f260e5843365857560ed83a610987a63e84ae14198f1610c4c212d9882141991d60ed83e614984612a8506612442b2a78a9610a983a3c28f0e19489922658a9e2668aa225d869a643985a1689902130992e35b84ce658583b61c842a28e9842651986260e804e61a85a2169858e16a990a627994a65e8d960798b5a96085c217985726468f9e0fb8fba0e565832a78aa21a6586b6599872168990a64398fe12d84d664958632a58aa2968584310a987216884c2642442b2658a9e2668aa2618842a610994661ca582130990a61a8699960d94661c84ae649584310a986264d84da610987164dc59261958ef61498fa12d991d61ac59296c442b618986a63b99362658a9e2a589763c28e7216d842a96059372658a9e2a58aa225d8f0a39c85b6963869963bd8ee2a78a963c28c1a3c358ef28e98622a88a9e61a99360c5986e1a68a963c28e5263b83e6960586f2db986d64dc99a25d99360c582d564dca962a8836561bc47601f83a5117c45e976586b618a5d216698672658a9e2668aa2969586364d985e615869e61498726158a9e2a58f0a3c3a5be653a5d23888d0e3558d7a618986a16d986e61998462e38c422148b461078bda33290f244159379779936659995f651869e6575937977a5e297a89962a78a9625d8f0a3c38e7235d8c1a967854e06b993597ac996266859a979c60a64365e3977992e97885b61309901978c9962a78a9625d8f0a3c38e7235784ca65865df265899a977994e974859a16d860a64399621339901977d966265899a64398fe18284d6164984364284b66494ca72c38ca528ed84228e8a2a0ca85b216985ba62998ea97484c262e65d32658a9e2a589763c28f0e35e8e7196fca9e2a58d823c3594f2a78a9635b8f0d60bcbb20f7440f653840e64044272a58a9e97443f70f88a9e2a8869a64b994e0fd842660b43db2c583da01159172eb83dd644c0c202e8521643ca9e2a8a5be643a5aa59d590f96f95d563fc9962668616163861163bc5f617985bd0f9c3e664a98fa0fa990d0f9c3e663b840e64443e70fd83e663f582f645982e976cbae975c0c20f765d33c298e987cc24e87c65cf2149f6d972e07696465c72d68d9636e65bf2a8a5be970c68219f946996fca9e57e8a9e2a8867a52b65bb2a58aa296dc22a0d965b313f860d967ca9e2a8a59d96bc9962a7899a2a8869a143860d96ac68652265a71a684e618343bb02a83b9961ca9a2a8a585968c2c20d9659302ba591967d542511a59b1a09565965c0ae0ed65932e683b5963c64a912658b2e583b5961c13664e5e871948dd67a1647326ca471960ca9a2a89446060954d95fc3b695ecbde655d0d23f9593b02e81a110ac42a655992a10598fd641c9f22b6442b10a993a10798f910ac40e10a990595dcb7a32b65731c788962164ce33388732) (ReplayFast.packedGroup 6 0x20262571e2a255995c88690f66530f48615993cd3a4518f95992c9ba858559303a80e6564664725f898218266433668e9198fc182216663b02e811563fce8263f663750a86d24fb663398a9d6d98bcafe2c78ddd98adc6a0a599f5989c276385917601183d2184660f2df808e80465ff983a5fd988ca6a202a0ea3a5661f3a096f5986ca7e16ba5bd985ce163bb661332a9dd163fd8fe8a1497725d8a5104fca9e055813e2948e8e129660f2c08b1e327660b3858ef23a3a14e0f0800e147579326e89ce5e4637f8df8e39981c13e05d660329fa5bf7f7a5bd97fcb723775f4f3ea9f4d336ccda38c65fb29f8a512e7da2a93d479f5a18bd255546d72f48a621b49f9d066c19221f819a01146bf29f894d02dc90e1e7892a43081e61b580b62e781fe3de86bd8e1e38612665f703a95d997cd0f69134e0b382a47d8e1e38604642770bc8275977cdb297765ef323816a200635b01da35997ac32a04d9e51977ce8297764fb27ea0ed2fac0c204748af22b86d22fa8aad8e3e38e93e8c9d979cc8e3a665e30f58b31977cc8e3a565db0f5a0c1974cdb222fa529970cdb294ada2a4218a6a323a52996fdffa25365bb2799bbd7f0cbc21ef5fab27582a638f80da2f084957bed14640f5a6736c9fa944ac67a57e4feb97094ad3f6e17e3a64ccf27a88e26994c773f6833d10edd5e2b39ef910dc68246a895a7f0436f55888c209389d60398bca910996a87c8f8a3e5896237b8de67f182aa3fa91468ca843610e8d3a34d836e2d68c7a31d8cce4ab90c644a65b31f281820cca31e21665af3698db265b955196ae1b238f64e79399ef1969deb674765a385f86b5918dfc6800a461960c67a093863e6599f5e45a91827f19046960659f093863e1a091aa8a191b646fa0d2402883206c833d961c6823f78a267e65023093863e408901a0ec900a40c8832960c33e06c86b1942ca6a093916a45b917e7f1908668a83b23a58832289a3fe0698331939dd322b39ed990fe43e75b63ff282a3fd46acdea1a086b2856903228991a9924c7ca06083320758a0e9398f61918c6827afe2d6289a1e97addeb62b39ebd90fdf162b39f018a6dfc6800833a289a2d54c7ca76276931d7dfc9d618f8e3d453cc827df9f861f18cb6200914e8a661f3275a1f18f8c8c205a8c822028d3a453d08e45363b738ca37f1818e958dbc382854813e01162f32fc8c0683062e733b868e14a62cf37c8dea5855def08a9ded8b2c6c624589a98a6cc8234c5f9f26e9f9d329c3922d88ca57bae29a7ba8d627bc629b35d8d6a7b95ea762289e689a9bbd089c9820895e7f25c898e0b35df777d9e7e13184aa7a95e7f7bb84ba79f620f6d889266b161e32bf8b0e30c61cb09881ed869c97226382d1862c97e8f843db0f683dd035c26a035614f28c8a4e0ca613f0e1837e18350bb25e90b981dc0ba01d811d813c22a6228a7e2799bbe2df870e684a03316a82c980bc2f608a866284f82c97fbc54e54c4db70bc83861628b2a7e84dab2b68ad623e8f052bdcdb636a85767ff8af538dce362558e417eaca6226e8bc61b49f9f8538e4160fc9ba60f51531a38e1609b86564545e5305d8329064c1927e45e0b09a80fe0b35def044a4196efc22e7f65acb08a86620b45a1f37a86826725a1b15186a5685c9ea2388ad565ecda665bca7665b59777ea892965cc97a2b5596f276824282e4d0b15086a5142cb1a0df83822c98d0a147414b052850965ac9d68695967275a2e5658c9d690f595f275a2f13e6cef63e6595b0e0a0310f6c37e0f6594f19fa5a95ffd41a5ff594b26ca299651c9d68724f3f275a2c91afc6be3cf47231af87214c1ca9e4c1493b2df893964fce827fb5937114a20d64bca72782592b275a509649ca828b3592309fa37d448c066448583b2769839339c362339591f32ea1e23ad58373a0868260d591b2aa88c64388eeb4518d39382ce12382a0c28218ee9643c9128134857225871e215519337a919232c58330d5983145cd1721fd590b1b08a7e4c7c242250530724586c627f8e0226a53034c09306320931d4c0cc8e31f9301640c22a81558ff46c98fb68a8e95622ca7e62258f32768a6e82b58ef1b0988961fce92294530b26d89ce4c2583f36c983d104cbc641d43ff11983a50fec3fe61f83fa77b841268758cb1b086c627e87b9631e5167e758ab3ac989f25a8335623ca9e24586c6618ce16618588b2799a15621db4a6dd84b26cc58831b286c691b587f0ff9a3e78683ee794587b1b086c6924587711a8a3961cca7e250586b2788941619c9fe24586c6381986309b89a9617c1826ef585b09f8611615c63e9505077226a1ba41d8d39612cef68ed58478e38c9e3148ee160fca668db8931239c8e67da583b29b894124ec93a1c44ba32e88c5e2cc582727b8efa380a4628624ea715290e93a6ce9a2828ea543acc7e34c4ce729d9905336cbc29634a2b2828a26836499b3398cda2cc4997560957636c958517dc182597440f022840d179c36e)) (q (ReplayFast.packedGroup 6 0x45395ed881ce161a38ef13e5d1b618f824e27587e68818f965a0968a36c8c7a910a582551a3b6882c64a32aa43d3e5ca6a18f80ea20c8f8e3e58be6451a20a36c96ce31e855a8b9cbc634e620b275a70285096cd881c8c222d968946dca6a0938a769c18efe2b190be46d8db25a096b287ac0ea060871e8d7883146dd0be96091b65769a67385868e91f51b709389d603a88323e28f8e7f182aa2f9a3c685096b142fc8b6224967d066c76a46d863e29d8e225b68db20668f065bd8c7a699969627aa2062b4419b36c863e066a37d239cf6a076419b18f99b607c8db24af92ba29a824e27588ea42f969627a872696095fa33c8276066a1ea23987b22f080da138ce42138883187ac6ce0209f9e2f08ccd42fcdb229a824e27586d224a90be3d2927703a883146dd1b62668db249d499b18f89d637a868287a476b18f824e2758a761f9891265b931e27682423698dda37386c21b3876a960899a1bda706882a2e631e88c291098fa55395e2192868e385a38e90f62e724489da65b8da64c786c21b382423768dce26686f68828a769c1a26f18fa2e65ae620b960863e29a824e89b8c7a230a50a38d8bc233380da20ca3f63e3499b369a58218f824e1b087e689a9ffa8dc8016006801e020899a8ed8d0288263b7576a70257b620b18f824e275a20a31ea702230a442942954638d83c21928bc2124620b385968a03a88b61a380063bb8ef22b3a14d266ca760cb8efe2b181a226695e297d8182670499b8218efe9bc476b65b8da6276931e18f824e29d87e6388a59e96095fa1daa20a1f98a76093863e65b931e276a59e369a58257e876a1bd824209d92ba1b08dce37688fa266819a8dfd6c68b9c89232398f9066c726066476b369a26a7fe80825a5876a9c095665bd855e122c3c219284898a5cefe91f626f29da7064a487de57b620b3c196f64618c7a881c8c223898fa5b143332898331074c1d259c61f34219997230816a32088013e9c17a32d9f85074c24e29d9996074a1f29c1966259aa20659788c231e816a970854a3e9a491881d99629d81d287c96629c1966a453c8c229a816a970854a4538f6205e81d587cca6a09389d629d96625958db203a88b61b4892a89b90aa2f19fc60aa966a8f18ac6597597787ca2063e54ac73bf8cea23aa4c62b18ad160fc3c2157a2e5074d9769ba824e59d8dea5988db224389ea29a89d62a48c8e8a5983e977816a8dfa3b61b3829646391a22f090c23db871a07487ae238965d65dca6a275966259d965636ca5de1b49975665d96e4c78dda882863266566fb31e8e95665c6ce1b08da6276891229da29649295d605a99961bda7061f7966a59788c2152818294aa6233d881d58a5cc8e29a824e388a6ea3a5816a46391a29889fc6423888622d88922018ad228887c63c1833205e965621d965d882d31e65b8dda88286c236989d629d8c8e05a99969c1966a230a52a63e916e597a29638e599727687e689aa3725959a1203a88b666599a62b39981882d96e3698c8e9be583f9ba8c8e60f96611f7ce1629d8a968828726238828245d8ad27e887de2948ec621c67073bfa12596cc6ce36998f18a5ca7627688e22b487261bd924a2448a963788df27ee95d60a091767e887de9028ec629458fb29a824e275818263e89628df8e3a289a29645a58fb06087ca29aa5b22168a2663e90999c0c9d603a8bc60a984e238d66ff3078d8d9bee6ea29a89d68df8dea59d66f7598966a69996559bcce161a38eed9bbc1b60cc66eb3a096759b9c3ce18340b302c82e60baa2f33cb8f7e07f585737c862638e4c272d88c252e7cb9e4e7501f18f90f6834901e6519f5e615883217585de36581e68bc66e31a0867a59062f315d9fea1794b9f8bc966618fa6ae2e766df090a6c58bce2f2599863e2e762f3599a2f25b966db411a6d714d86b58bcca6a19d863e0938e229ac928a4a18e16323a17239f8ea246891a60ec904620c86b6036853214d854655596de19283c28bc84959b4cdb296066cf36c8e9d3f8ca6a3f84b9f09386aa3f796e640d8a0e2e766cb40d8a2683266c307c82429b096e53f8c6aa3f88fdd9b1cdda7f666c366d96c985ccee685c8ef13f8d0362e7ca262e74f373cd8fe146dc63e09389d62a48dea1a08e823ac9ebe46d91be45a8f8a4028e3a20c82a236ca1117afdfc68009ebd9afe07a1b766bb3699fdd9add0a242d66b359986825ba66af19e95e9982c55e33ba6099aac82e0f766a72c58b2a387a2c961fcb2a2c886ca61f66a32c18b16309669f2c28b1a0df837a309848d9a6ca1e1fe6697119840d4d7c0ee4d763e32f186d2152a3e19a4c09a8eb668f1c287067fe80822da84999a2c6d24e6668703a95459a0c0ea680667f039a67b0489a0199dcc8234e47371cd8045914e4521a185d587ace3a45a9fc6800a2fe87a66731e98c3599bcafe2c08e9199ae3860408499999c2427f7666378b84c26dd665f276a0ce89a9839996c78e684870d202cc5a12947ff1ff8a06) (ReplayFast.packedGroup 6 0x4a1928a55596ca31d9fc640681121bd822e5ad833e17785d61c98d06064817a0ea856603540b70978df22a489ba2988e3a45a916e7f1901a2f980b60cf40d7035a1ca011436f195816659983320db90ab369a5ba5fb436f153a6ae1ac903a43d90327f1836e38d95ea2f2825e5b7833e05e818277896b5195c332599865618e90a9195c3321958da696e96ca54c865542ac22a9369555195d6663f696e50dbc54e1ac865640e895a254836d195c54e1ac942a40e896a258836f43d8c7638d8bca33b8d065fa41675ba8166599963a5999812059c6560cc87e609b816618690aa5b281661f98332195826e18690aa54c836d42ac22e988436f9ac86565e496865b288b637a8a621b4892a42a90b67fb9fc6800a29a7ef81a63ac876628989660cd416719583320db8da696e864e5a196ca5998166195962a0cc8da696e87e61b4854255596de157a68e7ac562b6ef96850dbcdea9ac865659983321f9962a5a1854e273955638ea5de45b96ca2f9836d427c9ce4275fef42a90b6800908a9a68eb16efc54e2f48435604c54246a825e57a46570cc89fa1958da66ef97ef5b2953336c96e5195e6b25998332195963a54c96e958ec62657a553327e953258a895a254855a1538c765b795565ad811292d46575baa6b25998332195863a08aa4da96b95bd195d62a14c855a15396de195955558acdea46a895a50a55339b8a4d227e953258e8e3a044a4b658a5643386a21931dc1821f28c75195c1121958c1e894563b9b8a4d238e942a43d855a58e9f4e604562b45a9fc658a96425fb825e060833d58ad0f645a9f4e8a6818258a55337fb863a18995317fbe6e29348e3a50a90f61539fee7d395c1993cc8296acdf21558bca18ba5a902dc5de175818202d590f08a990e622662329f89e67a99a120b5616f45e988a7efa16d977ca7e279822e7a99a12944590f2a7826e385864e643877a7e965c32dd87051d8c9ce1d8651309b86560b5650b37ca51193dc0da0b264131a08dea96186aa256a41240e64db09b81121959fa58bcc69a763620b68aa1f329aa4f52e7c26e19382d50ccc3322e7509f15094291feca1e66541671568bc610d416329889ba24388921f28a921c786d2408909a42790862f9896e1fea4da095825a05981628bc5f971528d393e9cdea800a29a3e98eb9657c8c205a9f9666558ff288a1f145cc9ea2388ad1424d046424433306683324ea4c770cfa31e8824807385868e8a5476324a90b62f99fbe45b87610ccc19a0cca50a0cc995e06688064e68c764e5514f2f28e35201c8060cc9172066939a45393a150ad51638e48070cc995e45c819a29da70663f880650a941631dc182224816a150a5c29884807201a5b2501433365e8331201c1821f2868296791ba46f90a2402a20a259833d0cccc7606688064c786ce29a93964e887ca060889231e87f6420908a7f182aa467a20a3a589660cc633f15686b5201cc7645c995e0668a769c193964eb87ca1a0880531dd97a45c88e24618e2227a990a1bd8912657819a63f8f0665b82429b18dce27a91c64e887de33d855a4db9f86189867a097817a31d58ff6578a6a63f8a762b1819a4eb58ff32398fd45cd95e06691728cf938d96ccdb296bca6a687633f8cfa5ae22d8a6a36c94061f29022426908697b65af64a8a6a4e693961b490229ad89298cfe33e942a4c64e8659f1a0a2858cfca762b1a33e942cdb24e663f706987658cfc8b6323992a29a98fe50aa63624a90b642c908a466a33d45cc19a8fd938e0668c8e29a88b64c786ce4e587ca45c90218fdc19a4e3995e8fd997a931c55a22d8c7a2f1a49334e913e68a8e998fdc19a4e8997a29d8ac68fd58ff1a098fd8fdca6a68793ad8edd1a68e3d0468b0c5421ab626f06081d5882c89221648078a191b24218a6a05a8c8e63fa5b2201595f0669389408c8b61f2a2c11d1c7469194fdb1508fd93eac9da8334723960863e09389d62a48df219e901e3e590223ea85de1759f5a0cf80ae3658a1a0b9818206c857620c995e4048f8a2e587224304fdb3238fda1ad605f1b1a05d86cc8b6077614315081dd7c6cc723a65f0775c9f062b39f197e5c1d63dc909163ecf5e07651b7275a45a5824087276808699750bf05a9ba1266c31a6e8476b37aa5850dbca6285041d3298a3e1066ca761f981d218f819a1da8eaa26696f215688c20db8f9657d8c828824f9718f824e8e34ccf1b496d5266c24e9c18ac65a490be87a96c11dac19a074863e09389d65c08dea1a091aa7af899a45a8f8a4208da638f8832950996e2f080da5b58a6224981be03a81ca7e5969233396c1066c1d218f824e1f9876a06691b63e598fa36c96ce230855a31ea1b296ba20a8ed61b365a8bca99358fb18f87e689b8c7a230a1b296098fa578a20a55361b31548bca86c99618dcdda6759864a30d4f9746d863e0938f96238a37236c96ce341855a9028a46881a3b7579a38f37c867a407a37f40e86b18dcc8e29608d069028a4688195e6)))) (q (q (q (ReplayFast.packedGroup 6 0x5a58a6636c84e255980ea960883257e8f8e3d2864a2f99182759892a1d48e41491c54286544e318f80f22f484e11c8c74629ca1ae38887223c18ade22188da4eb96965e496c51c8e1ae491992a89e863e093a31a8d08db27c1a7021c895d97c1e31a8d08db2299824e29ca1ae3859f062b59f9e260a442551864a0f0a0cd7c1c63e36c824e9c08886093863e86ba442551864a0f0868e7c1859a180634318fa1ae38896822f1a45a233a372579631b18f824e86b968a5b380ea2998db220c8f8a3e38f4a7f182aa2f9918224a8e421d087528caa3425ae627b491a1ae4e68db24e8a27a8c68886236938e4db97a24e5627b491939a36c93a286ba27a8c663e305e83398c6ce228c6938d89ed3a286b88862368e16299938e47191ca4e58bc615681821c78f663d1934e32d864a1a3a2060f08612092a2ea42ca64a07ca14e05b817245d5f9f18f8e222f19f9e390917e0ec88321d5a2798dcd7928dc88da5ac63433419971868e1a21ad631b2338bc689eddb22c49da5491cbba89e863e491627b2ee89da29ca27a18686264c7824264286fe208832a0bd936e471a2cf1a3a62589ecbba491d31e65b882220785aa16d9ae275b84ce7294fb31bf9a123ec47471d192465ab4747491a27a3bfa506954a2ce64a8a924e4824e577969a1d196798b3e2ce75d9392192a67e552627b491a27a4e4a31a577a6d25a6631b65b8da696095dd89ed24689ea2cf18f939189ed2464e4824e27596a28b3969a36ca2798b3d6a2275996e369a27b9108caa5528c7e1929d6d894cc7e3a6621b83290353ece4c20274ee33ec83352b1cac633a88ea28b8a3221c899e3b861eb39f8ea185bcd02881615b0f08e16833c68e18460333e78569604c9c61a08dea093a46228a90d660482dd7fbc9c65fb516f29c916d7acc8220ca57831b9988945bd9062b590af23d8f050b6cdb2299871e273916e38d861a0b482da07c80da99290ae1db516f29989ce45b917a2f99fbe992a1ba07c80da0b355a32618a5141ac9ce2f1871e2439069563d58e5e08bd2568558f2f28bc65635ea739f8e9d75fcc3675f597329c88da65ca139761c8da2b546fb1be98f1716c8ca9575bbf8d090dd687c67a61594de1aa58ff615916a45f9fc682a9f5a604ca0e2ac50033788e1657a89c640097ef2978ab15faccee8814f4734d8f4621857a306089ce37c867a097a5460cf5793093a1e958ad5de4549549583e19646055333bfa4bd50ac8aa23393d94abc95a8c652a715190e9493cc8e05aa3fe87c52472a985dd42dca6a3a88a1e1fd50ab451919d427c67685c4fe315486b53c8c6769824dab37c867a4074af7189863e4e146d719d86b10ccc9c6035c62692b40b70cc80d61b580b51e7e55a46646d727c822e0d887e66228a762b5a0ce195cb7e996a03102dc0b659885df0cc80d627c8a760d88ad61f9822a177988a833a04e1e3a031177c332035a15e02d95e618980b6035833285795e6097867a02d8fe25b5456719e95ed058d88a7a9822e02082c902dc33203589f229d83622b58ce60a28e2215980b685785de3c1a2ce23a924e595965e491816118bc68657540b718b85660358332857832e0d88a761a689f22b58ce638880b63c18a6235d86261a09d7e38b9a1e57d40b718b85660358332857832e0d88a761a6822a27c8ad63398e223c188860a28d763608d5235a8656097868237a80b67169d7e7619d829148db24ab92a62e38c420798af5195c68210e9d22198854e96c953d18bc5660358332857836229d832e1a689f22b58ce63888f0644a8d8257e828a02d8f227488db2198854e57445df0cc80d60d88a7615989f23888da90dbc6d20db456703583323398efe29889ba27c8a760d88ad622185de159862e36c976e58486568f8971d195ddee993958518bc56617780d60cc8ce63bf89f229d83622b588861b586564278fda575862e59583621e7509f583862e55f9dee05a8c8e8a39715195d76e5848fda18b86565c74fdb29886d22f187611b5c56617780d60cc8ce63bf89f229d83622b588861b5966a31e89ba24895d69bda5aa1e7ddee55046d71779671195ddee56145df03583323398efe0d885de186863a189a15e1b58db208a86560b246d70cc80d6177863a85786261868ce63bf836208a82ca1958332035836254a95ee77ba4c6576465724887e6591953e77b810632a870a5888c8289e45df03583323398efe29885661778db257d96f219e825e15686b285698fe40d45df15983320a280b63f695f5159c0d68578331059d5462f29689035c1660cc80d6369a5ba5b2416754c80d703596660598df2189867a4278fda5e840b719e862637c89ba298a4fe02d416757a8332159816659985d718e85d5159c5660598332175d152555456703583320f896861e788b627386d603b8e4285b96c9035c0d6599865658e436f26e8a6224a40d70cc90aa035854259940d70cc828a599873e195a6ae0db95ea02d825e37c816650a86b2856895240c82e2) (ReplayFast.packedGroup 6 0x1508f95400c1660589702058a15e40093aa06696aa86b96923858e221a3a29675796f21928bc675f500319d8e1605893aa093819a8a596aa5bca1ae5a48546400903a1ad50038349275059c1625b981660588f230cc95f50b6c67a57d416705881660b697011d1c8ca1d942db05882da18e85d5195dfca07645d745495610b6c162388864e09b8e1684fa16a08aa0ee27e90025a496d64ac8e16427a14e19596aa8f9a3ed059c1625c0816217581660b681f227181624ea96d6926a1a91c8c53655845d7090816705881660b6c63e4ea4167271816238893aa059824e1929d763c58f2292a41674ea9562093a4aa4aa92b2385909e19596aa7d0a6da43b41631c885d605881660b680b358e828a1d196ca02c95e91d1d5ea177988a96e969e1b98da65a189ce68745d705881660b68e2219385d63c29d7618e95c24c4930e193822a02d82760b297c604180fa40745d7059822a05981620b685d61d1501f0119fa24124747059864e09b8e1684f81620b68e2275d8f16177928a1d1969d400c68e7574163059901e0cc95fa08a89c65fb90ee3dc8a5e0b68162400861a18e86260b2952a48f923657980da044810603e8db25769fa222b88ca5778a820ca815e85050030b6816227197ee43b90464369a2a29782da38883321aa95e619d8db27a9900285c41632799182186863a18982ca0b4952a48f9236044826209a810629fa426058518327989c65fb90ee41190da68a8a5e0cc86aa48f923619da5ba9b18da63738d027a990023bc501f059864e85a8a5e27182da388901e3c292ba4af96da75d822a83b827636c863a0b289fa559810603e96967e8804622b96ae412ca82908501f412863a27197ee4369a2a29782da388901e36c9ea645dce161a3a171407e16a407504b27197ee43b9046193a16a1aa86b619da1821669d7236c8536407d15255445db22f924d059c1660b6901e4e782da9ab863e57a86aa1769039407cf660cc936d406cf0a8bc4f6727197ee390c63e36ad24643b493f15086b5176c24e36a416705982da38885da18f89d624f97ee43b90463908f0a75d864a9b59565390c9d618f97ee437a0d286a81f243b90460cb8e425fa8a3e1a38cee0eba14e656816e1ad853214785260df83d21d181a22379881390c63e27597ee437a0d286a81f25fa8e7e1a390ee41190da68a8a5e98286b63a88c8e14d954924fc63e0b685de4a1928a5ba969e9b087475fa86571a38e1609da14e05b81729899176011858e99445db05982da4e789c629797ee43693ae1769a2a36c9ea65fa45db43b90464e682421a3a60a4d3827b18ea6d5059c2da3888f16195816624f863e75d827a36c85aa777427b0b6874618f89d60938a9209e97ee43590de7f1901a834a54220c81f22a08e4237c867a176a111390d5e694e8f66576427b275863e5b295ea09ea45a5a14747275824e57b87465b7493f40780b24db416738882da3c5816636c9dde390816636c89ba0b693a24e797ee4369a2a89441671958e220b68f16460863e09389d675d864a24f8a8241297ee437a0d295081f2059996a5544167388a53a3d98c360599dc5412ce225b295560908bca94e904924fd6ce5b7955a090a53a297893e5a2518319582da407d3a24e7939a090a53a4e38fdf2f18a5e31f8546646474737c867a1d197ed3d9c8c688e4e4318f85aa75d4e3707ca4cd195ce220b68f16195892236c9dde97f9dd23238aeb31f96a1195c2da38d86565a8939218f89d6577969a5a7824237c98fe2ba8da67f79679195ce220b68f161958a925b380b609089c65fb9c7243590de7f1a0d24e8863e09382a657b928e37c867a8444e3738882da3c58e425a8939218f89d675d969e1928a5e5fb954a437893e2f290f659e8e36369a6665a64e4338882da3c58e4219596cd390ce220b68f161958a6a02d824227197ee43790f683493a218f824e20c9d76192a61a5569cc624f84225a2a6ba38d474740790dd195cc7a98444e338b8e990b6caa6138828a27c865696791b22f982da3e38e42299a64a02c81f21d19535390c9f28998aa623e80b68139699195c4e20a28aa60b6865602ca15e54d953257e46570b684e227ca26623d86550b6c4e227c828a2a98e4226e80b2857953657ba1ae29c822a5768ad62f188ce236855a578871e06082da3d9824a54aa2ea198a4f68ad4e4319584e227c8a722b588da221a1ae8578e425a096b25e895e5390c65613889f229c8ad6236a1ae857823663b983a1bf88222078e42189867a097832a0b88fdd390c9f248da1529018e41195c4e227ca2662a9918213889f229b823660e865682e553717795dd460c5de5a6516315686ad3e3ca7223d8ad502ccdb229989ba2438a9237c862619e825e615a17a8dd916a1ae806e7f1901a4309f5a0cf85da02c4f4b3dd81fd390c562390854631f9d31390d53658b961a14d9a091d1c64e45844e3138872396791c241186828b044e31d1a1ae1c888f692f8bba3bf992a4eb863e09396da)) (q (ReplayFast.packedGroup 6 0x23288d25c55f1b211883e1f38905155ce7e45d44e327184e28dc855659c4e3387690f6279a401155c4e28808a5e437a1da43d84e205fa0862718aa659a88ca17da0f255085564549675155d0d68008e223aa8dea3a08eae3c28cb615545f73698db296e9661155d0de87690f64369a2a83c8e323a595422f08c721578d89138e08608a89c613897ee7d5971e94e9755138c4e2438914643b8f72821817e858864e09b822a2a09656234a4da7e995420368556076a23a17d44e305fa08659c90da7c6a162598966a59588f21386163193826e08a827605b8172494924a5959fa603f80457c6c22a94e9655652c7ce21e44e368a8db265286ce7c6883d05fc4e20cc817d686c626271825e19e914a686417f138817e271a08659aa1622348ab9858d66a8588df209789c62a490d643790f67e79542598890e43096727d8c71a2718db26528e321b387422f0965627e9f61880c54a2978c7e811616308a89c694ea1625fb9a1e5c7616396e8da608aa53a37c90de43d8e322f19655821caa60cb836558bc63e4db51674598ea148ecf7e4164e272958929138c9c605f95d657b88d22ae90e245190ee41190da68a85421ad95f631f84e234e4b9331f8ea11a7c8d2229962d0bac8a689b425b1f388de210417f05f8df257d825a37c8dea57e89c65fb90ee411893e3898cee89d425b37c95d505fc9c605f9672035c0d657d42572a0891281a988905fc32e2a983668dd8d0e1f989c62a48a5e5fb90d643690de43b9fc62f990f63dca2020cc923a48ca086579a1626528db201b8e3a38c863a2d08b92096825607f8f763e18f1a41882ea05f86da0ce87521d6869e07660870cc89c65fb90d6800a59e57e923e48d822a279a5ba9b18da6373a08689dc9c65fb90d6800a59e57e90ee411854257286ae39fa31a19d95e23bc899e82b620327197ee437a1da43d90d60aa9fc608a8d0e1f98a92575825e922a20259d9662622a5ba94e86ce369965638e88ca186a3c6597a0ae1c6a2768ec4b9327197ee43790f64368be64358db22e4639f03682d58ddcaa60cb828a0d963732328ab91ebcc1e1eb63431f3a485336c3c23368601880c9c65fb90de43d90da2f990d636ca2018c6c8a6060a2f30aa9fc62898a1e8e862db36c95c9880e2022e4cb9238c60cf7d58aba833980d336cda61678cd988fc8ca03aa23d3ecc1828e7492f05c8fb10c4ca8207c831291d892d2e4ca5e271890e858994a430806e2d08b921d08bde1b6a2d341491098acc1828e66297152a67509dc21e09d627b66596a9894c0ea8ac623b1f388d6865884232da2d97e5cc7e7e561cf32d8ea586acd06865c7ce235a409850ce160f0852a052851d844c0ea07661033eb9fc642890d69528859836c8a62968aae4359fc60aa87ca060a3a1833ca8222188a623297fa5ee87ce1b9a53a0c488395efc8a65ef60af1f388de91b5bbf2259bbe9585e5f291a20569eda7a78f83ee79760472f1991908cc66208c5fcb263826a8405fab25fa3a97e7cbca8735f5b098821a0b35f4f18ca0f67d35f0719d8ef17a9c0562d4839579ac0da1db5ddb80283b54e0c62618f9381771d152579493b025893975fc4ce74c5a1f2318ab9682cb861c4588740b8fe5250c94289aa0b9620e41e41057c79a29391427c9c642757a38119f55427d032410a00282a909d5e4c3860df861544ac68244a563f1a096954f5c0b64f5563b3698fa9586c4f23bc55c302d973156fc71e222876554fcaa602d55372dd8b7282b55333098b6249d53132dd8ca14c3cc7e75b52772c38ca1460cc5a054516f649804545acc7262184be1329e69412ca5e836501f35e8f15406cd6e32a4ff3192a1593e9c9ba9254af729aa3f11c8e2d285445df32d8d2d10dca8208a86620b2823203e9fa20caa1ca8b4416736c9855058ce2205881663aa84361c8901a2a985422bd86623e98ff218985dd3fcdd1e75d855e3c14af72bd8ff1406c72205986823aa8e220cb90193fcd1aa3e2c24e09793851c8c7228578f893e9c9f245b4f9701583953e2c1661a08e223aa8f0a76384360f883c273b854274f84da13d84f27459dda6f78132312a5923f58ff212747231c8863e05893a91c8c43619281663aa8e2275d8f063e287221579d1d3e2ce220598eaa10d864a4074ccf5a48cce5aa472314c816610d864a05883c24ea8dea093a46245a8f8a7ea443705887223e58162558904a1c881661a0816215386b246a843640c825e2f4a29a5888fa60609631177c5de589504b1c88166058904a18e81620598722412868214d86b246a9032410895a097a00282a963e427e4ea8b5504b54fa48a56f4723058872218e95611c8c7220598eaa0588e2246a824e4ea864e407dd768578f091c8c1621c850033e893a93e5c63a189953d175e3da20e4167058816618985d657d423304182320b245d7059863e18e81625c0816217593a9059c1664008f9627c8aa605895f629d80b62b596aa22188ee23696925e896c13e5c16257d93aa) (ReplayFast.packedGroup 6 0x82aa4ea25752472f39919453d0d62ad4fdf31f8ee73a08ea13a5c0ea5654e273698cb134dceba258991d330e0aa5fb4af7272862292b4a9b7e284fa86547fb03987f92a4c8d27cf4687272824e1a18dfe8918a2a28382dd285c98e18349e380d89f687e48bb278a0bd038c0e207e829d1fec62a0a9474739c8c7e69c47370aa9fc6060833e0ce896689845f7093833d176ca9a1f388de568a139138c1f27f7433318f863a4d641870618cc289643031b4a241035c0d62a9832e96d417f33c97f9035c32e2a9836605f89c638880d63c5830217683325aa8a5a2ac90e245184e24548e161a395623bb96f22f2855232d88be34d44e35bc9a1a57d43330c085da3888aa627197ee0cc90da4379a2a43d85f6138917639fa1f1138c9c65fb90da68a90860cc84e257b45f757791523b9954a5a8969a36c8e31176c9c617696aa2968ab243590da43790ee8009086876904617d97025bc8dea1a0a29a22f855a86f8eb25588a26287a4da81ba5de38945f717da48a686981917dc8be93c89c62968ab2436908659496461a087fa92845db2718a5e5fb90d6438a002451a59e5ab85da5bd88d21568c7a34e8bca1d145db27197ee435a00296790da68a90860cc964a138c8ba49343033888aa6271830259a90da68a84e259c8a5e59685da31e917617d8e7e3a545db271830243790f64369a2a42190d659a8a92297965a22e8c7a17d95d63a58af60978df27e78a161b39542430988a7d89661138c9c60c090da68a967217d965a9ba8a5e9be40d70cb8aa60d9817e13885da03591523b987365b595623f79f551cdd7ea39f89c65fb90da43b9a2a411a1f21cd4ee7193826e643a6211cdc5c209e9629035c9c603589c65fb83324368cd657745db271873617696aa5c096d629688be37a86829289f562898a1e43590da437a0da81ba29a421a1da5b0817a33c9de2389d6aa22f8cce5a4a3f67d245db27197ee43590da800908668aa59e17696ad1acc62619e86b11cdc9c696e89e6369873609b864e0b5a6220448e265c0956218ea411389d7ee6a090da5ab8cd74219a2a1764737271a5ba36998fe57d95fa44aa2c5138c32e2a9836605f89c60c090da1389672596a5d259844e327183024369a2a96e8da659ca5e659643035fb8ab22969731095c916920417f388817e095a086335864e09b87362a98f1613889c638996f25f8855a43b90468b08e1619d8eee1848d0613b85120c09c15389ce2205f82568218cd61cd8aa63c58e1613889c65fb90ee411914e36c95ca39f8ee6354c6768b0473705f84e2095832e2a983664919f5643b90468b0817e13882560cb8aa60d992467d590ee411873636c915209e95611cdc17e13882560cb8aa60d992462719f564368be638986ce19d90ee3dc9a2a3858a825549f761cd884620f8a463bc8d523b94737057816e05c8736687c26e385864e84f822a49ca2cd554e18215f8e1609b864e184a13e31c8c963268e9a4aca5e1491ccd645351978e390ed453c5c227196d677197ee5548fdf43b863a4914cd709b8e16193a13e08a82762a78a82244a5ba279988a5e0a6c663b82d61bf91960479fa201187d6294859a9b9a0c11d1d6f61d1855a811487743b9046458473722981820cdc5420754257095a086138817e1cd89c60cd887643790f608a96f65c08cd638c8fde1d14e3318e914d0cdc6822718dea80197e24359fc6800a2d628983362598eba32da29a05e90de876822a1939a1e38c83025bc87ce22088c679aa3b1687ce322f196f15f8df562ae88d26004e331a0a29a05e83027e296911cdc256138873638c8cd65c04e3309584e21cd970227188764369a2a2f990d62a096da38986ce5728e9a8c68c727dd96c5335cdb25b648775fb9f5660347475a5a4da55947372718dea1a0a0061d1a3721a08dea1cd47472718dea1a0a0061d18ab27d58aba2838a0a5e688a63ac97e246f87ce85888751d1c6822718dea8018737435a0028a68eba05e8cb68d0830306096c1095c17e82184e2095988a1b3a5ba369978208b89e627183021cd87465fb9a1e6064747279822e5e0a5ba369988a1b3830243796f6231a5591cdc9e608b978296e8da662286ce5a583032718dea1a0a0060c08aba23288d25ea43032718dea1a0a00609b90d64379fc680090f6876a2d638e8a2618683360b5896603687465a4425782184e205f89c688082565fba0cd095c4e2821978296e817e88096962448a8209583025b18a9a1f388de2108c969908306294430362286ce96e8da608b8e31095d0de87684e2821978296e988a1b0817e88096961bf89c60c0816e208a23a5b18a9a09582763738e922c987363354e33437a1da43589e627188961c78e321d98bd2036a512574a31a572623b62286ce08b89e609b88961c78766193a39d880d88a1b3a5ba369822e279826e2718682880a3722718dea43590de7f1a00243da1da8b58e3a289861a0cd82d625980da1d162032718dea1a0a0065e09691858d00a8f860f3))) (q (q (ReplayFast.packedGroup 6 0x83387ee76d564377384ce7304c3b71284be71a4ae374f84c25904a372b8852228d87a68788c3a8c0c00e8c0631b6af8f3a6b74ae3267897e8ad99062b88a2e29c87a635f888224062b72e98ed235ea2b528dc9a625f8ae22b58ed228d83421a64b1f2698ed2953869a2c781520d06317009801a04761330e089a62d88c5a129815200f834284c86998c0dd3e6f781aa6be62cf009801a04562b79538b0230a62b317c845d8a9e63a02ea22a06862a30b187aa0486277079820989bcd9615c62632d6806a0e562472d183957e7c5ca7e762430fa839588eca4e0d46223188a4dd880cb6a30c611f274a11d87ec27e067a1bf0bb8351858c2d290582c9848c5aa96e611396e988a2df822e29f89e60d882ca9968bb983dc68a88a4f3b0798926365820a3ce8dc1833c20a48e86e1821c1e607f5fa700e801e05d5fa332e9a19514d4625168c7a5145e2378881d5403d00e3ea5f9f8028f9e0ee8aee15c5f6b2ce8b961d78d222f75c772d085e61b690523f54967229a0bd256c95a259876d0a4c9d225982921db5b1331a84a56b0caa20bb8255687c9c62ae5a1b0aaa002401589f275863e38e563b07c9639606c9ee29d8ad15e0c9fe39b5643727964272e406301897826b0806e6c45783017806671d56470bb8349590c4ca6b3562b7309c422499cad20bc82e90c42038938201235c8d67da555329688be2ad554f98d9401455c8ca84451273858ef1401c86221789628c04ebf0d6a355219c33e0ce896625a8a2228988668488ebd254c35a7d4484b0138b3a1fc87471d686d91cec0e69a144a319fa15664f431332e9dc90bac9ee3be8ad90adce023bda3dd0acc55a866a4b10abc68259140d382180d20ab88a662797827d596b10abd0ee41180d2229a086686962a49b92723e680d2229a0cd056dfc655440d382182ae05680d2465965d056c0d2821965e58a895238089fe2a98a8219d867a57896c2454826e19789461828612297954e0f483d62ad854e43b90e23dc914608a815a0ac8ef691f415b454954e153865e09b926e49c8e0227f9fa6036810a07681de7e8817a057857e687859a1f5815a39c84a23028b310acd67e24180ee077884a0579819034df9e82180d20abe4722ad9c5a29796925e096d5034d62a25486760ab867a3808a9e82189fe2a090d643ba1028278f7232d8ef63bc8a3e2918a4e0ac95f64ac92aa03496f10acca8258aa08625482ae38090d682790ee3dc86768408cb63bc90da25182b626c8a4e2918a3e3bd8be60aa9fc60608a9e27f8aa629782b20ba826e197a13e62396422fda0c23748e710bac67a48f95ee48d855a08a866a2fd81da036a2a50accef619d89fe2a089060c482ea09b82b242942eb19e818227f95da57b9a82156866a09290050adca4e2918a3e3bd867a19d8e022a789fe49f927a57996ce034c26e197861215690a620b80d20baa0c21ce815e30286ea8ab88450acce022a789fe19786120b580c220b87390abe0860aba472598978259c912659542af821924a494818258a895238089fe2a090d64369fc60aa87368c6a1028278be668a867632d8ef63bc966a59c8a3e2918a4e297a0f65e0966226c8bf60ab90a61c6915609795d619787450abc2b60ac82ae8a94bf73028bf683060f738089fe5959a82092825e42995d619786120f583d21ce4953821895283da4725ac9782716967d83dd0ee4118952833e06e833581b5ae967e5f88bce6068d39591e0027f19645833e2c2597606f59786825b1512b59d8cba59a495344aa47258a895225196da1a0966144ad0d61cd867658aa08627f912a09b8e06197860a81b859a39b606f58aa086435873644a865e381867609b86121828aa63c383c281ba0f683361030aa9fc68ac606f4358736060a06d83dc9fe305a0e71668e7181bd0ee3dca06e966a0db153a47981bd0ee3dca06e55060cf58f965544ad12a18b967582fca5e2ad609f0609fc60aa873619d8eee32da39981bc0ee14e81d958ae06e82180d65af818222980d659b8a9e2a996fa297962a2ad867a43b95f23dc915209b8e1645d955e28f854e07680da03b968e27e89aa08a864e8ec606f03596fe59b96be1a088a67e7c73643589513fad12a3fa5e0b27e9e097e2ca8e8a85f77298a2217d8c63283d5f4b274a0e57cfca7e8de5f1b26da2b560dca5e60d5e6b227a545778c9ba9195dc73bda09d705c9ce8fe5a83227a3c541ec88a41e53134c48839449ca5e4495a73369a305649e3823bb42231b986f694e89de64981f2088a05e940829d686c8d222996b9643c97a8c558ff2838cb1627c8a6232967d254c182229962a2ae8a0e28189520cea31e98f581b31c9f195fae38e47057e395b80821c48b7e39c564b2298735591c33a0cf8a26257562b2298ab61cd90d5568ce7235d8d5e20f555340ca2c1552e2c21cd90314a9c8a606089c2449871e435a1020aa9155228c8a24a9535b3068e753aedfc68008eb63ae8a266274d2b8008d29452c68240c9042452a002) (ReplayFast.packedGroup 6 0x1f9c9e0ce8ef238483de147918275f433b19d86560ce452b0d898f607c8a763b3832a0bc82f63398efe27c98da05e852a85797c22ed991114ad8f607c83623b3a14e33998da3bf852a3bc8a760ca8a4227c8a9e5f0a132319a10d14ac17a14a4ecf0d88ce627c807681d811e09a80c60308a9e62da06626a452b3b48e163b38529880c6967d461fb02e8a76047a1ae238a5ea051c1460bb81a163dc36208a9c4d04fc36256498da3398efe27c8a765f0822a2a7a1fa0ca813e63d878286b81769818142880a1a68bea2373b2a20f3b1852563de316858811e05d82ba16880c620498f5880c2ba16898f763d90a579dc4ba79d413f87e8a760d8822a04f8329878c8221e3a04e1c2413f62d9d3204fa1e187ec9f20d88ce66368a763bf97c22a78a4e0c3a1322eda10d878c4ba73c610f8439c9d644ced614899120f64bb72938a4208aa15e29d8a9e31981522ed8b223e5613308a836227c837a16883a60b48b0621a57c308a9a12042808201f807630da14e0ca9d2e5f09c9d600c4be77c57c32928a422a7a1322119d3213384ba6d49b2a31981526d7a62e344a20e6008c8e5f06133460a10d49dcafa49d610f73c84b66b6609b98ba2a92edc9f233983625648a9e14a8ed226a8782843452b3bc852a2eda5d5819ced23b385293e5cce62a78f9621a8ed68064f97098826a0d8886a8db837e146486b29d836209a886a8544b5b2d68f95806c37e0e0852120ac82a32a486b0989fc91f8cc6221a87e1427c3626ee4c1342786ad0e7cc120e784916efcd4a6ef445b1169915409c646409a26d805c0522cf875a24986de8b48be17ffc2aa800a2362588ead76dc26e1825d8729c9d85330ccc24685d5b271a2c573bd8821ab594b236994971cca760d68ad96efcbee3a298496c1c68e60958db3be8ce5590c69688a559327ca2654d7c266456c22a452c66a81c51370358161432d032452913680089568bf4f1309f8951398c68a87e42a309486320a84e5b1889a85393cdea18f9f99371c27e3fc4c339178ef130ac6823aea1dd2ebcc9a2cc4b5f270871e6ef4b1f6848941246ca6e684a65d1e4c6ba432478b3808eed1dfcb561df47572fd8ef11c5d5924d793dd0fdcb6a1c443931fa87561b6436b1e48b1e0fd85a20da83921e2871624699161358b5e78286712d7cc3635e9cc612e8a371639cf5246c5e272884d624647171c58bae3978e6213598ea03385e2728891b12e9cf51e2c58e73445af1e287050e4c5ae0e4477f249a05a4568dc517bc926816915a36f45af17b871616b858e6304717247891a62f85e216245af3988e5e2eb85ae03345ef13a8bae8269d5263598da6f485e217b845e1df99f606d9da90dac3f6168836a7109c4628d9c6a1c5a09928dc4d612e9c490dac7922c783f61688a362d7836a3c48bae2d98c2a35e8e590dacb5e0da84d6393477f35f877e30d436b2d78b4a3658f1213a8bae07984d630c84ba62c98ae17b836a73f892659085c289b9012405a07a39e8dc380a8c8e370564362b98b22eb80ce7458d7a3c589f219c4ffb36581e680645ef26085ee0334c336eb9c9a3118c313c4ce5e396c4d65904e4f73084ba7444b5f2d784ea0798b662d89dce6f48d9613584ee7429dca3128c3304c849e80585752d7cbae079a0662d78c2a35e9dd12d7c4ea6f498da6358bae3968e6277380ce170a26e7ff84d613b8ffa7429dca312813212743937398b5e2d88d6649d839128dc79228d83f52d7ce5e73b47173979c7116bc5e275643f72c787927139cce1c583f617885ae74643f72eb83de00583f516bcb6e2eb8b5e30c873e62e98b617085ee0da9d2601b81e616b9d3a89b8b56249a6be4044b5f2eb98ba62d8e6219480cd1c5cb5e3979d3d033c7160f780ce26a4b5f7139c9e01a9cce2eb98ba62d8b1e1e48b5e0f78672033828a782836a30c8c362cd8b662d88e4e1639d19393dc4e7499d3a2499d320799d3e8338d761fa9d292d7cbae62e98b617085ee178836a7469d262d785aa74e4b5f2d781e601a8926365a26e404901681e8e7a80a86de370873e3238c322d89d312c7cb1e8ac879217c8e4e25f89a60b386712e9cfca249a6bd2c7c7927338a371588d7a73b43933598391018c4f213d80611e4c47e1169ccd121c79a88042c39728395018c5ea8ac8e4e2e9848619c82c228d806230a8f122bf8792136a3011e4c56214840631218e4e8ac85ea19c82be0b085a216a858e01887a61e68b1e148a0668ad8c3a12185228199b06731806e1ae87922d79db67739d527429ce67729bd236581e602b8b9a31281328965db712e9d156c1db067104b1f136a1322c78d916c1c522712a0666da406317a8e4e121858e16a85a219c82c20af828a2e9a1e230ca2028c58b022cd8b623878ed2018807600381761f98c3a6c19c4a71a84ba7105b0701b96427739d5224981e6833564374584ba7314c3b72b8ae376684ba73f40630189ae672b84ce76640636be80622b884da35f9b0630e81e65908926)) (q (ReplayFast.packedGroup 6 0x384ce1277a840a69e4e130e2842269e4db70d59fb133fc3b66558bd9316c0d602d4c371a5819e3bc8a462938882268835121bca6636ca149098ce82855a2d5086c262086914921ae3d214182711f1e1d62ac46a70558c5a77942571998cfd08cc6266a1413f08c8ce63bf813e27c836230d4233636819259094a609298da3398efe04f87c606489f20d8959259086a608aa15e29d853222182260f688e236d8ee208c82e279482560ca46a708aa15e0d88532564888627c88da1589aca08ca40609883da485921a1c843db08986ae40c87365af422719e95f1074c36205887c5064c1921f1813e3398efe0d898da59081621a9949208a85320d8959227c88da1589aca08c8226901826203681d20f6886a48792221c843db0f6920e1c8486b2738bc621a8722198920521ad20a198cc7e41d41d347f91fa1c8419304f8ce63bf83621f981921a9a04d064c1d20d8959221b88e23398aa602d87e61f1813e2218efe27c8a76636a15e08a851e590886a1898db60f89aca08c8226114846619889a22698caa3238d0678b9e5a7229f0e7c481922d1806a0b09e527088a4e5864db704f8ce63bf8561074c362564886e2388ce62a980b63bf9642539950e074951930ddaca1584bb30bb992121bc3623398efe04f87e621b46a70d886a521bd5921a9890121ad47651c948251e8db23f647c71f1822a857813e3398efe0d898da158866277b8226114851e21a83862c28b264b092e24ba92423288bc631f9ef67c385ca799486b0d8813e3398efe158822603689f26b28262268822a901823277b96421f1853263695922a9886a2408d06064804647c80b64b3486b29d836256488da1c898ee4bb92e64b192d64c28c7e10447c7636966d1a9ddee158451f30d847e12082c90f6d212058931904fc13e3398efe0d898da2a7822a147a14e15083d9159c0b65da43db08a836227c83da1989dee6b282329a7886a15292e5147c22a04f8ce63bf89f20d898da1479e0a901826a0b3a0767ec83da15386a61569459147c9f20d88ce65648a763bf813e159822a85798da2a785221989dee6b28232089a1a69a7826287880466228b062ca8b221b28dde162800e16f830e1118a523b28ec614746a70d8854605895c5159c25677b852315083db14e854a55f425704d816e0bd803e00e8036006822a2a789020f69f923b187e27f2825679f43db08a89a242e82576b2a31504fcce63bf89f20d88a76636959204f83da08a866277b9aca08ca40686989a20988256236a02e1f89e5204d9f91095c6629a78a9e240852205b8426011830e88d8255148c13659081a10f6c13e3398efe63683da148811204180fa0f88a760d8828a857822a198832a9a78a4a36da1522c18b2a2c886c29a88dde32885be21184464c09e567bb9c827b99eae7ae81e638b852b1729025148c11204180fa0d889f2642822e85486629a743db04f8362089c22a906413f27c836229d959204f822a0b3826a09982260ca82f60f688da14843db04f82260d889f208a82ce0998a760ca82f609a95922a78aa66368ce63bfa15e7d6a3ea79f82ca16885aa96e83da2388523068909e116dada06999d90f6ccaa30d83da02787062be80ce0fe856655743db30d8426462944e14a955e0f683f9089c13e0d8822a27c82ce3398a9e0898eca116837a022886e21a445b2a7836204f822a79f995a2a7836204f822a79f8a7633982263b2813a85789f20b382663b5826a7d68efe63695921a9845a30d991623885211a9c17223683da148c1a2148445b0d8959204f89f208a82ce09a8ce60898ed629d82662a79e7e3b2813a0b2861a42e8efe636845a24081a294598ca0238f95116c8862a988e232a845a462852a51345673b3852a74b445b557918a19d83fa14388821f194521a99036421845a5f2981629aa5ed116cbce5a342270d8813e27c822a0b3826609a9e7e0b2a15e3398efe63695922a98a9e20a995a16885aa96e856677d8996384837e0f7845a2c58bb2149813608981a205c88e2462944e14a94535c68bce5da4e136368362339813e08a82ca16aa5ba1598a9e79f995a5648efe20a85a277d89960c38a760fe8e1230d456704f836208a8a9e79f995a0c389f20b3826a8578a763398efe63695921598c366458e1386b87e2147456704f836208a8a9e79f995a56489f2339830e0b3826609a8a7615988da05b8812068a20e294456704f836208a82ca16aa5ba1688a9e79f995a56489f23398efe20a830e0b3826609aa15e29d98da1f8852604d81a22388e12462944e514856668d842278454532ed8bca2f3867a587518b7869e767b94e1377d95b62ed8e123b3d44e5149ee5384c67a54a47e32a78ec604e87e22944bb77b19ece3449ec921bcb060e9433b2a7986104fc36256498f607c833a042a1fa86b8ce63bf8caa04f465709a918914ac0b6563433b63d81f20d88ece29d832a0bb82e285395926368ce63bfa67203688866b69d2e513852a6ee80ba051811e21ba206) (ReplayFast.packedGroup 6 0x2cdd8ae12e98d51fbdb6a712470f74184ba76e412f2da812b023870e7f7a011017c322712401301780121fb84b604b4013004805e2d68b7261b84660ff85b631b85b216485a22cd812a12f9d1273f80677129cf673e89260198f1e448412b7669dce71a9d5204a80662cf4b7367d84be6754b5b004805e2de83fe4069a012cfc92636581e64578dbd0ffc07e0ff47ef0179c9a12f8b3d004c05e00487ee12f84b62cfdcba4069cc51fbc0120179c9a04bc4ce742901a745404f1d79d01004c12e0138b3e01785b200485a216d901a2e98e69004c5b612f9c6a9a49d9a0049dcd04bc5b21689cfa2cfa69273f80da71282ca0a585b62dc9d11013cb3e0178b5a013a69273f8c5274180da16c85a216d9c4a0b29cfa74489260a58e2e508404f0178b5a3148b3e9a480da16d804e7679d9616c85a271782ca758829638b812d013c05e2d68b3e16c8c529a480da0139c6e1689c5630f9c661d68caa35c87b671887ee5e14c53359846a3294c3f38b9c662e9cd6632a412f05a93f9013c01201340df80285e5013c1c276c8d7232a40131ae812e0dc804e036892605aa02a41885a20b293f2037829600481e61649d412d6cb3e9a480da16d85b216882ca2d684be773a6327669c6a2dcc92605a93f12d6c0da0b29d0a7129d1273e9cfe0a587f224993f12cfc5b6090a6010ddc5b296f412b773a3ce76e405f04a83e6105805e01f837612b81be675461f38b9d050ddc12a0f984160dd85b66bd437704a83e6105805e026837615d44171059ad612a9acd105c4c212b9c99017c5762de83a60f8812a16d8592168805e6b89af66b78d961879ffa8eb873e2488caa3438c1e6bb8b3e38b84162b9461f6bd83771649ade16c9abe1689ae26b9806e2498b563c7a02a81688b66ba8caa35a9af9017c5762de85b216d83a60f984ae7449c4a95d8c4e743805e2488926322405f16883e612b9cfa1649cf615d85b27129d120798d960dd805e2de8caa32b8c3e1879ffa73f86ba2d58f1e80a87ee0839d023dd8d624338b8e741461f34383e21cf8c1e7418b3e2e38e2e1058bdd0f9c12a15d9cf26b684b67278b7a32a8cae3438c4e74d85b674e83e67fe8c6e026a3ae1cf8c1e0f8892274b85921688b3e2e39d1a7478bde3658e2e105d10a4408dbd0f9c4b672785b2713805e16d9d3a16485a27499d1a74789262d58f1e05aa02904ac57604a83e61058b5a0c9830e187a0392d6d8b612a98a1187c3222d68b761879cae12a9d252d6dc4e12a9c41187cb722d88b3601b861e74e9c9e74b8c5267684222d6875a2e94c53249806e01d81760098c5289883e28c5a2ce1cf828a8168fef48e8211314c92601b8fc63f28f7e81e8212816828a1cf8119187ccaa12a861e6738076314461f072861d314c4aa32a817604d9bae06e861f72c8d6a731441704a83e615d98ae73c9c9a0c883260c39c4a01a8c5632b8b362d88b722dd9d067449cfe10589260e58fc63f28f7e81e8212816828a1cf875a8b799d504ac57632a812a022817604d9bb673c857606e9d0235a9d1504ac32216d85762de808a05d8cae3148c3e980a3ae04a98ce634a07d04ac12a0c9859263098be04e412b04a8fee18798e2637a07d3fbc1420bd98926258326294461f01b81e6249820e3dd849f3fb849d15dd61a56d861e4049d0a12a9cba0c8808a71a85b6773a602164a3ae7549d9a0798d96249806e0838f763e78575404c4c612c9c9a022832271285b69809d122d2859273d901232385a273ea3ae73f892601ba049404dc4a9809d123fe8c8b8eb9cfd187d61a56d9cf274c98ba62d84ba727808a0c88326713a2fa5f0861e322859216d9d1a74ea6025878ffb249806e3fe461f0c8808a16485a240497327469d1e17286221879cce4ff95a611182c95f0c322713808a3238c8616485b616890127469d3a9809d1e17285c60799cce7489d3e3b2a66e0e9a0121119d26676892601b82968335013713859216d9d1a74ea602079a26e404a07a80a961f8eb9d25586d61a13284be73c561b74284ae74c55b76b69af212c9ad5563c24e275863e2f188ce03a9976847495b256a11d44ce3d244c422f279822e8489831428cc6e25250070949f613aec6823ae4fb70d895913ebcfb64708fae428818232e900551ec9f6381865a90e547329f8329516c0e625a945325582a5513e2ee04680760ca531b1a082614c2c16a32387fd4c0c7ca97b51bb27188964c0a5720aa90a243591ba2ab8a0a8b553032718dea2878a0692852e781d83294b5cdb289752c7943992522ecdd622e4ed704680050a7cc223b542938b881f20a6829e38b8291486d12e33242d727f866a0b552132738db290b4ab77888ab5087c23a087a3d1483c3564d751ab093863e46a520b0909fd9481c63e24f4cd733590d947fda2a49351fb834a37d465c6369b5518b4658ab1452cce604f8f05395e5ba395a11142ecf6e410509f27d8e753f6cb6a3994f9705a9af13b5c9f61ef4ecf0e1837e18047472d08745))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8800a18c81fd11bdc9e6b6846e16d9d1e0c89d3a11c9c4d14ac4666b3a35a6eb451f67399da660846267885b60c899fe671847338b842910bcb961d6805a2d39c761798c8295e442b01b8b4e0fc877e17ba07a31f8aee4458bd50b4c40656e406b38b8b4e016843201a86da3238c8236ea0422b9406b416a07a3cc911636e8c7e2b9405f01a9cfe2d3805e1cf804e0b49c990fcc06e81642d30fc85b201b9c4901ac05e1cf804e7268b8631b83e20b49cfa01a99d661b83fe1119d0673c9cca2ce8d262e58bde44185b6164a00a3e79d1273d8d961f0406b0b49cfa0139c9a01a85b674442d301385a2726406b0139c9a31b83e2017873e01a9cca10f844a73c9d063498e2e2b985b244291167128f7a3d680520a58ba501ac04e7268c6e0f8805e1cf80aa01a9c4a014829603d8f4e0b482c30799f9d01ac04e16c9c99017c04e726805e675806a0b083e211a843e1189d067329cfa10a9cfe16c842e7448e2e71282961649cf6079852910bc09a2e18712248893a1679c4a73d80520a581e689d9f9e3dd442b01a804e72682c211a9d060178b3a675875a01683f316c85b60fc9c490b0c05e675804e7268c6e73f8b4e016842a7418b6e28e83a66b5809216d87f27129d120b0a02910ac04e72685b201799d60139c9a31b9cfe1d6805a2d39c4a10a9ad62128c6e73f82c316d9d1224982c110acc6e73f8b4e10383f3744892681682c316485a273d8f1e73e406b01799d60139c9a31c961a73c95b601a8a3a31b9d0673f85b2168875a10b9c4a73e82ca0a5935501acc7258695b60c883e20139c9a31c961a56d808a16d9d122d2805e6759c4a014806a73f9a0a24885921689cf673e81e636582960828f763e19f9e39e9cca36f844a187406b014804e7269cf216d9d122d2892601aa07a44582c273e8f1e0b4c59273d42c30f8844211c9cca7418b961d68d262f7406b014804e72685b67448b4a816a02a1d68c8e741847273e85920a58f3a73d405f0139c9a31c807e61b9d062ce805e5869cf256d8d2616d9d1201a83e2111846e7329cfa2e58e2e2f69106442a00a414a5966ed80ba15d811a96e83221f99a0a712a02a73f406b16d9d1231b9cfe16485b21689cf67129cfa01b8926019cf1e80a87e615d405f0139c9a61b9d062ce807e0ff84662e08b867449cfe0179ad616485b21688065017e31604881760a2822a1f99c4a80a806e2498fed013cc722cd84c62d484ba13398b273c9ad601399d601d805e11e856210782c2047812281d80a203180c20af82c626a9cca1fb806a018870e0fc8b9610a83b5018cd4e01842c301d9cf211e841e1588d0e62c8b361cf82c205d830e0c88a9a0b4836a7329bb603e9d068a8820d107c0be0ae81150dac4f28a942d311e80760df80c264d82ba0b1a6aa17885f2872a2ca01142c31cf9cf211e856234398b22cd802604da2ce6ed82ba0af82c6083870e03e9cca193a6a9083cd4e1e1836a26a83aa018c06214b40fb0fc8b9602ba57d017c4ba1339ad603e806a01740fb12e84ce6b5805e0e28b7212e804e67584ce6b584c673c8b5231c81f20b48fba3f18fca3f3a00a3dfa07a43482c21c3841e03e873e083873e12e804e6758b5231c8c8234886da740878e2b840fb01d851e1149cca2e580fa04680a20ed40fb1149cca2e580760a280fa1d181369659bb51d1e08607f9cf6078800a0e1804688c8b2a1708589147c07604780a2030a58a73242c32d484ba1319cf21339ad601399d60e28b720b48fca81e807631c84821d187aa047a07685880c26ed89fe732851e0fa82c23539d0d1eac4ba01399d62d4838a31c873e1e687a630e9d021fa86d91d1c076048a2ce1cf879a05d8c3a117c7e61b642d301d839689083e21079cca741845e030993609b811e1ea82d1115e56e120879a96e8121106c0ae33f404f0e28a362dc841a31c804e30e805612e84ce6b584c673c8b527a98fba3f18fca3dfa07a3d683927408b3e1b687461cf9d0635f805e80a9d122d9859a73d81e67e79cca115a1092cfc41a01583221fb829607f821200286d203d4a3731c838a0138c3a12e8b5213185aa169858e2cf87ee30f9cf689889263658fc63f28f3281e8dc1083cbde2e58b8e73284ee743404f12e84ce6b584c631c8c5201383221fb829673e820e16a9d11083c4c612e8c721339ad6314804e0c887ee0a59cfa28d8c7213184ba1339ad631483221fba2623f390d23f18f323df8fba3e7804e0a59cfa0159cf2079a26e08385c22488ca69718c7e7458cae741847e35e8e5e5714caf0238ae61cf875e1c288227404ca731c84c612e84ce6b58c520c887ee8988fba8029cf2013829673e828a388867211f844e1c385e67324c8b0799841314c32230f404f12e84ce6b5805e12e84ce6b58b5231c808e015804e0e54c3f108841a0fb9d060da9cf9013cfc63f28f7e3d68ba61cf821224883f61c2870e208804d2e9c0f600281fd2dcdca612e9cf92d6d05243486da3208bdd2cfdd1212e9dcd) (ReplayFast.packedGroup 6 0x158405b01880da002805e013806a2dc9cb601b82ca710829612c9c9e01686ba07d859a72881e63d2820f0839bae13a9c961009f9d07dc6ce58a9c420a584be6b381f612c9c9e5098c7e019941d01bc04e01a805e12f806d083c37204c80a63c6406b018800a01784be01a9aee0c885b67709d6a0169c660a580a21649d4d028c9262d380a101ac0620168b4e01784be12c85b20839ae26af829616d85926bd9ade249a31a0798069083c5b20168b4e28e85b611a85927479c4e74e9d1a0a58926028c1e63ce806b323a0cd018c00a01784be12c804e01880a201a99da660987667c406b61b9d6a16d9dc216c8592719806a75340a301399ce013800a72d805e12c9c9e1208562002804e72d805e12c9c9e019cd7a731406316898a26299c9e6b399ce72d847a01d841e8a885620da8066048811e03080621954067169820d002c05e12f84b2013800a1cf875a1d480a201982d316898a26299c9e6b399ce72c847a01d8562048a316047a0761078d5a0b1817603080c636d852e1958812209830e11b40a316c806f0c89acd019c00a1d6873e01784be12c804e0199c426719c566af9c4e119807e9a58122047a1621649c6e86280c209a89fe7148e2e711860e10185ca54e4067002875a1cf86ce1ae805e12f84b2013806e0199c9e6b399ce2dc80760289ca21669cc258a81f638b83aa048811e85880c227f82d272543ab12f9ace673807612c9c9e01b83e216783aa6eb852a02e87e6046a02a0a28fed0eacb962d380ae7f38cfe3f58c82414a029028d9ce01d837207983aa821828a048811a0f8859e02880ba2e59bae7f381323cd43ab07999ce01d83723dd8f7e080811e81d80a26eb81323cb420380283e21678b961728f8107dc326253406701b800a1d6873e1ae805e12f84b20dc85b6164806674e99fe7559af6119807e047a07607981220289bda0a28132893a085019c59201b800a1d6873e1ae805e12f84b20dc892601999e27479ae2750846601f811e81d81e604880a26f0828a04c8201019c926164806e002875a1cf8b4e01784be01981f66609ade1198f1e04886e20a28c8e8c641f738b8926022806a6778466047812285880c209aa07227982d2734406b249806e2d38f1e1b88c8e3fe4067249806e2d3805e12c8c720199d19002c05e12c804e0029c9e16d85b21689d3a7138472747400b002805e311837207d8462022840e0e985b216485a22be806a0da83aa04c84ee1108b9602b83f271b9d5675c806e172840615d83bd0fccb4e1ae842e01b83f210a904e38b8f1a0799d4110bdc527158d9638b842d13bc0c264d83de047826e851442f2e584068af406b07d800a11885a216485b2103842e678806a67f442f07d800a11885a216c840e13b842e11044ef00281f6118840e16c8592168851e13984ee17a9d8a75585c675c45eb00281f6118840e16c8592168851e2d3806a0fc9d424138f9e322451f71b806a71544ef00281f6118840e16c85a213a83aa029805e04c84ee01685922d386ba0dc851e7559d7277581e610c8d122e3a249147c1f6168859216c8b4e01a83f2750a032413446301781f612f85b216d85a26af9af611c9ae101ace2e10a99c67148d9601a44437359c4611c9ce90eadbda6e984726f041f7002805e12f804e6b383aa72581f613a9bae13b9cbe11087ea72c845f1588d8273144432d386da2e38d12311904e81e90f24458cc67db8bd67318eaa2148e223c18d8272c43ab01383aa673842f102842d0eac4422e5804e01784be6b3800a2f0845e729836a6eb856201d841e0ea98a66288b4e0c9830e0c89fb271084621f987ea05d9cb2050a31635687a21e0852e26a846f17a8eda1a6446302b81320ea86ba0dc86da413a00a3c69fce079858e792436b01d813681d84fa0daa19605d445f12f9ace01d8b962f086ce186840615d9fce6eb813681d80ba98e817627e832260c88d60684443013805e12f9ace07dc06e1df400b01784be013800a016806e1e181f612f84b2119851d07dc4be12c846e676400b01784b2013800a2bb8b9607d9c9e733844211185b674799da01a9d3907dc00a2e58aee013859e07d846210f9cd616d806a73a41f7013800a2e58b8e17b400b0f8805e12f84b201381f6002845e7279ada11b9cce147844216d9d1e74e8e2e8058322713445f07d800a0f88b4e01784be1b7843e1789ad26ec8be202281364428176414845d1b7c04e07d800a6eb861f13a9c9507dc3e215d8b4e1ae805e12f84b20dc804e04c9fce187910644291164148f5a1b786da1f9870e16780a603d8f1a07d874610f87876b3877f0c89c411d1dad20c89c451c3c05e12c83e5187c3e22d38be22f78d121879c9e733844216d9d1e38b9d39187c5e217bdc9613b9cbd178c46210f9cd638b85b673a459f16799d210f99cd167c4521199c9515dcb4e3f58b5a3f9400b0f8842e2d3805e12f84b2013851e11b846611e852a6b38b721f986da0c8904e416a07a710a00a3df91160ed8f82)) (q (ReplayFast.packedGroup 5 0x80523248dae4318b8a2e5859e0f79c95022cae62f6875e2e28b96673859e13b9c9501bc08e62998a2208a25605d9cb60c9832200d814204d813a71080de6eb873e1e399ce0a5805210c80a603d8f523d58f7a40a82128218922728a60e3679cc28248589019c062002805e12f84b201b9d266b99d6216d9d9e61d9d9638b80667648322717859275181e60229da236085620f88466409829667a408b17185ca75e84e6736406712f9ae60c884b274984be6b998767658d2202285b67679d6238b8b4a71780660e985922be9d4636581e602699ea13b9cda2e58406080409b10c81f5019c4be6b984b2749987676583e2119843e67a8066736406f018805e12f84b2013809a31b85b216d83e2164806e6b69d1e74e9c4e74681e604a9d2a0b49d2e11d844a6769cce0a580520b080aa3d38f7603d820a1cf892268242d30798d962d283e23488e2e07d99da1119cce2e582031728bda15c9fe644241f738b81f504ac8220f9406f2e1859231b83e216d85b212f83fe11a843e01b82d204a99826b89aee6bd9abe6b782026b442d37699d667529db26839c6273782031728e2e0a581e6409412b208812901bcc6e10f846a2e183fe16483e216d85b2311806e7199dc275399f275a9ce20a580520798b4a0b080aa172911e3d38f7640980f608288ce22d8db2324406f31b843e2e183fe16483e216d85b2348806e16785e27119cd273581f71d78ae60a5805204cc1e64428f7a07f406f3488b3a0f88b9601999e267f99de38b806b080a3b9019c06e7da4063002805e12f84b201385a20188b3a6289c9e6b39cae023806672c882205d83260c38322050813601a845e0f8844e7258b961798fe643480de1cf8bde2f88d0e3448e227319cbe1f88f05037c70a89a8faa250890a23f897a356888101adcb2673878e0b4406702398a6628806a673847a107806672580c264d811e0b1877a26a85f29aa406711e836a6eb8562023841e348888662998a22ce8bc23118c720378f7644181321cf81228c5811e0b1817603186560c9830e56488160198d864298e4a3c2413302b8b9604c83be3f9902e973806672f41332e58bd6388847a0dc85c219c828a0af85aa1639c427309ca23659cc63559cbe2149f6e44b9fd6000a085037dbae04c849d01acd222ce875e06d9bae01a84ea72580de13e9cbd037cb8e2f7806f037910501ac40a18740673559cc5016c08e81aa2f9002c05e12c804e002805a018c5a27279cb611f8066) (ReplayFast.packedGroup 2 0xd808a00091060a2829680299ce64d9c962e59fce6eb813602ea63a05d804604681ea86b87961de9cc6429855e3c3403762998a20f8843210199ce72580c213b993604783d627e858a07aa6a9000cd222d29c42022910a44490fe3de902a19185c2162802a00d81e205d81fe08187e6))) (ReplayFast.packedGroup 1 0x301b9cb2348859a7308b4a1659c420e1808e1b098a66288c460dc83260c3805a2918d9e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,64047000945933780894843705135224356),(1,27952979976),(2,22859012677),(3,61429389),(4,27425062925),(19,22859012645),(22,4511425704496542861),(23,22859012650),(24,24874926189),(25,22860349549),(26,57547098834339173734536351909431304),(27,1931239831134381830692),(30,7751577682121349),(33,4060994891174455437),(40,2111524470662375940),(44,2069319348599325229599),(45,16265550367),(51,2273100658525699920039),(52,14183769096735),(53,21640823327),(56,5047133658358754309),(62,2021313873752902159),(72,26887663753),(73,17626476175935),(75,8601025859889293),(76,24814582508036),(79,66962073),(81,27689557638),(82,17556534023823),(84,61429403),(85,104107),(86,75268670),(88,21506589215),(89,6777820212966490679),(95,8953424015587406),(97,41286250066942804297684604585511940),(100,34284581497),(102,15478142811673),(116,17553705726495),(123,12252775786643),(131,246777554415201372929788662518276),(134,33462235795),(135,13353363516047),(136,1324230947668871358722582),(137,8738247345995295),(139,55918233),(140,8743779861047),(143,7507628377325727),(149,17625670345385),(150,8495681052187276),(152,4477021447289904),(156,25543392915),(157,93843),(158,42981425705),(164,406722372231977262526014697992),(166,19248976242696),(167,8775229331034760),(168,9859951067148820),(170,211791),(171,28398206598670),(172,7778344141368),(173,17556950045337),(178,12665898739848),(181,17131724417160),(182,12523604835871),(183,2292129221326943254),(186,17556945877152),(190,23932512403),(191,3501489495608204420),(192,1550054273126811286409736),(196,4295741369261283407),(204,3680858732066013753),(205,18702452136972),(206,8986886527348377),(207,19662099983374),(208,11016497343630),(209,13078217176214),(210,13078217176206),(211,13078217174158),(212,13078081645710),(218,12185933519497),(219,11971017158466121),(221,16797136165029),(228,5840507096467247620),(229,20079519484420),(230,6907770421973125),(231,8071058563615880),(233,30645766788),(235,114241),(236,219929),(237,20217226874374),(238,10351222039006729),(239,20217230544390),(242,8668436978553479),(246,2291113643045749547039),(247,15829951401606),(253,16040144767620),(254,8174891275718697),(260,1118067449461121245192),(261,11704364767281),(262,1108825958437523312143),(265,11770662554756),(269,3699789717421244569),(270,4637629982074502200),(277,16798876787337),(278,6203463430070287),(289,8741766837915785),(290,12599330949256),(296,8744167829040),(297,61429386),(312,32805065237),(322,8953350883729571),(328,63000625),(341,17556811378299),(345,4476022789139365919),(346,41084806677),(347,7220924008969),(348,21043474884114),(354,32528492178),(359,6239268936108040),(363,8213655246444741),(373,2032968233056112547972),(374,4512095445861636762),(375,12964288078598192),(381,19662099984910),(384,13081444705446),(385,195449),(395,12524007226911),(408,1154960796871051993096),(417,8740407098905),(423,8458429966623286),(425,8812409392309419),(428,11267322863706143),(431,32805062804),(437,22015885209648),(445,55939717),(446,16798347274957),(449,15696548434117),(450,14595962014340),(452,15696547383940),(453,7472853366646793),(456,1064426750417419538861188),(461,28391902051359),(462,26887598601),(467,1951427610150745147714569),(469,1206504512700888925174946),(472,1118121352194846396996),(474,4476739050814998),(477,17626477194911),(482,17626476960958),(484,539329297475363698656260),(487,6867751127782298180),(491,4349084185837275305),(493,15970888681608),(497,1750639672488634376),(503,617616696500787200619529348),(510,9857678891561494),(511,11688643994617868),(513,34288812727),(514,62215818),(522,32274489997),(523,1163753641891093769170054),(524,9859947972275208),(527,16245767637132),(533,11759152459977801),(534,11757088458443790),(535,11759150178276366),(536,11759150178274318),(537,5156593958729039374),(538,3500820992538517124),(539,8744182524478),(540,16383207118022),(541,47408513598),(542,16383207117966),(543,16383207115918),(552,6633704478090763841),(555,2093089445217868361),(558,33476156052),(569,29216527621128),(582,4060854153686100105),(586,11970670340647492),(587,7755433908709509),(588,11970670340647444),(591,83919416),(593,127701),(594,16796599290004),(596,30248877718),(598,3030313724353089384968),(599,26267917777943),(601,47277457999),(603,7588219999861902358),(605,8811240487490714),(610,8813096587072666),(612,6677214818352),(613,8740315386380328),(614,17623903688716),(632,919961765460238958187051612),(645,8669880087569574),(650,8465531026969),(676,3982512197751321),(682,24204447889481),(683,24202299093072),(684,47270115416),(685,3419217034484748),(686,47270113360),(689,17626474857167),(692,17622442815696),(693,15491466895520),(694,17622442815648),(695,17622442811552),(698,16520087657036),(700,28641167508),(701,6674527829529),(708,8742592823273672),(711,3970782161138690185),(727,3419216906848264),(732,6485628829096504),(740,26130210415196),(743,14868009003144),(744,4530145099213014178),(746,8213862748890262),(747,2236405857767107429538),(748,34273575071),(749,2199422118674351553584),(750,30254932128),(761,213845),(762,13766487773828),(763,4602449191089046690),(765,4602520039787431074),(768,17626476176031),(772,4476743348157488),(777,8742248823246024),(778,8742154559519),(780,4602484093718705294),(781,17556546625183),(789,8354875116201114),(790,21640813087),(792,8425243860378778),(793,8812546831262891),(795,51728549),(797,2784866206236182),(810,63036108),(812,26130479638620),(816,51169772120),(819,14595961976901),(821,47411675725),(822,910270951900291388043226200),(824,16592452820682),(825,67224217),(829,4602202692574348450),(830,4620675243831819426),(832,8988677133927586),(834,42966744120),(842,6903921074610930238),(845,3529349403376032456254),(852,83983937),(872,17212950832818),(874,92570168),(877,21380803726),(881,34273579679),(898,4620674625356528802),(900,2143575159334315774473),(905,26146317859420),(908,13237654560997929),(909,14822876119068697),(912,47410610713),(915,4476815288859673),(917,9059525031467161),(918,8743765175833),(920,54357663),(922,17625670340792),(933,4474619265758016009),(934,51035564140),(937,25305574333520),(939,26267917806702),(940,26267917806654),(941,26267917802558),(942,28398218412575),(943,32405557919),(947,25549696675),(949,3754042227770302472),(952,2291251243922454),(953,26130479634524),(954,14961137961443376),(955,17626476174526),(956,17557085609150),(964,30248890015),(968,6412093201089055),(969,14315832778760),(970,203559),(975,19257708261896),(976,32936921749),(977,1044226288683509637134),(985,8606200398361),(986,217873),(987,219921),(988,221969),(994,12527378382359),(995,16591649610400),(996,4602449119003898018),(997,16239308101709),(998,8989158429770905),(1000,4476739046882841),(1001,13237930111314488),(1002,32808217236),(1003,10106657350655519),(1004,6026880575145549343),(1005,59089049),(1007,201509),(1008,8985096327357593),(1012,26328300023856),(1014,4620463864878051525),(1015,26130479637084),(1016,22005416226857),(1018,17479216169535),(1020,34273579670),(1021,4406374609219097),(1022,4370915757680149),(1023,213805),(1024,2742665526169063967),(1025,7591817206378556953),(1026,219935),(1027,6853402574468740188),(1030,34556188849),(1031,17694252712113),(1032,22962928652831),(1035,208751),(1041,222017),(1042,4404720629986329),(1045,203589),(1047,4241209039393228961),(1049,6867644059482622998),(1050,572496741267790260105238),(1051,171849),(1052,170825),(1053,1044190260436247273480),(1054,850138279326084241416),(1055,219977),(1057,213837),(1058,217933),(1059,219981),(1060,170817),(1061,219989),(1063,9024343482929848),(1064,8599858829150868),(1066,195441),(1067,9059871719006925),(1068,215893),(1069,6857161249587763780),(1070,164625),(1071,17623898183757),(1072,7444104811786046486),(1074,5787097014953344031),(1081,17624591610061),(1082,12956454058762288),(1085,215929),(1086,9575657382100488),(1091,203625),(1094,33751685860),(1097,17557083487415),(1098,17486988484160),(1100,1792762621681474276484),(1101,16265806367),(1105,217969),(1106,33349026457),(1107,55323179088),(1108,34273579673),(1109,9576824807895566),(1110,33462235798),(1112,42979328574),(1113,24274784540764),(1114,6486041946020408),(1115,1922161244850526686340),(1116,17622442811081),(1117,17557086126263),(1120,62215835),(1121,34418830032),(1122,6678160376382),(1124,2292234987865419832),(1125,42966733337),(1130,4476739048717849),(1131,13248581618389529),(1133,1958637757427555270681),(1134,2292092596138572814),(1150,19318913396784),(1151,28700614893645),(1153,42981425689),(1154,64073941),(1155,65355417),(1156,1155104243006303408652),(1158,13940722854579278),(1169,2039433621913493545),(1171,26157994254413),(1181,63036135),(1193,3419216906829334),(1195,25854794035223),(1201,9024754719489166),(1205,4406374610020884),(1209,2032750649800282676873),(1216,11689813837127245),(1217,17556937978518),(1218,22831664503364),(1219,8316177704346168),(1220,2217886949581218223244),(1222,4477021447282719),(1223,59091652),(1238,4620463864471974057),(1239,33462238873),(1248,4041639283470139961),(1269,1885176131572788641304),(1286,15421656855129),(1290,7261744976405016),(1299,3970215562329526918),(1300,9859809325362184),(1302,19257440096793),(1308,14658763827340),(1310,17625659043497),(1335,193345),(1349,25915983163440),(1356,17074704732872),(1357,16317309628629),(1359,30230747679),(1362,5508178410527),(1363,2346562741221358864920),(1364,92324429),(1379,4265084138569241),(1384,622566013889682544692129932),(1391,5911824375046506504),(1392,7186149386780703),(1394,8606340933729),(1411,50617151536),(1419,6414017338044982),(1422,30254885397),(1423,8950584086658591),(1424,66928281),(1425,25543392910),(1426,28394183752735),(1504,9024343486066841),(1508,16930540701334),(1512,84197973),(1519,7262016092021324),(1521,7473126076353048),(1528,2301058793629967282313),(1530,100434494),(1531,47277458008),(1535,8741145934869076),(1536,3176526765560449037),(1540,4476743348141593),(1542,34425127632),(1545,4602448016538431650),(1547,16448426692230),(1548,14868144796308),(1549,4477018226048538),(1550,30254925972),(1551,17555861099150),(1553,4620674970575816908),(1554,17557086397166),(1557,13237654554444343),(1558,8668436978551967),(1559,6273832427742239),(1561,17140997254809),(1562,17140733544596),(1563,61164169),(1564,29046966420),(1566,17143550808771),(1567,8952115817449114),(1568,43109365848),(1569,188199),(1570,55937177),(1571,17552508808857),(1575,13237654830219801),(1578,6891571704803900954),(1585,4186426006745199240),(1586,15969947562632),(1596,32808217284),(1598,28323174423560),(1599,26130479638555),(1600,33468268697),(1601,17622442786969),(1602,56732355),(1603,17625667178168),(1606,2039434103625912880),(1607,3529349403372005657662),(1608,17548070436506),(1610,14595412521561),(1611,17622441762509),(1614,14177456166025),(1615,26267918565943),(1617,25854790888985),(1618,16385488820878),(1619,21239725623),(1622,29851473549),(1623,3982166592086030),(1624,13237654560985625),(1625,8330640372232),(1626,19257704591894),(1627,64078549),(1628,16385488820896),(1630,59091573),(1637,22830057036362),(1645,4406372990988820),(1650,4477021058021438),(1665,189281),(1668,15147331818117),(1669,15491464532640),(1670,14539887831195150),(1671,47276409424),(1674,213885),(1683,24274784544860),(1689,34426708663),(1691,8744181219902),(1692,33618226805),(1696,11771244670369302),(1697,8743765176375),(1701,6203463699599374),(1712,33612203679),(1714,14866131792534),(1729,4602448016536858274),(1732,65885834),(1735,9023440716634148),(1739,4295746323652600430),(1775,4602449121289536674),(1797,7588327066953617988),(1814,92324425),(1820,34418831519),(1851,3419218112707632),(1878,8744182530622),(1889,15490927663776),(1901,8668436978558105),(1903,31326309001),(1905,4602449116050059426),(1910,26745577164294),(1912,4406372990726664),(1917,8601228253153396),(1930,17556679805063),(1943,34288015031),(1946,5174290186064117270),(1951,14521324611720),(1953,33476144793),(1964,3970535319828247700),(1965,4059725705355751472),(1967,14539889302847001),(1978,8493819694731312),(1982,189249),(1985,17557085609023),(1990,3885295692415298998792),(1991,2180253316437645759038),(1999,4511425430011589780),(2000,47270107673),(2001,47274312217),(2002,1551520861901215186039304),(2003,1040916716134902800331286),(2004,25543392918),(2005,92324437),(2006,14864921994888),(2007,25854794034713),(2009,823167142364408489713904199),(2012,17135753573000),(2013,1009284532702381291805383236),(2014,34418825929),(2015,13237654827074073),(2016,16383207117471),(2017,16385488818830),(2018,153009814998457154985993873951766),(2019,15967659050632),(2020,16383070510219),(2021,25305574330448),(2022,4476814886206520),(2024,14539888233848334),(2025,53560973),(2026,16998448837256),(2027,1201699009486669683989658),(2028,21516594318),(2029,15489719176334),(2030,16935246204054),(2031,217929),(2032,7614145052086377),(2033,211743),(2036,26267917774367),(2037,7155734524663464994),(2038,32805857940),(2039,32805065364),(2040,2217886738614036568218),(2042,157479),(2043,47277470305),(2044,28506688165),(2045,32677944036),(2047,7444423398232464973),(2048,211839),(2049,4477021053038654),(2051,4439367835572841607),(2054,31990040206),(2055,8847524773337740),(2056,4477018231303711),(2057,17693045806308),(2061,9024343485289144),(2063,34289608370),(2065,2183725488440119856),(2067,14664681472153),(2068,6677214821432),(2069,17135753573012),(2071,7085755747341444),(2072,4458087161577702562),(2075,17482416422431),(2080,16040145817797),(2081,18973426985476),(2082,8777846443307177),(2083,17143951617705),(2085,17626477227249),(2086,17075376610004),(2087,7448971340175941151),(2088,9024343478686265),(2089,8775229330510472),(2090,220001),(2091,17555867409094),(2092,32274502889),(2093,32805067465),(2094,16797136956052),(2095,47277458000),(2096,8989294401258658),(2097,13081444705449),(2098,28672831051868),(2100,215833),(2101,8328094969369),(2102,9575656581255694),(2103,12668992311871),(2104,9857681303284756),(2105,8777844836626611),(2106,195405),(2107,29039083673),(2108,16519543431744),(2109,48053913),(2110,6203462876684313),(2111,59076255),(2112,28395928854047),(2113,14311925781017),(2115,6204153852401712),(2117,13237654829437496),(2118,3319584493498544652),(2119,19251266073110),(2121,17624591612105),(2122,32806906521),(2123,55465242143),(2125,2292129434739424793),(2126,16383207119558),(2127,16929735394966),(2128,8988395667546281),(2131,33730668684),(2133,51422460976),(2134,17548210688662),(2135,59076249),(2136,1995857725153379428484),(2137,7506937153662100),(2138,28636430489),(2139,4602484373706075810),(2140,8989228102435006),(2141,57609077273),(2142,1155105404916426115128),(2143,195393),(2144,17549015999641),(2145,4421776614029100194),(2146,16998448837268),(2147,28321164849200),(2148,17625670316183),(2149,31998188233),(2150,47395926064),(2151,22556249461289),(2152,37732249648),(2154,34279889609),(2155,30252831392),(2156,9575450418354184),(2157,171793),(2158,5912387943879447048),(2159,25543126158),(2160,4476810993892408),(2161,17544983164054),(2163,25320878301776),(2164,11300238277225480),(2166,215881),(2167,55314775088),(2169,14818675486108680),(2170,26147122632796),(2171,14645029713793112),(2172,51035567181),(2173,4265427729658390),(2175,25924051986524),(2176,34267545238),(2177,34291178679),(2178,56001623117),(2180,8318658069502604),(2181,26130206734411),(2182,22075761285212),(2183,12597045308431),(2184,9857680237408788),(2185,8777846453801656),(2186,49888921),(2187,19662106279450),(2190,17274131786894),(2191,3418941219156502),(2193,20080190573060),(2196,1778637247418458909479449),(2202,16863704746628),(2204,8777846447239273),(2206,11695246979414090),(2207,29167271566),(2208,26267918593086),(2209,26267918594622),(2210,6836922120737924),(2211,2093475991198667276),(2212,3428728344696873514),(2213,25303961346125),(2214,14539889302846990),(2215,16589365548174),(2219,4494256902109507768),(2222,14595962014345),(2224,83919422),(2226,16934844335766),(2227,22588495497),(2230,8606340923989),(2231,14045656717961),(2233,6633563740329513520),(2234,7568867561991580686),(2236,14539608926469646),(2237,147315368538553383839426681022998),(2238,4511425704498371204),(2241,33618519735),(2242,8668024523800214),(2243,4367592540483716258),(2244,16930540704406),(2245,26887657097),(2248,9024343478726773),(2249,6026877340764093974),(2250,6026877340764093977),(2251,17557083483807),(2252,13770376155782),(2253,8847524772546700),(2254,17548210693279),(2255,42979328568),(2256,16593392081550),(2257,7587727005259697160),(2258,960818779090142899208),(2259,12597180839062),(2260,48054431),(2261,32405557920),(2263,5064866169173584910),(2264,813100675503904532488),(2265,1173570164624520418374),(2266,1173569881637981285913),(2267,2078759529145810095236),(2273,2143431678294022500484),(2274,33462235784),(2276,17557085584495),(2277,7444423604793548302),(2281,7612490271502984),(2285,99910206),(2287,9024756202451128),(2288,8989158439760056),(2290,32400841358),(2292,6836922119429764),(2293,1792762621682012202116),(2297,14595962014349),(2303,11689678545656332),(2307,8175443314559112),(2314,16864779538629),(2317,19664381686806),(2319,8318998419644472),(2321,4132911404261149865),(2322,8175443316396708),(2323,13238067549745208),(2325,2365785584796439774370),(2330,3418733584072218),(2332,47270111824),(2338,8743639346719),(2339,13764332950150),(2340,2255888980671242288),(2343,19257704591892),(2345,4618734458155046920),(2348,47274312284),(2350,17622442807968),(2351,17624591604384),(2354,8596000190009881),(2357,23450420045916),(2360,1173569424516829969463),(2361,8318997345902640),(2363,1588087257246216724),(2366,27025817753),(2370,1155105335647731216439),(2373,15969947823752),(2374,185125),(2375,1034912775658805414404),(2376,9021516564963337),(2377,47270115353),(2378,28672829464653),(2379,16241460830828),(2380,3843905729190772372),(2381,2365785303046307806370),(2382,28642218644),(2383,8330242453017),(2387,8953906156130998),(2388,34418829984),(2389,4494257382739767465),(2391,47270109257),(2392,24202299088457),(2393,9024343484254936),(2394,32405557913),(2395,31328406153),(2396,11758256689549838),(2401,4476532892384790),(2403,15967526671012),(2404,20218434833935),(2406,8948384123342879),(2407,13449174320448031),(2408,51154022448),(2409,7929151747026992),(2414,64072345),(2416,16315023724741),(2419,6597218146120390159),(2422,4602518591439195810),(2425,51035564109),(2428,14821364293742648),(2429,13768337142281),(2430,8811377389573274),(2433,27425315460),(2436,17624451858540),(2437,17626474052791),(2439,17486992176752),(2442,4257037736536470041),(2443,33350342356),(2444,4257882987718301721),(2448,34157226730),(2449,14937676148402),(2453,8319001795024952),(2454,2106899606564699736713),(2455,7931148401453188),(2456,4257883261515100209),(2458,2143143165961183497860),(2462,9020965740687368),(2464,17613696569881),(2473,4584398230452530326),(2476,17484837060127),(2482,22075757606939),(2483,13378667734677589),(2487,60141781),(2490,34124133952),(2491,10068300862598153),(2492,34426707127),(2495,4349860167108878505),(2497,17555872135369)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32884,get4 s32884 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32884 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1089c649c86c209982ee622a22a0d58db649f867605e8a560b8925e95891ba43792be43d99224ac816648f42e347a89fa0d58042388a3521b74043010856a47a409742a8ee5010d25201092a249c80960b892be17482124a645d33be8a9661991ca381818222a855a8278f5e07680e603a922e51e925d11dc6c21b28b222c18ca220d42e31a080424a8809611d824a49c815b0608159025c09648f41e322a81e1025c04215a92a202592b24af867a2a5891664f91be4028a7661f82e288b409727b8a963808efa3398095010c0424a2456b010856a4a245c70009d31167c16a6e5456b16792a1106c6221064473686914d010c04249c92b229788a682f90da421930249a41ab06a9ee10f7cb062c88c9e49a92b247a929a0608c7a70b405f44e8ea5010d2a249c86c21b289162c188a6017929a19b925e1ce90d64379fc60aaa0d201091ca0f791ea060824e3eca4364af92520b88a0e2a78a821568a522ad815e44688450f7c9ca27d86c21b1847248f8252014922e30887ba03682a61889251010d272017929a19b925e17188a61ce90d627d8b2a2c5804200f803218792be15a988e06891ea162923e0f7818259280d261785d26ec461f0aa9fc63ec820618791e91d1ccba37f8ead1cee0be4ac466f2a9929a49c873e241866e472873a4359c591cec71e22982aa1ce886295c8cba28192be49487861d3473b80082aa27f818247a856a11c92be48f8746494466f1cf88a600880320a280ea3b5405f49c92522a0875249786c2150877a07c87761ce91ca49f89fe295878647a983219b805d1dec77e27088a6251927e295877a47289fe1e191ea15aa22a6b084724af867639fa4e248f47871df90d606092a60ab824a4c192bd1ded0d60aa9fc61c788a68ca877a0bb91e91dfc9664ac477b27088a693b91ea43790ee8348f7203da222455824a887923d1ddc7524978a821c788a61b0891607c873a49fa4724359fc60aa83ae8ca91ea0bb84f661f475323c98791d3c56a47a474719f991d1ceca7a61a415b056833d1c3c1a20609bdd1b8c9c62298e422ae46df2a8826688a86969a946db36c85ed191ca6e9c145eb1b080221b1803227a85ea23e86451afdf3a7cb8ace77046bb7939ba212d9ea91acc17a7ec465709086bd0cec9161b189e60ce464704587b1187c67688a45772c88b2a15d45f3276990917bce9e68aa1ed17ac6c21b189ea23e87ad179c6921dd827e88e45e326c88ad171c11230898c9167c9ee2a8891629d82ee71c8efa61f45773a48a766b0456b099930514ac9ee3c090e504bc65a04b451f27d890513dce023bd8c0113bc6363f844773818475127c63e37a8fa50dacdd60da448327192d50dac9e60da44772a589ee8b244733818aa209fa2c911bc3c2158446b1ce93ad118db0a6cc84ba6dd40a709380a5117cc5682c445727b8efa399444b06a9981019e3e60198329111c71e1b487ca56f906e216444308da16510fd7ee255a28110bc19e240442b0948089107defa34c441b156867e081a18d103cdf2189855a84594de1ac44071ef87b61bba05d0ffc19e8f243f703a8bc6233a11645e917e7ef83b2256420f381865a08343f33818c1a1968e750f9c25237c99461d38f3d0eacefe2b1436b08d89490c9daca01742d30939f4d0b0c23622e42133bd9a65083c9ee3c09359080c8aa080420b3758fa9081e0020aa8cba22a8d35080c68207841ff2238c7a3a08ee632e9ffe46341f70998db507ae56a45241e332e8fae0608865050c9ba36ca50904ec4fa13d964504ce1563ad412f09f8e068c2412b79a896e286a43503dc9d283840df1a4a615030c182227871e093a35e84740a727480ea8d2403b00b803a068a019026e00e20b409700c80420a1a2c9022c62201bd1fa847406b1b49079019c0961c24063094a11d017c2660d59fb20bb92e60b34053272804f09487f900dc18284098f9002e6423a48d9e16f4003013805e12f80666b3800a72b80622dc84b27278002388806e62998a20c9830e0c8805a710803672d8b6a0148d9a3778bba4079cc5014ce22023812e731901e86b8faa0fd40373889cb23118d2238b9cc2731859a2df8d9a3779ca22ee8f163c28d563aa8eca72f9caa2e385c615a8cc640b9015000c066013805e12c9c9e12f9ace0188b720029cae01b9cb202398a66288002728803672d8b3a34883260c383220169c4216f8d9a0229cbe2e3806a1d7829601481322f5408b62998a23188e923b19cc501ad9ce2e3808a6eb836a0f88069022cb8e673808a1679c9697380c244b811e443873e2f5408b2e584061064037013805e01880662dc800a72b84b272784be6b38002728808e0c885be00d99ce1e6848295b812224da16100ddc4207984be6b3808e12c9c9e036829601482ca8218f7608391da4758c7e3758e5239191d280d83f5000c06e72c808e1b098a66288386165859a710800272d8b6a0c9830e115805a67382ca36782962e89cbe3459cc635e856250c8c2225183f5) (ReplayFast.packedGroup 6 0x269834d286cf163bb4a1369397ed281c02e007811a7e34977341803e340490b3a6890a34b48a339fa392228496f85f91610f1c3c683049671949b05255c0ea22781d9073c63603986b642e81cd253cd8e2b38d89250c89e5ce493b3c580dd24ddc4e7218ace71f492f40e896a879485f34c913a44f82aa68aa216217491b86587269118cf5245cbca65a896a7df490b369a271241c9628d141bb6d99aba06e9b9d23fce029599845197c65e381978121dc87692c48d706f9d1d22ecc962eb48b323ca6fd22bc9a626086663068e71225c67e27286aa3968a0a620488f0709a69220ca760d68add017e39632e805d219c3460d0855a13c9d3d218c01207545ff1888fd1153c54e18d80e61ab9f9a40e896a255a1e517ec5d283aa1f1026c5fa17f8099216e366284a369212c9f20d782660b346cb2c98b0a80946c312f9a59118c6c27a2846212d9e2d1b1c6c61b2887200f482f5f1938d161cb2e38380461618da1131c00275b42ff8f482fd12ac4aa13147e722c86d21ff453b14e99d91f1c7c61f948172059e251f9c7e6209c8261339801209db0212e9b29131c4c678448177a084b66d944c77b284ba79b44ab1319e3a12a9e91131c4b28a444c314c9b1e13184c26e84813380909d1fed13a34c47ef29d8add1facad62b789ee3c147e71f19e1e79e84b66d647e32998e8218f857737a857510fc6ae40c9042800a0aa10f47df08994a51c2c6265838e3d1c1c7061c29dfe12f9b0d1c2c4ce12e9b351c1db8278e84b67a446c311884be1339df919cc3167d4461f09f868a8f545eb86882a5170e03627d85aa39945af0009af274284b672e4573376a0b913fd7fe50689b226f942d121ce8a3a38d0294d43cf0f38611100c8a658c43eb0d799050efc2660d783450e9d31232a43930d7935d0e3c70a17a87050b1c66695542bf2da85ad0aec78e8ae41e72d88d6230b41cb3f58fbe89140af25c8975028c3ee172404b35d8d5e3518d7a07981ca0129b5a7b681ae704404b0728d7a3518d5e35d81e60129c0e6d584ce785986e0698f25012c1ca35e8d463578d76079804a6a984ce6fa986e07099b1012c1ca35e8d46343804a06b9b5d012c04a06b9b2213f9b2a12e9b0261b81b6663404b2148c4202b8b9a1728cca44b8f2a41583be17081ae0f880a22db986e31b83a66639b520128391028d84e61483e26c083ea0fb838e6d2998e39786720a282c60af82ba16385aa2ea9ac66d19b6212180a26d441cb35e8d463578d76079857210084c6072861e06e9a99072cd7661b81ca6aa81b23c941cb61b81ba072997d172cb9a9649886332457335e8d463578d7607984c213285726fe81ae790457335d986e35781be00181ba66f44af6a881b66ce44036e581ba6ac41e7141850e07987c661b840212b998a12c999d12bc4ae12c81ca6ce44af0729b95100c1e613284ae0719e9d079c1e66d69eda1b09e1e61b83bb0709a41079c1e61b084be77c9e7261b81c268841e76d79b2a6c884ba2e69b0261b85b26639ac616485b61689b466d887de17281e636584020ee9fea15c47df45a9eb91f1c7c613084ca12b9e051f1c7c26c684aa6cf47c312c84c66bf47bb244a5f9175ca8217547b371e9a2e0a59e8d1ebce0e8184417105a10d1eaca7692e47a31c1a42a3f6479736c836d1e1c682432430322c83011c3ca661c342a327582a1174ca6a174477f2d58ff9010c9d2010477b27689190e4cb4e0e445e329685e1115ce02115418732f81851ddc64a3364767273a2511d4c9ea1f7430326e83011d3c54a657473b005a6691c3c9ba85e40e326f80e11b7c8c28a5408729b808518bc68218b46c313384b679e46bf16d90a119bca7a24b461f78584ca6c545eb2bf801a12945d3224930115adb2e15a8d1a3479db915add323449d2d11dd4ca0f7d4be36c94c5074cd0630d41931a58d0606792c630d8ec230c416736c8bc61af4043227a4ed00fd25206481660cb804249c803e00c81a207491364a241d3494832e07491ca18f80c249785ea4a688aa0588ace2af84760f741d327c8aa602d8362074926a4af8f8e0809299064c192059804249c928a4948ce602d91ca49a863e7de80c24974193010816603581660cb927200f80321c34167010819247281664a291ea0bb8a760d69ac239f925218f856a64892b217c923e49f8df2299857736ca1fe3e9456b47a816615d92890b8c91661f419347a8166010928a0648b160108e220998aa227ca2ca2ca8e1e0bb82660d7a34d0a6cdf209490c1059d1ea01089c649c86c21b1925205991ca18f829a0b880da15a8ab243785d2369861e49f89de1ee894a2f08e35187d2524729272010829a1748db24ac45d301089c615a8ab243790f60b89856627923e37a827e4af8ff2039922d0b8c2e215aca5e4ac42e318f89c61b08ab21f190de07c90f68348af220c927e25a8fa64ac429b49491ca18f925e225a55e437a0d287690f61c789c603aa23e1d9829a4ab892649f8a7e0a4416747a9252)) (q (ReplayFast.packedGroup 6 0x3e8fb60fb840b0d6882610284223a59361108d31a46a9365102cb6656743ef29d8fb62b5897a260887e7ec88266f2818256a95ae4c695b103ec75e567959a5658fb6128931a54ba0fe20940572e38d0e1cf80fa8d5831a0fb80562d1a51d0fbcd366fc40fb2e38d0e06da3560c681c26a69ab22d184ba03e84d612b40ab02a84223608d7a3bf888a34984e678d840a0fb842272c440b3608d6e8d5831a34640ab108840a3608d6e3bf80aa06d9be21399bee6eb83ef3ed835a31440ab06d9bfa6f884d66f9a3560c684be6a640a33608d7a3bf8f0202885b616c8c6e3ea87b60fb80aa5619582562957655a89ce29986d902acd0203b970e5c880aa5c643ef0fb899655a875e1d69f250fbc0ee10c83b75c397225c6971e0d7ca6636c89ba46440ab29989ba1b640a33608d7a35b8d563bf8f0202a81ca56180a270a9f2a0d78c8e55b40a33c08efe35b8d7a3608d1e02a8d0e02881b60c69bcd072c1ca06d9f2a78f888a12e84d67a641cb6fd9c3e0fb84ba70084d670240ab3438f023bf8d5635b8d7a3608d1e0288b8e34a8d220158cc63539c2e12e9c061359bfe02a81ca0ed4d4f1d7956a7e19572224956e0c6a1ad331d58606d835e55b831a3239da90d7e34255c8182512835e3af8cc5348cf023bf8d6e35e8d823478d0e0288d4e3c08efe35b8d7a3608d1e3438d220284d2b1088d2a353c31a6eb4d2b1088d2306d831a72c40a30288bdf2f78d2206d9aae1339c3d348df2a1339b912f7dbf606d9e3d028cb8e34a8d2212b84d63538b4602880fa70b84ce6aa40fb1d781c22f79a9e44180aa77640a356181b60699b966c98c4232380a203e956e060873e512835e3314d4f3539bf20709a99353c1b634dc1a66c54d2334884b612e9ab206d9b9534ac4221028d2234981b66f984d66f84d2778084d62224d2334681b66a684be6fe4d1b6c584be7904d173458d19347cd823558d1e346831a6f54d1f3558d8234581b60c69dad346dc320709ab5345c1b60699b9912bc4ae06981c27014d13009a48d340c0ee5c74cff28ca01d33eca328cd45cf17392412fac0762fa452f07d869a14b4cf7945890133ae06e52e4cdf8a29fb1336c6d24f84cd32ad8ccb25e992d2efc97a25f8bbe91544470608445032c0ca0684cc72e893510f4c3d209d804532fcdea2da4caf3238c612c1cb065ba476b09380b618f876a5ab4ca74f593e5328d33222d932d325d3a602d939129ed4ee29e95092afcabe52645671599729324d3b602d93c9322d4f654486d253a4c6b4cc933a1b4932d318ca6a3b94c533148827209948d314cc52966963e1a080f24eb4c532e89389312d4a25bd868259a48375ab88365244c471a0967120dc682596471331f8c8e5f4437716d8375003c15620d884202387122bf800d30ecc3a63c4c3f60e8c3b2078bb92c0cb027fd4c3731a8e911b6cdea3a086d930cdc164664c034ef8db24f245773a0966215d966d2f6d66259b8db259c4bd754d89b52f2cbca50d8c8e4fd4bcb31f8c824ff4baf2eb8c7e32097312ebd76e32397292eacc8e6e84ba73a08faa4038da697c91992e8c0ea03995692e6ce825bf485b2748dfe32e871e2164b9742a8ea10f3ce1a0f34b8b60494a9181cbc27df42ff09f869238582fd15cc6064ab433b31280aa2e683b66218cc508dce8e28c833a279823615c4b87189962d0fae19e53a435f0d789f20fa4b8326e8db224c489b226a2e5154c5522e0434f189951661542ff0d382fd1d8cdb22f188ce1d886ce20d8c729244b8318e960e38c4b7337c86262da4b6f30795d10faca723e38f060fa4b6b5838e392d9c0ea03b9369209c0ea03b934d07fca6a07f42c737482c51f0c82613287c11afc5b21af414b14181490f9ccde3348cea00f8b310a4c9d60f9418b2738291061c18a06147672338765050ca66050475738087550a6c9d60a640fb2d180f9222c0da384486b22292110e0c38221a40a722780a5112d58e5a441b36a5845a06c8449110e12a16a84412d7c62618f93212d6c17a060a3425fe4b5727590f6834a44e58ea49d2d4e53a16ea0b5172c85217244871a584852d3c5961668fa91becdda1be466f1698b4d091c24619b4b4f16a8fa915cc5722cc4b3f50f86225934b3b19f8e8234a993d121c48633e4b3703999e10b0c66a37582c125dc68e8818ece25d42c386482c10dac8ce84142c337582360da866a0b082d676f8e692cbce061948e71252c91254d9fe11bcc6f225249b73158ca1111c9b622284452cad4fe17e94ed2c8ccf22ad4b171a094a52c1c67e57a4af336997e22bc4afb95b8af338189fe568865d2bbc9262d74ae77fc883d2b8ce0676d4ac704b852115ec68a182861215e83d244c4abf52386d2524489718888952aec83e21086ea8c347fb22a8cba08187f92adc8da84e493393589312a6c4e612448e7239903d29ec6d25384a3b26c9ced28dc8da8844617188a1a2888434f16386150bfce161a4985909cc6960d3827200f82fd0d3c696074819e) (ReplayFast.packedGroup 6 0x5a640572b38fb601541ef26e8db22998931015c35a01541cf18f893e40ea0d243d903668a8be62758db229999b63e9849e4ab8e9a979892a07e8dee3798e868478c861e44057015817a0c58aca2b38efe07384ba52b817a07381ee088c5420729701073c1ce03e93ad073d4424d185421a0858687740570158ace00a8efe07384ba52b81ef18f8aa61da824e275854224f80a240d903a03980ea2f9a0d24ae95665a58c1e1ed82221b381ee5b644bb0c58aca15081c9073c31a2a980fa4d280b615096ae8f2941606084ba66c40fb150931a4c940570c5831a2b28ace00a8efe2a980fa0158d3e07385420729526028876a2d684bb70381c26a941cb46a81c9073d4424d1854202d86824ff86ae8d09032504818216140fb2f093aa18f85421ad903a43da0d27df896a37aa11e65a8b6e5ee40570c5894e32d8056150970218f86b640c8eba072405751093461508c2900acf0200a966e0158d8207380f911ad3d24f3886e4ef440b53380b65cd43eb324932906dca7665c831a28d40fb00a805635b8efe137855e10280fa06d967503ee3562e880f906dc40a00a855e01584de13c8d8235b8efe2b2831a59c954219080e637a83ea16a85a2482870606d816a20d883e1b3870e59843eb0fa9991102cd8200a84073ed9389053c9f221285a68e9402b0158d823bf8f0200a814e073c4f212b41a31838592124414f3ed817a14c855e5bf814e3a081a2073863655741cf06886b640c903a7f1a0d22c581cd0fac6c268941cf17d9f9a516945d068d3421a086ae40c9fc6800895e0cf414f573951e50f80e6160404f5ee944203a99ee22788b65fe99725ab402b3bf853235e8d82015855e13c84ae35b817a3ed84ba1028a7600a94664d2922a18e80e607389d61ad8006057816a40e94f68348a36210804e0fa814e52189ea09d840500acefe14c8d7a360805615784f212b8d6e3ed84ba1028a762a9816202d8aca0c696ae28d884205381a200a802e10193ae11a80a1102cfb6098868237a840a4c9863a27587e22da85cb65e949912ec4ba574952651080e602845871a0a29912ec40a40094a912bca760d689522608ad5015c55e015449f299a6cd108ca760d6a27e2b541ef36c8a6624a41cb37a89d618f8b6a1ad8da640e90f67f6849d028c9d618f824e17a40573608d7a35b8d5614c8efe3c080560728fb60288aca0d681ee557840b511842255941ef3ed80a2001835a14c8aa607b840a12b994a16184ba53888b653b44bb12e858318d8581161d7b622d97d9160c24e1a086ae40ea0d217244bb32988b64fe44af00184ae1af94fe22794e112bd7b622797f5102c0a20d68fb614c8aa618e86b6001903240d903a8009a2a43da0d20fa994a1028ca246b94ea5398cae534440b02d876a5aba59e4ff43eb18e86b640ea1da3ed840a16083ea541440b18e86b640ea0d287684ae102941686793ed07bc0a20d6831a29d8fb61b19f861ed87be1ca872e07b85320018c6e12e94fe4d092165479522224863612894ee1ad947e1bb86e633f88422ae903654287d61619a2a2998e2512ec6be12e97f51afc6821ab903a83493a618d824e172d45296141ef1ef872a1ed9f8602883160c1835a0c68a763ed86c614c8aa618e86b640e90f6834800607b8582541934a48a889220c8f3e53d92ae5218cfe69c8ab9160d0f618e93262d5849f526849e52a41ef18e86b640ea0d202d84ae5ab86ee10288421f5872a26891de2aea05e16081ed12bc63a1ad90328008fa2967868230a9412214a299102c24e20c40a329d8fb6343a3560288ad62609fb212b840a00199fa67d99aa310800217284d667444af00199fa67d99aa21497f653f80021a084da679440b00199fa67c99aa2148bd25e393da3e894d5028c0a221f43ef67d99ce1339981072d5423608f023bf8d5635b8d7a01587160fb8aca00181ca5c6840a227a3425d041cb00183ee0c5835a0c68fb61b184ae8a7887e1f6873207299ba06b9999072c1ca2f49fda61c92c22dfa18512bcfb612b8c6e1af883e07284326a3885266e43ef3ed8bba00199f207283ee10247177e187b68d58ebe0c6800631b84ae5d094c612ec18266f99ae133997d12bca763ed84ae210815606d81ae66f84ce66b44af10c889259644334ee94ba0669725102d71a22d972d0fbe3423e389f2072971a2279741072cbd20ed86424ec41b7661999e12e998903ec00267d40a321e897a28b8ad5015cd8235e8d6e35585323bf8f02028805616d8c6e1ed81b603e83ee3ed840906dcc6e1ed85b23ed84ae06d863a16881c906dcfb612b8aa62f481b60c6835a20f80e6329882506dcfb612b8faa1c58a762b5897a260887e7ec81b610c9c366ea892670944af03980ee4f944332f480e620981824f641b706d9bc66e989266f641cb7bf81b670740570288d8235e8d6e35585323bf8f0201581ca0fb831a2f743ef8d583ee06d9bcd02ac67621b40570288d8235b8d5614c8efe3c080aa03e80568d5831a34540fb))) (q (q (ReplayFast.packedGroup 6 0x1fa859f15694aa09386820808ee245896c22838a2240d88da421a279134c02a3c193aa09a806f2b3831a0c1806e5aa838b2308caa167406f29d8a9627b854601b862218d94aa57d95620808c2a38182c65b08cb6884a13a26189b501bd4aa09386820808c2a01b96c232da1965a4426b00a96f106dc9ee06d93fe32a8bca4d1868250d8546230816a1aba4e640c903640f856284b8ffe451938613486de196838a2f0a40d06dd34650d854629d8a960808c2a5048cb623687ce7618ab606d831a2618c560e9405b00a826a32a848a3888f062a58aa65bc93aa17686ee0bb805a17c89da0909f3e51c870b3b29fa694c405b2ec82ee18f89d61518a7601686b640d903a876a0d20a6978a588979a2308c822dc86162499f75016cbb20bb863e275854629d8a9627a9a162b588861ad903640f90863da870e37c870a1858bc207c832a05781d605e8342591898e9458eca016470f589963258d8c8205a87ca29888011bbc63e15194f22308c8205a86b690f903616385aa16990867549dce71a877e1ff448b2a98ace0c6835a12285da53c8607230859f320859d176c0b65aa448b54680b65f3444b4ff80b64d1429b18f848909ac02a09a82424c78b520b3835a0bb8bba208947109ac26a29c802a0a6835a86b992a4ea863e5bc85461ad903a876a0d2112848b2f180ea2338959112cbb25bc85460bb92fa588861607c832a05c82710a6c02a0a6a1ae0b3c2ce4ea429b09a8a7200a8a962b38aca0c683064ea85420b3863e1ad903a83490f640c82aa7f1838e112951a4879222543891624394620a695028848b02246429b488921e2a2829a5208ff2192868e0f0898e268a0c60e787be15f89b62ff8ab9112d6f286a96c222aa3290e3c71a25886061ef436f0928ff10b3d6f211294a909ac02a3888f05053d3264e882024e5404f053972100acf02013966e0138efe00a9675053c79642c919a9ba849d00ac04e00a8f020db8fb60d888f623a8d6a053836207aa04e2a9846a00f836227c81ea08a9f5a59882ce0b29e7e36c826a16a85a20e39df511ad5c2532436f013848a3bf846a17689d60bb8ebe0d686ee0218e8259596628d48db212791a2466909643d836e7d796011bbc04e5c7973203a88b605a800623a974601a80865d5406b2988069176d3ce4ed8c8e318918e468a002423a28617486764ee88ea12b446b0d688f612b8bba19d846a23d84ae19d835a3e3897a2ee8ebe1768e828a191b268a849e5c380ea23d8b222508005176d71e03a88f62c880062279745122c04e3c08aa612283ea17694ca52d8c8e318918e468919a800908e42590f68a185d219d94ba23a994e51b86ee8d58bba52c879652f46ef01394ca37a8a6a275802a3c08aca0c586ee4828ba61dd864251246ef53289d637a94be11d81ee1e58fa652c828e1bb45db2a9857302d9659122c8f6013848a4ca85728d58f8e52c897a03a8b22001889e52e457301391f247b88f629d802a3c08aca0c683060c5857252c80ea001889e52e87ce33c825a33885da22e8d9a3ea84761c3457327594ca3a0a53a52f847607b86ee127828e15c448b23d804e00a8f02122a3563e38bba25e8b221cb86c74f3971e5d180ea1b1448b23d8dea29d804e00a8f022b2831659c87161cb920a16d938a09382d2595a1f6575848a550472f64a938a0938bda59896562438a6603a86da7e2874a001471794e938a275824e2f686ee59842df0938e8237a9ebe0b7918e63f470f0019a4607199a11bbcdea2a38a668bd8bc21b646c722799ed0cfd022426805742185d1013c04e0158efe3c096fd015c0560138f020cf86c63ed88f623a814e17ace8217a8b291b1c33e013802a3c0a3564e9845a5a3433f015804e00a8f022b3835a0cf86c352985eb3a086825a985878eda1f10cfc35a0c683624e9833e52945837b09b4e0709a350cfc682160824e5a385428b080ea40c9a3a6639fc606b833d160c24e108c682150a2c230a903232d9fc6865833e06096bd015c04e3c096f9013c056013814e01382ee015a35600a8efe160858610880864eb85ea1afd2b607344238d588f62ee842212b850619d93ae18f86aa40d9a2a17a8db20008e9917ac45a5e74587160804e0bb80568d5802a16188f623a808617a87e21169681021ca7602145eb3a085ea4e486be21b86763c48b8517ace824e485ea1afc5fa50145eb37a882e1c3458712b86768a191c24118d5212b4583015a35600a8581021c2420218329160c5424ea99da03a9691126e0fe57d404f015a35600a8efe0138fb627c822a83b9f5a23d88ea35a82ce0b29e7e1a68fea813803e09a85a212a838f2a5995a0e3809e8db404f0158efe00a81628d5804e4d294ea116c54283e404f0158efe00a804e058a35629d84ba2ee89da090920a23d88ea35da65e02185b616a80160ca849a0518542209845a66c44bb4c987e2526404f05f944218f804d05fd4aa15091aa4ea404f8d58aa651095265ee876a23d80c205f804d07eca6a) (ReplayFast.packedGroup 6 0x4518ff22268d3a2689fc24e3439f4c7996e2d486ce369938e1e78e990e3c36a0c583060d6831a31f839e18fa33e40d9a2a3a68da63ea8c7e18fa33e40d9a2a3a68db240e90f640c82aa7f1835a29d883e526838e316824e5a6845a1f696b10e7cc7e156836a29d8a96529968e1f596d2299874211696be22a818200183da21780e632d955e1928ff20f0a206263839e26d8cfd1d0ccaa1d047d7244a6de2d49fe21d0c6065a94013021805a00a8042004870b3c187424528c7e1f5883517cc2ee29d8a9617c89da0909f3e1c283291f5c2ee6488a9647291c64db8b8605087d64e6483745293a51d0d14a075d3a60589325004c0861d0805a00a80423c18a762a58c7e004a1ae20d883e0bb80ea0da982267d882a26d832a2c2823a09c40131568caa74c869612b9646221817a13780126bc81d60c88f6a98a903e8cf482f0908c3e2084743021805a00a804220b88361d048531698596831484b53894da47d81cd1d0cc7e86b883e03a99f649d8c2682699f267f8bc652996d20da80ea2748886236881e67a87425af89268d8483f5a0968e49581cd20dc24230f8c7e208482f29d8caa31f99f603a882220b88862308ad627a967920bc82e05891e2073949920bd68e52996a668596be17485fa060a2f24204823090996e16aa631021c02a010914a02193a11f5c9da0909f3e3b2a531021c05a00a80423c18aa60218ace2b2831a0d6830607f87161e4d6ee4a381ce5b3471729d845a00f8a96244996e9b789b616a8dce16d884233f8156118863e188931685b95ed07fd6ee5a880b65284087016802a0108f0607f82ee64895ee0948622021a1ae176893e40ea0d284797a65e592f607345db29d82424c79eb22ee40870bb992257b862232a808617688861a584ad176c93e40d908668a924e5f2969a4bf81cd021ca76090996e02186f60ca85aa981800298c41ff00a804204cd6ee05894a1010ca76016802a2a58efa25181fe04c80422b383620c6835a0c1845a03287320da96960b892ba5b188aa00180e65598666829829e1ba899e261872a82289b63728ab9116ca961f38a360e98c4e1768c55010c9ee29d87ea86b9d86010845a8e289461c593ad125c2ee0d0895214384f212547173a0939a4e58c7e1c5445b83f845a5a595fa1888821116ce8239695e2576a5f632e845a04e99f9010e38a01080cb05393ad010c9461cc855a52b96965b189d203a88221168c7e41d8182186862215880422f099aa57e83c20bd80ca38181a11ccce8231f85f652694961c5ca662e5877517dce8215686820938ee24588a0e886413307f8efa016802a1c583624e887160d68c4a98796f60d685421ab813240c8cb67f194a217d817a060994a5ae471727ba38a86b9d864e88a761fa8886987838a83f95ee1888e5a1e4438b31285421ab90325ae873652841ff2518efa016802a1c581fe2b383620c6835a0c587320e293911ccccaa1358c7a15688c269f9c8e9398296158866690f44d75a68a665ab8e820af916240d9a2a2e442bf1a0949107fccaa2518a768e287ea13582be32a87320bb8a76156a0fe1f5882e68593ae07f84a24df482f4fb84a24dd47d731e873e019882e76647335008546128a0fe4de46b342393090afc9ee15682be68586b24eb42bf4e48c7a221882e76687d60afa42a40d8b2e3fa86ad16bc1a66f444d71358c7a29d87ea2218caa151873298a83223e544d732a855a209967a31f9d321588666308a6320c885b212484d616b482703a8c7e67d482315680ea676872e67847173be805a00a87160d688011c5e61e2518a768e287ea221871650793f687c85fa468940a4239a1633693091c5c80220886221c548239878caa2088c8e87c91a64119d6e1ad866614848235f49a861c5480331287ff8b0a61e40d9a2a87c96a11f6c8aa8c9404303a804267d81f220a83291f5d08668a90b51e5d68e94e96d11e4d43a5eb8542094a1a2847477f4cf816250c467f1f388da76199721fa8ec602b45ff64f867e17f477732e88aa3a9475f31e8c611d6c3627dc474b15084a11b7d5de07f95e11acd39607f9391134d3924588c7a40d9a2a318434f3fa834e521405b016836200aa38a452449b1aa903284b95f510ac8aa7e8426b2c582065af405b13493aa016826a1b78499057c35a2ec8b3e1aa903e3da964e29d855a10a97b227a8ad6221835a1a589525919d5e74889a605e84fa0758ef2169815e853449b00a8a760d687ea2218f0627b855a12686b25fe9a1676197ba5f780ea676901a32099f51acc6b218887491acc55a0d686b640e903e8348f6a1d6a1ae5ee89561aca11d1d6c55a29d835a1fa88861cc97dd1d2e0fe59447333208caa90fa4e61cbc666158449b1cb8622126472f0d68a7610696c2685855a1ad903a40fa0d23da969203aa11e07686b309286b1106c41a1cc90321cb91611ccc2061cbc6763c495f51c5e0fe57b44d301684d21b7cefa5be465b03a99f5176c98684e44d35c0802a4ea826a29d84d2)) (q (ReplayFast.packedGroup 6 0x4802a0119669024c2ee0d68141011c09a0bb835a0118142004854a011813e02493ce026835a2ec96120948efa5dd8df20bb8a7600a8a965d5819632a8bae02b419786b867e5c7885a5d1409302682ee0d68046024814317685f1024c0121528c7e02680460d68bb20bb813e3be8a7600a8a96050809232a80af065832a94b85a616c8932069409300480463be813e026835a2ec8c7e050854a0bb8a7600a8a9686b867e00f809206582ee0d68a7620a881a12b8ad63b280ad050d3ca4ef81424dc40930bb832a169823a23581a615884ea0e08091026c08e00a80120118efa04f809a0c6830e0708a762a9977653293ce11aa1ae068867e1b141c3004809a0c3831a011813e3be802a2a98c7e07085da1d888220fa41c30048c7e152809a0c6804604f8efa00a8a9605c819632a882a86b836a59541970c8831a98c85a26359d3267d995a158844e11f80e60ee409b0118efa004802a0268ace2b29672152831631f819632a894e0b1860616a85625cb8faa19296620509601065c13e0c1938a0da831629d845a065856229d845a00f8c7e2a5965694e966e07085aa163847e192a03e1ed87be1ba89861ca89b62ae92da0509241070cc7e253a09a22288aa5ce8db26de81c2697419731f854a2a583be25082c616a889226d845e2dd87b65c6970a5c388aa36c9edd026c0463be801200a813e2a9809a065977653293ce11aa1ae068836a5c7419729d85a60ca85aa3ea85a21528c7e05c819686b8caa94b856211f844e0f8829d065cc7e1688196158864a0a095d6050966d0a0d75246d970d065c54a0a09d3105ccaa64f283ea300a1ae3a693b246788ce2f18ee9026c13e2a988d606984fa026977653293ce11aa1ae06899721b1409b04f88d606984de29d8c7e4e2809a32a895a0c2a631026c8d606984de20b84c68268bda75c40930c285b225695321244047011808f004802a59a404700a809a10e80923978012118872e0d68a761fa882a0c882ee2a5866616385a20b885220be80461489fb2263995a17140470d68a761fa819e011867614383fa561958a55c8c7e1fe4047067819604d8952142804605c808e33d4463026835a29d80920bb85a60ca443b00a8f05102c40a5de43ef52d85725cb43bf64c982a070984d0eec0020a7439b76080cf67d9af213c85ad026c09200a8f06004809a0c68a761fa882a033429f72e99f676e856e73940cf29d87ea152a38a19980ce1589d31026c012152809200a8f063978e4a0268ace0a78652199856225785810b1deda0ee9b59026c09a0a7c6521a6409b29d809a19985a216985620ca82834608415026ca762a589ee1528099054c3ee16b9af1033cbae31f94ca06893cd026c65219985a216985621f1832a8538a420548c662c38bb603385520fe9589024c02a024809a3c18a760d682821fa41a76789ae20699bc10a0c35a27b82ee29d8a9621f84da13c9fb226389a624984c5026c01259d80921a6802a3c180120268ace0c1831a29d89463818676152894213685620a08c722eb846221e85b6823428315289ee2a5894e1fe8caa222892611688ce261829e5c2409b024869a00a8f0629d80121fa809a1d68a760a094ca4f381a232a8bae0b1832298c428331f82810b1c32a256879e1369eb90a0c88638189ee21f84e615882c60a0882a75b428329d8a960caa43e1658a1626d409b00a8a761fa80921a68f06004830a381875a27b894602694ca4f381a232a8bae98c41a386b88da5c780c25d1409b290888619d8a9631fa65632a881e86b88da026854a21f839a1fe85620a0973a0688bc2226439b236803e0bc830e0c2854a21f87fa15892d20e68721024ca76004802a2a5843a0d682ee0ef84ae25496462b0898e2698f0624980920d6832204d87d64bb92ea4f3a28a98c81722eb47d70d6930d024c4ae221835a59189521f592ee0d68a760638092137887d024c2ee0ca84620de80928a248d767888d66b8495b0ca85b2118488b6549a566dc845e26d81a62de9c1a13a849110ec02a3c1888a0c1831a2b28ace29d8012256843a69481c26db495b2a5854a250856218b8c7e253895a257c55259d495b381a3120b1898e26d462f18b977d253df0269681c26dd494368c9eb60709b4924cc4de1184927117a2ae26d488b004967600a8f06251802a3c1888a0049d5e246ca761fa888627b8532154966218b8c7e2998ee6467914634e8bc22cb859a11b8601226cc7e29980967e548932448bd518bcc46532455318b8551222ca7600a887e1fa479f0c8879d21fc886152a5a521ecae6118485b2a2906920de0c6164a40d1f6cb5259547d731fa43d1e7c5b2998476332a8c3e16e8c391d0c0ea5384553653946d0f6d5d6595885a597438f2998761097c67a097808731f85464588ee2283a6c9016c6362cd40431a69d81004c05a00a80423c180860048ace2b2838e0c1835a0c6914a4e98c7e1568a762a99326325845a4e588aa0e7939a26e8db22dc8e9a154936e467934e) (ReplayFast.packedGroup 6 0x5696b90c2d4a21cc845a32a860652442fb5b0820252a406f0b18eaa3c193aa27b823a29d96f201b859e2b5406f08e82c63aa8f064ea806e5bc42c708e82c63c0802e4e9802e3c08a7600182fa0c288ea2b5897a2c886c10c2e3560c24313060889e6f242fb00b8f0229d80062b3831a0be83221b080c71f3831220e80c68cc43230be831a00b8f0229d87261b0831328d8d3e2ad42fb001802e3c082fa0c2ce822c5a2c25af90327f182aa8008eb2378896a0c2931e05ca3310c2c83e6a094a50bec5ea3a08b168b090328008eb225a842252942c73c0802e5be423b08e800629d835a005a356685a1ae0be8eaa3c182c62f2993e25191b268a80290bec23a3a0800629d835a005a356685a1ae39682c78d486de57b423b0d68a7600180168d59a164ea96f210696c1015e20a40d40333ed89f229d800696e988a684878e42ba26900bc02e0d88fb627c80323888eaa00180da8578f0607a8fea3e388ea813823a058a28621b91b253e80565a6423b3aa8fea2a9821e02d849a1899625087d50e53994f254081e326e816a01a402f00b8eaa3888f0600c814205f816212e402f3aa8a762a583060b883160c68aca2b38032001817e070a6de6848032070996e37385b63698b4e19b931e3a0823237a8e223aa8a7600181e28a182627e68e4e67291b214c8a6a68a8e9a31c821e048811a1dea38600b8172210a54e1f487ad087cb521e683329639379078c6763fa86028318ece8b383d1070c19e069c542098419f1a084b905cc0be0319fb9054c68221b40333888eaa02e40170bb801600c944d02ec2ee0d68a760018a963c182e28d5801627c826608a8325005c2ee5138d12005802e02e8cdd02be1c202b41432768bba3e38a6e0dd89da0019a1223e8d8235d877a04885a68e140af1aa892e7e6408f15188c205a86ae42e81dd011c8aa43e40433a68bc62338c3100ace8287c819d004c5b612a400702380420c5835a0c683622b38046004802a02b8efa0018aa60fa8caa2eb8606050972e22a815218c84321c996023419e5e21c400702b8efa0108ace011801200a83624e2836a59c87da0d8831a0c18a76116938a0c58c7e05ca09a2f6965e22a80060a59c9105cc14222a965d054c8c22339705050da7e0a59c8d02bc0ae00a80420c68ace0048caa181965902bc02a3c180420c583060d6831a0d88aca2b38a7601180121168a762a580ae381938a186809a18b8c7e33a88aa0018296626892672340af257809b1528171010c046004802a026804202b861a0508bae32a938a054a63208e816a4b28271067cee6299969902bc012011861a0108142026802a02b972a4f1816a054c61a2eb8caa98c83226bc40af00480461868042050809a00a8bae32a8f064e2a6320c885b202b819e05440af2eb8caa94b8562186a63216c8a761fa89020708c222a64043004809a29d802a2a98bae32a80425db972a53080b65da8efa5dc8e82318918e468a0024239fd217495ee5cf875a68593c61969715010c02a0268caa0048bae010a52e1588aa60048efa00a8bae011861a04f83ea98c80ae1a38851033c46a5dd40af59b863257540430268a76011801200a87ea3c180ae685a38a2518caa2eb804206980ce5c7865a4f341a75c8865a4f440cf32a8bae18681a698ca52e0c8859615880ce83141a74ec93b64ef816a1d7a0ea1f94043257804102bccaa2eb861a24080ae4e2a52e158861a98c81a6760885225740af32a8bae0b29faa94b85628228c223d098c5026c09a3be8046004802a27b9d8686b80ae59aa35259c854a8e2938a0bb8a761fa888627b861a2a5a6ea31f83da5c896165d280ea274862a41d958a2f0849626389a62498e7216ea631070c2ee00f89ee29d861a2a58952591898e269892698ca52e087813a4bc83124b440af59aa38a27b9d8686b81c24e2854a02b867605cc17231f96761fe965d069c676186a63294b83220e640af1528e0629d87ea221861a069862e31f81e294b80ae27b8a762a598b624d830a24941e3251891a59d41c3257869a4e281a767980ea59541735df94ca0789745026c046186802a3c1809a05c86fa176996e2938dce25d417300a809a4528012070a1ae011861a05c976e4f1974e5c5864236c80ea55f99fe16d8b12903417300a914a070a1ae3c1809a2ec8012011861a05c81a649d8c2682682c61a382f90b1c54a0b142fb20d85610b1dd3a38b9d2d069c01200aa1ae0708f060268bb20b18c7e011868e06942c75c794ca2f1836a02988da5d141a7186a632165860211ba52d026c02a00481c2011809a00a801201181c245281a63c1a1ae29d82ee024867e64a938a18c961257f960631f854a2f180ea41d409b45281a686b82c64e286320268c7e58442c745281a605c82c618ca09a584960a57f8db293241a706993c50b1c17218c961220995fd05cd3ce1528c7e05c429f32d8035070c01259b41a718c95ed068e5da180419709ba159050c9f28e940af0a599d9026c7622084047)))) (q (q (q (ReplayFast.packedGroup 6 0x12c0060a2816e3c0800a2a9804a0fb948a02d966d012c00a001828a05b8efe01c8a7603680c665b931e050866e2d38b5236985b68cc831a04896762768f02012966e0b482de83795d5012cf020a294c6659946e157a0c60128739031c8f63bf8072002a6ea001828a05b8f0259d80c68d58f8e0488d1225e897e2608b2207b993a0a38176598428f5c683125d041770d78db218c82de57586768c440c700280723c08efe001828a05b88f659da6ea29d8aca0c68176031824b08e81ef2a394c652c94be52e89d637a81ee0d7849e243871e0a3906505de6ea05d823b598821b9ba89be299966e2f6857684d82de1b6861a19095d619d8bc2550a0c615783c2164848d05dca8e531847652f89d637a890e07b835e299849e0a385ee46391a24308bc24259f6505cd4ca5df974632e854a00d415f2b3831a18141332368a760c8411f29d835a86b801501cd672002caa60028efa04f8072057817205d8132047870a32a8ace0c686064e44177112943d05cc172057813215680720028efa00180da05d96a6230816a0778f6242191fd05dc55a18f80a28cf903a43da0d220c896a4ab8fa617241730028efa5be811e0578caa04c855a01c800603680a212286ed057c15e002813e3be93a604781320028efa04f93aa1c2831a29d8ace0c1845a156800603681724e588aa060804631f8f5e3d8839e8bc9a2a127939905cc00a04f80724c9415f04c855a01c800a04f8efa0478a7600180da057a1ae048817205d8c7e08694a6093808620f86761f788ce385864a0f28ff251389822939d86449829e5af421b01c800a04f8efa0478a7600189da090876204e8ed238587de7604177058863e8cf903a43da1da834829a20c92ae65e884905cc2ce5be415f04c855a01c800a04f8efa0478a7600180da2b38aca0c683060c5845a057817231f81fe45887de385813a52996d25af8a6605d41ff156903e3da94a601196bd05cc55a18f80a28cf903a43da0d23cf891620c824a25a92ae3e98da665b94763fc9455057d6fa156863e028a33e40e90f68348f3e2458832520836e518413b684a53a05c811904cc11e01c800a3be8aa607f813a01c800a3be811e04c413b047800a04f93a20c1831a2b28ace047800a04f8efa1c5806d01cc13a0d6800629d800a04f80161cf8546047a1ae32a809227a8ad61e9878e2219a163be815e31f870a9398072158863e11ea43d057c35a2ec82ee04f8efa086815e50f942650493864ff8a621f286266659092342415f04f835a0bb8bb20868efa00180da458815e40d903a421a0d23cf870d086c6760d2817a5b096aa5b587ca298874d04ec11e002813e3be809201bd6f21e493a100bc42e07d400b04780063c1802e3ed8362483a15e08a800a4568fea1a6803e02f806e240811204287a6004406f0478f0600b920e002814500bc00600b811e3c1806e08e813a29d87ea25180da5b68a6607888da2388caa8ae821a3239d9a5538c8a1b4824e58f80865eb413b29d87ea2218e22005873e86b878e1e98caa1c4854201cdd9a76ea4e62d08562119813a0f89cba77280722e383969468be108ec06e0478f06251802e08e82f729996d908ec3060d6831a2b3806e0478f06251802e29d800603681e2116821a32a86065bd421b13597d1078d4ae5bd96c61568c7e05dc18222a80463d78f628bca0c9047cefe3c0802e047836227c8f8e5ab800600c8fb60ae8d6a23a81ea03680ba85781761a681e2602816254441e33fa81e27c797b5078c9ba36c8162150834d05dd81e5ee980e07897f905bca760d68ebe005411f001802e3c08efe02e94ae5bf8efe03693ae15080a1041d6fe1af93ad01bd70200bceaa01b823a00b816e002ca960018a7627c83623c19a1683b869a3fa9d86456822a086866a32a898e26889a602f800a0ca82f604d87061098106158811d04dc5b60c2411f047854201f9b4e7b284ce784400b01d81768be81367e48c5e990800a0c2d86e39c416f01b822a01b8fb6001802e05b89021e980fe042811200f8eaa3c1823a0d8a0563fa869a004c36227c915a086866a32a8562269a36e0048e7105bceaa00b823a01b81470d8a1ae00f8f0627c8a760018a96456a15e08a8946086866a26389a602f869a5f8814601d830e05b995a1c8993a2c6837e7eb852d051cf0645680be086822a00f832a29282f605188462028b02162830a158845210d86ca14b430b00f850a149851a10d982d00bc02e08e8f0201ba56a3ed88f623a8eaa00c800603685ea0b1d51e5ec97d65fc84466014217099891e08589aa392983108ec06e3aa823a3aa8f0202e423b4838f05053c8e61ab406f08e82c601b830a3aa8f064c9868227b8a7605393a21349d8623683230c68306116430b3aa82c63c1894601b89ee08e8a76001830a2b583261a0815a23683210c9d4a21cc8c7e2369a1632a82ba2af9d990c2ceaa0b18f06251806e08e8a762b3831a0c1830a1a0815a11683231ff85f631e84d5056c24e1a08732) (ReplayFast.packedGroup 6 0x19d885e32d8789029c0067de948d01ec00660688da7de800660689465a58732167407301c806e01e8049026c0ea274a1d28cf407b00488ce03a855a001807a5bf802e07f91621f78e1602694a501ec55a2c586ae053903205e826a3329fb5004c0ea274863e004407301c804901dc0062a5918695489da0c183161ee880e61c40733438a720019f7a2a5807a5a4968e18f891295486fa19b8c7e0c189b67c5406f012800671c89820bb835a219404b0019f7a012807201d806e5c594c200b973e0308032029861a5da8bc227ba3bd00bc00600b406f01d8072012806e001981a2369f7a02e40df030a0a202940bb38080065a294a215080925ae408b093867a022406f01d8a720018a9601b891295486fa19b996e0c6830626d85b65bb863e6df9f161339e3101dc006012807214a88f692f831a7de90e625f800646183aa01d80ba59580ea03380be5d0973a778880658140bf060889e6a29c3a344993902ed4ba11d94b22279f3603a9b9e6a2a62e16d8d121299e4612d9ea101dd1860ea807601e8542026c0ea02896be024c182227a09e02e407b20f969101dd18601d80ea525889e6e79a8a0488d1264e9c3a15781a901dc84a5394073001807260688da221852a0129f7a0e2971653080ea026407301280725bd804a01c8c4a59a85425bc82625bb40730019f7a92f90e601e897a2c880721a6830629c8a960b888f6461807603a80925a54077001a4be0c688f67de807613c855e04899c26a281ae669407700190e6260897e25ca4be0c688f64619f7a2a5807604883c2192860e84f857e164a44a2fc8c0695b905e2cc40933a0883e07b821a5c3407301c80ce02480dd02ecf5e255407b02e800692f831a23d91867de807a02f80fe04a810204480ea59d9a8a041889e5f9412b7c8888e6e1407b02e800692f831a23d91867de804201e811259d81065b641133a0824a042c19e2c5407b01e9b85040c10a0409721042d63e523410308e94b103fca723348d4228d40df549981e00c97f9033d7765d1803253240bb0019f7a01c80ea02e80be69a862e024970102fc55e04840bb00190e6260897e92f831a23d9f7a01080760488d1264e81ba01e862e8c48fe9024c17e5be407b7c881c67b440776a299a60719a4901cd71e5ee817e5ec404b0019f7a0d6811e22088f671c89da27b89820bb83420d180061419a0274580ea0dc97165e997aa0739795011c54a6924043001992e25e8b2100cc71e2278a8a275824e06080c2029a2ea38a812900bcd063344013233a33e0fd8bc62419039002c0de17985120bf400701180420028a760018aa60048efa04f83ea473835a0bb827201d8079004c04601280123958031004c04a3ed836227c804600280723c0801200ba0ee257869a32a8bae76040132a58006002804601289f23ed836201c8f02044810a29d9a161e98782024803e03fa15e08a869a2578011024c03e07da22a085851613ca3d22c28b264b88c9e15a40730128fb64528d6a07a800601182ba0028aa602ea15e033869a25796625959f1e596404b010800a4e240470028042011813e4e24047012832e011800a0108f0627b80be0519389012c046010800a001807204f822a452820a01240730479329012c04600280420018f0627b80be0128096483811d012d3ce0e494c9011c00a01088f61014043010804a01c800a29d80060368aa632a8bae04089122768946090996e4c79a126428f061de8da61e380923a68bba468919a3db8142159854a05780465cb92ca5c990061d49601050c00a530815e52d410301c804a002804200180da0408efa9ba8bae0438ea24688f6e596816a59a854a23081dd043ca6607e410301c804a00280420018aa63c1810215c800a59b41030a280da04381025d3410f2eb8caa036854a04394b611d88c205aa52a3d881dd043ca760d68bb20059d32158847a114810e1a59d6e73982721739d81040d76a5309de20d68bb257b4043001828a047804a01c800a03680423be89ee25180be025809b59a8037152809a33a88aa44a8035025d4c253394be52e8c7e29980961dd40bf04c9d85010c00a012828a29d80060368f0601089da090996e04e8da6385966e65995d5010c00a59b81022368ace22180060a28042050812201c804a3c1800a0478a760368a9605d898e02f944e8cc811a2928a4e0c382f201f88461a9828649da09a309841659585328818cb600d973e0599739040c0060a28042050812201c804a3c1800a29d80da0408ad6260817705d974e3fc828105dc9d60938db277880c6468919a0ec907e43d82a618681761d9a15a57f417785695ed040c00a012807200180da0404143002804a01c8006036a1ae040c1325988db203191a23db966a597854a01140c73a68c7e59a404300280060a2811e012807253094c631f80c665b931e2d48da61b3804252c40c753189d647c91ee11d94be3a68a66468919a41f909643d892a1d99f5e65886ce52c946e51288ee09d8102043916d)) (q (ReplayFast.packedGroup 6 0x6d9404f001801627b8a762b6831a71c981a00b8946019804e32a8079013c28a849804e5c880725d640670198081024cbae42f408300b8caa001807b01b807705a8ba901bc16a6e88c825bc4067001801627ba126019816a01b83f2154869a6e1406f0a28ba29294067005802e001804f013869a3fa816a6e1404f27b8e0619487a239d85422f08d7e7ba9b661fc9ed500dc02e00d969a251801500dc922013803600589ee00b80063399c724e496ae59682be59e810e3a080ea8b080ae40c9036186a00268a8eb232c8de28c8404f0018036013802e00589ee0019c7201984d659640672009729013ca76849403700b96a9005c006339803659b80364e28036019802e0018aa6005918695488860d6831611a8faa60ea6ea29a8da61b38e9e1ac91a1005c036019819a00b80062a9801601b840a5df9c7227a804d005ca7652f9c720d689ea005a6825c3406f00d8066066802e0018a6201d80725c794b201b8c8e0d6a61101dca7627aa12645c9c72025967101cc6d203a816a012a2de8f99a7501bca76849971e0ed94b22e082960d6816e680406700b9659012c0ea1b499a68ae9b8d00dc03601293a5015c0ea86c404b00d96fe00d802e001804a01586c25be405729d9c720d689827d4801619d9a0203a97b25e18b9a161404b29d802e00189ea45c9c7217a96f900dc03629d802e0018aa601296ae02d934a71c835a0bb89da27a80665539da1012c0064ea80fa71c8982150895219d8261010c54271c80422608f6a254903e1b540432209c720d6888626089527ec817a141886100dca7600b800600d918695489da4c7a6de090866e0c6835a996863e00b80062a9876a6df9a6252b81be0724037001802e010863e00b80062a9876a0128036015806e48981ce544406f29d80060d6801675d9a0216a80ea7778db25e7405729d95265ee835a005a68100dc63e0158e8200d405729d817e333835a0bb8066768404b2a9802e1da800627a87aa71c831608881c252b40432a996ae1da96aa52487e271c89da5a64037015893d00bc006339802e00d938900bc02e00d8042012800660688da221855a01b8e0200f9396471a09e40c86b61ab861a19d982501bc00627b9c724c9404b00189ee71c981a23693264e582024eb402f00d93a60019f7a00d8042012802e4e3942a01b93961038bc6156871e0608f4632da6f24db406f4c9800671c835a017c2ee260a1c5012c0421568d0e00d80067de804a017806e01c807a01d940d01eca7200188da04c8add01dd4124c6941501cca724d093464cd88da1f391860e3933901bd3ee4fa932e4c693e5017cd0e21380c9012c04200d80062209c720d682ee2368982276834619d804a5039412505886e501404b19d855a1ab867640c82064eb40470f18bbd010c036010852a4e8404301080364e88006011802e7de804a4e388f6461806e4e5404b0019f7a4d193424cb933e4cd88f692f90e622791860c69b9e4ce8db27cd85aa16685b67c29e461508b5e12d9ee299184da7a8404701c8881010c036001804a010981a14a8886236943a4cf940a1a09549010c00600d805e01188da461804250d943a50c8152507404700d8006011918601cc8f64e8404700d805e011940e50494160549405011c0360178006012804601b88f650d943a50c8c4a21b941d01bc89e0608a720019f7a2b780be70e831a03ba52213a84de13c84fa7989ea27c89f320ce810a4ea405f001804a4d093464d2933e23d918612e404b2209c720d682ee23d898227689ee0d1943650e941e02a9431011c0067de93ee4f8852a23d93e646188824f7932e1a0886e4fa4037001807260688da011806e0129f7a017803638080ea27489ee00180ba2f0854a01d80de597407752e866253240370019f7a012806e011807260688da01780ea221803605c405f001981a22194b25c7970a0179722380a09e44e8006606888602e8bc27e5405f060805d01cc04a01b804601c80ea233808201e80ce2748d0e29c80067de8a961528c7e024809a244a55227686fa091824201d830626d8e8e6a4813a78a8119026c8ce03a966e00c8bc65ce9f967c69141024d4c610494b9020ca720019f7a23687ce2b791866a2831a20e8082175407b012806e011807259c80ea00dcd0e31f807a00d809501eca720018a96244a5521be996e01d831a0c189b637385b630d86b901cc0067de9655011c00671c89820bb835a0d18342047804a01c80ea13c804501cc00671c89820bb835a0d0817a0d18882236806e0129f7a5c280721a5972101cc42a44e87765c7406f01c806e012807a0298e02001981a236855a030824e024809a186803e5b0926e609867602140c3001981a23694aa02e8bc252580ea274855a19840bb38089ee001845616a8e75029c0ea001981a23680a6343894602e815a0bd81e102ec2fa5c040a7001981a236894652a873252b407b01c804a01b807a001981a23688867de80a6093855a25196925a0967e31f80862998182) (ReplayFast.packedGroup 6 0x580061a5819200f801e4e792824a1823e07396c9007c04e0bb81920058006007939e4a096b618f81ce24f96ca40d903a421a0d2174969e00e8b5257a80625a1401f0c5804e0bb819200f80160018f16002939e4a092865b795ea275848615181ce0048b725b29686369801d013c0160018366058804a7fb90ee411804e2d7893d013c0160018366058804a7fb90ee411805601390da68a8a5e2a791763858a3228f8e7e293849e00a8002656814a6c4832a60f8242169a2ce515805a4ce40577fb90ee41185461ad863e075404f481877d012c00652740377fb90da4218a5e0124017010804e2a080364e29fee43690de68a90f68348016015803b0bb819200f8696385827e5e4803900dc04e2a080427fb90da4379a2a43da0d2522938a093996a550801633b855e00d8057575a0d63fd9f5e0a896565988da61384017031966a2f680161f64027000815631c8a82639995a6be884613284ce74f9cc61578c6d006c1562a08a9e00191763859a6628f9b12052995a009801a60f88420458d8206c404f0108a5e7fb90da421965a012cc8e05a88be8ff8029010c006599403b0bb800645d82762ec82fe1878e8a0c683d622ea0c21c08cf900dc68e850403303a88ca062402f31f802b4599fed007c9de1bc401723380ea43da1da834818a1d94007013801e0058c8e00b8caa0019dd205a8016323802e32a8006266401729d8006339801600b802a95487aa0ba80325db8bae4f397565c7977605a80ea1f990720c0403329d801600a82ea5be800600a87aa00b8ce60b38ce601093a900ac31a00b8caa001806d007c00629d804e0078ada26b80160baa55284983aa339802e00c8a6a00d802a5d497425c693ca1b480ea05a907900acc8e001801e1fb888629d80160baa5528498aa605a802a59580b60f7a28e52f403729d82ea84983aa3398036058805500dca6a29da1260ea803629d8ada26b82ea9548ce605a805e29e94e24d094fe1d0907900dc7ee2218a760baa5528498ce6019a2de01780369a08c6a4ce8db200e4037212932d00cc006013801e29d80160baa55284983aa339802e00a808a54f80965ec402b001807a007c0160ea803e001835a00789ee02e981a00d8075007c03200a831600583aa00f800629da126339802e0129186276a6de4c7a65e22186ce0078e0a19d806a3168057015968d01ad30a4208736597404b00c831a0018a7684980160ea8ce600b8c5a5a3816a015975201293c9015c16a15093a60158f5e0aa90225af403300a800600c918665b931e2218da61b3803b323930a422919e3a640330018ce629da1260d6802a523831a00583aa00c803a4d094fe542816a1d089d201a403b01994be02094b900cc00629da1260d6948e0c6816a22d9b9d00ac31a0c5835a00583aa00f800629da126339802e00a9186276866e9b78b1e99788860078e0a19d803202396c200e809100cd34653294e6547863e05aa11900ac35a0018a7684980160ea8ce600b8032221808a02396c200a8091025c2c603a943d024c0ce4f3402b408818286d8029022d346539951e03a821d00cc31a0018a7684980160ea8ce600b8ad225f808a02496c2025942600c9805025c7ca22d8a621b480961fda09e420409731c8cee3648eee361a0826e284be1369e95024c08a29d8006849808f31697b1022c35a52a408305a886901ec05e005407310786b5013c01600b8006013807229d82ea1ea8ce601e80825c1407b058978601e93f9017ca760178ad901cc00629d8ada260801600b96aa01ca20252d407329d8ada26082ea339a5525a6a20248094ee0739331010c63e010404f01c801600b80060138ce6020802e596802e4e4801600b926a49985420228966577408333980824ed972e00c97260ea8d065caa6f294f9601020cce64e4807b03a854202896a501dcf922fb85aa163a03d01cc02e005807202e8006339981a27b80764b392ca5c193b66ef8c221e988fe2eb956e14885620399a4101dd6aa27b967a3058c2223f85421588aea7bc4073005802e00180725a68a6e0dd866e33983060c6939259691862218a6e2768a965a9967a18f86466df9e3225284ce90f407300b800633993925aa96a65969262073404f00b835a524403b06087363d7802900dcd7e352803900ac16a0cd4017013803601e800600589ee29d8ada0c68ce600b802a5108caa01d402b01e807200a808101cc00600589ee29d8ada0c6802e01c402b001801627b981a2219c72339802e02386822518029023d33e156875e31e84a246791a64c891464118e0634ea0a21ad4083001801627b8a762b6830671c8ce650d93464f3868206d80da023407b001801660689ee29d8ada0c68ce601e93d2019944101ec00660688ea29da12627b888671c8ce601e80824ec932a0cf93b9020c0066068a7627b8ada0c6806501ed3464f393ea504868206087361c78f5e31da0da3e2820e4d9402b323a3b600a404f013803501cccaa024406705a854201d8d72))) (q (q (ReplayFast.packedGroup 6 0x19d8ef24518d0632d869e34c407b380939a472934e26c924673b938e19e89f64db86520208079022c94602a8a5e022927e49e887619e803a579408b19983e229789b27d59cee43690e219e9a2a451808902acc7e2978e02526932626c80367d589fe19a9cee39f90da43886763bc9a2a4518cb6242404f29789ca5fb90da43b90e268a9046451804e73b86b6186862218d808a4a4929a57b803a556408b19d8a5e3808c7e3a88e9a39f8da63bc8cb634b8d322f088c639c89f655195da497925a00e404f151853652892924a6955a2bd95ee00ec04e2fe8c0e8308039018c00a13d80625bc80620058546002920e25193aa5b59f5643b90461ad84ee188956237195f5018c0160028946483806201dcdc6022406301895ee15093a25b38622264406338081d21a5854601895e67d590e245195e22288035018c076188939a4e580362298e7e8e4806101dca5e0ac401701d8016002924a4948f9901dc01601d826e1938a9e08a800a27f986645682d60c680a706580a3158809738581361a3808e1848e720f5808230ba3162bf8b6212987c501ec08e39c407700196660028e0201d8946575967259a948a59888d215280360188a2639f8cb67c1a46901dd64200540372958c7e4599f55005c01600180760259762084800602592de005976201d8036023809201e409701d800a0848095026ca5e2844097002807600d808a52296724e29542492925259a8a5e9498c7e14f90da438924668a914659580c63a889f63698a2a2cb86762f085de1d5409327d80822cb408f194868e3b38dd216681a200e4083194868e3b38081022c00a1948e162a780061a4827e0bf8bb28ce82ee86f85620c7831a164850214487c68cb8a3e2918e8e24983a6074851d020cc0a2fd803b194803901dc00601d966501ec5625d7957a14f976631f93c25c480f22f381220da9a4268f927607940774e2800a380803601e80763bd806e0018ba20d9a67901dc07659c407b002803613d894601d958658497565db8a562a440775758a5e59a8a92550406f30585c1018e47268190e9015c3860de85bd013c64a3858ff21a3a0c6260a0e500ec976372a30500dc04259c938a0028666251966200d8da63728dd200e924a2978c1a3bd83e661288126438e7e5958e9e17891a2596a0aa82ba562597403b2728cc203140372978e02199a08a006965659a8c7e2aa90da68a8ea22898a1e39f8a5e2aa90e245190d60aa88c600d948a41286763bc8cb6341885659740371a5a1ce3bc401b3bd8255005ce22005400b005800a5be401700d9642006800a0058036150803a3c894a900ec006385805609b864e45491761a3861203597925188e8a0f5863a08d86b65e8950d00dc00a4ea801a002801600d854218f89c62a182ee06486b640c903a41090f6834a0aa7d58ab26878a0229697be00e84021858b720a481f236996d67f79691006c00a0064037005800a150801a4ea89c618f86b640c90427f1a0aa7d58ab26879f427168a0e00d824e9bb80a100dd50e53c8b52539401b00196e5005d672002c01a590801a0028bb201b801600196e24e995f2272862236a97ed006c04e01b800a0058006006822a529806a5a9806243b90468b08056089401b013806e297800a005800607594a69498af601a90da57c96a668a85563a88c7231f800200696ed002c04e297806e00d831e0c683160d5801615080764a792a24e9806227290ee46290463dc867624f861a188863657c955e09fa33a0f3a1be15f817a00288ba455968e23c8ab9002c0063c5800901dc04e01a80165a9403b1a4827e86f82fe001803a144893901bc01659b406703a8aee03d403700580060c5831a0c7803659b804e529806a5a9806243b904624fa2c2186822609b806501accd6554406738592a24a780d201890ee411a2c219d86120f59176341a0c22868c9a09640637d59c5a1e5404f005801d00dc0060d9401f00196e1005c016590806200d8162007801601b89c60199fed00dc06e005822a018801e522806a494924a5988036279a5ba622965a16a859a1b986fe013406b7fb90da68a8db212780c62898e7e5758cee91a8df219d806a3bc406f0058062001805501adfee43790f61208fa607c861a862406300583560079fee2718016035948a018806743790f601a949a96e8da6019406b43790f636c80676159469018c0160078a5e7fb90da68a948a43b90460019176193868e4548e7e3f0a6ce166a5ba09e9455007c016590801d017ca7e110405708a917683b8e1609b864e1a3915285389fa0b28bea184404f10da161007c016001804200780b2527401f005800645d868e454a18239f859a96e95565b2854218e8a66968a6cd005c01e01380061a580167d49646269814a85c8e7e297800200a401700780167fb90ee4118056016cb8624f40570c6801e297804e00191760158e7e00a40570bb819200f86960019176385827609f82fe5e4835214083d613aa3d283083a21f0401f01382ee) (ReplayFast.packedGroup 6 0x3a0938a7fb95ca4378da6876a0d20908a7e7f78032595406725180533a08052598a2da59b40533a08a5e004920e598938a26c9f5602690d643690de8009a2a8348ee631c8c8e596806e5758dfe09480523ab954232d83fe15788b25978066595406f494920e005406326c89fe19a8a5e0018e061978b2e2788bc23068d4635d965655088ca03b877286e876e1b4965e1c6a13a596405f002869a0018f0a2579d8d015c012157864a3818055009d8ea00940570f08c1a91288ae164860d013cc720638aa201385a2130805605584de6c4994229440576d084ce783404f063868a09f8aa2015805e013a3d1017c1561409b122628611013db421ec84ce01f9e0d011c6fe195401709f868a86fa3520c683162518e06194812e84f8612182857a14083d613a859a164857e88987c604888ba970809d004c00600596e6005800a00180125ba403b1bfa3d5004c01600480065b740130018012005804a00e8042151931a5b8403b0058c7e00480060028f0e00e804a3a082c201086825b28a6625b8ea100ec016004804a001800a00a824e599a6b2021402b001939d004c01209980164838356008e22a017867600196ca21b96e1004c01600196de001800a3c382ee00596664e792864a2854617f95ea09d802a5b887e25b2861e1bd80125a1401700280165c0802200596725bc854652a8c461ab802f40c87867f1a0022838a0a62a4023005800a5c080165bc8016008920e88a967215096fa19d8c11008c01659c93aa15189ca22595f600896fa18f86b685d9041008c01659c80060028f0e25196d62959cee19d802100ac68a008c2ee09f8e06194a35204b8352184860a0c6852215885021648815005c00a0018016008802a3c3802e00e806288a8676013402f001800a3c3801600a802200b8045018cc4a013dd5a5bb404759a93a23d996ed00dc54210f402f3a08a5e3818946194802e312966a69b8da639b89ae27d97ee80190d643690de25a8df637ea00268aa0d23ad8ee63108b4a4e894a24a392965b3968a60d82ae7f580e20b98186486402f1948946381827e00b803619d860a1849f5286f8592140846e0c6854220540372b1843d00bce063a093c65d389ca7d5809a4378da6876a0d239b8e6a27d8bc25c5a0f203a9f4900ac0223a0801600280063c3803600b803a83d8e822978c7e151802a2c5843d00ec64e1978da61669a6e19d8ae100dce82297803627297ee4369a2a3f740372978c7e00d802a4e689464e9402f2978c7e00d802a598894659b402300296f60058a5e00280063c396760088e0625186525b68c7e15189b200b93ae09b865e1669cee19d860900bca5e7d590da43b9a2a4118e9a13b8da65598e6a8238bc26469695008ca5e5bf8c7e1519136811801a52b96964eb835693e401b271863e0064017005802200b874a57b402f3a0802e2518b3a00d95e500bce822978b3a00b95f1008c00a5bd800a0058a5e57e854600893ae00e96fe251920e5b68fea28e403b29786260ac40232728622006e19a5fb401759a800a00596763a0801a29795d631f8ee6463a0027f49489006d67659a920e2978c7e3b991a282a9f464e24017005800a522967659ba48a57540170028a5e59d966e9ba95d659a8c7e37f89c63b9918e468a00282a87463ab8aaa2ab965e32d96562219f81002c00a00180465b9400b0028e02011801600180223bd89464a1928a5b28f9a4e789be13d801a527955614d8212001939e555863609395ea01b867a0259685008c016011800a001802200e939e4a296de52789fe08a825e57a99022e7831a09b866a27f80a500ec0220058046002800625192864a296de52796ca09389be09795ea00e808e555809218d84ee0229685008c00a0118006008920e4e74023001804600289465b28a6600596de31f854638081d21a580765ad95ea22a86221ad807240d8cb668aa1ea3bc401b3bd8e0219982b60068c1a028a03616d8022157a385011c0160028e0225180620138ef602092aa5b594aa4ac804626c8f9a55893aa14d863609381261a8903a83482a603c806e5a440a33bd8e021998c1a011a03628140971a8808b03ca1d1020cef62518e02297808219a978280d8da68258e7e02689b22709681020c08202291c64e691ca26c9f5601190ee4d3904614d9cee1ad86761869dc5022caf694990ee411808a465821254a408b084923e48d8045020d1ea479949a3e693267d590ee411804601ed19651140473bd8e02199801a306a096374a3c23828ede011404f018800a2518e02005804e5bc92aa5b594aa4ac854626c8a5673b9f5619d82da43b8652411803a1ad956218d93aa27f822a09ba0ee0208b9d013c06200280162978946380804e150807a52892924a696ce4e889b227f866a08a9cee19d867a57b826e83b8b9e00e8083184831a11b809501eca5e01385422518e022a78c7e02a808a01e89fe19a822a020986609ba0ee2e7831a02840830978c7e29795e626c80367d59cee39f90e2)) (q (ReplayFast.packedGroup 5 0x2c19f9900ac002006802600782ee09f82761a28e620d4803e00c8e82001928600a96b68f489d618f85fa1508cbe5a78da60114033001802a1f896c9006c002001801a00c920e01095ea65397ea64f4033000801a27f866a3a0801200280063819e86483804a08a990201096ca9ac8b9e0c68a668b0903668aa1f232c89e22bc969d006ce8200080060068e820008012001802600a928a005804a1a0854e0039555009c002010401b010802a39695e9000c00a00c800252b802600691365bf401b006866a002803200094ae0098a5e00492be4ae89465b689b201a918a5ab86763fa8a826408ae20c680d215f88de1f38ce222ea211006c00200c800a4eb94ae00696fe44d80270008035006c002002803252b89ca00496765fb8af643b95fa4119196559800f306805615785b69634003003800200c8a5e004801a3a0802652995ca3698db296e9499009c22a3a0866a27f894652689b27d5809a43590da369a00268a993e87c946a524a0ee2e78b2e0c68af9003c0023a08032004948a003966e03595ca017a16a2f6400f3a0894659889b27d5a02202690da43795d63699a2a8768061000c002297800e006c6821e1a2c1003c00200c8e8229793262728e5a15097ee462809a51a801a43b8da62c590460158079000c0320018e822978012002948a0d9938a1a1a52627295d6436809a68a8da63b98c7232380025968a820098f0a38189461948056889800e55081222e88d8214e403300c8a5e002803a4eb804e483a22a5bf867615089c673b404f00c803500ec00a00c801227280365fb90ee4118f7224fa2c2150861a18f862219d96fe57e827e381a1be182817a1669156889969500dc00a59d403300c803a88a867600d403b00c8e822a88a5e004800a00182ee0148f0a0198a7e0b8803a2728e5a5fb809a43690ee3699a2a4118ee6013805a57c404f27297ee43b9046013403b0bb8e8247193a601a95ca75682324e48da619d936e195827e09d8039019c0523a08a5e00184fe5fb809a43590da43b8da68009a2a411993e3b9806601395e657c9232073404f0bb827e09da352398868a19c831e0c6803e1a2827e0d4919601384be12c801a6d9855e55740674e68db24e940530bb8e8229780522728e5a5fb809a43690ee3699a2a4118f723b98c72019806a150918a46595de19d952a0ff88ae15795e20d488a605e84720768cb622ca5f5019ce6200f8015014d1ca15084a2005936d00cc05208b806659b8052) (ReplayFast.packedGroup 3 0x200196e6000800a5c08002006800e52a8682004a2c1003c01a003800a001920e07da22a0d58f0a13c854274f40131a0802d003c002006801e22595f6005801e000801a0038b8a5be400f005801a0078002251800e52a96d6558868218da051003c00e0044017006801e225800257d82ee006801e00083ae004800a8d4831e39882e200596fa1b896c1007c0024ea401b59c8003002800600096ea008800a001801a000804200781a69ac949d008c00200680260d58266008402700280060068e8200080260078dea00a9382)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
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
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z482:=zl 9 0 [8,11,13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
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
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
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
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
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
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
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
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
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
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2477:=zu 47 1 [45,63,15] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2480:=zu 47 1 [43,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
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
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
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
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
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
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  intro h8 h16 h22 h29 h64 h78 h87 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u93 := (R u94 (R u90 (R u78 (zu 29 1 [28,25,13] (by decide)) 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 (zu 29 1 [31,25,13] (by decide)) 78) 90) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32884 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 24 0 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z997,(zp true [11,37,62] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1967,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z1967,Z1967⟩,⟨Z2665,(zp false [6,18,51] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨Z177,(zb 48 4 (by decide)),Z177,Z177⟩,⟨(R u87 Z1186 87),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2098 u72 72),(zp false [17,30] [46] 0 1 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2831 87),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z481 u14 14),(zp true [14,37] [16] 0 0 (by decide)),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1407,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1407,Z1407⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,20,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z699 78),(zp true [37,55] [32] 0 1 (by decide)),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1776,(R (R (R (zp true [28,61,62] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1776,Z1776⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3307,(zp false [27,39,53] [] 0 0 (by decide)),Z3307,Z3307⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 31 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1017,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1017,Z1017⟩,⟨Z1993,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1993,Z1993⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 55 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u22 (R u8 Z1215 8) 22),(R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u29 29) u93 93) u96 96),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2203,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Z2203,Z2203⟩,⟨Z2870,(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1433,(zp true [26,47,62] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3078 u64 64),(zp false [17,39,53] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z772,(zp true [11,14,59] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1840,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1840,Z1840⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 37 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1034,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1034,Z1034⟩,⟨Z2048,(zp false [6,23] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u22 Z2750 22),(zp false [9,23,53] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u8 Z309 8),(zb 59 5 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1290 90),(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2886,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z2886,Z2886⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [28,47] [16] 0 0 (by decide)) u29 29) u93 93),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1582,(R (R (zp true [28,35,41] [] 0 0 (by decide)) u29 29) u93 93),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,39,54] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,26,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1870,(zp true [35,37,55] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 42 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u22 Z1107 22),(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u8 Z2065 8),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2804,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z366 8),(zb 62 5 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1360,(zp true [19,47,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z2971 u26 26),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z608,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z608,Z608⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (R (zp true [28,38,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2478,(zp false [5,9,17] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨Z3238,(zp false [23,30,39] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨(R u87 Z967 87),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1889,(zp true [37,41,55] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2628,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 24 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1001,Z1001⟩,⟨Z1973,(zp true [47,55,62] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨Z2670,(zp false [6,23,53] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z187,(zb 51 3 (by decide)),Z187,Z187⟩,⟨(R u87 Z1193 87),(zp true [14,41,62] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [18,27] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2841,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [14,55] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1411,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1411,Z1411⟩,⟨bk45.1.2.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z708 78),(zp true [47,62] [32] 0 1 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1781,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z1781,Z1781⟩,⟨bk113.1.1.2.2.1,(zp false [5,17,33] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R Z3315 u96 96),(zp false [27,53,54] [] 0 0 (by decide)),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 33 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1021,(zp true [14,19,37] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z2006,(zp false [5,23] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 57 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1219,(R (R (zp true [19,28,41] [] 0 0 (by decide)) u29 29) u93 93),Z1219,Z1219⟩,⟨bk43.1.2.2.2.1.2,(zp false [27,39] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2874,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z2874,Z2874⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [28,31] [32] 0 1 (by decide)) u29 29) u93 93) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u90 Z1443 90),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2328 109),(zp false [3,27,30] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3089,(zp false [18,23,51] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z776,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z776,Z776⟩,⟨Z1849,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1849,Z1849⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 37 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1039,(R (R (zp true [14,28,37] [] 0 0 (by decide)) u29 29) u93 93),Z1039,Z1039⟩,⟨(R u8 Z2053 8),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2755,(zp false [9,39,57] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨(R u87 Z342 87),(zb 61 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u94 (R u90 Z1338 90) 94),(zp true [19,35,41] [] 0 0 (by decide)),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,5,27] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2890,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z2890,Z2890⟩⟩,⟨⟨Z573,(R (R (zp true [28,55] [16] 1 0 (by decide)) u29 29) u93 93),Z573,Z573⟩,⟨Z1617,(R (R (R (zp true [28,35,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1617,Z1617⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R (R Z3153 u93 93) u126 126),(zp false [20,30,53] [] 0 0 (by decide)),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u22 Z896 22),(R (R (zp true [11,28,37] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1877,(zp true [35,41,47] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk49.2.1.2.1.1,(zp false [5,39,51] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R u22 Z1121 22) u30 30),(zp true [14,35,37] [] 0 0 (by decide)),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u8 Z2069 8),(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2815,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z2815,Z2815⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(zp true [11,55] [32] 0 0 (by decide)),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1371,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1371,Z1371⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u90 Z2987 90),(R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z614,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Z614,Z614⟩,⟨Z1742,(R (R (zp true [28,41,59] [] 0 0 (by decide)) u29 29) u93 93),Z1742,Z1742⟩,⟨Z2482,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z2482,Z2482⟩,⟨Z3244,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u87 Z979 87),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨bk109.1.1.2.2.1,(zp true [37,55,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2648,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 26 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1005,(zp true [11,41,59] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1982,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1982,Z1982⟩,⟨Z2674,(zp false [6,27,53] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨(R Z192 u72 72),(zb 53 1 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1197 87),(zp true [14,59,62] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2155,(zp false [20,30] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2852,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1419,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1419,Z1419⟩,⟨bk45.1.2.1.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3052,(zp false [17,23,57] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(zp true [11,14,26] [] 0 0 (by decide)),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1807,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1807,Z1807⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,18,23] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3319,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 33 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1026,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1026,Z1026⟩,⟨Z2021,(zp false [5,39] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u8 Z251 8),(zb 57 5 (by decide)),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R (R Z1253 u72 72) u86 86) u96 96)⟩,⟨bk43.1.2.1.2.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2878,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z2878,Z2878⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [28,37] [16] 0 0 (by decide)) u29 29) u93 93),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u90 Z1453 90),(R (R (R (zp true [28,31,41] [] 0 0 (by decide)) u29 29) u93 93) u96 96),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3098,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z816 78),(zp true [11,19,59] [] 0 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1858,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z1858,Z1858⟩,⟨bk113.1.2.2.1.1,(zp false [5,23,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 38 3 (by decide)),Z88,Z88⟩,⟨(R u87 Z1084 87),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2057,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z2057,Z2057⟩,⟨(R (R Z2782 u86 86) u126 126),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R Z348 u72 72),(zb 61 4 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u94 (R u90 Z1344 90) 94),(zp true [19,37,55] [] 0 0 (by decide)),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,5,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2942,(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [28,59] [32] 0 1 (by decide)) u29 29) u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (zp true [28,37,55] [] 0 0 (by decide)) u29 29) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,6,20] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u90 Z929 90),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1881,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z1881,Z1881⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z156,(zb 47 3 (by decide)),Z156,Z156⟩,⟨(R u87 Z1178 87),(zp true [14,35,59] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2080,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),Z2080,Z2080⟩,⟨Z2819,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z2819,Z2819⟩⟩,⟨⟨Z406,(R (R (zp true [14,28] [16] 0 0 (by decide)) u29 29) u93 93),Z406,Z406⟩,⟨Z1388,(R (R (zp true [26,28,38] [] 0 0 (by decide)) u29 29) u93 93),Z1388,Z1388⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z2999,(zp false [17,18,20] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z618,(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),Z618,Z618⟩,⟨Z1756,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u29 29) u93 93),Z1756,Z1756⟩,⟨Z2486,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),Z2486,Z2486⟩,⟨Z3258,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Z3258,Z3258⟩⟩,⟨⟨Z989,(zp true [11,35,55] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1939,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z1939,Z1939⟩,⟨Z2652,(zp false [6,17,18] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 31 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1009,(zp true [11,55,59] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1989,(zp false [3,39] [40] 1 0 (by decide)),Z1989,Z1989⟩,⟨Z2678,(zp false [6,39,54] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1201,(zp true [19,26,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2178,(zp false [23,39] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R Z2864 u64 64),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u90 Z499 90),(R (R (zp true [26,28] [16] 0 0 (by decide)) u29 29) u93 93),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1423,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1423,Z1423⟩,⟨bk109.2.1.1.1.1,(zp false [3,23,27] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R Z3073 u64 64),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [11,14,37] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u113 Z2521 113),(zp false [5,20,27] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 35 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1030,(zp true [14,26,35] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z2043,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),Z2043,Z2043⟩,⟨Z2734,(R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z291 78),(zb 59 2 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1278 u26 26),(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2882,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z2882,Z2882⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [28,38] [32] 0 1 (by decide)) u29 29) u93 93),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1464 u96 96),(R (R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u29 29) u93 93) u96 96) u126 126),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,33,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3102,(zp false [20,23,39] [] 0 0 (by decide)),Z3102,Z3102⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1863,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),Z1863,Z1863⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,27,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 41 2 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R u22 Z1099 22),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2061,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z2061,Z2061⟩,⟨(R (R Z2786 u86 86) u126 126),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z359 8),(zb 62 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u94 (R u90 Z1350 90) 94),(zp true [19,38,62] [] 0 0 (by decide)),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,6,23] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2958,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z2958,Z2958⟩⟩,⟨⟨Z596,(R (R (R (zp true [28,61] [32] 0 1 (by decide)) u29 29) u93 93) u126 126),Z596,Z596⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (zp true [28,38,41] [] 0 0 (by decide)) u29 29) u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(zp false [5,6,53] [] 0 0 (by decide)),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(zp false [23,27,33] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1885,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z1885,Z1885⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 48 0 (by decide)),Z161,Z161⟩,⟨(R u87 Z1182 87),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2087,(zp false [17,20] [46] 0 1 (by decide)),Z2087,Z2087⟩,⟨(R u87 Z2823 87),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z459,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z459,Z459⟩,⟨Z1395,(R (R (zp true [26,28,59] [] 0 0 (by decide)) u29 29) u93 93),Z1395,Z1395⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1771,(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1771,Z1771⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3263,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3263,Z3263⟩⟩,⟨⟨Z993,(zp true [11,37,41] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1962,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),Z1962,Z1962⟩,⟨Z2661,(zp false [6,17,39] [] 0 0 (by decide)),Z2661,Z2661⟩,(zb 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 24 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z998,(zp true [11,38,41] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1968,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),Z1968,Z1968⟩,⟨Z2667,(zp false [6,20,39] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨Z181,(zb 51 0 (by decide)),Z181,Z181⟩,⟨(R u87 Z1188 87),(zp true [14,38,62] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2100 u72 72),(zp false [17,51] [46] 0 1 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2833 87),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(zp true [14,38] [16] 1 0 (by decide)),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1408,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1408,Z1408⟩,⟨bk45.1.2.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1778,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1778,Z1778⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R (R Z3312 u96 96) u126 126),(zp false [27,39,57] [] 0 0 (by decide)),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 31 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u29 29) u93 93),Z1018,Z1018⟩,⟨Z1994,(zp false [5,17] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 55 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u22 Z1216 22),(R (R (zp true [19,28,35] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2204,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),Z2204,Z2204⟩,⟨Z2871,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R (zp true [28,31] [16] 0 0 (by decide)) u29 29) u93 93) u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1437 u26 26),(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk109.1.2.1.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3080,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z3080,Z3080⟩⟩,⟨⟨Z773,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z773,Z773⟩,⟨Z1841,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1841,Z1841⟩,⟨bk49.1.2.1.2.1,(zp false [5,23,24] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 37 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1035,(zp true [14,26,62] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z2049,(zp false [6,30] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R u22 Z2752 22),(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z315,(m.conC 0 (by decide)),Z315,Z315⟩,⟨Z1296,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1296,Z1296⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2887,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z2887,Z2887⟩⟩,⟨⟨Z559,(R (R (zp true [28,47] [16] 1 0 (by decide)) u29 29) u93 93),Z559,Z559⟩,⟨Z1591,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u29 29) u93 93),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,39,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨bk45.2.2.2.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1873,(zp true [35,37,59] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,30,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 9 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u22 Z1108 22),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2066,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z2066,Z2066⟩,⟨(R Z2809 u23 23),(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z369 8),(R (R (zp true [11,28] [16] 1 0 (by decide)) u29 29) u93 93),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1361,(zp true [19,55,59] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z2972 u26 26),(R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z611,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z611,Z611⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [28,38,62] [] 0 0 (by decide)) u29 29) u93 93),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2479,(zp false [5,9,23] [] 0 0 (by decide)),Z2479,Z2479⟩,⟨Z3239,(zp false [23,30,51] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨(R u87 Z969 87),(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1890,(zp true [37,47,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2645,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),Z2645,Z2645⟩,(zb 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 24 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1002,(zp true [11,38,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1976,(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),Z1976,Z1976⟩,⟨Z2671,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),Z2671,Z2671⟩⟩,⟨⟨(R Z188 u72 72),(zb 51 4 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1194 87),(zp true [14,55,59] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [18,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2843,(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z486 78),(zp true [14,59] [16] 1 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1412,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1412,Z1412⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(zp true [55,59] [16] 1 0 (by decide)),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1782,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1782,Z1782⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R (R Z3316 u96 96) u126 126),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1022,(zp true [14,19,41] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z2017,(zp false [5,27] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 57 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u8 Z1220 8),(R (R (zp true [19,28,47] [] 0 0 (by decide)) u29 29) u93 93),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨bk43.2.1.1.1.1,(zp false [27,51] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2875,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z2875,Z2875⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [28,35] [16] 0 0 (by decide)) u29 29) u93 93),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1447,(R (R (R (zp true [28,31,35] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1447,Z1447⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3091,(zp false [18,23,53] [] 0 0 (by decide)),Z3091,Z3091⟩⟩,⟨⟨(R u78 Z804 78),(zp true [11,19,35] [] 0 0 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1850,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1850,Z1850⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,23,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 3 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1040,(R (R (zp true [14,28,38] [] 0 0 (by decide)) u29 29) u93 93),Z1040,Z1040⟩,⟨Z2054,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z2054,Z2054⟩,⟨Z2763,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z343 87),(m.conC 7 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u94 (R u90 Z1339 90) 94),(zp true [19,35,59] [] 0 0 (by decide)),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z579,(R (R (zp true [28,55] [32] 0 0 (by decide)) u29 29) u93 93),Z579,Z579⟩,⟨(R u87 Z1618 87),(R (R (zp true [28,35,62] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R Z3179 u64 64),(zp false [20,33,39] [] 0 0 (by decide)),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [11,28,38] [] 0 0 (by decide)) u29 29) u93 93),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1878,(zp true [35,41,55] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,39,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 47 0 (by decide)),Z139,Z139⟩,⟨(R u87 Z1175 87),(zp true [14,35,38] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2076,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z2076,Z2076⟩,⟨Z2816,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),Z2816,Z2816⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(zp true [11,59] [32] 0 0 (by decide)),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1383,(R (R (R (zp true [26,28,31] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1383,Z1383⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u90 Z2988 90),(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z615,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z615,Z615⟩,⟨Z1749,(R (R (R (zp true [28,41,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1749,Z1749⟩,⟨Z2483,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2483,Z2483⟩,⟨Z3246,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z980 87),(zp true [11,35,37] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨bk109.1.1.2.1.2,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2649,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z2649,Z2649⟩,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 27 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1006,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1006,Z1006⟩,⟨Z1984,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1984,Z1984⟩,⟨Z2675,(zp false [6,33,39] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨(R Z193 u72 72),(zb 54 0 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1198 87),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2175,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2175,Z2175⟩,⟨Z2853,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z496 78),(zp true [14,62] [16] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1420,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1420,Z1420⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3056,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z3056,Z3056⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R (R (zp true [11,14,28] [] 0 0 (by decide)) u29 29) u93 93),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,18,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3320,(zp false [33,39,57] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 34 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1027,(zp true [14,19,62] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z2022,(zp false [5,51] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z260 8),(m.conC 2 (by decide)),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1254,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u29 29) u93 93),Z1254,Z1254⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2879,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),Z2879,Z2879⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [28,37] [16] 1 0 (by decide)) u29 29) u93 93),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 Z1454 90),(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u29 29) u93 93) u96 96),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3099,(zp false [18,51,53] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1859,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u126 126),Z1859,Z1859⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u29 29) u93 93),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u8 Z2058 8),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2783 u86 86),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u8 Z354 8),(zb 61 5 (by decide)),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2946,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R (zp true [28,61] [16] 0 0 (by decide)) u29 29) u93 93) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (zp true [28,37,59] [] 0 0 (by decide)) u29 29) u93 93),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2435,(zp false [5,6,23] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨(R (R Z3184 u30 30) u64 64),(zp false [20,53,57] [] 0 0 (by decide)),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z932 u86 86),(R (R (zp true [11,28,59] [] 0 0 (by decide)) u29 29) u93 93),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1882,(zp true [35,55,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 47 4 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1179 87),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2081,(R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64),Z2081,Z2081⟩,⟨(R u87 Z2820 87),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [14,28] [16] 1 0 (by decide)) u29 29) u93 93),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1391,(R (R (zp true [26,28,41] [] 0 0 (by decide)) u29 29) u93 93),Z1391,Z1391⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk43.2.2.2.2.1.1,(zp false [17,18,23] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1768,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1768,Z1768⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3260,(zp false [23,51,53] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨Z990,(zp true [11,35,59] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1943,(zp true [38,41,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2653,(zp false [6,17,20] [] 0 0 (by decide)),Z2653,Z2653⟩,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 31 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1014,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1014,Z1014⟩,⟨Z1990,(zp false [3,39] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2679,(zp false [6,39,57] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 54 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u22 Z1212 22),(zp true [19,26,55] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2195,(zp false [23,39] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨(R Z2865 u64 64),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 Z501 90),(R (R (zp true [26,28] [16] 1 0 (by decide)) u29 29) u93 93),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1430,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1430,Z1430⟩,⟨bk109.1.2.2.1.2,(zp false [3,23,30] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3074 u64 64),(zp false [17,30,39] [] 0 0 (by decide)),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [11,14,38] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2522,(zp false [5,20,30] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3325,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 35 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1031,(zp true [14,26,41] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z2044,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2044,Z2044⟩,⟨Z2737,(zp false [9,17,33] [] 0 0 (by decide)),Z2737,Z2737⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(m.conC 8 (by decide)),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2883,(R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64),Z2883,Z2883⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [28,41] [16] 0 0 (by decide)) u29 29) u93 93),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1572,(R (R (R (zp true [28,31,62] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3103,(zp false [20,23,51] [] 0 0 (by decide)),Z3103,Z3103⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,26,35] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1866,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z1866,Z1866⟩,⟨bk113.1.2.2.2.1,(zp false [5,27,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 41 3 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u22 Z1101 22),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u8 Z2062 8),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2787,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z360 8),(zb 62 2 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u94 (R u90 Z1351 90) 94),(zp true [19,41,55] [] 0 0 (by decide)),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2960,(R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64),Z2960,Z2960⟩⟩,⟨⟨Z597,(R (R (zp true [28,62] [16] 0 0 (by decide)) u29 29) u93 93),Z597,Z597⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (zp true [28,38,47] [] 0 0 (by decide)) u29 29) u93 93),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(zp false [5,6,54] [] 0 0 (by decide)),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(zp false [23,27,39] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1886,(zp true [35,59,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 48 1 (by decide)),Z165,Z165⟩,⟨(R u87 Z1183 87),(zp true [14,37,62] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2089,(zp false [17,23] [40] 1 0 (by decide)),Z2089,Z2089⟩,⟨Z2827,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2827,Z2827⟩⟩,⟨⟨Z463,(zp true [14,35] [16] 0 0 (by decide)),Z463,Z463⟩,⟨Z1397,(R (R (R (zp true [26,28,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1397,Z1397⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk43.2.2.2.1.1,(zp false [17,20,24] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [35,55] [16] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1772,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u29 29) u93 93),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3295,(zp false [24,51,53] [] 0 0 (by decide)),Z3295,Z3295⟩⟩,⟨⟨Z994,(zp true [11,37,55] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1964,(zp true [38,59,62] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2662,(zp false [6,17,51] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 24 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z999,(zp true [11,38,55] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1969,(zp true [41,59,62] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2668,(zp false [6,20,51] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z182,(zb 51 1 (by decide)),Z182,Z182⟩,⟨(R u87 Z1190 87),(zp true [14,41,59] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2101 u72 72),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2834,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2834,Z2834⟩⟩,⟨⟨(R Z483 u26 26),(zp true [14,38] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1409,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1409,Z1409⟩,⟨bk45.2.1.1.1.1,(zp false [3,17,23] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [17,20,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(zp true [41,59] [32] 0 1 (by decide)),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1779,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1779,Z1779⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,17,27] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R (R Z3313 u96 96) u126 126),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨Z35,(m.conC 11 (by decide)),Z35,Z35⟩,⟨Z1019,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1019,Z1019⟩,⟨Z1995,(zp false [5,20] [46] 0 1 (by decide)),Z1995,Z1995⟩,⟨bk49.2.2.1.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 9 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R (zp true [19,28,37] [] 0 0 (by decide)) u29 29) u93 93),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2205,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z2205,Z2205⟩,⟨Z2872,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z2872,Z2872⟩⟩,⟨⟨Z512,(R (R (R (zp true [28,31] [16] 1 0 (by decide)) u29 29) u93 93) u96 96),Z512,Z512⟩,⟨(R u90 Z1441 90),(zp true [26,55,62] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3085,(zp false [17,53,57] [] 0 0 (by decide)),Z3085,Z3085⟩⟩,⟨⟨Z774,(zp true [11,14,62] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1843,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1843,Z1843⟩,⟨bk49.1.2.2.2.1,(zp false [5,23,27] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 37 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1036,(R (R (R (zp true [14,28,31] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1036,Z1036⟩,⟨Z2050,(zp false [6,53] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R u22 Z2753 22),(zp false [9,27,53] [] 0 0 (by decide)),(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨Z318,(m.conC 1 (by decide)),Z318,Z318⟩,⟨(R Z1306 u93 93),(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2888,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z2888,Z2888⟩⟩,⟨⟨Z565,(R (R (zp true [28,47] [32] 0 1 (by decide)) u29 29) u93 93),Z565,Z565⟩,⟨(R u87 Z1615 87),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,27,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z883,(R (R (R (zp true [11,28,31] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z883,Z883⟩,⟨Z1875,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1875,Z1875⟩,⟨Z2575,(zp false [5,33,39] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u22 Z1111 22),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u8 Z2067 8),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2810 u23 23),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z372 8),(R (R (zp true [11,28] [32] 0 1 (by decide)) u29 29) u93 93),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1362,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),Z1362,Z1362⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,9,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u90 Z2976 90),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z612,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),Z612,Z612⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [28,41,47] [] 0 0 (by decide)) u29 29) u93 93),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2480,(zp false [5,9,33] [] 0 0 (by decide)),Z2480,Z2480⟩,⟨Z3241,(zp false [23,30,53] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨Z970,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z970,Z970⟩,⟨bk45.1.1.2.2.1,(zp true [37,55,59] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2646,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z2646,Z2646⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 26 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1003,(zp true [11,41,47] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1979,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z1979,Z1979⟩,⟨Z2672,(zp false [6,27,39] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨(R Z189 u72 72),(zb 51 5 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1195 87),(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2844,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u90 Z488 90),(zp true [14,59] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1413,(zp true [26,35,55] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(zp true [55,59] [32] 0 1 (by decide)),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1784,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1784,Z1784⟩,⟨bk113.1.1.2.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3317,(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1024,(zp true [14,19,55] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z2018,(zp false [5,30] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨bk113.2.2.1.1.1,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z244,(zb 57 3 (by decide)),Z244,Z244⟩,⟨(R u8 Z1221 8),(R (R (zp true [19,28,55] [] 0 0 (by decide)) u29 29) u93 93),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨bk43.1.2.2.2.1.1,(zp false [27,53] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2876,(R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [28,35] [16] 1 0 (by decide)) u29 29) u93 93),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1448,(R (R (R (zp true [28,31,37] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1448,Z1448⟩,⟨bk45.2.2.1.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3093,(zp false [18,27,53] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z807 78),(zp true [11,19,37] [] 0 0 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1853,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1853,Z1853⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1041,(R (R (zp true [14,28,41] [] 0 0 (by decide)) u29 29) u93 93),Z1041,Z1041⟩,⟨Z2055,(zp false [9,39] [40] 1 0 (by decide)),Z2055,Z2055⟩,⟨Z2772,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z345 87),(zb 61 2 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,5,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [28,55] [32] 0 1 (by decide)) u29 29) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R (zp true [28,37,41] [] 0 0 (by decide)) u29 29) u93 93),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,6,17] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(zp false [20,39,51] [] 0 0 (by decide)),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u90 Z923 90),(R (R (zp true [11,28,41] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1879,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1879,Z1879⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,39,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 47 1 (by decide)),Z141,Z141⟩,⟨(R u87 Z1176 87),(zp true [14,35,41] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2077,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z2077,Z2077⟩,⟨(R u87 Z2817 87),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (zp true [11,61] [32] 0 0 (by decide)) u126 126),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1384,(R (R (zp true [26,28,35] [] 0 0 (by decide)) u29 29) u93 93),Z1384,Z1384⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u90 Z2992 90),(R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z616,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Z616,Z616⟩,⟨Z1754,(R (R (zp true [28,41,62] [] 0 0 (by decide)) u29 29) u93 93),Z1754,Z1754⟩,⟨Z2484,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2484,Z2484⟩,⟨Z3250,(zp false [23,39,53] [] 0 0 (by decide)),Z3250,Z3250⟩⟩,⟨⟨(R u87 Z981 87),(zp true [11,35,38] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨bk109.1.1.2.2.2.2,(zp true [37,59,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2650,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z2650,Z2650⟩,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 27 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1007,(zp true [11,41,62] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1985,(zp false [3,23] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨Z2676,(zp false [6,39,51] [] 0 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨Z194,(zb 54 1 (by decide)),Z194,Z194⟩,⟨(R u87 Z1199 87),(R (R (zp true [19,26,28] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2176,(zp false [23,27] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2856,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [14,62] [16] 1 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1421,(zp true [26,38,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3061,(zp false [17,24,53] [] 0 0 (by decide)),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z719 78),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3322,(zp false [39,51,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 34 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1028,(R (R (zp true [14,26,28] [] 0 0 (by decide)) u29 29) u93 93),Z1028,Z1028⟩,⟨Z2025,(zp false [5,53] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(zb 59 0 (by decide)),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R (R Z1275 u26 26) u29 29),(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨bk43.2.1.1.2.1.2,(zp false [33,57] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2880,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Z2880,Z2880⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [28,37] [32] 0 1 (by decide)) u29 29) u93 93),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1455 90),(R (R (R (zp true [28,31,55] [] 0 0 (by decide)) u29 29) u93 93) u96 96),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3100,(zp false [20,23,27] [] 0 0 (by decide)),Z3100,Z3100⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,19,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1861,(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),Z1861,Z1861⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,24,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u22 Z1096 22),(R (R (R (zp true [14,28,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u8 Z2059 8),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R (R Z2784 u86 86) u126 126),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z356 8),(zb 62 0 (by decide)),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u94 (R u90 Z1346 90) 94),(zp true [19,38,59] [] 0 0 (by decide)),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u107 Z2241 107),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2949,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R (zp true [28,61] [16] 1 0 (by decide)) u29 29) u93 93) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),(zp false [5,6,39] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z936,(R (R (R (zp true [11,28,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z936,Z936⟩,⟨Z1883,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z1883,Z1883⟩,⟨bk113.2.1.2.1.2.1,(zp false [6,9,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(m.conC 10 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1180 87),(zp true [14,35,62] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2083,(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),Z2083,Z2083⟩,⟨Z2821,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z2821,Z2821⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [14,28] [32] 0 1 (by decide)) u29 29) u93 93),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1393,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u29 29) u93 93),Z1393,Z1393⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,18,39] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1769,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u29 29) u93 93),Z1769,Z1769⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3261,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z991,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z991,Z991⟩,⟨Z1955,(zp true [38,47,55] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2654,(zp false [6,17,23] [] 0 0 (by decide)),Z2654,Z2654⟩,(zb 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1015,(zp true [11,55,62] [] 0 0 (by decide)),Z1015,Z1015⟩,⟨Z1991,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1991,Z1991⟩,⟨Z2680,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),Z2680,Z2680⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 55 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u22 (R u8 Z1213 8) 22),(zp true [19,26,59] [] 0 0 (by decide)),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2201,(zp false [23,51] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R Z2866 u64 64),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (zp true [26,28] [32] 0 0 (by decide)) u29 29) u93 93),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1431,(zp true [26,47,55] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk109.2.1.1.1.2,(zp false [3,23,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R Z3075 u64 64),(zp false [17,30,53] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [11,14,41] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1833,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1833,Z1833⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,20,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3326,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 35 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1032,(zp true [14,26,55] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z2046,(zp false [6,17] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2748,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2748,Z2748⟩⟩,⟨⟨Z300,(zb 59 3 (by decide)),Z300,Z300⟩,⟨(R u90 Z1283 90),(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2884,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z2884,Z2884⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [28,41] [16] 1 0 (by decide)) u29 29) u93 93),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1578,(R (R (zp true [28,35,37] [] 0 0 (by decide)) u29 29) u93 93),Z1578,Z1578⟩,⟨bk109.2.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3104,(zp false [20,23,53] [] 0 0 (by decide)),Z3104,Z3104⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,26,37] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1867,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z1867,Z1867⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,27,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u22 Z1102 22),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2063,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z2063,Z2063⟩,⟨Z2795,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z363 8),(zb 62 3 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u94 (R u90 Z1352 90) 94),(zp true [19,41,59] [] 0 0 (by decide)),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,6,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z2968 u26 26),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z599,(R (R (zp true [28,62] [16] 1 0 (by decide)) u29 29) u93 93),Z599,Z599⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [28,38,55] [] 0 0 (by decide)) u29 29) u93 93),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),(zp false [23,27,53] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z960,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z960,Z960⟩,⟨Z1887,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1887,Z1887⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 48 2 (by decide)),Z175,Z175⟩,⟨(R u87 Z1184 87),(zp true [14,38,41] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2092,(zp false [17,23] [46] 0 1 (by decide)),Z2092,Z2092⟩,⟨(R u87 Z2828 87),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z474,(zp true [14,35] [16] 1 0 (by decide)),Z474,Z474⟩,⟨Z1403,(R (R (zp true [26,28,62] [] 0 0 (by decide)) u29 29) u93 93),Z1403,Z1403⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk43.2.2.2.2.2.2,(zp false [17,20,27] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1774,(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1774,Z1774⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3296,(zp false [27,30,39] [] 0 0 (by decide)),Z3296,Z3296⟩⟩,⟨⟨Z995,(zp true [11,37,59] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1965,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z1965,Z1965⟩,⟨Z2663,(zp false [6,17,53] [] 0 0 (by decide)),Z2663,Z2663⟩,(zb 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 24 3 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1000,(zp true [11,38,59] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1970,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1970,Z1970⟩,⟨Z2669,(zp false [6,23,39] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z183,(zb 51 2 (by decide)),Z183,Z183⟩,⟨(R u87 Z1191 87),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [18,23] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2840,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [14,55] [16] 1 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1410,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1410,Z1410⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(zp true [47,62] [16] 1 0 (by decide)),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1780,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1780,Z1780⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,17,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R (R Z3314 u96 96) u126 126),(zp false [27,51,53] [] 0 0 (by decide)),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1020,(zp true [14,19,35] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1996,(zp false [5,23] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨bk113.2.2.1.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 55 4 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u8 Z1218 8),(R (R (zp true [19,28,38] [] 0 0 (by decide)) u29 29) u93 93),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2206,(zp false [27,30] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z2873,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z2873,Z2873⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (R (zp true [28,31] [32] 0 0 (by decide)) u29 29) u93 93) u96 96),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u90 Z1442 90),(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk109.2.1.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3087,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z3087,Z3087⟩⟩,⟨⟨Z775,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u29 29) u93 93),Z775,Z775⟩,⟨Z1847,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),Z1847,Z1847⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,23,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 37 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1037,(R (R (zp true [14,28,35] [] 0 0 (by decide)) u29 29) u93 93),Z1037,Z1037⟩,⟨Z2052,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),Z2052,Z2052⟩,⟨(R u22 Z2754 22),(zp false [9,39,53] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u87 Z340 87),(zb 61 0 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u94 (R u90 Z1334 90) 94),(zp true [19,35,37] [] 0 0 (by decide)),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨bk107.1.2.2.1.1,(zp false [3,5,23] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2889,(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),Z2889,Z2889⟩⟩,⟨⟨Z568,(R (R (zp true [28,55] [16] 0 0 (by decide)) u29 29) u93 93),Z568,Z568⟩,⟨(R u87 Z1616 87),(R (R (zp true [28,35,59] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,51,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u22 Z895 22),(R (R (zp true [11,28,35] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1876,(zp true [35,38,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1114 22),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u8 Z2068 8),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2813 u23 23),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1365,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),Z1365,Z1365⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u90 Z2982 90),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z613,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z613,Z613⟩,⟨Z1731,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u29 29) u93 93),Z1731,Z1731⟩,⟨Z2481,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2481,Z2481⟩,⟨Z3242,(zp false [23,30,54] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨Z971,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z971,Z971⟩,⟨bk109.1.1.2.1.1,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2647,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z2647,Z2647⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 26 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1004,(zp true [11,41,55] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1981,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z1981,Z1981⟩,⟨Z2673,(zp false [6,27,51] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨(R Z190 u72 72),(zb 53 0 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1196 87),(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2847,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1418,(zp true [26,35,59] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3047,(zp false [17,23,53] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3318,(zp false [30,33,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 33 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1025,(zp true [14,19,59] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z2020,(zp false [5,30] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z247,(zb 57 4 (by decide)),Z247,Z247⟩,⟨(R u87 Z1234 87),(R (R (zp true [19,28,59] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨bk43.2.1.1.1.2.1,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨Z2877,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z2877,Z2877⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [28,35] [32] 0 1 (by decide)) u29 29) u93 93),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1449,(R (R (R (zp true [28,31,38] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1449,Z1449⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,27,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3096,(zp false [18,39,51] [] 0 0 (by decide)),Z3096,Z3096⟩⟩,⟨⟨Z810,(zp true [11,19,41] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1856,(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),Z1856,Z1856⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,23,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 38 2 (by decide)),Z87,Z87⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u29 29) u93 93),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u8 Z2056 8),(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2781 u126 126),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z346 87),(zb 61 3 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1342 90),(zp true [19,35,62] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [28,59] [16] 1 0 (by decide)) u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1630,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u29 29) u93 93),Z1630,Z1630⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,6,18] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(zp false [20,39,53] [] 0 0 (by decide)),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u90 Z924 90),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1880,(zp true [35,41,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨(R u8 Z146 8),(zb 47 2 (by decide)),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1177 87),(zp true [14,35,55] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2078,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z2078,Z2078⟩,⟨Z2818,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z2818,Z2818⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(zp true [11,62] [16] 1 0 (by decide)),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1385,(R (R (zp true [26,28,37] [] 0 0 (by decide)) u29 29) u93 93),Z1385,Z1385⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z2993 u126 126),(R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z617,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z617,Z617⟩,⟨Z1755,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u29 29) u93 93),Z1755,Z1755⟩,⟨Z2485,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z2485,Z2485⟩,⟨Z3252,(zp false [23,39,57] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z986,(zp true [11,35,41] [] 0 0 (by decide)),Z986,Z986⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2651,(R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2651,Z2651⟩,(zb 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1008,(zp true [11,47,59] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1988,(zp false [3,30] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨Z2677,(zp false [6,39,53] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 54 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u87 Z1200 87),(zp true [19,26,35] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2177,(zp false [23,30] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R Z2862 u64 64),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [19,28] [32] 0 1 (by decide)) u29 29) u93 93),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1422,(zp true [26,38,55] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3067,(zp false [17,27,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z724,(zp true [11,14,35] [] 0 0 (by decide)),Z724,Z724⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3323,(zp false [39,51,57] [] 0 0 (by decide)),Z3323,Z3323⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 35 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1029,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1029,Z1029⟩,⟨Z2032,(zp false [5,54] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z282 78),(zb 59 1 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1276 u26 26) u29 29),(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u43 Z2225 43),(zp false [53,57] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2881,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z2881,Z2881⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [28,38] [16] 1 0 (by decide)) u29 29) u93 93),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1459,(R (R (R (zp true [28,31,59] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1459,Z1459⟩,⟨bk109.2.2.1.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3101,(zp false [20,23,30] [] 0 0 (by decide)),Z3101,Z3101⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,26,28] [] 0 0 (by decide)) u29 29) u93 93),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1862,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z1862,Z1862⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,27,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 7 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1098 22),(R (R (zp true [14,28,62] [] 0 0 (by decide)) u29 29) u93 93),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2060,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2060,Z2060⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z357 8),(m.conC 6 (by decide)),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1348 90),(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2242,(zp false [3,6,17] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z2952,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z2952,Z2952⟩⟩,⟨⟨Z592,(R (R (R (zp true [28,61] [32] 0 0 (by decide)) u29 29) u93 93) u126 126),Z592,Z592⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (zp true [28,37,62] [] 0 0 (by decide)) u29 29) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),(zp false [5,6,51] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3232 u64 64),(zp false [23,24,53] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),(R (R (zp true [11,28,62] [] 0 0 (by decide)) u29 29) u93 93),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1884,(zp true [35,55,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 47 5 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1181 87),(zp true [14,37,59] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2086,(zp false [17,18] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨(R u87 Z2822 87),(R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z455,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),Z455,Z455⟩,⟨Z1394,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u29 29) u93 93),Z1394,Z1394⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨bk43.2.2.2.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1770,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u29 29) u93 93),Z1770,Z1770⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3262,(zp false [23,53,57] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨Z992,(zp true [11,35,62] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1956,(zp true [38,47,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2659,(zp false [6,17,30] [] 0 0 (by decide)),Z2659,Z2659⟩,(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1016,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z1016,Z1016⟩,⟨Z1992,(zp false [5,6] [46] 0 1 (by decide)),Z1992,Z1992⟩,⟨Z2681,(zp false [6,51,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 55 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u22 Z1214 22),(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2202,(zp false [23,53] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z2868,(R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [26,28] [32] 0 1 (by decide)) u29 29) u93 93),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1432,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1432,Z1432⟩,⟨bk109.1.2.2.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3077 u64 64),(zp false [17,39,51] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [11,14,55] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1837,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z1837,Z1837⟩,⟨bk49.1.2.2.1.1,(zp false [5,20,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 35 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1033,(zp true [14,26,59] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z2047,(zp false [6,20] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨(R u22 Z2749 22),(zp false [9,23,39] [] 0 0 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u8 Z302 8),(zb 59 4 (by decide)),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1284 90),(R (zp true [19,31,55] [] 0 0 (by decide)) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.2.1.1.1.1,(zp false [3,5,6] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2885,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),Z2885,Z2885⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [28,41] [32] 0 1 (by decide)) u29 29) u93 93),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1579,(R (R (zp true [28,35,38] [] 0 0 (by decide)) u29 29) u93 93),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,39,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3105,(zp false [20,23,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,26,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1869,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z1869,Z1869⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,27,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u22 Z1105 22),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u8 Z2064 8),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2801,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z365 8),(zb 62 4 (by decide)),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1357 90),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨bk43.2.1.2.1.1,(zp false [3,6,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z2970 u26 26),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z605,(R (R (zp true [28,62] [32] 0 1 (by decide)) u29 29) u93 93),Z605,Z605⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [28,38,59] [] 0 0 (by decide)) u29 29) u93 93),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2477,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2477,Z2477⟩,⟨Z3237,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z962 u23 23),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1888,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),Z1888,Z1888⟩,⟨Z2626,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 48 3 (by decide)),Z176,Z176⟩,⟨(R u87 Z1185 87),(zp true [14,38,59] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2097 u72 72),(zp false [17,27] [46] 0 1 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2830,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [14,35] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1404,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1404,Z1404⟩,⟨bk107.2.2.1.1.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [37,55] [16] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1775,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u29 29) u93 93),Z1775,Z1775⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3298,(zp false [27,39,51] [] 0 0 (by decide)),Z3298,Z3298⟩⟩,⟨⟨Z996,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z996,Z996⟩,⟨Z1966,(zp true [41,47,59] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨Z2664,(zp false [6,18,39] [] 0 0 (by decide)),Z2664,Z2664⟩,(zb 21 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
