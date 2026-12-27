import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s34342 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528306077753) (lf 801717703512834060) (lf 57349)) (node (lf 106113677910161) (lf 734173610880778264) (lf 882806686598266936) (lf 106113677910161)) (node (lf 1531963) (lf 1080973871932833816) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 7822338327135587500096) (lf 1630359) (lf 1630359))) (node (node (lf 40133852209157) (lf 3227913) (lf 6789194534027151147028) (lf 40133852209157)) (node (lf 1044936280432230536) (lf 131954483085370) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 17114325175) (lf 900806795214782494) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 1144046260975550548) (lf 1990891) (lf 1990891))) (node (node (lf 13892837519) (lf 3424567) (lf 134151156957244) (lf 13892837519)) (node (lf 12819243151) (lf 684626316519211024) (lf 12819243151) (lf 12819243151)) (node (lf 57729796874309) (lf 9150539918246993887276) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052579048063176) (lf 7674476113383164837896) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3691241495) (lf 3178857) (lf 6567833617236861780010) (lf 3691241495)) (node (lf 33538661834789) (lf 9150512881256066826256) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405666967751) (lf 7600923349557583544374) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191877809) (lf 8707800026287440527368) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1597575) (lf 8523849851) (lf 8707800028486463782924) (lf 1597575)) (node (lf 1466531) (lf 837759151492251678) (lf 936856480001851452) (lf 1466531)) (node (lf 855786745484361882) (lf 131951596896280) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777817) (lf 1144046259633373248) (lf 1777817) (lf 1777817))) (node (node (lf 1138699) (lf 3375385) (lf 1044916484390223892) (lf 1138699)) (node (lf 8633913990596238000266) (lf 131954280783936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 106115691389105) (lf 1144046257351671838) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778560549) (lf 950356287794053132) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605734408) (lf 3440961) (lf 8560054952304818077732) (lf 10035389090457605734408)) (node (lf 1071961176731369614) (lf 9150359758868735950864) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 128106595131529) (lf 100063880069172) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1098966279136378888) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252196339615170568) (lf 3195253) (lf 1044928579018129450) (lf 84628054252196339615170568)) (node (lf 93091568025198314593337380) (lf 7084261376612771282968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448525) (lf 9371873831031705026614) (lf 14027448525) (lf 14027448525)) (node (lf 16443662515) (lf 9002677717688710758412) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630683653) (lf 114852565098911132447113276) (lf 792711603769704462) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 107213926858796) (lf 8707800059272789360708) (lf 10847144912192639614982)) (node (lf 95509714830349899919687724) (lf 864777994169122846) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1663131) (lf 1117024662405972040) (lf 1663131) (lf 1663131))) (node (node (lf 24740152582155) (lf 3309861) (lf 936839992696242214) (lf 24740152582155)) (node (lf 59927477755949) (lf 1117004870861127756) (lf 59927477755949) (lf 59927477755949)) (node (lf 55530505183301) (lf 9150404810258172526636) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927719) (lf 950373881590972452) (lf 7449927719) (lf 7449927719))) (node (node (lf 7674638247921714299016) (lf 3391821) (lf 7010591500505180471332) (lf 7674638247921714299016)) (node (lf 16174686353) (lf 7527091316375616405520) (lf 16174686353) (lf 16174686353)) (node (lf 13893197963) (lf 954873077803057204) (lf 13893197963) (lf 13893197963)) (node (lf 1080994218402152652) (lf 6789167505832317108232) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1269899) (lf 3383707) (lf 8707691961886615994416) (lf 1269899)) (node (lf 135802102669491) (lf 837753097467363352) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 864793391358541882) (lf 1728707) (lf 1728707)) (node (lf 136905641205973) (lf 7231862344203410636812) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4765048839) (lf 8389599297) (lf 1062937482922655764) (lf 4765048839)) (node (lf 15637880999) (lf 16107724852) (lf 15637880999) (lf 15637880999)) (node (lf 106115691405495) (lf 7084387480700872769566) (lf 106115691405495) (lf 106115691405495)) (node (lf 876645) (lf 131955086557260) (lf 876645) (lf 876645))) (node (node (lf 1171471) (lf 3506477) (lf 1062946279820984368) (lf 1171471)) (node (lf 130304007577765) (lf 16107724924) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630279) (lf 9150449846254446313516) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311496) (lf 96762593771568) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 46730922074117) (lf 3408215) (lf 8781713118765142343716) (lf 46730922074117)) (node (lf 92487031319406406334308386) (lf 1080969473349386256) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912724033677) (lf 1144030862041055284) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 7674647250169005228040) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302559) (lf 918841536031588368) (lf 8781695110963702595632) (lf 1302559)) (node (lf 66524816023607) (lf 7527109335172172431384) (lf 66524816023607) (lf 66524816023607)) (node (lf 778329) (lf 954865383906115642) (lf 778329) (lf 778329)) (node (lf 17114800375) (lf 7231889365801174908940) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 155655) (lf 136905775554745) (lf 8707691942095406694412) (lf 155655)) (node (lf 12953329809) (lf 864780748853870616) (lf 1071957873766400056) (lf 12953329809)) (node (lf 34638576115755) (lf 1080976070956122136) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 9371864829330008408128) (lf 5973385289) (lf 5973385289))) (node (node (lf 9740205138888510980100) (lf 3195149) (lf 6789203541226405904404) (lf 9740205138888510980100)) (node (lf 10994520700901422022666) (lf 1144021520219095098) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1581121) (lf 9150503881753393463326) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 136355548987512) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854093) (lf 3359035) (lf 1062977066146562152) (lf 26939175854093)) (node (lf 11476983951) (lf 7084261372214724771856) (lf 11476983951) (lf 11476983951)) (node (lf 57729796874249) (lf 131952939073580) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 7674485120582419595272) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546515) (lf 3342697) (lf 8707655929791062081578) (lf 10671546515)) (node (lf 64324987412517) (lf 9150539902853831098384) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405532684431) (lf 9371810780636921724982) (lf 131405532684431) (lf 131405532684431)) (node (lf 132506789224625) (lf 8781695088973470040072) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1335443) (lf 17114816747) (lf 666610814203101198) (lf 1335443)) (node (lf 10773348923200854310916) (lf 900809546275553310) (lf 1098986069003108412) (lf 10773348923200854310916)) (node (lf 1126002723126591642) (lf 1143997876692549656) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778333) (lf 7822338331533634011208) (lf 778333) (lf 778333))) (node (node (lf 5033287691) (lf 3490073) (lf 9003074038853966594068) (lf 5033287691)) (node (lf 26941055131661) (lf 1144019869408149568) (lf 26941055131661) (lf 26941055131661)) (node (lf 106115624272048) (lf 819749693805723692) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638241445) (lf 936826793389326350) (lf 15638241445) (lf 15638241445))) (node (node (lf 88520417992841) (lf 3195205) (lf 7010555471708161441828) (lf 88520417992841)) (node (lf 35737416605713) (lf 837748699420852240) (lf 35737416605713) (lf 35737416605713)) (node (lf 7969930299079227113608) (lf 927843783054671924) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792233005) (lf 738665109706276872) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101715631349909) (lf 3375481) (lf 8560145027595900534826) (lf 101715631349909)) (node (lf 1499191) (lf 9371657641756916432920) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 9371900852629469298742) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 792721504743063564) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11074084997) (lf 115457101795695841518534718) (lf 882783596854083598) (lf 11074084997)) (node (lf 12282290311) (lf 878304193461829676) (lf 12282290311) (lf 12282290311)) (node (lf 1564735) (lf 954849988058710046) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 9372062992111659581512) (lf 8389369941) (lf 8389369941))) (node (node (lf 81000834017446539126980612) (lf 3227943) (lf 828755800662409258) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 131955221356622) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115941660810297348) (lf 7379535393577343860780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 950373881725190182) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 3359055) (lf 855774093315112996) (lf 1543675923)) (node (lf 12953460881) (lf 819734305340571664) (lf 12953460881) (lf 12953460881)) (node (lf 44535388872717) (lf 1144024264971190324) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 8560054936911655288840) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12550660251) (lf 711647910458277904) (lf 882802288551755824) (lf 12550660251)) (node (lf 105015642841255) (lf 131951596306456) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 9150485882748046737466) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498644) (lf 8781388846397831544844) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 6789140490831622602772) (lf 13355786375)) (node (lf 15637815461) (lf 837769597188259894) (lf 15637815461) (lf 15637815461)) (node (lf 12953575607) (lf 9150422816960100646942) (lf 12953575607) (lf 12953575607)) (node (lf 942187) (lf 1144026463994871884) (lf 942187) (lf 942187))) (node (node (lf 43432789794827) (lf 3309873) (lf 1062947379332612146) (lf 43432789794827)) (node (lf 1062946280693907620) (lf 136352529088632) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15503794375) (lf 9150485875051465343020) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 950363987328352312) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980840614172431630340) (lf 3539287) (lf 792724797909237798) (lf 83418980840614172431630340)) (node (lf 102816619585683) (lf 7527172381168909221904) (lf 102816619585683) (lf 102816619585683)) (node (lf 936861435992506508) (lf 136347764326452) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773485263) (lf 8707691939896383438856) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10551960982613777367054) (lf 131951059558416) (lf 9002839868166017318962) (lf 10551960982613777367054)) (node (lf 66524279119897) (lf 9150422813661565763608) (lf 66524279119897) (lf 66524279119897)) (node (lf 679959) (lf 1144046259230720058) (lf 679959) (lf 679959)) (node (lf 16577880247) (lf 8781415867995595816972) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1106053) (lf 136904835801273) (lf 936825693676208140) (lf 1106053)) (node (lf 12953329809) (lf 1116976278524944408) (lf 8707800052675719594040) (lf 12953329809)) (node (lf 94905178124558541550600218) (lf 1080977170467766296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 927847084676726848) (lf 5973286937) (lf 5973286937))) (node (node (lf 9731907719) (lf 3293455) (lf 8707664924895688933396) (lf 9731907719)) (node (lf 10994736881380117200906) (lf 900827140743299136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 35738356228145) (lf 927828392979054622) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 950352988990685192) (lf 7315726437) (lf 7315726437))) (node (node (lf 44533509398543) (lf 3178813) (lf 6272640672762163413028) (lf 44533509398543)) (node (lf 16040419471) (lf 9150296708473952649232) (lf 16040419471) (lf 16040419471)) (node (lf 99135754527527676485861384) (lf 1144008871808827436) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 7674512142180183867400) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282159239) (lf 3342701) (lf 8707664936990316838954) (lf 12282159239)) (node (lf 64325524332597) (lf 131951060025360) (lf 64325524332597) (lf 64325524332597)) (node (lf 1071971074416623758) (lf 9371846809433940754486) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1085498367650955440) (lf 8707502790911056789516) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 872488965) (lf 1144052310303654074) (lf 1062937482520002574) (lf 872488965)) (node (lf 15369347237) (lf 131952335372318) (lf 1098992666072973372) (lf 15369347237)) (node (lf 33539064504365) (lf 7527046288075924013086) (lf 33539064504365) (lf 33539064504365)) (node (lf 679963) (lf 9371864833728054919240) (lf 679963) (lf 679963))) (node (node (lf 13624254603) (lf 3440927) (lf 828752502127525924) (lf 13624254603)) (node (lf 59926403964965) (lf 1117002671837872200) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115221553312) (lf 918828887084269612) (lf 106115221553312) (lf 106115221553312)) (node (lf 16443547845) (lf 116010289201200) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697043081) (lf 3342661) (lf 8707655926492527198244) (lf 114908697043081)) (node (lf 167130062790672) (lf 927820693310439440) (lf 167130062790672) (lf 167130062790672)) (node (lf 8560262142083443753096) (lf 900825483422728244) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788191944442740780) (lf 9002749773083725561864) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7969822186296669536392) (lf 3539321) (lf 8781713122063677227050) (lf 7969822186296669536392)) (node (lf 31339772698647) (lf 7084324427007554584600) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432081) (lf 1116992771468492854) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 1044923083876270092) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 13221601413) (lf 140204511772910) (lf 1071934784022216718) (lf 13221601413)) (node (lf 11879637157) (lf 100066497314868) (lf 11879637157) (lf 11879637157)) (node (lf 35738356211743) (lf 1144001175226843166) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 9150512914241415659596) (lf 778271) (lf 778271))) (node (node (lf 11610988683) (lf 3162411) (lf 1044928582776586282) (lf 11610988683)) (node (lf 90673421238059478307602444) (lf 1144027565989544014) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125908377215173) (lf 9150422824656682041388) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 116009885728810) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 3539279) (lf 1062939679261163556) (lf 12013707411)) (node (lf 1466419) (lf 1080966174814453776) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 112158508154932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648378493627318350) (lf 7010555456314998652936) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10805797005) (lf 107212047810576) (lf 1071953475719888944) (lf 10805797005)) (node (lf 9076626847213796245654) (lf 6863008534118911098904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974708232082422267924) (lf 9150503897146556252218) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147507) (lf 747674507984289804) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11208417415) (lf 3293443) (lf 9002749779680795328532) (lf 11208417415)) (node (lf 12416589961) (lf 131953610481718) (lf 12416589961) (lf 12416589961)) (node (lf 17114341567) (lf 7527136360068471586846) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 1117024662808625230) (lf 1925349) (lf 1925349))) (node (node (lf 9961593097067841052678) (lf 3277107) (lf 1044936279357980728) (lf 9961593097067841052678)) (node (lf 1062946280693858444) (lf 139651063988348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15503777927) (lf 9150503889449974857772) (lf 15503777927) (lf 15503777927)) (node (lf 16175145189) (lf 129749620514876) (lf 16175145189) (lf 16175145189))) (node (node (lf 14295408787) (lf 3539291) (lf 828753594928267302) (lf 14295408787)) (node (lf 1089973376620322978) (lf 9371846788543219826704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1695823) (lf 7379535399074901999670) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1044909887320457224) (lf 16040911055) (lf 16040911055))) (node (node (lf 720663361889681550) (lf 1116999919636250640) (lf 1044932977064640562) (lf 720663361889681550)) (node (lf 12953526455) (lf 7527136356769936703512) (lf 12953526455) (lf 12953526455)) (node (lf 1777875) (lf 7527172407557188288576) (lf 1777875) (lf 1777875)) (node (lf 9372063017957968363702) (lf 792710504258076684) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1597573) (lf 9187586568371679461560) (lf 1098955282677465100) (lf 1597573)) (node (lf 417827) (lf 107212585271320) (lf 1044939574134423612) (lf 417827)) (node (lf 105015911211163) (lf 9150539907251877609496) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 954868682440998976) (lf 16711885013) (lf 16711885013))) (node (node (lf 10268844169) (lf 3522833) (lf 9002839851673342902292) (lf 10268844169)) (node (lf 129205167038635) (lf 954868679756505152) (lf 129205167038635) (lf 129205167038635)) (node (lf 4362575929) (lf 954849990743326750) (lf 4362575929) (lf 4362575929)) (node (lf 7315693637) (lf 950373879711924232) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398537) (lf 3244351) (lf 6789167521225479897124) (lf 44533509398537)) (node (lf 16040583311) (lf 6862963493724590800912) (lf 16040583311) (lf 16040583311)) (node (lf 114912455614601) (lf 918834384642424884) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 87970057519112) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759285257) (lf 3285391) (lf 9002839863767970807850) (lf 31337759285257)) (node (lf 33538661720085) (lf 1143993478646038544) (lf 33538661720085) (lf 33538661720085)) (node (lf 44535523155985) (lf 9371864823832450269238) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 6567707499954620760076) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1409392645) (lf 8389566525) (lf 8707601871202370748430) (lf 1409392645)) (node (lf 1324087979878400006) (lf 107212987924510) (lf 1071986461069115452) (lf 1324087979878400006)) (node (lf 68723839311925) (lf 774706005648179230) (lf 68723839311925) (lf 68723839311925)) (node (lf 1728715) (lf 9371873840927309676616) (lf 1728715) (lf 1728715))) (node (node (lf 11476885643) (lf 3178789) (lf 1098968479770247204) (lf 11476885643)) (node (lf 33538393350181) (lf 1144024269602144328) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630403) (lf 1144008871808237612) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 950356289404665892) (lf 1892455) (lf 1892455))) (node (node (lf 114909770817673) (lf 3424585) (lf 7010564478907416199204) (lf 114909770817673)) (node (lf 1450129) (lf 79173159125008) (lf 1450129) (lf 1450129)) (node (lf 13893214411) (lf 131954280759348) (lf 13893214411) (lf 13893214411)) (node (lf 132507057823949) (lf 7674593206973476683784) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3959676955) (lf 3391869) (lf 9002812845468741419056) (lf 3959676955)) (node (lf 93696104730989123407757334) (lf 9150359763266782461976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855378520966094717072) (lf 7600923351756606799930) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 112434676557187077582389300) (lf 6567779557548658819084) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 1105927) (lf 1148555360443678910) (lf 792721505279934484) (lf 1105927)) (node (lf 12416589991) (lf 113260637044788) (lf 12416589991) (lf 12416589991)) (node (lf 69823216705591) (lf 1080963976730689566) (lf 69823216705591) (lf 69823216705591)) (node (lf 1769632) (lf 9150539935839179931724) (lf 1769632) (lf 1769632))) (node (node (lf 11610988677) (lf 3309867) (lf 96767761154096) (lf 11610988677)) (node (lf 95119232770189) (lf 116561319788628) (lf 95119232770189) (lf 95119232770189)) (node (lf 7822338331541218279556) (lf 7527136367765052981292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755017) (lf 1044951123436044330) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1220629) (lf 3473749) (lf 7674728330355460833316) (lf 1220629)) (node (lf 63225878454323) (lf 7379562399781945344016) (lf 63225878454323) (lf 63225878454323)) (node (lf 130305886871749) (lf 1144027563506122804) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090831) (lf 8707655911099364409352) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10738679956) (lf 878304191582781456) (lf 9002893910262034235440) (lf 10738679956)) (node (lf 35737953558581) (lf 819738703387082776) (lf 35737953558581) (lf 35737953558581)) (node (lf 972894631594852500) (lf 927843786141843514) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800679) (lf 6567806579146423091212) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13745036271623) (lf 3449251) (lf 6789167512429386874900) (lf 13745036271623)) (node (lf 828759099600830600) (lf 878307492936286266) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12819325087) (lf 9150449838557864919070) (lf 12819325087) (lf 12819325087)) (node (lf 1925351) (lf 9372062995410194464846) (lf 1925351) (lf 1925351))) (node (node (lf 10671480971) (lf 3506485) (lf 114359947362364) (lf 10671480971)) (node (lf 16040468651) (lf 6862873421732043227152) (lf 16040468651) (lf 16040468651)) (node (lf 57729259987013) (lf 9150512896649229615148) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 1071972723750453328) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 954846693886673028) (lf 3195235) (lf 1044926379994873894) (lf 954846693886673028)) (node (lf 33538930286643) (lf 918813497142902800) (lf 33538930286643) (lf 33538930286643)) (node (lf 100949364644900102929465358) (lf 837769594571014198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107217) (lf 7674701293364533772296) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 855771350710796430) (lf 107212048400400) (lf 8707718984583891894322) (lf 855771350710796430)) (node (lf 12953526425) (lf 9150449835259330035736) (lf 12953526425) (lf 12953526425)) (node (lf 1728711) (lf 9150485886046581620800) (lf 1728711) (lf 1728711)) (node (lf 66528440295481) (lf 8707655913298387664908) (lf 66528440295481) (lf 66528440295481)))))) (node (node (node (node (node (lf 90117) (lf 8121032761) (lf 9002812825677532119052) (lf 90117)) (node (lf 10805780625) (lf 89620398637080) (lf 936849882932019256) (lf 10805780625)) (node (lf 34638710399027) (lf 9150485864056349065240) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023575) (lf 1080976073640476736) (lf 2023575) (lf 2023575))) (node (node (lf 40133852274697) (lf 3293449) (lf 792714902304587796) (lf 40133852274697)) (node (lf 1044936280432214152) (lf 1116999922454822970) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 140200551833759) (lf 9371846796239801221150) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925315) (lf 1117009264142909524) (lf 1925315) (lf 1925315))) (node (node (lf 7600770206283894702214) (lf 3506487) (lf 1062957274937262148) (lf 7600770206283894702214)) (node (lf 16040583345) (lf 9371630615761105649680) (lf 16040583345) (lf 16040583345)) (node (lf 44535120437257) (lf 954857687324721196) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 9002641686692668473352) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3211625) (lf 792726996932493354) (lf 10268893331)) (node (lf 33538661834773) (lf 927820696397660176) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858267791) (lf 1080969475899523126) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057856721) (lf 8781587002582412951560) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1204363) (lf 8389615675) (lf 9002947933666353479692) (lf 1204363)) (node (lf 1351717) (lf 878304192522305566) (lf 1044942872669356092) (lf 1351717)) (node (lf 1126004372998078634) (lf 1144046256949018648) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885001) (lf 1116998269026631744) (lf 16711885001) (lf 16711885001))) (node (node (lf 1006739467) (lf 3408153) (lf 1062930883168141332) (lf 1006739467)) (node (lf 1417261) (lf 131954483134528) (lf 1417261) (lf 1417261)) (node (lf 106115691389089) (lf 1116979577328959518) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906709733) (lf 76971384471564) (lf 15906709733) (lf 15906709733))) (node (node (lf 79724190736521) (lf 3506497) (lf 8707628904894762926116) (lf 79724190736521)) (node (lf 1071961176731336846) (lf 774698309066784784) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 128107668971721) (lf 1144014369366392884) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792478797) (lf 6272631650169745866760) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10330573028832560988168) (lf 3277173) (lf 1062942977796046890) (lf 10330573028832560988168)) (node (lf 93091568025198314593337364) (lf 1080950782188306456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595533) (lf 1080980471015964726) (lf 132505178595533) (lf 132505178595533)) (node (lf 16846348531) (lf 738678309214519308) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 4630814725) (lf 2089087) (lf 7674638246268285353998) (lf 4630814725)) (node (lf 1499303) (lf 819749701120606252) (lf 9002947964452679057476) (lf 1499303)) (node (lf 11658900736126696767532) (lf 900806791724957726) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056347) (lf 131954818121800) (lf 2056347) (lf 2056347))) (node (node (lf 42334217707533) (lf 3326245) (lf 1062940782262845478) (lf 42334217707533)) (node (lf 59926672416781) (lf 112163273277516) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336097181701) (lf 819749698503360556) (lf 42336097181701) (lf 42336097181701)) (node (lf 6912794663) (lf 1062965521542905892) (lf 6912794663) (lf 6912794663))) (node (node (lf 7674638256168252850312) (lf 3440973) (lf 7674674287159932289060) (lf 7674638256168252850312)) (node (lf 12953460909) (lf 7822239221555506102288) (lf 12953460909) (lf 12953460909)) (node (lf 8634004080183119200394) (lf 131954817695796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218402152620) (lf 765686707470549000) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1532059) (lf 3441023) (lf 8781478938181588418608) (lf 1532059)) (node (lf 105015777091751) (lf 864774695634239512) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 9371810782835944980538) (lf 1990867) (lf 1990867)) (node (lf 1117027414004498644) (lf 7674584201973245181964) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 1098966279941685268) (lf 9597689991)) (node (lf 15637733513) (lf 136350381572148) (lf 15637733513) (lf 15637733513)) (node (lf 12953575611) (lf 7379535385880762466334) (lf 12953575611) (lf 12953575611)) (node (lf 942181) (lf 1144046260438679628) (lf 942181) (lf 942181))) (node (node (lf 43431850270731) (lf 3178801) (lf 1071953479075741744) (lf 43431850270731)) (node (lf 130304007577741) (lf 139654084190334) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302198343) (lf 864785694777147436) (lf 5302198343) (lf 5302198343)) (node (lf 1621361843598295112) (lf 116010288382000) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 46732801155093) (lf 3424599) (lf 9003074047650059616292) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 9150449830861283524624) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323533) (lf 136355548954676) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735759) (lf 9002812823478508863496) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10551960965571011592206) (lf 954852740864573456) (lf 9003074054247129382960) (lf 10551960965571011592206)) (node (lf 66524279136281) (lf 7600896311467144855576) (lf 66524279136281) (lf 66524279136281)) (node (lf 729159) (lf 9371900854828492554298) (lf 729159) (lf 729159)) (node (lf 16712130791) (lf 7674611223571009454092) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 548871) (lf 136905641238745) (lf 9002839847275296391180) (lf 548871)) (node (lf 1319057) (lf 878307490654584856) (lf 1098979471933276216) (lf 1319057)) (node (lf 94902964506261946789871642) (lf 9150503878454858579992) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901717) (lf 7822347334334842257472) (lf 8120901717) (lf 8120901717))) (node (node (lf 9740205143286557491204) (lf 3244301) (lf 801722101559345172) (lf 9740205143286557491204)) (node (lf 10994736881380184383522) (lf 900825483422728227) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 35738356260921) (lf 918821193724297246) (lf 35738356260921) (lf 35738356260921)) (node (lf 1597603) (lf 1144050660901109880) (lf 1597603) (lf 1597603))) (node (node (lf 44531361898509) (lf 3391803) (lf 1099005863165591656) (lf 44531361898509)) (node (lf 16040419495) (lf 7379409277394614468624) (lf 16040419495) (lf 16040419495)) (node (lf 99135754527527676485877828) (lf 1144046258291195948) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 6567707497755597504520) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159251) (lf 3178861) (lf 9002803834970951778346) (lf 12282159251)) (node (lf 64324987412501) (lf 954842294161932304) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071971074416656582) (lf 1080973873946099766) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1085498367919587504) (lf 6051171644292049518604) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1597587) (lf 17114816699) (lf 738678309348737038) (lf 1597587)) (node (lf 10773348927598900822020) (lf 918823944785068062) (lf 1044949469739221052) (lf 10773348927598900822020)) (node (lf 35738222026805) (lf 774706000816341022) (lf 35738222026805) (lf 35738222026805)) (node (lf 761931) (lf 1080976074177347656) (lf 761931) (lf 761931))) (node (node (lf 9597722763) (lf 3522841) (lf 765702107344224292) (lf 9597722763)) (node (lf 59926672416811) (lf 1144021520621748288) (lf 59926672416811) (lf 59926672416811)) (node (lf 106115624272032) (lf 837764092583641132) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443613413) (lf 950352989795991572) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316511015049) (lf 3227973) (lf 7231916400593078714404) (lf 97316511015049)) (node (lf 1369129474381414416) (lf 864770297587728400) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8560226109437932765320) (lf 954865381221548084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845590572) (lf 7231862342004387381256) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 101715094446217) (lf 3408249) (lf 8707718980185845383210) (lf 101715094446217)) (node (lf 34638441930803) (lf 774702702281457688) (lf 34638441930803) (lf 34638441930803)) (node (lf 14027432137) (lf 1117024661198012470) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 828750301762093068) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221568645) (lf 140204578889967) (lf 936826793187835918) (lf 13221568645)) (node (lf 12282290311) (lf 918828892922937388) (lf 12282290311) (lf 12282290311)) (node (lf 35738356244535) (lf 131951998959646) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369933) (lf 1144024264971616328) (lf 8389369933) (lf 8389369933))) (node (node (lf 9887797121270329483274) (lf 3260711) (lf 93469226270762) (lf 9887797121270329483274)) (node (lf 59927477723149) (lf 1117005970372755534) (lf 59927477723149) (lf 59927477723149)) (node (lf 97926681115943859833552900) (lf 7527109346167288709164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 950356289807319082) (lf 16577847527) (lf 16577847527))) (node (node (lf 3422724115) (lf 3408207) (lf 882795691481989156) (lf 3422724115)) (node (lf 16174817457) (lf 9371765723749927010320) (lf 16174817457) (lf 16174817457)) (node (lf 59928551661581) (lf 927853678659469364) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994217999302828) (lf 8707628889501600137224) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12550627475) (lf 79168327147536) (lf 936845484885508144) (lf 12550627475)) (node (lf 7010591510958326464662) (lf 1116976278525083672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 900822188377571386) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615636) (lf 9002749775282748817420) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 10134610055) (lf 3227907) (lf 738671706776043540) (lf 10134610055)) (node (lf 12416491657) (lf 878304194132918326) (lf 12416491657) (lf 12416491657)) (node (lf 106115691372703) (lf 837756400431480862) (lf 106115691372703) (lf 106115691372703)) (node (lf 876611) (lf 9150539936938691559502) (lf 876611) (lf 876611))) (node (node (lf 43432789794823) (lf 3162419) (lf 1098976176351641650) (lf 43432789794823)) (node (lf 8707655931444491223180) (lf 1144050655733727352) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512007) (lf 900814491796176940) (lf 13490512007) (lf 13490512007)) (node (lf 16712016103) (lf 116011630624828) (lf 16712016103) (lf 16712016103))) (node (node (lf 10182981059645083369476) (lf 3359067) (lf 7231916401692590342182) (lf 10182981059645083369476)) (node (lf 133603213631667) (lf 1080973871395962896) (lf 133603213631667) (lf 133603213631667)) (node (lf 1062963875027697804) (lf 1144050653250650164) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718443) (lf 855758700152324104) (lf 17114718443) (lf 17114718443))) (node (node (lf 86441664369572064459407374) (lf 131954482741264) (lf 855781789896507442) (lf 86441664369572064459407374)) (node (lf 66524816023577) (lf 837753101896597528) (lf 66524816023577) (lf 66524816023577)) (node (lf 974919) (lf 1116994970491748410) (lf 974919) (lf 974919)) (node (lf 17114783975) (lf 9002776796880513089548) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1138821) (lf 1121531563521933528) (lf 1044912086343712780) (lf 1138821)) (node (lf 303139) (lf 1116976278525206552) (lf 9003074058645175894072) (lf 303139)) (node (lf 94905178124557991190806554) (lf 9150512885654113337368) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901657) (lf 9371873836529263165504) (lf 8120901657) (lf 8120901657))) (node (node (lf 10268778631) (lf 3375377) (lf 9002812830075578630164) (lf 10268778631)) (node (lf 12550774955) (lf 918841539252813888) (lf 12550774955) (lf 12550774955)) (node (lf 4362592313) (lf 9371873817837565493278) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 792708306778325000) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175837705) (lf 3195197) (lf 747687702123823140) (lf 26939175837705)) (node (lf 12819161231) (lf 711647914283483152) (lf 12819161231) (lf 12819161231)) (node (lf 114912455614661) (lf 837769590141796404) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 738678308946083848) (lf 15906726059) (lf 15906726059))) (node (node (lf 6715326495144419672198) (lf 3162479) (lf 9002812842170206535722) (lf 6715326495144419672198)) (node (lf 31339638464533) (lf 1144046256412147728) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071970524325265550) (lf 1080976072969388086) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085497268139327664) (lf 720657313635139596) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1409359877) (lf 8389615725) (lf 1098966279539032078) (lf 1409359877)) (node (lf 15369281669) (lf 131954482855966) (lf 1062977062656868412) (lf 15369281669)) (node (lf 68723570860085) (lf 7822194193255813709854) (lf 68723570860085) (lf 68723570860085)) (node (lf 614427) (lf 1080977173688991816) (lf 614427) (lf 614427))) (node (node (lf 10403045515) (lf 3473695) (lf 90170691387428) (lf 10403045515)) (node (lf 33538124898317) (lf 109962102538312) (lf 33538124898317) (lf 33538124898317)) (node (lf 565315) (lf 131952938483756) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 14161281084) (lf 16443547813) (lf 16443547813))) (node (node (lf 97317584773261) (lf 3293511) (lf 9002803831672416895012) (lf 97317584773261)) (node (lf 1450157) (lf 954842291477315600) (lf 1450157) (lf 1450157)) (node (lf 1663051) (lf 918839882200645684) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 6272640657369000624136) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 9003074050948594499626) (lf 7969822190145161576584)) (node (lf 34638307680295) (lf 7379472332187444281368) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948553) (lf 1144014369366966326) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 1062937482385784844) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 11074183301) (lf 140204511772862) (lf 7674728318260832927758) (lf 11074183301)) (node (lf 12416508069) (lf 102265520603188) (lf 12416508069) (lf 12416508069)) (node (lf 69823350956087) (lf 6863008537417445982238) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564335777) (lf 927853681746493516) (lf 14564335777) (lf 14564335777))) (node (node (lf 13758472331) (lf 3195179) (lf 1062942981286101034) (lf 13758472331)) (node (lf 97318390292645) (lf 1144027568137027662) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111478853765) (lf 837764097012875308) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 950363986388828202) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 3375445) (lf 1071946878650122276) (lf 12013723795)) (node (lf 32439284441139) (lf 9150422809263519252496) (lf 32439284441139) (lf 32439284441139)) (node (lf 100344827939109294114897932) (lf 131955220398132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740300103758) (lf 7231916385199915925512) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 10403094669) (lf 819734301515366416) (lf 1098975073886765104) (lf 10403094669)) (node (lf 9076653869361651826838) (lf 7084369463003828371480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771093) (lf 918836586887086138) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523817079) (lf 7231871351402665394188) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 747678906030800916) (lf 13356032135)) (node (lf 15637881009) (lf 131954483052598) (lf 15637881009) (lf 15637881009)) (node (lf 140200686117023) (lf 7600923336363444011038) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990885) (lf 131955220774990) (lf 1990885) (lf 1990885))) (node (node (lf 9731956871) (lf 3375413) (lf 1062950677867495480) (lf 9731956871)) (node (lf 11879669927) (lf 5829855753602429288464) (lf 11879669927) (lf 11879669927)) (node (lf 8486430125394151096454) (lf 918828890305691692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 129756532932668) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268876933) (lf 3318163) (lf 855775192826740774) (lf 10268876933)) (node (lf 1089971177395601554) (lf 7822338300747308433424) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 61028331806735) (lf 7600896327959819272246) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718415) (lf 1062924286098374664) (lf 17114718415) (lf 17114718415))) (node (node (lf 855771900802187414) (lf 79173158985744) (lf 1062947375842558002) (lf 855771900802187414)) (node (lf 12416639129) (lf 7600923333064909127704) (lf 12416639129) (lf 12416639129)) (node (lf 1777863) (lf 7600959383852160712768) (lf 1777863) (lf 1777863)) (node (lf 2039929) (lf 7010555458514021908492) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1138823) (lf 1121531562716496056) (lf 7674701295563557027852) (lf 1138823)) (node (lf 1351843) (lf 1144003925751349272) (lf 1062953972912341052) (lf 1351843)) (node (lf 138001528610987) (lf 954846692208443416) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 9371900858127027437632) (lf 14564368537) (lf 14564368537))) (node (node (lf 13490069641) (lf 3195157) (lf 855765297222090772) (lf 13490069641)) (node (lf 12550758539) (lf 954870336271843392) (lf 12550758539) (lf 12550758539)) (node (lf 4362575921) (lf 9371900839435329765406) (lf 4362575921) (lf 4362575921)) (node (lf 7315693605) (lf 936823495659749384) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389073414974177288) (lf 3350935) (lf 765702100633337892) (lf 10035389073414974177288)) (node (lf 855780697633505422) (lf 7084324422609508073488) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 128107132035269) (lf 927841584031383604) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 882793497022201864) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330428896601853558792) (lf 3342703) (lf 855777391849996330) (lf 10330428896601853558792)) (node (lf 64325524299813) (lf 6346391613663047041048) (lf 64325524299813) (lf 64325524299813)) (node (lf 44535523123217) (lf 1080977172481032246) (lf 44535523123217) (lf 44535523123217)) (node (lf 111830139851395719213236274) (lf 6789068428839538032652) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 2483134469) (lf 8389501021) (lf 747675607495917582) (lf 2483134469)) (node (lf 1324114369164140578) (lf 1144003926154002462) (lf 1099008059235991612) (lf 1324114369164140578)) (node (lf 68723839311917) (lf 9371720695450234617886) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056403) (lf 9150539933640156676168) (lf 2056403) (lf 2056403))) (node (node (lf 13624500363) (lf 3195173) (lf 765703206855852070) (lf 13624500363)) (node (lf 26941055082509) (lf 954875282128011340) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663171) (lf 7084369473998944649260) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 90165524004900) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844690577) (lf 3457353) (lf 7674647265562168016932) (lf 114910844690577)) (node (lf 1974449) (lf 1143993478645448720) (lf 1974449) (lf 1974449)) (node (lf 15772262603) (lf 1116998268757737524) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 8560036922513145774088) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3959644171) (lf 3416479) (lf 828759092486406192) (lf 3959644171)) (node (lf 105015777091763) (lf 774702707113295896) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 7822284280641524072506) (lf 696403) (lf 696403)) (node (lf 112434676543674628493180980) (lf 6789140486433576091660) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1006706695) (lf 8523849849) (lf 828750302298963988) (lf 1006706695)) (node (lf 11879637129) (lf 113262784528436) (lf 11879637129) (lf 11879637129)) (node (lf 69823216705567) (lf 9150404802561591132190) (lf 69823216705567) (lf 69823216705567)) (node (lf 1704096) (lf 954875279510765644) (lf 1704096) (lf 1704096))) (node (node (lf 13758472325) (lf 3326251) (lf 855780696961564720) (lf 13758472325)) (node (lf 130303739125925) (lf 136355549307000) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412634141899923931268) (lf 7600923344060025405484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621361843598311524) (lf 1062965521945559082) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 29138736029715) (lf 3490133) (lf 8707800041680603316260) (lf 29138736029715)) (node (lf 32439284424723) (lf 7527136352371890192400) (lf 32439284424723) (lf 32439284424723)) (node (lf 112713566560397) (lf 131955623100468) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 8781442887394336833544) (lf 16175194347) (lf 16175194347))) (node (node (lf 10738679948) (lf 864780748316999696) (lf 8707800048277673082928) (lf 10738679948)) (node (lf 31339772813337) (lf 9371765728147973521432) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098997070630109332) (lf 9371873833230728282170) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523800631) (lf 6789167508031340363788) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 40133315338247) (lf 3547567) (lf 765693304540315668) (lf 40133315338247)) (node (lf 1044936280432230564) (lf 900827140340645946) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 17114325179) (lf 864777998195752990) (lf 17114325179) (lf 17114325179)) (node (lf 1990887) (lf 1144027563506499662) (lf 1990887) (lf 1990887))) (node (node (lf 13892706443) (lf 3522869) (lf 127554087092284) (lf 13892706443)) (node (lf 12819243175) (lf 7084234350616960499728) (lf 12819243175) (lf 12819243175)) (node (lf 40136939708425) (lf 927836089560449068) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081641) (lf 720652915320127496) (lf 16712081641) (lf 16712081641))) (node (node (lf 1237015) (lf 3228003) (lf 1062940778772791334) (lf 1237015)) (node (lf 31339638579237) (lf 9371864802941729341456) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929432590) (lf 9371783759039157452854) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107185) (lf 9002866866674037407752) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805829777) (lf 1144003925214478352) (lf 9002893911361545863218) (lf 10805829777)) (node (lf 16711688377) (lf 864774699660869656) (lf 16711688377) (lf 16711688377)) (node (lf 2023635) (lf 900825486912454720) (lf 2023635) (lf 2023635)) (node (lf 8121131113) (lf 8781442889593360089100) (lf 8121131113) (lf 8121131113)))))) (node (node (node (node (node (lf 155653) (lf 113643491687329514818043960) (lf 828739301277106188) (lf 155653)) (node (lf 12953329817) (lf 878301993096364056) (lf 1044936275599523896) (lf 12953329817)) (node (lf 34638710399019) (lf 900803496679899160) (lf 34638710399019) (lf 34638710399019)) (node (lf 1108004269683425430) (lf 9150503900445091135552) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 9739988966106397196292) (lf 3326217) (lf 7010555462912068419604) (lf 9739988966106397196292)) (node (lf 1400875) (lf 107214866972730) (lf 1400875) (lf 1400875)) (node (lf 17114325151) (lf 7822338308443889827870) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 9372062998708729348180) (lf 1925283) (lf 1925283))) (node (node (lf 1187857) (lf 3277113) (lf 1098986071956291652) (lf 1187857)) (node (lf 16040468623) (lf 6715326490739862650896) (lf 16040468623) (lf 16040468623)) (node (lf 48933166948361) (lf 9371900847131911159852) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 6272532570977943535624) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893319) (lf 3228009) (lf 7231916403891613597738) (lf 10268893319)) (node (lf 64325524299827) (lf 9371873810140984098832) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405666967695) (lf 9150449851752004452406) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057856689) (lf 9002947931467330224136) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1335435) (lf 8523833403) (lf 8707908114877520871436) (lf 1335435)) (node (lf 10773132750418740527108) (lf 864780749256523806) (lf 1062957271447273532) (lf 10773132750418740527108)) (node (lf 1126004372998078618) (lf 1116976278794076184) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564270233) (lf 9372062987713613070400) (lf 14564270233) (lf 14564270233))) (node (node (lf 2885787659) (lf 3424537) (lf 1071938082557100052) (lf 2885787659)) (node (lf 26941055131685) (lf 1116999922857476160) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691323553) (lf 9372062969021915398174) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443580645) (lf 116007872462860) (lf 16443580645) (lf 16443580645))) (node (node (lf 88520417992845) (lf 3547567) (lf 8781415881189735350308) (lf 88520417992845)) (node (lf 1071961176328683662) (lf 9371720687753653223440) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 128107132035209) (lf 864793387331960884) (lf 128107132035209) (lf 128107132035209)) (node (lf 59930564993069) (lf 6493992579054663139336) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10330573028832560971784) (lf 3309941) (lf 1071950177185005610) (lf 10330573028832560971784)) (node (lf 93091568007182266614972436) (lf 9150296712871999160344) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14027448521) (lf 9150539923744552026166) (lf 14027448521) (lf 14027448521)) (node (lf 16577880243) (lf 747685508469276684) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 9463472261) (lf 8523800687) (lf 801718803024461838) (lf 9463472261)) (node (lf 1368199) (lf 878301994438541356) (lf 1368199) (lf 1368199)) (node (lf 11658900734477227950124) (lf 918821190502875166) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 137453047988378) (lf 1144046260170244168) (lf 137453047988378) (lf 137453047988378))) (node (node (lf 9887652990688889487364) (lf 3162407) (lf 1071947981517602854) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 1144026468625399884) (lf 33538124849165) (lf 33538124849165)) (node (lf 55531042086981) (lf 9371765739143089799212) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927463) (lf 950352991003951142) (lf 16040927463) (lf 16040927463))) (node (node (lf 7674638256168252833928) (lf 3457357) (lf 8707691955289546227748) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 1080963975791165456) (lf 11879686289) (lf 11879686289)) (node (lf 1679437) (lf 1117002666804314164) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 7231889363602151653384) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671579283) (lf 89619861889040) (lf 9002839867066505691184) (lf 10671579283)) (node (lf 105015777091735) (lf 918817891967991832) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 7822320309438543102010) (lf 1728659) (lf 1728659)) (node (lf 136355885498596) (lf 8560027917512914272268) (lf 136355885498596) (lf 136355885498596)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 6272631656766815633428) (lf 10134560903)) (node (lf 12416589989) (lf 10939760692) (lf 12416589989) (lf 12416589989)) (node (lf 106115691405471) (lf 7822257243650597011486) (lf 106115691405471) (lf 106115691405471)) (node (lf 876647) (lf 1117004866096398412) (lf 876647) (lf 876647))) (node (node (lf 43431850270727) (lf 3211569) (lf 1098975076840013872) (lf 43431850270727)) (node (lf 130303739076749) (lf 139654084452478) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217785703672605851654) (lf 9371810775139363586092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 1062965522348212272) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 46732801122309) (lf 3473751) (lf 6567806593440074252326) (lf 46732801122309)) (node (lf 92487031319405306755432466) (lf 864770301614358544) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130305886822541) (lf 16107143220) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734831) (lf 828737102253850632) (lf 17114734831) (lf 17114734831))) (node (node (lf 10551960982613777399830) (lf 954870333050617872) (lf 828760191998033970) (lf 10551960982613777399830)) (node (lf 35737953542169) (lf 7822257240352062128152) (lf 35737953542169) (lf 35737953542169)) (node (lf 729111) (lf 1117024661466447930) (lf 729111) (lf 729111)) (node (lf 16712130743) (lf 8560054939110678544396) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 155659) (lf 136905641238713) (lf 855760899175579660) (lf 155659)) (node (lf 1581217) (lf 131952335323160) (lf 7231979461982978293816) (lf 1581217)) (node (lf 94905178124558541550665770) (lf 918817895189413912) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385241) (lf 1080977173152120896) (lf 5973385241) (lf 5973385241))) (node (node (lf 9740205143287027277830) (lf 3293453) (lf 7010564470111323176980) (lf 9740205143287027277830)) (node (lf 10994736873683535806474) (lf 900825489529700416) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 35738356260913) (lf 9371864810638310735902) (lf 35738356260913) (lf 35738356260913)) (node (lf 8929278100447367282850) (lf 139654083887228) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175854089) (lf 3440955) (lf 1071986464424575084) (lf 26939175854089)) (node (lf 12819193999) (lf 7822131135164449013776) (lf 12819193999) (lf 12819193999)) (node (lf 99135164195684672269221896) (lf 1116987273910353964) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 666607515668217864) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546503) (lf 3195245) (lf 6789203553321033809962) (lf 10671546503)) (node (lf 33538930286629) (lf 9371900831738748370960) (lf 33538930286629) (lf 33538930286629)) (node (lf 936862535504150670) (lf 9150485880549023481910) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8892402629997261095088) (lf 6272532573176966791180) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 7158066364012550996100) (lf 16846315707) (lf 792721504877281294) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 918841536971112478) (lf 1062963868517138492) (lf 88255274414894044026257412)) (node (lf 35738222026797) (lf 6715389548831227346974) (lf 35738222026797) (lf 35738222026797)) (node (lf 761883) (lf 9150503904843137646664) (lf 761883) (lf 761883))) (node (node (lf 10403029131) (lf 3359007) (lf 792723705108496420) (lf 10403029131)) (node (lf 33538124898341) (lf 918844288233209928) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115624206496) (lf 864785690750517292) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906676933) (lf 116009483894820) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559503) (lf 3260741) (lf 7674638258362913259556) (lf 114910844559503)) (node (lf 167130062790700) (lf 900799095143563280) (lf 167130062790700) (lf 167130062790700)) (node (lf 8560262138234951729288) (lf 131953878057012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429720636300764741676) (lf 7674584199774221926408) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 101715631349897) (lf 3449251) (lf 8707800044979138199594) (lf 101715631349897)) (node (lf 31339772796967) (lf 6715389545532692463640) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579145) (lf 131953610162230) (lf 132505178579145) (lf 132505178579145)) (node (lf 66528306159701) (lf 87970325954572) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 10000375941) (lf 140204578889919) (lf 1044913185855340558) (lf 10000375941)) (node (lf 15503646887) (lf 131952939393068) (lf 15503646887) (lf 15503646887)) (node (lf 35738356244511) (lf 1116979577059967006) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 7822347340931912024140) (lf 778319) (lf 778319))) (node (node (lf 9887797121270128132100) (lf 3309863) (lf 882798996190953514) (lf 9887797121270128132100)) (node (lf 90671650296583557193433100) (lf 113260637421646) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747322053) (lf 7822257251347178405932) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 950357389318963242) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3440975) (lf 936838887815741476) (lf 10134659219)) (node (lf 16174686353) (lf 7084387473004291375120) (lf 16174686353) (lf 16174686353)) (node (lf 100344827939109294114947140) (lf 131955086164020) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 6567833598545164107784) (lf 1957999) (lf 1957999))) (node (node (lf 12550627467) (lf 89619861766160) (lf 1044931877553012784) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 83571205636120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 9371846811632964010042) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136355885383892) (lf 6272640659568023879692) (lf 136355885383892) (lf 136355885383892)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 7010501419716539875348) (lf 11208351879)) (node (lf 15637880997) (lf 900827140072210486) (lf 15637880997) (lf 15637880997)) (node (lf 140200686117047) (lf 9371783745845017919518) (lf 140200686117047) (lf 140200686117047)) (node (lf 106994141370981130044981282) (lf 954876379022393422) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961593089371192508422) (lf 3195187) (lf 101165807665208) (lf 9961593089371192508422)) (node (lf 1062946280693907596) (lf 1144050657881211000) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15503843527) (lf 9371846803936382615596) (lf 15503843527) (lf 15503843527)) (node (lf 15638257865) (lf 116012436029500) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182981059645284720644) (lf 3391835) (lf 8560081975002093977638) (lf 10182981059645284720644)) (node (lf 133603213598867) (lf 9150485859658302554128) (lf 133603213598867) (lf 133603213598867)) (node (lf 1062962225558880396) (lf 139646433460276) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773452495) (lf 882780298319200264) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 105014166282395) (lf 1116971880478433296) (lf 882803388063383602) (lf 105014166282395)) (node (lf 11511308769138242404404) (lf 9371783742546483036184) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 581655) (lf 9372062984415078187066) (lf 581655) (lf 581655)) (node (lf 17114783927) (lf 6567833600744187363340) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1204357) (lf 1121531563521933496) (lf 1062926485121630220) (lf 1204357)) (node (lf 319523) (lf 1116999920173121560) (lf 882809985133166652) (lf 319523)) (node (lf 105015911276715) (lf 927825094444171288) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777877) (lf 1080980471687053376) (lf 1777877) (lf 1777877))) (node (node (lf 13490004103) (lf 3440913) (lf 828743699323617300) (lf 13490004103)) (node (lf 11611234443) (lf 927847087293972544) (lf 11611234443) (lf 11611234443)) (node (lf 4362592305) (lf 1080980469405351966) (lf 4362592305) (lf 4362592305)) (node (lf 7047258181) (lf 74772361216008) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361882121) (lf 3244349) (lf 6494019616045590200356) (lf 44531361882121)) (node (lf 16040583335) (lf 9371657637358869921808) (lf 16040583335) (lf 16040583335)) (node (lf 128106595147973) (lf 864791188308672564) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 765699906710355976) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253401) (lf 3211631) (lf 828755793951522858) (lf 1253401)) (node (lf 64325255864357) (lf 1116971880747565072) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 9150503894947532996662) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 6272559594774731063308) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483101701) (lf 8389615677) (lf 6272631653468280750094) (lf 2483101701)) (node (lf 1026915284114751620) (lf 1116982328389730334) (lf 1071984262045827132) (lf 1026915284114751620)) (node (lf 68723570860077) (lf 1080958479172468766) (lf 68723570860077) (lf 68723570860077)) (node (lf 1007643) (lf 9150512912042392404040) (lf 1007643) (lf 1007643))) (node (node (lf 11476787339) (lf 3490079) (lf 936838893184614436) (lf 11476787339)) (node (lf 59927477723179) (lf 109964250021960) (lf 59927477723179) (lf 59927477723179)) (node (lf 581699) (lf 1116987273641361452) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 116012436684880) (lf 15369543845) (lf 15369543845))) (node (node (lf 114909770817677) (lf 3375433) (lf 6789203550022498926628) (lf 114909770817677)) (node (lf 16174686381) (lf 131951059435536) (lf 16174686381) (lf 16174686381)) (node (lf 5302231115) (lf 927847081589604404) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 6494001586253917896712) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 6789203556619568693296) (lf 7969822190145161560200)) (node (lf 93694038668630720082395158) (lf 7600833261072361553944) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027399313) (lf 7379562422871689527354) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 6272631652368769122316) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13221666949) (lf 140204511707326) (lf 738678309751390228) (lf 13221666949)) (node (lf 11208532105) (lf 105564055535668) (lf 11208532105) (lf 11208532105)) (node (lf 69823350956063) (lf 7084369466302363254814) (lf 69823350956063) (lf 69823350956063)) (node (lf 1769680) (lf 9371873843126332932172) (lf 1769680) (lf 1769680))) (node (node (lf 11611021453) (lf 3244331) (lf 1098971778305130538) (lf 11611021453)) (node (lf 97318390292621) (lf 131955624009812) (lf 97318390292621) (lf 97318390292621)) (node (lf 125908377247941) (lf 9371783753541599313964) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 950367284923760682) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013756563) (lf 3391829) (lf 1098968476816998436) (lf 12013756563)) (node (lf 63225610018867) (lf 837748703850086416) (lf 63225610018867) (lf 63225610018867)) (node (lf 130306155323595) (lf 1117005965339246644) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648386740300070990) (lf 7674638242969750470664) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 10805747853) (lf 878301992559493136) (lf 7674701315354766327856) (lf 10805747853)) (node (lf 9076653868811560468630) (lf 1080963976328036376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 7822347331036307374138) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 8560036924712169029644) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7305658333200028598407) (lf 3326211) (lf 6494019607249497178132) (lf 7305658333200028598407)) (node (lf 15637815433) (lf 1144014371850010678) (lf 15637815433) (lf 15637815433)) (node (lf 12819325111) (lf 7822284265248361283614) (lf 12819325111) (lf 12819325111)) (node (lf 1876163) (lf 1144046260572897358) (lf 1876163) (lf 1876163))) (node (node (lf 10671497359) (lf 3391797) (lf 1098979474886524984) (lf 10671497359)) (node (lf 12819243179) (lf 684626311687372816) (lf 12819243179) (lf 12819243179)) (node (lf 1646665) (lf 9371864818334892130348) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 129749620613180) (lf 16712016101) (lf 16712016101))) (node (node (lf 14295441557) (lf 3514795) (lf 882796790993616934) (lf 14295441557)) (node (lf 1089973376418857106) (lf 1080976070419251216) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 100949364644900102929465414) (lf 1080966177364590646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762366017742) (lf 1071931485487333384) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 855771900802187406) (lf 89619862355984) (lf 1071954575231516722) (lf 855771900802187406)) (node (lf 16711622839) (lf 7822284261949826400280) (lf 16711622839) (lf 16711622839)) (node (lf 2023641) (lf 7822320312737077985344) (lf 2023641) (lf 2023641)) (node (lf 8121147497) (lf 7231916387398939181068) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 1204359) (lf 1121530463204868280) (lf 8707718963693170966540) (lf 1204359)) (node (lf 1368227) (lf 1144021517937393688) (lf 1071961172301299772) (lf 1368227)) (node (lf 102816351084699) (lf 9371900836136794882072) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777865) (lf 1117024661869101120) (lf 1777865) (lf 1777865))) (node (node (lf 13490135177) (lf 3277077) (lf 882786895388966932) (lf 13490135177)) (node (lf 15772115115) (lf 131954280759331) (lf 15772115115) (lf 15772115115)) (node (lf 4362543153) (lf 1117024659587399710) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 950349690724188172) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090457605750796) (lf 3375425) (lf 7010528450110397169700) (lf 10035389090457605750796)) (node (lf 1071961176731369638) (lf 7527046280379342618640) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912455598217) (lf 131953609588788) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 936836692550746120) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573011789929414664) (lf 3482023) (lf 882798990016872490) (lf 10330573011789929414664)) (node (lf 64325524299797) (lf 711652307498156056) (lf 64325524299797) (lf 64325524299797)) (node (lf 44535388905489) (lf 9150512902146787754038) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 666609714691473420) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630618117) (lf 8389500989) (lf 765690006005432334) (lf 4630618117)) (node (lf 1324114368157466630) (lf 1144021518340046878) (lf 1099009158747635772) (lf 1324114368157466630)) (node (lf 68723570810925) (lf 819741997224329246) (lf 68723570810925) (lf 68723570810925)) (node (lf 1728667) (lf 954873080487510088) (lf 1728667) (lf 1728667))) (node (node (lf 7453250302387237781643) (lf 3227941) (lf 792724804620124198) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 954875284275494988) (lf 59926672416805) (lf 59926672416805)) (node (lf 1613893) (lf 7822239236948668891180) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 116009483075620) (lf 7047274567) (lf 7047274567))) (node (node (lf 6493974569610265067656) (lf 3539273) (lf 9002812838871671652388) (lf 6493974569610265067656)) (node (lf 12953460881) (lf 6863008529720864587792) (lf 12953460881) (lf 12953460881)) (node (lf 13758980235) (lf 105561438289972) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 8707610875103090622472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1302683) (lf 3441021) (lf 7010591507102250238000) (lf 1302683)) (node (lf 101717107957927) (lf 9371720692151699734552) (lf 101717107957927) (lf 101717107957927)) (node (lf 679955) (lf 1080969476167958586) (lf 679955) (lf 679955)) (node (lf 112434676557187076642734132) (lf 738667308729532428) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 2617319431) (lf 8523849793) (lf 87970862825492) (lf 2617319431)) (node (lf 15637815463) (lf 16107462708) (lf 15637815463) (lf 15637815463)) (node (lf 69823216672799) (lf 819742001921966110) (lf 69823216672799) (lf 69823216672799)) (node (lf 14497218720) (lf 9371900864724097204300) (lf 14497218720) (lf 14497218720))) (node (node (lf 13758734477) (lf 3391789) (lf 882802294725836848) (lf 13758734477)) (node (lf 130303739125901) (lf 136355549569144) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670170696942895236) (lf 7822284272944942678060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760200) (lf 1071972721200316458) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46730922074131) (lf 3539285) (lf 8781587017975575740452) (lf 46730922074131)) (node (lf 63225878470707) (lf 7600923328666862616592) (lf 63225878470707) (lf 63225878470707)) (node (lf 130305886871693) (lf 1117009263874179124) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735783) (lf 9002803816279254106120) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10335977612) (lf 864770297789153296) (lf 9002947953457562779696) (lf 10335977612)) (node (lf 66524279136309) (lf 7084387477402337886232) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098995421161226388) (lf 1080980471284400186) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798647) (lf 765688906493804556) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13745036271621) (lf 3178761) (lf 9002776801278559600660) (lf 13745036271621)) (node (lf 1044931881714614408) (lf 927848738104918074) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 140200551866527) (lf 9371810767442782191646) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892547) (lf 1117024663211278420) (lf 1892547) (lf 1892547))) (node (node (lf 10671480967) (lf 3359031) (lf 129753110380604) (lf 10671480967)) (node (lf 11879637135) (lf 1080947483116503056) (lf 11879637135) (lf 11879637135)) (node (lf 57729796874311) (lf 9371873825534146887724) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145161) (lf 630578718649188360) (lf 16175145161) (lf 16175145161))) (node (node (lf 2080579607) (lf 3309923) (lf 1071947978161750054) (lf 2080579607)) (node (lf 31339638579221) (lf 7822347307946563190800) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405666967755) (lf 7379562420672666271798) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192074449) (lf 7674728314962298044424) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12953329823) (lf 1143993478645571600) (lf 9003074055346641010738) (lf 12953329823)) (node (lf 16711622809) (lf 9371810764144247308312) (lf 16711622809) (lf 16711622809)) (node (lf 1728663) (lf 9371846814931498893376) (lf 1728663) (lf 1728663)) (node (lf 8121131097) (lf 9002803818478277361676) (lf 8121131097) (lf 8121131097)))))) (node (node (node (node (node (lf 90119) (lf 136905775554793) (lf 7010591487311040937996) (lf 90119)) (node (lf 1319065) (lf 878304192119652376) (lf 1062950674377441336) (lf 1319065)) (node (lf 33539064487979) (lf 7822338305145354944536) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 918839885421969472) (lf 1777753) (lf 1777753))) (node (node (lf 79791760533807327459983364) (lf 3178765) (lf 9002803822876323872788) (lf 79791760533807327459983364)) (node (lf 58827831861259) (lf 1144016570873266234) (lf 58827831861259) (lf 58827831861259)) (node (lf 9371810785588751548574) (lf 1080976071358775326) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1990851) (lf 1144030862041382996) (lf 1990851) (lf 1990851))) (node (node (lf 9346855575561) (lf 3326265) (lf 1071971071261786192) (lf 9346855575561)) (node (lf 12819194023) (lf 6862900443329807499280) (lf 12819194023) (lf 12819194023)) (node (lf 57729259970569) (lf 1117024660526923820) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 639585917903945736) (lf 7315742795) (lf 7315742795))) (node (node (lf 12282175639) (lf 3309929) (lf 8560081977201117233194) (lf 12282175639)) (node (lf 29140480991253) (lf 1080980468465827856) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532717199) (lf 864791192335286326) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057660081) (lf 8707908112678497615880) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597579) (lf 17114816755) (lf 8781695091172493295628) (lf 1597579)) (node (lf 10773348927599370608674) (lf 878307491057238046) (lf 1071964470836232252) (lf 10773348927599370608674)) (node (lf 1126004372998013082) (lf 9372062965723380514840) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711884953) (lf 1144019866925105216) (lf 16711884953) (lf 16711884953))) (node (node (lf 2885804043) (lf 3473689) (lf 1098959680723976212) (lf 2885804043)) (node (lf 33538393350187) (lf 107215269625920) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115288670369) (lf 1144001175227432990) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638241477) (lf 950352989393338382) (lf 15638241477) (lf 15638241477))) (node (node (lf 114908697059469) (lf 3178821) (lf 792723698397610020) (lf 114908697059469)) (node (lf 1450033) (lf 819734300642934800) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769540) (lf 900822184887795764) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792429645) (lf 6567779555349635563528) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 88520954912905) (lf 3252619) (lf 1098971775351881770) (lf 88520954912905)) (node (lf 93091568025198314593222676) (lf 711652312329994264) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948559) (lf 954863184882860086) (lf 16174948559) (lf 16174948559)) (node (lf 16846315699) (lf 765699906978791436) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 10000343173) (lf 8523735103) (lf 828740400788733966) (lf 10000343173)) (node (lf 1892519) (lf 837764099630121004) (lf 1892519) (lf 1892519)) (node (lf 11658900736126696718380) (lf 927828389891833886) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 6241820749) (lf 1117002667073142856) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797105876965343236) (lf 3211559) (lf 792727003643379754) (lf 9887797105876965343236)) (node (lf 59927477723173) (lf 954876383787122766) (lf 59927477723173) (lf 59927477723173)) (node (lf 97926681079912863791333380) (lf 7084387488397454164012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 116009617293350) (lf 15638257863) (lf 15638257863))) (node (node (lf 1204243) (lf 3490125) (lf 9002839860469435924516) (lf 1204243)) (node (lf 16174686381) (lf 9150404794865009737744) (lf 16174686381) (lf 16174686381)) (node (lf 59928820162629) (lf 109959484866612) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218401956012) (lf 7674611221371986198536) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10671579275) (lf 734173610343907344) (lf 855780690384879664) (lf 10671579275)) (node (lf 135802505339063) (lf 954846689523826712) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 1080973874214535226) (lf 1744981) (lf 1744981)) (node (lf 136355885498580) (lf 8707601870102859120652) (lf 136355885498580) (lf 136355885498580)))) (node (node (node (lf 11208302727) (lf 3195139) (lf 6567779561946705330196) (lf 11208302727)) (node (lf 11879620745) (lf 139648916504628) (lf 11879620745) (lf 11879620745)) (node (lf 140200686117051) (lf 1080966175753977886) (lf 140200686117051) (lf 140200686117051)) (node (lf 942183) (lf 9372062994310682837068) (lf 942183) (lf 942183))) (node (node (lf 43432789811215) (lf 3244337) (lf 97867272781874) (lf 43432789811215)) (node (lf 792728653582860428) (lf 136350381604984) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893181639) (lf 1080973873275011116) (lf 13893181639) (lf 13893181639)) (node (lf 16175145191) (lf 1098976173398679602) (lf 16175145191) (lf 16175145191))) (node (node (lf 10182836929063844724740) (lf 3490135) (lf 765703200144965670) (lf 10182836929063844724740)) (node (lf 92487031319406406267060242) (lf 9371810759746200797200) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1062963875027697860) (lf 139654083887156) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194319) (lf 7674674271766769500168) (lf 16175194319) (lf 16175194319))) (node (node (lf 10551960982613777399822) (lf 131952335257616) (lf 8707691962986127622194) (lf 10551960982613777399822)) (node (lf 66524816023605) (lf 1080966175351324696) (lf 66524816023605) (lf 66524816023605)) (node (lf 680007) (lf 131953878597690) (lf 680007) (lf 680007)) (node (lf 17114783987) (lf 8707628891700623392780) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905641107641) (lf 882782497342455820) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 131954482806808) (lf 7674701319752812838968) (lf 106113677861009)) (node (lf 94905178124558541550665754) (lf 9371864807339775852568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 9150512907644345892928) (lf 8120901705) (lf 8120901705))) (node (node (lf 9740205143287027277828) (lf 3162383) (lf 7674647256766074994708) (lf 9740205143287027277828)) (node (lf 90068884532266470469812234) (lf 900825483422752832) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4362592317) (lf 9150512888952648220702) (lf 4362592317) (lf 4362592317)) (node (lf 1876069) (lf 1144050653250683000) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898505) (lf 3506491) (lf 1099008062188847212) (lf 44531361898505)) (node (lf 16040583339) (lf 1080950781651435536) (lf 16040583339) (lf 16040583339)) (node (lf 99135754527527676485877768) (lf 9372062976718496792620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 7010429355525432049672) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282224791) (lf 3244397) (lf 801734196187250730) (lf 12282224791)) (node (lf 33538930286613) (lf 1117024658647875600) (lf 33538930286613) (lf 33538930286613)) (node (lf 1071971074416656526) (lf 900819989354315830) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1085498367919390896) (lf 639588116927201292) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1089541) (lf 16846250171) (lf 87970460172302) (lf 1089541)) (node (lf 11611185285) (lf 954852741804097566) (lf 1071971067906097212) (lf 11611185285)) (node (lf 68723839311931) (lf 7084324430306089467934) (lf 68723839311931) (lf 68723839311931)) (node (lf 680011) (lf 918844283468480584) (lf 680011) (lf 680011))) (node (node (lf 11476770955) (lf 3408159) (lf 801730904363253796) (lf 11476770955)) (node (lf 24741897609229) (lf 131954818703432) (lf 24741897609229) (lf 24741897609229)) (node (lf 869299194036617376) (lf 900814488306352172) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676901) (lf 116009886548010) (lf 15906676901) (lf 15906676901))) (node (node (lf 88520417976457) (lf 3293509) (lf 8560081973902582349860) (lf 88520417976457)) (node (lf 167129056116752) (lf 918813493921480720) (lf 167129056116752) (lf 167129056116752)) (node (lf 8560262142083443769480) (lf 1116994970222805044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 110016824868412175078228012) (lf 8707601867903835865096) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 8707908131370195288106) (lf 6789122479188201341064)) (node (lf 34638441930791) (lf 6862963498122637312024) (lf 34638441930791) (lf 34638441930791)) (node (lf 16174948557) (lf 1144046258962284598) (lf 16174948557) (lf 16174948557)) (node (lf 64329148440629) (lf 882793497290637324) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 11074117765) (lf 140204578824383) (lf 1062927584633257998) (lf 11074117765)) (node (lf 127005875298439) (lf 131954482970668) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823350956091) (lf 86869740519454) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 1080977173957427276) (lf 1040479) (lf 1040479))) (node (node (lf 9887797121270329483268) (lf 3326247) (lf 936842191719497770) (lf 9887797121270329483268)) (node (lf 90673421238059478307651596) (lf 113262784905294) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125907840344261) (lf 1080966176693501996) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 950360687853895722) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403094675) (lf 3457359) (lf 1044925280483246116) (lf 10403094675)) (node (lf 132504104607889) (lf 7822257235954015617040) (lf 132504104607889) (lf 132504104607889)) (node (lf 100344237589254090412032012) (lf 1117004865827602484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648386740300103782) (lf 792708305234821128) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10805797013) (lf 79169333919760) (lf 1062946276330930224) (lf 10805797013)) (node (lf 9076653869361651925142) (lf 1143997876691959832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 1080976073237823546) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 6494001588452941152268) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355835527) (lf 3260675) (lf 7674584206371291693076) (lf 13355835527)) (node (lf 15637717129) (lf 918841538581725238) (lf 15637717129) (lf 15637717129)) (node (lf 12953575583) (lf 7379562407478526738462) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 9371900865823608832078) (lf 1892581) (lf 1892581))) (node (node (lf 9961593097067841052682) (lf 3227955) (lf 882806692772347960) (lf 9961593097067841052682)) (node (lf 1062944631225090188) (lf 139648916504700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893165191) (lf 1080976072298299436) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803301) (lf 127557509644348) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10268876947) (lf 3490139) (lf 801731997163995174) (lf 10268876947)) (node (lf 837769598262853778) (lf 900799098633388048) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1062963875027648652) (lf 7084387493895012302902) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718439) (lf 936823494652952584) (lf 17114718439) (lf 17114718439))) (node (node (lf 105014166282383) (lf 1116971880478695440) (lf 936846584397135922) (lf 105014166282383)) (node (lf 11511308765289750364184) (lf 7379562404179991855128) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 103367511432038938879508502) (lf 1144016568390221882) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 6789194529629104635916) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1335429) (lf 1121531563521802424) (lf 1071933684510588940) (lf 1335429)) (node (lf 352291) (lf 89620399226904) (lf 936853181466918972) (lf 352291)) (node (lf 138001528610995) (lf 9371873814539030609944) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 9150539929242110165056) (lf 14564368585) (lf 14564368585))) (node (node (lf 13490004101) (lf 3457297) (lf 8707691946493453205524) (lf 13490004101)) (node (lf 15772000427) (lf 927848738507571264) (lf 15772000427) (lf 15772000427)) (node (lf 35738222010417) (lf 9150539910550412492830) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258149) (lf 116007604027400) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398541) (lf 3277117) (lf 6567806592340562624548) (lf 44533509398541)) (node (lf 16040386703) (lf 774698304234946576) (lf 16040386703) (lf 16040386703)) (node (lf 110514274869385) (lf 900819985864507444) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 792721504474628104) (lf 16040943819) (lf 16040943819))) (node (node (lf 13745439023113) (lf 3244399) (lf 8707691958588081111082) (lf 13745439023113)) (node (lf 64325255864341) (lf 9372062961325334003728) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523156041) (lf 918834387863830582) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986913395) (lf 6493920523659648335884) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630585349) (lf 8389566573) (lf 738668408241160206) (lf 4630585349)) (node (lf 1368103) (lf 1116999920575774750) (lf 1099005860212703292) (lf 1368103)) (node (lf 35738221977645) (lf 9150359766565317345310) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584825608356753915930) (lf 927851482723237960) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13624270987) (lf 3522847) (lf 1062939682751217700) (lf 13624270987)) (node (lf 59926403964941) (lf 1144024267454660680) (lf 59926403964941) (lf 59926403964941)) (node (lf 1614019) (lf 94566321913900) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 950352990869733412) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114910844559501) (lf 3408201) (lf 801730897652367396) (lf 114910844559501)) (node (lf 1581233) (lf 1116971880478572560) (lf 1581233) (lf 1581233)) (node (lf 7181279307) (lf 954868679756480564) (lf 7181279307) (lf 7181279307)) (node (lf 130307900154029) (lf 747672308961034248) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269787) (lf 3375485) (lf 801737494722134064) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 1080958478769815576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948497) (lf 7527136375461634375738) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 6493992581253686394892) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221798021) (lf 140204243271870) (lf 765699907515662356) (lf 13221798021)) (node (lf 15637733541) (lf 112161125400628) (lf 15637733541) (lf 15637733541)) (node (lf 34638576148511) (lf 7527091324072197799966) (lf 34638576148511) (lf 34638576148511)) (node (lf 14497218720) (lf 1080980472492359756) (lf 14497218720) (lf 14497218720))) (node (node (lf 13758505101) (lf 3260715) (lf 801737501433020464) (lf 13758505101)) (node (lf 130304007577771) (lf 1117009268907638868) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172896167502018) (lf 7379562415175108132908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 950373881993625642) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 8707718976887310499876) (lf 7748434236364146507923)) (node (lf 32439150206995) (lf 9371783738148436525072) (lf 32439150206995) (lf 32439150206995)) (node (lf 114912724082829) (lf 113258019799092) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735787) (lf 8560081958509419560968) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 87971266199692) (lf 837748700024881168) (lf 8707718983484380266544) (lf 87971266199692)) (node (lf 1515577) (lf 9150404799263056248856) (lf 1515577) (lf 1515577)) (node (lf 1098997070630109380) (lf 9150512904345811009594) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986896951) (lf 6494019602851450667020) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1122313) (lf 3350935) (lf 6567806583544469602324) (lf 1122313)) (node (lf 15637880969) (lf 1144021519950659638) (lf 15637880969) (lf 15637880969)) (node (lf 140200551866551) (lf 1080969474288910366) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876131) (lf 1117005965608026190) (lf 1876131) (lf 1876131))) (node (node (lf 13892722831) (lf 3424565) (lf 107762877497404) (lf 13892722831)) (node (lf 11879669903) (lf 6715299469142098378768) (lf 11879669903) (lf 11879669903)) (node (lf 44535120453701) (lf 1080977171809943596) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241481) (lf 950373883738456132) (lf 15638241481) (lf 15638241481))) (node (node (lf 14295408773) (lf 3162467) (lf 936839987327369254) (lf 14295408773)) (node (lf 8929061901273685835922) (lf 9150503874056812068880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100948774286038799349235726) (lf 9150422830154240180278) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192107241) (lf 1098953083654209544) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 855771900802154638) (lf 79173159247888) (lf 1098976173398392882) (lf 855771900802154638)) (node (lf 136901614297241) (lf 1080969473886257176) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777815) (lf 1080973874617188416) (lf 1777815) (lf 1777815)) (node (lf 8121147449) (lf 8560081960708442816524) (lf 8121147449) (lf 8121147449))))) (node (node (node (node (lf 1335431) (lf 2056315) (lf 8781532961585907662860) (lf 1335431)) (node (lf 1400995) (lf 89620801290270) (lf 1098982770468175932) (lf 1400995)) (node (lf 138001260109995) (lf 1117024659184746520) (lf 138001260109995) (lf 138001260109995)) (node (lf 2040025) (lf 131954281250880) (lf 2040025) (lf 2040025))) (node (node (lf 7379382255801213173892) (lf 3293461) (lf 936830091722719252) (lf 7379382255801213173892)) (node (lf 15771984011) (lf 131954281570368) (lf 15771984011) (lf 15771984011)) (node (lf 11806208975238779568176) (lf 131951999549470) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 950352989259120652) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389090457605750792) (lf 3408193) (lf 7674611236765148987428) (lf 10035389090457605750792)) (node (lf 1071953479747289230) (lf 1080958478232944656) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 128107668906181) (lf 1116992771199516724) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 1062937482117349384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573028832560988180) (lf 3391859) (lf 936842186350624810) (lf 10330573028832560988180)) (node (lf 64324987297813) (lf 6862900447727854010392) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 927841587118587958) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846332147) (lf 7010429357724455305228) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 2483200005) (lf 68727329366077) (lf 8707628892800135020558) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 94568939159596) (lf 8707908142365311565886) (lf 10847144912192639614982)) (node (lf 11658630518499585720364) (lf 837756396002246686) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 2056395) (lf 9371900862525073948744) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 3260709) (lf 91270203015206) (lf 1155085)) (node (lf 33538393350157) (lf 131955087138892) (lf 33538393350157) (lf 33538393350157)) (node (lf 46734412161093) (lf 1080963977670213676) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 90166329311268) (lf 7047274535) (lf 7047274535))) (node (node (lf 7674566190327676371080) (lf 3375437) (lf 828752495416639524) (lf 7674566190327676371080)) (node (lf 16174817457) (lf 7084369458605781860368) (lf 16174817457) (lf 16174817457)) (node (lf 15772278987) (lf 918844280247222324) (lf 15772278987) (lf 15772278987)) (node (lf 130307497500845) (lf 6494019600652427411464) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269907) (lf 3359103) (lf 7231952435987167510576) (lf 1269907)) (node (lf 101717107957911) (lf 819738698689445912) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 9150449853951027707962) (lf 1745107) (lf 1745107)) (node (lf 136905641320661) (lf 7010501415318493364236) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2617368583) (lf 8523817025) (lf 936836693356052500) (lf 2617368583)) (node (lf 12416508041) (lf 16106676276) (lf 12416508041) (lf 12416508041)) (node (lf 11732696719620923932726) (lf 9371765731446508404766) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 843877) (lf 1117024662674407500) (lf 843877) (lf 843877))) (node (node (lf 7527046280383705464964) (lf 3440941) (lf 1044931881311469616) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 16107462780) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670172895966150788) (lf 1080969475228434476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196222757368004680) (lf 1098994318964588586) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 46732801122323) (lf 3359063) (lf 8707908128071660404772) (lf 46732801122323)) (node (lf 63225878437907) (lf 7822284257551779889168) (lf 63225878437907) (lf 63225878437907)) (node (lf 130306155323589) (lf 116556554731572) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192058063) (lf 801715504489578504) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10738630796) (lf 878307490117713936) (lf 8707908134668730171440) (lf 10738630796)) (node (lf 35737953558553) (lf 7379535382582227583000) (lf 35737953558553) (lf 35737953558553)) (node (lf 729171) (lf 9150539925943575281722) (lf 729171) (lf 729171)) (node (lf 16712130803) (lf 7010528436916257636364) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 40133315338245) (lf 3211529) (lf 6567833605142233874452) (lf 40133315338245)) (node (lf 1044936279761125512) (lf 131953878917178) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12819292319) (lf 9150485867354883948574) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 131955623428180) (lf 1892515) (lf 1892515))) (node (node (lf 13892706439) (lf 3408183) (lf 130852622024764) (lf 13892706439)) (node (lf 16040468647) (lf 9150269686876188377104) (lf 16040468647) (lf 16040468647)) (node (lf 57729259986953) (lf 1080980470344876076) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016073) (lf 7231754255613330292744) (lf 16712016073) (lf 16712016073))) (node (node (lf 3691192343) (lf 3342691) (lf 1098969576328626214) (lf 3691192343)) (node (lf 64325255864371) (lf 1080977169930895376) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858300559) (lf 7527136373262611120182) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074417) (lf 8560226073697495678984) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1319071) (lf 1144021517400522768) (lf 855785088431390776) (lf 1319071)) (node (lf 1116998273120780440) (lf 7527172385566955733016) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2023623) (lf 7600977398250670227520) (lf 2023623) (lf 2023623)) (node (lf 8121131065) (lf 6789203536828359393292) (lf 8121131065) (lf 8121131065)))))))
set_option maxRecDepth 524288 in
private def p34342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152c93a8f7ca5c70de47b7488780a61acc11a46cd8ba61754302852b097201bc2c486cd09e5110e22f8f550436221c788805325c608d435786b31f023e14976844312270b047b74443865a239443489131ede20fc22152f18e120a2a976c8871e22086c02992e3046a19cc7e086b31f0a117c7aa8f6f072212347b383bb1ef14b8e4438f1108be3d5410d82a325da3d1c9788f6704a609b49718f391efe0ea495e86bf1f8223443d088651f0a238c4c0869325ef0cb436d84890fe63c740d483fea5eb1d04979c70f0e221912978d2ed1e8e4af4468886511c63dbc151845f1eaa4bbe24b832ca57b0a8c22f92bd1ea94b8e7a382a308be4b8c7aa52ed910e3c440a8845f1eaa086c16d8f6f1f020a4c95f836f1f0a0e4441f8f6707e20eec7bc848d1b814bae19692d5918a26cc471424f8d1a00b4127868d005a1fbc957c19107a5221e22f8f55110e3d1c95682a305b608c47b78f81071e0e747b38f8504a609b43d08f391efe1afc34892af082a3de4246832d11ce21b44c286db0fe61f12957c7a104360dc41fa87c4a55b4ab43598f85073a3dba956c21b046a004c00a92ad06ea1a0415052ad843608d40278159083a0772443c45f1eaa086c956888725530aa41558f011f02013c96a4887a55e0ea495692b31f0a0e5c7b3826d1efe117c1298f391eaa086c44386730d5e1ad411992a906e63e047be854500461c242a5828b1e02234406f8865020a238c19748878d7e086c11a8015005e013c02b83731e023df434088870a8a152c3a48f80a567086c35987a1046a00541b952ad854608c49598f6704a609b479c8f7f0d7e4ab47c087090d220a2c46888651302262c36d925d0fe61ecc974cf850f421f12956c2a308be3d541728f6f1e024ab4973c8d110ca4b96471849b06594abe22f8f55255e0a8c9598f6725c7094c1368f391efe1afc11d88c710d2234c95ed2ad05163c0438482e51f014abe95792b31ecd4abe22f8f550436094c1368f391efe1afc11d88c710d2234c9568f01009e08d43578f810e120aac14552ad814a0aa4144445f84360ccc956845e9233231c3dec9b511a5117e1288f6f257a3de43de8f850d660ccc10d845f0802100c9578f6088bf3ce495e8f7925c63d1c1328f6709160ebc10a82f905ee3e0c78486c100be0904464886d1232211c22f52e3866609947b392bd1ef2122c79c87bd1f0a1acc10a821b080a4b74970c0a5056610fc14492d912214b7e10d8234a57b3dbc95e92df05ea3d1a96fc7bd1f0a1acc199821b05664b76780804f04694af61329299257a0ccc65647bd9e721ef41348f7e8f7b3dbc41c82651ece200434986bf0f7a1b6a962c4b700ae1ad426d49a1896e015c35a84dc8f7b0ccc1328f6710021a4c9628f110436260c43489a10f7a17247be80570d6a08d296dc8c5047521ce439889ea5b326cc46852c58666086c02992c525af3e0496ac6af04694b4e46392d1936a23b2967c1331e394b1696292cd9e024b2e0ea8f1ca58b4b141658f6ea59300241b152c580a60ccc1328f67043608d43598f85258a3dba963c5f707a54b1641f8391196d4b0e93981dc911b25cc44652c18c2e176a495c88b134e24aa95fc7a106e94af62528f1ca577263c95cc9a711794ade34d803f04594ad638e80bb05414ab69568f11256609947b352b3871e3dba958c6b3255f1e841ba801504694ab6029823504ca1acc7b392ab9f0a0e447b74a4b864e1b5c52582350d5e0c443c68cee910f02944438865118a234411d828907520d4c200836f1ec1221e44380cca5531a3c3578f810e120a2c39688d11366262a953c36f06e200543398234963b3c041938f090282042458e474b8c2a195a3a3c7470ce21d2a952c21700be08f2951c8932543270445652979c3a4a5c70f529f8bde22c44d68962a53b21845c8529b993a2e3c0738e709c9f1e843e44e2b90c2390a5bacf2d1ede0e647884b6b96d6393c5ba859716fd2dae5b58e2b0b3238ca94ccf6f09323d9a94bc85b10c2388294ac221037e070c1ba5293966e2e243db8b949c9f16742cd8e4ea5232cdc5e580831a894a3e1cd839f1e194a2e3fd928aa51b017435f823ca51720dc744528981761912943c7a10d4a1f0a942c0b70c894a0e32988510c7e162a4d7c9af1277267449d52818c3a16d432b527f8b7e1854302527d8c3e196293dc5a10a721632888c1bd03e1147e10a8213042e444228ac51f0a2a181293cc7150ee949de2148531905e20b434641c7838e00b2295c5310be614aa93ac4b70baa1ac426f47158e2e1c5432246258c4a06c2939c1bf038200b2938c62503651b8e4dd89548dc31b8c32f86e0a4df14d42a7526d8c3a169432a526b89ce1642934c4e70b4a1632933c82b10a949962d58654a4c714e42b3526190561e9c1ba525f8346108e45689c1114106d61fb8627036506be0da85f7035d1086211864308414976384872aa4b71aec3858750a4b31a943805257839207ca92ac353076d494e0bf8163034149462ff85f5013a14b2314c35308560e8a2f0c5bb0bc218a42e7524f837a07ca6c2d251249e36141ed8d3aa4a32fe45eb83d91795493e1f283df1a3d49360c081e4815b02b40588644a4971a14338924980a608d2923c217080a0a2a7e0c15106e53cae10982289dff3cac01d80351dfd3cae7e080311e55491634c86a122c1) (ReplayFast.packedGroup 6 0xbb438480ab051a3c244bdc8d5163a4a92005d3191ede08c4050802313963ce47a382171226086c74c82e51e02297c11d823d254a0ea40058f0906de0dcc0598401105a109c34087950f420a2418c8f8511aa3e0c436870b12f619b4349869d1efe3df44d292c50dfa1d0252fc9cb1e8e085c489845f1eaa086c46288c710ca21a447188d3257a0a3420084050e160dbc7bc8f8307760c647b38f09092e297a98ccf6f0142272c22f8f391e8e085c4898f550cca1afc1468f7f11a209b44328f67262f238c97753158e163e0a431c863001d4c3e41c844094bf042419549cb9396086c98786a9046a013c58b830d14be3de2980c7130e852c5e780891306ce117c7aa8f090282042458b4a5fa61e095c79c8a5f1ece244c22f8f5509224c02987c9cb14be244c1b3845f05020c2c9875311842a0eb41b049cb88be3d5452f8f671ede125c48989cb06120c3479c8f7926030cb496a92fe9397117c7aa8a5f1ece3dbc24b82d91e020b6c48983671e12050408489cb0656238c43288c526023ce412b830b0f1a2cd2980d2ff00be3de4980823c94bf244c22f8f5504a609b479c8f7f042a1afc52f931105b23dbc780830f06223de4784848d00be042411e88c51366238c195530d90ce003a52fc26d08be4c34200891306ce086c52f8cb30f1a1abc389823500260a8252fc26d08be3d547c1930d06ce0b6c16c8f6f1f021e347808a5f1ec2100c7bc830d1e1205040848b3494bf0d9c1368f7f08be3d5452f87050d2210041298f39042a244c10d9315085e12349718f790f2a0eec1b8531584da3dfc348891306ce117c7aa821b1a72221c1f8883f06e24c4e3d08f84a61b4c34136845f06ce4c4416d82930f1a34b2988c26d08be4c344898367261f1e44659530d84da3dfc1298f390d7e0854489845f1eaa0c44784805f047a231443288e3061e4c2e7bc93099ede123419653078d5e1d0a982c1ef1e394c0e10a823b047a0ecc02f8f79061a3c22489c45f1eaa244c151845f1eaa086c7b782bf25b94c06360830f1f054bfe10a83af047608e4360805f1f060c4478452fd8d761b6a97dd2d506614be625b92f78aca137a976c4b30d3a17242655249843649224d2c5590c8923ae4d988ea9157068c43dc87b115521ce43989a4a55b1eec2a292aca5c71c1435d872b0cda262c4d98976a5630c547bc52ad8b8e172426f8f7ca55301bc3024a4b896e137a039c0730c09221e395832d0d9a2632398c8890d9b26d447243678d9a0d9c200821b0e62292c7b388871ec2492c7c283972551492e10d92b094971cc436683670802086c52586b3046a005402992bf1e224bf47b04a4b84da3dfc39886cd06ce086c7c2924b1ec23dbc971839d1e8e292c788524b84da3dfc34982531e721afc39886cd06ce086c1ac835307163c4402982350d5e1ad47c08f7d0966292c7a38709047619b446389b512f1292e92580530d9a0d9c200821b054202bc97c8a4aa5533c440298151046a19cc1ba52a784364a9a398c6cd06ce086c3988f4725523d849568f671ede4b8e20084051ef20eec1b8836f0f4205447c2839d1e214ab69548f610d9a0d9c200821b1ede0e3c1c88f111f0a4aae0a892bea5531b3439883671e8e21de2038f6e8e6308bc15186cd06ce0b6c16c8f811ede3c0421992a91ec20e0c971838506a63c447b38f8504a609b49768f391efe1afc11d8691119e1cc443b8990a5531b341b3842b0802117c7aa821b25560544788839d071e3e147b387a104a609b41b88f391efe0ea495452ab8d9a0d9c215840108be3d5410d92bf06de3e141d483911ece094c1368f391efe4aa635f92a906591c964d988c48d9b086c10a821704323ce47a38f6104a63d9c3668f6f071e0e447888f8502a20a4c95f46cd842a3ce41298f6704323d8410b8f4704364ab47888053046a1acc9554443a5b20a3a1b3c4431ec20d9c9718f6686cf110c7b0845f1eaa094c1368f391efe1afc39292fb045e4bfc16d82d91ede3e041c183850d223c447c286cd06ce002c259866b047a3df4462927510ca15144c5872c8d9b19a41aa823b118a2194471898b065a10e4395436788be3d541368f7f1f021a447808f6f04a63ce435f8e99260208ec46288c710ca21a447192f711da25e4196832f07e60d9c336848d0212051c3828f791e1205e47c183c5078e1b32980c45f1eaa09b47bf8f810d22094c79c86bf07520ecc7bc92f710ca2314186823d00be3c2297bc8e313024bda97fd2fb1e8e4af446888650e4a117c7aa92e51edd4bee2218f6125f6014c78892fd87063dba97dc4431ec2086c11a86b31f0a0e147b752a991ce08ec58ec86d1191292e10d82350d6a3df43578f8108be3d54780856f0a96292c58e497f8cda21dc4bf472588be3d5410d82a30e4a4aa47a347258546117c7aa821b0e4a08d4489c6af12263e02392c725054609b422f8f55009e08cc78082c31f021c4c3c887428e4b0a8c1298f3908863d8410d8311061e3c247bc805f076608e446288c710ca21a4493898110ce23b44bc8725046a00bc027805700a63c047be8f11014612cc0a5800e8e4b09b47bf82531e721afc2218f610d1e1abc35a86b31f023df47c284b30f321b6c33683670f6a1c9400284caa5f30a8c22f8f550436004c05782351e021abc1618f80910f086c1be837f1e22221c7c252ed8a8a)) (q (ReplayFast.packedGroup 6 0x3e147be87a10f8a1f2c40685d51ece0e4c788481d80163cb440ac2130449198e45c800b1e5a00ec109822508be3dfc0058f2d06f609847b3445f9172002c796803b046b1a5c795400d80aa49d2005c45f1eaa244c4e58f47042e002c1298f67001a3dbc24b82351ef2101433192bc846b117c7aa800b04a63d9c7b78497001a095c7bf89cb1e8e085c489821b046a3c041728f810e121a44443832d107e238c7c2886511a24c6495e8f6108020f243d08370846b117c7aa800b04a63d9c7b7849713963d1c48980a50cc6002c4e58f47042e244c146870b062a3e0a006c00b13963d1c10d800d0e121c2c7c08f830d5e08d40278317162d19ae40a85f51039198e43688d0801b00347b74367865a1b6c1b2c8e7039b269c4c241cb8e1a1d0a01cc1cd039600b2006c45f1eaa002c1298f67092e272c7a3891306ce32b40068f61080e32ac2318420801b117c7aa800b04a63d9c24b89cb1e8e085c4898367001a3de4202828b0486234495988651f0a2444987400d92260d9c964400b93963d1c10b891306ce117c7aa8e9b1e7200e41eb826d1efe1afc006835106ca3dbc335848d1ef20eec0058ca9254e100423c847b051630ac65c88d303021f6c43483b7118e24049528879116207a2005cf6f1226272c7a38f39007209b47bf86bf06ca4c5c432898b13020034118800b05ca3e04348872b0db620fc3f992e880173dbc22f8f550cd63c742468f791226272c7a38f39007209b47bf86bf06ca4c5c43288e30016085c78080a5051a234c43488c7132a08f495280591e1207bc3318f83065e1d4408285710205198e79c803904da3dfc35f89cb1e8e117c10b891306ca3c04052828d11a621a446392a51e123d547b7866b091a198a335c91313963d1c79c845f007209b47bf86bf06ca4c5c43288e3263d198e18c8f7886cb117c48983671eaa0d943318f790cd61254656466b86ce00e40068365122609b47bf83fb07e232d495987fb1f090d964e58f470e163e0c3848f810cd6003479c803904da3dfc35f821705ca3dbc78080a506ca3de418c8f0900be4a944638a5f10d2051c0a8886726490d964e5845f1e8e085c1b38f55080a1234970400d9e7200e41368f7f0d7e272c7a382171ec200344698869118e08ec95283b31e123de41b28f611e72272c7a3821708be00e41368f7f0d7e00344698869118e08ec1d98f79254a3c2411e8059132a234443288e30016244c7aa83191f060cbc3a881050ae24c14081400d9e7200e41368f7f0d7e272c7a3891306ce21dc006466393963d1c10d87090e163e047c186af26410d9618c9314801b085c14582890cd2001c006823d25a60d9201cc9cb08be3ce47a382171ece0a04354931d00723d841d6823b118e21a446988ed2632272c7a3821712260d9c10d92491e22052c1b18669051a029496e4287880a3dba01ccf671e7200e47bc83af08be3d5424889cb1e8e085c98e823b118a219448986628073117c14086a9043600e41439321846a0c640278b16a5934b2465642879f06117c7aa89cb1ece0a1c4898f471e724c74385886d262f085c46288d1047a001c14652c988d2118c953428788be12747aa4039a63a3d9c4e5845f1e723d1c10b89131eaa00e47c1870b050e08f4003932105190a1e489845f262e3d5201cd31d08be3d9c4e58f391e8e085c48983671eaa00e41d4823b118e21a446983191e12029c14687091f020b947b78f010282125c0848469165500e64e58f47042e4c9c95e8039050e4c8a01cc21b1396117c7a38217264e4af4200836f02a23c447b389131eaa0a343848f8105ca3dbc7808039092e4b241958731018922264da8888a593117c7aa810925914c9e98e89cb1e723d1c4698869118e4a94964531d88be3d9c79c8f550cca1b047c1931d075e3de4991932191a221944719321092e3dba992c00f00723c42991c9cb1e8e085c489828d014e4b22990c45f12264c7e1968f54a63b3ce422f8f6713963d1c10b89131eaa4c740038239262f231443293171edd4c7679c86c11f0619947b389cb08be3d1c10b89131eaa0a3446888d310ca21a447188c70472017c78483191ef24c6e248832c90db2194331c8e30659002e98d886d0cc63d8400580230026272c79c8f47042e086c1368f7f046a1afc339823b07520dca98dc0130436002c22f82810d5208d296bcf8325930c64784486d8016028400989cb1e8e085c489821b10d9198e00580a10026272c7a382171226086c331886d918e21a4469828d0e124b5a331c0a10cc6002c00989cb08be3ce47a3821712260d9c7aa821b047608f495283a9076600247848f7901f20c647c1870b051a234446988d510ca21a443688e3132a23bc196874f0912210c243840106ca1e6411a86b31f09198e4e58f391e8e085c48983670cca199c35f828d1efe234c46a826d10d221b47b388c711de4b22005c9cb1e723d1c10b836700163d8498c88d311aa21a443688c711de198c33386bf1efe09b47b392c9875a4b2411c46639396117c0058f612632235443688ef11a621a44ca88c711a221944c088e31e723d1c10b891306ce3d5411d823d254a0ea41d683b300123c247b38f7901f209b418c8f7f1f061c2c3a7832d10861224243840106ca198c42f86daa633272c7a3821710ee4af2005c0a11396117c79c8f47042e244c98c800b1f02) (ReplayFast.packedGroup 6 0x22e445e89b3134e2314468898f259626147808f47254e3a6c7be856f0a96336465882f908723e0c382872e9d37015474d83f302f13a6e7b7800b1e5a3e0416385d51f0a0e6c74d52a780163cb410980cd07523dbc7c082c7051e22e44d988d1077a3ce41dd8f79118a26147a382930f714976332824086db00ec966428f9ede002c79682c70d36084c9658f01007608a2066c00b1e5a03347c0828f058e3dba147cf6f00163cb41478f01007603347c0836d125e3e1434f87b90802084c96d883f24b90a3e0668f8100163cb41b6892f1f0a1a7c3dc840104263dbc96d883f24ba03347c081b5254e0b547a3870906da24bc7c28f6f25b6002c796869f0f7210041098003051e23544d388bd044d4a9e0668f8106da24bc7c28f6f25b63a6e41f8cb6888b4b6445c40cd8f7211140e180cc925f08843d08372888b0db4221c2210f4e0dca066c1b500163cb474c84430a8a26942208f7d1e021a8402184451072033244fc973125d20e60058f2d058a3dba066c00b1e5a084c06692a71115111605280a31e8e0bdc784444386da1ee420081b500163cb4109889f05460b5c1718f6f1e8e3c0401d80a508863a6c147870325923dfc95688bd134e245441c844525b708840058f2d07364c4c1b948398e821aac41c8f84a5931a8c3a04e9b80163cb401d88d5134e22f49568e9b1efd110e16b8f4705c63c04052800b1e5a00ec15182130f0a1dec7bf8f83255a1c2c22188b8a57b1c9445c52b780163cb4109830325634c5414552ad801608d4796525d845a22f44d389150889227e1b6822106e6137e33986810e910db6011801502aa0db47b782a30f7206d40058f2d1d320b1415682c71e023d1c7c0841f0882037c1a0874688831574322436d8016054478887b906da05540a3802b002a10040da82211ede2dd42208f8109be3e14355800b1e5a00fc10987c50f9620342e38f7f02d61a5c44f822d12e6230226fc00b1e5a00fc109869f045a22f445f89a71332245444e816b02ce10fc2e385c909be06542448f7d0e1e0ffc35684dd0d1a188c13984e90a5d11060a8800b16ea3cb41098f11256e22f44d38915131e3dbc0058f2d0d361ee4200883d088249742478f47082a3de2953c9a7117a08a2923c0a71f060c1478444df9d32171c2e48f7d0d5a137a78ec4a71e391ee60da87b9195709cc7bf49cb8d4a1f123dccf6f139608840058cab06e20dbc3d081511f0a3c445ba87fb0f7132ae0058f2d0d2e272c1d483bd1e721afc65588b91366491a655c00b1e5a084c1138cab0451491e0058f2d04264b6a74dc273036932ae110800b1e5a00fc7888151257e3dbc1cd8f84962f156c32249cb80163cb411081b513963d1c1568f6e93973dbc0058f2d058a0b1c4e58f0094bf0b1415682c71e023d1c4e5cf81015e1c4c43449a380be09024c2c40505160a243328007048121a616a82a08f731e540058f2d04261a7c01f822d117e26644d188390f710a1e25985c9099106d67aa828710d23d1c0da8f6e90d33d54143800b1e5a0c1c7bc8f6f057221a228ac44d089630f20dac00b1e5a0a940da88b91366234428a80a71e120c5c1898f831ef2244e385924690d306d4246866391761b34196451580163cb415c8213051a21a4385840525623e0a143cf55050e26cc45c8f6f036b08840058f2d04260ae44338f850f42198c28a8f810d36089c1148b75005e010c01d8fc102a23df478086b10baa05e43e481d50369145611087a10cc6002c79682131d321aac488822504522dd435086971f823df47bf83c1096e01542ea851509b92446355800b1e5a00bc021803f00763df47888f01096e175497b486784261a7c1cd8226850f3ce47aa8867050d221e382872a90cf2344462800b1e5a084c1d4886704721994360800700be3e0c7848911051a221a488c00b1e5a0a94443c3111e8d0a1e79c8f550442002c796828706de0dcc3d08f8510f2002c796869f0802084c43b8f47082a3de47b7848d0736089c45e89a7122a4c3a43bc8d1118a0a2c1448665000e08f2143c8d11eaa08840058f2d0426008c00a802b028e05540a88f11007e0a1c43b83710ce61a043ca87a70f423e1434f839f045622f445f89a71332263c44e89a3110e3dbc0058f2d073e1a7c4888f81107e4ab4397491180163cb41cf803f1d3205ac2e385c91efa137e4d284de910f002c79682a3054a0a847a3487780163cb443b887985723dba43bc40100163cb4788803f04260a2c7a384151ef23dbc5ba848d10da0892143c00b1e5a0544788803f11a2231479c8f5504261984332823d000e017c7848287080221a47a384151ef23dbc5ba82b9091a08ac436c8bd134e245421f486984260a94144428782a23c440118f5504420dc43d08f8500163cb41cf800b1e5a00fc1098661045622ec4da88e50e0621a47a3870b054a3e0c1448319050e3de2434c30d05423de4151930890cf002c796821307520ef411d8f3888bf02940058f2d0076084c45c845f051a19847954663877e054c1b9445f88be3ce44698869118e22e40058f2d00763de43318f810d363caa432c6a510c9198e0058f2d0426198c7c286ab1e56197c34b823b1efe0ecc1d78f611ece21963d0880d0f89207630b86048cc7002c796869f1e55117e45c800b1e5a00ec22f8f7f0cc63d8440e8f2b00163cb4347869f0d42))) (q (q (ReplayFast.packedGroup 6 0x21b632f8213119208ea334c1b50cd2002c796866306561a5c7bf80e104ba0c92334c6630656197c0da8f79019a3d840058f2d04260be417f83051e8e3ce478484090766017c053824112320a42331c1b51ef203347b0800b1e5a084c3818665088a3ce41d986691f060be418286631e8e3c247c0840900be029c355877b0482231c4da88d3051220e615187428cd303347b081b51ef219a42018f6e8cd3002c7968213088a3ce433280cd1ec206d47bc83b30e163d1c17b8f0900be090446389b511da19a41128360888b0bcc17f93151e8d0cae0da8f79019a3d84195844507660eac79c872f84b23d9a222c1b51ef203347b0800b1e5a084c2228f8305f20bfc1828f471e723c24204805f014e0a4446a89a7119208e2222c6c10d763ce412e8f7e86570cac7c08663088a3e0a331c1b51ef203347b0800b1e5a084c17c82ff060a3d1c79c8f090cc60ecc02f88d5163a0902222c32b1f0206d47bc80cd1ec2002c7968213088a26d446986631e8e0bdc1798f091e72017c1d982410e5b23244d3899706d9198e109840905624bc2222c1b51ef226541b6c8470e9d0cae48881b51ef203347b0800b1e5a084c7b7838106560ab47a382f705e63c2479c805f0766263a195c0cd1ec2002c7968381036a3de42018213045a22e44d988c511a20a2c9418f471e720bdc1d989a31e110c561208007052106d60668f6100163cb410981b51e720bec183831506263d547a38f831e120a94385886711aa236c4d3891b117a2644923838707120dec7888f851ece0cac34786a10d2e3df47bf85d5101a1f32195c0cd1ec2002c796924707123e141c38f11042608a4017804312223df47c092750a8a1cb20dacf6f06563d1c0668f6100163cb41c082ad065606d47a3432b819a3d840058f2d05ea0c3c7aa8f830d824c0c46289b3117221e40668f6100163cb4923822587023dba0dad247117226cc0058f2d0e5e111496b40cd819a002c0da827906563de41128cab06da491c45c89b311a2002c7968213060e0c5418989851e8d0db60da8f55001621e4796432b819a3d9c0da8f5509220894655800b1e5a088410986631e8e0c24784832b1e021b347c0869b057a0cb41b6822686570894655800b1e5a06d41958f548d9b1c4c05782dd0541198e0668f67036a3d5424882251956002c79682a50cc6491a195c2bb0212491c195836d8d9a22ea112c0cd1ece002c79681b51eaa10041b68f7909223dbc1c682b910da0892147c3af0d820a3a3dcc6ab0e9108960668f6700163cb41c6822486db10040668f6700163cb40da8f55042610547a38f6f054a0e3411288b91366234495880cd1ece002c79681b51eaa3dbc1c68f47054a089445c89b304260c5443b8f38836b08841b681b514be3dba0dac1b505ea3d1c7b7836d1956089445c89b311a206d4181931500163cb41098301051a029c784436d836a03347b3800b1e5a100420a8f471ede0e341568225117226cc46892b6836b3a6c78e88391e02002c7968e9903863dbc16382ad1f023d1c20f8441259e3c7441c8f0106da03347b3800b1e5a084c0578f6f01be0e3401780511efa1a843dc81b49e3b0cdc78e528385e6244c7a35247844a3dba78ecf7906da03347b3800b1e5a3dbc1c6848b19593a6e7bc836d019a3d9c1108cab1ede122c52f8225117226cc4628337198e10140da8f4699631c3c2204a5f8016297c7964cab819a3d9c0058f2d07260e547888f8516eb0884955472f8e161cba4c2cf831e12219e385891488bf08841b7436d90ce3ce417e8f0906da3d1c05388671e7203347b3800b1e5a3dbc1c682fb08bd08960058f2d0426089222fc2a300163cb41098f79080a0a2446a88d1134e26cc45e845f044e3c0434d82e31f01219e1b68f47054603347b3800b1e5a219c1808f09088a0e347b7444580be084c4c2823d0cbe199411384451229261610988c5118e26cc4da88b911a6089c330891490cf002c79682a304263de41d78f6f071a26144d988b9044b089c43382250d363e144888f80934b17cc2fa9282922f266448b4915814e0a32397c6c1262d111e3f286230dfe20621b6c2d51e023dbc15182d71f0220f40058f2d04261a6c01d80cd1ece3dbc1c6822d117a269c48a9299088d0a3e109823a836b0bcc17a8f3925fe3de2066c1b51e3a03341de8f3907763de41d481b500163cb4109828f1e222dd401f836d1e8e1cbc17c82f71f063c24360805f131f09043dcc8c5136622e4115472f80163cb434b8caa86db002c7968f11007e3dbc10982ad130a26cc45c89a4851f3dbc06683bd1e720eec7bc83a9036a002c7968213051e0db415182d705c63d1c78089851366117a1b6c28f1ede1ee40058f2d1d321cbc7be898f1e8e0ab474c81b50f720a3c3978f7d131e3d1c06683bd1e720eec7bc8f6f0752002c7968213130a26cc45c836d134b4ab4655436d80160db4796498f8d5a107420f8713134a1d22397cf6f019a0ef479c83bb1ef20ea40058f2d04261a84021872f1e8e0ab44c788b91366261646288d11309263e0058f2b1e59244e0058f2d055a084c489924705111cbe06683bd1e720ea40da872f10724b32397c00b1e5a010c350821305f20bdc7c18f090d82017c12088c5136622e4114428f9ede03341de8f3907763de43dc8369075206d40058f2d04263e0434d82c7051e) (ReplayFast.packedGroup 6 0x8b6109822c8aef19342bb45cf8b76173a2e5c5bb0b9507ae32881ea83c719440f141e98ca207a2424c64f109115ee326857a8aeb19342ba45798c9a15e2115c213045523ee49288fa92d325d44b4493392ea24ca435c9a710d522064d3888092d726d44b54977936a4c32494c9b51251226e4da889a917726d445d4973936a26324a2c99d1289225e4ce889692c326b44b048f7935a23da3cdc9bb0f3525964dd8964928326ec4a048f5937623d246ec9bb11b9259e4e0896692132704484491b9236266a4b8c91b131124c648d893089cb25cc272489192e62242441c973110524164cc8904913b266444e466d936619b2431c9b310c525be4d98992911f26cc447479b933e1e6a336c9770cd925b64be866c92d725e4336463792e218da4b4c96f0c6d259e4b5863692cb25b431b45ef92ca17ba4b1c9690bdd25864b185ee9267259c2f7487592c217ba272c93309c9003e43a800e90df21bc007486b90d6003a9a4c6bf047f085411f53478302079632881e4a68b008c1ba531d8c4e4c72941c211250511ce0fe847286df08841b746d38b7e1b4a976c04125d9219e10b8866888f0fd422353438d66393a95fc221257d4986110926089af12dc26b44dd896e13723d4c5c30f51055e2e281568bbb16fc2ee45d98b7e17622a1c4bb0a85136625b84d889b712dc26d44f3897213ca150c21f05410dd6110837486ef08841bb437384420dca1b8c22106e13f061108fc0a6531874994446b83fa11aa7aac7e71ea91b3610f86cca56b087c95a52658c3a49929a0c539267f1d9c2c5533d84164a0a99dc1ff034605f4617533990261eac1eb88c502c632b299bc4e3097e143299ac1e30c6615da999c01d02f14cc698c850ca65f14e42b548a98fd622a298bc163262d4cb61cb839f227d4cae48588aea65316ac32b494792ea251a993c4e324de1434468c8d112814c96469850aa64714e4990c5a10acd4c7e328817d03c94c5645281a292734c546854923935a24e245ac8b51246127a98ec7e507ee206a98cc5e5126917362dd85cca62f1ed4462531590be341a989c4e30a1d4c3e2f28892a617138c66d48178fca0fdc40b53098fc2205a438c00f12e621c2982c17d033d4936328845d24994c0e49d88a692b725d44ad4899924a2262980c19b25ff229444a4949914217964e08948834b217c592419b834a17940cd52f790263d5437752f1914a2482368c5bf0da14ba63b28854a5c31f8442943cd8a7219121e5c3cb0c060f3296ec5bb0f62173a079c0f302854b062df92c0a5b70edc96bc40f11fe242e4dd890aa5a716ec25f85caa59f011406f48fd938223f2966c6210cb14b2e3b592b0a593228495bc4e312bf27044af85eea5631f9c3f5868ca55b16cc955c61d0ca94a9e0ac81d8929f26744a752998106068a92ac7d507ba4952941c5b70cb5495e23e925692af14c44ab446b837a11aa93ac5c30c89255e23a8425084e0dac4ab525d8b5e1952923c5ed03393e0e041819c9f03119492b48b7924a22da7bfd0ed22020e548594f7d91620edc480c9ad120122964d688a49ef31f8c3ef868c9ecf17bc45089c112bd11ce239924e9ec320a4413868c9eab170c41387a89e8f20ac23e88588bb716fc2ed4f398d461d0a2ebc5bf0bad3cb6105865884831c343bb824086df05441b74f1d8846067a788c17d11dd3c062428e9b8eca215a43cc4eb0c091bbe37788789d331b5c655c3d71035297e3b5876f0d1926fe041850c8ebb0d4c8f547578eae1d74346446b88d6063c0f94955840e49f2456c3e51159231630685bb1189248e4ba8922915b16ec306817d02c6067c45088a3138226ec456895503ca18b42e749b98c461be440d49a38c3e24da4c8c9c1137d263e0ba81d8930b068c1c7819c92af0a743464937841a196218ac4770629244e0dc88230ca206041a98457081e242c4dd88af03c905be0b9816f00592446273852e91e326ec4dc48ef8ca211340dc81e491db0d4c1d148d78a22234e4aa88d1937624da464c9ad12ad23162e7819f117b25544dd88a291531b1442848798fc21b9434688290eae214243bc975116921b645689c112391cbe30c88168453010c11446d38c2e1762368c4cd0bb119a61f586130345198e2a09268888b02241b0c8c5136621f2195c6d30da2181218ac82b0fda214a0dac6930ff61b6a066c6810d0a05541ba400580163cb40028f5510f203340028f55248e22ec4da88e5036a4c2a112c975115103360668f610016089479642418d461d12002c1b51ef203347b0800b1e5a084c1958f8507121a7c3cc831508123d1c17b82f305f23c2479c8f8300be0ecc3608241118a231c4d989b5117223b41b1800504550c560668f6106563e143cc800b1e5a0e240da8f790426198c7a383151e720bf42228f09014e0a4446a89a711de0d841d5872e862b198c7a380cd1ec20cac7c2879900163cb41c481b51ef2084c1d9836111e2266446588d70cd23c241828f830e161b0418a4669814e017c92e82908cc703347b0832b1f0a1e640058f2d071206d47bc821305ee0bcc17c8f091e723e0c1d9805f0d820d8496982408657002c796866306561a3c34d86971f023dfc3c2866905ae4c02334c663065606d47bc80cd1ec2002c7968f470cd23c2417e8f3910ee0ecc46a89a710d921de0da8f79019a3d8420489131edd)) (q (ReplayFast.packedGroup 6 0x1ff446b87b50f66378492a8e7f12064ab41128e3d2837020c66e48d78ff61ff46af87b11aca0834956865b11ae351a9c5cbcb1ad2347c6b5860d02fe192432787db1ac64ab46a2938b041a196a9c5c5bb0b5e169c6a78d55097e138c9c554199a3e1ec4690541797d210cc5eb835323ed50565f6885b17d135863de88e491af16542d7808311ae35426afcd5d1ac2216c6af53d983864f62a09c4d302ee1b4aa08c6230df2149a9ffc17f0f6e4ffaa07d37508464e62a06c36b0f95502e009809ea81318249b25407816a00b2007c97f00f2003a983c713260d501610684f6a8071e1c32a54018b4e1d9c3c853ff87b623129fec19d130a068c1be840ea7f7058c1ed819ea7f3067c1db88fd11414fde25d8644a7eb13e440253f38eca499a9f8c4710ee6215a9f7d2a127314fb63628f60a7d7214c42b9309103620a441386c50d4a1a329f4cf6110a14f9e35793e5809e4b7a9f1c24304f51bde37686f70d194f861228278a7bf1aac9eec70d0d194f6e19b84a8a7b320ac212539781ce4e5c2bc53d78dfe206a9eac29d084d4f4e073811aa7a3039c0f14cdf8372337a658c53b0ad2159c0e88cb08edb24c446144f789ee188432c820709ed1da63b687690d194f3e35684daa79b13cc30253cb81ce4dca2a9c5cb26c2154a9e4c64724de4d842e553c79046259a9ced39d03c54f1635884d6a7871bf42d9852ea78322dc4d853bf8f3e1f129dec82b10b14eee58d81dca773139c2c553b78a6a259a9dac05109b14ece02893b18d6213729d7c4e30ae94eb63f093ab8c4e1bec1fe881a8ad71bec1fe866a81fb1374356856a81f303e407e802ca75349cc0ec497989c625e2931c5a324c54e9e3f0881aa74b1f844284099813206ca9d1c36b0f514e8637a868ca73f1ad4525539d8bda15da9cdc4bd0a594e6622b81b9268d4e5e31981e2a72b1c343a2535f80ce09ea9abc5ff0b25494e24181f299c71bec33548d7897e191c46b85cc99bf116c98f4cdd82fe0f6c0d04b1b80a2136a27bcb1b0b2a13dc32d4b1b89ee2c6c303865896372c6c66e84f719af185432c4cad82fa039c0ce8c2f914a4dfa5d8c0ab01bd2c6e67184f726be2c6c5d8864919be335c65681630f6e3364929895902fa4d5c44b8c2f01c2046c0de80bf03b54e4e30181f299af13dc9af8b1b1762020c66b93558b664d529c8c4e301ce4e449bf5253a4a6173a9c8c9230a1d4e060b1925319b1491e288850f0b92491a383c70710e1336e30e865899b319240b187b70b9d13de6718bb12722335c308935f1636020c66f84f70b2a336466e86530b4e07fc66d8c2f09c6039c0be937f12462294286819d261712f40ac85d899c317b40d14cd98c924c2c67087b117624e4466b861119be13dc2ca935f163616bc2d381ff19b2336c61784bf09c6039c0be85cb11924dfa985c64919be1bec2dd8bb12722335c30884f70b2a4d7c58d86530b4e07fc9858cdb185e1f3c32684e301ce05f49c0539199be16cc27b537d8096027a9a9c6170f8213442eb4907a6a6241a985cbb12616206c0bf937ca71b018c04f497981ce25e29c2c47d268320ac429533b90a62144224874d03d215e499cc94f116521e60358878a6172ec499c881a99cb058c4624cc7917a066a65dc0ad01bd1d662f7893b0a1d14fe29f87590b1525ce93789450bdd1fde4b9898289ef338c9af8b1b17624d9c6708613271a335c04184f719b2167432586550c2a33743d884bf2706172c401895d10f64cea27bcbb126be2c6c9c68cd70106337c9b38ce10c2607fc617817d0ca2338c42d865519ca17cc30a938519ba16ec32487b1261632ec18a8cc7104606e40f188af116222cc3718965114a225c2e58533034612f43fb856912c202fc27b811aa617184c0be86510faa4dd4450895f26824c2a9c2c0e127094e3e20f8644a71b4ab466f538b90ea1b8c2e55389808e027a9c3c0450ad14e160738cdb0a721dcc2c753838a22234c2e5453d81a614f29c0c96126ff22c44a68978a6fb0fd465d537b808a037c00d809ea6f31c542c38542a6ef05fc1ed81a28a7b14f42b4537582fe0f8c0d1537389c615da9b8c6db26df25ac4c1536d809613629b5c6ab0e854da629d8644931306444c453678c3e19529b2c4bf0b9a4d8e2a69361928a2562992c647097e4c942e6535fa69616dc66f48d18a1623442a6535d8c3e3cb29adc189005926b631186ff135a14b29acc4bf22054d5e0bd817d222230ba9aac61d0cb94d4e4b886daa6a31ac426d534f8f561c8442047cd8a72162a3e3c7cd0ce61f1a9a6c61f0cb94d2e105865aa66b14d42bb532d8c6615da986c18902ad25b64af895290e321c44b644e589ca25b2957c6a709b5494e45e819c9383090c19149bb84924aba4dac6150ca926ce02b86b525bd15d629a8574935b17fc40c49a780aa136a4cfc8bd0b9926762aa864493371a9c26b4999808e012c2ec499380d218124c6c4d50bad26260c5802c92fb15342ba85e5127d25e63269334915b1944456436d8d760db2314c3d90c5125d63069252924b0e7499642298d4208a2443c691110d21a610f8868922b085448a41e78ca2079a11cc21504710d8e10c8362847b085411e423b842a08ea146c21705190a2610b82888517085c1454291842e0a42263c4b3098d132625984c8899712cc26545d18b761742113c213044d) (q (ReplayFast.packedGroup 6 0x6fc2a186448e0f059462d84131a3236cc1fd83f10e0e312463283530f8e3264486c7b30faf10cc0ec91f7037e117a383cc5b030205943ea84131b660f5c66d87d71b8a1c1c6a048ed90ee240a3ebc6590c0e059462d84131b660fe43eb8b331a562f1c041940e8faf1964303865b0b2a316c0c08165082636cc1fc87d717ca2d3c041937511424a842f289791baa50746ee47d798b606040b287d507ae1c1e1a981b908ae0edc4818877268d059662d84131a3236cc1fd83f902ca35746ef8c19192e336c32c8e3b0c0e1c1c5c49399010622c445293768e0f0fec0b283d707f2104c68c8c5b1aba36cc6ef87071abe3a12383cc9708ae06e41a98c19286a1f6c1db890310ee4c7a0b2c3fb07f2104c62d8165179618346d98d2f1a320f5c66d87d725061c1a3ebcc4d179650d4948925f27311c1e1fc83fb0826316c6b181659a3236cc1eb87c702ca058c30687070f6e37ac66e8ca28e0f0f5c6d98d191b6205921dad0930743117c0df81d882cb16eca1a8a1314222fa45d28c2506a606e422b86510c921edc4118433081e2434487890911ee240443b8969136e23b41d083b5076e07ac420816502be1f5c3ee80a900be1a6c3834c5b87e20fec68b8da507f22f5c68f8163082634641eb8c5a9a2f0fc468b8d1b08e236a442d8da69a370fc4256834b1b4534660de81d89a2f104c6d983fb07e2368466d81df1a2e506405f860b1a36346435e8d1c9a37196c2ca84bf2792346ca0e8d1c9b67070c0ec45538c8e12fc2a94da18f6a104c1fd83f907e21f1c6d08db117b136863da83f907e236845e88db182c6418a6d0c7b508664402209c20d0825366622b925491f7060432887d50f6619242e7895d11f623b45f384ff1b8d231632488c49b2b04348194d5f869226c266ec1b908ae30760c08f1d268d270e27194368827104c19b89b188e212b24bac2a1062223fe414885891af4ae444547fd9b4223b2239c1fd288611ca209d42502b20fec1fc83f107ae104c3fe8deb1d1e3a0c6d88c251ad20d4c22c860d0fb605fc9fc47fd86de05641eb88ff0ffa235c6ae48ffa3f62f2a3fec64902b218343fe87b7106e358c106865b26aa1af4a0e85951a8a353c4d88d548ffb05641eb8d952715104ea1283f902b20fec1f883d7041a1ff432c86070826216c4e1864912ea173c5ed8959127623fa4e1c85b1abe337460e497590b6083432c861d0c0e19249ff85cf12ba23ec43d88ed1b9a50546f48975267a270a209c3f9041a196430e860707e20feca1281590ffa1f1c1b783d7288a37bc2098e87185236cc6b68e4b02fe0d4c77384fe88270fe410686590c3a0fc41fd942502b21ff43e393331b32104c6d68d8f267a2d249c4941a88270fc41fc942507f61f1c0ac87fd1b320f5c10686590c0e18746f78825288a0dbc2098d5f06a643aa6ccc20d0cb218741b78d991842015435e84d88827193c1eb817f082613fc6a34defa88a35e46f78beb1b9637840bf864f09fd51163ea87d31b65510e2fb8658a87b50f4a22944323060b147eb5445854a0aec15c8fdca8870ab41578ff0a87b50f48938fb705664452a1ed43d1f6a0afc88d5441854a0af415c91a2a87f0ab415891cea87b0aa41538fbca87705340c95439a3a63ff4159918aa667004499953f580a64d9635992de8ba3004c011817889ff16ec2e8895312ba1b8c4af887b1356068427f8804936314d49b245e182fa3c7498f45d18b7617842e894390342228443d895f13624fd2a1cc4fb0a0e257c4d48804a86f020c6565435830205fc5d2541f8c8e173aa0bc6b30f914d86323855126c2173a857d41f282e0e1485754338d5e0b9496f543182fe4952a17c17f033d507e880941f21d5316e5eb8da518b636c2a16c4bf0b9950ae3da8b38a84b0834a1254298f4a3f02a13c7a11f81509623183370959506e0418f20a7ff216c3d8941b179d316e32487b727fe23140be8c5aa84719249ff5421897e4f22a0fc381217142be1cd90aea82f505c873541d8b4e196aa0bc38921654cde149842685330a6434651fb8f8e30643db94169bc701340bc4da192b623e26cccc1b179a2fac5ec8353184247ec106865b255a16bc60284bf18193376309885b1d0236a46f192ad250623b471f8b8d11f2020c1128cdc9387020c5ab48ff9b5e4ab4941820d0cb636445a585950b5e169c0418d99266e3682209c17f0b76184c1eb941f0b9e174431686470826379c6e9879b841a1af62d7865a882712cc32787d507ae0d4c22c941d11fe240c47e890111ea242c3cd89331352270c8fb83a508262014424843104261a8438586bd045225fc461541f8c9e1f540bf85bb0c26254c4ae86e311fa257c43d89ab12ea201427f941d1bce4ab46e5541d88b24952a0dc6130c92216c2e78d671a462574956817f250621ec6a48b3b010606826cac60d19b225644ae893b11f621ec6ca897511da379495692831b92020c5a948ed886623b26cac60d1b564ab410692830cb636345a385950b5e169c0418d95266e3672a0bcbcb282e309246bcddf1b4a3a141a9817f08b21f6c1db8e7d12064ab494182251c762e24308941a8ffb5074a0f88d70ffa1ed43d98da6a83f507c6af87b11799507e3da87b318351ff6a0e88d70ffa1ed43d98e8708b23782a0ed41d1abe1ec459c92831ac950763da87b317164a0c73f47fd82fe) (ReplayFast.packedGroup 6 0x51c4a39839107364512a39d20724760e548a85471a426458c1c6923aa8df074c6ae546d8c32175a990c4b709764c82a35c6150bad163625d84b90b5203dc2c65469896e12e430e85b5013614a2a33c8310c895196304860f15ad36c66e28db0a8c7088c6ae82c71b51106620c8644a8c316742a94def8c3637baa08c4b709725042a2fc6190bb1517631385c109721f940c3860485af0b5c3a2545b8c464f5aa2cc1930c0921a60578868a8af3f8c3a0870f10a151562d4934aa8a71d3436b878aa8a3090c23a83d28c6b175426e440d88f64d02205c40d0c6a102a9d0c6eb27414fae30f87e127d5513e008801b01bd4be602886ad25f151363b0875b0d19512e12183d0a893088410f8428a51b08549465447a57a08aaa22c21f05421a0c016543784c21e32a11d423045550d60dc931ea86725bc4c054259182220c042542391062302846c2a92119506e0338063063d506663a84bf18dd505658a844d16ad4d6e9ad8c7ca81f116c6b753ff80b602229fcc10700b602129f7d2bd25ad4f4e22a8453089e314a9e1c45d08b231829c5c05d25914d6e22b8dc2a6230ebc11d530d80ba08fa971c6bb0db94b5e02f92c8a5971c1441e872aa5931b0411e52b78e6e1a32948c0ab02054a0e02f86bf0479495644088e6a48f08f48fdc6dd23af25c4467512980c6040a88bc03b102944161c7839322a924ae01e84c71256031a875c0351e5542360528730a1134b1426d804b0505358628e92c48e631c2c1978d61051903261978731019140ce4988884840308048448399226908061c1838120d103d6237820101e93f8e38687408ebf1d7c276858a9f7314e42d1873909aa159a290c5210d4e012c26e4f1d8b324f4a2a9c6090aa5053e35186ab102502ce0a780b300593b9e34892e29d0f3fc489382c9239d3a163cc93109d07012c353852109b537be0ba85d89bbf07542ec4dd5a2660b147fe4dc79b8e37548c782c51fb1375615682af2001371e88b913705663ee26e2cdc5229a0abc8084dc585660ab47e14db1a33e3f8c162911e9abb36c46ae8fdd05623ef26aec2b71ab936c680a9151055e468a6d4cda905660b148914da99fce0ab47e34da19b4236a48ab82c1229136a615c82bd2435368689491d7058e471a51fcda1147d369e40190049b4b369420484032341369690c8407235136865218353148d36662d086549abf3e9c1568fa29abb0b2488d4d5b83fa2ca26a8c85510ae1fac7b04d41843a086c13e4d3f80a6015c2ec4d2b83860772694c89d02d5347e1068cdc8c5f22cc4a788b10ca2039c27189610c5e15da68dc77324cd345e309819e99bb335c0304c5b8386076a624c6ab0f891e961b887a70f4a214a5ffc7c50d6217625f2c2470da91b462a0802c8c2f185c3684be38e22150a5f0c6170a5d2f7e0ab802c978f19e43804bc5809a01442ec4b29837a076a509c6a304f9071e0c481f703ea06340e34a11a562215a4d4c04f286525e67b0897390a64b2c42a496d839207d2489c5f70c0214b2481c43312251db63b684c6838b07149864537837210cc411853690ef115c0c089790372240c43b81ea8313062492749338dba0224486c883130d23ee29a857880c3083403048c592f223b49cc47d782c623123acc29308411c1e30e93c28db318fc42a46c3831a4d6a07ac0f503e914de1a9845725ae25e2285c381211913fe72284f990b6390a272cb9310b62e4225ac64d256d104e3b2878a876b248c3fd850a82cb19342718758815316c432d406187f60f5c1fc84131a32316c0b2870711f60ed405487c70cb6165466d85450c1607640ef81b7017e4ed40308c4f096a310a030c0bf0cb6165466d87d50ca2060403092830b52350c323860b0b7612fc27287b11aae138c4b944e5897e154c91493c9107a355a25ac4bf0f6248a441e855280c3115c0c086510c8e182c2dd87d5273222bc45886e3124622944808961076e0ee403086c304320d7425a84bf0b961ec43fd8bcd1672020c92344b5896a191c2dd8d470f62208c8828965098a14d429b84e4815323ec30585bb0faa346432d8cdb0fae19440c080a90f6235446a385a11aae4e64271929e815313e40548bc50d7a2f2227cccdb1a7e1af46a140a988ae06e40c086510c1616ec3ea83d709fe05840ae93ef1352254c40286d912da192441185cb096613e443a896112662594458890303d60edc1dc805f015208644bb890c92db354435e8d64921b231c11e47d7988a1af462543b587e20fe41fd841318b6059438388fb1b661ed41a987d702c61f1c1da47d78f6a23ec3058d190f8e25b4323890d097e172c4a988fd0fae2e9c4bcc1811b311f5e1a98db30fad25b632d83530f6a182c2dd8d191b6625b43eb87d5174e3034328818108ae168492a8c151206138c499496d99b62ffc35e8c00921b0d4c3da8db319b61f5c60248fb8c1616ec3ea8d191b661f1c47d890d187e2ca45e086510302336c6968d27283a020c69492c926e924363ea87b512f226dc5cf865103021ed430585bb19b62f9c5ef941d0d7a2f8c48684e312d926de0b1942292f336c45f548fb9a3236cc1eb9281250623ea486c64919b2172c5ef84bf17c123ee6968de70c162f9c633816311f51c1e62d8165082636cc1fd83f10e0e4a0c4868ddc92d31a043a2490da5061f1c6ad92831b660d4c4868e7e921f))))) (q (q (q (ReplayFast.packedGroup 6 0x14e42d1875f1f71498e29c85a30ebe498c39c873324e9529e07d94a6aacb19040e8856caac717fc03a55618dba131caafc92913054e5e073857ba72e17b42bd551181ba1cfc17886b50ad94ee629c859f277125d64ba831c88d311a41f893da9f733ee4a8844e78b4614e43af84e70a7e49d439c84cf24c549d6346853124e923b61db88ed03d14e76073939ca62f0fa498b40f3867203caaaec45d0bc1554e05f9552a8eb51d4429544983865122aadc2b12195556601a869b045518d602a8634aaaf246c4675555830211440f45553827a051407085950aed4f4e22a93d2aaa3088410f8420aa9f138c2cb850caa9b11ec933554b8d5a1aac2eb55498d5a1d0aaa3c76510a1551633c8742a6574cac208554380c600b2aa0c17d03022f62a9fc035045554f6277927aaa772e2c5b784bf16f103f607e8568aa7315849da52a3a546047a26ac4d50bb902b60568542aa4312fca9093af8b2e4ebaa9bca5f29e1539e12187ed09020f4a96ec64925b914f69999388899b133430b853d29cd54d61f585e0aa671354a3554e7a826539ca494c1181ba076a600cc011822166c57e553182fa1f5aa7bc4bd29ed4e6e270939aaa5f0a4c175552d87c20f9c1f58bbeaa5711342288d12aa53138c99c540f88ba503aa90d4eb2a41549e25f9520aa4b14d4a8655238c82162aa90c60b0c8e172aa8fd2890c894ce607385352671547616c94aaaa370a8c65d44778fda11dc9de55198d5a135a8c8c4752321222e58e888aaa2f090c13e5503a58a540c26d533983d24ce4a86528990564a2421395158e3a150aa89c59924dd54462988644aa1f039c29a864b0ca206e4226882303ce078c45785e912c954362cc8576a797167429a93caaa1717ec4285509877e18129f9c47b27e5541e30a85daaa0b167409055038d5a0ba2a80c3e907c63452a7fc893023d53f652580510a5153ee449811ca9f312f4a3c54f782b251e2a7ac615178a5342a79c7ed09023a6a4d2c0d113111d8e3b185a7283a269432a41e38ca2078aa78c7ed10a1078e29a80e70b3252540f185e729df259445747018d461c029a3d28d00ba11127bec24504f930760be8c1d268e0e0c7be54ed81aa0d1417354eb929e2562a74c64303b9539e4c4881ca9cb482c1cc91468403080489f91e5070e4252a71c6750d0e1f12a33c6870d0612eca33467d8cea19f438054e1880e05baa6fc061068612c29cfc057273d537626c93b500aa077aa6dc3e907c6348297fd2ff023d536635582d6a9af014ca5654b18ce219cc41853bb82a20dd2960c5dd258252c49dd54d589de16e2a69d23b23c60ae48b154d18c2a533e2ed935128f1533628e899909b5532e0e98644903b13ac40e49698ce625a2a64c7130541531e10d821f05cd093e1108369049d3f8e8dd83832369119e2338fe30cb14abe28d92aea98b1ad492452dd8c164b72a61c1c31056109aa60c7130e8152160298178849317dc2fa83d1290a0922a5fc79f1061025627580950a5952f633886810f8952ee0738576879743cc83081991e3d062e1e583d303160dd2125c24b07a552e616a94aaa96f05f49e854b58fda215a171c2e30e8d52ce95a80af0c8a20a4150431b84860c6aa58c6ab0d5a1772a57c53526754f1e32893c6a95b1abc96f54ab815e037aa4ed2c1293952a6149831c97ff2ffc2ed45538f62154a124c2490059529e07f802ca94b1ad49f24d299a520a0aa51cd8f01062d22a50c1630f6a507a9afc7350d194b1e2fa92c69a534d7c04f486f9a5221ba539cb5701ce376a0fac729018615420c6c1bd249e07d4055818c94e329c4539802c9fc717d49a048ff8d563f8c47f8740a51320ac9448426a93f4efc3e2836b0849527696285dca9335264a4dc3e307d23472a4ccbc907ba2f52a4bc5f50bee51429e9c451089a35ea62fd3d318be31b2488c61d0b4a24424cac96b1329525629a80e703c64ce42bb53178c8e4c5aa49c17102ee00b2a48c42b085e10b465b4669889a05f4a1a84230cd1523e3948de6a91b30ec67e80e71649522e37386f11ec1378e0ec8de303b54cde898943f231147e68d9923b055a458a69ec47b105646423d9cd3d0f661ec469b4d3d9a7a1ed470c519183864cda81fd04f20720ab481f4407838203440ed4405880a46ac8fc84072435101620291a308064642202c409080a47caa44c2a10ce24b7aa43c4b90b821812487c0230b8a243a30dc2ff05f621620bacdef0c364d440ba41839ffa17247cb41578306055a2a0c1c10a8202f2a42c221043a0f42a41c5fb0b860dd41e85481a392474c2e49082a43f426c90a85c9243d317e2268c5e949714bc29486a71495023e2dd864712c902360468001011d4f1e0dc93c6a8ff0a6c14980de82eb05d42ed5443a88607daa3ec18f08fe493aa16c647285906360c6814d0059317e225844f18bd1f5e3db87d692eb02d44ba53818c1a4e02992c60926492016309880485af1c4c16b53c388a64f0a742c37f1d0951ee34b8226a20b0e5c882543f854a50fa9bac61326e918d63588634a613187c9845253831e494a66cc60d19b108a61098228a8f318542ec5477840e4b32368c5910b1e13bc36854758fd61f9c7b0875710a920762df881c92cf4a84328882311de06e42f48966a6f302dc9bc547384164a024bec53512f920163ea83e3100903d60de80f4a8e3) (ReplayFast.packedGroup 6 0x583c62c947717aa05f4b0a8daf2c26368c5ea8d1d0fae4e041eb9499010636ac6c587e128b5585642d89a31b55584e1068cd6ac2319bc36287cb1025583e4d18dab08e636bc42d8dacac1b17dc4f1560b8c4614baa56c695295958260e4882b08fa109aaecc6c10e16576248ac72525b24a943328914ac0f08f48eb86daa0a711540be93389e133c2428390529dff00dc77f5605890a040442c863f0c86164c30081f8a4e302749385603885e10ac6b45601abfe313c2178c3eabff10ac21c8c6aabfb170c1ba5253837a494aafdcae110c22b720fac64b03e9021e4988885010d24ae283892aabf306f45138a2524e557de0568644aa8b0adc88a542b8cde5512949d2932856259a3d9c7b31c46385c3db8d3a8a33146403484f2aa7f1a7ca9f5569843a087c18f542b8f6250aaa72c159287f1844a1752e9a5d25104a1f9182a5d3449c8a882ab223541a640192e8924b41a449294e4a26b0e6c89a53a7870a06ba9c1d38306fe0e5489b5383a27e0e248f252e98ffe48da920c1511f8211841ba51598b3a12fc9c14b8d8c4e0ff49eb4b8b8efa1bba5c4c0330d26141c2e484c9170f557c36f4b5f806a4c3495e8f2a969f2d3c8ad869922b12d3e350869b2481258e307859b1246229498987f925310596271861302ca258c401887b2531195e1058656961b1ca467f418d809a06324b3c96716be2c345a78b8d10564ba45c34b4f969e55a2586cb0d169f259c4d18b5e9687187cac54b0d961a2e245c5885b171a53cc5c34b33841a12ba586cb4f274e2c345a18b3312062e2a9d3c96716be4e9c5c689a32ad32e2442d8b8aa74f259c2398b5e92cf2e2c42e8861171a2e245c3876512cd2df62d3936696e71684ab444838906063a4f2c61f13c707fc32c49678fc227944f193bd0dde57945c58b4f089210bcafb861f24fa1d8c9b385af274e2df45b983d70a6a192c24f891d12ce07fc58655f793c6279437783270f161f849d288270c3e204c0a787ca8ddf1bbc41393a4831f063cad255f589c618440be8651114221ec95085e5263e4ebc318884512c557ce30f87e1102557c61eb84b0abdf1ce434655ed93325342af5c16307b621caaf4c6a30cd5579e19688e7163a4b5a4bdc97b122957963f08856abc7578c82e9101072e43b2af1d5e320b60e4483155e3871e0e7487a55e18d4e13729f7c5470a06131a32ec6210cb94b2e35188388e8b0a8c3a252bb8d360b1c96592bb045944f69f7822aa127164c2dc4da9a27a36a4af0839b0702424a89ed5e3227a45541c59136a27b0e0c1ce913cabc7419c835838520e157866d4908b0712429a6d4c39f07320e1c8fb4d5d9aba36a416582b51f69577eaef803f00864272aefd06b0082452aaeec69f073e00fc11548d9814e219c076889111b1576e34b822a91b7233c46d95d9847a001c14655d78c8607e2a17c3df285d57560c081e8a533184494c54eba85a53ac2bb55d38ece1e3aa7dc5450b8e12fca6e8f1a998f039c9cb94fa90e7331ca1647bb82c6331c66c4169829617243cc816910e61eeaae8c169125a132aae7c3bb08bd57360a58166ab9708140b955c9804e006406f55c7804a005c06f55c58d622c6a403c6a5100e1f1292ad2550119570e23e81c92682499c301831103f1570681984c6ab7f0a2448c823aab7b157c17655bb8f420dc20f5c1b90302115c0f555b98416335a0c6c1d50319568e02d8031020e0222ab7c695251a547e2638929118d4f3635088bb1252568c1154e879d0e4f328f4c82b2a3d451e38d82a0835f06bc89e91f7071a47a20d7c1af22aa0dec90541af86f20e048a34173835e06cc0b985fd030a55baadbc7e507ea5142adac3e50fad56ce0de8d5b176207c2ad8c7cb28be1f12ac3c05f04793a1eac38e8705720aec80a4e87ab0e3fe41628e86ab0f0b1c16482bd1fe14f369e695871f6e0b2c74355878582561a9e6d1311f8e0afc8a8432b86564f32a96c4892a5a3612ad7c7db077156b619a944d0f1552c63cf94b10f954e762f292a1273956ae2f694baab5316fc2e187caab4f07fc9aa55a583fe493aad1c163099156863408374ab3f00c4348854b295b141c263509985b652b2834d09521320e6c834534d8b6e4d32acec9a310ba13daacdc1b9089a079aaccc7ed0ee6120442b55379ec254da379c6f30dd23d829e9d3d308b6113470953d39b7211546ed53978bca4a849cb457b81ce4a842f2932d0892215c3a6857a931b1f0430c898ca74701841ff4c5fa7a6317a9bcc64126f14ba623892e88fd31fa49d1542d8c1250b2317c59b0c5d4e0e3049382a64f165c9935549aa9215a29fec08327f9565e9ab8856ab2b208c42055938f421f2aac8c1dd0ac21762ac7c7e108194ef623d93bcab1b1d949d2558b8df6206aac4c6b30f95561e1618fbcab0b1f8c40d5583805600640bc548582a25212a06d40d079d56061238280aaf31754abc557f8d561f2a26ad36509aa4b7a127c36b049d55f62e285c306e555ee3f086fb10251be637c852aaaf34dac2b6532d8bca4a8407381e903ce17b4996557782fa07a2a80d50117860f745e947f18d961fc2a8ec04f2a3955d659f9399169955ce3948550a7ef17049fb557186520472ab7d2730c8955b691d91a70556474aab5c6750d0e1f22ab4c5390b1d24b644e892caacf17142e183769f731bf4293475f8b7e)) (q (ReplayFast.packedGroup 6 0x125465a43f3a8ee0fca521cd0f10c2344251fcc3710c230e23aecd0910c2341a383c44b0eb90fce66083fb0c3e0fcc1eb89e3147e29143838c2b173630cc4db8c388e0f0f5c1f98cc107f613dc30f89e31e5a28fc5228a4714862ebc3d28cb70e0e240c524470787ae1c1c5d54baf977a32e46828cd51633183468e4a438c3e3cb44f193671b56290a523c61f13c629149b3885d1776342452385a719f529266668b19199e2ebc956925d1992332c04195ea948b32a45d68cbd185a05f43eb8cc2947f187c79684f713c64d9c51f8a451986187c9b389e31e5a2914684861f13c64d9c2d38bbb1a2230e467d8a4788a64d42520ca411649291642e8a439a1633145de8c3b164a4ab492e85a702fe1144520cced19ea54a467e4a3fabca1f849a088530f4a209c51f8a45148632fc5a24a3f89ee291ca48844b23d628fc1a98a41197e32ca523ca49148e333c65fd57b0f821d5a65bccc3187232dc6698451197d33061ff96132745128e0dc84a2997f52443ae41658c9a166c0418164996b020c97f9298983b16cc4da44a3983a4b6a1f9c4a307f20ff41f984f7197e21744308d071a1e330465a93f3090a33444818c36997f343465b8cc310be342468893f3090a334c4628c38894711241eb84a307f60fd427b8cbf1776330c9238d111a12187c37d833b280233ec9a8935593c630e29a8cd090c3e4974679817f26ce34242db85b3164633acafa9298a48f330c65b84f70892121423d87e11872334c9cc949103720d4c457890b081e207caa38d08997f21749eb9355136a491c6598cbf1a164d4423d8903199d491e30f844924ba491c2db85b30b4e331467a8b2519da33f40bf84e32672278c61d53d7977a491c5db53558e0e4d449238d05197226dc6625351986a1214685470782fa1c1c9238cff0fae32ca923c7e10c3e1bec19d925d0eca4e943c5870f029e1d22383cd050fae32e2251d24707ae2eec686861326a2128c27b885f1a1234449f98481090a334c6618c3903021f544778669116201dc45287071a0626d42db85b326a91c1e47788b1114a19442dd896109c24cf4383935596464a6467553519a3e13dc42f8d091a224d549f9848519d6334c61c866901064c3699e8b22a48f491c03084a319ad491e27b83ff10ba21842408d0e8ef71c343bd936a87971c84aad83cb2c55475e2b092ae831752d43f682ff0315442e3538b1a9f571afc02f960687973eac1e582b50e420a8c88594a521ed43560cc80330115434626c93512a0d26b635d89aca19b1afc36e91d725492c5e0288b171975021e02d80370d32140c9f7810f010d432610b80a700b6218a0b4c5c90d3205a282bc2a320ad05a60a581690e52574285dc3a906e53eae1e582ab056a556c390962b21b2099c13482511e3243ec85f8f158d7e141c34c89ada3f64a321e5d55b21560f2c86490cb0582099486343cbaab642ac39083cb2ab642ac86582c1218e09a48688fab04ce3c541eb90d5135a0e4441f88011ad10a1e02082869f57556c8558fa5854626ca78ad55b21560a8c78a89b321993c56390955b21563e947d5826504d243448658f150a0e43241e590d5072220043358d44a0af1aa49f24fa59f4a3eae86382c121953e96aad8267215524b697680410b9224b27c9c6bf00be491a0bac51d02ea027a77dc00902cd0f2e15193f50d664d949f2802f00ae012477d95972c4a09a412882651f26434c83091032c2e44241e590c3042e029425986bf00ba022c43e872510c64c340a583a9256643a27c9c2b720ae433486890c92176141cacf819900ba24c4442808a9df73e4c9eb8fb31f5e3bec134825104ca1a647d88fa51f56141c35f805d0332022cb16c88512e21b72885d10b1f5a3e9c15a8fb2ac5742ac85b82b52165556e163955aa79b260c4c393cd1106022ab14c7fb2c4f1afcb0356259e3e0adc78a56238bfe204a5b4c549022a2da2b10c8130fca1f7c1b9561fac3e42ac16290caac3f0acc15790b2ac3b1a043e5561b8dbe243404556198e4a4a32b0bd1090a0e440ab0ad0d1056643ea885d10b21a60acc87e510b85960adc86550f1a1e243d4401910aa1e31ffc3fd90f0a93b1abc924949c925b24b40b6560f89ea027ab05c7a706e9565eacb82c3056e431aacbd0d3055243829ebcfa91f660aac7d34e6990c239a2978d2f1093d347622681b91a3905d60ba84d88cbb081c32e407d8c461f941fa93d6801f01f400741d7a712027c02281d69b5b36b4a1655538106166c08d54eb8fb624044b095af09c208dc36a545b89c614d4aa9926e8af31f842bb857909c21d34302863b27494bde3f092f6a71f1f843778812a50314d4a754daf88a2115c6de4dad92a617949d74dab8fc24d026d1c41d271d1b6636c95969b371bfcb054d938fc24e126c5c60f0f6250826c1c7bf0f82297a436c49f10da3c426bac0832532127408f4d1d87ca31660b185e0968b36b45a28d751b46360c42e88611b5e563c6d547178e2e150a5eac4bf0e52440a5a2cd1d1b46360c4308dab28ee4d9c30f8bd513c63cb41f28c59168a06e4226817d263e22c445292991b1649942d28d932a1e366a6d1cdad28b62d1410492811b16268c6d5960f18b258546d784672c2635d46d180a928aa16ec32487b11b26366ca938535278e254aaf8c3272be152664d1820d2c264e8c257545b9b5a) (ReplayFast.packedGroup 6 0x2b2c1068467158d1ed63da8a5a958f216c56947b58f6a2b1c4d18a7da9c612dca3547b58b8e00ac343837514fa2b3c2198b250f6a51dcac147b59346171cab58acb0f6a482c853837d23ed2c962e380608eab18ec3024753972632840738e748ccb1d4c3328754963f11346f44a4d82fa293239dc73b26bd29269798f3894870e54a9f49bf8d66564a4bfd6151f6122f630488bd285924e62fb8936926b138c25f85352a9e4c642bb4825a69e1e2a2f7c64d0b2e138c2dd8647097e21d44af85ef128224d44a78b1e8af70854360897e88ff11fc0c7454181062ed2287c6450aae32ea27bc7e507ea2d0a257c7e50df60fd440d40fb83860774a49829b01f615021f9c4bf137d078630c85da834b06942bd81e119da4ab468541e183c2069442d8b32834b07842bd81a50fe6290ca0241a5834a15ec32d83f319fa169c68543f3834a07842bd83f3283a2eba1f9c1e110b634220d2c1e10af651dc0d283f3177a216c5dd41a58b2a166c0d2865a87e707842bd83f3095e216c524933d1a1112be1f9857b164a4cf468541a583c215ec106820b034a13da1f9c1e10af611ac1f981ff041a2092235c0830c1e05f49c88803185d0fce66b808309c619340f0860f0fe615ec1f9894d1246143c28687f5173612bc67f89390b7613dc4b0846b02fe2d12257ccd703c215ec25784bf1a0a216c68144af8d7a07842bd84ae9737335c6198c35097e1af461843f389c607842bd8b9b0cb217dc0f087f30af6569488880e10aee14d41f9846f17650fce0f0857b07e61af467a885f199a13da5d9c93909ed2c7eaa7807728b5209627b885f18751d763fd93c8895f33d442d8cf283c307840ff81e113ca15ec52181e113ca341c1f981e1095e13da0f0c75d104a0784ace8c38904b078430f8825163e49744d184f710ba33ca58fc82528ee0784327861f07e62edc677817d24ca366432a8ce719ee16542d8861109c62c7c04180e727224dfc36b881b0f9e2c8631789610c624f42412cbb316420784412885d26192ece0f089a309ee21746844b219642078430f9367126e13dc42e8bb319f6169c6844bb587ca32ca5d9c1e10c3e24dc27b885d147e2cca5d6c3e502c64c12599cd09255a33aa590cb21255a51dc5db4b21964251dc5d94b2196424d9ca3b8bb50b4e2eda590d3cb12a222dc41280e703c2187c1f984552aaa566c0f4817b16421f94a28881b0df6333a590d47717591d762bd8d0f186e1d746808cd7136a341c95685b70b4e16bc6748b2119f233c466a8a3f28092c8e3088f82948f18444e1475d8eba341a522d513265a24fa3aec57b14861d7251fc4e320a51d7699e8b2109ee51dc49b820d17724ab4a0e865b0c0e1af46748cf90b2a33c404184e3279612fc998457b966613dc42181e10eba1d9442181e1166613dc3ae8763148a4ab4656865b0caa17d43109159148e2c8c6688ce90b36020c0ff8a3f01ce30bc2bd849d29fd291e42181e11666291c27b4cd19086078459984f70eba4ab44308ceb195a1954310915907d6196c3b18a45185e07fc61c4cad9086078459984f70eba4ab43b18a450b2a16dc2d78b2321de33443298cad10c233aca3b915907d630bc9aa4cad9086078466a884303c22ccc27b875d0ec629149568ce909c618440418d0d097a12fc68085d902b232b44f18a3e9a1b020c308884303c22ccc27b875d0ec62914271850d126a17949e581ff147d334642181e1166613dc3ae8763148a16bc87785350b6e2c8c2ca92ad19ae4b3432c85f50bee181c9de91591a2234346808ce919a212fc27180832a1e143451f893522221794070950c9a23335c8778b3309ee0fcc43083eb1a21456659984f7108607845dc8861177534466888d03097e33aa877cb3309ee210c0f08cf110c233ca591cb3309ee210c0f08b2110c22c8a617c0e70b36138c0be8c2f2531356e0be939908464a6268ec61d126d344687793c509ae1a9c8784b33866e2cca66ad47717712cce1f98471166530ae2cd9390949f34fc9b24a4d8c22020c9c84a418c4249720f0c9a303c2187c4f18a41186a13dc5208cd50c3e366467793670b4a2934796947707e64c243f0881b0d4a1b5c3d58a4f163e2edc6738083185633fc3df8769274a20a49d04cd594822934a3b861f1e5a4d9c2ca87e107e6293c58f8bb719ee05f4073857b112622846ba8ce724ca1bcca578cee9483187c1f987e12b150cae00f8025020655a20f0c9a309ee187c9b394771e5a278c5de8c3b02fa342c92e85b30b4e290424981e080e701cc19546258fc61b9440d400d8c06494404e800d0c49334e1a782090961128e1ed84a2999b07f4257c33f08de12ba1dac3b51299332e01b94ac8133083c04c4cc9804200ac0c994868ffb1edc0b18cd907b61ff2662c3df25e24a62379c7e10c461bcc40d4cc38f961864375881a997f0f943dd4cbd8fc257949f68852997312fc9934cb7808e05e265ac17f253132ce0b18872904b268c27b44a388ba1f6c0bf882506a6128a616c1bd1ab656cc02681d89857191c8ac4baf99fa216c67d48bd917a06825d5c5950cb52e6e61d885b18712926592885b1645291e99e875c948b33ec4308cf887e70fcc1f883f509ee1d741f983f109ee0fd45228a439486217442f8d0c948b53cc1f941e1977a05f427b8ced03c2497432a8f2d0b2a169c5928a41291a))) (q (q (ReplayFast.packedGroup 6 0x184ca9a4a398b325252516c64b2ae5289e2fe948281e7191ca044091812203ca511c455281d287602184ca943319bc33d87e31985093612683d28fd320b43f44a159d0e282e17881a4940f12541964a058332022a4ffc6a10eda08a24f5c05125f215945f093ce83e719142fe81f293bf19c4b0e49d99f363e841bf8f9893ab1a6c89e49c3865a4b5411d46d998f631d43d88c788cfb495c3018f468bbf1dccb024577890a1dcc08086d8896f177ca3b84b70fe629f42bb820d0cf91ed62cd89c28bbf15dc25b85df154e27fc54b45df8aee12dc54b882b15e115de4ea933d13aa2edc2ef84b70aee1ed4a3b8a7b13b2166c2358a0693ab15dc54045df896e15dc4ef85df13aa29e22efc5df13be06f44f549df8bbe58344ef49ff905627e24efc5df13be11f4ad249df8bbe12dc4ef81ff1f022ef24fcc85b1555277e57884b693ab218454249658faa05fc4af409987f202622efca390bbe289c43084b68bbf15dc51184b7041a119c51644b78bbe268c50a8577096e288c5418a3d144e217451c44b78bbe187c79689f90bbe187c32a8595096e1ed44ea89df01ce2a6c2ef8aa3159225945498a910c1224d40418bba896f27542ef861f0f6a12dca3c815928ee3cb450589df154625945238a9093f3268c2ef49d58bbe15dc4ea89f909ee2a024fcc9f90bbe275418a84f715c927e62ef89d50f6a2174570945d0c3e3cb44b28ac913f228645618a3f156927562ef85770f6a00640158027004227fc5358a7113aa2a0c53b49d5959229bc4b28a6d143a28144ea4a1d8c3e16dc32b4a0589c6414ca3b8a0493ff28542ef857713fe2874542885d1511287630f87e128ee33224ffc5df2b1e177c3da89ff28ee187c50c8a1d1e5a27e250ec3df185e2b844b28ab493ff177c30f87b510ba51dc50e8ab11e5a27fa558c3df185e2ae44b28ae4950720ac54b4a618796438250ac9e50bbd188e311852c941f172485145df8aee2a0c2ef820d14fa51dc33ec1c30056378a2efc57715062a5c4158aed15d221745524577a8ee19f42ef8a150bbe19f456e8577041a19f42ef87b5141e4cf495686bd158e2ac251bc21119ad28ce42d8ac48cfb15dc2ef94770cfa083453e86bd267a28cca6f95c89467083453e8019005605e40ef47c3a782201233ec5770bbe1a1c33a820d14fa336c33e87c31a3e43c2516ca3d10b628e2507c577037a10044f5c5c108e6519a31bc5f708de493a2bbca37145a15dc5da87b514c227ac51980e72b3622dc42f81b9089a193425b84b90c3a336c1038ae5141e1fb4309866902fa54d403b81590a5251e42ca85ab15aa2afc2dd86470a6a18dc40f933a93d728dc4f5857694c328dc5168a33168a23145304a33946e15dc6188a3293d751a44f54a37976e15da516c5df0aee4ab456e49f187be4a622bbcbb50aee177cafd49e1890a5834ad24577976a177c3da8027004230cc99e85771766040ca3b8c3914fa519400c802128ee027c25b89e113e228dc563859b010605f407385af1e124e424f0c3eb10c200640109477013e12dc4fc8ad9173630bc51c81ff0d7a3c6c25f8ac28aef100425b84bb0b8215dc2d785690d7a0744a3345778bbe15dca3b8c3b142915de2ef87b50aee2b1c1f589e10b2e2b5a4f0c9e1185e28b256bcc3509c62ebc42f8a3c958f138c56089f1146e165c5d745778c22177c3da81ff28fa278c32d8cd70bee165488880e10aee2b044f88ac715ad15de2718cad0aee14d461b4cad87d62534452885f13fe32d453b4c3b90be287261cca1510c22862578c85f10c22bc261bc85f158930d642f89fe9867177c5588bb510c22ad2618c61d13c52ef6555885b154d2ed65da89df267a2a8a5dcd47927ea51aa5dacaa30bbe2a9420087b5176a2edc5488bb90b3611ac5ddd47714152ee600c85c1004257e4a334bb7896e12e430e85b31f712ed62ef8aa50f6a51dc50592ad1522166c5da8a930d7a07fc2358a26976b1ed49568a910b36138ca3b8a0b175e289c5d9c9e30bea3c025d7c1b902fa52525cdca1901062ad2599c61127f92c960d294631ab92b3e0d78acf226a4e0a567c1af07224e0a2efd4770bbe2b3c4d189e5144d2b3e2ef87b5159e268c5924acb8b2e2b2a592caa70372282c411864b03c64d744ef41e382fa078a567c5df159e2b244d18aa2959f268c54945df8bbe2b3ca3b8a18959f187c4f285df28ee2b3c66487e110ba2872569c5b10ca92b3e42e8a0f29e62872565c64b0b7612fc30493c7155f24fc4a9854d155b20dc2e545df93ca177a4e8c93b2a9d25962d994108bbf1ed456785df147a28cc3f081950c3e13dc66445df95a61ed478888b3112e22c445288af0372208c326861f26ce3cb42ca89650a6a023c2ef496592ca2b2c4e88abf255a2ab24e8cac924ca2aba4b2c9e1159227aa2efcf11115e06e422688230c9a12dc29a864b2a1e25944b385df28f227440ac83e50bc12b4e51c8f111166225c45888a50f6a2b3c0ca861f26ce3cb42ca8af113f21f845658cc900fa2ad2567c85d14723c4445888b3114a225c42e861f26ce3cb42ca8ae110ba4ab455a89f9159705f40738d749593187c92e4ac7810624d254bc1c327ed1ed63da8a97158e2b4c42e8ace958f1ed454b8ac7159621845674ac7a8ee00ac010861f0fc2521c4f1819309ee2b2252dc1c3090d1ed656787b51346) (ReplayFast.packedGroup 6 0x586a091c00904ce3ada004c5bf0b8a089c7678363001206ac7554009844e3b3c1b180091d4e00fc53d8ed914a222e43929283025500260048edf007e29ec76c8363046e089c767822302463abc0d68a7914a2230c4b8822d008a2ed49c6821d09ea05ac762412b84be3b12091c12b024608b656282ea801308dc151803f14f63b6434b839f045a0d8c1138ecf00123b545af8ec504e229ec76c86bf06c6012c461897111721c9411b82230b7e561c7538b9b09ba13d40b54b9b8cee1ab45da82ea96bf0d8c113825f1d9d05ae34b86bf0db9002611b82a3007e29ec76c8697073e08b445f889d11721c941b182271d9e170c2e285c904be3b140b5800902964d2485d8ecc94f70d8c11382771d9d29ce460889f25d927fe1cf913c86c73a4401a822314f23b2c52888c11186220c4b88a7b06c63b6434b89ff087e3a9c13e831725c63b724ffc2370446148453982ea8917001c06243639d9600d452888b90e4a089c767848b16be00d452888c1110610fc7538a7b113e08dc15182271d9e1df42c282611d8a0174044810502263abc74f81d51d560d8c5cd85450ac227fc76a4363844e3b3c28d8ed5050e0d8c76f448b89ea122a5afcb5f1db9122e53d82271d9e2eec76e86c50efa2ef42458701044220347668edf071229725dec23704460ba25ddc03514a222e439282271d9e2d7e9c582611d8929ee2f8865494f30ccc11b4a738b7e13d42838ed50abe5462528c2370546089c7678f2b0d3e1a5c76f83631db1186e362848a8a4316fc29041ab835632da171c50714f508de76881a5046e17c45af82c51d3e186c32a856305c5245e18188528c3717c4a0143638b8616fc352880d0f9108de7658ed105720692113ced1046e3b2c15c8227117623941b1448b8b86170435193dc86c73b2c9778ed0844f08dc7658ed105720d8c40a822709161a6c76d448b8b7e010c01d8ed525f23a7a1a0c2e7034908de11b8ec50c7a18ec31c85f90bf617f417f861b05fa0bec76e85931d4e3b4c0fc842706820cf448b8a51091631b2528c84714e5245e31e863b046e3b1417d84271da63b442e185c508060dd4766448b846e3b1417f8edd05f6211c76943419da208dc76282fb1da6122c31e863b084e17f417e81f91d4e17e431c82ff0b263b742fd861b0682245c4238c7c922f4f4c22d8eaf0ae6039c76b813b16cd0d066dc8c611b7a039c1a08b4c911b3b4c24583d70bf617f476683cf08060eac6b7452189ea141c2848ed52a723b5a21fc05b021a02221e9c2eb034908de11b8363871a3b4211bc2370b7e0d8c460888307a61a8434d869f0d2e3b5476d8edf1db24be42908e9f1d2200ec02e88eb0112021427a81990c6a3aaa1e9c23707a60c041b1888d075a3b342e183a90b8a0ddc7688401117e245c21f43d386c622341d68ecd0b860ea42e283771da2100445f891707a610fe7658497057210fa1e9c36307a63b540218ea7227a3b741818236911b0d8c45c8725046e08ec11c86c100be3b7418c8ea68ccf011c2e085bf0b8a29440bc8ca9034e024ca7043d3918625c44608883111a08dc11185bf07a63a7c01d8a791da20b143338e9100ba23ac04484f509b2151406746678b7e148476c86bf1776199c27a86dc8ccf18e42df8666977716fc28e84d90abe0bbc0d248eb820e23aa53cc237009601547488eab00ba06645768a7911d7044c75383011d95199e07e84d887a7230c4b888c1110616fc02883d31db21484af08e9109ea00d402e8a0511d63aaa1e9c5bf00a21afc36e86db09ea20049d88ede86c72eec347869f2b523b7a11bc23707ae16fc2fd85fd07a63b4c1d7866706c6231c45d8bbd0d421a6c34b8ed51db63b6497c8e9f222e0aec765878516892ef61b188c7117617ec1eb85fd046e0f4c3338bbb845600fc01d8eab1d3e23ae0ea8eae86c717ec1eb85fd046e0f4c3338ed3075e16fc1b188eb11722eec9a4823f1db2197c1158043006a3b542908e90977716fc000805d0456576c74886a11db2148476a4bb780be08e2333c37b2afa3b321b1ced3075e08ec76983af0cce2edc7668363001208e25dbc5fb07ae17f411b83d32af92ed602285c10b8a02acaa14b9b8b722dac76b4b6996be3b0c15a8eb696bf0b1c1568eda95e317c43224aed806a0e4c0cc942504552ba636092d72aae1d4256ec57315b34b5c466889101d92b5e153901495ab2b5456b8fd7056a3fc256bc2cb056e460a56acff923120acc8e74acf959e0aec16182a922452b3e5678fc7054a3f9a567c2ab057a3ed2563ca971c112b1635595a8958716fc3224ab98c124b4a55ace8b156321747444aab9bea4c5c6984aa79506392254dc50316d12a5e7348e6695272a4c6b5885d1ad12a4e42f88611ad92a4642e8e5a9513217c71f4a8390c2392a540cb9510ba2e5a492c925150244148358395214d06be5419383035d2a166b18d3910c23592541d3a7159d2a064929105071a0e4483849198d822d7a20dc70b05150a36385938b12320a3220cc41b0831060e0c18ff494fb1ec4a9348878a0e13223fbc6910d76221c3fb86dc94f700dcab749ff808627fa53cc03127f11ed630887b494ef1854af64a718d324fba513c5c5144d28763508a1c94df0b6c9834a6d80ee3bfa143c69d050d201e3ce88068b1b163425b4a6b8c724de205dc0bb2a29291e99084b6947b)) (q (ReplayFast.packedGroup 6 0xd94198489185520afc8d04661912223a232fc65f0cc21d4265accb5196e0ab415c90c6996f42b415390aa996b42cc86582a521b132ce25c84bb0b1612da657c1a5195b4ba46568caf054e0b048914cafa2620ad488a4cada5d251041639336838f071c0d24ca9995232b47f782c1201132b616582bf238132a68dd90050586481a61fc0af054130ee2f9962298731e2c185827a986f40347f982b91f7d2ae63238ab8986b1a8489e4c33a5f6048a618c767096e513256bd43915ae406415491a695af0afc1538fea95ab2b5c56a908095af3f8c56acad5071e0df48db4ad5a1060de483f41c795aa071c61882a915ad30c60e391a3057e3f9a0e3c2c105860aac7ee40f981f2071a567c3cb21a529e65678a7897c3012413793650cd52efe5df907923320e2c8c64bbf977e41f41be9192977f0e5c1bf9076949f293c2eb4a7994f22efc1649544977f3edc1588fd6977b19c4339934505412eee0dc932b27312e6e35993e481e714d40794293852606925c4ccdb0b712d7e66b8b27a8ee05e2221c4210886109a562cac521da42cc1c9905c958b2b14858839920b52b161c6838f20a92ac67bf8ab107360e448584ab1a1ea0e3485c4a7b8c3e366253ccacf226246241578ff894a3218464749a7a8d6269ca834a278c22248c4528ce10a190d8604283612715284e0189346942356a44094a058c3218124bcc4b712f21dd24e1cf6b1e8610247af44d1a8d654cc26885b891d7209c4148a5f1421223687e883722011d5e41388290eae284240bcb9d27322efa317c62f27a1199e30c852f0f82204a116c3db045917061f894e68a5f1a9c35285d68a430fa468b45158a2a54ac61f448d8d221c1436d94330e9d11863f0861f26121a9440d44038c2a2ffa1e8c7c12a0d0f3e6d291f0875b11342288d7885cf0b9c1b1d43d03490d163578a1285d755243a342e18b8a57f216dc48127d508de3138816845b0d4c8f242278a3a4db2101c85f156106a616d81a4834f1aec34988010db504ae2e185c127bd048e360823a813318eca8540099da2002475b863d0c76170c2df85c50bfa17c404c842708520dcc1d483c90776118476281230256069c0298179040e06ca0d3c63d0b7e17140248179034e076a095ced10b8a170c31d863d013210a41b983a9084e0eec23083c91d8a0774091c1231d963b3c24b80091d6e26a476d82c1025609bc76c86bf138504ae0048eb7009e048c7658ecf092e16fc2e28e91025605e47558199071e2f0a095c5fd0be206c40ea81b281333b440918ecb0b8617142fd85fd06ea3b3404c8ed3091a100c095822703523b3c1e783790756344a0d4ce9100123adc2df826d1db20b8429080611b6904ae04c85c30b8a0dd476880091d6e18f42df823700a605e40ed82050352223476740998b8617141ba8099075208b41018ecf07863b1474f81231d96002475b826d04d63b647488113006204aa101ce9f1d9a3b440048eb70bf617f41eb837907a2080c12a8e90845b3b3476880091d6e17ec2fe82271d2208b476783d106f2095c175422d80123adc4d48edb075209b41e18ed91d8a1a44290805d0d7e47ec9a440998b8617141ba8ecd1da2002475b85bf01323a7c027834506f20e0c1c28ecf1d5608b476f43458b8617141ba8ecd01323a7c11380091d6e3b441a28ecf04da0baa1a2ced1044e002475b89a91db60bac12b8ec5075a20f469042eb9d22048c76580091d6e26a476d82c11db214841708caf046256a46a3883f1dbd0b862df85f90be214b42978561273d089e0918ecb1da2002475b89a91db60b041378ed9044e3b3c24b82551d8a1afc1d689c2844f00241358eb68133170c2e283751d9a3b440048eb701323a4412a826b1d8a3b3c1d68379024602fc7658ed1057e18f433381dc8133170c2e283751d9a3b440048eb701323b141138253040508de31e81dc8407048c765811300ee02fc76880091d6e18f4767849703ba086c31d86390b8216fc2e285fd0be2014c0bc81b32b96080c595422780123adc1bc82531d9d026601881231d96044c76882bf017e170c2e283751d9a02641d682271d9d08b60bc83fd282d089e091807700123adc2df85f90be2089c116939f134226ccade852e845b3b6435f805d1daa141c044887d0e4a08f2113c00904da3ada04cc0091d6e04ac76c809904da3b3a095c05d00123adc2df9349119a220c04484f50a0e268476a409982463b2c0048eb70b7e17142fe85f1092e0de46548b271a2a08bc04c8179177e0664755412380123adc2e185c502463a4409582df1d3e3b44128826506860d147628ecf044e0dd45138ecd111a0de41d688eb164d089e0918e9100123adc1288ec500ba09a476c812b05be3a7c01882e11db618f431d85c30b7e1714213842911d60dcc1d49349118e233449488832b3e022476a84f5134104ae0918e9100123adc09593f51d5600cc128826504d23b147678ed900ba1afc1138ed50a0e281443e8725047e0ea41d692b31d99089e00489b31d6d04ae09180091d6e17ec2f88edf0256094413282691d8a3b3c76c88190d262004a628ed90d7e3a4402e85f90be23b5429680370a0e1b7c4c089870e4a220c11f808b07b63512095c0091d6e04ac1328ece8257048c7488eab0066002475b85bf033209441348ec51db2017435f869310022e2476a89a109ea) (q (ReplayFast.packedGroup 6 0x19ec3659610a5d303540d252d58afa4b528f7d1ef229a0e1c84f4a19943219aa96dcb6516562cfc4db8afaa5ab0754ad495b10f3e40921fdc3fb09514b4e361911083f31b0c0fc40ad815a409295bc11902264042959cb6716ca216c5b15045a06e41141c39028a0b7416c7b781111e0d448e891902ea553335c94bc1d529e91fbe3f78282a513013c06e81d10a1d4a065fb885d1841222e051888a819f111c2f98d988197032c00180cea4a3040c8c692a8a48f38545fb8e1f136e34e28fdc20b015147de1238f6097272d845c9885d1721475e0188088956b1b549f44203a52e080c55a88611d190a5e14b81a4a38b45fc8ba85c920e5470677e8117001546d68da8efd02123c1a0e3c2ed038d46d608681131f1d46660df8178a3271c1472d518d80d6040a3cec79d10a1456624094b4a26b4b64aec5131a5d64e2a891c10d1e31445e15e9232a22b15c427a85b8a2170c3490d50f183aa335a877c6bb0d8245e2869c1ad21f942ee35d8803093a0d9a853d2d52591420606e81a4a0fb0ef44975079861245ea83bc4f509b52436283890ca0e313d4281910b2449416e08c810d209540960e886449ff3087c29891469feb47cc1c390a29fd70664ae64fe787263f8e85181d521f9222e018810711153f5e350804300ba140ca8f92c881db016c08780ec9f9714244d64fc79302260c3928929047a00042634fb9aabe4b8a445d2d71116031a7dbc6b31861146e28d92c49e571a5c35f816b1302260c39288bb047a00047954fb58e1a1e42486c0370d2a10fc48692e29f631afc36e897111b53e869c595571d893456086832e925758b4ad14915922a22e4114454b8d22152c4954b1b8d5a2c6a5cecb9d1a293e6e3068bac8bdf18242f74f99808a07727c9c6e315713e0e15180de85d308c41744f819b6e2d3499c8db898cf058c306941e819b03343224b07889e2c1a58fcc671f022c7c7104c6798ee32842278c669f03115422d8dbc9eff06e4a774f478d22589a79cc7291cc51c6e38d88309e3750646384f09879643f277fd005227e0abc8ca4d05a1fa34148594edfa27e0b2490347ef808a34a2126c7ef04993026610872918113b768a8837b23e53b6e70f87291c053b667de838920013b5e8a99017055e469214cc53105312af611881a4866b0cd455e4ed59e9e041c8204ed38e163b4602e8ecf8d8208f4aab874e9d9b190c4284169808205a2765c2a3054a0aa485993e71f5939669e782f0876b54841da93ae8af715ec46744279cb222ca14cc299084d3b1636087509d23190474846d199661b42443c695110d3ade01a823494e300dc5384eaf80a2475a755c64f29d530b60fe8c2c83170c540c54ea789ea53ea74fc03f279931663068c589d2318e494449658c2625925d7c599175d39a634b8f929b17165c6c54e67a8ee5262526c59b14992e761f383eb1739397619a94a89cb715cc5744e59929e37a272bc9b3177139363f395469c7f0cd4a974e299bd24c3caa94e0190ba3292477c85d184917a69508d0f0bd223ba2c1c5830c0937a629a8de892e71d343c74593897212ec2c948eb91d625ca1fbc85d19410f361fb8039079922d698f83e5116937a62cb93729bc732846eac85d193d369642e8c829b3749b47394d758dfe244473a4d6d8fc63de429893689ad7217473f4d5d8b7e552c97a46e58dca1e42690d2f30e85345e2b7873d8e7a069249ac6090b2e24d268acc4d07ca2e92688c767088d343e32693b69a1b1cecad64d0b8f061e2450a4d098b4e574a2d6c7e30fbe1cea006c5ff0df616b40064d0789c6165c9404d0585923eb21a3c34703490236370890d0119340e42e8de8888f16843e643f781fe54f211bc7ab088d061e3f28475263a061c11b83f70d4a503239fc4e30b2e179499a45df8e7e4ada0fbc4e30b2e4c920c4c5a1265d03e624281f7031212dc07c41f7890a177c080860303ed34062ab8644995f34048764a7985d232ba1e9ca7907a5340624e90d894bf1dcc25b8a5e99ff3d849d243338666069267ecc6b0896317208fc0830b36047a67dd301023522ae20685f50ca906ce455893c830b06140d94cf98b721952586cb0d1cfd33de4598897023533d6211937499e71f840a7945699e319ac3ef87ca99df216c7404ced8d8a206a655d207057a44fa3abc75728e93216022809e8e671cccaf745ad8b5a02746cd45938b2612da603c5390ee64d5c9de4abd8e7a1e2a55dc56105e12a460ff865a92c7258c6428e5b152238042398abc9523258c55d8c8492c7301c4b18967267a395a4b1ce571522380472d89631c9a1d8c55ece5d10b62af24b1ca911c02258c68e8e2892c7039c0be86510c22020c2cd84e326fe32ac72c8963164132ae54889a31c0111ae2cd846a957b268c72c4abb83fe49f46784a91957a2aec72b8ced1cb2187c6798a911cba1f8499e936712ce2e2c6558cee99e733b44aa8e58980f51dc6034cf199da3962677cc070ec639346178e290b664d9a676c8611cb533aea92939b24dd33a66748ceb229e0b2c7e24ceb858e0b248094ce9a04a457c162923299cf02ec20c4ce1a8f233562b089b486e70dcc6d44cd18442086c6d44ccfa10247141c591b4999b333466782b905764062667cdd523a533368aa9133057e3f2a499c50700ba1afc4994cc38d261fec7d54cb7a30e3fdc15991cc86cb) (ReplayFast.packedGroup 6 0x2f1417852a3a54655da236c46d0955269606c81d5299d21ae06c89a4816f02dc561442388462c8a1a1c20d068505860b0815d10d53dfe9328e4685db19447bf9434816702ac0598d5d05d93436375958499e333c440d418581260612397c72f0f823432272c4e5171d0d0e1a191eb9a3e12c2845c64719c90e860be8599265a4ce445085e303450dbe1b783a09cb313a427685b89577157c55d4b8d81ce2c822e7c60d0b9d15ae8a4838723d500365c6800d0ad52eb66d6945303ed25d62fa87e717fd25b69628e588cfb19f44b6960888ef11dc4ba43b58b2e0ed2583c5991759116e583845a82eb012c0ba4a198dd62862508c5fb1421123635d848c82d30e2c0b44227a99a089a4bec59712f93616a968d84871b0e3484554838d224b8a9e6c7df27991cbe3ef872e9637159458d4ceb8b3233aa6b6c5fb1ad917a60dc85e8942317c4508418b8902062a006c3fd00191c1e215870695db017457653d5a7422062417c82f27a9513638d86449bdb21846f64bbb88ae2eea9c9d44d2b3212da6cfcd8f1b3e37a46cb4975890225d2780c48527263c024e0c64b108105960bf87d502c925d63f6824312ea27029cccdb9273236022e0c9370bee11c419e85c11ccd51f6138881aa8eb1bfcaf95439a87237ea436c44d10d950e65b2943917f50ed625f860909c60ed24bec4bf0c8e25f268dc47b1a3551a65bb946790c22de258cc8611815266e4308c8a8e7f1cfc49f495f933654643c9454d8a6a138c2cb895f127e153257ecb1915f93fae0198fea9973182465c4bad81ce4cb44498baca8cb1794a5d4bad818655c20d9c6110366553a4cfc611133d2596326896492fb138c4be499f8c8e058c25f899f17592b2e29a8acaa8c7216c730545d81065412981d46b2a0e12f40ac93032a9d4a7e32881810faa4a7c9cc4b2189c6183c32881810faa2c849bf496589c6259231bc20d0c6e24daa2dc8a12609515e6a3846b1aad50cea198c1ea6fb4e1c7384c59a6fa32725a8c1b918b12c665a88b3516322c3aa28cba510c22e9a613c8ef184e218461448ef90be23baa26c48111d53a666178e99149951064308de4998b05f42288cc494a329446484c5f81ce4e5ca204a2398be288aa20c893023d50e67118e1108d631ea9cbd397108e4cb2981d303033534466cc85f31a2150ce610885b18454e1e739885b1ce94df6650885b193d49ee9be938680d301a493d54058c925012032c6151332019404f4c878e52321a266c5ab099950963b88be480cb0194034927e83af06f4a12802103ad50960de81d7278e004400f806325a51db63b6822a87bb536c1ee54198c9606e40f1541781ce3152a08c1b91b69408e8118bf6a6b7526c5fb43dd979a0f745ec4d85aa023612811ce1d07d234e27c2d0231f0a044c8ee4bc78ce22f1a80dc1130232406a6c4cb0912ce2bec595953116c9288e511935b1b11503e22d8b66a78731ec22e8d8688b7116c5844a2394464f0aa06cd6710b635924b6c31112d94f0e9e18c54960f11545834e3190ba38c2a05c861183d502630994a094d7191c2a841f3837a20ac23e867d03e629aca214cb98c8e32e222dc45b16993c0e08b8f02a3ab3c5c86e850721bd3fce8ea8ff3022a3d42a02c64b12c52e5e7248e790b362e5aa01cb631bf216747024373802a01341b953dd8f324dc29a8d35127b92f7e068927303aa2f7a9fbc66f27ed4ff6385836ca7f34bfc7bc89b8a7ef19e43a4503da07a0abc81b53d7a7ae3bf29f7cf291e1a0e1c7af4887806e221a9f6c0d70e914fa697f8cfea763035c9d853e78726480a98ec773096e087c98e53dfa33a41ec2e491a682a7054c22f53dda4563dbc2839220a7af3d0c1578f28a7a73f448098efd05c6403a9e8d1a1055e453a9e6c6190f7e204a52dc1bd14b54e463519390a78f006ca0553c588320c8a967c0af259d4f0675e8ee305763a929dfcf9d201e172480c51c1a3823d3c9dbcff1022a472a9d8c0d50e8d2ad69588ab4a7234ac49c841b18bfa06c29d4c017005205e29d3d3b902054bfe35595e8a36b453c80982af2341466e8a4919b055e40327d6d61f1f5905be069816f2751416e82d92ff1e9d3b568da8ed4a747180cab1539ba09e0aac81e52fba5f64e2a9c8d48b10a14e0e0418f18a5ff4bfc8e55123a24643629abc69126ad264e0328992a5d74bac9415379908e3b3a8ebc05d23ad245e3f0891727494dce8d3923b056245529b6cf431ee60adc77e5369a32a481c158913ea6bf1004add51a5a2a60ac48d2535790063eaa9aac2e322fd4d469a892230a123db29a8c5010a063dc29a7c2f905dd4cc69989232a6933ca47b982b11e854d1e845913706fa41aa845c37b0726422a992d32524594d168cd91490562486a9a0c1d51e114cde8278f8f059240da99ac2c920194c86990917aa663453c15891a0a65f40dc158903c940b16fc5024b25a7e6451c42a42ef85de2c92995d22d229a0b248085325a33e0ac48a65321a2264bd61589166a5131aa497a40dda4fa013c06e9289109e4fac13693652be54c7618788eaa633074438a80aca62f217473052b3a5662a06540886110be2e622a5c0a3020e152a986c6bf0db54c1e9df8ac28bbb1b4c92c85dc9dab3b547f852ff821e410297ac773096e087c1878cbc8e5f1efc39752f199ae1f2a8e0d2b723813ede10d8fb6a5df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33fa2c0d125058a3fa228bc0b903b5144e8ad82c5204112967d18d048943321c64f444f8a0e284a1ecc3d9089e479c1c59212889f0f641cb837d23f904f6184813c87b342a4848837f212d00fe01f816c878b1864a2f94cf0a2e281206fc2e101be32ec011960a831f523c6e740299d821912012ce89086a007e0e18de4802f00940149477002e007c5018a65089e287c5298861085e298c3f0936726ba27340c7832710da0f5c5a184ba831f2994342821f043619dc53c83630ac6295c3a0950f0b4e2962014c82b2891007e0129477002e087c10d822107b218544da89e3003e190c415818f1b5253a4ac894f50cea307453c83270051063e012801f105651dc1ec89b519ae18544f18017043e086c0ea85c105de0c9c3c38029946229fc2218a0c803f51dc1ec861513c626d466b821f0436007c0e781d50b822b0c17785550f0e357200fc3d9136a1a24014801f080651e43f092e1274a063c93f84a1078a064a250c21b044212920c7c67f003e160428984f2802f0d3c0c789db004a51dc504801709421f849b3858d0b270d3c54f458d8c3e4ab42d38a8d1d322a52250d477069e29541ec8cd7069e2954344821f04360f644da840303aa17041778787153d005e1a78029002e1284512418f869e29540148017041656e42c68b5f19a100962d1818f28ee0d3c52a821f0436005c01283d90c2a56e466b89b5153e1e1c2d785b305de269406f44a58b260802229c78705dd0f6634486770f964ea4668418f8b46063c22784a507b2114ca3b8a0088a728c4229885f1469114e9568a29267a271c10f821b159249f49b38a2b0f0e15041779297145d0f66252818f07b2114c42e9477142d114e1f2885f10ba4cf495689f515ce2acc5be8c2f15990f661ec818e88870f94215886c87b3217456f418f831e168c014801708a6128453a834f1552299c11083d9150e121c38343d994ea28ec0c08a67069e2aa41ec8327043e086c01482210386110ca24863f15de0c0421c886115d6187c32b89fb093e247495081e90d06286c103898f0b1a42ba32bc20b0cae04dc62d4683998a039c55b926915a1114e1a78a67031e168c2278a3b08a62a1c23a955088a72aa4193842b037222d4a3b8a1a889f00a400b84a0831f0d3c10f8221089210842278a6715522a1c383844d14ea063c51d444f8b460d3c227833b153d113e10f82210892108422a8453089e288423f8a688b8307541b145a3869e087c10d8a7906c6168c0ea867519a2170452a46758d121a1433b87cb2b62159458d89b50b661d022e0ccd1094b129453345a3869e1a2433b86590c42185430f87cb2752334452a8a6510c2298a2c9c21b04420e361c6934686c7087c10d94c706c5163634486770f95129642e8a64894312dc0ff8b5e869f1a2410d8029002e19dc110834f0b1a12842538cd716be41d2250d3db069e1a2410d86770442163425284a125e206ba2c6c343034a1a1410f821b0cee32b43a1879b0e910d3e25d8343034a1a1410f821b0cee16341a7943d27da32b22c6c343034a087c10d8017004a0cfca1e879b01bd101e20381a48977359425d8d3901f221746b344bb81f2268ca068d6289734dec7d742e981ce33dca5b40f9897234e407c8c4b09762cd41748d6328ee24dc68e8bc90bea350c23593f11aa512e617484b881f329740ff8463096e013407c44bb85d2170454242e985d24d7459a42e98c3e51dc4d189e324fa2f2469c8c4b05d205f425d8d430c22020c23d84811a5a2d1478883df24bd15de0be9577254622c424e93148977187c4f18c4b28ee2f240be89a31a724d9c2ca87e124da49946a98d4d01ce14d499d882b1a5a543c6b244b989122a12174c01904162cd41038bc914ba359425c8b4507be12ec696842f10c2208c4368d6317760c9c194861f0fc223ac14281a5029e0ba225dc4891b562a1225ccd65003229744308d6307ea4faa25bc1ff1a310fee69e81a48057006410f940680430b1489040198042006401595fa803312dc25d84b90aee0064570402b896e169c65940198032164c01583fb157d00ae2c986830cea00ac2c683430e86291a2c9c4b70ec600ac3cd858d804228cc5604019896e12ec25c80190aef169c99f402b804227e45524019954619d42a286830e8216341a185450cea0064ae4802a88c706f40ff81da87f712dc343868b097219d452f8446804312dc5be8021154651dc25b861f0d1619d41fd8ae50fc215dc9c98cc887f721745704021866e0082015d2df0b25009e5308f088043008423183fa8043168c1a181a5003200ac01386750042511496f8cac8b470d0c34186750e92168c3a14593834a0bbc2c98e868b4712dc2d18cb38ece32ca83ac7cb1b51419e83390ed070a43d2833c37906fe440281cc4871446436a765c5630ca90f2e1e590fd21963b2c86c47e987ea1fa281ad4130c2e2ec27d9c17f27f51fa63f4949727a9255e23a824d12ad3eb615a90349f233e447c582cb20713e4616382c51f213e8e7d182c7058a3eca7d1cfa3059642da7cac2a71f2a17247f04acf857e0acc83a85c92309298653082a7159d32ae65582b9058e4382655d0ad058242da527ccab237526ce4d98a4e9abf587c6af8fac8b270be417b859299db10cc11647e3876e2d121c6c201071a0e3c1bc9066849f1f8c6764231846208bc12742f19a7e) (ReplayFast.packedGroup 6 0x2f9e3f683d497471b14364831c94bb044c7cf4a2b915a3782506d2f30d5a1a2a4d2c76513491f763c88a2b0f1d0ee63ee86bf077124ce9d7897d129620dc7c94815806a205233ec719054114ee2d8856f0ad21abc29d88388b8342847b88199240912e6354878c88e71a5428086bb2ac1119634a893287e318646ae40f998420fc41a18bf701f22e8c0ff927d28150fc607c8ba30972308c24280f9174607fc2398bf707e203e45d184b918462834929867d08ca2d145f387471812112c90d447381f22e8c25c8473184511960de85c103b50fc607c8ba30972308c1f88c21086a10ec5f38bf708ca07f433e446dab8658221f8c34317ee03e45d184b918463084217886117ce364c60f40f981f229745a284b9184608341f8846c94bb297460f84b9184603e4610820d08ce2f9c29b84ba94bb268c07ccbf70972308c6108a0d10c2307cac78be701f2240c5a283f505b512e6940884309710696a7681a485470a8c52e4c3f854630fa625d1910349072e15181ca89bf0a8c26f458d85461632616c2a32069037e15180de90d721ac0d242f185e20692118c231034926ce15189b28e5f1cbc0d247598eb20692059c0b303492aee55d81a486870d0c0d2496d92da0692608c2a327ed2ec61518bb097c338fc0d24477854611da5efc2a3285528be51781a497ab0a8ca274bc985464b3a592c2a3164909061518240942f0a8c50b4bbd8546395a14cc29903490cd619a81a4977339740d245ad8b5a06922efc5df03492eae1518d20961b0a8c5864b9b85462ef25c5c2a317712cd660881a496470a8c5cd4b1785462f82175c2a305d52bbe15194c894930a8c524473b8e760692287c2a30a1d2bae151949c95cf0a8c9ca47b985461ee23bdc2a30ef52b961518b1695c30a8c6164ad185464f92567c2a3228d2b0615195c6957f0a8cabc44d58546135255bc2a326c92ad6151936a955354440d24aa5aa060692551c2a329ad25a61518968953f0a8ca554a95854652ca543c2a3291129fe15193f494eb0a8c9bd4a69854649224a1c2a32569234e151924a8e6f1cdc0d242e585ca0692117c22f03491d2615192de85b30b640d242df85be069216ec2dd0349036606c81a485a70b4c0d242d585aa069214ac2950349034606881a48e6b1cd40d2474785461d1a345c2a30e910a8615182a083d3039c458894d2b5607a2327c64f0fb605fc7b38b228c6f12e45c9935d0405035625f90f70b2a07640ed815901aa04dc07981a5058243720cbc597097e191c2dd8cb924de24fc4a184b51192065ca1644ff9e5a196c2fb868b08c512e601289a309ca08344d1802506860694a3b8d1d0cb6335ca1985950c6e316427f85a10e8e53744698e4314ce39fc73084bf1d4e030c25c48d391a6216c7318f391c8a4d6474048d39cbe39045ea8e7c89ff13fc7458e411ce230bcaf88c5e87e7502446983f289ff4e1c23584fe94cf30840418e4294cb559c1bb86810f4e02b2125c475049510c6218843d1bcd05be06d816e903327e440c42a58012299415382a51d79299677182ad1d71298e25b8a2294c345cc7b5921524323c5490d4a0fa9024f7c1558a0f2449297602681d3088232ea52cca591fda0a9c7ec4a59857e0acc8c04a57a40e2004919418395ae060ca4093bf055241ec2e4919c83072b3c7ca818294ab48fc8d482b52431294e3929134948f48b48a682bd239528ee0cc9423011528de65590fd21660af486c4a35861609843c547e98e3202a200cc0190fd1255e00c895690d700644354231803208c2397c0190e5d28ce00c94a6816700640594a31803254da266c019099928be00c8bde945700649c84a2980324fa2512c0191569288600c93f882df00640b740dd8032037250fc01923ed286e00c8d50942f00647fc4a0980324b4a0fcc01903f1280e00c8cfe8533006414c43cd80320f322d6c0190b59177e00c85de940300646b6473380321cca4fcc0191ef11d5e00c875691d7006447542db80320b6a39dc0190e751bce00c86f281f7006407d49cd803232f24e3c0191b05269600c938e931f006497b46ef80321bba4c4c019171505ce00c8172926f006493144e78032139a3e9c01924e91d7e00c875e84930064124418d803206323b4c01929151d0e00c94928def00644c446c380324e82346c01927d500e600c80388bdf006437b453180321da227cc01925610fe600c8f6086930064961433d803249ca107c0190a6103d600c927681530064346402d803200b2012d47313464cf40128e4509f23902012c3f9042228dca3980a929ba268c99e80f51cbe165c73e8343034a1d1c74483490e52009495380f281eb084407a8bab0e8503d651b933d042202a407a86c307f2083c7468e61193e30843e9817d067a17ba3a1c343034a28dc99e821101521b0c1fc94050f621d04a318e628e8314d455c84bf0e524d8a361ccef1cfd1a2e093911087f34cf44d1945526f90d267448e5f1cfa12fc3949224841f0fe4107834909611a26344915f055a46ba344c2c7056a4482289d32b0a260b1c1658fc28d0f1a1c8a7911723991a1e34382b9058e477a343d15f058244ba341d15522c60b04899467f858e0b2c7dd467585de0be4743406b803217f40358039250a00b232bc6ab2b25170606980db0b470064361924e819b0b84066458d803250ac3a186850e1a)) (q (ReplayFast.packedGroup 6 0x17946f4886103e630520fbc5bb10c207fc966941d24fa03f442f8a970906303472981651b2d06ee07980fd0342003ca3380f303fe19642fb911101c212dca0e81a1001e0564a1689530bca37a40cbc861170503ce07e84b708c601340ff86590bee44445d880e12b4e4b340eb865b0b2a181ca0e8cd70342003c05f815924fa06ec1ae83b906b62ddc57f8b8113da27bc25f819703ee03cc6d693c90f2e3b9a1adc35b1816020c9c1811b09324c021dcc0fd2b4e07fc93e81a1001e5074723835d88c602fc0ff8cd7259a19642fb911101c206ec0eb865b0b2a181c2fa84b702b250141ae8e2d180638d429a83b9114650bc23f8d8c877325043718551283e1c843d5883f11190d761ae8b771a0e2e021aec35b18164e0c217885d1ba24e1454b435ba85a254c2f28de9182607ce0418ea68377259c60c8e3b12c638a473541a181fa0d0c49c8ae0801f07fc93e800f1c46068466b8e16834307fc93e80fd001e381432595a71bf2500c25b8463017e0564a1684bf12b22514937941d1c1d003e35e885b096e056435e873925ba254c2dd95a701fa003c7048df10ec651dc2418dff17e225946bf400fab4e03f425b8463009a0fb435e87390b8e13643d880bf03fe49f400781a128c2167425f81bb1c26169c3e392428377569c07e84b708c601341f686bd0e72171c26c81ff0ec651dc29c81d7107a3db20d0cdfd0ec637ca007c4b702b21ce496e86e31356257443d895311fa1ec4324860b0b76118c05f95a703fe03f42cc8d8b0a6a4f246fe8a8f15162a349b084c503e651dc241818d0e4636d45f78d7d0892208c1f1817f0faa0edc4028d0f03420ee41ae835b0376003a39cc1ff10b6335c0de81ff1e02386a35ec6bd03fe335c70c46bdab4e37ec0ff941d1c2207fc231865b0b2a12dc05f815901fa381c30584bf0eba07da1f6cb6508c607fc93e8b632b4e2d6405f83ed19ae259a1f6c0fd16b6362c42d8b5d0ec62d9a07ec3ed01fa1e6c8fd8ac925650fb61f686bc8b5f216c6fc45399be6020c5f94009801214e415382b51dc914e677182ab1de50fb60ff83ec892f0da41ff4469809e01248e043ed9a220fb2034c53900d10fb607e83ed0b5e19743cd846910c2216c9328c7d1c262ff42358dfc88d316bc32e833b0f360fb408280fd159226d4932873d08d2125c7128b97065210ec8e54497820a21747078bf91bf2039c2cd8083272e317c0028893278e44a4aa982bf209511a67008c7887db0fb45648e7701fa39ec3cd885f1c210fb61f685af0cba1e6c07e8ac908d21ce4564885f1efd11a6082926528710fb61f6879b1592328c07e8ca710be31ea1f6ca41159216bc07e83ed184a30a4073859b09ea04145908bd908d223bca1c43ed81ce138c2cd84f50c9a04140be846b0c2229340418c2f26fe3a3c0028923114a4f1c894833b0a1a412c75490430d2a26144b084970fb21f6c48383ec8e73499472546759e0e0ad4782456f838e2a8ca1e444190c22bfa07ed25d0bea16bc4da92ad0e7a110439c80fd01b615bc33884dc81fb19d407e805529d2551a33ac63f0ab219d442847398b5e1af492e85f1196215be00b876506761f722b4c075005911062d792ad136a1af492e873d0be226842b481d10676086c22087650f1d110639c84410eae1da442787908ad315bc2b486411546077239ed0810e7a2cdc1a389a114152cde8408d1695372ce4595895f90c22cda49bcf69056a3d0246bd36911ae4464163919691af0ab415a91448f9b107c38d4435886a50e42168c6b16aa37ac5f58dd908d6372a21ac43b086a36e46df8c61169a36d42358bdc8f671ecc75c8ec305823af23d9c7b305720b1c77247b39de60af4771475f96d2002477982b11d791bf606c822f141500e62d3876700723322273d51707fe0a0a223c44723b512e69c48f99013d03de25c84e701ee3c92273c2bd05823ca225ccf591e5e0ae47b94447858e44b21e6c20d283900e617b8039280103de1638f4e80731d9c17b80390b4e1e3c38986a3019e1a2a01ccb7d052604041e6803905ee0c2418680f70ece033c1a187631446169c32e8d8507fe09e413d91bd2282483c74186fd241a4e3446b80d9200d0f361e685f30b4e19521e6c30d0612169c3b382f7052600e408080f7088e0f3437e84b90d9a1e3a25cc3430b4e1d8c4da865512be1f1c31092c704ee0f5c25c84e70ebe1ecc6c48ffd1eba04548ee475f8f9a24dc3af848f1e9d24de24791ca8f9b123c7f8475f8f8e045454d929323b1139e24a87c70f6636247c281191e0512e63e3834325663fcc80d84b90f663dea25cc49b201a48548a488d7242d0f3617b940083131cec05486f10f1900e617b80b50ece169c01c878f15de06a201cc5a70ece0bdc1e680f701fe02d4149829d0072062434585a70ece0bdc3c743cd8d5e12e20c4c21f0f9a062429c85f909da1abc2b48a1700ae0f3201cc21f009e547401c875f09ce268449b4cc98b2233162f98654997b1c2c053829080db02ac036802c997700dc239444580ba11149c54cb3807210a2655c6e72b01321e5a283db01f131663488faa836317c40d847e98d8a1fa238bc57d0e2d01a6034927b013d01a6031806898471bec1ff4c2182261cc2407c96716b212fc5ad45d3901e174c3e348d7822e152411488d70195307e1de83bb0639287e27c8a1f10a1) (ReplayFast.packedGroup 6 0x17f42fc85c50ad1205e85890f3058e43b23fad20324220b1c8a146258c4a4d123d8d03f265e0b1c3d847efa64a1fbc15a82c7223d1fbe8d682ad22b51f3679182b51e5d1ec67d6903e8e7f40f43e6416f82de1cfa010d1b500420acc3d84211a2323f6c1629194804b08444d880248fd346c491c82ad22c11f762dc87dc88071f1ca4f867308051f765b585128fb3063425b47cd9f1a3e2c1568f8e8f630ab47e2473f867a076a344c68926610d2e106834a8cff19fc39f479b91a21fd4262445388a60b9a3cbc7130d5e1a2a3aecbbd06851d467ed8fef054e40123a0c2a71fed19fe67488030cfe402416291448e7f33a46d388031dbd1cf615a90088e733f6c1568fba8e4f41a490287fb24151c065ef8700804300847f246ef879a1bbc1a5c34b23d51c8e7c893368ddf08341e64023804600547c146bd804e1af415f82b9054e42ac4d48fa68d7b431c15982ad1f5226a485646258c4a0ad415691568c4b447416391aa879b0f3408280f3002e03f40d094771a6631049568bc31a6205f4041859d0c221af469a80e7185611ac61784e30f6a24d40dd86d71a760f5c51c8baf02b234dc22493cd0c3e18940db8d2507a220bc05446bda55a51dc2d387670caa001466485f32a4614521e6d33d167203cc595834301fa2cbc3258d1d041a268c1e68b2d19ae4a4c59885970e82259a33bc47504862ee2079c0f315264cf40d080f302ee314459d89550c3e2df49b38bcf1ab216cc6a48c2f1d320f7c3f28d228c5702ec5f18a788a2b018c25c40f381e651dc99e876303424ab428a862b10c22f2a315c0f328ee4cf43b181a1255a14543158861189918ae0799477267a1d8c0d092ad0a2a03f4244895f0c5635546a78d452a1e30bc69783151b0918ae079933d28ee1d8c0d092ad10c214565e68b39189e515c6b440f3802e1fcc28a9477267a1d8c07992ad0af22f3459c8d57189e351c1eb8c2e8af31f8430f93671312206a28ac4f7275a4cf43f0801703421d94ac7958d0dde207c413882901fa187c95695f30f561d8c9b3859506761e2c390814f2afe287c054868b2552019436a827d29d218040d48159063e038428a88b10af222942178bc11a2650fc69345158a2a18acabb8c3d188e310c622943f129237a2315c817178115e645788b311e2253c420862b0c9615e46a5464d8fce3f0432641fb83f62ca2004c2a513520022335c7050e4e26543a8457b88ea0c6a11fc57b047d0eb61d68cfc8c9f005c40c464d8fc225d2305c59b17190dce027837288cb00dc232424b8322092a2f3c21f272517763068fb28aa30df47f5454d84d62c5a10ec7a70f9901b610e806c89ff087c3f44425841613fa1b5c3c12851083e23a9551041e1094417836b0151088611087a10151037610d80dc8a73184498144c58c9a153224cd1fb1cc1109e06c8a2e87db517c2ee435d8eca2c9214cd55105310d6ea8c939f276a28520fbc599097e0d6c089810d0e7e49ba0f4c95913a225644a289530bca12fc3239513020e37a20ddc4272aed05de0bb835d0772115442f885d255a4cf407e8b951c8e399430880830b3a28fc2bb81bb1ced05de42e933d02ee2ce41dc92ad267a05dc42e8b6f0c222df45c180fd16f2187c1ae817d08aa0f944cf8967255207a45aa81c303ba056498285e1114218c42f284b5108a4eba0f4c611094612bc5a44177a6ce16545be83b906ba217495680fd02ee38bc7298c5f093a30ba0bbd3670b2a2df41ae83b902fa115442e92ad01fa07a41f68611010615dc0708acd1aae0f942a081a31cda228445188a525524a844a089211e224c7c6ec81b70c5a18cc0ee8177093251b43df87c11862123c1a3829305ce0c7c12981f6893312f49e792c50a9e030c5f0448f865210dc24f43ed96fa4ab471b41e9a6ce16541ae83b908aa039c51f9053265a2c1c29a95770bc6179c45081e9116615dc4a788fb0e9a187c1ae83b902fa115442e92ad267a2acc1a386fb09ee07dc3c594a307ae351c2d68eab1f36204c39d87bf1c790ee61ae845510ba4ab499e9477108603f46138b01181a30145be861f182a138c99c84af2a810d7642e933d034251dc5d383b906ba184442f885d255a4cf40d0947701fa2c4c6458ca31932020c5be92a91922313c1f2930307da030c21b90051dfa202403243ed90ba4cf40d0885f19462df464880fd19160ee464c835d1626020c3089477189e0f9498192ad07da126c27b81f718ba20243ed817f26ee01944508e9509690fb642e933d0342217c6518b7d192203f464583b919320d7458980830c2251dc62783e52606138c95692a9068e0fb4032880903ed0fb604186111d263d3c24796011ea234ac23a81590c9e31721dcc35d10ba4cf40d080fd1626322c2a08c4e86bb2174956933d034232021adc935021232e20ddc0e1037507dea3b92ad0c3e005c37d8347267a2d0c33586250e5e33c42d68abd0fde28520f9d47929ea53449628e8705e1075e33b821b0d0a1a2c65641bb8b4e1d9c66441a18342003c25b8463017e05640ff8cd70cb2196c96685f70b2a444407080f30376259c0eb81f310c2306a0f9c08307d633ea0ebc1ff19ae06ec07995a70342003c5d98a88837703cc0d0800f0376218442f95a71766392a0ddc0f303fe19642fb84b722220384ad392cd03ae50740d0800f02b206ec0fb942d12a6))) (q (q (ReplayFast.packedGroup 6 0x5504aff44af840e05f40bf8b0488bf079c25d41ab8356362476a824f079a31ec7088e991bf50f363eb84331b75093e5fd8ba117a6240c5ee41ab849e06ac07c42c588562faa127c9671daa10e42158de083571f5c4568b132c023b52095c1530b7e170cac480990c3e054c00b812b049e1b3c30d863d0b7e171413e81ab03b90afe30f87e1029e079c2c6420984124f0415f82c51d710cae8e1849b2411054e98495f3002e079c3f0861f28ea0cac13686eb0dea0fd44e68a0309121b0cac785c31eaa117c0a9801d09e60c3c6cc83cc89131c643868a78879b33cc53c43a583aa49f2195d30904e657ca0f5d0810ad9079eac79367002e2624af987ab0af20f5c30f86ef255a3cb44d189e328ee03f43b187e12b1a1d94a798e9b104e20a4add844906761e2c0a7868b2afe1cec50f8a2500ca4aa427884e104fa53a411181a902b21d0c18f80a101c2079c0f5832b074e23cc47c92a1044a57546308b9f287e318a195c2ed03020cac21c8f80865737646e9933916a90bb6b008c6083d70d4c1d288f3254207ac1768433085631ea176d1b723ea463c8008c211ebd079eac6881f29e60f3419583a711e623dc95085e5137a367c176862d0c96079c62b43cd9ae235cc59e8bd1185e314a195c4330856361a176c7650656263c4c4882481e710bc411844d0372081c78888af12161044459894f10c203cc5c7876301fa4ab45c08b7725522db43258535275e0bb4751833b211a3b82079c615040e1f8433389b5002e3c4445788f1085e208c9c980f31206110c5a283270eca03f44c489a50f162d043d58721138103ce07984ba879710041e689e5096a1224a7987e513ce23ac57e83ca891312d41e6861f091212bc5c944b5879a279425a84c509ca003c5a544e589ca003c58a44e59206003c59d44c5801e2e6225ac207079a27943f084b5169227d458988eb1e22199c4588967114a177459c44b58fc23a6c5878b45120612ea1e6c489079a12d42628b9512062a6a262c207079a12d478888b11202112c4309431167112d625181a108c612dc4f3818c879b0f345a48861168d12a63ec846289472c4c220c86116210f3624492b329e62e444308b8e840f081c57d8b010882003c5818b012b1e187c57c89e315e62bd44818af729e603e21e5c66712cd081e1a580f8830f03f407c417380c600b2007c17310862e4c103817302ee061c4da85b328ee003c1e683cb02ee2d6457d861116122d3425184a8879705dc0b98187136a16cc5ac947715f6184410383cd001e2c2407e92a9038607740ac83cb0c6213dc59f83db2ab90f2e0c389b50b6603f40b981772552070c0ee815928ee2bec0078b09040e0f345ac85a716ba0f2c254c4f7167d0f2e0be86110fb60f6c25a945a830f081c9b3896702ee05cc5b280fd16b6081c2d385b316ba2d644078933108a0a640c381a116110efe3258aae830f259c5b28acb030e2d3214cc6090b76192c25a84c512a62ab20c3c18102fa2cfc0c38afa840f05cc42192b283631c643c541739346210c1a584e4813b27a40d889ef02e627744e28177034227f44e4857913ee0fd44e7809d13a506c60b989dd10c227da0b9c34b13d1027643089ef10ba27f4ac7890313ad01062598041110e4324493409b8d6656a204ac19901f100262df800924ca4e7a029c0d100590026004863d03ba086c31d86390b7e17142fc85f100a605e404a852d04da081c0b940958b8a16fc029809d02f100262fc85f1012a002413482670a59025602785bf0b8a17e42fe85f102f2075404e927104da14b2004c3bf0bf217c404a834315a21aa4296809b001102564d4804f043618ec31c85c30bf217c404a852d0d5209b42f786ed04ae1bfc56882d90e3e06c431e85c30b8a17ec1e580ab005a1dac18c82991376298c6c28ee8879703442b44095877e17e42f8826f0a4e04c4004821b009e1714068809500590026a8e8008877f16ac2fc85f10a5209bc29342118e720acc108433f929244741628810804b0d0c3a3833f004908263dc93c0804b347c01287130686137c3a3868b0d5e1aac25483cb0d7900961df802505ce08241a18a7f041a077a104c343077e00942b782088723085410b821922c9082601283bf06862b5c1738aeb273e060c4b181df0412259c06183910ea31bbc25d4391868601843a88391072e3e724a4d19b056620424a2c945055e0acc8354945a0f60b14832493994b2400249bc9371f99241e4838fe88e833f943a09012926f3f3c1538fd0920f3fec15390169023466c7ef82ad1f7d1ee675082b91d3919be35e8151035f06bc37745818e920d0a255ced70b020acc1568fc8804b00941dfc343067e1d1a012c3bf009a07541a18b5f004a008a1dfc4ab0d9a070c38983bf06861a2c355866e8c3336a437744ab935212ac1df81d10c3219be96080608c3312ac0e88343054a4bcc3dc44ab868626a465a43bf86861d1c4d4834309be0efc35e81d5079612aa1dfc6ab06861a2c387874709be31243e595a90c322f14669951a82a7204430283bf02a5193e33c866f0c9d1af649286ee87971bbc92081ae869f1af41e5416f869e05ba39cc739200923be8ab901d058a486a468d207056e4012446c9371ec9210679e8f37056a3cca41fcf871ee20ad47a4415582aa0dda327c6190c9d20f6029804f03bd206656786448ad3) (ReplayFast.packedGroup 6 0x37c8ac947700820ffc095418f9db6063c60484a1085a21b2095c12b004e037c8ac94770082056e6c288d68257009c06f9159013251dc09b8ac100460104132804f04d254741288f831762546c192882b104e21343a3837703d60fe435986b528d617445428bbf07b20ad40c78c09045a2d1206fd477004e04dc560804105f21dbc18187730ed6530c4bc85b90ce6187466d89e303aa1d1c0d4815b0d66099402780df031636145428bbf07b20ad409591fe82b7008c0ad41a98ce62ffa0adc1d5004e1d7c98c8041150a1f1c9308da882a721846de412b831e2d1422b84a0813716dc3c9402782a6026c013815b025629e42f384711ccd056e0278580813704ac04d8153142a1d74030415382a6026a013c09b004e054e2538cdc804f19c40958343041a119c61f80268257083401280fd0686196432d85f50ac604ac357847110ae12b417c8d5e825720e40e5882910a1026e23893da8083268c04d8153002e1f8430f936724fa01046cc812b02b6118440d868d2b520c040d4857d109e0c3c134902505dd056e02080170fc2056c33381ed044a280a0adc61f0fc2026c22f947703ce4d74020815307ae49b46cc89e3064e1eac3b98857277a11240ad80f90402093c2158439145657fa127c24f08660afc6dd42018402093c70a82bf8fae1eec0be808318dd093e70c8dc116a231ea100c49f123e1b8c100824f115a319c645424f9932110c6f0420199b232542218ddc82b7259c57e8d8881bb081c4b38d892b6a22b458940418136054c00b87e10c3e093c02092ef0402053c23086b308be056ca3b83d7049e187c02089e301364d9c182874d0b2a0c9c9ae81e72b1e0c0c17c833305de1ec431280bf01f20b6c6c482bf01ba0de41768c7a85b70eb45a28daf089626dc632415b87ea005c16d40dd998e05f470587d71c210106127845f0c3e278ca3b809b26ba054c0f387e110ae4e9418088270f965624abf84610d621a941eb87e110ae11249de83270f56456417a95bb01ba0ccc3d88689071a10dc24f9349123a247c490890911ea22945a280f90bba37741a986290bba102c8f6815b00810e366c4924706f3505c6c042ed92061ff463a42bf9b7637044db8d6e849f187c00b87e10cce093c50182251a19093e0a98017138d08960f3935d0136054c12c880d0cf249f49b3861f0fc24e940f5863f0c86564419981d5157d08061fc891683db054c00b87e10cce1efc29841ab871a080206ec27528f902f67a781ab1fe1026e05e89a302a61eac00b81e70c3e037453c82850136271c112830f25c21a346d5881f28ee0f5c4f180f907ea2d140bf924703da093a112c09b017a037453c8a15015e187c32a80170aae0c3cac788eb0cfa2aa204dc0bd01ba29e450a80af013649f430f865526ba054c3d5801703ce1f8442b93bd274a45645678307061a51dc84081a907ae20340f58a030f8256ec13e8993084e05ec112824f9cfe398407c908b0975089693e80bd01ba285400b81530fc24ef453c80af22b24e940f3935d0c3e195442b8307159e268c04d848521020c340d4880d03d656eca3b827d1326109c0bd80d9013e49b403b8a030f820f5c0ea881f050a08946c484bb049e0f349c090451c16039c63a422583ce07b65a280f9097656d421c8ddd177632520f5ce590da906a69d2863f26ba005c0f387e10c3e118440d86f314061b1c84940dd8c3e195405e935d02a6005c0f387e10d6606a440d80dd274a280c31f8643104e20a43e58bbd04a6289472c81eb0baa564206ec77302a61acc04d927d017a005c06e81ed038e23ac427931883db1acc98e40dd82a61acc04d80bd01ba4c740e341aba39e4734820854b2391037630f865526ba03720d4c1530d66026c93e861f0caa02f49ae801703ce1bac37f8a032512071c75792d501ba16e204dc153013618ec9708099017a0c3c53c40bd83ce187c09580bd1d9633ca095c61f03ce366467940bda8ee187c0f3801702a604ac15f80bd068233cc93281a9101a1c4c3f0814f26ba4c7450f93a529d209f44c9938883530afc05e83410c3e1f8400b881b0d1a0c3c3758a28817b187c3f08017017a206c0d4882710521b0a0d4c017017a1a34224861f0fc2206c095927d0caa053c4d1935d02a61eac0f393a511521c3413782212b1e271c2429393063233cc932899d039e12ec0d48ed50c3e12d4a3b81ab09ca0e3c1bc80831e1506a6a3b89670356081c1f292da817b054c135880d07ae0afc0d482230c3e1f840a7801703ce19540f687bf1a7e33cc2a292650bbe157c2aa83f507fa094ca2f80bd097505c68e48f4f239a0b8c8b440bd93ca05640a987bf24fa268c9ae87ab002e079c3f080bd01c2563c475844902e20bb41d393d311e623e447a92a1044a247c07c95770336020c089849f18dd0bb625a84e508465804176843318f5139612782c588720b12211c17d084655da25ac4b51bf610cc6da44b5887210ac6e54171840e12bc0b883a7096a55dc45888a5033e18445ac843916dd12d6b008b0882e323cc47c92a1044a55dc0cf8611161502f60b881cf017a00b42788a5f0da907b693e861f0caa054c13583d702560afc3f0814f13464d743d5801703ce33ccabf92650e6e155433d88270c8a280c4bc81ed0632563c9c9844907fa117c0d5c1ab095e3b5425a824f02fa05fc62a44b58872)) (q (ReplayFast.packedGroup 6 0x7ae07e89630dde4cf44b380c31db1060e1b980fd267a2a7a05ec0750137285453c80fd0df630e451a809b179209f203ac54d1f4a07ac5de86ef01fa187c3f980610df614a41eb83fd04ca094c29881830d5e08cc04d87930b4e01d4a8e927d176207fc0ea80bd12ce0d34153832908fa4732153cbf51c1637d46178c74817b0a9c507839d0a6d01d630f8bbd0a52099437d85310082060c35787930b4e1e2c04d82331026180c61d82530a9a3e940f586ef01fa01840e38311061e01d41a4815907b214dc76a8a61017a125406d4537886e10f47088e07175a37ea1ecc9671daa0d3621b843d1c310d2600b83488307187c37d8bbd0a520994298881304a63e9437780fd0fe6018400b8a690e922b444fc8015069a1c0cb1081b10e262b5c239818307221a4c4b3896301860f6449b893906521e6454c85370e1a241a29bc6c126de4bf20d8c1b1038d14c65de80fd13be29fc55b86b316461a2c00981c71a560a82294c6fb19e21acc671434d81fa16dc1a6854d028214a40e383110f1d14a6357868b0df63ed2279d477107a13ca1dec4070e860ef2279c1df2332076a25dc0fd25fe1a2a19bc6ab096101861068cd700c20cda25ac7c70c3e33c2258c71310710cde19b84b0895b1e1c4da437d86fa1bba253cf0f14ba4212246cdbd1c3e10cc3a8443188621d420ebc21f03ad121686182c121790ae64a1881882df106440c40f1a9963ab475882b91d6503be077800701e1024e049816e88fb45a48208c59239d0ad68e982c320310a9e153956d056a478a153d56d05820a9c8d942b5856a462a239c741112232da1e6c3cd29a511c64158ace819b033461f4467873a0e7c8a843cd8d060b1c15e91d285c30b841e640cf8d2a033a1eccfed1ffa0e2c7cb413d85e604f21e9c01b003a5684150437d87b20f4c161837d199d0f4e1e989d888c309bc36284890ee9117e1a18d2b03ba06f458f43818702423c1cc913a87030e0c1c0906e88b702bc4a18acf20490dfe1bf82bd0582454a1bfd239057245821bec37f072e0df48dc437fa10e0dfc83f43d387a6400c1be900a87a70e5c1c58ffe819f141c35f80cf0dbd02d605a80ab07a5115e59181c68897141c34a8b87110d0ee622583b90106003c5bd43b997e20ee4607444b9c5e38c46f8444785de071c53f8332886b1bdc5f34423a1ee43fc78c90fb21b22434817440b8dee0f521ffd1a7055e406219fc33f23350e261c48f291e620e14793438987123d8c1cd8f5e87130e041c48f7687f3086c10f8a78879b0874322436f8ac61d1a0a6ca47088e0b0415c915a80d72d9459f80db13b60104a3b83ff040e053425b846303fe01340358b4d06de33b20a6c0db00822d8c5848537169a4fcc5b0406b80d6053492b406b905611f492b806b28850ef60ef81d9178a0cf20c8c7e503222074a6a8a04875b413c2a39048871f28cc368438d809e2ec21bcc45b282a503a1a9c1ab0ddd0bb61dd83bd06490ab69a487cd058e0ab47a542db9bfe039c63842cb9be216646f942bf8fca0ace30f881a845b4f0c7134225a2f6413c7d592328423413481d86751e2a4122100c56100a252e20f6c1ed0402465c1658fda84030acc39e41ed91a246520f5c5b30df1063e8d287e8831723bc0c582cb058e3efa0c5d3352291056e4a1944c8257084477f40db801e2d9a067c5071306261c49488831996030c8eb400b93c2002c01380cf0b62158c06d92650b42155c181812b1056056c2b09477104e063c0ea8ce10082005c3e38a5f03d6062c3d28d85241642548f2838b150907ae13282730d6d063e17c8f088257214c2fa85fb204a196206dc027019e5534020800b0b62158c2d081e7025649940ad947701b5056e0209477086904ae12c825d04a20bf434487b10256235a06dc027019e079c8ac800b0b6215842b1804110864d0406d412b90064a6a06dd2650a8a338406d826504d2099c095815b107e22347ba8f73100612320adc0df00ba03e42e0869105c6589c4019200825741cc8b880951081037e91982e32449036e09580df01b6056c138827326921a24171928b244904ae8a8911b2226454c3828ed31d9e04ac79440db8f8e036a095c0591909037e97a917a81b747e415891a6819f002c9328545004e01044da86550cb617c42fa85f70c4204cc45580df01b607540e88a95031e033c42b8851086a0c0417d863f105204ac2b28ab517561c04357868f2bbe07ac0f68225045a080491e8473245108b684e8473214908968a5847322a508061cf95dd1182227c9769049244e44f48ba41eda13e45dc8259231229a27fc917418f801619542f880270cb604cc45586210bea17dc06f81d1152a075406d89b524ca1514020830506061dcc17f8853086a18fc09585650ef62eac38086af031e07ae8a79223246e428453995dc831f063c73e8de51c3a3274226921e831f1c9c3fd827124524d547bb412b8ace57844d093b30f621a2494d87fb26e5037e242885710a60c14aeb400b81be19542fa861d0c42002c3a38327004e0104548865b041610341818773086a2dac91692171db6124c0c7400b81be26d432a861d276a18842fa85f30e8e009c0208857277a214417a863f0cb6162c0998b6b14ea2a4417d87ef001610d4134922d22ee488478a922a81bf037c0f387470255079e05782f510aa499c567412b804e) (q (ReplayFast.packedGroup 6 0x28ec45f84f50a0e2274912803f0b8e54e2106d15124661a5c8d18f73006a413c3a6917b04fe4b5c89e88c7070e119c3de91f3247632f4176935e8403075485181d1245a0c9c01a80bf074a3bcc142820108b60b3c91288e105e61a844a3917b227a4b5c1c38393118e47cc9038929083e09cc322923301be14cc535888682c300ec8279151074a51dc103833b02c2002c5c94161874a027402d821305aa42048d180a711b2219c2b8857311aa48b495c85b91d6e187466d923303aa3abc85185d902c2259a063c20d21f900ee8279151202a2854177841d018e08d47b9878900b6041c01d80a3074a0bcc8bd841325ae15c44668883011213d42dc8545111508d650a8275018f031c9129233202a0bbc50a82351ee6141cad1887d0e4a4b5c2324235942a096c8a89233202a00ec50a917b25ae231c46788bb12e208d4138915124661a5c33f930c818f48cc50a8423018e09c47b940c7942a031c43e872525ae09648bd40c7a2a24054083805b0076022427a83a5014610fc8bd92d70826231c2b888bb11123adc1bb80c70fb910fe12c8a14884745449198697202a00ec1778a1508463dcc21f846585e645ea21fc10722a2481c34b803b15da44f450990a328e213d431a4423a40e454428e825b22f644f41c994710c6a428a20ed04f202a028c916810b083a3dcc1f0825b22f51076827922d202a042c051841d246648b482783e104ba45ea20ec6970d76142449544158a061524ae095a28827017c56c43e180be2b721b2d2d722f502365a28509011a0f841f192550661023604686e107be0d921ecc1d521450eee352822087730e0419740c78a8a031a1b0c05d06c10e9610590fc871703e41c4c3e50ea10326064832f000e429a1c2c25f22f50e0691984651f4a48921b9c4f50a0e136c9124369875e30ca15ac2b524750d763cb80fd14dd04a6031812909710a965ba841d083e2672078ca7f01e20b9c38986ab0d1603f455a412f8b860a9410f8713015103c653f812f0d561c4c19b868b0ac61574078867b0ec21b943e240f183aa02bc53f8a1701e10d3e8128cb485830e048f7421d826a28da097c1d51969049624b866e81234e6c8204087809e26a459190570e923e9491b86710ce61a3c911809104ca099c12892051ee2049487d812f010e41345d8854503aa42840b4c397125904be0cc81d52141021e9199223024a45e402e803709663bbc043922b025e52e4434956503aa143c20f90a102d247c2097d179042a48cc8d08709014e04bc181923521de4b5c46387bd12ee25ac65e81470f3210041ba91f0825f468405392330e12085452a83af176e231c3de89770522051c2008375079d049609990fa8123415c7d29223135248cc8e6821d24560b040488125025e41349a88f71006e29c4819843e858326a482b9233043a1d44915804f239a0aac8d080af164648dc7c182c103aa43ea160cfa52446135485083970b9248144b3826b02323dc210ed057135248cc8e682ab234202bc0278a87164648dc77782c10386143c415821d23e243ec0ea90a107161d42160d057026a43ea0a1c6bf1f8e1b72048c04f1f4a415c59189a904360d3c05782c121f643dc87e875106ba43e40488547005a050c13595e320ce05448734143a1f204140a18f1906220c242328cbb21890d7687b90fb020a049c09884231e320c2c23290be8583013c3a4834f015e2a1c4d48b2306ba19cc7d290570436041416090dd21be43841b48127026240b478b91d500b600dc78a8089217a221418589712906438a1b4c091005a1d441c2839d21ae0da482c42c1809e1d241a780af150e26a4591835d0ce63e9482b821b0582440c8848373012200b43a88385073a43a4830836986d23f021b9c2c1020a049c09890311e3e11944868485061644321aed101221e0b0487240cd86ba165419d95d301990d7619d814d0b4e03361bb80fd004629e43d980af153e02ec02686190d7a0dcc1ae821d0c8a070c0664377867628521b9c3bb082a0ddc34082a086d7116c51b434d8e3a532a0aac9430c8a11dc0aa43498676104a0b9c045015605ca118c5570e2d02ce61889f917ca02a204bc86b0ea9006623a875918961e9c14981c3105e1f9430f801704860fd419995b700321b0c125857b10d60a049f181dd0a2a025c11880b32b110b1e1638035209644f48bb42bfa45e0b1c8ae4233a13a41cc8508f15214508b69238b44841315840288a9e83d702bc0e890251a0254520c1ca15177a082c279415b87ea0afa05ec43d086e387a04dc33b00eb01d437780fd0c3e010403080bd0b8e07ac04d8209142a137c389957f0d1612ec666814f0f6e1f940c1933d06d651dc93e8463039e4ccc2e892ad02b612e41c483b9098a030c5be820919ce040c76a8c37086e08b20c1c0750136285407e81eb0e261a2c05e84df0b8e55fc1198618813701d407e818309be026a0c1c075013607ac05e85c70dde03f430f87132afe1a2c0c187e5029d07ae05e85c700ea03f41738a7909be55fc1a440bd80ea03f400b80bd09be30440f586ad01521c4c17392f9183a2c6a0f5c0fd017a137c03a861f03d60b9c1a4957f1bbe335a1a4c2a7074a187c30c96210f064d9a153c0fd267a008a0f5c0fd017a137c03a86ef0c3e0184389868b09761aac0a7946b0fca0d340c18ccd03d60dac119cd2b1735) (ReplayFast.packedGroup 6 0xea0abc0cb0252054439288e3239e481c186931b24350546360920726224b5c90d830d209d04a6015804904de48cc35d826b04aa481c8bd8101209e04a491d81a713021c94988910a825300ac0248ab6820300ac94188cf12e2069c55b923a819700ac06580cf84ce3dca065c02b020209448bd82d3074a09a491980cf244a082402b86b5202a032c1b98128819700ac08082d3074a033c9128209202a09448bd854505ee032a094c2f71426041c82740cf805609a4919825122f6033c2a282e2819f00ac08082d3074a09a49198265240e09448bd951d202a200c06741018056468c132826704d209449038f73246645ec877805d018a4e2c46688cf110625c408092250d2a141c36f90d514ae428c53f923a82033e9401540cb9116413a01dc03b0055031601582df051a029480a403b818a032c01e85451ac24892015cef3074a00ec0a8802b14f2285405a90fd02023dcc1fc817302ae018c186921b030a45ec360915103a242040ba92250d4208a445c88c30e4a25c49889207035a04a427a852525c648ca0abc04503aa2f240e8845b0a1e107c0e281572252167c0944101830a45ec87e803b0056285453c815122a20e947798035271605ec463816f03aa22ec91290a30d4208ac1c391f3032a0834080818d08b5083650a8a79074a3bcc948857f0403409420f845a832b03fc1e9818d883e07aa0c2c03b00560c2453c417b805628540a8915127164af4106402ba2a200ac7b9803502a200ec10983a505fa0bdc180917b23460bbc360938b0e1602ac46388bb041a05bc91284b30d4225ac1158795002e05eca38920704fe3b741c986a5214601347e08b75252a1bdc126820e82f700ac7b9803b05fa45ec9c582f7119e246c8d1870b0602486c1b68273246505be2b0816180a22ec2015c03b04e200aa0a8c1611ee6054413881611ee605441c2803b02c23dcc0a8874d142a29e413b915124661a5c1fc8173008a02d403183a51de6434c9c684f51e563e0c19e854527720ae41868143225248940c681c5083e2b920a8c03b02c23dcc015d2070ea2018c8a88edd0726005c851804702a200ac0b982ee82c305848e7922d007605bc17b915104ba45ec01a91a305de021412d8273240d02169c588cd11061c2c02e808b010a166c7d0416f82c2473c8a88035245a00ec91986970d76142436e89831176576c17b82ef1f9645ec12c8fe7240d058603b803b064e29e40b0830904f9058601d832714f241e41938a1522a248b408c8035088a13d428192250d4e01444da84dc80774544827803b02c2473c53c817b1ee600d40b7922d0ae603bc68a88e711c64ae44b7865f21d503be8e7922d209e0434057874d1de603bc12d9207030a45ec2228e5b0a12140c3819233244a0a84838855b278906168e7922d209e15cc086874d074a3bcc0c2858f0c7e19045728200830b50dc5bf40efa45a15cc086805b06c202148bd887d1106223c4b788e901de19941988455060e486a0b7d04f02c2473c0bd8f73021a454401a805b007629e405783a51de605bc0ca8361010a45ec43f88bb041a082411a9225240e1a844868a43045648cc91d8edd07261b2435290a30776285c1a6416fa09e05848e7817b1ee604348a88035007629e4057874d074a3bcc103818504124894350825b240e08d48bd913d04be01347c181d30aae05bc191425f874a428c0b1947912cd096e0cc8fe2846b05848e7904f02f63dcc01d83a514f20824100d225121a09849194185a39e083445d88e51a2905ee0b0803b22a205ec0c2820100b2019c8bd92c9118e22ec11a8229244a43f475785610a3a57140ea92332476428c233947a846b011453c80af074a03f47c1420182f600ec022816114f202bc82791cf07f21d34016878b04c609dc8bd9207054e1274af3418582c21d343c7817b807601140b091cf209e1d341d2817b245a04442b98b7f24d61644277865d013d05ee01d804502c2473c8a8817b04c6019c12f9233240e1a5c85d8a79015e0fe41d28ef31f060cf418382431a020ae490d8b45083e0eac8f9417b807601140b08a79015e413c8a8874d074a3bcc8bd805f2592231c45d817b1f0608242ab92250646010c350816f083244f40c281d3037e573c7fa417b8452489475785610a3a57149198cc32475058601d904f02c23dcc0bd82d52346219c46a8b1d04b60d920bdc1611ee600ec19380bf209e45447788ef504e2080412d8275240e48b48bd92331cb6017c34b87030e16589c73491a3059e183c3fc88010a0213f410f8c3f11ba21d491d92250676070c0bd83b10d62255c5a2420182c23dcc01d904f22a2084c1d2827504e248cc12d92070d2e1aec8bd92d7118e1ef40c28bc900462f548d181750e1632f491284010966010c4b5913d0f2a0dd476e4185a09e45ec96b88c71252481c01d804522a20e94779854501a615842ab92250086131c50e913d09ea171ca3883931dba005c85181510f420dd449781d5299614f40168417258e06120b0c077209e00ec06391511ee60584087922d04020b548d1886711aa4ae4106ceb724663abc1149224840300ec7b9904f018e058487e81d52146043c9169151006a0804139825d1d5e481c8bd9225072630d2100d151209e00ec7b980c702c2043c87e820103aa428c916803500b648cc34b820d04b2481c0cc83930456))))) (q (q (q (ReplayFast.packedGroup 6 0xae00380010eca48e2003c02b007621840038003074a2e3a01dc003074a2e42015c3a5000600ac0138b608057000c31b4007874a010400189a31725000e0038003239e000491c83a51de651dc015904f021a04247b990fd202a011432981d5007601243be80fd255a1d94919931903e629d49da809f244a019c4c9869522f61e8c7d592eb0fe6200c24a87f1240e0f1c90d40498076000c8e7802b209e042480a90fd03a2001c329810d1ee60114a3b800124720e94779804900b2027c2dc89931096340202cc0c728ee00ac82780070006473c87e8653021240540e8803b009207fc00092391de616ac98c884f2436125463b80e71c19012600191cf021240540868f73008a001c0009239074a3bcc93c84610d721b3c365923322f6264c941809f119e13d428e8971244a1a5436e403b800248e47798003239e00ac8278109202a43f40e88715000e194c0868f73008a51dc1fc83a50afa168493687730ee2191453a809f13261e8c0548abd14f251fc38d402b805607fc87e402b800e000491c858500060fe41d28ef306220c5c53c81c722f602ac948823100b243f432981d1204a4944365884b0f4649e46188fb70efa1a3c91d96292465001e0638003239e0fe40009239074a3bcc91681170222046480a904f1ee643f405580450632486ca3b81d103fe4e3438a91290c3a0c443b885870b121d9c3b98a7904de149c35a87d3163d000e00180012472001c7b98267269d001e0019015000248e40838305209d000e001917b000248e41d282f9234643f40038f7300ba0124903802b011a09a4027923300761afc5d8904f03aa4a9485188cd00660664441808b09ea141c076408da1fa001c7b98049000645ec90380012472454413f803506060c1490d904f075e043c5db922d118e3abc45d92250d42024c115402b800645ec903805d000248e417c91a305be45440159233011a413c180921b075e08e446388bb102a024e1c983d8811b245408792251d5e48b2024c273000e3dcc1d2826522a200d487e80012472000c8bd9233005600ec01181d103aa428c181928d118e22ecaee95db24760e1c8f9892f257e0fd4201403b800e3dcc001917b000248e42a28305209e037c0878561245900ae75b96191171003ea3b80f8800f000491c800304e20c141338275240e4544919869710060892001c00105fe48e2000c02b0002000c12880c4800700040158251000e000c8e74007807625ca001c03b245a0004015825504a6095c1218f73240e02349194001a2f6001c8e780c500923dcc97d8151000245ec00380c500923dcc1d2830d2346003c769400180923dcc8bd8007018a00ec9168001209e396c1f0870b0006028c8d180ef202901268bd8007018a473c000802b009209bc1359233240e032490d80930202413a049c093061a071a064c49106d1024e3a6803b005609bc3c680c5239e0e94049849d16c103168e78001007648b4015874d074a045c088811908d240548278f7321fa02ac1c680630cba07fc9d3938c800f000401580c5000e3dcc1348380818b001c7b9803b245a00ac08a810f202a413c87e81d505ee428c13291a30066481c018c1990109001e133802a800300ec916802b000e40540008117022a033c8e74001805600c47b98157005600c47b98267000e40548e7832f11ce239458e8889259200042454031800e405401d922d005600c4065917b018a473c22280c909ea140c2a280eda58a4892062c02b05a603148d140cb8056032c12891ce8197032c00383270285032e0039015007648b4015904f014615cc085841322f609547b9805b11b2468c16991cf1a2a1984076400780560b7c8e782d923461c2c01d922d000e3dcc06592330d7609ac12a920722f61d4452988db11c6260448d832f065a496c1f3859b0dc1032e137802a800f00ac16f91cf05b2468c01d922d02321cc41978003000e239c471888114a602248bd850904ae48ca01dc02b0196473c01d8f730252044c0869015209e05cc8bd825304ae0c4c9039233243612440ba82d9065a468c47388e30e16073496c81a7051648ec2008405048656ea0bac02b02e645ec12b923300763dcc06591cf025204348278113202a0e941c6816f0a8a489466586950a0e3ee20b9c03b1ee6032c8e7812902264054086904f00560e940b9838d02de151482b80de82e7032c8e7803b1ee644c401d8f730196473c094810d209e43f40b981ef2716231c3de802b0226405416c91a30836100438580ab018e0e947798ed31f42210c2b884872522463403786530c0a12741e3920682e7032c8e7803b1ee64e2c39288e3140e486a0a8c495243504a6063803b1ee6032c8e7802b0e9a04a40a8825725f645ea0a8c3a50f162d82094c129240e032c24e91ce82870c240e3412980763dcc06591cf005609b4129917b27161c9447183b881270d0c024821b01560e3404993b9225211bc0fe85a281274e341028092807700ac0a883a5009200eca3b938c8077032c015826f246604a48bd81510076468c38581c7074a13d428e92250d2a050c7d8854507190546065803b005605440abc25522f5054682791a30e1600ac360958712f6233c137897104d648cc90381a708ae48ea01dc02b025245ec135803a82530954015403b805604a416c90150196473c0a888c71112055c82781090146) (ReplayFast.packedGroup 6 0x564c0598011002a08bc06c819306820a4c511848700e2011c13e8b7d0b6601ca059c33b0df61e2c40983fd00920204abf867b029e564c5088735066a0fd43c880410dde005c0598253048a02dc14a802d01e72df448740b780c20cec22981a51966288c2438071064250ec2c19290816701841fa833b0082005c0599099063a296c07a848681670ff41fa86fb067609f44c9873516fa1464487945881030cec37d878b0e6a0cd40a78791002e4f3405480b3010213c4123860109d20ef448780b704fa04e49c48999078902de00b8d3f21320cf401680b7063d012619d86fb0f16053c40980410dde005c3f9863b0c861e7c387957f015220c405985c70d7201240408247080213a49ae84b904fa34fc4d9909905ca0cd45dc831f154a105c9288003014203cc08081290226050c2258fd31fc20a3480f41439fca409c1468fd4825304a47c48f491e76294c9724129a5ce0a247a2849b0d2a0d9a080c39102023d6c79f8f571e6a3d347a9870b2b7e12cc34a835526e10406080828911aa2c74094916d051a4782094c44b251a45aa080d18708964612079c0f3230645a48e8828d1e9d03ce0798113202e3f441468fdc81e73cdc7b88f6d1eea3d0c34a92fd14a62602077c1c301e903b62d681b113f103ae0cc90d903aa420a074c5c7210652040a589bf236d037e8ce808522e90376a3b81871819036e0be9298819f0fec72540cb887210ac6f081630589026604c885125e613e2064c64303b5031e07881ae818b552c258409398b6024a04fc6170da6134c54f409d99aa2e2a049c6cd0a2e2bba046ca1514f21ecc1b5408189da5092038c0710ad6426a038c07120da0e0c89c40718732142a02cc3c307920d4a024c4f10c0a01c436a403b87324f9a012c1bd1669000e1a5802501b605dc07e81a125662df45c2800326ce1de43c187870c3e51dc1038b1502fa27ec5bd92ad16e200ec0248b4b07be11440dd80e100ea16b4149881b10260c7c3d586ef01ba094c95482e68093026c33b403b804a036c0bb81a1256651dc5ab83cb09ee121a012c0030e424ab4a3b8207034203f43b1804100b201244b3860d29e64fcc257802501022de45b7803b172902064b38041255a068407e886116222ddc5b68acb16a501ae4138e4c80930164020876300064ab4a3b80fd095a1854aa592a906c61d5c01284490b8e01049568207034203f404e94f327e601245bc8b6f13e62c4c5ca8b4916aa184427181bb07d606e494f88c50cd203a407585e10b7a0204437404980820684220804101e621845a940038006012402cd4f300d61bba024c003255a03f402c861506921d942978049134d0166001804101fa51a400180410342128c001800700821d8ca3b820700b22e545c183eb28ee081c4b392ad01fa000c020800700b22dbc4cf8b95093654ec0be860d03660ed4040803b06760d241ad91bf04da4aec8954059887610bc43083fb16a5000e9569477040e068407e80db02ee2dc45bd8b1500b203f40d080db02ee4acca3b8207162a4ab45b8861116f62e644da92a90b4e2e1404d86ef08720f940468159260a228445188f50872000c3258833106e17a45ab83a704462f82046c61501b651dc1038d2b03e607741bc8327036e22d202cc967133e1bba01dc5970a6a138c2dd8647097e1e6a012c0fd004a2e040cb8b5c8057120421a40279fa20adc8b34007a55a51dc0d087630082009c07e8001000e50e4419883b005600ec5b18bf918f2383c6fc87b501ce078c0418159036e24d40ee92a91c2d00ee0138763034251dc956800700020104a1c80fd00561ca41a388370076081c5848b5d16b205f42cb84e300b222c44a685750e9a45649f9957480b303f445288c91572259c30a81f302b21484377403b804e1d8c0d09477255a001c0008041287203f40158729068e20dc01d8ba117e62fbc9e5894b0dc62ae45fa92a919ae18540f982f1038e28544b681cf01762af498385d68077009c3b181a128ee4ab40038001008250e441b803b18e60d24a7993f30dae36043e19398807700040d0876328ee009c9568041000e50e407e802b0e5220dc41d88330b3200ec63780830c26009c1a494f30dae315498989af100900ee07e802700821d8c0d09477255a00ac23581e303720fec6da402b9bfe2d6c7028c711be211ac5f840078676001c43087650f161bc49f991590f1e1e2c1fc8099255a51dc0d0876301fa1da442885f509f21f9c32c8049134e135c01d826d04ae01640e3831f03aa4a4400e8a650dde0f740158ad480b30a5c0f5829f02aa0ae40e7837c807729e4066829680571c0c000832b24021a64a9d8329052e1cac53c91951316095c5299170800f1d940d087630082210c000915906920cec0158007007620dc02c849d28ee009c0248c2324150126020804880b301048e9804993961e7c3ce403b972a39dc0738ca280571d94020947722b2009c6c2802b06760fe41a486f114360c3453c826d04de3d92015c33b07f20d2442186f114360c4c1868a7904da0cac8ca8ed322e1001e82890410e0a1274823826104ee40ec7688f068003000491c80070eca000e0018007005605dc1d29477040e03f45bd800124724ab45b8803b0c3e2df49b384f7170a1e045a593af12fa25344b388a529ca07ca01dc3a500062a04015c00700060e94015834b01b5)) (q (ReplayFast.packedGroup 6 0x1384a9285351296250451681ac84370434194810505a603f45ea80390b6651dc0d0800725524a44041821b209212fc0d8432fa58a0cb678c90fb0a0e43da170cf4f05c24732195d1a10a0e4672161cf4f05863bf218ccf3722d2044c7e84117822e4adc9db41179e9e3dbc08b8efc862f3cdc7ba8f6f23263c1a189d04d0a0e4122187cf7126ae3c1a183d0cb03aa41ea178c10f208d0bb6994874b29f90b8628391c8838320f40e081c3150d0b7e7ba92270a0e48d216dcf3722ea141c8bc42d38a564d44003429f897a188a106ca1529820b9a001c29f05a6000c10642d588f212a2169c00325390b3e30e8006859723143a842a7a556001a14fc003053d0a86188830505cd086e10d808303290a7e31b8041171d080e956800680c30184101429580c21232116c061045902f603080bc851b01845fb428b80c20b6a144c06109cd0a06030903884fb01849cc427780c2288a13ac061204509c6030935a84df018458f426780c2491a12fc0611e35096e03086d884ab018476d424f80c22b1a126c0611b5d091e0308a9c846b0184550422f80c237fa114c06118e108960308e0484430184701421b80c22d6a106c06116c1081e0308e0e840b018470541fd80c234d20fcc0611c1907ce0308e1283df01845f941eb80c236e20e6c06118e507160308d80836701846dd41b180c22fd20d7c0611c2106b60308e1e834f018470c41a580c2388a0cbc0611c0d06560308bf0832701845fc418d80c22fea0c4c06117a5061e0308bfc830b01846df417b80c235ba0bcc0611b6d05d60308bdc82e701845e1415780c234ea0aac06118f1054e0308c7682a3018462a414f80c231d20a1c06118c104e60308c7a8263018463e412980c23102092c06117410406030848681eb018470e40f380c23852076c0611c41033e0308dc2818f01846e040b780c236f201cc0390676342201cc0b7018e09bc01c40c781da00e603085a7016e1ddc664865b00721e1417381d5019e03fc06381ef136a1d8c32a93670bee188400b8053084e4a1c35e8125183e121a076c0cf0e6a169c05b8777136a1e1410d82e50caa4d9c2f985f50c42162c31f864103ba09b43e3948519561ea40c440cf8b4e02dc35180fd0d16331429f40cb84de09dc35e86fb04ee09bc9438352818f169c05b86550be614fc3bb865b0d461e1401c831d1746098412b82e703aa1af41108352816f0ceca0040098b7e00244d040b381664404859839f20b902ce05990b9073a4152059c39b0732418a056d265000d026ea7b851080d316840348f6e811f165c29a85bb0c1212fc68783be80e701840a940078166001c02cd33d0341001e02c8c8100b201cc003405981664cf405680410136001c02c8dc910c2372a02cc003015a1d8c02c804101fa001c047950f10c238b2047c007015a1d8c02c80e72b3622cc4a788af0372113402080fd0ca238bc72394770a6a166447d8c050e9a28f40ac80b7103e53a404794f51c7902de05680411c8e53c46c788770ea102b605680c7016e3522063c0ad1c8a320c06381a103fe4d3472440b7815a392c003809b1b9a391448188611b2213dc72440718e8e10ec03840b38166001a04dc007013602ce05680b6813702cc04d80ad27e62a9c00340c7815a2a0c00340b3815a001c05980b79c8a01047158e40816702dc00680b2816f02b40678861000d02ce05683fb1c9102b6003817710ba390a040c177001d01d61f28ce4800f0184003861f00ea3cb45ac4075800e00340568081020a001c30f8cf8800f01846fd8061015a016403a8c6f01662d640738081059651dc5f78df11bf214d40be8a8d0c96216c6fe8df7016e4cec3f387eb018e4e740f1893f106a07d439d8006818f0184a3b8bef1bf202046f8807518de216c6fe817d015a016429a80b316b2039c165864b016e4cec3f68d7d07c61f3c2fd81b7037219146da8e91017610a4224835111d902de03080ad00b202046f8807518de51dc5f7881f105650440f140b380c251dc5f780811be201d46378df902fa56e455540ad80c202b46fe8dfb0b5e01845be8df6815b01843b18df68103018407e8df680eb018421281a11bed014e06c805280e7218463f80411b4901c6394800080b301846f98e3700b2218471a405980c237cc0208e3902ee38ca024c17f13e100568e58f4f0a064722008c05907920f0c063400d802200541fa800d0df60cec00b879300e6285453c830b062202bc187827d04620114024809b00c201041498a2300821bbc93e81d503a20b84038407380c20cec37d8793002e00343ad801507fa0fd41eb876700821bbc13580fd26ba187c93e89e30b6601d400186fd157a30c44fc8a11279a204c3cf80ad01e6071c0bc829306220c3c53184a71daa032c12784e4809306f40fc4015801a1d8437d833b002e338c00880150e5e011c35984b4808f09ec1858a78802b338c37d833b002a115c2a6830b0501005661c8a78802300343bc9366801b1bec19d80170f161e4400892ff001a005403a80ed1685003650c92ff0df6005c313800d275633c43ef8def0e66422200acce30df6005c4d4828304f6011409880671a520cf44dc8a210fbe1c3c3888ac32afd004637d833b0f16005430f8010802b005c04d85ac8023278c04d806107fa012419d86fb0f16053c40983f50f2201043778a110102) (q (ReplayFast.packedGroup 6 0x137426b802f00aa157c2ac84b1000e00246d893d70a120bac0e5802104e62f1c255825d025600c40668085033225147ce40cda2ce0abc7e84085810a3f7483d811500062bb434f91a710162b4a018d06b223600c488940ab811a4aac2af8746813f043c083901081231d1c046c33b001101e697c8565001212b43a34009801201e404692f90b7e2c6c2b280510e8e075c04f80ab13d651cc04840ab80f2002404685b31635027e275833d141902360048079011a4ec499e808d811a0b4c048c00900f2024432d865503a217c452440918006416c03c80ab01fa00e40d08bd502050236001800900f2005407882e1000e16cc03c836f001100562b187830e8d002603c80d7002a0234004809f04ae033407b82e1000e03a404885ab2a3903a60668079011a002404f825701ee0b84003801501ae16ac1c64091819a460c04880a71e9e016c06b80032246085c07b8079011a002404f825703aa03a403c80cd1e9e016c07b91c9006e0234004809f04ae0b84045825301d503a67a791c9006e12cc8e6887d10fe218c49480e9110d03de7d2808c819b01e40468009013e095c00a80d7000603c40b785610412024408683308013023406b800300f23b8c00480cc813f027c04680f702263e948e69169000204d478a91c88227023482b807881ef000409a808d002a035c0018079021a02440b780cda0ae03c204fc079011a013c00a80d700060fe405782092a3a15140e0829d0386143c238882d013e1aa43618a170dce018204fc07901e205c2046c0d70006000407b8a79011a0af4086903706220dfc382830922260174767830d108e3682046c09f01ae1ecc53c808d028a420c08986c900f2005410491c9224e03dc00180010a46001c0418119019a0f34a4083ed161a0e7c4964119828a1b240a0880b24b209841a9409f81ae1ecc53c808d028a420c08980f7224e00d403c80150412000c2ec8123117e230444e889f029a04640a091b72b9a020c04f41418d92000c03c83bb0e3a08040a0414da106472400080cd079a520458692ec828b01e400181d502830c24891409f800e0004893869b006a472453c9083013e048c45f88c1113a227c26494810232098400091270d3600d452780eb1df628ea091c001224e1a6c11595dd02320f32089c00114f201e4046830b23a21c1400a80d70412472425991270d3603dc01a8213015e0b8434386bb290626044c1866d117624a41158887098e1ebc2a283cd00463e0c0269083070e0e4c8db907d149d023603c801501ae29e4104808d000e0b8407b916900ba000c000812303aa448c188830d0225048e00180070106449c8418123070e0e4c1cf91b7149e21941e64123a106449c01a8a790002556445c88bf0e4a22740b695cd290246dc35287a109fe4e2c8e8408d81ee45a402e912700f2005406b8a790412472405784f5011a3e0c026941321063a7c0b591cd02460a1c1e6875102331a948938387072646dc08c8a4e82470004893869b006a227c49888c1110a5774115808b079a0e1c07586a5236e04664068e4e811b16ac00ac07901ae000c82d8123028a075400a800103a230b40a087b301ee29e404681190622420c89391d106121c148b48fa1271616644638fd711764724aee8161099e2b941e6882d0f95050603c90570281051678c811921b1048e00a84f500f2035c001905b0002472c7b7814d21f20aac0ea919f213e0c44917830922ee01749c588cd119e220c4b890d52906480c136922a802b035c001905b0002001c00a82ab02463dbc8cf807b062248bc184830d0e0a45dc9bc92168247000406b80150556000c03c905b0232166c74b80f706623d0c78c83111eea0c2418687051e6e3dac3608ec5132e2c74091931107663d947af826d0402156c16940158006416c03c80151e9e097c0b040d781ae4d2a09acf4f05563d0a06bc5b7028a16d4003807901ae04d4197821c828b01e406b81350002087412a826d195d03ae07591ba822f4674281919e80f3045c0c18078822f045c1738fa5022e051407e80790a760b9a0a2c079267a1d1a0a0cfa505a5045e08b8141028a0b4c35684b0828b050403c85b10e8d050608b80790b6e05041888790822f01e408b820b0289045e03c86a30e261e0c2d8874480f3000c10d811700f216ac003825f81fa0d0a089d1d1238e1c149bc40798006086c76a81130002071c188825f04aa0ca47f891d101861c14a3b83091cc203e418c885d00f23b3a12fc0031daa044c0e38311142a000410d81170f16146c2d98b8b000e020c13686fb1952097c3e382b484bf20dc3ff94771849044e08980031daa0b9c1848713068a1a2a089c0030e8e1e5c10d81170f0611cc2d98007258a0b842838113201d086e7a78efd05860aec15480011e520d747a140f186520414169825f0b26086c74b83470ac6000407b82ab1e8607040d682d528ee03c40a980f901e605f415cd3810ea1070605782b908b607021a3c7470663000407b82ab2a3a3d0a078cb8b28d651e407880f684bf0ca408282d304363db407e80390b6606845ea80072522448c78392970516097c25f80e70409086e10d83310682499400383438106003a1a0c10517aa2ec4a3b804d01f212dc0419291066b49b4003433184360434194811305a616548919049209a194c283800724ca2444296822103f2) (ReplayFast.packedGroup 6 0x8480780271f7a1a8401e8fd10112404c2838305135a405a044c03d004e3ef47e8805d00aa002403f8f8f05ee3f74010900f0d423a940468a6d0d46027480b86c10e1608f446388cd11761ef4441822b060202240018273200a290c1c9837b20323e748008b75284e100496382910142027c6e287471756201c0e485a124a1027e7eb85991f410226082812d0112140c808409d8d46072a03fc021201e009c7de86a100aa023401e8a6d0012038403f809f013a001c28390130d4609741398fd1200a029489e81cb202d02963518ea5072a0e4c1bd801720323e748008b750f42509c23a80a5064a1c3436280a8814b0a9416b409d8012023401e805b0042403c0138fbd0d42015453684f5013a1a8c12e82730dfe3f44802808b098e13242a285c712d2090480b913d072a1f2480c408b924e227c49887251182221411c822b07b6022a04ec009007a016c010900f004e3ef43508a6d20260294115809d124e227c4988725130e2214946808b1fa20bfc12c9017200a1aec1f486de813b015401e8021011a403c04e9012814b015401e8021011a403c80988c1113e027666585450e8d01fe00180798672002202ac03d0042009c536800900020bbc02a80790a2629c42818931110a0bdc04e93ff0e4501e6013803d001201fc03c82ef0006041c074407f804e0bbc00080ab0011015680782c92295009e0108009004e01543c3878505a5015600483270446009c390805505a223844ad803d00fe3f4402e82150042403c01b84b30d5e09a41329013200a4f4c94685070d7e1a542a288c7119a233c3a28929110625c438188870116435436f896b0c8e1eb42e74055801200f403f802700aa09a4010800905a602e416d80a5025a0c4a052c0210012000c04180c10186099406b9223014a413490291a1060a0c0416f870b2716231c3de829108020f3c55188d3214205a491b40d780420024283928d01e24124467919d060a0c0448d82df27fa485205cc0b904ca000c06180c101ae45d481d917922e21a5418282f70602332c8be916722e6249c44f86bb0e164b644c382910dbe1004204880122de234c8bf40d780ba035c8269205060a48d49c588cd1106435455190a081af017400180c3251a0b8c466920111064354551909c817304140969049209a113c81d4055807a01fc0108009020e000c05c805505a604ec06b90bf020e284c4bf40d78012000c01080d705a502e65378027804201541698027000201fc01e80090172001c2da800305ee02ac052810701864124171903a817301540138009007a008405c900f01d603c6001810705ee4122075c02105a6002406bc13b065902e602a8027007a0024283901306720296001810705ee413202ac2690011009e004826900420004052807f004e00f478a8054814b403c15b919c80ff09440044055a3420adc809403d807a01549eb8021001209a405c403d9dfa01547a180a527ae4db40108f6d0012000c061826904a209947b88f371eca1afc01e8f07060a0c047ba8f6b0e160ebc11d88c70f7a24a4148840100fe270a01ec00900aa4f5c1348f7104a23cdc35f80211eda1a541328f651dfa000c0618f43014a085c9b684b3007a4a9402f88c711964b444948977120a132c06b8f7506063dac1d780eb1ebe270c742814b1eee29fc78640eb8b8e00847b68aa31e1a4bb40ae815f1eee0fbc3f9934281af24a43de821700423db4259870b197a25ac200835f1ebe01fe55188d31e1a4bb47bb4055801201fc38980550f0a4b2a02ac0211ee201fc00482d30f0e0bcc79b86bf00aa233c4b881b5066e3dda05cc2d302763c6203fc0091dfa00041648f2904d23dc400080091dfa0b2479482511e6e00847b6869904ca3d94401930d13021c9402ac2f725063c1a010c0090042000403f80551dfa4db41648f2904a209941348f371eca0bdc187405580fe0024010800100aa02e4177825104ca09a40139013251a233c4b886911b4e4c3205cc05500fe0024010800101570bcc17a82f905ee3f4480690171f1e1c14360872d25ad015603f800900aa000c01080010592041c05c80e904a2099406b82f72076017405540e985ee1c8a06bc2f7208d02ae004802100020bdc81b82690156413205cc02100020adc03f800905de09441328269004e07b48d0805d0157200c7a3409d821e04547c7407f80aa0084004805101560cec2ad809d0172035c003807f002e03a405782f305ee15a4812407f81ae001c05c809d00120154055833b0ac2156c0018021000218ec07482f905e60bdc1008b7303aa51dc07582bf1ede45348bb904b058201fc4ea40eb800e000c6008083062d03a600183430559035e0558561255502e600480550156158400180b905ee3c64064d0f9021e40ba05cc0211e1102760559265013a2682055cfa50012014402a8a9f0042000c1568bb10f62043c3f78f831e120754868833b00024abc344869109ea016c00584b70cc61d4c042818f05fe4c8473490cd223502160009483108e2604312872505f64b2499040798276129202ac07900a2015410581de80f301e4a3991fb09b101e60108009041601e409b812d03f6077c0648c5b03b6005c7d2946f01720cf409e83d305f20bd49d1818b10b2102c13b407984161d2a010c08d0e8e157c4da8020805f082c09f4021811a01e435680ab1342)))) (q (q (ReplayFast.packedGroup 6 0xcc000825104ca00d40178095046500d601980010012002c134825104ca3d941878f368067009c0048021001609a402a82d2802b00840048027001609a41698781002a1abc2b18ae6802b0024010800b04d20c0c18282f904a209940008211002a3d0c7b28f371ee21c24053805f2506231c3de82910802270c4698f7710023d1a00ac00b004e00545684031816208c2017c03324090056004802705f2002c010826904a20c1400082111e12016c1818a6104ca19cc3598087006200cc00a802e8067480478a91708063467478a9166802b029c00a402f8016009c004802104d2021c12888c710fe4a3416d90d503aa41ca00ac0010e12021c44d87bd12520a442008409002a48a48f693bb06ea08cc0a3803303320e5c0b340159e2a221c8b793bb2389002e004801505fe00bc0048027002a0be43bf809d0ebe0004362802104e60c0c46b86251e1200c4991800b2aca49e2018c49304a900be0048027002a0084169878106de0084004801505f20004156868926423c548a582b123390056004802f00620bdc00a403180120bcc0174015804e008400a82d3005e00c4046836f0012008404682f50002298401a80010012009c01082d3026e0bd400181e7043e12a4a3b80af01f209bc041829d000e244c9368cdb0c3a499429685430402095425085ff07aa11445a240359dd63b1c78a8eee806300540048f371ee23c1c94188cf12e20cec79480211eda010c3508f750012009c00a82d3026e44f47b88e97005e00c494793ef1eee1e8494a803529b200043829483222a2ba201ac55704020762018c02703aa3c6200ac027005e02bc10f8021001209cc12e80151eda3ca47ba8f651e6e010c35082f71e0e44f41c9839506f63c347bb8f5f009a1a94a138b7503a61bdc4ab4015801201e412e8273005e009c010833b05ea0bdc0188015006e454c9139051248a48248be921d006a016c1d790ff047201fca23403784e6097417b8031002a000417a8285017e0c9c382803b22963aec75f82cd206e44fc8899149096600dc34c88df00b61b049c583af2166231c46588cd047e075444d8905110641ac0cc90d509f6141401e83ef0fa225840a48166807b075402e9104807709cc12e82f700620054000803b217e4e2c46388bb2ab202bc40b8eb3158a2ac41bd804d21ce3e0c5ba85571b4500ee139825d05ee00c400a80010d3600d40ea803b00fe44f4139807f002a0004aac88bf113a075412e907322e206642a8803f22de00f48e2407f83aa249402ec1ab007b1e8435281d52b6100ee01a90492076411c81486a127160e4ca234031800603240ea803100021c4c35187450a8a00ec0879037007a414201dd5df244245348bb922f2096427c350803b227900c6390803100ba45345a7922f058e0e4c84f405d821e40dc82883ad007b41247eb903a80630bc43fa402f804e0084004802f007a023403f8f75244e00c435080350e8e09cc12e85450ac648248be922f00ba140c04584c68063008401e808d0062009a03fc03d011a00bc013802100fe00c40108f6d00861a8474b808d004e0024042827304ba3d9479b92cb0e1e0a8c7868393227a08ac78388b906021c941478f6a810b009c00481331e3101fe01e808d005e0084004807f05a6021401a827304ba1d1c2a280a101120e4c91091770d420174a2392c8811300d405083930332037c01a86a10a061db2042c03d004201fc16986a3011a009c04280890a060a9a044ceed213e074c5d54085a13a075487b407f804e00f402ac563012100f601780270042002400082ad031e0ac401e8117054d00f609b8003007a001c2d985ab0682002ca3b80f9000e1ec402d8f0924da07fc18387530332021446b82730d1100f609b800301060cac3c4800e805f00840048f292296454c88d84b3006e1c2c10b802f00021a6401e825d2642017436092c9118e1ef44b5879500aa1ec40538cbd12ee10041af814706ea44da02ad11b005e00f40048f2904ba4c841808625108e3b4a01ec021229600bc000869922363ca400482d30d12141c35d8007135a444ca41898125b225bc2d9870b04860bf417d8b450e9e1ec43128459197900be010914b1e52009c004808d005e00c61b782d2805f00bc00a914c805f00dc12e8273216644fc0ea8030804f008401e8027011a015403f8089012640dc08380a3005e027c1698db10d46029488981cb07c212aa052c021013e0b4c12e8008813f024c013802f00fe00f40449037020e000c04f8008805f01fc01e8089004e024c81b81070006002401780548143480c90092091fae45c2049c09300aa0284389808d004e002417992cb04fd024e050808900fe00f401080090126000c0788107018609cc12c903b05c64132049c05501420024017c02f0276024a017c089005d028603f803d0112009c39f810700060abc010919d0d4229b400484151b62027e09d961e811301fc02a803d0042009c536800905ee0bf4150830109560cfc044812d0006030c04f82af019a4674171938b0d424f444638273117624a40958a43045628741ff837b0b8e195c6e3409f8182147c536914b2236444c259870b00ba1b049c588c70f7a25dc14881470802102489b809f12d61e541ba409f8d3a4afc8aa4089804e002417b807f007a36c408a8339000501fe004807f1f1e0bf4004807f1f1e) (ReplayFast.packedGroup 6 0x3e4ada817d07ed013e21d8008808700dca3b80f9071200dca3b80f9003218dc021804f00a6375401b40538c1a05f422a81a31142228c95089412aee07940738111021218b4319885d1cc239cc2a784bf0669013e01b947701f2013c00c4043806e51dc07c80190086013e7468cbf0ea1010e01b947701f20064306863700c221749b38c9f1cc216540be845503460e8445088a71ce64a8444b926d000e0484061817d10e651740ac80bf08be07740db81e4806f00dc00c80610b8e51dc03e822c806f00640d6947701f2054c0be8637000e020c15c4019a8ee18dc07c801902a603b4079861500c2335c4da8751006e001c0218a7b03f230bc74c87e5190d010ea3b80f9000e184404187510c2a041494b85b90086070c0df81cf052a0784a3c8a77257e4b149f740438ae208843a88595035a208407c817d048e08d42c981051aba07740ac819d1142228c95088fd1322250466f80b701f606445a28c8708ba1f6caea924d2b5e0edc42486330d822ba41aa866b03ea1c2c14983332bce462201bc9b50b2a18540d6882101f201f437f926524da2d14643822103f21174481864b01ce4e5c0f18535074202dcabb893f036e07d403b88b31aba0a4c199894f038e02fc67540199bc600646b58e8080331d4400c947701f205f431b83e5006e3c444588061114a4a6400386ff00fa4f345a2810106e21c1a01bcd031bcd006630a947701f218dc02180190ea20f949328d99000e30bc02940198ea218540e18d5d28ee18dc01b80f902fa0f9400c800725322294490848f05264aa4695844705de2af44d34019808651dc31b803701f2013c21c801911424a84abb80e71b35006621c8d9b28ee03e442f84391d1210dc98b83e502fa041407390532aee178c2f588b1033e24041c180190fc5013e02193170c6e00dc93680530b324cb458388a10c2a070c6ae800128ee03e4021931707ca18dc01b8053009e0182029c85d1ce5013ea0984f50c2a16fc0be810501ce414c2cc95770bc622cc0cf894f02b2217447d81e11a5651e44da87f701a24abc902904d101221e40814043a8ee18dc01b81c301f23a34030875108720f940218e6307e201c4325804f00a601540ac8d2b28f202fc25e89b524da16545228e7480ab51dc07c817d0c6e4c140cd85e300ee4ce46ba4053a8ee18dc08280f911424a84abb926d0ea5013ea3b80f902fa18dc0039299114a248424f832705264aa40e3404395c6070ca3b80f902fa18dc082898d24ca28040038065010630bc94c80091cea2284840806925423bf40859576806f018422a8451168a3a342249551038651dc07c86370fca1d4421c83e5006e010c0ea83f504961d0c07d829b1cea30bc00384cd26a60fc410784470dd2193a021c3f521d900de3f281c30c2a16fc0828d2b28f20f445e2820f136a33847578e5928fe206c01b8420807f05f4456807508aa191c731403d8b56001a01dc38b04e900de1e09508806b2d1407c83df07c603d2019c42d001100be2d28006800b0a5c0024029914a289c985819a804f039c9e58c2f037625442488899023d008e4cd8c88804342b4789810d205500567908d9521c9004642d80ce800b29e4387871109121a141738015000a506c01080530b8a1912002c00505ce29e400a81d301b21c3c38894cb15861714593400585ce005406c868514f20044002870f0e221224338802303a212dc81285c5005201b4013831c80530c84013c0990201008e173801501b21a140ec81bf037a0cf4173801501b20044002848928ee008c036831d02020104660827880471224122831e802b29e4173870f0e2219e4338801480430114a0d833c802319e43428681002219c407780051f8236ca008c2e70cf21a1453c87110e1e19c407780052afa4092002ca7905ce19e4338870f0e2200440029081025e409432d400589120014121831e800b1a14173802114f21d1c06c8489000a506c5da833d25e5001601082e714f21d1c9d880110d0a0ea438787110912008c00285c5204900160e88af101b2014c1c7806d00de00145b58d5d149500160e880050052074457890251aba3b2477c92f912321a8477b402385ce008453c874701b24ec400886850e1e1c44244802300a60e3c036806f004e00148678eb5220e43e485a90c12996294c82f88b907322052013cb6b0c3a0bb2011c5c5037e1912010ca7905ce1c3c38886790ce21cd400ac12f069d004653c82e70912158c00a87350f0600440938bb1008a545a00aca7905ce158c387871109124ec400a902504860c7c01080ff17110086342836f0e1e1c4406c833d0c89005634282e714f20dbc33886810cf228c424485c500a6506c9f083f500c1004653c831f00220c82005c1c3085100260058009004209a4169803b0d662e2c01185450b56001c0178015006e51dca4240238042002c5c58009004e09a41698137011a013c0118b27006900be0108009004e002c13482d3026e09941288033000200bc01d80870d66000c16d807b0a0e3d1c40092288077002c5688026802b00cc00080150012002c010826904a209947b68f751eca3dc47bb8f0d0d3243bc40092ed2abe1b6a01bc03300020054004800b004209a412882651eda3dd47b28f371ee23ddc7af84b30d3243bc382821510024f7201ac02700120084005826905a604dc0278bb128ee)) (q (ReplayFast.packedGroup 6 0xa005c00b001d02860bb8002813f032c001400d801a000a035c06b000502762298002813319bc00140978af6003a04acdb3001d024e20082808123100413e408f89ee000a046c4012961022e3e9800e8113000c9f9800e810f1004a5f408587f6003a040c82b001d01fe3bc800280fb1d9400140798eb6000a039c761000501c6373800280df1bc4001406388020402009c06300f6004c03a4061a66601d202ed60302ae10cc0d240578802580409484330271012e695800e802b0e6c00a400780c21ab4003855f20ee012c02b805d1a160034a3b833b05110176030855f0d5a015c199805c800f0144003406580a2420401f40618666015c55d8a1500a241dc01f86b10c2a43c42ed405da0ee0144106405780ae1ad400c907700ab080c00140458176070c20c91e8803f003c00f8044807300e402a40598f06000a02ac1af28ee01640c68c2f027101363be8002808b05cc2178bcc807b0c54007403b8072000a01ac293001d006e022807b003601e2017c02f087610f40fe402f835e10dc6ab40258676000a00fc00f058a10cc0c6401981fa000a008c78b0005003e00c800f0022000c27b8177008235ea00cc01100321bec00140198022003c0ad817a801f000c02c80110082007c0a183a904ee007c0018011003203f401c800f040605e40f580e70375007e001801100320f7c0bb804100b200e4007820318da30bc6ed4011804a004401a802f10c2000c00f82030072182c6ec4011805e004401288611af100d601a803780b2000a01acc6b004a2184017c02f18d201646f2402f9bca009400c80111aee0f7c01c8dd7040630bc00f4011802200aea798002804b00440c280250906050c0638073003e006401c820308d607aa012c17b004a061403980c6804b06143ea801902fe031c101805901fa00e40a1817903d611ac02e806d136a06ca008c011018e0064001805901fa00e40bb8c6d049e376c1018027003f01b403f40118022000c0bb8dec802300440c24019a8ee05d40408bed00822fa44308bea801f01a493e4007a10241da001c00f000e006400181bd03fe12dc23189e31522056405f85f7059e16540f8808301c2046c44a88a5287e11fc5a24007800e088400184b702b251dc07c81ff0ea2006400f808313ca335c07a803b01e600ac2f688bc803f0b3c32c40078006118c25b804d28ee07fc2c9800700320094069843114120024031807b007a196a00cc0650005001e00189e500c211b4001c037000601f45a280190082007c0038e890596379a00fc0370006007c03e8b45030200640209477000e03e401a802f1cc2015445888a5253202b202ac07d168a00dc0018451003e0064abb80e101ce301c739402f8032151403840038032010401b80f5035a0154110802f00de01a405b8c5b19ae196432d80bf000603cc16785950e52154a017c0550032010407a807d168a00dc017947704e203e40388655016e356c167402f80aa08840d68019008203d403e8b45006e51dc13880f900e202dc1269435010a22c40fc88a501b600ba038c47b0386103468d85fb23d1015602a807100ff01a432d405580fa2d1401b807f00aa02dc126800f286a22c445280db0159015603f801908f651dca6193d907f601f45a2801900821d446608267017a18544d980c500aa293c17c93bc80ff006402080f500fa51dc138407d80fa06b400c8037062a02dc037807f28ee0a32037c0690cb2196c66b82cf00de01c407981f91596088203fc07d00320c5405b81ad008203d401b807f03f211ac1678085044200f432a40859046506203fd599003101f600c87ed008200dc00f80071d122b7ca3b80f90c2605f41f583151bce06e4334844d0bc2020c0ac82cf0caa1654017803d1ce639840738535175e2c1c99d84e1012e53a203dc1052c1d01e60828f8280eb04140814003a5d2000a038c5b1000501be2d4800280db16dc00140698416000a032c4250005017e324808e80bb12fc14c402b8b3a00aa02dc60903d101563f6864c80a7191c0fb403f89ea1362015c61107e5001e00c802b062a21845a2802b0032010401b801f020a001caaa8d1b2535001e015947701f20064020801f11622294024800724ca397c03883fa80570064020803700562d14a2089030ea100ae01b8019008200ac2269440805700643f6803728ee03e40be8041003e04144308adb1bca06e421788231e2222bc45892a11216229448e840f08220d44142875100763e6c2478443166639f41938007136a1204acc939304860c6c932941309a223fc55e80b50055007e001803700323cb4a2a95b9008251cc10591fb0bea537432d8007003e3a2424c8e731cfe0ed406a874d1d99007e0019473000e082c32d91fb2b725374a2a88611ce239f472f80d51596007a01bc153193e006443080411939006601b80531baa014c01f803728ee03e400c860d08aa51dc07c863700c2217453d926526ce39cc533859501ce15da029c03f006e51dc07c80190c1a18dc0828ca100c229ec93293670ea639d400385950106010e61784930aed00fe3a88053168a18dca3b80f90086020c0038077006e00643068163136e177464f8e8d1cc2228c42f803f0c8e1b8c74487ab0b9a1bfc61d829e80a718dca3b80f90086020c003803700321d440298c9f1d1a217c01f82371d11014e01b801928ee) (q (ReplayFast.packedGroup 6 0x51dc01b945100aa00142718611008a166c04180110006004c4da800702b20024a3b8037173a066c453893b0a1a12cc98988a311ea1854014894d19ae073c2df80a10076005c29c8de9275e038c07284c109861aec000800b194a2184653400b8032003c040803d284e002a000c019297a1eac3a880370076015c1d183a704320d641ab822310e2027438280bb00022b0c6248827010d001e00c8615009617640d48007044e00ca009c011001200140018055006e01140098159009607740db80148027005c041801b0026325a00dc86107d621cc64c401580aa011400880a10012001401b8017002a328c64c8ca70b7605940158c5c802f0064011401590c2208c02f8c968023003401b8009002204e40aa885b011204c2008c01900aa51dc0048037024a18440228083045200142cd800d02aa005430a801726261b5c40187fb005225344de93af004a1d3400887210272015c3259594802f00dc02a800928ee04940aa8045010624f443d937502a200ac098885b0271005600c8229008a053c32384bf00b6096c2e54013897e016ca1640098032015400284e30006011400480130c2205f43da8c2f149a11ac0ac83d70dae012c0dc8baf0c5e08943e782b280270024a3b818d28ee0024009818710b600340c94013808a001402a800928ee01040c9860b00560622004c019000a0114073805528ee00240098041002e005401e959b1166253c6f48b1901b9005e00c84e30c1611440c09339181500565ec886117ad004e00c804500aa001400480a101ce51dc60793cb12a222dcaaa8bdb011e309a004c0e70b36020c3088042800b0064002805528ee00ec0228009035e07bc11780830c2205f42ce80130082081c00a8017115e22c43718923114a29f406d819d040a200c04d4017807600ac04840158112004e01d8009035e07cc42d800d040d002601d80a1001239ec430800d1cf10026002805528ee00ec022801310c23054041800880270104002805528ee00ec6098089008a00ec0208f1111622294024802b1b39001601b803b039a0284649804114a1000e01b803b000a000c648800300aa0014a3b803b008a30540d78083014239ec0208e77001319a404440038006075402a800928f2001405f9477008a166c00b80e7002600549e5808312a2226408e80531835004e00c8017000a02fc02a804501ba004c0cb40178032001405f805528ee00dc00b8c8b008a32e40418ba6802f000c0ea8055001251e400280371931002600c8051007e41dc3589506800b006400181d5017e015401b803b008a001404186110012005c0e682291972192c0a794f9264d005e00c800900aa01140028083017e00dc01d8017051608bcaa9859b05d2138c449863328c9005e02a8045000a020c05f94770076005400b801b005d005e0228055017e0014041801502fa002400b803b0082081c042802b038a33d4048401780aa011400480050106000c0ea803b03e6216c1039367000e51e415c82048013006402a8045000a020c00181d5017e51dc01b803b0142218400e8009002e004c00f8e548027020c009401f808a00ec0138e7926ce001ca3c8e6f0a821d4200bc019007632346498ca519724d9c64d800728f1002600c804528ee015400e8861000a1844041800303aa02fc01b803b008200246448c8f0c9632e499394f9192d002600c8041008a020c01d80091ca2004e2cd82e909c6004c31994ba80130114041859d002e22c445988a5112e002200bcf110109004e041894d12a2229444c800981b6127409040058006075405f805528ee00dc01d8045002602840048017000a007600d804e802f00646078ba9182e00569e5930f1e39002603b804f0011004e00c8195024a07bc32593cb12962504a8984bd097e51e40d84009a8ee00140068c26800b00644309477006e00ec022804118262e94605950f0109000e00483330006002406c840700aa335c93e9477006e00ec02287510f8e001499995e301660194136826b0659001603d80752245000e034800924fa335c02a9477006e00ec0018407008a1d446608015012a00d40308096800701a432d800500fe0fe4039807900fa00c402680090cb217dc2fa927d19ae02fca3b8047157a1d443e395e303a65214045944b0866000a002c0690012101c93e8cd728ee00dc01d8045000a0b9416c87510f8e004412b826d063e01d499995e2800b01a400480d9080e196402a9477006e00ec0228005002e004416e8013283601ea009cd411efa004a00bc00900d249f432d805528ee00dc01d804500b229e401a8751002b017400f805708d600e2001c6590c0e196c2ca927d19ae015401b80030936024a009c045067a01d40ec80210ba600543a840058032002403480050076101c31580d90cb217c466b865b00aa51dc022801700ce01bc0388059015229e401a806b00264f8419e802d2bee023404c40138be251dc01b803b008a004c03d8263013e007419194cb00c61e9c1244067850609ec033807a80d30ccc004c05528ee011400d8009004a01a200dc019003501a602a80bf19ae49f432d85950cb2181c0348003087a1d42001c019007601140018197034e06940d787ff284101a6022832921b210dc3a8404580d201b432d4039886610ac0d7402f805e002200fc401003d003e022800e800700e4001406d80da) (ReplayFast.packedGroup 0 0x680110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34342 : (runProg 6 (evenMask 217) (s34342,get4 s34342 0) p34342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h84 h87 h90 h94 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34342 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3067,(R Z6983 u94 94),(R u1 Z3 1)⟩,⟨Z811,Z4054,(R Z7734 u94 94),Z811⟩,⟨Z1466,(R Z5025 u56 56),Z1466,Z1466⟩,⟨(R u107 Z2239 107),Z5762,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z156,Z3353,Z7228,Z156⟩,⟨(R u84 Z1040 84),(R Z4540 u56 56),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u87 Z1616 87),(R Z5283 u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2515 113),(R Z5859 u56 56),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3575,(R (R Z7368 u16 16) u94 94),(R u87 Z346 87)⟩,⟨(R u87 Z1182 87),(R Z4749 u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1849,Z5496,Z1849,Z1849⟩,⟨Z2675,Z6725,Z2675,Z2675⟩⟩,⟨⟨(R u43 Z531 43),Z3793,Z7567,(R u43 Z531 43)⟩,⟨Z1312,Z4886,Z1312,Z1312⟩,⟨Z2028,Z5665,Z2028,Z2028⟩,⟨Z2876,Z6870,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u45 Z3108 45),Z7023,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4210,(R Z7776 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1513 u94 94),(R (R Z5052 u56 56) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z5785 u56 56),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z194,Z3432,(R Z7260 u94 94),Z194⟩,⟨Z1093,(R Z4575 u56 56),Z1093,Z1093⟩,⟨Z1656,(R Z5309 u56 56),Z1656,Z1656⟩,⟨(R u49 Z2532 49),Z6054,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3616,Z7418,(R Z379 u16 16)⟩,⟨(R u87 Z1198 87),Z4810,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1879,(R (R Z5596 u90 90) u126 126),Z1879,Z1879⟩,⟨Z2734,(R Z6777 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z589,Z3843,(R Z7600 u94 94),Z589⟩,⟨Z1329,Z4927,Z1329,Z1329⟩,⟨(R u112 Z2077 112),Z5692,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R u113 Z2928 113),Z6915,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3183,(R Z7109 u94 94),(R u1 Z44 1)⟩,⟨(R Z962 u23 23),(R Z4320 u90 90),Z7819,(R Z962 u23 23)⟩,⟨Z1541,(R Z5237 u90 90),Z1541,Z1541⟩,⟨(R u109 Z2326 109),(R Z5811 u56 56),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z250,Z3495,(R Z7314 u16 16),Z250⟩,⟨Z1110,Z4640,Z1110,Z1110⟩,⟨Z1743,Z5451,Z1743,Z1743⟩,⟨(R u49 Z2588 49),Z6326,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z402,Z3672,Z7445,Z402⟩,⟨(R u87 Z1237 87),Z4841,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 Z1931 109),(R Z5619 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2781 u126 126),Z6808,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3881,Z7648,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1390,(R Z4980 u90 90),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5715 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2986,Z6939,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3277 64),(R Z7184 u16 16),(R u1 Z104 1)⟩,⟨(R u84 Z1024 84),(R (R Z4456 u56 56) u90 90),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1599,Z5258,Z1599,Z1599⟩,⟨(R u49 Z2491 49),(R (R Z5833 u56 56) u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z300,Z3533,(R Z7339 u16 16),Z300⟩,⟨Z1134,(R (R Z4716 u56 56) u126 126),Z1134,Z1134⟩,⟨Z1784,Z5470,Z1784,Z1784⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z6457 u94 94),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z474,Z3718,Z7483,Z474⟩,⟨Z1276,(R Z4864 u56 56),Z1276,Z1276⟩,⟨Z1982,(R Z5642 u90 90),Z1982,Z1982⟩,⟨(R u87 Z2820 87),Z6833,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z724,Z4020,Z7679,Z724⟩,⟨Z1420,Z5004,Z1420,Z1420⟩,⟨(R u43 Z2211 43),(R Z5741 u126 126),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3031 107),Z6964,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3082,Z6997,(R u1 Z9 1)⟩,⟨(R u78 Z817 78),Z4082,(R Z7738 u94 94),(R u78 Z817 78)⟩,⟨Z1477,(R Z5032 u56 56),Z1477,Z1477⟩,⟨(R u43 Z2244 43),Z5767,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z164 u20 20),Z3373,Z7238,(R Z164 u20 20)⟩,⟨(R Z1063 u23 23),Z4552,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1625,Z5289,Z1625,Z1625⟩,⟨(R u113 Z2519 113),(R (R Z5869 u56 56) u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z356,Z3589,(R Z7388 u16 16),Z356⟩,⟨(R u87 Z1186 87),Z4774,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1856,(R (R Z5504 u56 56) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2688 49),Z6742,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3800,Z7574,(R u107 Z551 107)⟩,⟨Z1316,Z4891,Z1316,Z1316⟩,⟨Z2041,Z5671,Z2041,Z2041⟩,⟨Z2885,Z6875,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3145 109),(R Z7044 u94 94),(R u65 Z31 65)⟩,⟨(R Z906 u20 20),Z4218,(R Z7780 u94 94),(R Z906 u20 20)⟩,⟨(R Z1517 u94 94),(R Z5056 u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2297 45),Z5790,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3437,Z7288,(R u1 Z207 1)⟩,⟨Z1098,Z4586,Z1098,Z1098⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z5431 u90 90),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2552 113),Z6145,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z384,Z3633,Z7426,Z384⟩,⟨Z1215,(R Z4827 u90 90),Z1215,Z1215⟩,⟨Z1885,(R Z5601 u90 90),Z1885,Z1885⟩,⟨Z2754,(R Z6784 u94 94),Z2754,Z2754⟩⟩,⟨⟨Z603,Z3858,Z7607,Z603⟩,⟨Z1360,Z4936,Z1360,Z1360⟩,⟨(R u112 Z2084 112),Z5697,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2942,(R Z6920 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3237,(R Z7138 u94 94),(R u65 Z64 65)⟩,⟨(R u84 Z970 84),Z4328,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1572,(R Z5241 u90 90),Z1572,Z1572⟩,⟨(R u45 Z2335 45),Z5815,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z270,Z3501,(R Z7322 u16 16),Z270⟩,⟨Z1114,(R Z4660 u56 56),Z1114,Z1114⟩,⟨Z1755,Z5455,Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z6378,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3680,(R Z7453 u94 94),(R u1 Z408 1)⟩,⟨(R u84 Z1244 84),(R Z4847 u126 126),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1956,(R Z5624 u90 90),Z1956,Z1956⟩,⟨(R Z2785 u126 126),Z6813,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 Z660 109),Z3983,(R Z7653 u94 94),(R u109 Z660 109)⟩,⟨Z1397,(R (R Z4987 u56 56) u90 90),Z1397,Z1397⟩,⟨Z2175,Z5722,Z2175,Z2175⟩,⟨(R Z2996 u90 90),Z6943,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3320,Z7192,(R u65 Z118 65)⟩,⟨(R u84 Z1028 84),Z4470,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u87 Z1603 87),Z5265,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2499 49),(R Z5837 u126 126),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z315,Z3550,(R Z7349 u16 16),Z315⟩,⟨(R Z1143 u94 94),(R Z4724 u126 126),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z1818 107),Z5478,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2662,Z6538,Z2662,Z2662⟩⟩,⟨⟨Z483,Z3724,(R Z7503 u94 94),Z483⟩,⟨Z1292,Z4868,Z1292,Z1292⟩,⟨(R Z1991 u110 110),(R (R Z5650 u90 90) u126 126),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2827,Z6844,Z2827,Z2827⟩⟩,⟨⟨(R Z749 u16 16),(R Z4035 u56 56),Z7695,(R Z749 u16 16)⟩,⟨Z1429,Z5009,Z1429,Z1429⟩,⟨(R u43 Z2218 43),(R Z5749 u56 56),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3041 107),Z6968,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3098,(R Z7003 u94 94),(R u65 Z19 65)⟩,⟨(R u112 Z823 112),Z4109,Z7755,(R u112 Z823 112)⟩,⟨Z1490,(R Z5038 u56 56),Z1490,Z1490⟩,⟨(R u43 Z2251 43),(R Z5772 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u84 Z173 84),Z3388,Z7244,(R u84 Z173 84)⟩,⟨(R Z1068 u23 23),Z4556,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1630,(R Z5296 u126 126),Z1630,Z1630⟩,⟨(R u49 Z2523 49),Z5978,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z363,Z3598,Z7398,Z363⟩,⟨(R u87 Z1190 87),Z4781,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1863,(R Z5508 u126 126),Z1863,Z1863⟩,⟨(R u113 Z2713 113),Z6758,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3817,Z7584,(R u107 Z558 107)⟩,⟨Z1320,(R (R Z4899 u56 56) u126 126),Z1320,Z1320⟩,⟨(R Z2047 u111 111),Z5679,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2891 u128 128),Z6897,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3153 u126 126),(R Z7064 u16 16),(R u1 Z36 1)⟩,⟨(R u84 Z922 84),(R Z4238 u56 56),(R Z7785 u94 94),(R u84 Z922 84)⟩,⟨Z1524,Z5214,Z1524,Z1524⟩,⟨(R u45 Z2308 45),Z5795,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3463,(R Z7297 u16 16),(R u65 Z227 65)⟩,⟨Z1102,Z4612,Z1102,Z1102⟩,⟨(R (R Z1677 u94 94) u128 128),(R Z5435 u90 90),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2556 113),(R Z6246 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z392,Z3641,Z7430,Z392⟩,⟨(R (R (R Z1226 u20 20) u23 23) u56 56),(R Z4831 u90 90),(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R (R Z1226 u20 20) u23 23) u56 56)⟩,⟨Z1889,(R Z5608 u90 90),Z1889,Z1889⟩,⟨(R Z2760 u56 56),Z6791,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z615,Z3864,Z7627,Z615⟩,⟨Z1368,Z4956,Z1368,Z1368⟩,⟨(R u112 Z2090 112),(R Z5705 u126 126),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z2958,(R Z6927 u16 16),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3258 u111 111) u128 128),(R Z7142 u94 94),(R u65 Z68 65)⟩,⟨(R u84 Z1016 84),(R Z4422 u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1578,(R Z5246 u90 90),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5820,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u78 Z281 78),Z3517,(R Z7327 u16 16),(R u78 Z281 78)⟩,⟨Z1121,Z4670,Z1121,Z1121⟩,⟨Z1771,Z5461,Z1771,Z1771⟩,⟨(R u113 Z2616 113),(R Z6414 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3688,(R Z7457 u94 94),(R u65 Z440 65)⟩,⟨Z1254,(R Z4855 u56 56),Z1254,Z1254⟩,⟨Z1967,(R (R Z5630 u90 90) u126 126),Z1967,Z1967⟩,⟨(R (R Z2810 u23 23) u56 56),Z6821,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4000 u90 90),(R Z7657 u94 94),(R u78 Z699 78)⟩,⟨Z1410,Z4991,Z1410,Z1410⟩,⟨Z2179,Z5729,Z2179,Z2179⟩,⟨(R u43 Z3002 43),(R Z6950 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3325,Z7200,(R u65 Z128 65)⟩,⟨(R u84 Z1032 84),(R Z4498 u56 56),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u87 Z1607 87),Z5269,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2507 113),(R Z5847 u56 56),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3559,(R Z7357 u16 16),(R Z325 u23 23)⟩,⟨(R Z1147 u94 94),(R Z4732 u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u107 Z1830 107),Z5485,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u84 Z2667 84),(R Z6585 u94 94),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u78 Z492 78),Z3741,(R Z7522 u94 94),(R u78 Z492 78)⟩,⟨(R Z1302 u90 90),Z4875,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1996,Z5654,Z1996,Z1996⟩,⟨(R u87 Z2832 87),(R Z6851 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z772 u111 111),Z4040,(R Z7700 u94 94),(R Z772 u111 111)⟩,⟨(R u84 Z1444 84),Z5013,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2226 107),Z5753,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3047,(R Z6973 u94 94),Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3102,(R Z7007 u94 94),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4116 u126 126),(R Z7771 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1506,Z5044,Z1506,Z1506⟩,⟨(R u107 Z2271 107),(R Z5777 u126 126),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u84 Z184 84),Z3399,Z7255,(R u84 Z184 84)⟩,⟨Z1077,Z4567,Z1077,Z1077⟩,⟨(R u64 Z1638 64),(R Z5301 u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2528 49),Z6006,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z372,Z3609,Z7413,Z372⟩,⟨(R u87 Z1194 87),Z4802,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1870,(R Z5590 u90 90),Z1870,Z1870⟩,⟨(R u113 Z2720 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z579,Z3823,Z7595,Z579⟩,⟨Z1324,(R Z4903 u126 126),Z1324,Z1324⟩,⟨Z2053,Z5686,Z2053,Z2053⟩,⟨(R u49 Z2902 49),Z6906,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3171 64),Z7078,(R u1 Z40 1)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z4248 u126 126),(R Z7791 u94 94),(R (R Z957 u20 20) u23 23)⟩,⟨Z1532,(R Z5220 u126 126),Z1532,Z1532⟩,⟨(R u109 Z2322 109),Z5801,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3488,(R Z7305 u16 16),(R u65 Z237 65)⟩,⟨Z1106,Z4620,Z1106,Z1106⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5442 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,Z6302,Z2575,Z2575⟩⟩,⟨⟨Z397,Z3654,Z7436,Z397⟩,⟨(R u87 (R u84 Z1233 84) 87),(R (R Z4836 u90 90) u126 126),(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨(R u109 Z1918 109),(R (R Z5613 u56 56) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2772,Z6800,Z2772,Z2772⟩⟩,⟨⟨(R u45 Z634 45),Z3874,Z7641,(R u45 Z634 45)⟩,⟨Z1385,Z4963,Z1385,Z1385⟩,⟨Z2098,Z5710,Z2098,Z2098⟩,⟨Z2968,Z6935,Z2968,Z2968⟩⟩⟩,⟨⟨⟨Z88,(R Z3263 u111 111),(R Z7176 u16 16),Z88⟩,⟨(R u84 Z1020 84),(R Z4442 u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1585,(R Z5254 u56 56),Z1585,Z1585⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),Z5825,(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u78 Z290 78),Z3524,(R (R Z7334 u16 16) u94 94),(R u78 Z290 78)⟩,⟨Z1127,(R Z4688 u126 126),Z1127,Z1127⟩,⟨Z1779,Z5465,Z1779,Z1779⟩,⟨Z2636,Z6430,Z2636,Z2636⟩⟩,⟨⟨Z459,Z3712,Z7468,Z459⟩,⟨Z1261,Z4859,Z1261,Z1261⟩,⟨Z1975,(R Z5637 u90 90),Z1975,Z1975⟩,⟨Z2816,Z6825,Z2816,Z2816⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4008,Z7671,(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1414,(R Z5000 u126 126),Z1414,Z1414⟩,⟨(R Z2203 u110 110),(R Z5736 u126 126),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3016 43),Z6960,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z146,Z3333,Z7217,Z146⟩,⟨(R u84 Z1036 84),Z4516,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u87 Z1612 87),Z5274,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2511 113),Z5851,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3569,(R (R Z7364 u16 16) u94 94),(R u87 Z340 87)⟩,⟨(R u87 Z1178 87),Z4740,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1840,Z5491,Z1840,Z1840⟩,⟨Z2671,Z6662,Z2671,Z2671⟩⟩,⟨⟨(R Z509 u90 90),Z3767,(R Z7534 u94 94),(R Z509 u90 90)⟩,⟨Z1308,(R Z4881 u126 126),Z1308,Z1308⟩,⟨Z2020,(R Z5661 u126 126),Z2020,Z2020⟩,⟨Z2869,Z6857,Z2869,Z2869⟩⟩,⟨⟨(R Z776 u111 111),(R Z4044 u126 126),Z7708,(R Z776 u111 111)⟩,⟨(R u84 Z1456 84),Z5018,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2232 107),Z5758,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3061,Z6978,Z3061,Z3061⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3070 64),Z6990,(R u1 Z4 1)⟩,⟨(R u78 Z814 78),(R Z4070 u90 90),(R Z7735 u94 94),(R u78 Z814 78)⟩,⟨Z1467,Z5026,Z1467,Z1467⟩,⟨(R u107 Z2240 107),(R Z5764 u56 56),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z159,Z3357,(R Z7229 u94 94),Z159⟩,⟨(R u84 Z1041 84),Z4544,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1617,Z5284,Z1617,Z1617⟩,⟨(R u113 Z2516 113),(R Z5860 u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z348,Z3578,(R Z7379 u16 16),Z348⟩,⟨(R u87 Z1183 87),Z4750,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1850,(R Z5497 u126 126),Z1850,Z1850⟩,⟨Z2681,Z6729,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z542 107),Z3794,(R Z7569 u94 94),(R u107 Z542 107)⟩,⟨Z1313,(R Z4887 u126 126),Z1313,Z1313⟩,⟨Z2029,(R Z5668 u56 56),Z2029,Z2029⟩,⟨Z2878,Z6871,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 Z3115 45),Z7025,(R u65 Z28 65)⟩,⟨Z883,Z4212,(R Z7777 u94 94),Z883⟩,⟨(R Z1514 u94 94),(R Z5053 u56 56),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2276 107),(R Z5786 u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3433,(R Z7261 u94 94),(R u1 Z195 1)⟩,⟨Z1095,(R Z4576 u56 56),Z1095,Z1095⟩,⟨Z1657,(R Z5310 u126 126),Z1657,Z1657⟩,⟨(R u113 Z2549 113),(R Z6065 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z380,Z3618,Z7419,Z380⟩,⟨(R u87 Z1199 87),(R Z4811 u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1880,(R Z5597 u90 90),Z1880,Z1880⟩,⟨Z2742,Z6780,Z2742,Z2742⟩⟩,⟨⟨(R Z590 u16 16),Z3847,(R Z7601 u94 94),(R Z590 u16 16)⟩,⟨Z1330,(R Z4933 u56 56),Z1330,Z1330⟩,⟨Z2078,(R Z5694 u56 56),Z2078,Z2078⟩,⟨(R u113 Z2930 113),(R Z6917 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3211,Z7112,(R u1 Z45 1)⟩,⟨(R u87 (R u84 Z967 84) 87),Z4322,Z7821,(R u87 (R u84 Z967 84) 87)⟩,⟨(R Z1543 u14 14),(R Z5238 u90 90),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 Z2327 109),(R (R Z5812 u56 56) u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z263,Z3496,(R Z7316 u16 16),Z263⟩,⟨Z1111,(R Z4644 u126 126),Z1111,Z1111⟩,⟨Z1744,(R Z5452 u126 126),Z1744,Z1744⟩,⟨(R u49 Z2591 49),Z6334,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z404,Z3674,Z7447,Z404⟩,⟨(R u84 Z1238 84),Z4843,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1939,(R (R Z5621 u56 56) u90 90),Z1939,Z1939⟩,⟨(R Z2782 u126 126),(R Z6809 u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3883,Z7649,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1391,(R Z4981 u90 90),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5716,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2993 u126 126),Z6940,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,(R Z7186 u16 16),(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),(R Z4458 u90 90),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u87 Z1600 87),Z5259,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2492 49),(R Z5834 u56 56),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z304,Z3545,(R Z7340 u16 16),Z304⟩,⟨Z1137,(R Z4718 u56 56),Z1137,Z1137⟩,⟨(R u43 Z1789 43),(R Z5471 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z6458 u94 94),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z475,Z3719,Z7484,Z475⟩,⟨Z1278,Z4865,Z1278,Z1278⟩,⟨Z1985,(R (R Z5647 u56 56) u90 90),Z1985,Z1985⟩,⟨Z2821,Z6837,Z2821,Z2821⟩⟩,⟨⟨(R Z746 u16 16),Z4026,Z7683,(R Z746 u16 16)⟩,⟨Z1423,Z5005,Z1423,Z1423⟩,⟨(R u43 Z2212 43),Z5742,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3033 107),Z6965,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3092,Z6999,(R u1 Z11 1)⟩,⟨(R u112 (R u78 Z818 78) 112),Z4084,(R Z7739 u94 94),(R u112 (R u78 Z818 78) 112)⟩,⟨Z1487,Z5033,Z1487,Z1487⟩,⟨(R u43 Z2245 43),Z5768,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R Z165 u20 20),Z3375,(R Z7239 u94 94),(R Z165 u20 20)⟩,⟨(R Z1064 u23 23),Z4553,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1626,(R Z5290 u126 126),Z1626,Z1626⟩,⟨(R u113 Z2520 113),(R Z5870 u56 56),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z357,Z3591,(R Z7390 u16 16),Z357⟩,⟨(R u87 Z1187 87),Z4775,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1858,(R Z5505 u56 56),Z1858,Z1858⟩,⟨(R u49 Z2694 49),Z6753,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3810,Z7576,(R u107 Z554 107)⟩,⟨Z1317,(R Z4892 u126 126),Z1317,Z1317⟩,⟨(R Z2043 u111 111),(R Z5676 u56 56),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2888 u128 128),Z6886,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3147 109),(R Z7053 u16 16),(R u65 Z32 65)⟩,⟨(R Z907 u20 20),Z4222,(R Z7782 u94 94),(R Z907 u20 20)⟩,⟨Z1520,(R Z5209 u90 90),Z1520,Z1520⟩,⟨(R u45 Z2299 45),(R Z5792 u56 56),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3439,(R Z7294 u16 16),(R u65 Z221 65)⟩,⟨Z1099,Z4588,Z1099,Z1099⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z5432 u90 90),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2553 113),Z6182,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z385,Z3635,Z7427,Z385⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z4828 u90 90),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z1886,(R Z5602 u90 90),Z1886,Z1886⟩,⟨(R Z2756 u56 56),Z6786,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z605,Z3859,Z7608,Z605⟩,⟨Z1361,(R Z4953 u90 90),Z1361,Z1361⟩,⟨(R u112 Z2086 112),(R Z5702 u56 56),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2946,(R Z6922 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3248,(R Z7139 u94 94),(R u65 Z65 65)⟩,⟨(R u87 Z979 87),Z4338,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1573,(R (R Z5243 u56 56) u90 90),Z1573,Z1573⟩,⟨(R u45 Z2337 45),(R Z5816 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z271 u14 14),Z3503,(R (R Z7323 u16 16) u94 94),(R Z271 u14 14)⟩,⟨Z1115,Z4664,Z1115,Z1115⟩,⟨Z1756,Z5456,Z1756,Z1756⟩,⟨(R u113 Z2612 113),Z6402,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3682,(R Z7454 u94 94),(R u1 Z414 1)⟩,⟨(R u84 Z1245 84),Z4848,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1962,(R Z5625 u90 90),Z1962,Z1962⟩,⟨(R Z2786 u126 126),Z6814,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u109 Z663 109),(R Z3997 u90 90),(R Z7654 u94 94),(R u109 Z663 109)⟩,⟨Z1407,(R Z4988 u90 90),Z1407,Z1407⟩,⟨Z2176,(R Z5723 u126 126),Z2176,Z2176⟩,⟨(R (R Z2997 u90 90) u126 126),Z6944,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3321,(R Z7193 u94 94),(R u65 Z125 65)⟩,⟨(R u84 Z1029 84),Z4472,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1604,(R Z5266 u126 126),Z1604,Z1604⟩,⟨(R u49 Z2500 49),Z5840,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z318,Z3553,(R Z7351 u16 16),Z318⟩,⟨Z1144,Z4726,Z1144,Z1144⟩,⟨(R u107 Z1819 107),(R Z5479 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u84 Z2663 84),(R Z6574 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z484 u14 14),Z3733,Z7505,(R Z484 u14 14)⟩,⟨Z1293,(R Z4872 u56 56),Z1293,Z1293⟩,⟨(R Z1993 u110 110),(R Z5651 u90 90),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u87 Z2828 87),(R Z6848 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z750,(R Z4036 u56 56),(R Z7697 u94 94),Z750⟩,⟨Z1432,(R Z5010 u126 126),Z1432,Z1432⟩,⟨(R u43 Z2222 43),(R Z5750 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3042 107),Z6969,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3099 u128 128),(R Z7004 u94 94),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4111,Z7764,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1492,Z5039,Z1492,Z1492⟩,⟨(R u43 Z2252 43),Z5773,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u84 Z175 84),Z3392,Z7246,(R u84 Z175 84)⟩,⟨(R u87 Z1070 87),Z4560,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u64 Z1632 64),Z5297,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2524 49),Z5981,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z365,Z3599,(R Z7402 u94 94),Z365⟩,⟨(R u87 Z1191 87),(R Z4782 u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1864,(R Z5587 u90 90),Z1864,Z1864⟩,⟨(R u113 Z2714 113),(R Z6764 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z559,Z3818,Z7586,Z559⟩,⟨Z1321,(R Z4900 u56 56),Z1321,Z1321⟩,⟨(R Z2048 u111 111),(R Z5683 u56 56),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2892 u128 128),(R Z6901 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3160 64),(R Z7066 u16 16),(R u1 Z37 1)⟩,⟨(R u84 Z925 84),(R Z4240 u56 56),(R Z7787 u94 94),(R u84 Z925 84)⟩,⟨Z1526,Z5216,Z1526,Z1526⟩,⟨(R u45 Z2310 45),(R Z5798 u56 56),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3464,(R (R Z7298 u16 16) u94 94),(R u65 Z231 65)⟩,⟨Z1103,(R Z4614 u126 126),Z1103,Z1103⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5439 u56 56) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6258 u16 16) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z393,Z3649,Z7432,Z393⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z4832 u90 90),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z1890,(R Z5609 u90 90),Z1890,Z1890⟩,⟨Z2763,Z6793,Z2763,Z2763⟩⟩,⟨⟨Z616,Z3866,Z7628,Z616⟩,⟨Z1371,Z4957,Z1371,Z1371⟩,⟨(R u112 Z2092 112),(R Z5707 u126 126),(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨Z2959,(R Z6928 u16 16),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3260 u111 111) u128 128),Z7152,(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),(R Z4426 u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1579,Z5247,Z1579,Z1579⟩,⟨(R u112 Z2479 112),(R Z5821 u126 126),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u78 Z282 78),Z3519,(R Z7328 u16 16),(R u78 Z282 78)⟩,⟨Z1122,Z4672,Z1122,Z1122⟩,⟨Z1772,(R Z5462 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2617 113),Z6418,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3707,(R Z7458 u94 94),(R u65 Z446 65)⟩,⟨Z1255,Z4856,Z1255,Z1255⟩,⟨Z1969,(R (R Z5634 u56 56) u90 90),Z1969,Z1969⟩,⟨(R (R Z2811 u23 23) u56 56),Z6822,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u78 Z702 78),Z4003,(R Z7658 u94 94),(R u78 Z702 78)⟩,⟨Z1411,Z4992,Z1411,Z1411⟩,⟨Z2197,(R Z5730 u126 126),Z2197,Z2197⟩,⟨(R u43 Z3005 43),Z6952,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3326,(R Z7206 u94 94),(R u65 Z130 65)⟩,⟨(R u84 Z1033 84),(R Z4500 u56 56),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1608,Z5270,Z1608,Z1608⟩,⟨(R u113 Z2508 113),(R (R Z5848 u56 56) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3563,(R Z7358 u16 16),(R u87 Z332 87)⟩,⟨(R u87 Z1175 87),Z4734,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1833,(R Z5486 u126 126),Z1833,Z1833⟩,⟨Z2668,(R Z6586 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u78 Z496 78),Z3756,(R Z7531 u94 94),(R u78 Z496 78)⟩,⟨(R Z1304 u90 90),Z4877,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2006,Z5656,Z2006,Z2006⟩,⟨(R u87 Z2833 87),(R Z6852 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4041 u126 126),(R Z7701 u94 94),(R Z773 u111 111)⟩,⟨(R u84 Z1447 84),Z5014,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2228 107),Z5754,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3052,Z6974,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3103 u128 128),Z7010,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4118,(R Z7772 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1507,(R Z5045 u126 126),Z1507,Z1507⟩,⟨(R u107 Z2272 107),Z5778,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u84 Z186 84),Z3413,(R Z7257 u94 94),(R u84 Z186 84)⟩,⟨(R u87 Z1082 87),Z4568,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u64 Z1640 64),Z5302,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2529 49),Z6007,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3613,(R Z7414 u94 94),(R Z375 u16 16)⟩,⟨(R u87 Z1195 87),Z4803,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1875,(R Z5591 u90 90),Z1875,Z1875⟩,⟨(R u113 Z2725 113),(R Z6772 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3825,(R Z7597 u94 94),(R Z586 u16 16)⟩,⟨Z1325,Z4922,Z1325,Z1325⟩,⟨Z2056,(R Z5689 u56 56),Z2056,Z2056⟩,⟨Z2916,Z6907,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3172 64),(R Z7086 u94 94),(R u1 Z41 1)⟩,⟨(R (R Z958 u20 20) u23 23),Z4250,(R Z7792 u94 94),(R (R Z958 u20 20) u23 23)⟩,⟨Z1534,Z5221,Z1534,Z1534⟩,⟨(R u109 Z2323 109),Z5804,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3489,(R Z7307 u16 16),(R u65 Z239 65)⟩,⟨Z1107,Z4626,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5444,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6313 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z399,Z3656,Z7438,Z399⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z4837 u90 90),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R u109 Z1924 109),(R Z5614 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2773,Z6801,Z2773,Z2773⟩⟩,⟨⟨(R u45 Z638 45),Z3875,(R Z7643 u94 94),(R u45 Z638 45)⟩,⟨Z1387,(R Z4964 u126 126),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5711,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2971,Z6936,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3265 64),(R Z7178 u16 16),(R u1 Z89 1)⟩,⟨(R u84 Z1021 84),(R Z4444 u90 90),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1588,Z5255,Z1588,Z1588⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R Z5826 u126 126),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u78 Z291 78),Z3525,(R Z7335 u16 16),(R u78 Z291 78)⟩,⟨Z1128,(R Z4710 u56 56),Z1128,Z1128⟩,⟨Z1780,Z5466,Z1780,Z1780⟩,⟨(R (R Z2650 u20 20) u56 56),Z6434,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z462,Z3713,Z7475,Z462⟩,⟨Z1266,Z4860,Z1266,Z1266⟩,⟨Z1976,(R (R Z5639 u56 56) u90 90),Z1976,Z1976⟩,⟨(R u87 Z2817 87),Z6826,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4010,Z7674,(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1416,Z5001,Z1416,Z1416⟩,⟨(R Z2204 u110 110),Z5737,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3018 43),Z6961,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z148,Z3339,(R Z7218 u94 94),Z148⟩,⟨(R u84 Z1037 84),Z4520,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u87 Z1613 87),(R Z5275 u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2512 113),(R Z5852 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3570,(R (R Z7365 u16 16) u94 94),(R u87 Z342 87)⟩,⟨(R u87 Z1179 87),Z4741,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1841,(R Z5492 u126 126),Z1841,Z1841⟩,⟨(R u84 Z2672 84),(R Z6715 u16 16),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z512,Z3769,(R Z7535 u94 94),Z512⟩,⟨Z1309,Z4882,Z1309,Z1309⟩,⟨Z2021,Z5662,Z2021,Z2021⟩,⟨Z2870,Z6861,Z2870,Z2870⟩⟩,⟨⟨(R u78 Z805 78),Z4046,Z7716,(R u78 Z805 78)⟩,⟨(R u84 Z1457 84),(R Z5019 u126 126),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u107 Z2233 107),(R Z5759 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3063 64),Z6979,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3076,(R Z6992 u94 94),(R u1 Z5 1)⟩,⟨(R u78 Z815 78),Z4076,(R Z7736 u94 94),(R u78 Z815 78)⟩,⟨Z1468,(R Z5027 u126 126),Z1468,Z1468⟩,⟨(R (R u107 Z2241 107) u111 111),Z5765,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R Z162 u20 20),Z3359,Z7230,(R Z162 u20 20)⟩,⟨Z1042,(R Z4548 u126 126),Z1042,Z1042⟩,⟨(R u87 Z1618 87),Z5286,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2517 113),Z5861,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z353,Z3585,(R Z7381 u16 16),Z353⟩,⟨(R u87 Z1184 87),Z4772,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1852,Z5498,Z1852,Z1852⟩,⟨(R u49 Z2682 49),Z6735,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3795,Z7571,(R u107 Z547 107)⟩,⟨Z1314,Z4888,Z1314,Z1314⟩,⟨Z2032,Z5669,Z2032,Z2032⟩,⟨Z2879,Z6872,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u45 Z3121 45),Z7027,(R u65 Z29 65)⟩,⟨(R Z904 u20 20),Z4214,(R Z7778 u94 94),(R Z904 u20 20)⟩,⟨(R Z1515 u94 94),(R Z5054 u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2277 107),Z5787,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3434,(R Z7262 u94 94),(R u1 Z200 1)⟩,⟨Z1096,Z4580,Z1096,Z1096⟩,⟨Z1659,Z5311,Z1659,Z1659⟩,⟨(R u113 Z2550 113),(R Z6066 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z381,Z3620,Z7420,Z381⟩,⟨(R u87 Z1200 87),Z4812,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1882,(R Z5598 u90 90),Z1882,Z1882⟩,⟨Z2744,Z6781,Z2744,Z2744⟩⟩,⟨⟨(R Z591 u16 16),Z3848,(R Z7602 u94 94),(R Z591 u16 16)⟩,⟨Z1331,Z4934,Z1331,Z1331⟩,⟨(R u112 Z2080 112),Z5695,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u113 Z2934 113),(R Z6918 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3216 64),(R Z7119 u94 94),(R u65 Z62 65)⟩,⟨(R u87 (R u84 Z968 84) 87),Z4324,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R Z1544 u14 14),(R Z5239 u90 90),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z5813 u56 56),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨(R Z268 u14 14),Z3498,(R Z7317 u16 16),(R Z268 u14 14)⟩,⟨Z1112,Z4648,Z1112,Z1112⟩,⟨Z1748,Z5453,Z1748,Z1748⟩,⟨(R u113 Z2602 113),Z6350,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z405,Z3675,Z7449,Z405⟩,⟨(R u84 Z1239 84),(R Z4845 u56 56),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1943,(R Z5622 u90 90),Z1943,Z1943⟩,⟨Z2783,Z6811,Z2783,Z2783⟩⟩,⟨⟨(R u109 Z657 109),Z3895,Z7650,(R u109 Z657 109)⟩,⟨Z1392,(R Z4983 u90 90),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5719,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2994 u90 90) u126 126),Z6941,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,Z7189,(R u65 Z116 65)⟩,⟨(R u84 Z1026 84),(R (R Z4462 u90 90) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1601,Z5262,Z1601,Z1601⟩,⟨(R u49 Z2495 49),(R Z5835 u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z307,Z3546,(R Z7341 u16 16),Z307⟩,⟨Z1140,(R Z4720 u56 56),Z1140,Z1140⟩,⟨Z1807,Z5472,Z1807,Z1807⟩,⟨Z2659,Z6478,Z2659,Z2659⟩⟩,⟨⟨Z479,Z3721,Z7490,Z479⟩,⟨Z1279,(R Z4866 u126 126),Z1279,Z1279⟩,⟨Z1988,(R (R (R Z5648 u56 56) u90 90) u126 126),Z1988,Z1988⟩,⟨(R u87 Z2822 87),(R Z6839 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z747 u16 16),Z4028,(R Z7688 u94 94),(R Z747 u16 16)⟩,⟨Z1425,Z5006,Z1425,Z1425⟩,⟨(R u43 Z2214 43),(R Z5747 u56 56),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3035 107),Z6966,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3093,(R Z7001 u94 94),(R u1 Z12 1)⟩,⟨(R u112 (R u78 Z819 78) 112),(R Z4106 u56 56),Z7741,(R u112 (R u78 Z819 78) 112)⟩,⟨Z1488,(R Z5034 u126 126),Z1488,Z1488⟩,⟨(R u43 Z2246 43),(R Z5770 u56 56),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z166 u20 20),Z3378,Z7240,(R Z166 u20 20)⟩,⟨(R Z1065 u23 23),Z4554,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1627,Z5291,Z1627,Z1627⟩,⟨(R u113 Z2521 113),(R (R Z5871 u56 56) u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z359,Z3593,(R Z7392 u16 16),Z359⟩,⟨(R u87 Z1188 87),Z4778,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1859,(R Z5506 u126 126),Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R Z6755 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3811,Z7578,(R u107 Z556 107)⟩,⟨Z1318,Z4893,Z1318,Z1318⟩,⟨(R Z2044 u111 111),Z5677,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2889,Z6888,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3150 109),(R Z7056 u16 16),(R u65 Z34 65)⟩,⟨Z908,Z4224,(R Z7783 u94 94),Z908⟩,⟨Z1521,Z5210,Z1521,Z1521⟩,⟨(R u45 Z2301 45),Z5793,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3460,(R Z7295 u16 16),(R u65 Z225 65)⟩,⟨Z1100,Z4592,Z1100,Z1100⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5433 u90 90),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2554 113),(R Z6234 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z389,Z3637,Z7428,Z389⟩,⟨(R (R (R Z1223 u20 20) u23 23) u56 56),(R Z4829 u90 90),(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R (R Z1223 u20 20) u23 23) u56 56)⟩,⟨Z1887,(R (R Z5604 u56 56) u90 90),Z1887,Z1887⟩,⟨(R Z2757 u56 56),Z6787,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z608,Z3861,Z7619,Z608⟩,⟨Z1362,Z4954,Z1362,Z1362⟩,⟨Z2087,(R (R Z5703 u56 56) u126 126),Z2087,Z2087⟩,⟨Z2949,(R (R Z6923 u16 16) u94 94),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3250,(R Z7140 u94 94),(R u65 Z66 65)⟩,⟨(R u87 Z980 87),(R Z4354 u56 56),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1575,(R Z5244 u90 90),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5817,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3505,(R Z7325 u16 16),(R Z272 u14 14)⟩,⟨Z1116,(R Z4666 u126 126),Z1116,Z1116⟩,⟨Z1768,Z5458,Z1768,Z1768⟩,⟨(R u113 Z2613 113),Z6406,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3683,(R Z7455 u94 94),(R u65 Z434 65)⟩,⟨(R u84 Z1246 84),Z4849,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z1964,(R (R Z5628 u56 56) u90 90),Z1964,Z1964⟩,⟨Z2787,Z6818,Z2787,Z2787⟩⟩,⟨⟨(R u109 Z664 109),(R Z3998 u90 90),(R Z7655 u94 94),(R u109 Z664 109)⟩,⟨Z1408,(R (R Z4989 u90 90) u126 126),Z1408,Z1408⟩,⟨Z2177,Z5724,Z2177,Z2177⟩,⟨(R (R Z2998 u90 90) u126 126),Z6946,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3322,Z7194,(R u65 Z126 65)⟩,⟨(R u84 Z1030 84),Z4480,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1605,Z5267,Z1605,Z1605⟩,⟨(R u49 Z2505 49),(R Z5841 u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3555,(R (R Z7353 u16 16) u94 94),(R Z323 u23 23)⟩,⟨(R Z1145 u94 94),Z4728,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u107 Z1827 107),Z5480,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u84 Z2664 84),(R Z6578 u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z485 u14 14),Z3735,Z7507,(R Z485 u14 14)⟩,⟨Z1299,Z4873,Z1299,Z1299⟩,⟨(R Z1994 u110 110),(R (R Z5652 u90 90) u126 126),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2830,(R Z6849 u94 94),Z2830,Z2830⟩⟩,⟨⟨Z753,Z4037,(R Z7698 u94 94),Z753⟩,⟨(R Z1435 u20 20),Z5011,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u43 Z2223 43),Z5751,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3044 107),Z6971,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3100 u128 128),(R Z7005 u94 94),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4112,(R Z7769 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1503,(R Z5040 u126 126),Z1503,Z1503⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z5775 u56 56),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨(R u84 Z177 84),Z3394,(R Z7248 u94 94),(R u84 Z177 84)⟩,⟨(R u87 Z1071 87),Z4562,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u64 Z1634 64),(R Z5299 u56 56),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2525 49),(R Z5993 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z366,Z3601,Z7411,Z366⟩,⟨(R u87 Z1192 87),Z4783,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1866,(R Z5588 u90 90),Z1866,Z1866⟩,⟨(R u113 Z2718 113),(R Z6766 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z565,Z3820,(R Z7588 u94 94),Z565⟩,⟨Z1322,(R Z4901 u126 126),Z1322,Z1322⟩,⟨Z2049,Z5684,Z2049,Z2049⟩,⟨Z2893,Z6904,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3162 64),Z7069,(R u1 Z38 1)⟩,⟨(R Z934 u90 90),Z4242,(R Z7788 u94 94),(R Z934 u90 90)⟩,⟨Z1528,(R Z5218 u56 56),Z1528,Z1528⟩,⟨(R u45 Z2311 45),Z5799,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3465,(R Z7301 u16 16),(R u65 Z232 65)⟩,⟨Z1104,(R Z4616 u126 126),Z1104,Z1104⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5440 u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6270 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z394,Z3652,Z7434,Z394⟩,⟨(R u87 Z1231 87),(R (R Z4834 u56 56) u90 90),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u45 Z1892 45),(R Z5610 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2764,Z6794,Z2764,Z2764⟩⟩,⟨⟨Z617,Z3868,Z7633,Z617⟩,⟨Z1381,Z4959,Z1381,Z1381⟩,⟨(R u112 Z2093 112),Z5708,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z2962,Z6933,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3261 u111 111) u128 128),(R Z7173 u16 16),(R u65 Z70 65)⟩,⟨(R u84 Z1018 84),(R Z4430 u90 90),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1582,Z5248,Z1582,Z1582⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z5822,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u78 Z287 78),Z3521,(R Z7330 u16 16),(R u78 Z287 78)⟩,⟨Z1124,(R Z4680 u56 56),Z1124,Z1124⟩,⟨Z1774,Z5463,Z1774,Z1774⟩,⟨Z2626,Z6422,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z449 65),Z3708,(R Z7459 u94 94),(R u65 Z449 65)⟩,⟨Z1258,(R Z4857 u126 126),Z1258,Z1258⟩,⟨Z1972,(R Z5635 u90 90),Z1972,Z1972⟩,⟨(R (R Z2812 u23 23) u56 56),Z6823,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u78 Z708 78),Z4004,Z7661,(R u78 Z708 78)⟩,⟨Z1412,(R Z4998 u56 56),Z1412,Z1412⟩,⟨Z2201,Z5732,Z2201,Z2201⟩,⟨(R u43 Z3009 43),Z6954,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z139,Z3327,Z7215,Z139⟩,⟨(R u84 Z1034 84),Z4510,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u87 Z1609 87),Z5271,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2509 113),(R Z5849 u56 56),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3564,(R Z7360 u16 16),(R u87 Z334 87)⟩,⟨(R u87 Z1176 87),(R Z4738 u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1837,Z5487,Z1837,Z1837⟩,⟨(R u84 Z2669 84),(R Z6587 u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u78 Z498 78),Z3763,(R Z7532 u94 94),(R u78 Z498 78)⟩,⟨(R Z1305 u90 90),(R Z4879 u56 56),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2017,(R Z5659 u56 56),Z2017,Z2017⟩,⟨Z2834,(R Z6853 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R Z774 u111 111),(R Z4042 u126 126),(R Z7702 u94 94),(R Z774 u111 111)⟩,⟨(R u84 Z1448 84),Z5015,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2229 107),Z5755,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3057 64),Z6975,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3104 u128 128),Z7012,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4120,(R Z7773 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1509,Z5046,Z1509,Z1509⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z5783 u56 56),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨(R u84 Z187 84),Z3417,(R Z7258 u94 94),(R u84 Z187 84)⟩,⟨(R u87 Z1083 87),(R Z4573 u56 56),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u64 Z1643 64),(R Z5307 u56 56),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2530 49),Z6042,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3614,Z7415,(R Z377 u16 16)⟩,⟨(R u87 Z1196 87),Z4805,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1876,(R (R Z5594 u56 56) u90 90),Z1876,Z1876⟩,⟨(R u113 Z2726 113),(R Z6773 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3830,(R Z7598 u94 94),(R Z587 u16 16)⟩,⟨Z1326,(R Z4924 u90 90),Z1326,Z1326⟩,⟨Z2062,Z5690,Z2062,Z2062⟩,⟨(R u113 Z2921 113),(R Z6908 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3173 64),(R Z7098 u94 94),(R u1 Z42 1)⟩,⟨(R (R Z959 u20 20) u23 23),Z4252,(R Z7794 u94 94),(R (R Z959 u20 20) u23 23)⟩,⟨Z1537,(R Z5235 u90 90),Z1537,Z1537⟩,⟨(R u109 Z2324 109),(R Z5805 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z244,Z3491,(R Z7308 u16 16),Z244⟩,⟨Z1108,Z4628,Z1108,Z1108⟩,⟨Z1731,Z5448,Z1731,Z1731⟩,⟨(R u49 Z2578 49),(R Z6314 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z400,Z3660,Z7442,Z400⟩,⟨(R u87 Z1235 87),Z4838,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 Z1925 109),(R (R Z5615 u90 90) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2776,Z6802,Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3876,Z7644,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1388,Z4965,Z1388,Z1388⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5713 u56 56),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2972,(R Z6937 u94 94),Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3268 64),(R (R Z7179 u16 16) u94 94),(R u1 Z91 1)⟩,⟨(R u84 Z1022 84),(R (R Z4454 u56 56) u90 90),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1591,(R Z5256 u126 126),Z1591,Z1591⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),Z5827,(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩⟩,⟨⟨(R u78 Z293 78),Z3528,(R Z7336 u16 16),(R u78 Z293 78)⟩,⟨Z1131,(R Z4712 u56 56),Z1131,Z1131⟩,⟨Z1781,Z5467,Z1781,Z1781⟩,⟨(R (R Z2651 u20 20) u56 56),Z6438,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z463,Z3715,Z7476,Z463⟩,⟨Z1267,Z4861,Z1267,Z1267⟩,⟨Z1979,(R Z5640 u90 90),Z1979,Z1979⟩,⟨Z2818,Z6827,Z2818,Z2818⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4011,Z7676,(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1417,Z5002,Z1417,Z1417⟩,⟨(R Z2206 u110 110),(R Z5739 u56 56),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u43 Z3019 43),(R Z6962 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨Z152,Z3351,Z7225,Z152⟩,⟨(R u84 Z1038 84),Z4528,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1614,Z5276,Z1614,Z1614⟩,⟨(R u113 Z2513 113),(R Z5857 u56 56),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3572,(R (R Z7366 u16 16) u94 94),(R u87 Z343 87)⟩,⟨(R u87 Z1180 87),(R Z4747 u56 56),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1843,Z5493,Z1843,Z1843⟩,⟨(R u84 Z2673 84),(R Z6722 u94 94),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u43 Z519 43),Z3773,(R Z7536 u94 94),(R u43 Z519 43)⟩,⟨Z1310,Z4883,Z1310,Z1310⟩,⟨Z2025,Z5663,Z2025,Z2025⟩,⟨Z2872,Z6863,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z806 78),Z4047,Z7728,(R u78 Z806 78)⟩,⟨(R u84 Z1459 84),Z5020,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2234 107),Z5760,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3064 64),Z6980,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3080,Z6993,(R u1 Z8 1)⟩,⟨(R u112 (R u78 Z816 78) 112),Z4080,(R Z7737 u94 94),(R u112 (R u78 Z816 78) 112)⟩,⟨Z1471,Z5030,Z1471,Z1471⟩,⟨Z2242,(R Z5766 u126 126),Z2242,Z2242⟩⟩,⟨⟨Z163,Z3372,Z7236,Z163⟩,⟨Z1062,Z4550,Z1062,Z1062⟩,⟨Z1621,(R Z5288 u56 56),Z1621,Z1621⟩,⟨(R u113 Z2518 113),(R Z5862 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z354,Z3587,(R Z7385 u16 16),Z354⟩,⟨(R u87 Z1185 87),Z4773,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1853,(R Z5503 u56 56),Z1853,Z1853⟩,⟨(R u49 Z2687 49),(R Z6739 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3799,Z7573,(R u107 Z548 107)⟩,⟨Z1315,(R Z4890 u56 56),Z1315,Z1315⟩,⟨Z2038,(R Z5670 u126 126),Z2038,Z2038⟩,⟨Z2882,Z6874,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3143 109),Z7028,(R u65 Z30 65)⟩,⟨(R Z905 u20 20),Z4216,(R Z7779 u94 94),(R Z905 u20 20)⟩,⟨(R Z1516 u94 94),Z5055,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2278 107),(R Z5788 u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3436,(R Z7263 u94 94),(R u1 Z206 1)⟩,⟨Z1097,(R Z4584 u126 126),Z1097,Z1097⟩,⟨Z1668,(R Z5312 u126 126),Z1668,Z1668⟩,⟨(R u113 Z2551 113),Z6118,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z383,Z3632,(R Z7425 u94 94),Z383⟩,⟨Z1201,(R Z4826 u90 90),Z1201,Z1201⟩,⟨Z1884,(R Z5599 u90 90),Z1884,Z1884⟩,⟨Z2751,Z6782,Z2751,Z2751⟩⟩,⟨⟨Z602,Z3854,(R Z7603 u94 94),Z602⟩,⟨Z1333,(R Z4935 u126 126),Z1333,Z1333⟩,⟨(R u112 Z2083 112),(R Z5696 u126 126),(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨(R u113 Z2937 113),(R Z6919 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3220 64),(R Z7128 u94 94),(R u65 Z63 65)⟩,⟨(R u87 (R u84 Z969 84) 87),Z4326,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R Z1545 u14 14),(R Z5240 u90 90),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u45 Z2334 45),(R Z5814 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3500,(R Z7320 u16 16),(R Z269 u14 14)⟩,⟨Z1113,Z4652,Z1113,Z1113⟩,⟨Z1754,Z5454,Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R Z6366 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z406,Z3677,Z7451,Z406⟩,⟨(R u84 Z1240 84),Z4846,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1955,(R (R Z5623 u90 90) u126 126),Z1955,Z1955⟩,⟨(R Z2784 u126 126),Z6812,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u109 Z659 109),Z3982,(R Z7652 u94 94),(R u109 Z659 109)⟩,⟨Z1393,(R Z4985 u90 90),Z1393,Z1393⟩,⟨Z2155,(R Z5721 u56 56),Z2155,Z2155⟩,⟨(R (R Z2995 u90 90) u126 126),Z6942,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3319,Z7191,(R u65 Z117 65)⟩,⟨(R u84 Z1027 84),(R Z4466 u90 90),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1602,(R Z5264 u56 56),Z1602,Z1602⟩,⟨(R u49 Z2496 49),Z5836,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z309,Z3547,(R (R Z7344 u16 16) u94 94),Z309⟩,⟨(R Z1142 u94 94),(R Z4722 u126 126),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z1815 107),(R Z5477 u56 56),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u84 Z2661 84),Z6527,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z480 u14 14),Z3722,(R Z7492 u94 94),(R Z480 u14 14)⟩,⟨Z1280,Z4867,Z1280,Z1280⟩,⟨(R Z1990 u110 110),(R (R Z5649 u56 56) u90 90),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u87 Z2823 87),Z6842,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4034 u56 56),Z7693,(R Z748 u16 16)⟩,⟨Z1426,(R Z5008 u56 56),Z1426,Z1426⟩,⟨(R u43 Z2216 43),(R (R Z5748 u56 56) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3037 107),Z6967,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3094,(R Z7002 u94 94),(R u1 Z18 1)⟩,⟨Z820,(R Z4108 u56 56),Z7742,Z820⟩,⟨Z1489,Z5035,Z1489,Z1489⟩,⟨(R u43 Z2250 43),Z5771,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R Z167 u20 20),Z3382,Z7242,(R Z167 u20 20)⟩,⟨Z1067,Z4555,Z1067,Z1067⟩,⟨(R u64 Z1629 64),Z5295,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2522,(R Z5872 u126 126),Z2522,Z2522⟩⟩,⟨⟨Z360,Z3595,(R Z7393 u16 16),Z360⟩,⟨(R u87 Z1189 87),(R Z4780 u56 56),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1862,Z5507,Z1862,Z1862⟩,⟨(R u113 Z2712 113),Z6756,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3813,(R Z7579 u94 94),(R u107 Z557 107)⟩,⟨Z1319,(R Z4898 u56 56),Z1319,Z1319⟩,⟨(R Z2046 u111 111),(R Z5678 u126 126),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2890 u128 128),(R Z6892 u94 94),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3151 109),(R (R Z7059 u16 16) u94 94),Z35⟩,⟨(R u84 Z921 84),Z4230,(R Z7784 u94 94),(R u84 Z921 84)⟩,⟨Z1523,Z5212,Z1523,Z1523⟩,⟨(R u45 Z2306 45),(R Z5794 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3462,(R Z7296 u16 16),(R u65 Z226 65)⟩,⟨Z1101,(R Z4608 u56 56),Z1101,Z1101⟩,⟨(R Z1676 u128 128),(R Z5434 u90 90),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2555 113),(R Z6242 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z390,Z3639,Z7429,Z390⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),(R Z4830 u90 90),(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z1224 u20 20) u23 23) u56 56)⟩,⟨Z1888,(R Z5605 u90 90),Z1888,Z1888⟩,⟨Z2759,Z6789,Z2759,Z2759⟩⟩,⟨⟨Z612,Z3862,Z7623,Z612⟩,⟨Z1365,Z4955,Z1365,Z1365⟩,⟨(R u112 Z2089 112),(R Z5704 u56 56),(R u112 Z2089 112),(R u112 Z2089 112)⟩,⟨Z2956,(R Z6925 u16 16),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3252,(R Z7141 u94 94),(R u65 Z67 65)⟩,⟨Z982,(R Z4356 u56 56),Z982,Z982⟩,⟨Z1576,(R (R Z5245 u90 90) u126 126),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5819 u56 56),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3506,(R Z7326 u16 16),(R Z273 u14 14)⟩,⟨Z1119,(R Z4668 u126 126),Z1119,Z1119⟩,⟨Z1769,(R Z5460 u56 56),Z1769,Z1769⟩,⟨(R u113 Z2614 113),Z6410,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3684,(R Z7456 u94 94),(R u65 Z437 65)⟩,⟨Z1247,Z4853,Z1247,Z1247⟩,⟨Z1965,(R Z5629 u90 90),Z1965,Z1965⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6820 u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u78 Z698 78),(R Z3999 u90 90),(R Z7656 u94 94),(R u78 Z698 78)⟩,⟨Z1409,(R Z4990 u90 90),Z1409,Z1409⟩,⟨Z2178,(R Z5728 u56 56),Z2178,Z2178⟩,⟨Z2999,Z6947,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3323,Z7196,(R u65 Z127 65)⟩,⟨(R u84 Z1031 84),Z4484,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u87 Z1606 87),Z5268,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2506 113),Z5842,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3557,(R Z7355 u16 16),(R Z324 u23 23)⟩,⟨(R Z1146 u94 94),(R Z4730 u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z1828 107),(R Z5484 u56 56),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2665,(R Z6582 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z486 78),Z3739,(R Z7513 u94 94),(R u78 Z486 78)⟩,⟨(R Z1301 u90 90),(R Z4874 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z1995 u110 110),Z5653,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u87 Z2831 87),(R Z6850 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z758,Z4039,(R Z7699 u94 94),Z758⟩,⟨(R Z1437 u20 20),Z5012,(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨(R u43 Z2225 43),(R Z5752 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),Z6972,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3101 u128 128),(R Z7006 u94 94),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4114 u126 126),(R Z7770 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1505,Z5041,Z1505,Z1505⟩,⟨(R u107 Z2270 107),Z5776,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u84 Z183 84),Z3395,Z7253,(R u84 Z183 84)⟩,⟨(R u87 Z1072 87),Z4564,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1636,Z5300,Z1636,Z1636⟩,⟨(R u49 Z2526 49),(R Z5994 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z369,Z3602,Z7412,Z369⟩,⟨(R u87 Z1193 87),(R Z4800 u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1867,(R Z5589 u90 90),Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R Z6767 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z567,Z3821,Z7593,Z567⟩,⟨Z1323,Z4902,Z1323,Z1323⟩,⟨Z2050,(R Z5685 u126 126),Z2050,Z2050⟩,⟨(R u49 Z2895 49),Z6905,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3169 64),(R Z7073 u94 94),(R u1 Z39 1)⟩,⟨Z936,Z4244,(R Z7789 u94 94),Z936⟩,⟨Z1530,Z5219,Z1530,Z1530⟩,⟨(R u45 Z2312 45),(R Z5800 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3467,(R Z7303 u16 16),(R u65 Z233 65)⟩,⟨Z1105,Z4618,Z1105,Z1105⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5441 u90 90) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2574,Z6298,Z2574,Z2574⟩⟩,⟨⟨Z395,Z3653,(R Z7435 u94 94),Z395⟩,⟨(R u87 (R u84 Z1232 84) 87),(R Z4835 u90 90),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u45 Z1898 45),(R Z5611 u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2770,(R Z6797 u94 94),Z2770,Z2770⟩⟩,⟨⟨Z618,Z3873,(R Z7634 u94 94),Z618⟩,⟨Z1383,(R Z4962 u56 56),Z1383,Z1383⟩,⟨(R u112 Z2095 112),Z5709,(R u112 Z2095 112),(R u112 Z2095 112)⟩,⟨Z2965,Z6934,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3262 u111 111) u128 128),(R Z7175 u16 16),(R u65 Z71 65)⟩,⟨(R u84 Z1019 84),(R Z4438 u90 90),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1584,Z5250,Z1584,Z1584⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(R Z5824 u56 56),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩⟩,⟨⟨(R u78 Z288 78),Z3522,(R Z7332 u16 16),(R u78 Z288 78)⟩,⟨Z1125,Z4684,Z1125,Z1125⟩,⟨Z1778,Z5464,Z1778,Z1778⟩,⟨Z2628,Z6426,Z2628,Z2628⟩⟩,⟨⟨Z455,Z3710,Z7464,Z455⟩,⟨Z1260,Z4858,Z1260,Z1260⟩,⟨Z1973,(R (R Z5636 u90 90) u126 126),Z1973,Z1973⟩,⟨Z2815,Z6824,Z2815,Z2815⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4007,Z7663,(R (R u78 Z719 78) u110 110)⟩,⟨Z1413,Z4999,Z1413,Z1413⟩,⟨(R Z2202 u110 110),Z5735,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u43 Z3015 43),Z6959,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z141,Z3328,Z7216,Z141⟩,⟨(R u84 Z1035 84),Z4512,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1611,(R Z5273 u56 56),Z1611,Z1611⟩,⟨(R u113 Z2510 113),(R Z5850 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3566,(R (R Z7363 u16 16) u94 94),(R u87 Z336 87)⟩,⟨(R u87 Z1177 87),Z4739,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1838,(R Z5490 u56 56),Z1838,Z1838⟩,⟨(R u84 Z2670 84),Z6630,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u78 Z503 78),Z3765,(R Z7533 u94 94),(R u78 Z503 78)⟩,⟨Z1306,Z4880,Z1306,Z1306⟩,⟨Z2018,Z5660,Z2018,Z2018⟩,⟨Z2867,(R Z6854 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R Z775 u111 111),(R Z4043 u126 126),(R Z7703 u94 94),(R Z775 u111 111)⟩,⟨Z1449,(R Z5017 u56 56),Z1449,Z1449⟩,⟨(R u107 Z2230 107),(R Z5757 u56 56),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3059 64),Z6977,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3105,Z7019,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4202 u90 90),(R Z7774 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1510,(R Z5051 u56 56),Z1510,Z1510⟩,⟨(R u112 (R u107 Z2274 107) 112),(R (R Z5784 u56 56) u126 126),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨Z189,Z3418,(R Z7259 u94 94),Z189⟩,⟨(R u87 Z1084 87),(R Z4574 u56 56),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R Z1646 u16 16),(R (R Z5308 u56 56) u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2531 49),Z6050,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3615,Z7417,(R Z378 u16 16)⟩,⟨(R u87 Z1197 87),(R Z4809 u56 56),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1877,(R Z5595 u90 90),Z1877,Z1877⟩,⟨Z2731,(R Z6775 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z588 u16 16),Z3835,(R Z7599 u94 94),(R Z588 u16 16)⟩,⟨Z1327,Z4926,Z1327,Z1327⟩,⟨Z2076,(R Z5691 u126 126),Z2076,Z2076⟩,⟨(R u113 Z2924 113),Z6909,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3176,Z7103,(R u1 Z43 1)⟩,⟨(R Z960 u20 20),(R Z4318 u90 90),Z7808,(R Z960 u20 20)⟩,⟨(R Z1540 u14 14),(R Z5236 u90 90),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2325 109),Z5806,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z247,Z3493,(R (R Z7311 u16 16) u94 94),Z247⟩,⟨Z1109,(R Z4636 u56 56),Z1109,Z1109⟩,⟨Z1742,(R Z5450 u56 56),Z1742,Z1742⟩,⟨(R u49 Z2579 49),(R Z6315 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z401,Z3671,(R Z7444 u94 94),Z401⟩,⟨(R u87 Z1236 87),Z4839,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 Z1930 109),(R Z5617 u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2779,Z6806,Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3880,Z7645,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1389,(R Z4979 u90 90),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5714,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2975,Z6938,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3271 64),(R Z7182 u16 16),(R u1 Z100 1)⟩,⟨(R u84 Z1023 84),(R (R Z4455 u56 56) u90 90),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1594 u23 23),Z5257,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u49 Z2490 49),(R Z5832 u56 56),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z296,Z3530,(R Z7338 u16 16),Z296⟩,⟨Z1133,(R (R Z4714 u56 56) u126 126),Z1133,Z1133⟩,⟨Z1782,(R Z5469 u56 56),Z1782,Z1782⟩,⟨(R Z2652 u20 20),Z6442,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z469,Z3716,Z7479,Z469⟩,⟨Z1273,Z4862,Z1273,Z1273⟩,⟨Z1981,(R (R Z5641 u90 90) u126 126),Z1981,Z1981⟩,⟨Z2819,(R Z6830 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4012,Z7678,(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1419,Z5003,Z1419,Z1419⟩,⟨(R u43 Z2210 43),Z5740,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3028 107),Z6963,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z154,Z3352,Z7227,Z154⟩,⟨(R u84 Z1039 84),(R Z4538 u56 56),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u87 Z1615 87),Z5282,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2514 113),(R (R Z5858 u56 56) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3574,(R (R Z7367 u16 16) u94 94),(R u87 Z345 87)⟩,⟨(R u87 Z1181 87),Z4748,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1847,(R Z5495 u56 56),Z1847,Z1847⟩,⟨(R u84 Z2674 84),Z6724,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u43 Z522 43),Z3774,(R Z7537 u94 94),(R u43 Z522 43)⟩,⟨Z1311,(R Z4885 u56 56),Z1311,Z1311⟩,⟨Z2026,Z5664,Z2026,Z2026⟩,⟨Z2873,Z6869,Z2873,Z2873⟩⟩,⟨⟨(R u112 (R u78 Z807 78) 112),Z4048,(R Z7733 u94 94),(R u112 (R u78 Z807 78) 112)⟩,⟨(R Z1462 u90 90),Z5021,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2238 107),Z5761,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3065 64),Z6982,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34342 ok34342)
