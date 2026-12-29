import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s25782 : Store4 := (node (node (node (node (node (node (lf 4650039322884967428) (lf 211277) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31050257063) (lf 14178781253660) (lf 31050257063) (lf 31050257063)) (node (lf 8470158879) (lf 13219137093690) (lf 8470158879) (lf 8470158879)) (node (lf 12391577405141072) (lf 8597928361883686) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 40704651) (lf 26210267152) (lf 40704651) (lf 40704651)) (node (lf 31855040141) (lf 6344753068134430) (lf 31855040141) (lf 31855040141)) (node (lf 10890807817) (lf 14525360274492) (lf 10890807817) (lf 10890807817)) (lf 29152811)) (node (node (lf 28093784719) (lf 30115953760) (lf 28093784719) (lf 28093784719)) (node (lf 23802501801) (lf 12804402738216) (lf 23802501801) (lf 23802501801)) (node (lf 107089) (lf 15964430192652) (lf 107089) (lf 107089)) (lf 64349909)) (node (node (lf 7610840062175368) (lf 14176633763864) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 48065193) (lf 7473266470984750) (lf 48065193) (lf 48065193)) (node (lf 114375) (lf 8174888844025876) (lf 114375) (lf 114375)) (lf 202005))) (node (node (node (lf 18094597) (lf 210263) (lf 18094597) (lf 18094597)) (node (lf 46486183) (lf 14591904996380) (lf 46486183) (lf 46486183)) (node (lf 13219822918814) (lf 13769698218048) (lf 13219822918814) (lf 13219822918814)) (node (lf 120515) (lf 8601227433662506) (lf 120515) (lf 120515))) (node (node (lf 23257750149) (lf 26213937182) (lf 23257750149) (lf 23257750149)) (node (lf 14911036967) (lf 7893690085304350) (lf 14911036967) (lf 14911036967)) (node (lf 8177645701662856) (lf 6624850704607240) (lf 8177645701662856) (lf 8177645701662856)) (lf 62245549)) (node (node (lf 47001235) (lf 6133644954980368) (lf 47001235) (lf 47001235)) (node (lf 7933290003) (lf 14591110719528) (lf 7933290003) (lf 7933290003)) (node (lf 21271057) (lf 6908250365648908) (lf 21271057) (lf 21271057)) (lf 128635)) (node (node (lf 9998691925767180) (lf 7893139524179992) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8202774059) (lf 7894105354957876) (lf 8202774059) (lf 8202774059)) (node (lf 56994505) (lf 12941583743014) (lf 56994505) (lf 56994505)) (lf 215327))) (node (node (node (lf 37556871) (lf 220075) (lf 37556871) (lf 37556871)) (node (lf 5370334616419582986) (lf 15417615608860) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 13288409751712) (lf 14183087250504) (lf 13288409751712) (lf 13288409751712)) (node (lf 125669) (lf 7331431348993084) (lf 125669) (lf 125669))) (node (node (lf 23529857679) (lf 14182432414774) (lf 23529857679) (lf 23529857679)) (node (lf 32124526251) (lf 14040011151390) (lf 32124526251) (lf 32124526251)) (node (lf 5984585725245949964) (lf 7330462296989704) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 29153897)) (node (node (lf 12389946041476) (lf 6556819495873552) (lf 12389946041476) (lf 12389946041476)) (node (lf 21173665817620) (lf 13217256472620) (lf 21173665817620) (lf 21173665817620)) (node (lf 43603) (lf 12940773718030) (lf 43603) (lf 43603)) (lf 17212680288444)) (node (node (lf 21650813585) (lf 12527378918424) (lf 21650813585) (lf 21650813585)) (node (lf 8740170269) (lf 14180404468788) (lf 8740170269) (lf 8740170269)) (node (lf 113363) (lf 16378899782704) (lf 113363) (lf 113363)) (lf 214325))) (node (node (node (lf 27017941639) (lf 214393) (lf 27017941639) (lf 27017941639)) (node (lf 14642600491) (lf 14045636759580) (lf 14642600491) (lf 14642600491)) (node (lf 8036632260609156) (lf 27681943630) (lf 8036632260609156) (lf 8036632260609156)) (lf 8671741968485542)) (node (node (lf 6581132809) (lf 25802868288) (lf 6581132809) (lf 6581132809)) (node (lf 8386960926002318) (lf 11979770584104) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 106063) (lf 8599298724896776) (lf 106063) (lf 106063)) (lf 32303731)) (node (node (lf 48049811) (lf 7895474912664592) (lf 48049811) (lf 48049811)) (node (lf 64318101) (lf 12392891181102) (lf 64318101) (lf 64318101)) (node (lf 48729) (lf 12253580518420) (lf 48729) (lf 48729)) (lf 201987)) (node (node (lf 26147) (lf 14588961663000) (lf 26147) (lf 26147)) (node (lf 97855) (lf 13768354467894) (lf 97855) (lf 97855)) (node (lf 24422941) (lf 16248977021032) (lf 24422941) (lf 24422941)) (lf 211265)))) (node (node (node (node (lf 99973) (lf 221517) (lf 99973) (lf 99973)) (node (lf 15828877659782) (lf 12392604915740) (lf 15828877659782) (lf 15828877659782)) (node (lf 25954186935) (lf 7895343110854714) (lf 25954186935) (lf 25954186935)) (node (lf 15491736383648) (lf 6626779413372970) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 53288587) (lf 15419375140888) (lf 53288587) (lf 53288587)) (node (lf 31856089741) (lf 7189178004557854) (lf 31856089741) (lf 31856089741)) (node (lf 5911824443228325896) (lf 6202088480577544) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 62772939)) (node (node (lf 28097979017) (lf 7469551592681488) (lf 28097979017) (lf 28097979017)) (node (lf 25950510737) (lf 7191378370007080) (lf 25950510737) (lf 25950510737)) (node (lf 10892384785) (lf 6203875723856908) (lf 10892384785) (lf 10892384785)) (lf 64334517)) (node (node (lf 15482395) (lf 10878109891608) (lf 15482395) (lf 15482395)) (node (lf 48059033) (lf 14591914453038) (lf 48059033) (lf 48059033)) (node (lf 8670640303869078) (lf 6697282644239380) (lf 8670640303869078) (lf 8670640303869078)) (lf 214297))) (node (node (node (lf 70277) (lf 218455) (lf 70277) (lf 70277)) (node (lf 90793) (lf 12531118139420) (lf 90793) (lf 90793)) (node (lf 17071677) (lf 14182015081536) (lf 17071677) (lf 17071677)) (node (lf 28627557) (lf 7331292299425840) (lf 28627557) (lf 28627557))) (node (node (lf 14041896524426) (lf 26216558632) (lf 14041896524426) (lf 14041896524426)) (node (lf 6319525391) (lf 7049402587835422) (lf 6319525391) (lf 6319525391)) (node (lf 54368971) (lf 12116138418184) (lf 54368971) (lf 54368971)) (lf 33349227)) (node (node (lf 7121154581) (lf 11564230922256) (lf 7121154581) (lf 7121154581)) (node (lf 25146780339) (lf 7189592200469548) (lf 25146780339) (lf 25146780339)) (node (lf 28105874065) (lf 8597100238495756) (lf 28105874065) (lf 28105874065)) (lf 128699)) (node (node (lf 10069194215795726) (lf 11977623100440) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25416263339) (lf 13218330214452) (lf 25416263339) (lf 25416263339)) (node (lf 56988313) (lf 12942120613930) (lf 56988313) (lf 56988313)) (lf 197927))) (node (node (node (lf 43851399) (lf 203117) (lf 43851399) (lf 43851399)) (node (lf 25144679083) (lf 13768878748700) (lf 25144679083) (lf 25144679083)) (node (lf 104131) (lf 26876637256) (lf 104131) (lf 104131)) (node (lf 27577895) (lf 8176268602279996) (lf 27577895) (lf 27577895))) (node (node (lf 23529856647) (lf 14182433463354) (lf 23529856647) (lf 23529856647)) (node (lf 32124526223) (lf 14589766969374) (lf 32124526223) (lf 32124526223)) (node (lf 31864494795) (lf 6697968228399112) (lf 31864494795) (lf 31864494795)) (lf 29151793)) (node (node (lf 14592728181380) (lf 7894100523119632) (lf 14592728181380) (lf 14592728181380)) (node (lf 47539861) (lf 13767013863468) (lf 47539861) (lf 47539861)) (node (lf 108179) (lf 6626363338413070) (lf 108179) (lf 108179)) (lf 6885977045520137278)) (node (node (lf 30241275537) (lf 7894101596861464) (lf 30241275537) (lf 30241275537)) (node (lf 11122667829090332) (lf 15417353486388) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 128735) (lf 14318926078012) (lf 128735) (lf 128735)) (lf 213303))) (node (node (node (lf 27022140041) (lf 221561) (lf 27022140041) (lf 27022140041)) (node (lf 8200149517) (lf 15420568410140) (lf 8200149517) (lf 8200149517)) (node (lf 27038279) (lf 30097862752) (lf 27038279) (lf 27038279)) (lf 27562537)) (node (node (lf 10876099081) (lf 26894728264) (lf 10876099081) (lf 10876099081)) (node (lf 6589010449) (lf 7471478959269928) (lf 6589010449) (lf 6589010449)) (node (lf 6020685853485732878) (lf 11015017211916) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 64349875)) (node (node (lf 78361) (lf 14587889494032) (lf 78361) (lf 78361)) (node (lf 10915271640894486) (lf 12530331708462) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 42567) (lf 15964432289812) (lf 42567) (lf 42567)) (lf 218023)) (node (node (lf 60123781) (lf 20434186264) (lf 60123781) (lf 60123781)) (node (lf 17062723131) (lf 14043233949750) (lf 17062723131) (lf 17062723131)) (node (lf 115421) (lf 6204154091426854) (lf 115421) (lf 115421)) (lf 219457)))) (node (node (node (node (lf 75403) (lf 216399) (lf 75403) (lf 75403)) (node (lf 14105727527) (lf 14179318126620) (lf 14105727527) (lf 14105727527)) (node (lf 25954184863) (lf 14181209775162) (lf 25954184863) (lf 25954184863)) (node (lf 118501) (lf 6697972791801898) (lf 118501) (lf 118501))) (node (node (lf 3896777227) (lf 26212367384) (lf 3896777227) (lf 3896777227)) (node (lf 8316454742348940) (lf 11840987879454) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 31327621829) (lf 8313150821636104) (lf 31327621829) (lf 31327621829)) (lf 8812479994762410)) (node (node (lf 7330465535302796) (lf 12388846811152) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 6767586187497616) (lf 13766476992552) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 13040393745) (lf 6274519346467852) (lf 13040393745) (lf 13040393745)) (lf 33353271)) (node (node (lf 49100435) (lf 7048439709847576) (lf 49100435) (lf 49100435)) (node (lf 50680473) (lf 23386976302) (lf 50680473) (lf 50680473)) (node (lf 31765077) (lf 8386957150813204) (lf 31765077) (lf 31765077)) (lf 211229))) (node (node (node (lf 51714693) (lf 217435) (lf 51714693) (lf 51714693)) (node (lf 119465) (lf 14180391872540) (lf 119465) (lf 119465)) (node (lf 50691773) (lf 15418965672000) (lf 50691773) (lf 50691773)) (node (lf 62247653) (lf 8597929704060976) (lf 62247653) (lf 62247653))) (node (node (lf 4165213707) (lf 26217607212) (lf 4165213707) (lf 4165213707)) (node (lf 14910510607) (lf 12803060560926) (lf 14910510607) (lf 14910510607)) (node (lf 10891859525) (lf 16239307053064) (lf 10891859525) (lf 10891859525)) (lf 17074802223)) (node (node (lf 11422415381) (lf 11839110404112) (lf 11422415381) (lf 11422415381)) (node (lf 16655125670067) (lf 12392624318508) (lf 16655125670067) (lf 16655125670067)) (node (lf 30253882057) (lf 8175712404011020) (lf 30253882057) (lf 30253882057)) (lf 64346845)) (node (node (lf 5155429569463331854) (lf 7190001832978456) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8809175004832922) (lf 13768086032436) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 63069) (lf 16240655521834) (lf 63069) (lf 63069)) (lf 197931))) (node (node (node (lf 70153) (lf 218023) (lf 70153) (lf 70153)) (node (lf 12805221734026) (lf 15418152481820) (lf 12805221734026) (lf 12805221734026)) (node (lf 5840188786643076100) (lf 14595940984908) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64869095) (lf 8319479992864828) (lf 64869095) (lf 64869095))) (node (node (lf 7259957204161670) (lf 14044996081728) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32123999887) (lf 21239492638) (lf 32123999887) (lf 32123999887)) (node (lf 29717011085) (lf 8597924335351816) (lf 29717011085) (lf 29717011085)) (lf 28627505)) (node (node (lf 14429715) (lf 7894512839983120) (lf 14429715) (lf 14429715)) (node (lf 32930883221) (lf 14179329154092) (lf 32930883221) (lf 32930883221)) (node (lf 6128138514200037396) (lf 7331287736023054) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 65121)) (node (node (lf 30249665177) (lf 13214573690904) (lf 30249665177) (lf 30249665177)) (node (lf 50690747) (lf 7190418176373814) (lf 50690747) (lf 50690747)) (node (lf 104091) (lf 16792827258940) (lf 104091) (lf 104091)) (lf 220471))) (node (node (node (lf 7048439726935172) (lf 210303) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 10562741395806732) (lf 27681922076) (lf 10562741395806732) (lf 10562741395806732)) (node (lf 60658375) (lf 14311929716744) (lf 60658375) (lf 60658375)) (lf 31333140680)) (node (node (lf 9575653213215756) (lf 14596229081166) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 12869137) (lf 6556822717099048) (lf 12869137) (lf 12869137)) (node (lf 32132931271) (lf 6906326220285964) (lf 32132931271) (lf 32132931271)) (lf 16271074901)) (node (node (lf 9857674860046344) (lf 10878086297624) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 48064151) (lf 7261198164197422) (lf 48064151) (lf 48064151)) (node (lf 6165082517612825622) (lf 6203876797598740) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 198925)) (node (node (lf 30648914052) (lf 14039999593500) (lf 30648914052) (lf 30648914052)) (node (lf 8740691487) (lf 14592988194870) (lf 8740691487) (lf 8740691487)) (node (lf 49759) (lf 6697147621204006) (lf 49759) (lf 49759)) (lf 202053)))) (node (node (node (node (lf 68101) (lf 214357) (lf 68101) (lf 68101)) (node (lf 46486183) (lf 12530312829980) (lf 46486183) (lf 46486183)) (node (lf 25684696735) (lf 15418158792762) (lf 25684696735) (lf 25684696735)) (node (lf 120551) (lf 8316453919946794) (lf 120551) (lf 120551))) (node (node (lf 10346570253) (lf 51179548) (lf 10346570253) (lf 10346570253)) (node (lf 6589011471) (lf 6556683935967262) (lf 6589011471) (lf 6589011471)) (node (lf 7614145052117128) (lf 7328125834763272) (lf 7614145052117128) (lf 7614145052117128)) (lf 12814616116631596)) (node (node (lf 7088659) (lf 5921851526102032) (lf 7088659) (lf 7088659)) (node (lf 13217941246096) (lf 14178792283176) (lf 13217941246096) (lf 13217941246096)) (node (lf 25469517) (lf 8596687921632268) (lf 25469517) (lf 25469517)) (lf 31780469)) (node (node (lf 8194894349) (lf 11565304664088) (lf 8194894349) (lf 8194894349)) (node (lf 25817075864) (lf 7893830477048884) (lf 25817075864) (lf 25817075864)) (node (lf 31765065) (lf 8177087867297812) (lf 31765065) (lf 31765065)) (lf 218397))) (node (node (node (lf 10228231) (lf 211297) (lf 10228231) (lf 10228231)) (node (lf 31319216777) (lf 12806265531420) (lf 31319216777) (lf 31319216777)) (node (lf 25954181793) (lf 14045648296008) (lf 25954181793) (lf 25954181793)) (node (lf 64346853) (lf 8389847126954032) (lf 64346853) (lf 64346853))) (node (node (lf 10615529999) (lf 15419382480948) (lf 10615529999) (lf 10615529999)) (node (lf 14914706959) (lf 13765133242398) (lf 14914706959) (lf 14914706959)) (node (lf 12502469133) (lf 6626362533106696) (lf 12502469133) (lf 12502469133)) (lf 32139496654)) (node (node (lf 28635900563) (lf 6415944567515152) (lf 28635900563) (lf 28635900563)) (node (lf 8201201173) (lf 12530063273004) (lf 8201201173) (lf 8201201173)) (node (lf 14390073069712) (lf 8319473550413836) (lf 14390073069712) (lf 14390073069712)) (lf 33618516188)) (node (node (lf 7824008820896918) (lf 12389939963928) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8740173365) (lf 14042963941428) (lf 8740173365) (lf 8740173365)) (node (lf 63051) (lf 13080364874800) (lf 63051) (lf 63051)) (lf 197939))) (node (node (node (lf 9808650761) (lf 207221) (lf 9808650761) (lf 9808650761)) (node (lf 16105367754378) (lf 14182002491420) (lf 16105367754378) (lf 16105367754378)) (node (lf 30791799493) (lf 27413508172) (lf 30791799493) (lf 30791799493)) (node (lf 62770887) (lf 8390129521055848) (lf 62770887) (lf 62770887))) (node (node (lf 74257) (lf 25801293859) (lf 74257) (lf 74257)) (node (lf 6697148857535630) (lf 6556272961281064) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 8317833031813260) (lf 8176261622958088) (lf 8317833031813260) (lf 8317833031813260)) (lf 53809)) (node (node (lf 41759383) (lf 13763254194192) (lf 41759383) (lf 41759383)) (node (lf 125621) (lf 15416279744556) (lf 125621) (lf 125621)) (node (lf 7755433910044820) (lf 8388193296097294) (lf 7755433910044820) (lf 7755433910044820)) (lf 62017)) (node (node (lf 15418974878864) (lf 14039205845016) (lf 15418974878864) (lf 15418974878864)) (node (lf 50690741) (lf 12806283359286) (lf 50690741) (lf 50690741)) (node (lf 25475669) (lf 16380778830910) (lf 25475669) (lf 25475669)) (lf 219451))) (node (node (node (lf 11278859) (lf 217471) (lf 11278859) (lf 11278859)) (node (lf 49633963) (lf 30096277532) (lf 49633963) (lf 49633963)) (node (lf 14112034373) (lf 12114513911828) (lf 14112034373) (lf 14112034373)) (lf 31332602024)) (node (node (lf 21647138445) (lf 15421668114516) (lf 21647138445) (lf 21647138445)) (node (lf 8737018385) (lf 7049678807921704) (lf 8737018385) (lf 8737018385)) (node (lf 8389164252632262) (lf 12116139466764) (lf 8389164252632262) (lf 8389164252632262)) (lf 15729994293)) (node (node (lf 21649238665) (lf 12802238986264) (lf 21649238665) (lf 21649238665)) (node (lf 64843431) (lf 13767282298926) (lf 64843431) (lf 64843431)) (node (lf 126681) (lf 6626364143719444) (lf 126681) (lf 126681)) (lf 215313)) (node (node (lf 5299825134215644166) (lf 21239446556) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062196791) (lf 24460718134) (lf 17062196791) (lf 17062196791)) (node (lf 115423) (lf 6909078489036838) (lf 115423) (lf 115423)) (lf 213321))))) (node (node (node (node (node (lf 69253) (lf 212301) (lf 69253) (lf 69253)) (node (lf 31052357287) (lf 15415736553500) (lf 31052357287) (lf 31052357287)) (node (lf 17062194735) (lf 7472855764734010) (lf 17062194735) (lf 17062194735)) (node (lf 30257029793) (lf 8386959566732326) (lf 30257029793) (lf 30257029793))) (node (node (lf 44898955) (lf 26210270224) (lf 44898955) (lf 44898955)) (node (lf 49636013) (lf 6555859302240286) (lf 49636013) (lf 49636013)) (node (lf 14112033289) (lf 5216926054750216) (lf 14112033289) (lf 14112033289)) (lf 62773995)) (node (node (lf 23794621065) (lf 51182712) (lf 23794621065) (lf 23794621065)) (node (lf 25950510765) (lf 12804404311080) (lf 25950510765) (lf 25950510765)) (node (lf 10892384841) (lf 16239308101644) (lf 10892384841) (lf 10892384841)) (lf 64349877)) (node (node (lf 79387) (lf 15413589063704) (lf 79387) (lf 79387)) (node (lf 48065177) (lf 14179597589550) (lf 48065177) (lf 48065177)) (node (lf 126663) (lf 8315626333429780) (lf 126663) (lf 126663)) (lf 206101))) (node (node (node (lf 18098693) (lf 213335) (lf 18098693) (lf 18098693)) (node (lf 23800925833) (lf 15416541862940) (lf 23800925833) (lf 23800925833)) (node (lf 13150432353438) (lf 14044574554176) (lf 13150432353438) (lf 13150432353438)) (node (lf 124611) (lf 6626917657633840) (lf 124611) (lf 124611))) (node (node (lf 27560059533) (lf 26213940254) (lf 27560059533) (lf 27560059533)) (node (lf 8468585999) (lf 12390743697438) (lf 8468585999) (lf 8468585999)) (node (lf 104011) (lf 7328538151626760) (lf 104011) (lf 104011)) (lf 62233261)) (node (node (lf 7400970914441363) (lf 6555857423192080) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15450533427) (lf 15415742873640) (lf 15450533427) (lf 15450533427)) (node (lf 25469457) (lf 7330462833860620) (lf 25469457) (lf 25469457)) (lf 33355323)) (node (node (lf 5119330265992800268) (lf 11840182573080) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 16525325875) (lf 12806013350964) (lf 16525325875) (lf 16525325875)) (node (lf 56994457) (lf 16377557605414) (lf 56994457) (lf 56994457)) (lf 217375))) (node (node (node (lf 43848327) (lf 197987) (lf 43848327) (lf 43848327)) (node (lf 5372024291182269986) (lf 24459111452) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 35395) (lf 14595404113992) (lf 35395) (lf 35395)) (node (lf 117445) (lf 8175856285416508) (lf 117445) (lf 117445))) (node (node (lf 27824824975) (lf 15419383005238) (lf 27824824975) (lf 27824824975)) (node (lf 23802498703) (lf 14040012724254) (lf 23802498703) (lf 23802498703)) (node (lf 5984586550283113484) (lf 8174887233413128) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 56941)) (node (node (lf 14588969297028) (lf 7893825645210640) (lf 14588969297028) (lf 14588969297028)) (node (lf 10844766129644564) (lf 13217258045484) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 109267) (lf 13078212672526) (lf 109267) (lf 109267)) (lf 32811104444)) (node (node (lf 25946308249) (lf 7049676660438040) (lf 25946308249) (lf 25946308249)) (node (lf 8740166173) (lf 7895892061366324) (lf 8740166173) (lf 8740166173)) (node (lf 113355) (lf 16791216646192) (lf 113355) (lf 113355)) (lf 219445))) (node (node (node (lf 20573393541) (lf 215971) (lf 20573393541) (lf 20573393541)) (node (lf 8199099917) (lf 26875039772) (lf 8199099917) (lf 8199099917)) (node (lf 8036632797480068) (lf 15421648453716) (lf 8036632797480068) (lf 8036632797480068)) (lf 119401)) (node (node (lf 10876100105) (lf 26222853184) (lf 10876100105) (lf 10876100105)) (node (lf 90673) (lf 6556685278144552) (lf 90673) (lf 90673)) (node (lf 10622897679) (lf 8389841758244872) (lf 10622897679) (lf 10622897679)) (lf 30729779)) (node (node (lf 41758343) (lf 14175571057680) (lf 41758343) (lf 41758343)) (node (lf 93751) (lf 12392892753966) (lf 93751) (lf 93751)) (node (lf 45639) (lf 12940775290900) (lf 45639) (lf 45639)) (lf 203659)) (node (node (lf 47536809) (lf 14588963235864) (lf 47536809) (lf 47536809)) (node (lf 8740697655) (lf 13768356040758) (lf 8740697655) (lf 8740697655)) (node (lf 24418845) (lf 16386415975528) (lf 24418845) (lf 24418845)) (lf 213313)))) (node (node (node (node (lf 71303) (lf 210255) (lf 71303) (lf 71303)) (node (lf 15829951401606) (lf 12530044393500) (lf 15829951401606) (lf 15829951401606)) (node (lf 25954186927) (lf 14043769247802) (lf 25954186927) (lf 25954186927)) (node (lf 15491736379552) (lf 6908254392180778) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 44906123) (lf 20432569880) (lf 44906123) (lf 44906123)) (node (lf 49633933) (lf 7259546749259806) (lf 49633933) (lf 49633933)) (node (lf 5912387943877872648) (lf 6624300948789256) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 62772907)) (node (node (lf 28097987217) (lf 7891764060893200) (lf 28097987217) (lf 28097987217)) (node (lf 25950509737) (lf 7472853348814888) (lf 25950509737) (lf 25950509737)) (node (lf 21274185) (lf 6626088192068620) (lf 21274185) (lf 21274185)) (lf 16868812368052)) (node (node (lf 41760403) (lf 10878111464472) (lf 41760403) (lf 41760403)) (node (lf 50686633) (lf 14591916025902) (lf 50686633) (lf 50686633)) (node (lf 111193) (lf 6697969839011860) (lf 111193) (lf 111193)) (lf 217369))) (node (node (node (lf 51712645) (lf 221527) (lf 51712645) (lf 51712645)) (node (lf 46486153) (lf 13218315528220) (lf 46486153) (lf 46486153)) (node (lf 17071665) (lf 14594330372160) (lf 17071665) (lf 17071665)) (node (lf 27576901) (lf 8175717235849264) (lf 27576901) (lf 27576901))) (node (node (lf 14041895736452) (lf 14041878648867) (lf 14041895736452) (lf 14041895736452)) (node (lf 14910510631) (lf 12528182651934) (lf 14910510631) (lf 14910510631)) (node (lf 61710027) (lf 12940772145160) (lf 61710027) (lf 61710027)) (lf 33349199)) (node (node (lf 11416121877) (lf 11564232495120) (lf 11416121877) (lf 11416121877)) (node (lf 32662973107) (lf 7049267027929132) (lf 32662973107) (lf 32662973107)) (node (lf 30253883081) (lf 6697968765270028) (lf 30253883081) (lf 30253883081)) (lf 65922747)) (node (node (lf 10069198377858070) (lf 6415945641256984) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25416259227) (lf 13218331787316) (lf 25416259227) (lf 25416259227)) (node (lf 15422343712920) (lf 13079559568426) (lf 15422343712920) (lf 15422343712920)) (lf 200999))) (node (node (node (lf 52240007) (lf 205711) (lf 52240007) (lf 52240007)) (node (lf 25144153739) (lf 14043757704220) (lf 25144153739) (lf 25144153739)) (node (lf 100933) (lf 7895482965728332) (lf 100933) (lf 100933)) (node (lf 29150759) (lf 8177093236006972) (lf 29150759) (lf 29150759))) (node (node (lf 27829026447) (lf 15419384053818) (lf 27829026447) (lf 27829026447)) (node (lf 23533014671) (lf 14589768542238) (lf 23533014671) (lf 23533014671)) (node (lf 28105348749) (lf 6909074462504968) (lf 28105348749) (lf 28105348749)) (lf 56913)) (node (node (lf 77335) (lf 12801181512720) (lf 77335) (lf 77335)) (node (lf 64318131) (lf 7262022529488940) (lf 64318131) (lf 64318131)) (node (lf 109141) (lf 6626775655276558) (lf 109141) (lf 109141)) (lf 65145)) (node (node (lf 30249665183) (lf 12802255254552) (lf 30249665183) (lf 30249665183)) (node (lf 11122461266434076) (lf 15417355059252) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 114331) (lf 15968193531964) (lf 114331) (lf 114331)) (lf 214327))) (node (node (node (lf 5921439234722948) (lf 199555) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14645748269) (lf 27411912732) (lf 14645748269) (lf 14645748269)) (node (lf 19172871) (lf 9639002118152) (lf 19172871) (lf 19172871)) (lf 16267907625)) (node (node (lf 10884489741) (lf 15420594372684) (lf 10884489741) (lf 10884489741)) (node (lf 12869161) (lf 7893691427481640) (lf 12869161) (lf 12869161)) (node (lf 6020685853485730830) (lf 5991532539160588) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 65922739)) (node (node (lf 19244814706696) (lf 15412521648144) (lf 19244814706696) (lf 19244814706696)) (node (lf 10915272581729302) (lf 7894104549651502) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 60999) (lf 16239310198804) (lf 60999) (lf 60999)) (lf 220075)) (node (node (lf 24204365956) (lf 12528165338140) (lf 24204365956) (lf 24204365956)) (node (lf 8740695599) (lf 14180671331382) (lf 8740695599) (lf 8740695599)) (node (lf 58043085) (lf 6626366559638566) (lf 58043085) (lf 58043085)) (lf 222127)))) (node (node (node (node (lf 99979) (lf 221519) (lf 99979) (lf 99979)) (node (lf 14103629321) (lf 14591636559900) (lf 14103629321) (lf 14103629321)) (node (lf 25954180767) (lf 7895892866672698) (lf 25954180767) (lf 25954180767)) (node (lf 120549) (lf 6909079025907754) (lf 120549) (lf 120549))) (node (node (lf 3896777221) (lf 27700010012) (lf 3896777221) (lf 3896777221)) (node (lf 89647) (lf 11840989452318) (lf 89647) (lf 89647)) (node (lf 28104297097) (lf 8383519566338056) (lf 28104297097) (lf 28104297097)) (lf 121453)) (node (node (lf 7330465535302792) (lf 15412515321872) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 13217941772456) (lf 7895340694935592) (lf 13217941772456) (lf 13217941772456)) (node (lf 21274129) (lf 6626363069977612) (lf 21274129) (lf 21274129)) (lf 64874167)) (node (node (lf 49100427) (lf 7189177199251480) (lf 49100427) (lf 49100427)) (node (lf 25817606296) (lf 7049405540625460) (lf 25817606296) (lf 25817606296)) (node (lf 23374361) (lf 8598063384919060) (lf 23374361) (lf 23374361)) (lf 212253))) (node (node (node (lf 76421) (lf 218459) (lf 76421) (lf 76421)) (node (lf 61166217) (lf 15417347172380) (lf 61166217) (lf 61166217)) (node (lf 25954187953) (lf 25802895424) (lf 25954187953) (lf 25954187953)) (node (lf 64344805) (lf 8176266991667248) (lf 64344805) (lf 64344805))) (node (node (lf 4165213703) (lf 15419380908078) (lf 4165213703) (lf 4165213703)) (node (lf 8468057615) (lf 12803062133790) (lf 8468057615) (lf 8468057615)) (node (lf 14649955909) (lf 16376746007560) (lf 14649955909) (lf 14649955909)) (lf 17074789935)) (node (node (lf 4974933052512019460) (lf 7893275889392656) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 16654588274322) (lf 7049404466883628) (lf 16654588274322) (lf 16654588274322)) (node (lf 28105347729) (lf 8316449893414924) (lf 28105347729) (lf 28105347729)) (lf 64346813)) (node (node (lf 21650814607) (lf 7260370577680408) (lf 21650814607) (lf 21650814607)) (node (lf 8809175004828826) (lf 13768087605300) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 47643) (lf 16378094476330) (lf 47643) (lf 47643)) (lf 199979))) (node (node (node (lf 9802355205) (lf 199029) (lf 9802355205) (lf 9802355205)) (node (lf 16105367754923) (lf 24995984412) (lf 16105367754923) (lf 16105367754923)) (node (lf 5840189336398889988) (lf 14595942557772) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61198023) (lf 8389848737566780) (lf 61198023) (lf 61198023))) (node (node (lf 7259959083474570) (lf 14182435036224) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32128196263) (lf 7189454224644136) (lf 32128196263) (lf 32128196263)) (node (lf 31864494733) (lf 7331424369671176) (lf 31864494733) (lf 31864494733)) (lf 55889)) (node (node (lf 14433815) (lf 13213498376208) (lf 14433815) (lf 14433815)) (node (lf 96949) (lf 14179330726956) (lf 96949) (lf 96949)) (node (lf 6128983214411523092) (lf 8175712672446478) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65089)) (node (node (lf 30249665169) (lf 7472851201331224) (lf 30249665169) (lf 30249665169)) (node (lf 25416264365) (lf 7260786921075766) (lf 25416264365) (lf 25416264365)) (node (lf 128667) (lf 13494560786494) (lf 128667) (lf 128667)) (lf 210235))) (node (node (node (lf 7048439728771718) (lf 211867) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 46488235) (lf 15421642156060) (lf 46488235) (lf 46488235)) (node (lf 60661447) (lf 15961199519240) (lf 60661447) (lf 60661447)) (lf 31333140648)) (node (node (lf 9575653213215752) (lf 15420862808142) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 12868137) (lf 12529524829224) (lf 12868137) (lf 12868137)) (node (lf 32132931215) (lf 8313701114325004) (lf 32132931215) (lf 32132931215)) (lf 15733664309)) (node (node (lf 19253271211016) (lf 11840162641944) (lf 19253271211016) (lf 19253271211016)) (node (lf 64843443) (lf 13217524908078) (lf 64843443) (lf 64843443)) (node (lf 111315) (lf 6626089265810452) (lf 111315) (lf 111315)) (lf 203021)) (node (node (lf 30648916100) (lf 14589757504540) (lf 30648916100) (lf 30648916100)) (node (lf 17062723103) (lf 14592989767734) (lf 17062723103) (lf 17062723103)) (node (lf 48719) (lf 8174891259944998) (lf 48719) (lf 48719)) (lf 204101)))) (node (node (node (node (lf 3412485) (lf 217429) (lf 3412485) (lf 3412485)) (node (lf 86695) (lf 12805191785500) (lf 86695) (lf 86695)) (node (lf 25683648159) (lf 15418160365626) (lf 25683648159) (lf 25683648159)) (node (lf 124647) (lf 8386822664648746) (lf 124647) (lf 124647))) (node (node (lf 10346576397) (lf 51182620) (lf 10346576397) (lf 10346576397)) (node (lf 14911036971) (lf 7049265148880926) (lf 14911036971) (lf 14911036971)) (node (lf 8177095005538440) (lf 8383657005292552) (lf 8177095005538440) (lf 8177095005538440)) (lf 62248653)) (node (node (lf 13380115) (lf 6344063994313744) (lf 13380115) (lf 13380115)) (node (lf 91699) (lf 14178793856040) (lf 91699) (lf 91699)) (node (lf 13040392721) (lf 6274931663331340) (lf 13040392721) (lf 13040392721)) (lf 31780457)) (node (node (lf 9996488740972556) (lf 11565306236952) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 95803) (lf 12531135441972) (lf 95803) (lf 95803)) (node (lf 23368217) (lf 8389843368857620) (lf 23368217) (lf 23368217)) (lf 220445))) (node (node (node (lf 18616839) (lf 213345) (lf 18616839) (lf 18616839)) (node (lf 61166217) (lf 13768341875740) (lf 61166217) (lf 61166217)) (node (lf 50690737) (lf 14045649868872) (lf 50690737) (lf 50690737)) (node (lf 62245573) (lf 8390122004863024) (lf 62245573) (lf 62245573))) (node (node (lf 10615537167) (lf 24190674979) (lf 10615537167) (lf 10615537167)) (node (lf 23802500775) (lf 13765134815262) (lf 23802500775) (lf 23802500775)) (node (lf 14649952781) (lf 7330049980126216) (lf 14649952781) (lf 14649952781)) (lf 32139496622)) (node (node (lf 28628560517) (lf 7893688206256144) (lf 28628560517) (lf 28628560517)) (node (lf 15719492147) (lf 12804939609132) (lf 15719492147) (lf 15719492147)) (node (lf 15421268400272) (lf 11015017736206) (lf 15421268400272) (lf 15421268400272)) (lf 33618516156)) (node (node (lf 7824008820896910) (lf 6556820569615384) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8740173341) (lf 14042965514292) (lf 8740173341) (lf 8740173341)) (node (lf 38427) (lf 13492681738288) (lf 38427) (lf 38427)) (lf 202035))) (node (node (node (lf 9808654857) (lf 203659) (lf 9808654857) (lf 9808654857)) (node (lf 88621) (lf 15418957791260) (lf 88621) (lf 88621)) (node (lf 8036632798268098) (lf 14596209420366) (lf 8036632798268098) (lf 8036632798268098)) (lf 62770855)) (node (node (lf 2285640201) (lf 25801295424) (lf 2285640201) (lf 2285640201)) (node (lf 8386960926004390) (lf 7048854174194728) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 8318658068976780) (lf 8177086256685064) (lf 8318658068976780) (lf 8318658068976780)) (lf 41521)) (node (node (lf 40185479) (lf 13763255767056) (lf 40185479) (lf 40185479)) (node (lf 64318101) (lf 15416281317420) (lf 64318101) (lf 64318101)) (node (lf 8600134121530516) (lf 8389842563551246) (lf 8600134121530516) (lf 8600134121530516)) (lf 31769153)) (node (node (lf 15418974875792) (lf 14039207417880) (lf 15418974875792) (lf 15418974875792)) (node (lf 50690733) (lf 7050093003833398) (lf 50690733) (lf 50690733)) (node (lf 25475661) (lf 15969267273796) (lf 25475661) (lf 25475661)) (lf 220475))) (node (node (node (lf 19667467) (lf 219519) (lf 19667467) (lf 19667467)) (node (lf 45438605) (lf 30097850396) (lf 45438605) (lf 45438605)) (node (lf 9816541705) (lf 31180509267) (lf 9816541705) (lf 9816541705)) (lf 29153899)) (node (node (lf 28089589389) (lf 28505337940) (lf 28089589389) (lf 28089589389)) (node (lf 17064489) (lf 7190416297325608) (lf 17064489) (lf 17064489)) (node (lf 7825252091006094) (lf 12940773193740) (lf 7825252091006094) (lf 7825252091006094)) (lf 6705586425683814452)) (node (node (lf 42283669) (lf 13214557419544) (lf 42283669) (lf 42283669)) (node (lf 25683650215) (lf 7895341500241966) (lf 25683650215) (lf 25683650215)) (node (lf 111255) (lf 8315214016566292) (lf 111255) (lf 111255)) (lf 216337)) (node (node (lf 5299825683971458054) (lf 11979749609500) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8471207455) (lf 7050093540704314) (lf 8471207455) (lf 8471207455)) (node (lf 114383) (lf 7331290957248550) (lf 114383) (lf 114383)) (lf 214345))))) (node (node (node (node (node (lf 71301) (lf 215373) (lf 71301) (lf 71301)) (node (lf 12530342776454) (lf 22580056092) (lf 12530342776454) (lf 12530342776454)) (node (lf 17062194719) (lf 13768891338810) (lf 17062194719) (lf 17062194719)) (node (lf 15491736383696) (lf 8389845784776742) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 53287563) (lf 13426107645976) (lf 53287563) (lf 53287563)) (node (lf 46488205) (lf 6766965536346142) (lf 46488205) (lf 46488205)) (node (lf 14114132489) (lf 11013942417416) (lf 14114132489) (lf 14114132489)) (lf 62248619)) (node (node (lf 28093784717) (lf 5921439209238544) (lf 28093784717) (lf 28093784717)) (node (lf 23802501777) (lf 7050091124785192) (lf 23802501777) (lf 23802501777)) (node (lf 13040393805) (lf 16376747056140) (lf 13040393805) (lf 13040393805)) (lf 64342741)) (node (node (lf 8141339) (lf 20432566296) (lf 8141339) (lf 8141339)) (node (lf 50687657) (lf 14179599162414) (lf 50687657) (lf 50687657)) (node (lf 102039) (lf 8385995078131732) (lf 102039) (lf 102039)) (lf 211225))) (node (node (node (lf 37032581) (lf 214359) (lf 37032581) (lf 37032581)) (node (lf 44387977) (lf 23385365532) (lf 44387977) (lf 44387977)) (node (lf 98881) (lf 14044576127040) (lf 98881) (lf 98881)) (node (lf 16661580728514) (lf 6697973597108272) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 11839114384516) (lf 14182428744744) (lf 11839114384516) (lf 11839114384516)) (node (lf 14911036943) (lf 12390745270302) (lf 14911036943) (lf 14911036943)) (node (lf 20748875) (lf 8172963088050184) (lf 20748875) (lf 20748875)) (lf 16317982808236)) (node (node (lf 76309) (lf 7048438636105744) (lf 76309) (lf 76309)) (node (lf 5516420680164066322) (lf 15415744446504) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 28105874121) (lf 8174887770284044) (lf 28105874121) (lf 28105874121)) (lf 128755)) (node (node (lf 9998691925764108) (lf 11840184145944) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 5660817894048293914) (lf 12806014923828) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 59093705) (lf 12117486886954) (lf 59093705) (lf 59093705)) (lf 218399))) (node (node (node (lf 52236935) (lf 207203) (lf 52236935) (lf 52236935)) (node (lf 5372023466279846922) (lf 24460684316) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 101059) (lf 14595405686856) (lf 101059) (lf 101059)) (node (lf 118375) (lf 8316593774820412) (lf 118375) (lf 118375))) (node (node (lf 27829019279) (lf 26220228662) (lf 27829019279) (lf 27829019279)) (node (lf 32124526247) (lf 14177450105886) (lf 32124526247) (lf 32124526247)) (node (lf 5984586550283110412) (lf 6626912288924680) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 29153841)) (node (node (lf 14592728181394) (lf 12526303603728) (lf 14592728181394) (lf 14592728181394)) (node (lf 21181183846932) (lf 7472853885685804) (lf 21181183846932) (lf 21181183846932)) (node (lf 108227) (lf 16376747580430) (lf 108227) (lf 108227)) (lf 33353279)) (node (node (lf 30241275545) (lf 7190414149841944) (lf 30241275545) (lf 30241275545)) (node (lf 8201198109) (lf 14592719759412) (lf 8201198109) (lf 8201198109)) (node (lf 128733) (lf 12943194355762) (lf 128733) (lf 128733)) (lf 220469))) (node (node (node (lf 22722978441) (lf 217465) (lf 22722978441) (lf 22722978441)) (node (lf 14645746219) (lf 26876612636) (lf 14645746219) (lf 14645746219)) (node (lf 101959) (lf 15421650026580) (lf 101959) (lf 101959)) (lf 31773257)) (node (node (lf 10884489743) (lf 14183106911304) (lf 10884489743) (lf 10884489743)) (node (lf 6589012521) (lf 7049266491058216) (lf 6589012521) (lf 6589012521)) (node (lf 6020685853485732934) (lf 11014211902476) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 64875251)) (node (node (lf 48053911) (lf 14175572630544) (lf 48053911) (lf 48053911)) (node (lf 10915272581735462) (lf 7893829671742510) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 61017) (lf 13078214245396) (lf 61017) (lf 61017)) (lf 206083)) (node (node (lf 45437573) (lf 15413595389976) (lf 45437573) (lf 45437573)) (node (lf 8740697647) (lf 7895342573983798) (lf 8740697647) (lf 8740697647)) (node (lf 59095765) (lf 16386952846444) (lf 59095765) (lf 59095765)) (lf 215361)))) (node (node (node (node (lf 75399) (lf 213327) (lf 75399) (lf 75399)) (node (lf 86569) (lf 13766999693340) (lf 86569) (lf 86569)) (node (lf 25954186911) (lf 14043770820666) (lf 25954186911) (lf 25954186911)) (node (lf 15491735330976) (lf 8315629286219818) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 53302923) (lf 20432586264) (lf 53302923) (lf 53302923)) (node (lf 62225069) (lf 11566109970462) (lf 62225069) (lf 62225069)) (node (lf 5912387943877871624) (lf 7327988395808776) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 65918635)) (node (node (lf 6203464102779016) (lf 10464719286288) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 25950509713) (lf 7895065817026600) (lf 25950509713) (lf 25950509713)) (node (lf 10892382737) (lf 8174200575511564) (lf 10892382737) (lf 10892382737)) (lf 33354359)) (node (node (lf 41760395) (lf 6133646028722200) (lf 41760395) (lf 41760395)) (node (lf 50686617) (lf 15416548180014) (lf 50686617) (lf 50686617)) (node (lf 25473621) (lf 8175713477752852) (lf 25473621) (lf 25473621)) (lf 218393))) (node (node (node (lf 39131781) (lf 210267) (lf 39131781) (lf 39131781)) (node (lf 61170345) (lf 13768073439260) (lf 61170345) (lf 61170345)) (node (lf 17070641) (lf 14594331945024) (lf 17070641) (lf 17070641)) (node (lf 28625477) (lf 8316454725253168) (lf 28625477) (lf 28625477))) (node (node (lf 14041896524420) (lf 14041878660652) (lf 14041896524420) (lf 14041896524420)) (node (lf 8468059663) (lf 12528184224798) (lf 8468059663) (lf 8468059663)) (node (lf 8247326714725514) (lf 13078211099656) (lf 8247326714725514) (lf 8247326714725514)) (lf 33349167)) (node (node (lf 11422413333) (lf 7189451003418640) (lf 11422413333) (lf 11422413333)) (node (lf 32664022707) (lf 7190004517333036) (lf 32664022707) (lf 32664022707)) (node (lf 28105872017) (lf 6909074999375884) (lf 28105872017) (lf 28105872017)) (lf 65923821)) (node (node (lf 10069198377858062) (lf 6556683130660888) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 6697975103968410) (lf 7191379980619828) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 48733) (lf 13491876431914) (lf 48733) (lf 48733)) (lf 207143))) (node (node (node (lf 43855495) (lf 215409) (lf 43855495) (lf 43855495)) (node (lf 31590275755) (lf 14181197181980) (lf 31590275755) (lf 31590275755)) (node (lf 11428729413) (lf 14183624121420) (lf 11428729413) (lf 11428729413)) (node (lf 27037223) (lf 8317830725410876) (lf 27037223) (lf 27037223))) (node (node (lf 6132957785691270) (lf 26221277242) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32123999911) (lf 15414400696350) (lf 32123999911) (lf 32123999911)) (node (lf 31864494789) (lf 7331286930716680) (lf 31864494789) (lf 31864494789)) (lf 56881)) (node (node (lf 8139287) (lf 12801183085584) (lf 8139287) (lf 8139287)) (node (lf 47539861) (lf 14041890199596) (lf 47539861) (lf 47539861)) (node (lf 15725791765) (lf 6697144399978510) (lf 15725791765) (lf 15725791765)) (lf 33354337)) (node (node (lf 25946305169) (lf 12802256827416) (lf 25946305169) (lf 25946305169)) (node (lf 11122667827517468) (lf 24192282676) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 108187) (lf 16243071440956) (lf 108187) (lf 108187)) (lf 217399))) (node (node (node (lf 7047339141565572) (lf 201607) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14642600461) (lf 27413485596) (lf 14642600461) (lf 14642600461)) (node (lf 5876288089845695494) (lf 14519709476872) (lf 5876288089845695494) (lf 5876288089845695494)) (lf 31333388969)) (node (node (lf 10884489737) (lf 27431596108) (lf 10884489737) (lf 10884489737)) (node (lf 8737021457) (lf 12392085874728) (lf 8737021457) (lf 8737021457)) (node (lf 32132931275) (lf 6202638773266444) (lf 32132931275) (lf 32132931275)) (lf 8813030826419378)) (node (node (lf 9857674860046344) (lf 15412523221008) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50163379) (lf 12805208044590) (lf 50163379) (lf 50163379)) (node (lf 36375) (lf 16376749153300) (lf 36375) (lf 36375)) (lf 222127)) (node (node (lf 30648916136) (lf 13215362726940) (lf 30648916136) (lf 30648916136)) (node (lf 8740695583) (lf 14180672904246) (lf 8740695583) (lf 8740695583)) (node (lf 113365) (lf 8174478943081510) (lf 113365) (lf 113365)) (lf 198981)))) (node (node (node (node (lf 99987) (lf 211285) (lf 99987) (lf 99987)) (node (lf 14105727497) (lf 23116929052) (lf 14105727497) (lf 14105727497)) (node (lf 25684700847) (lf 14593525065786) (lf 25684700847) (lf 25684700847)) (node (lf 124645) (lf 7331291494119466) (lf 124645) (lf 124645))) (node (node (lf 6047408653) (lf 30115938332) (lf 6047408653) (lf 6047408653)) (node (lf 6589011495) (lf 11978428406814) (lf 6589011495) (lf 6589011495)) (node (lf 31329723081) (lf 11014210853896) (lf 31329723081) (lf 31329723081)) (lf 28628557)) (node (node (lf 7330465535301768) (lf 19358824464) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 12186746441872) (lf 14041353328680) (lf 12186746441872) (lf 12186746441872)) (node (lf 21273161) (lf 6907838048785420) (lf 21273161) (lf 21273161)) (lf 64868023)) (node (node (lf 12803069781130) (lf 7470652178059288) (lf 12803069781130) (lf 12803069781130)) (node (lf 24474898584) (lf 7190143030029364) (lf 24474898584) (lf 24474898584)) (node (lf 31769177) (lf 7331838297147412) (lf 31769177) (lf 31769177)) (lf 215325))) (node (node (node (lf 51718789) (lf 221531) (lf 51718789) (lf 51718789)) (node (lf 46486153) (lf 24190674972) (lf 46486153) (lf 46486153)) (node (lf 50691761) (lf 7262026287585352) (lf 50691761) (lf 50691761)) (node (lf 61196997) (lf 8317004481071152) (lf 61196997) (lf 61196997))) (node (node (lf 6316368399) (lf 26218131502) (lf 6316368399) (lf 6316368399)) (node (lf 14914706983) (lf 13215377424414) (lf 14914706983) (lf 14914706983)) (node (lf 10354461197) (lf 6626087655197704) (lf 10354461197) (lf 10354461197)) (lf 32139746991)) (node (node (lf 4974933053048890372) (lf 11976547785744) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 16655125145234) (lf 7190141956287532) (lf 16655125145234) (lf 16655125145234)) (node (lf 30253882001) (lf 8386818638116876) (lf 30253882001) (lf 30253882001)) (lf 64338621)) (node (node (lf 25677872783) (lf 7893689279997976) (lf 25677872783) (lf 25677872783)) (node (lf 8809037429298330) (lf 7473129837336628) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 42571) (lf 16790411339818) (lf 42571) (lf 42571)) (lf 203051))) (node (node (node (lf 5509489161) (lf 202101) (lf 5509489161) (lf 5509489161)) (node (lf 16103756617354) (lf 24997557276) (lf 16103756617354) (lf 16103756617354)) (node (lf 5840189336935760900) (lf 15420574711884) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61197991) (lf 8600954971672636) (lf 61197991) (lf 61197991))) (node (node (lf 7259959083474566) (lf 14594751899712) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 32123997839) (lf 11842330056744) (lf 32123997839) (lf 32123997839)) (node (lf 8318658068976836) (lf 8175849306094600) (lf 8318658068976836) (lf 8318658068976836)) (lf 55857)) (node (node (lf 14429703) (lf 13213499949072) (lf 14429703) (lf 14429703)) (node (lf 49638037) (lf 14591646017580) (lf 49638037) (lf 49638037)) (node (lf 6128982939130169364) (lf 8386818906552334) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 33342017)) (node (node (lf 13215790084240) (lf 13764327936024) (lf 13215790084240) (lf 13215790084240)) (node (lf 49641141) (lf 7894105623393334) (lf 49641141) (lf 49641141)) (node (lf 8811378329097370) (lf 15968461967422) (lf 8811378329097370) (lf 8811378329097370)) (lf 212283))) (node (node (node (lf 7048439728771716) (lf 213375) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 23801976461) (lf 28485658652) (lf 23801976461) (lf 23801976461)) (node (lf 54365831) (lf 14525079779342) (lf 54365831) (lf 54365831)) (lf 16042568028328)) (node (node (lf 9575653213214728) (lf 27700031566) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 8737020433) (lf 12529526402088) (lf 8737020433) (lf 8737020433)) (node (lf 27836386959) (lf 8595176093132812) (lf 27836386959) (lf 27836386959)) (lf 16271067733)) (node (node (lf 19253271209992) (lf 12389920552984) (lf 19253271209992) (lf 19253271209992)) (node (lf 50163367) (lf 13217526480942) (lf 50163367) (lf 50163367)) (node (lf 114393) (lf 8174201649253396) (lf 114393) (lf 114393)) (lf 211217)) (node (node (lf 7394316839) (lf 15414394371100) (lf 7394316839) (lf 7394316839)) (node (lf 8471211567) (lf 15417621921846) (lf 8471211567) (lf 8471211567)) (node (lf 65119) (lf 6626916315456550) (lf 65119) (lf 65119)) (lf 197959)))) (node (node (node (node (lf 18092549) (lf 218453) (lf 18092549) (lf 18092549)) (node (lf 44387977) (lf 13767268129820) (lf 44387977) (lf 44387977)) (node (lf 13219823971502) (lf 24997589050) (lf 13219823971502) (lf 13219823971502)) (node (lf 118467) (lf 8597928898754602) (lf 118467) (lf 118467))) (node (node (lf 4830535840238408708) (lf 12390725862942) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8468586023) (lf 7190002638284830) (lf 8468586023) (lf 8468586023)) (node (lf 8177644761352328) (lf 11015016163336) (lf 8177644761352328) (lf 8177644761352328)) (lf 62248621)) (node (node (lf 40708755) (lf 10877036149776) (lf 40708755) (lf 40708755)) (node (lf 7933291059) (lf 7895890450753576) (lf 7933291059) (lf 7933291059)) (node (lf 21273105) (lf 6626775386841100) (lf 21273105) (lf 21273105)) (lf 31779433)) (node (node (lf 9998687764228108) (lf 6415395885439000) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8471737907) (lf 12531137014836) (lf 8471737907) (lf 8471737907)) (node (lf 31765017) (lf 11704633152550) (lf 31765017) (lf 31765017)) (lf 210207))) (node (node (node (lf 10231303) (lf 215393) (lf 10231303) (lf 10231303)) (node (lf 87595) (lf 14043220831260) (lf 87595) (lf 87595)) (node (lf 50690721) (lf 7473269960645704) (lf 50690721) (lf 50690721)) (node (lf 121573) (lf 6697973865543730) (lf 121573) (lf 121573))) (node (node (lf 21378702987) (lf 24190682676) (lf 21378702987) (lf 21378702987)) (node (lf 25682075307) (lf 7262020650440734) (lf 25682075307) (lf 25682075307)) (node (lf 5984586550283113540) (lf 6626774849970184) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 32139484334)) (node (node (lf 28635902613) (lf 12388864649232) (lf 28635902613) (lf 28635902613)) (node (lf 15717393941) (lf 12804941181996) (lf 15717393941) (lf 15717393941)) (node (lf 15421268398224) (lf 11428945218574) (lf 15421268398224) (lf 15421268398224)) (lf 33618507964)) (node (node (lf 7824008820894862) (lf 7893826718952472) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8202775069) (lf 7895479744502836) (lf 8202775069) (lf 8202775069)) (node (lf 6237280849675981850) (lf 15966582919216) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 211253))) (node (node (node (lf 4758337232222555140) (lf 211321) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8200149547) (lf 25801293852) (lf 8200149547) (lf 8200149547)) (node (lf 7473132551373956) (lf 14596210993230) (lf 7473132551373956) (lf 7473132551373956)) (lf 64868007)) (node (node (lf 6581132813) (lf 26222850112) (lf 6581132813) (lf 6581132813)) (node (lf 8385998717799566) (lf 7471066642406440) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8318657665534092) (lf 8317823746088968) (lf 8318657665534092) (lf 8318657665534092)) (lf 12955422593949744)) (node (node (lf 48050839) (lf 14038132103184) (lf 48050839) (lf 48050839)) (node (lf 49638037) (lf 23118540844) (lf 49638037) (lf 49638037)) (node (lf 8599858840176788) (lf 11703824700436) (lf 8599858840176788) (lf 8599858840176788)) (lf 49729)) (node (node (lf 20003) (lf 14176644799512) (lf 20003) (lf 20003)) (node (lf 49638061) (lf 13218598649910) (lf 49638061) (lf 49638061)) (node (lf 25475613) (lf 16244145182788) (lf 25475613) (lf 25475613)) (lf 198973))) (node (node (node (lf 11279883) (lf 221567) (lf 11279883) (lf 11279883)) (node (lf 62216875) (lf 33091612) (lf 62216875) (lf 62216875)) (node (lf 10890808841) (lf 31985818707) (lf 10890808841) (lf 10890808841)) (lf 28628523)) (node (node (lf 21647138441) (lf 28505341012) (lf 21647138441) (lf 21647138441)) (node (lf 12866065) (lf 7260785042027560) (lf 12866065) (lf 12866065)) (node (lf 8389164252632206) (lf 13078212148236) (lf 8389164252632206) (lf 8389164252632206)) (lf 13096641922902068)) (node (node (lf 40184457) (lf 13764315330584) (lf 40184457) (lf 40184457)) (node (lf 8668436843023510) (lf 14042158635054) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108231) (lf 6626776460582932) (lf 108231) (lf 108231)) (lf 220433)) (node (node (lf 5299825684776764422) (lf 13766462820380) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17062196783) (lf 7261199774810170) (lf 17062196783) (lf 17062196783)) (node (lf 114335) (lf 8175715893671974) (lf 114335) (lf 114335)) (lf 216393))))) (node (node (node (node (node (lf 75397) (lf 216397) (lf 75397) (lf 75397)) (node (lf 15829952975015) (lf 22581628956) (lf 15829952975015) (lf 15829952975015)) (node (lf 17062190623) (lf 13768892911674) (lf 17062190623) (lf 17062190623)) (node (lf 7931769028452512) (lf 6274935689863210) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 44899979) (lf 14182424550424) (lf 44899979) (lf 44899979)) (node (lf 62218925) (lf 7048440515153950) (lf 62218925) (lf 62218925)) (node (lf 5912387943877872708) (lf 5850244757067784) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 65920747)) (node (node (lf 28097979021) (lf 6343651677450256) (lf 28097979021) (lf 28097979021)) (node (lf 25950510761) (lf 13216721174568) (lf 25950510761) (lf 25950510761)) (node (lf 21274189) (lf 16789063919628) (lf 21274189) (lf 21274189)) (lf 64342709)) (node (node (lf 15481371) (lf 20434139160) (lf 15481371) (lf 15481371)) (node (lf 50687641) (lf 7895891256059950) (lf 50687641) (lf 50687641)) (node (lf 126615) (lf 8597101312237588) (lf 126615) (lf 126615)) (lf 213273))) (node (node (node (lf 39129733) (lf 217431) (lf 39129733) (lf 39129733)) (node (lf 61166247) (lf 23386938396) (lf 61166247) (lf 61166247)) (node (lf 8740698673) (lf 14182013508672) (lf 8740698673) (lf 8740698673)) (node (lf 117349) (lf 6909079831214128) (lf 117349) (lf 117349))) (node (node (lf 14038137640068) (lf 15419379335208) (lf 14038137640068) (lf 14038137640068)) (node (lf 8468059687) (lf 6556821374921758) (lf 8468059687) (lf 8468059687)) (node (lf 20223499) (lf 11703821554696) (lf 20223499) (lf 20223499)) (lf 122479)) (node (node (lf 11416119827) (lf 7470651104317456) (lf 11416119827) (lf 11416119827)) (node (lf 5516420955041973266) (lf 22581669928) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 30253883085) (lf 8315625259687948) (lf 30253883085) (lf 30253883085)) (lf 128747)) (node (node (lf 81439) (lf 11977621527576) (lf 81439) (lf 81439)) (node (lf 5660817894048289818) (lf 7894517671821364) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 59093657) (lf 12254925841450) (lf 59093657) (lf 59093657)) (lf 220447))) (node (node (node (lf 39657095) (lf 199021) (lf 39657095) (lf 39657095)) (node (lf 5372024290913567754) (lf 13219120837660) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 102083) (lf 15420037840968) (lf 102083) (lf 102083)) (node (lf 29151847) (lf 8386962519522364) (lf 29151847) (lf 29151847))) (node (node (lf 23529856651) (lf 13426116558906) (lf 23529856651) (lf 23529856651)) (node (lf 25682075279) (lf 7895889108576286) (lf 25682075279) (lf 25682075279)) (node (lf 28105348805) (lf 7330599735944200) (lf 28105348805) (lf 28105348805)) (lf 56937)) (node (node (lf 14592727393412) (lf 12526305176592) (lf 14592727393412) (lf 14592727393412)) (node (lf 92851) (lf 13767012290604) (lf 92851) (lf 92851)) (node (lf 124627) (lf 6626088460504078) (lf 124627) (lf 124627)) (lf 33349183)) (node (node (lf 25946308241) (lf 7471889128649752) (lf 25946308241) (lf 25946308241)) (node (lf 5694805928496355356) (lf 14592721332276) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 113307) (lf 13494292351036) (lf 113307) (lf 113307)) (lf 210231))) (node (node (node (lf 27017945737) (lf 219513) (lf 27017945737) (lf 27017945737)) (node (lf 14641550861) (lf 14595931543580) (lf 14641550861) (lf 14641550861)) (node (lf 20746823) (lf 28487250004) (lf 20746823) (lf 20746823)) (lf 31773225)) (node (node (lf 6581131785) (lf 26894725192) (lf 6581131785) (lf 6581131785)) (node (lf 8737021485) (lf 7190003980462120) (lf 8737021485) (lf 8737021485)) (node (lf 6020121941324106766) (lf 6624438924614668) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 65923827)) (node (node (lf 48049799) (lf 14587887921168) (lf 48049799) (lf 48049799)) (node (lf 10915272581735446) (lf 12530330135598) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 45591) (lf 14315164835860) (lf 45591) (lf 45591)) (lf 207763)) (node (node (lf 47536773) (lf 15413596962840) (lf 47536773) (lf 47536773)) (node (lf 8740697631) (lf 14043232376886) (lf 8740697631) (lf 8740697631)) (node (lf 59095757) (lf 16799269709932) (lf 59095757) (lf 59095757)) (lf 217409)))) (node (node (node (node (lf 99975) (lf 215375) (lf 99975) (lf 99975)) (node (lf 6587436553) (lf 14041878648860) (lf 6587436553) (lf 6587436553)) (node (lf 25954184879) (lf 14181208202298) (lf 25954184879) (lf 25954184879)) (node (lf 6381115388755739682) (lf 8597104265027626) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 72205) (lf 26212364312) (lf 72205) (lf 72205)) (node (lf 62216845) (lf 11566111543326) (lf 62216845) (lf 62216845)) (node (lf 31327621831) (lf 8172413332232200) (lf 31327621831) (lf 31327621831)) (lf 61707947)) (node (node (lf 7330463521249416) (lf 10464720859152) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 25950507665) (lf 13766475419688) (lf 25950507665) (lf 25950507665)) (node (lf 25469519) (lf 6204150601765900) (lf 25469519) (lf 25469519)) (lf 31780407)) (node (node (lf 49102491) (lf 6555858496933912) (lf 49102491) (lf 49102491)) (node (lf 47534745) (lf 15416549752878) (lf 47534745) (lf 47534745)) (node (lf 23374409) (lf 8386819711858708) (lf 23374409) (lf 23374409)) (lf 220441))) (node (node (node (lf 72325) (lf 212315) (lf 72325) (lf 72325)) (node (lf 86665) (lf 14042952394780) (lf 86665) (lf 86665)) (node (lf 21998972991536) (lf 15418964099136) (lf 21998972991536) (lf 21998972991536)) (node (lf 30722629) (lf 8386823469955120) (lf 30722629) (lf 30722629))) (node (node (lf 73231) (lf 15419380383788) (lf 73231) (lf 73231)) (node (lf 14914706987) (lf 7471889933956126) (lf 14914706987) (lf 14914706987)) (node (lf 105037) (lf 15964429144072) (lf 105037) (lf 105037)) (lf 29138479)) (node (node (lf 11416119813) (lf 11839108831248) (lf 11416119813) (lf 11416119813)) (node (lf 12806297577106) (lf 12392622745644) (lf 12806297577106) (lf 12806297577106)) (node (lf 30253883025) (lf 7331287467587596) (lf 30253883025) (lf 30253883025)) (lf 65919677)) (node (node (lf 10069198377856014) (lf 7049264343574552) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8809175004832938) (lf 7472854959427636) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 47691) (lf 15965777612842) (lf 47691) (lf 47691)) (lf 216361))) (node (node (node (lf 52252295) (lf 216433) (lf 52252295) (lf 52252295)) (node (lf 31590276779) (lf 14593515615260) (lf 31590276779) (lf 31590276779)) (node (lf 11427678725) (lf 7895895282591820) (lf 11427678725) (lf 11427678725)) (node (lf 62771943) (lf 8388199470112828) (lf 62771943) (lf 62771943))) (node (node (lf 7258857692533894) (lf 26221280314) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25681548943) (lf 15414402269214) (lf 25681548943) (lf 25681548943)) (node (lf 28105345677) (lf 8175711867140104) (lf 28105345677) (lf 28105345677)) (lf 55913)) (node (node (lf 14430743) (lf 7190825392963600) (lf 14430743) (lf 14430743)) (node (lf 64318131) (lf 14041891772460) (lf 64318131) (lf 64318131)) (node (lf 6128983214411523140) (lf 6697969033705486) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 33354305)) (node (node (lf 30241272465) (lf 13214572118040) (lf 30241272465) (lf 30241272465)) (node (lf 25953662637) (lf 7049680686969910) (lf 25953662637) (lf 25953662637)) (node (lf 128715) (lf 16380510395452) (lf 128715) (lf 128715)) (lf 219447))) (node (node (node (lf 7048438653193348) (lf 213919) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14645746189) (lf 27680349212) (lf 14645746189) (lf 14645746189)) (node (lf 54366919) (lf 14311926571016) (lf 54366919) (lf 54366919)) (lf 31332864681)) (node (node (lf 9575649051678728) (lf 27431599180) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 17064495) (lf 12392087447592) (lf 17064495) (lf 17064495)) (node (lf 28105873039) (lf 6624851241478156) (lf 28105873039) (lf 28105873039)) (lf 125557)) (node (node (lf 19253271211028) (lf 19360444432) (lf 19253271211028) (lf 19253271211028)) (node (lf 48064167) (lf 12805209617454) (lf 48064167) (lf 48064167)) (node (lf 60951) (lf 16789066016788) (lf 60951) (lf 60951)) (lf 198921)) (node (node (lf 30646816900) (lf 13765120637980) (lf 30646816900) (lf 30646816900)) (node (lf 17062723127) (lf 7895892329801782) (lf 17062723127) (lf 17062723127)) (node (lf 113357) (lf 6626778876502054) (lf 113357) (lf 113357)) (lf 200005)))) (node (node (node (node (lf 13351210519684) (lf 212309) (lf 13351210519684) (lf 13351210519684)) (node (lf 20354936361510) (lf 23118501916) (lf 20354936361510) (lf 20354936361510)) (node (lf 25684700831) (lf 14593526638650) (lf 25684700831) (lf 25684700831)) (node (lf 117443) (lf 8175716430542890) (lf 117443) (lf 117443))) (node (node (lf 10342375949) (lf 31491612) (lf 10342375949) (lf 10342375949)) (node (lf 8468586027) (lf 6415946446563358) (lf 8468586027) (lf 8468586027)) (node (lf 8177645701663940) (lf 6624438387743752) (lf 8177645701663940) (lf 8177645701663940)) (lf 28613165)) (node (node (lf 6040083) (lf 19360397328) (lf 6040083) (lf 6040083)) (node (lf 13217941770384) (lf 14041354901544) (lf 13217941770384) (lf 13217941770384)) (node (lf 10891858449) (lf 8315212942824460) (lf 10891858449) (lf 10891858449)) (lf 33215335606)) (node (node (lf 3899402765) (lf 7892864646271000) (lf 3899402765) (lf 3899402765)) (node (lf 25817600152) (lf 7260511774731316) (lf 25817600152) (lf 25817600152)) (node (lf 25473561) (lf 8176263233570836) (lf 25473561) (lf 25473561)) (lf 217373))) (node (node (node (lf 100997) (lf 207763) (lf 100997) (lf 100997)) (node (lf 61170345) (lf 24192247836) (lf 61170345) (lf 61170345)) (node (lf 50691745) (lf 7895344989902920) (lf 50691745) (lf 50691745)) (node (lf 119525) (lf 8319478382252080) (lf 119525) (lf 119525))) (node (node (lf 10611335695) (lf 14182431890484) (lf 10611335695) (lf 10611335695)) (node (lf 14910508559) (lf 13215378997278) (lf 14910508559) (lf 14910508559)) (node (lf 10891856397) (lf 7329775102217224) (lf 10891856397) (lf 10891856397)) (lf 32138698415)) (node (node (lf 4974933053049678340) (lf 11976549358608) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 92725) (lf 12530061700140) (lf 92725) (lf 92725)) (node (lf 30253879953) (lf 8597924872222732) (lf 30253879953) (lf 30253879953)) (lf 62241469)) (node (node (lf 7821947101064334) (lf 12389938391064) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 96829) (lf 7895342305548340) (lf 96829) (lf 96829)) (node (lf 42523) (lf 12942925920304) (lf 42523) (lf 42523)) (lf 220461))) (node (node (node (lf 9804456457) (lf 205173) (lf 9804456457) (lf 9804456457)) (node (lf 16105367230090) (lf 13769684058140) (lf 16105367230090) (lf 16105367230090)) (node (lf 28642218693) (lf 15420576284748) (lf 28642218693) (lf 28642218693)) (node (lf 64872167) (lf 8390123615475772) (lf 64872167) (lf 64872167))) (node (node (lf 7259959083209862) (lf 15419385626688) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32128196239) (lf 11842331629608) (lf 32128196239) (lf 32128196239)) (node (lf 7754883078391948) (lf 7331836686534664) (lf 7754883078391948) (lf 7754883078391948)) (lf 53841)) (node (node (lf 40185491) (lf 7472850127589392) (lf 40185491) (lf 40185491)) (node (lf 92821) (lf 14591647590444) (lf 92821) (lf 92821)) (node (lf 8600134121530564) (lf 8387368662370318) (lf 8600134121530564) (lf 8600134121530564)) (lf 62049)) (node (node (lf 15414813339792) (lf 13764329508888) (lf 15414813339792) (lf 15414813339792)) (node (lf 49641133) (lf 12806281786422) (lf 49641133) (lf 49641133)) (node (lf 113245) (lf 16243339876414) (lf 113245) (lf 113245)) (lf 215355))) (node (node (node (lf 3938827) (lf 215423) (lf 3938827) (lf 3938827)) (node (lf 31856089771) (lf 28487231516) (lf 31856089771) (lf 31856089771)) (node (lf 102985) (lf 21513676308) (lf 102985) (lf 102985)) (lf 31333126312)) (node (node (lf 19499129481) (lf 27700034638) (lf 19499129481) (lf 19499129481)) (node (lf 12868113) (lf 6768203829113896) (lf 12868113) (lf 12868113)) (node (lf 32132404879) (lf 11703822603276) (lf 32132404879) (lf 32132404879)) (lf 16271059509)) (node (node (lf 40185493) (lf 12527360030744) (lf 40185493) (lf 40185493)) (node (lf 48058007) (lf 13767280726062) (lf 48058007) (lf 48058007)) (node (lf 111303) (lf 6204151675507732) (lf 111303) (lf 111303)) (lf 213265)) (node (node (lf 5299825684777029154) (lf 21237873692) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8471211551) (lf 15417623494710) (lf 8471211551) (lf 8471211551)) (node (lf 48671) (lf 6697972254930982) (lf 48671) (lf 48671)) (lf 211273)))) (node (node (node (node (lf 5511685) (lf 221525) (lf 5511685) (lf 5511685)) (node (lf 61166247) (lf 14042147085340) (lf 61166247) (lf 61166247)) (node (lf 13219823971486) (lf 13769696645184) (lf 13219823971486) (lf 13219823971486)) (node (lf 124651) (lf 8317003675764778) (lf 124651) (lf 124651))) (node (node (lf 23257750155) (lf 14182426123294) (lf 23257750155) (lf 23257750155)) (node (lf 6589009423) (lf 7260371382986782) (lf 6589009423) (lf 6589009423)) (node (lf 8177645701663880) (lf 6202638236395528) (lf 8177645701663880) (lf 8177645701663880)) (lf 62245581)) (node (node (lf 47000211) (lf 10877037722640) (lf 47000211) (lf 47000211)) (node (lf 7932765715) (lf 14591109146664) (lf 7932765715) (lf 7932765715)) (node (lf 25469513) (lf 6697144131543052) (lf 25469513) (lf 25469513)) (lf 13237654830239832)) (node (node (lf 9998691925767188) (lf 7048714587756568) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8471737899) (lf 6768205439726644) (lf 8471737899) (lf 8471737899)) (node (lf 59093717) (lf 12116950016038) (lf 59093717) (lf 59093717)) (lf 213279))) (node (node (node (lf 18632199) (lf 217441) (lf 18632199) (lf 18632199)) (node (lf 7931189803) (lf 14592978742300) (lf 7931189803) (lf 7931189803)) (node (lf 50684577) (lf 7895482428857416) (lf 50684577) (lf 50684577)) (node (lf 64342725) (lf 8175717504284722) (lf 64342725) (lf 64342725))) (node (node (lf 21378702983) (lf 26219704372) (lf 21378702983) (lf 21378702983)) (node (lf 23802500751) (lf 7895339352758302) (lf 23802500751) (lf 23802500751)) (node (lf 5984022775292528652) (lf 6697143594672136) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 32138435758)) (node (node (lf 28635900549) (lf 12388866222096) (lf 28635900549) (lf 28635900549)) (node (lf 15719492117) (lf 7190829151060012) (lf 15719492117) (lf 15719492117)) (node (lf 15421267873936) (lf 12116139991054) (lf 15421267873936) (lf 15421267873936)) (lf 33616410812)) (node (node (lf 7824008685366414) (lf 12527377345560) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8202770973) (lf 14180402895924) (lf 8202770973) (lf 8202770973)) (node (lf 114397) (lf 16241460828208) (lf 114397) (lf 114397)) (lf 212277))) (node (node (node (lf 20573393543) (lf 213369) (lf 20573393543) (lf 20573393543)) (node (lf 6588487181) (lf 25802866716) (lf 6588487181) (lf 6588487181)) (node (lf 8036082504795268) (lf 15420843147342) (lf 8036082504795268) (lf 8036082504795268)) (lf 60657319)) (node (node (lf 10876100109) (lf 25802866723) (lf 10876100109) (lf 10876100109)) (node (lf 8386960926004366) (lf 11979769011240) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 8318658068973708) (lf 8388192490790920) (lf 8318658068973708) (lf 8318658068973708)) (lf 124531)) (node (node (lf 41758355) (lf 14038133676048) (lf 41758355) (lf 41758355)) (node (lf 64322229) (lf 7893692232788014) (lf 64322229) (lf 64322229)) (node (lf 8600133718083732) (lf 12116141563924) (lf 8600133718083732) (lf 8600133718083732)) (lf 199555)) (node (node (lf 22051) (lf 7895888303269912) (lf 22051) (lf 22051)) (node (lf 13219555535020) (lf 13218600222774) (lf 13219555535020) (lf 13219555535020)) (node (lf 24422989) (lf 16381584137284) (lf 24422989) (lf 24422989)) (lf 203069))) (node (node (node (lf 37558923) (lf 15419373043728) (lf 37558923) (lf 37558923)) (node (lf 31859235499) (lf 6133646834028574) (lf 31859235499) (lf 31859235499)) (node (lf 14112034313) (lf 14525086070822) (lf 14112034313) (lf 14112034313)) (lf 29152843)) (node (node (lf 23798817423) (lf 30115950688) (lf 23798817423) (lf 23798817423)) (node (lf 17064465) (lf 7894103744345128) (lf 17064465) (lf 17064465)) (node (lf 8389164117101710) (lf 13490529011724) (lf 8389164117101710) (lf 8389164117101710)) (lf 13096848483985460)) (node (node (lf 56967833) (lf 14039194286104) (lf 56967833) (lf 56967833)) (node (lf 50687669) (lf 14042160207918) (lf 50687669) (lf 50687669)) (node (lf 108183) (lf 7330463907602452) (lf 108183) (lf 108183)) (lf 198933)) (node (node (lf 24607806119) (lf 14041341775900) (lf 24607806119) (lf 24607806119)) (node (lf 17062196767) (lf 13219135520826) (lf 17062196767) (lf 17062196767)) (node (lf 115297) (lf 8386822127777830) (lf 115297) (lf 115297)) (lf 221513))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x666475319b83ee1ce83e201999461a6867e666851a26f473b31e87391cfdd6666d469b0fb866e0f68c7a31343ef0fb841a33d84821cd866e00f998210d846265b99b6324869a32083e60038032017806e01983fa64699ae651998e2218c5619c999a1cf997674f84be26c473f33d84821cd866e32083e6017991a01b800a00f998212b8d0a66e84da1d4469b11899b60fb99c21e3998e1a6999a19f873d1e3c46266d83ee19e873f651866e01987911a6c3ee33d84821cd866e758866e0fb8cf612087361c287bd0fbccf6120803e660878e65d83ee663846266d869a666851a759469b1cd866e1cf99a61b686621978dd208f99c219f99450fbc78e65d84b633d848218e87426668516146991a66e80f233e9976106803e10d846265b9d3e66d8c920fb869a1224d334358f5133dc3ba65b84360ef997619b89be1bdcc7a13e83d9120c66e00f9982121848212d83da0f58c7a01799ba1369919120c66e121803e66089be31e83da0f8851a14784fa0038066666991a65d994619f86720cc99c26638dd219986f60f48f623af8fba120473b66e803e1ce9981323c06e32183e1313d9ba19b803e66083da1cecc6e1ce49bf00f99ba36a998126cdd6e25d8e6666e475366b991a66e813a25d87511e4c03e45699810f4c4b600f83d266046f765d998274f852e1bd99a51e3c4fa66e803e66084621cecda266d448711899b600f8db2660448321687910f4c3d2121991a33e851e66e43d303c84be120403f00f83d11a6cf564368f65123c33203c84c61e384821238fb919ac88a01b8c8622f457b222806e32188c115dcece3c1448f4358f6104ec9be2e189b100fc50e141850a13999ba666991a65d857615e99ae321803e11483e100fc57a66b8c8614399ba141999a142991a139997615d8cfa12d866e1ab994600f868e663403f00f833222280f20ef874208d848e3d88ebe3b88efe04e826a2578a96231457b142991a139997603c850e66e8cfa0ef850666684b6316897615e866a66387421238f623af908e34c466b01088861a6869e65199c20cc8a9a04e88aa3b990b63f8457b142991a010850e66e89763168886141999a139997615d80f233e83be12d84520f88c2a32099c234c908e4248ebe3b18f623f8848e22a87361d08a9a663925a651457703c8cfa0ef84b6003803201b83ce01999ae651888631689760cc813a3b88ee63af8ec63d88fe212388aa1cd87422a6998e67083fb37486690f4c45245599ae429800a00c805e019991a65183d20f6866e1a386b21a9998e670999a0f082363718a9a0cc826a3bf8ebe3dc864e1cd87421ce9976669857a12843d30199946017991a00c800e00288863098c2a3138c6e31e8c820f499b666e99c225d8a9a22a8fda3f88ebe3b18f5242190920fe997633e84ce34c43fb12a8526160857e15d99be64c996e33d8c8e01e83ba30783fa37186c6199998d429c45245599ae0f583de19b86ae1a386b21a98c26313994666399c266682362a683c23718dfa4298ebe3dc864e1cd87421ce9976669857a129515701b8c860f7475359687520f983da660846210d915666d5653347811a12b4753594994611483da0f58c26320800a67084ae19e867e6638752666565301995a711483d5496c23e19a515b75a83e5455d65265b8422569965a3248526455915a0038032017806e019991a49699ae6518c5675b9976168967d75bc0f275b8ebe3d48f620fb84821b1863a1cd865e6635d6f3b88fda04e826222a567f36499bd569c42256986a61c5999a216967d594d96e171965274f853e150993266f810e34584a975acc7a759cda266e5d6319786620038c2a0f9525b64685c664c821e06e9259757cbca2cf8c0d756ceea755d0e63ce5d533279cdd753cc7639c41ab2b88f424319049069c1a600581a9752cdd21a78e15751ce9661050cf49e936e02b9761432c07232483f13fed5aa334968d3b5c10e34284b133cccf25438cce55c4ed343290ce3b48ed63fe8f1a2458ada0b85d434288ff974fd96e660852a65d5d3b2fc8b4a29b8c0d33cccd2332951933bccf23088ced74dcbf22a18b3e2c45d332fc8a4e25489f5344cd0e35c49430c6802d24dc9422bb8935343cd123438ba974bd0de40b5d2b2f08aa2749c33a748d032747d0c63ca5d1b2ee833a3009d173c990de41d5d13252897d743c4526dd5d0b11499f1741cb4a2fc8a5673e8b863025d033278d75292cbf6237895229289f573fce5212487ae1d95cfb2378bf229589f573dcbf22988bce302552b3948e8135fc81654a4d7b35f8c3235e5cf30b990f73ce90e63c2475f3d2908243d474b0c3877a1d247571d5811612b475b1d78ba61d65cef187861273ac3de739c00a12a5ce30af83160df5cdf3198ce1736cd3634f8c49735c5fe28e812e0785cd32fb830a72e5ccf34e8d423125ccb0c78371731c63a1b35cc30a7825a0b85cbf45f8c4972ec7da0424ac32a08ac22d68aa5042c2a60d54103040810a2ea5cb708f8665) (ReplayFast.packedGroup 6 0x3f58f3578ecbc209582d643896590e0c2b20e080ce0c04fab3ca99ba0b54f1b3c68fa92adce461fc8ab5783c0b27835e373498e7d09ecb4609e5e332a08aa178bc12e0d0525b0948bc62cd925978ac29a0948bc2789cdee3c15e232f09e1f0958f05786c0b207a4fc73b18fc5781de065ae9e173ac9681784db0269283327155e0f77081e6782cff64318ef1781cea65a05e031db833d77fc8ce24556874058ee95a0d6863a59681769cbc67695dfb31e88593b9cbc23b95df7226890d77cc2620cf467719e86760cf506f3d08f961b54ecb000906e3b2427b384827977bc29a0b75deb02a82e5779d26204b969d042cbee2028109778cbee2008109777cec63bb5ddb7508f1540ed08240e4efb3f58ef9775d9ba3bc50a709482d5405d0e640542eb39487aa42942d70ba8ace0b55dd32019db9773cbd2761cbf20e29d8541fca222ee8be22529dc63ba8ef643990a2405907e2738ac63005dcb2a08b220988dee2f08aa522bca8622b5dc704b8a120785dc33358b3202c88ce2868915427d0a24274aaf2f78e7122cc8b22ab403f2a18bda384803d75ecb2675e427b2a18bda09e5dbf1749be176ec3ea1b55db7095833d747d0e20b74f132f1812e3c49d1e0ce5db32fe82ca0c7837d76bccca2455dab0c3877a094833d769c12e0ce5da30988bc237b8ee5767cbc2095829a3c15d9b2e28b8e1d84f732fe8f71765cbf2761508f2e38b7e42340c774b90bd02fc0c602f802d764cf92763d0de3ea5d8b2a0889a2a74f8f4398f8d761cb4e3045d83233904343990422b85023428902175fc0ae0b94973384897175ec2560b74ebf2fc8ebd56bce1e73155ab56a8e9656b4ab718e874909ec27a2ad59af1e899ad75dc0ae0b65d7331b83d975bcbfa2069cc975ac18a29249b32a189b13d3cfd63d35d672f38a6a3035d5f2e98e7974fcf421b38f974318f95670c2de66fd07a66ed0c63c459b72f499af3948e79669cae23c290e6410598f19d90e63e386cd425c29e1fb998d3ced0963ce598f2cb8be20c480ea0d559832189ac565dc022055596f1589c5d651ca862ad48af22b8aad64cca5225489ad638ca862ab58df0a68b260b7567f08f865d596c30e1dd833d496c2de456c33e438cec63c34e770c2829a39d835503ad0f60b740e7039800603a50af2f48e7942ac2563b9ca823b950a71948761425d0e641c50932fe8822423c2ca0dc50874208f320cf50330c6817a0db4f072c98a823c14fa33f58fa13f4d0823f44fe334284a93efd0e64384fbb06d83393ddc31e2fe9cca1d882be0b286653dcc82e0b29cc9101c4061be4f672fb87ce0c483553d8c91a3d4d02e3c9d0de3fc4f1f43190313c6d0de43a4f072a982de3c0d02e4378f0d3bfd02e4378f3d3b9caa63b8d0324318f2a0cf4edb05b81e53b3d0823d24ec74378f253afcbd23044e870c29cd239dc33e370cf3a4398f2136fc2b27324d032fc9d5d33ecb2e3004cf70c6837132fc0ba3d490d63b74cbb32f8cba2c44c4f3458d75027ccbe0274c3f4208f1926fcc62352448b342810614084ad056ccb635d4153054800a05640fb340856203e848926ccbca2ad48a704388a525ccbda39e496b1a588ab3748665229c57e12a484f31887511e6cc623528c32339479711084151b6c05a0a044872218a9a22943ef3188ce5027c09e10543d30c9832200b4033121803109bce521da426b30f8d7508bc84a1c9413b01986ba0f9403f2d08ab500cc03e660803212d813a0f783da017991a13486a6666413b00c803e6608c7a66e84da135991a66680f31a9848d00cc0f2666813a67083d20038032017991a01b99ae019822e65142334358f7108bca9a31783320fb803e66098e2637822e1e68796213873666982321208236663868e1b6865d08ccdbe371998e1a386da199422f2a68c5e2218fbe3b18f023f890aa09a826e22988aa37e822e08c8b3625c896a3708b7a41a88c70b9864f3b68f1d0f4c0f204e83d2216448337e826a15d90b10f4c8c665180f2666813a67083ee31e83de0f884fa1a39976120998e0ef8742371823619383d23dd90b63da48c71ab83e231e813a03c885b39d8b8a3a147930258b111e3c88a23147533278ce51cfcfe61a7d09642b40f31a9803e66080f231b8c7a1cf448f01785160f540f304e99c232399ae31788860f683e213c851614680320199976120991a66e99460ef80f233e89762a6848a22a8f624358fd904ecc82123813a66686be13c83d90f3c092104413b123873a13d8c8213e869e64699ba0fb806e0f3806666b813a65189760cc945d1cecc821ce448f320848e1cec6b20f6469f1ac83e1123c9be65d8c82146999a12387361d0998e1a783fa1a6c00e0f8448f1ac848d120d97600f998274f8532120809264c448f147991a146999a65d83be32083ee00f99820f880060199946120885a123448365d803e660852674f85361048cb666f43ef19b8cf612087360fb869a1ce83e2003875267089be0fe84fa146998e65d8742)) (q (ReplayFast.packedGroup 6 0xce815e5a99d327794fbb0a6830a2c982562f09f322a9902a40f9d563cd8fba0d44eff66e9d75354cdde7a64c9b2c79ec9191c30a2d29cf6302969a295812e7b396a1190c3563bf8aa5048dfe604841270178149048dfde5ac407f1fc8e460c38e222fa829e0958bc22a082de3c28f0e3e38fbe4108ec674b86ce1b58e920ce9e32190864601f8c9a35481260488c5e30760133188859803df12275600b31c8dd238542db66e82d9801cf8e3c260032248ba97ffc1760d448f323c8e3d7fec0b20795ff72ec8c017fccaee27c5fef50a9feb3a5942d7f9ceae3a896b97f8c80205a835d7f7ce965ad5fdb0a6825a0b78f063c28b6675581090bac31e0ba4cdf01783e5336ccda3378c497d6c16e7d689d17f5c16e0d45f430c49f417f4cd5679b5fcf02a8cf97f2d9466388e7209d88bf31d88bd7f1ce1e38f5fc37d490197efc89a09890817eec26240b5fb728e894a05b83523cf8f4640190222618d862745fb30c281097ebc30a0d55ecf05b9ecd7eaca9e7b189897e9cf2275590167d8df620d45fa37718d8a2615f9f75583597e6c0fe0525f973299cdd2dccb722615f93252905122ec06222e48c30188c7e2305f8f05b83597e2c8ce79b5f870df818f063819200b5f8306182257dfc9ba3a05f7b39487aa3a05f773ce8c017dcce423498e712a4c65a2a45f6f321878d7d9df662a95f6b78c9f6774b90763005f632b689cd78dde362615f5f1fb83127595f5b2dd83517d5cbd27cb5f533b183397d3c0ae0b55f4b3948e7d7d1c12e7c04f632268bbe3d89e31670d9c23005f431ff9e457cfc29e0b85f3b0a6816e0b69f3766e90b57ccde8e2a95f2f2d28c1126ecb9e26e5f2b01580d97c9c29a2ce894a05b83523d08f4641799ba40882de27489ce0928ad66518dde3638e3d7c8c9867c7d00e3cb5f1b0369f1700682817c4d0223d15f0f638899a2165f0b05781dd7c1c9aa01888c17c0cbc63b190060ce8b7625f465738986562a45eff2b89d422455efb00882817bdc04a26b50b73d0901e42d5ef32b68911343cd0e27b89597bbc8de27d5eeb0a782e57b9c8ce2735ee301588b90b0c2ce0b05edf0a6830a0d45edb3978ba97b5d0727b4dd560d45ecf0ce8dc20d45ecb2269e3225e9ec7403903540bcbbe226902e78c5ec32cf8ebd7afc90e3c989797aec8ce76b5eb741190ee3a45eb323d9e317abcc7e22f5eab25489f17a9cbd23055ea335789d57a7cb762734f533d489117a6cd262165cef2f1825673b4c1f3b28c1d7a5cb4a3025e9336089c97a3cf020b65e8b2f28b3e3025e8734584ad7a0c06e32183e579bc94a2725e0f2ee9d49774d0162725d2b638994609f88bd746c06a22f5cef2269e3240f864e75e5cc32f38c09439cd5627250df0a79d79436cbc2752907a435d9ba75e50cb01380562ac50c70b3808a2c442c30b0802d430c97a272901640050b72f99e6d42acd0635250a32869e0d39dcbee39d508b2f090a93b4cb363b450832a09d2941acbe274650671869ced418ce227744fd72c99cc135fc426432464b2068d7d0d6cbee0d643c30f086490fcc3ba0fc48a322188a12aaca822aa49cf2f989cd2a9ca822a94a9f2a08a9d0d8cbee0d843532fb83510d7cbee0d74e932fa8e91275cbe627549cb2f989c9274cbe62744f6f3f58f6d3edcfd63ed4f8b3f58f89415d0824154feb4208fe93ccd0823cc400342d80013f7d0da3f7500f428900d3bdd0a23bd4f5f4288f5d411d0c6411505f43190c13e0d0c63e0504f437904d401d0de4014f7f4378f7d414d0e64144fa74398fa5236d0d62364c1f4228c1d2ded06a2de505b4188b79415d0662de50534168b79413d05e2de4ae34138ae1412d0562b850474128ae13fad0522b84ec34118ae1236cfea23640033b080010fdc3ba0fd5d670a983572fb8355752cb2e300cbe230046e31a58dd209086e219948af2d08bd622b5cbb2fb9cb922ccbda22c4cf72fc9d650e0cb520e043bf2fe8cf503ec3be03e4ddb3209d4922dc88a22d48c322288c12a4ca8e37642472a48245305cbf23054c132fc8c11303cbf23034c0b2fc8c092afca862af4ab32a18ab12aeca862ae495b224895922ec88a22e48bf22288bd27dcbf627d4c1b2fc8c1927ecbf627e49f32fd89f127fcbf627f437b2fe83790dbcbfa0db5ccb2fe9cc90dccbfa0dc43772fe8375796cb4a7965db320b9db173dcb4a73d5ce32fe9ce179fc0e633b998579ec2ca20d837f2fe837d79dcbb23c15e732388b1179bc3522dd89cd79ac8de296893d33ec29e2cb8be20b999be33e5e6725489b5798c0a20b848b32a18e0a22c5e270969e2540ccbfa40c5e5f0a78f05796cbf22f38a623034f273c9900540bcf52243417f40b8ade4378f0e0b840c70318e3d05ec17a05f802d795d15a0b55e532549e4f2f38a4e26a5e4b0e28f7136fcbf20e28dbd791cbee0a68355790cbc2095965978fce4e3928c493fdca5226a4fd34318ff52a8ca82095965a7488aa13d2cf4a3f4885d3f1cfc62174f37) (ReplayFast.packedGroup 6 0x3778bd266b9f2e30582562c98bc20a7889e5d1917a45da0e25e68e461fc90ee3888e92325807e49e4c972978d565df489f2f48ebe2bd99ae095889e60e877a18e8c9633fd9826b24c9760e87c21fb95a20dc831683c489f3af8af62f499ae7cb82562f086ca32587c21fc837260283062e9889e39e8f2a7804c970a79f2e0958b262a082aa6028c9673b9815325df2e6028e220a78c162938fa2607489f3888bea0a78b262a099ba3c790467ac8fd50aace220aa46cb388829e83682a255882ab18e9d910a8c2562c9830a03a40f74f0930a4df80f6846930a4db93c20988bc23af8af62c593d275b8aa64c48efe40a40f74db937e4e5863a1de830e0988bc22a09116446903a3798df22f48ebe7cb8b164ea93d22fa8e222ad8e461fc8fb63eb8fb241590fa40f8f963cc8e9278c86ca1b383463258cfe22782a20aa80f6307503b4e5863a1de82622f086863e1903a2a98b163af4b5b1c8870a4888b5a8428aaa2f482622f08dee80f80c67cba121849ca5e3056123332a11f3a593ad846cdde845cbd266b611375b8af63af610b1c88b5a38dce964c34b5b38d8b5a83fce9653b4b5b1c2922238d8dee0968e962d660d70a7829a4f5605f7cb8bae3c14b5b2ce948a387829e2f49f2e5328cca23c8b5a03160273878e1a52258f362e8d5e5c54f7b20981820de4e3738d870a3a58bd27cb988a5f9829e3878cca3a5a0d638d92220948b3a839870a3058c122808af675ba05e60b877a809a0fe4b4861e29a8a5e62998ba233894a63c8f7a1a058f32f9901641089ca36698f1809ce3e8098685835ce36835a1073a59595835e1062ce92220949dee3c29d5638da0e61c5870a2f4a08a23b9f5e7ec982e33287a283599ad841ce362f49f2e5e7ce966224e3748882522ce870a772903e1938e3677b90de554ce965564e37488870a5e78bc237b82522f48c163048af638d8cca0314e3728088ee772903e3cd864e37b8b3a2b58e1e3868e36554928e7ee8a6a820579f48882521c28bd25e759a72ce9f315e7ddca40f8f8a37b9f2e3048af675ba0c63a5980e18e877a1a155532f082523ee82d676a80ae5e79d6e55458ef0a782527cc98ee66960ff02b993a38e84766b45d830a78be6760573b3f48e3a24354636b4847664e545f2d2945b29b8c19488e0fe2c88a821c887161c28bd23059f2e280973a51492ea5168e1e0a78cca841922202b9efe5188a4e517889a2468ffe1939ee97bfcbe62339efd841ca022a08a6a297945e518889a2f988ce2439d422b8573b2f4a0fe83987221c5870a841973a8268bc22f49f2e30587160a7825684290de3c18f0e8188e3a3b1830e6b4833a11b84766af81ce64e610b0958bc28428e96843ccca5d9610b2808b228429e3240d9d423a5976649f890e29788ce5e0610b3a5976649f889a29a9775031cb220318aa5835e0d66b4610766b8dde841973b3a59739841e09a787cbc20a79e1d840c30a79160ff1c5a09183eca6a30560f72ce80ae7ba60f31979ac156bc2a656b60ef3b38f9d83ae00e0d85fab2ef889a7ea60e71c887160a255af1fb95ad03ac2a603a9d657cec8ce7ce60238088685838d7624db8b2666e8f1e0b89e32433889a29a9771837caf630460db1fc880a55860d78048ce230d8e15834dc6269484c670760cf019a0cb32083e5831ce965f160ab3a598352cad7de37b973123fcb2a82a48f32a088f240a903e74b904219390be0b888fe38f60c35ea8e9a5ec60bf0a680ea79160bb01a878d089c18a08960b7388937d7cfcbbe252902e3679ec97adc8ce7ad4fa32fa8a02233904a2b8864e3e890227cf86ce02b863a4a58a6a3559e6e60560b33a593812aace964f148f32a08ac22aaa0b20b88f0a193904243488f182cc8f6241904242e8e3d7cec0ae7ce60af0a9829e4c460ab2c88b3a4ef4ca72ef8aa5247c92a2478b11328cca63288b11829ca2a3d860a34f08b2e631609f0a680e9826ce964dc60973a59549824ce965e3608f4018985822ce965f960872ef89867b18aa5820ce965f4607f3a597ed81ee06e81de05281ccea25e66013319a01181bd79681ace965e460673a5927d818d7463a59749817d7e618e982d815cc7a815605b3e8903d815c51e0f960533ab8e965e5604f3868e1e4a3604b0a782dd811c89a78c60433868e1e5f9603f3868e1e4e0603b3868e1e5fb60370a6955580cc5023f8602f205a02b1248765809cf8a434602340e8f85807c7f256b601b0a7a01718e87f23889d932ad9d921b35fef4db90de5cd5fdf672992a0739a7d7ccc2520b75ecf3b1834138cc29a38c9f41779cf3a7fd429302a82d50a2c29200382893bfdd567ec4e334358f41191c6465ab8e965aa49c743d9f5d191d68204883960e99fee2718e964d195222c982562f48bc20a6925e3ee8dde66b96761919f425a38efe3d049c72f48bc22a083960e9934a49895260958b263ee8bee0c2829a37796ba37b96621ec8e7a3908e3275e8f0a3c39d5641490423b1835223289c6))) (q (q (ReplayFast.packedGroup 6 0x3c38dde3b190062169daa349983266b8bde62a812e0ce8b7628e898522eccfe1c2a0e601f80f61c8889e51d88ba54c888218596b21e29ac554cc29e2cb9f326b199ba1e2907a2209e0e185861e291925d33fc70a839807e03d8722227947622e97ea5f88b1a33f877a1e297ae59b8e5218588820e3928a35497ce527cbde51fcd4639f4cff6b1887e0e39afa445928922ec7c221b881a0aa97ae1de8cfd0aac29e0aa98ce634983a2c992350aac29e38882aa60a8ac275e88ba33f547703d872201f93ca518cea24f44d532c68bc228d812e300906a41d8b764019d2e2618d522a953e70a792354f7cdee77282621de863a80852370948bba488dd1e76a517b2798a7545dca36670513b012814d446c94a27451172ee91160b581da0738c027458349445cbba3c399ba3b1907a0d281d678340f701f870a03d8eae81f40f71c8807e03d4ee73a593cd1b2ce964b640f723f80f60a79f323c39d2e7728e963ab98c903dce963ab93cd01fe0e61c887161c280f621f887a21b83961b2807e4458ee6554911a3a59315446cb3a0a79f323c39d2e772a1053b9c6ca3b9a0b22ce829a09482de3c39d2e772a0893b9c6ca44690e60c283a62128e964f1921e4e68b2237b8bc277282623b98bd2394903e1e28e7e3cd86460ce8d4604b93b5446d0e60a9830a0e9884a2ce9f3209480ea3c3880a2008ec674b9dca60b92d25c58bd266b8e5239f8c723858dd21d68492191878a04a8335445c07e1c287161c8a0e603d887e21e886e1b2839644592e24f993d64fc8b3a8358dee0968e1e2fa8f0623c8bbe4f79cf64f851172fb911651f92ee5228b2237b825a8358e1a3c188f22ef947673d9479445d0e6446911638d511b3778dee845949d445cb3a0a98e1e2fba0fe0969fda3c188f22ef94ca73d94d9439d5ae415e0ee7d7407f1c287161c8a0e603d887e21e886e1b2807e3bf504b12487593bfce9651b407f1c287161c8a0e603d887e21e886e1b2a09a1c287161c8a0e603d887e21e886e1b2839611d807e8244df30c8866511dc29e0a6952d01fc2562f0870a1c5872283980f621f887a21b86ca2ce83a60e582de3c18f0a3c38dde7558ec674b9e32221847644e952e48d8bd266b953201f954911dc70a1c5872283980f621f887a21b86ca0e9830a0d4833a11d92727ec927d11dc1b606e993e38e84766c046cb0e983961b2936e5e2946a7fb954649e88fa2f082563c28f0e0c29d563b183520ce816e06f812e06e977e5dc8a4e6bf46cb0e98396212889e2f486ca53a94864c294fa4fba0d62c98e2220282de7f69b1622ed98e3c246cb22e88fa37c8e523bf8bc275e8f0e3b19daa5eb86ca60e4eff5f898ce564982a20282a937cc8fa39e8e7e3778c723858dd22b097e263395922029b160aa878a60a86462d6c4fa1d64ac32f08f0523ec29e80d48bb4f0937e4c4921a2f0a0ae0c293d27ec880a3cf9b160aa8ec61e293960ce8646394812e39f8d464ec489f22794ea0969309227c25209893c103dc70a1c587222d680f622794ea51a94862a08b260a788ba3778bd266b8c167cb94a6531863a53e8bea38887f21b38f9e30f8fea3f588ce02b94de297922922ed4ea51a825a2c988ba48a8c9651794d65318bbe329902a40588fa7a98a02297902e40e94dd23ed45e53188ce3eb94dd22ec29e53a946a0968b262a088ba53180ae0b88f0e1939d2e2b08aa63298bae5358c1629394de233904a38894f922ed4ea51a825a817489f1c287161c88b5a03d889e37c88ba7d58b260958bc22a9903e1939e5e5f09f4e4a248bb1c287161c8a0e62d680f637c889e187945e3258b260958bc22a9902a40588ba5f097ce5fc88ca3eb97d5232ca2a25288ce43948bb5178c962c982562f08aa640f864e77b902a4059d2e2a0829e0b880a22328efe551958255c88fa2268a2a7ee88ba40eca2a2529e927b24eff2f0979a62498b228a8efe630894a2339eca2728d827ee4eff2979f81232d45e3258fbe3e98bea3888ec223288fa3bf830e2ad8e461fc97624148e922338946353977e29789f123ed57202888ee23388fa23d88bb5628a5e22e4eff0288c963bf88ee23388fa23d903a22ec22a22e9b2940eca5e844981d3bfcebe2bd8b4a75b980937cc89e1c287161c8a0e62d680f65e2825237c92ce1878efd3edc8620dc4faf2979ea53bfdade6af8bd27cb8db23669ad27549ad937cd78a0948bd27cb8efe621489f1c287161c8a0e62d680f6227978a0948df27968c9662192ce3bfc0ae518993a36c846a6af4df31c287161c8a0e62d680f622797e20a7978a09498a22f18df24b3812e67481521859abe3bf95926338fae80598293ebc81a3e8c79e2204eff0c2833a3c88f2a75599ba0d481c20b54df37a98a5e29b98b662188ce2cd98ce62d8be638898ed379c1820dd489f1c287161c8a0e62d6889e03d4c972f3a0f9227c2562f08dde2f48ebe7cb99ae2bd889e5fc97c25eb97360c3877a7958cfe02b87fa1ff928a5b38f7a555489f) (ReplayFast.packedGroup 6 0x1ac8e155ddceae52057375028eae5014ffb56a8cce3fe572f83097ad5cac2f2035572731e83dd5accb1a7d956770e18371562cb1a779553304b81e954bca4e30254a30e88ebd51dcd06514c4b635253eb32083d94d5cdee4d553e78048ce54f3c25635453bf01783d54dec0761ca536704287294d8dece3cf535f2f68e0a75398e14d5ddca0988f8b40f8f8a1a252735948d161d58ba948dcd16129520f11583d545dd79260c863a5fa50870a78f872cb92351a1c6864218f8544bc0220a351172c89da1433ccce0314feb37b80c53f5cc7a0f6434b2f181360d143370cd8b660d249ab80fa0b5042c716042a07626a4fb73ab97353e4c0662af4f07019806e2ac4dd7823907511dcb6a272410b01d87221c5870a2f28b3e37583960e99e8a11d936e5cd946a55188fa49e830a0429cf62958f065dc977e225816e2ac83520928ed5042d5464db97624338b360b98f0a755810a5e64f070c28a0273d8a565dc977e04b8bc6252897e05b9ed2400447737583961c5a0961c58f9201d8f0637587221c5870a8268e967a28a022f28b3e0928ab222583a60e5847681982a63ed9e8a2808b3e2f2976673d8a565dd9f265e04edf3d190223d08bee3b744774d5927211d9e8a2808b3e2f28fb65c99cf6295972a7c9972d3edcb3a33280ae0b99dda2464f0701d8dd67a283a60e587221c5870a3c19356514952e49c84763b3830a3c28f0e7558ec60d49da605b972a293972d3c1c3968258f063e4c30a3bf4f077a283a63c1920e2ce80ea202927d3c1c2a63878f0604282a63878f060d4816e51b93723b38f0e3b19da65dd8a4e5e04f073d099ba3b38f464088f3e3b18f422fb8a024ba9da64d89cf6293935e4d98b323b7c16e23390462da89cd3b5cf3e04b8bc67d44ecf2ce82dd375dec201d406b638806a6514d630c783ad01ac06a0a04cff2e28b8e1d94c3f67e807e6eb4be32e8837d2caca3a04b9a4526ac71681b496f14f9b45250cc32338406301680622ac417b02e81790b1d0222b8417b05e80f702e837a0dd82c6250407f017a05501dc07601f87221c580f623dd36e3ab9369236c38e2068881227cb9e26a42bf0c783750aacaf62c2893903dc71603d807e01da06d03dc07683987161c28b2e3ab97365e2829e2ec946a0959d7a3c399ba74b907a78c9ff62258a0236d8a322918a1e28f977249e977e5d88bde1878a4a2549abe07c89ad01dc2aa3ab80f653a82aa03da0e61c887161c2841a22794864c2829e33f94a642593ee375948652990964fb863a2ec8b1a2f8896e01d80ba1979b121fc94f902ec3160af837101dc63a0a7912e2a087c2209944a53e8e2239186ce3e48f9e3e59d2e30f8fea43b9e323f58e9201d803a23d80ba3588d662368edd25bd48652990964fb829e2ca9ac2535865e2f783160af8fb625b4dd72ec8b1a0e382de48a99ba41e8a463004cff1c8930a1c294860a78bb22c68f060b78dde66e99ae41e8bde3008a325354b2b2ec8b1a45d42ab03d807e0aa94f125bc6623758dd239e46771fb82a656b83123e78ece0d843bf20683750aac0f601f87224c180f601f87221c5870a0aa86765398dee0968e521e894824fa829e206831e3c187622eb83be66b4677539825a23f86760b78f0a3e3948253da01e52846770a794810aac07e1c2872203d82aa53943bf8028e7d0aad48237b88fe7f694f503dc07e1c887161c280f60c282aa23f83be25b82a619d82520b780ea3c3880a74b9dca63246770a993ce4ef8bc209886752b0ddca81695ad25bd37a5f78b2a0a682522b043bf3ab82ab03d830a1c8870a22782aa2ee83be4df97e20a68b2e48d82de79d97ae3c399ba37799ae3b19d2e41e8bde0ce9e32783896e5f343bf1c880f60d3a0ae0aa8bba227830a83983be33f8b2e03a82de1f08f0e54c8ec67804cff1c880f60d3a0ae0aa8bba2278cfd0efc72203d834e82b82aa2ee889e0ef8cff4f08b1a19d93d122ecb1a2ee8f3e7558ec674b90720ce9e3225b8c0119dc30a388880a7ec8f3e3d08ec674b8f962a986761b343bf01f80f60d387220eb887e82b82aa2ee889e0c28b2e0b78f0a3c399ba7558ec641e83520ce9e0e057811e280845e08742ab1c880f601f870a5fa93ca63182a220298d103dc07e83987221c280f6227947622e887a0ef97ea1e898320aa87f263443bf22e886221d887a51d872203d889e839870a2cb876e6af91161ed87a20ef928a4f992950efccfe0a5829e23e8f7a0ef966e5eb96ce128847e6ae4cff6af8b2e2ee92360b7956259d8f0e66e8ec641e834a783811e12f84da28082226ae9ad60608ed522ed4761c880f6227807e1c288ba566959223e8b2e48d9d7a2b0956266e8dde41e99ae7838bde28c958122ed4761c880f6227807e8398cfe0a788ba21f838e5628b2e7cc99ba41e9e0e5ac8db66be56b351d807e03d87222278cfe22e838e562829e2cb9f3266e907a783887e212878a191a0e628c8a4636d8da64ae8d466c1558b0a798c64b58bc275e8ac2)) (q (ReplayFast.packedGroup 6 0xb89dda77f62470168285890d0263d3835188eca16233817688e623f4389ded1d5cd0a1d5623b1fd8d5e83a5ea32339ea188dc29a73c835188ccb5e0d04d0329a8d0188bcbc604d834187ce1f20d6449712587697e3c3127e3622b04a83411e9c82a1e990492a7c89a2a79f89889c0620535f8b2819f89888c94a7c7897d887cafa2ea56133338cca58461e305182297e7df9e3f043ff0ff87317e9c16e2529fa60d05f2304b9f2278b4a9f8788a9d57cccce57c4a9f2c88bbe2a7621b252a1f579cce2a79c62173838e063125df728a9df5881ca3a04ca20687d62132d2a1ed256cd1e256620f2849d11176c5da07849b32cf89b1882cb4a2378a5624c62070788efa4046203394876673f849e35261ff3ba81e187ec24a42261e72cf806286a5e3f78fa1e587dca3a04c8d2e26161f375681e12dccbee252816e2848b720d48ad24138f3d87bca5630261eb3188ce13d6c94a8504cbf35f807232f4ecb3b28f5903ac29a03a9d6674fc67274f614f283817685361e739f8e7a3809ccd878d02240d5e6f4089059414c94a40590522b49e6d877c22a2798219876c05e85d4f8b30e8c4638b8f89875cc2e30e8ce183fcc3a2238c42224a0fd82ecc2282e61d35fb88025c761cf0208199484d32a02c92117dbc06e7db61cb2269bb5871c89a4e361c302b95f186fcc7e22d61bb1aba1b701983e1089ca5a08961b3019a18186bce2a3899ccd122c48a16c4cbb102840e0268cb986acb3e26c9eae422498b34284ad260c9822d78989869e1a61ff87ee5fb61a760d880a5ea55cb33395c91a4c7661da881208f869219961a359085fa4b4619f08f8761866c4ee33f619705a85e2078619331e83e1808e0221ff880a4a0618f02080d57d9d3c622693ad142cc821429f65862c29a7f54aeb2ba8ba9861cd0a129618331e83e585fc4961d9617b323893585dcc820f861733d099ba84c616f271a13185ac7f67d45f0b0289f09859c15e27f61631d686de16d615f27e89fe2378a7d856c16a0d6615711f874d854ccca3339249853cd5e446614b001800a0664b73252816e0d49f122734b632d88b71789cbbe7895d3738a88e674d5c6b54996a605b926164fce1e38697bd63bc4ae30983e53e2c88e2a28b1104fd93e33598ed00bc13e050802d329cf8a3295a536948a9a6765c3f71a84da12f9c3d71adc6a1339c15851cfd60f68c8239c5c637139c622a69af9845d99210a9c8583cc0ce845a0f1850ca822ef904d030c2b6030830184fc8320af5ccb20c9cc9837c3760de8b8e8375eef2969eed303cb4a2958c0d84ec2ca20d837984dca5e3038aee2bd89f62e8836d811cbbe8115e2f2f19e2d7ccc29e7cc61332ce9de9829cb1e8294f632c78f6140bcb1e40b612f2ce9fc561bca1e61b572b01397295accbb25ac60a323fa0a17f8c2a67f8602f1e7a02d7bacb3a7ba552f2f3952d59dc2b259d598f041998d483c0524834f7b0e38f790bac82e0ba5f6b2c68bb27da43870ac8385422cb3e42254a32d394a1833c6c283348b32d088b125cce521ea897184ac3a27b043870e19d6d343cbaa0448d0d430c94a43061230c78bfa3948bde2ea611b0c7836d845cc3a30b8ce5793c88a2249e4d842cb3e2f298e1034c88a2238c3a30b8b4a29b892e24c80d233960c3299a0c183fcd7627f60fb11583dd83cc88a2238b5224e60e728b8f39838cf360d160db33a80e2335a0d702d9949190cbc21905f8f1ff9f8d375cbb6282894a3759bc9830c88a22380ce2d48931824e0923ada0b73aa9205824d1ba3a691c5823c30e34560678198c4a80d8ea2481608b1de830e0cf5d177839d1676a558b5628355190c2620c28641819cc4a80d91fd817c1360cd605b0f986160f86057205888180dceae3a5920140ec8ce2f18b36226825678c902e40a901640e508b2f28ab1345cb2642245a30438d16168603332a93e580accaa0fb60234a687ee4a3601f3ab95a1802deb23a89ff73a59719419cc7a34290657fbc10680c4d7f0ee8d7d7f6c0860355fbb12b8c4200b572701797257eac1061285f8331b9f6701783dd7d4c3127915f4f30c8d492e4cb962e4a029764dd9216c5f2732d841552dd4b652e8e9a52f43c337182360f05ecf3f49dfd7b2ccb61035eb35c88eae5c7409302484097a4c0861045e770218409797ccaa1044b7f1ee8b922df86b239e5e031d78e91779c7fe5835da332d8411764ccb635c55b356c95c21ff94fd164c59235e5d533418d71753cbf635e5d1f0c28bba0ce5bcb2c69ff56ebccb60f348a734284ee2295b2b2498669168c5a212a4de72098de56c5cb4e0e78cf56c4cd5e28789d1379c38e3795adf0659db161aca3261a586f2838a1661b586b2878a3e61a5acb2a99d227694f3b2c79fa9300cac62b68c023ce83556b0c2ca208838e0de59fb3428c7a13e8d49586ccce3329619670dbca6e08da26f1598f13d805e0555983461911244a9e1e47c4c7f31d8c7e216593f33393f963bccca4fe55cb33295c95e2cc82) (ReplayFast.packedGroup 6 0x2f290ca86a473f317873d300cc0249380b602a92ad300d2124e9469733b8c661b886963748ce63288b42385473f2a684861cf8dfd2ecca9a121873e37d491f3098d751bbc91e33b45072bd86ee02640c30308eb23ab8e96618409f14186a60f6409b02784160268b112c2cc6e3394ac35b196c23a696bd25bcac26e0896e6a24ac32b0854a15b9b3d2b0da7e1509a79037c01600280dd29bd46e51a8e9a5194317005800a03542470c58245099c236099492b24a8ced1a8c392517465f29b9e950e0c39e76542b72cd9d7d0abc16e7fea1fd0aac3a276542976548db2657426f4059d560c2a275090cbc626ca10a0928896888833508fca5e2c241f7238893906bc6a272d40cf25589fd030c0c23a98eba63440c37a7985d00bc0ce0e6861a898871a1c881f60e1879e220881600b821a08e80c206b423b002961500bc1f60e6861a1e7823e1c8a0f21c6a262033a1e2050802e0a3823a663826d030c006006828e030423f1c8870e1c6839a0338b5208f83020ab866630a8c3632382a908fe2621c6823e019828d07dc71a07d82b60e6945e81b41f72d480ce0e6861a878a2621c8870e83c829600b81421c6828e0068bb20bb824a0ad811e197824251783823de817a2188ac207d97ea60c917653c94065c64ac35f294d2604945a5bd43830e6945e1c382b689880ce186a1e20e098aa5f294d255f98122b0989d0e0c39a5178296898872283c802e18680ce87882b6047865e1c3838230095990e0c39a517824a047838256397de53998260c495ae2f1877a0d18f323e74383092838100bc0ce2d480c20c082ae00b438337b8bbe0e6945e80e90cd07dcb52033839a09083820ac8f7a0a3a03a006823a2ec836e07d94822ef8dee0318cc685e54835f794e6609970e516c63a501c77a0fa9be9300d7ea60c98d28b094f1197cb520e6871a1c8945a1974bb758a86773a5962d197d63a589964650195d657f8bbe0989dca1de830e167e0e240f42970e6861a1ed8882033839a186871a1c8870e086a1e289882b6057822a29b8a5a83c87b62ed865e1678295197d5425de976e5e197422fb8c022528a822ef83123cf904e3919795090c65e59f82420c042970338b520e683020a5861a1c687221c3a0f21ed8bb60ada26208a8a6e086815e562973219d97ea52097aa56797dd5ccd4f663298d260d959f1de935519dc6763a5983119dc67680594f1562d59a315ce965674bb7186839a033821a2ed8381300d73231597412edc59e01981792ecc41682ea2cd0ade26201da2620e680ce186a1e283ca2c60a582ae0ad802e08a8a5a2ec8eae1ed8bb630082b23a895a1300c22a280821a057830a0d488823d187c24088c0256298a289698b52edcea253e4bb32ec8bb62ee94cd8b1c39a0338b520c080668b162cf027841632a8939585c10e58562c78b18d421eda2cb8a888598b1c71a0f862c30a9a0150aac0ce33982a98afcc8e0f88c6e24e62bb04384b1898c8b22f6a26209e87220f862b78ad96463a8964d8adceae3a596498ace19214883d56f8c5d66f861b70149edb31b83e13f7c10e1284f5739b9ed935fcdd21984c570c482a61fb83611b0c6c286d48a33158d7e2288fde3d5459f019a1920f88522309810e16784b18abc1ce65562ab772826240f8f360cd62a72b38ada2454d1b2d08f0527ecd1a12b48eb27c89fa23a81998a8c6b285d629f1a983d50fcc07a14f83f110ec08610e80e18a6c25239d460b1eb86097d8d0167559f6184dd6867715f677d993b57e8c23a0a053674d987252c2c18684d83922e18b8e27d8b0a0db49d32528a1205b8bc604b830a0d489d23cf8f464018ef67e85c0720183ea7014c5300d8c5225d8906228629713ea181870c0aa8704d1f34784a98a4c25682f628f0958e758a2cea25ef628735598017fed0167559f5917cc5f27fe537b4de872584dc39284d60472c7a045030cb5203048f32cd88f16b2cbc26b25f3f2859f3d7f2cbda7f24edf2868edd73bcb2673b5fbf2c79fbd40eca0e40e628323989fd89fc70a0398031890cad63a449d305ba242274627b2d08939585e192148524f49380ae585460b124860a148621f35597057a7cea26195a9b3a898c138bca467f34cfb02d8cf90d7d016755816e0d7835a2b69e9d32bccae38b45db05a85d93a0c16a6a64e0f3a08e063128e0e3a060032a2a001307c95288789fd253c94e3075f5b05b9f5a2b689d589dc94a7d8c16e7d862731e283491d7c75e0d8625b252a259101c82a1014aa70958aa589bc11e896626b1ee9681899c24a00f61c71dfa22d19ad9462af8b4219a478f31d878d412c7ae4125eaf2ac9eae6515cdb01983d53a0c6567368e816edccca6ed538b871938906bc21a08a8a5a06b62632d48f05897c60a086625b086822a0578a02273625738489b11e9c6521e962532f18e75893c30a094a0bd2a4ce022a4624b51b825a53b61e3299a1e1778cf360d249132338a062445dbb0a9880276e506f0a9880277883ea41b5ddb)))) (q (q (q (ReplayFast.packedGroup 6 0x121c30a82f44832cd8f49115c25a7a544172f1a2990fdc6aa89543c301d886e7b0428f17f8dfd069c8ea06942671629da101cc05e85f86ba0994047011807213384c213284b60a39b8e8839b6d0a3c28e67f9d0a455428f1a98cde1238c86743404701c84ce13084b60118d9e1a9828e67c8da26de428f1a98452501848e6804267054814a26880220a38282081cb4663840df1ba9ec9011c07213084ca6db84523498482017807213284c26db8c5a12d83d67e0850a19b9b966e880de6b180461a39b8a371820623b8e3a2ec420738e8dc60118a9a31683c237d890642c995615d820609982d203943c3011873d037c4b601783f501ccd2612d80de23b8c526d680721209b5201784d66d284521a783d608cc6ae6ae40733149b5a0378d2612d86a61e58072114845501cdb6a1a98c5a23b83d612383da001800e019805267b8c2230a8c6e6ae994e25d9b5e2a684863f68d3208c80726da8c921099b3a10586c61b783c26d34c9357388ae574469f011869d121c0461214c5301b84b632183e645584521a99b4a1359b51037d20e114920e34984b60379b5e5019f8239840df12d80de19ec0660fdc6ae0f540df037994e12d91566d6890600e920e3499aba1a7848267b89763148fda34ca29e00386a64fa83da6da8c2a2a68dfa01cc67a6d386661b186de6ce807232484260fd4dfb5d7975a2f5cbd63e4469f4559b5a316805e14283d66da866e2a684863f9869e37e8dc61a39b4d483cd2612da17a6d2a15a135805e6d4a29e115c4566d24da331b8cdd115c4623689b5d037c0de6d284d66d4845e11541ef07b9f99115c4b6014a29d037c4b60148d2648384560378e631a98481037c2060374c5f036801605240df03781491ccc46e1cc479712d93ea3208cde1e5845285e4797114a159120db8667d99ee1329a05027c4826af84b60279b861e586a6483479765884ce653409f1209abe12d8c7a188994e131809e6554623014a0f9120c4b61889b8687b8e627db848213186226e39b866af84b66b1a25a88c46231208e626af95a689ba1fe1339ad67db9bba5339bcd120c4823989f6e6d680366af84b6114809e1a988760f58c2231b8c7a32095a618880066d79b626da9aba149890625d8a9a5da88a219e9b3a6d386de1e544833989f6e6d69abe12d9b866d48c7a8989b6a31784523f5a1ba1a39aba6d3833212062638989b8589bcc7a027626312d9abe896c6b21148fd588cc4c631e94ce0279ba187fcc820274e636afa1fe3208e620279b85398c4b63988e1239684528516223888812a04c94d5883c45245561ff6af9b9a569c4b65699b8687bc6ae86c61ab6d784c66e555a701986ba5695b9b2f686696e1db866d884c66e65b8713784ce6d45abf12da1aa8789abe87b8c7a6e1813a01b805288384be6ae9b5a65381ce3999b6a2a6a1fe48462234ae813648a620f8789abe87ba1aa8838e66683620f8789abe87b9b8601b99fe12da1aa31e813a6748a9a88385ee484620f377a1ff39b8f9187be1ee13484be6d461ef67d84ba67b5b8712da1ee86a5abf878a1aa6d299f26af84c639b9b6d6afd9f21319b6e39984b631e813a6af9b8687bc6a68605b876e18f9201b9b76533ca9a484812a04c94cd878c4b605461ab12da17a054a15985fc6be83244832a6804608d8dc619e848185ee17a13684ce6d2617b6d884be6df615b67c9a0613099ed855c16e0c2812a17a81e284dceea3bb9f623b1a231846c39283a60f30e48f717a5de968114f9301b8f9183ac18284e4e772f082561f3877639d60e3233894a89b9d1182ec8ce28689d536fc83236f46573928655805cbde3518f9d173c786173885d7e9c25678c5f7f2cda0bd7a7c7fa45d5e9740a90167e25cef0a69ced05ec18205e806243282192a9cbc22a95e3b2dda08577cc25275fcfaa0cd5d730b59cf3092a2556b0ce128425ab70958b266b25aaf2f28b3e87b5a7f3808e5272d876169ec01605359b72f38a4e26b598f2f082560ce59371eb8e79627ddde0cd4d5304b83361db8d51618c3963af585f2f1812e883582702b9e39604cbda2ea4c1f2f78c1d5f7c75a1d9832222a57cb2f48c09176d78675685d95eac30a04b8a127e957871f8a1595dec18284f545b0a69459435d0d63ca576f1fe8d663918e915d0cbde3519f7d5ccc9e635e570f5c387f61fe951d5c3d50620396051b0cc821b056f70c2816e88d563b252a13627356276ad9aae241993531dc7b23848bda7a2a10a2168e7a31d899a3938d49549d5263a59521585c7aa66d55af1f687ce5eb558f251a1f50d8ce1e0a987ee2cc816e0c48ede0d8411304481a155fd9f206d9951539ccd24ac54d32f49d95520c1866b0545b02a8b2673c9f51501c45a75c53a722988594b4c3d285f52cf2338a1a05ba0e94abcbc277c524f2899ff9027c45202743bf0e583bd488c2b20e2a119484d2d23a592cd45dc30e1dfa155433c31e20c9cfd3e7ce521eb8e7d3d2c2524884dff3d29d65331d0ca7ab4ca3) (ReplayFast.packedGroup 6 0x811430306e99090bed43a50f889a51042e30c38b36226812e09590810b1cbe60be40bf02f82e20e388260b1971e08f98625c28b4a2cf8c965bc97165bf903a51342c70b888260b19ff50beca062338a822ef889a3b090422b890063fb902224442c70e38c965179ec208f80be20888266188b162fa8e965b396ee5be97065c4829e38888ce2328a820b140bf02f88264d48e964d342e32098eae0b842471ac9dfa0f740bf1c6881a20980be5b796da3a694a25b540bf208882602f96d25b394a23a696c902fc82609180be5b042e33a8972102fc82602f82e2512424720982460be94a25af42fb09188263a696c5091c0be20993de51380be4f788263a694a251140bf208882623a80be5b48e9a5b340bf209881a23a80be5b78e9a5b640bf4d887222098822206838e23a871a4328a862fe8b4632e82b23e2886221a90322f693a65b195c218e877a0be830265180be35f82450bec2fa59f998a711841e6fa53a73a888e94d8c82623a944e3a69449432d7163a6971123ac8265289ff65c742e34f782e25c8409b0e38bfa060977a3798f7a18488ea2e6831a2bd8b0e0268c3232d84ae16f48eb0e381825de8de618485b2170831a7a148db0c78e5275b881a1e883761d8876623a88d9431d0c643280d5381c15e735465738186554d2c29e731534305b85fe2748ada58e533f40089854cec2b2732405b01699760a152e70a689d1244c912028a0e13d4cbc22cd8f527e94edf2338d5605ba00e7f54b6f3b790462db9fd5498c25a77b525f2cd9d75483c16e28688ce0a69f360ad50b32f382a9418c12e67250573c1a0c93fecbc276d4feb2f1812e0c2936272e4fe72dd9dd13f6da6a3619a65398c30a05a8e613ecc30a3454f1b3c68e9106bcdd206b46bf1af93e93e1c29e4184f630139f193d2c7fe8a64f335ce901d398c5e204ba1f137fc0ae233817228681e65a189d534cdbde6a585527044c930c28b268a44c872cb9f312adc29e77a48eb1b893a51aed72a0139f15191ddba83b9fe115dc2a641586cd05fce126e6412305f81210b8cab60c3877a3ec8f324ab417f15d817e1ae95aa7b086467818bd23af94a27cb8c162c58a0223a966e5aa93465a3829e09580b60b88f0e74ba0465a68a4e3fe9dda5a848eb15d8bd27cb9e0652886467b0817e1ae95aa23a8cd638e96665a29e1e4cf48eb15d9ec232485762f48c1628086ba05f9e065289f2e3af864656a88ea4ce966637e80b659a8c9624a8c8523acbd23058a027cb94a21ae95aa37f8d3237e88e937fcbd27cb8e6237f8d31398d4a223a4dff3af8bd230586ba24a8e1e2a08a022c59f2e52895aa0a780b67bf8dfe3258c5a5a54dff56a80b63214dfb02d82563d84dc70988dc5191c57605f86ba191884a534872d191c6465a04df702d9efd34cce965a44c933a596ad191c57605f86ba528942a56a8bd27cb941a3358c162808ebe7b094262c88a825058e1e1ca92e60a787b202d9efe5088c5a29380e624a941e86f889a66c45771ae9e067f9857605f86460e88121191c84a1ca934231d864515dc6ba05f82d21ca872e212864631d8121115cfd64fa885905fcc9215d817e11581211cfc0aa79544572f48d327cb417f1159fea15d8c921c386fe11586ba56a873e4d296625a48b3a0948cd602d812234c9ec25ab9dca05f8dc72f08fe934cc3965494577324870e11588ea1159fea34c85761158e960a684562ce8c921bf86ba56a96625a4967a0949e2a33580b63b396ae3c5864e2f69d4243499ae3778e3e2b589162809e8a0484d330a6834e32486fe1159fea0c2873e598825278a8ece5ab8f0a2f69d560d481221979aae71a473f3a5845515dcc921bf845634c85767fa829a0c4834e3a596620949e2a3e18ece5ab96b63c28bca6ab865e7559c6a0d445771158d322ce834e32486fe1cf9692595941a1ff85751cfcd3232486fe11586ba56a80b61cf9fe9368c2b643d9f411cfc29a2ce82e63c28f0e7558ec67d0966278a8f8676a96ae5ad8bc67b08b3e5a783a654b873d34ccc921c388ea1154c937858455314df9e217445778186ba048870e4d186fe21295aa2f484565a88c5a49780aa324864617e8c51324cbd23af8c167cb892a3fe8c87039995d316c3a684944572f4934659796ba3168d561154c5b4d1965e56a925e02a8c5a548829a50a830a0949fd643d82d5316d5aa4d1925e02a965e618839650a8b4a2cf8252039828a64e44570e9865e7b08c965a396aa1159699314dec26ab887e0398cee3fe99852ecc0aa268c31288d46bb1ae870a78149772f0a28d1e5cbc65ea46bb1ae872278146bb04886ba1c9937a4d99ec27a283960e995261e596ba59b934650a925e202a0ae0949fae0c285763cf8b363b1968e7698a625a647971e58e9659c47971e588eb3a593491e5dec20e595260a983a62cf8b3a3a5942e49882520c29dee3c28f0e7558ec67f59da65a9952e5a7473f5a4942e49896a602b96f51aec716781469f43790e279045770949526)) (q (ReplayFast.packedGroup 6 0x75590160e883be45a846a4509b1205782be20681a111ac29a0c29ffd0efd1da2829132783907a66e977a450846a45f84720ef918911cc01230b87021e983dd11acb2e11a43a344791da44380d603491fe2829132783907a66e8b2e3108c4630e8c2e0e8838e45083be46286fe72f846b0949ded0efd1da2829e0e41c9d567ec92050e8d10e03580d247f81a382d91b9034d13244791da03491ce40e952247d40d70d3919a443888a004888e00991020e881a244c83be46e8a2617f80d611c91da05388324d0812e2d2914267c8f721cb846a11b893911cc0d6443834e46683a206891024478012009801e79691ce03680ae11c9142067965511cc8922a2a121035c3be0d3919a0e888922a283aa84883a20ef83aa44091ba443834e46681a217f8a2644c801200991da053812e20c8b4a0358c0644940d72228012223801e691893224b8472035483344c9102476812e0048026053910e0e88a26447801e47380da29c95c10efc1a200780260ef819e0d3919a1cdc39684443bf443834e466910206887360ef914248191320c283a2447829a44081a24438c4230e8d7228989d23558ede6ac8d124764737057816e45083bf0c783bd068c34e4668736450831e068815e443910205c916a20c837e2bda13e47f83a244788922a2a12253491320ed91da47d87a24f341a31cd914244083a244791fe4438a220d3919a2248a8a009801e32181a2848912643391324768bda4589e0e04b907e47d90760958dd63b184d60cd4c870d3919a1cd914276c918a44083a244791fe4438a2244c9e0e2ee907a7f399ba4548c86446906204283b5446c34e466873645091fe44c83a2447910e4408a22783907240588922a28d4e446a122476506384f9a8a45a8d66481473744083a244791fe4438a2205b829a44c830a7b59e0d0e8d4264438736450801e009819e0e8914a44c9102004802641891d90e8d10e0e88d5648143a31cd91420e891ba443801e009819e3108c3a35c9132440816e22285fe28993424939ab24768eea29881e6473a1d60289625344ca6247347370d3919a009801e54991fe0e292224ce81a10d3cc423118c3a30ba06644391d2478834e45092063558c4230e8d7252898620e58b4a87591ce7b091f622280120079bbe6f1889a24191da6598c96036434f47491323108c4630e8c2e819802600a834e1cd832a47891d244380122a28c3a2fc94a25488bd244791f60a18d1248182563559f426b6914e0e99101595c16e64a5063053906158ec3a67b055d30e98c95573cbba76d51d3478910e80d94a23a591365488e96004802a0a18bd244891fa09595ce7cba1d64748cca6b455cf0958b3a0e583a645191068279191570c0ae64654d32f6888a004802a2ac94d263855ab11f95a9533d09253355ab0fa85ca6f455a73a79201549cbfe5095523222801200a908a84294d33848281533c2b23e251e347894ce3a99205533ceb247854430e48c9550fc89a2a8542f2f19f21273ca0625288ce7e2942e2734bb32ce8bb150bc56e15285626f454232d3839e3af52cf0e48d0147bd08a833a10947ac31288e51e76399efd478d1ba472ce96471514f05b8e46289914d469c7b65d051930c4a189460c38e83a516f7dd9fad456cd864b3506305b90612dcc29a2dc514f3d390fa3d1902235587fe89089d5452cbce76543c745783c6453513f0c2915a77b512739491253eacfaa769510f47a910e3ac91a5449cbfa0c7a001443d1ea47b942e47a91ee4499182443512744991ea45291ee0b4916e1e88e522228012311802a30b8e7a0a0908a38551274528e52464910e47291e250f942237794424798bf280091260c79d9e44f543f47a91ee50bcbd245b542366b9149472c972452519347b91ea460d4a245bce9a479514b47b91ea51091e6528910e2ce916e4608bd200a91920048c3a30b801e1fc9126508848644f83967b09f2e0a191ca01da0da452516f50b86fe45b542f222801200a866e50f91e2510942e479544347b8e9a47a543f19b8a960048c2e01d83e1119c46686d543b1fe9b21236c38e236542f422a12a0a054273118c2e3108c3a8195423222824a095908a4784ed70c28ed67eb541f8709399506c77e88a53a739493a5029d85235796e9000c0a6000541756898b21e598c1501ceea77153eb2ee9d154f7e23e0cd53a77668e7d4d8cf067b6526f1f887ca5689db260e50cb117a2a13b0c86e02f88267ac8ea23a580be2099719244e1aa68040bf7d5891202f88263a596f1244c82602f96ee2d2986102fc826432972220990ca02f926e3b089124d896fe52893520b8944d4d8c8264328bce4d882aa4d453632f3882220990ca5b48e1e33280be49b8a423b08b1e2a0829e02b9efe5c28a4e30550cb20988223a596ce38889123918bea3b08b1e2a087c25288bd24d38c160a790ca293a21e7ad9705432c8263a580be49a934e5be82e25124ec37b0882635fd7162b8ce965c4491320688265b78e965b648eb2c79e8e) (ReplayFast.packedGroup 5 0x20bdb7e3609b791f5c60a1ed8bfa0dd8b8e2e68ba60c692721288876170472f4cd8ea24cb460b1ed88663b088263f7923625b45cf1739b4614d9b39173c54214a9b650d3db426db85426e742b320582ab18488810a1ca1a7ce40d78059681032cbd230597ca2d383a900ac2b20d380ca3108c3a35c872e00a8e9644d402b2f482aa03580ca4439d96004802a548828617391c644291aa35582566b645cf5488bd266b8dde3a5912276791f90d3c72e0d391ca032434f0328eae0d343c704a81e10d3c2aa1e88e52035834e4808bd252883a644d8e7a54891224418dde3ee91f90d3ce9603242b380d80c90aac34e0aa80c9035c0ca0d380d60aace9646740d754982aa035911218280ca0048c4600a8c2e44a883247c828609582b246b83c63dc882e76c82ea0ed81fe45c8e1637b9b262159b0d0f1d12a444883247c82562248a8a84891d62ce91866608e1e0a7a04a37b8f0a3c399ba45c8f8e3b18fca0f19166433915e1e1a05d0f1c7d61b585ce0fa83c50acc0ca54982aa0359112182801200a88320a1912a47c82560ac91860a7831e394881a1e8876218d920238691262eb88922a2a1224758b3a443a04a7878f0a3c38dde3e390061b388064598de643f8a1224042b320c91f22248a8a84891d644a8012311802630b8f720ba838e45c8e1643f814e37b812e67a40d703586090aac60a2fe82b20aa892e2d39e4a3e2492f18282aa0e1952603295a646b42ab18295260d391960d3919e03282aa3a7918d0aacbfa2d3838a5338b8e0aa4903443894a04b9e9a26148332f691251cbceb2032460b0328e96451432f7e2901a4018bc62528be62269e96850832e25f44730e9945d0efcf9e048435b0c283590e8c1220b6c78685541a32028e227809fb1035cbd244940d33349dfd032c34e2248a8a46680d2032a12245040cb44c81a2032911e0a680d2035888a004889200a830a54991fe29a8cf62f38d027968b1626b91f60a191ce0478256420998e6b38f2a24082d90afc1463518609068d13248180ca44780d2035888a224830a54991fe29a8bce0e989ae46e811e05187e64589e461e18f3e25d8ec647da1fa0cd40cb03480d66c591fe032839a82440cb03580d283091ce30e8c2e032915233a81a1032c0d6034a0c20329206473910e2228c4230ea1d635c8d566ef9bc62419965034d426034942203541a3481910e3108c3a35c8d563349bc5034d10e476894a035834e466911e03491fe28291327839072))) (q (ReplayFast.packedGroup 1 0x64857e27e84ae7ee8c32342885601d8bda39c8d1a737882d215c7b61f5810e12b8d0a3f7857e1688c323098ce620bd9c220b8d8a3649bc1) (ReplayFast.packedGroup 0 0x31b3f784a20c68375064c7b618280ba1f585a23f7810e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,1875453990005749060211206),(10,105667),(11,13838564274833),(12,27952979976),(15,28641159828),(17,22859012653),(22,7473128781458061),(24,15147331820165),(26,4403268670215762066),(28,3771918436516831373),(29,55673513),(31,62220429),(36,12530342776463),(38,1783539954434531475089),(39,7189315729775117),(41,7261198176804416),(46,25543392915),(47,7929772256607790),(48,114880),(49,2183901960995908116),(50,15489849965712),(51,16386830994574),(52,5911824444034404872),(53,14113311588396),(55,16449636225191),(57,13766483845257),(58,558052020760602333688857),(60,49631373),(61,6838846402403460),(62,20493313791503),(64,8811378329066123),(66,50680372),(68,7261954095783558),(72,88108),(73,23123270282),(78,30651275413),(79,13766475698716),(84,27425579149),(86,32139467943),(94,532949359870470989998538385),(95,28641946260),(99,6837815472627332),(100,3483441563472314527),(104,4476813809827357),(105,2198916658883004014218),(106,5174290599591316502),(107,32931145365),(123,11838980166276),(125,8178677567555720),(129,16797136160921),(137,3736064668410651272),(139,24474890305),(140,12461084267540),(142,1737242739020947855499),(143,30253334161),(144,1154336520415557232638476),(145,12943600210052),(153,16447755603590),(154,32677678254),(155,7442766773364734481),(158,55929497),(161,1588051654918547473),(162,28501422229),(163,1173121464744555537),(164,19246962976785),(165,15966582935560),(168,2994939625224729),(170,6803665792614545),(171,1984404021099373068),(172,6803528219443345),(173,19251257945105),(175,14112637409937),(176,13356179985540),(177,426298806659355057314894358),(181,37587527688),(182,1443935918967503377),(184,1533938094405071377),(186,25146780319),(190,3826243863183645724),(192,2887238926039522824),(197,11565311006345),(198,3429291990329409695),(203,1127235968512134779421),(205,19524392069132),(210,5118802502559740948),(211,4294053624159434799),(212,19657937923086),(213,19662099985430),(214,19662099986958),(215,14536653850295825),(216,2182526809497419281),(219,11016497343630),(220,13078217176214),(221,13078217176206),(222,13078217174158),(223,13078081645710),(224,30256738961),(225,25953123993),(232,3101296730968963601),(239,31733151276),(240,30249680553),(241,4902734448928498190),(243,15828877659791),(244,13356717902980),(251,31870799016),(252,10351221367918095),(253,30254922421),(254,16861283575442),(255,6767999310450328),(257,4439682498435833494),(261,1389294246589905433),(270,13766349623940),(277,25280207016),(281,61171849),(282,10068165572442649),(284,30251778705),(285,11759150581194310),(288,1659897183605109270),(289,3100489519739412),(290,2189368464862751562893),(291,25414422669),(293,4510227163801531531),(321,4439649722866683543),(322,32929829005),(349,4156024447329311),(350,55677125),(356,32132129423),(359,6146150981033273356),(371,8385585190298159),(374,1443442098927313420),(380,4902736169602916878),(392,30648129673),(400,1071499418283345197590),(401,4155541796699665),(402,6803734364970014),(403,221977),(405,63794869),(407,30256763537),(410,16797136165012),(413,14041353590824),(414,45174933),(417,1071570595649202435092),(420,2310209297181206721685),(421,8636212651321000),(422,30648914067),(423,2995146326817305),(424,30251761297),(430,3248513790493663369),(431,32932976808),(432,64311445),(434,15412521910288),(438,12389946041485),(440,64317079),(443,4439755275993698454),(445,31856875176),(459,15415751233560),(460,16037455159960),(461,30249678495),(462,64313512),(463,849632535856824985617),(466,5660817893912503325),(468,32139233448),(469,16311928313499),(470,13081982624938),(471,13479879285156878),(483,16315023723140),(484,4439367835568381575),(485,2784864855931409),(486,16317842282664),(489,12875151531693),(524,28639590047),(531,32140284584),(534,64084156),(551,8847524773337796),(552,969825696179090625028),(553,31856088719),(554,16860746704530),(555,32805067465),(556,60140233),(557,15696548434117),(558,5173551107811849236),(559,16313948932740),(560,16864778488461),(561,29767351151624),(562,22969371630153),(566,25953123985),(570,1533938089839831048),(572,572496795310984970644500),(573,15417361852440),(574,12528182637079),(575,15421656855129),(580,4185966819975155757),(583,32138447534),(586,31329723048),(589,15970888681608),(592,31602362568),(595,141381939357399861166017612804),(598,14183645927050),(602,32931145362),(603,8385997507206191),(604,55932597),(605,2994940296313369),(608,11688643994617868),(610,16311525660298),(616,3100283360254984),(618,12527379213848),(620,32808217236),(622,8847524772546700),(623,16317984118956),(625,37730676255),(626,11759150178276422),(627,3083782787208475611695),(629,11759150178274318),(636,16383207118022),(637,14321487285390),(638,17273598334602),(639,16383071587470),(658,27836912270),(667,30111983644),(676,8813030684325559),(679,2183831177381321289),(680,850138489812765391385),(681,11970669802961433),(682,14588961925144),(683,33618516173),(684,15147331848340),(685,9857678891561489),(686,16796599290004),(687,16797136160916),(688,15417367619630),(696,14591916288046),(698,8811240487490714),(706,61197480),(714,3753196970533992977),(726,8351778167678125),(728,11689678545656332),(731,1018473647945519507741355025),(732,1126911498020117295633),(734,7786519121491432474),(735,58550957),(740,7859196958432941),(748,2181820919266419214),(749,27424495656),(757,32805067397),(760,13975596903566),(768,3826100923738925065),(770,30256771280),(771,15491464532640),(772,30256771232),(773,30256767136),(774,30255718560),(775,4511988791488361614),(783,6697421705870348),(787,32138419371),(788,1173121463805031438),(789,15414400958494),(790,15491464528529),(791,3608941878620525188),(797,15490521328300),(799,60132028),(803,51734696),(804,5849485163033),(805,30252810385),(806,997784500822728020500),(808,4060854153686100105),(809,2092772303349770772),(811,33215340214),(814,4006810749039628455),(815,969752721797568008708),(817,3970782161138690185),(822,8530729728574633),(823,30648916109),(827,61182120),(828,13766485398046),(830,1750639125022396953),(831,15212555105962),(835,2310156276534588028047),(837,4087236378506265),(838,29583839877),(839,13973452838538),(844,1737170469836129591343),(852,5119507912283400209),(856,7894171539812496),(862,62758062),(863,28499814446),(872,2290401128483138577),(879,15487026937497),(880,147229),(881,4265431901956637),(886,64334003),(889,13286388872337),(892,8527493062551195),(893,285798432680011037745099286),(894,960764735757178124825),(895,1984368424414622225),(897,9579986445154833),(899,1182754040840367941709493),(907,3419213677212177),(908,4474264337791513),(909,20432828440),(920,1443865344333330961),(925,2995146320525849),(928,1755616221587975192081),(929,1659615777616837140),(932,13449173917031486),(943,59093152),(944,25954172462),(945,213789),(946,5316572067735800836),(947,19257700396052),(948,6795092920134543368),(949,1389292250501490705),(950,4902736579635454472),(952,12004201134830612),(953,15413595652120),(957,217873),(958,221969),(959,24190937116),(960,174873),(961,29584632453),(964,9892103855810577),(966,11091820987079742),(967,215893),(969,170825),(972,3092013497195602152516),(973,221981),(974,2093475991198667276),(978,1173027688467325008409),(979,221983),(980,785430348292074779144),(981,8353980147661466),(982,7516303142908893722),(983,217897),(984,7049264363806857),(985,19662509981206),(987,221997),(988,25146769567),(989,2310209191628093079711),(990,13286388870289),(991,213813),(992,215861),(993,10915890115400217),(995,211767),(996,32806906501),(997,215863),(999,31733151405),(1000,6803665658665632),(1001,211771),(1002,1388130822087778824),(1003,30253334673),(1004,4087236379032089),(1005,12531129412660),(1006,4087232486191633),(1007,211839),(1009,19593791305776),(1012,215881),(1013,31856875688),(1014,8390123623315468),(1015,12805221734031),(1016,16309915047562),(1017,14538715573292059),(1018,1389399799974607377),(1021,4259152862596663441),(1022,9998210889430041),(1025,213837),(1027,217933),(1029,211791),(1032,217935),(1035,1876493624525753364),(1036,11016496292491),(1038,2996110820129305),(1040,7444104811786046486),(1041,7588219999861902358),(1042,13081846046381),(1043,7516303143849202714),(1044,1951464593711159725300250),(1045,8635318493604012),(1046,7642403933415576602),(1047,215929),(1049,16312466495121),(1050,1750498381620848652),(1051,4155541796699674),(1057,3416945937627673),(1058,30254925972),(1059,15212553781407),(1060,13287462878874),(1061,3416945931858452),(1063,217969),(1064,2182526808017347086),(1065,19248574640648),(1066,16455824414892),(1067,33618510524),(1068,30252827289),(1069,7568867561991580686),(1072,1016519721563463126084),(1073,305071053644831502460243746953),(1074,64295556),(1075,25144679071),(1077,19596466991638),(1078,3418735993172502),(1079,19252876425753),(1080,146201),(1081,8322989976095),(1085,147225),(1093,4263158245243418),(1099,14592727389828),(1102,14038137640073),(1103,1660425014953128468),(1107,10106652781723153),(1109,51730600),(1110,1006773262223357258769),(1115,896327513968417192470),(1117,5660817893910927901),(1118,8424486197076111),(1120,13287466811025),(1124,10068167183053329),(1129,8599100639763084),(1144,100032),(1145,561584912377357735586704392),(1146,2784589848002070),(1147,30254925996),(1155,5438644695569),(1156,28491950096),(1171,28395928567313),(1174,711516812637366661654),(1175,9856644067895313),(1176,9857682921242137),(1179,3301639782849084975),(1195,9998210895723034),(1203,15490524462737),(1204,1182384384255813682531460),(1209,2784860963090961),(1231,7425738431041672204),(1232,1443936746285578769),(1234,5588619562386745881),(1237,8326480947741),(1239,33614573781),(1240,8213106028538024),(1241,24474890292),(1246,28501960856),(1250,1959036363857531794456),(1257,16243347257010),(1263,24204365965),(1271,1587380265362401292),(1273,31333120168),(1274,3418389583510041),(1281,7424717049151365646),(1285,1903695144693584116241),(1286,5119330199421596689),(1287,1848031006930516845065),(1288,59060881),(1289,114883),(1291,997568046151027143697),(1294,2198590496517460352532),(1295,435270907101345798175257),(1296,30252809873),(1300,16317982808109),(1302,1533409364335669777),(1303,30251761809),(1304,20432601624),(1309,16455824414765),(1311,17209450920109),(1312,14250883759761),(1319,33608267949),(1320,59081369),(1325,30115135516),(1332,29046965912),(1337,7046786156089872),(1354,16799285475515),(1355,30255718093),(1356,4902736442195976712),(1364,12528182914078),(1375,3176173276195987983),(1378,30106239006),(1379,11695173955508753),(1383,8326480685597),(1386,1626381770900662671913),(1387,6556816276487711),(1388,3356811769602137128),(1394,7049266503930420),(1395,5119507910001701913),(1396,30252827281),(1404,3609435556244918330),(1412,7191378381820492),(1413,32808203957),(1414,7895065823597152),(1422,30254924433),(1428,27295045803),(1430,9998692604721684),(1437,13288402138265),(1440,25814925356),(1452,7984500744212),(1469,1588048768432087560),(1475,6555859303554600),(1481,31854776461),(1483,15418175026230),(1484,32132914319),(1485,30108831772),(1499,13449173369910831),(1501,15417622162460),(1502,12874072276625),(1505,10067203499766801),(1506,64349396),(1511,14595404376136),(1522,59093200),(1527,2310263234823622060202),(1540,8811377389573274),(1545,1533796807160902161),(1559,11686650724760081),(1560,30255710879),(1562,14183645102673),(1563,15420595675727),(1575,18768477825036),(1591,19252870132244),(1592,16797136956100),(1595,6556685844681860),(1596,7473266482011732),(1612,7754814357316236),(1613,17212676077229),(1615,13218598940224),(1627,2198555448270330287631),(1635,9998206727893516),(1641,9859946362712598),(1643,32806896315),(1645,7930736219359372),(1646,215833),(1647,181017),(1662,62232747),(1684,2253678528049456635916),(1694,14038137638532),(1695,1158947795910166915921045),(1702,27680358990),(1709,2092666194026312209),(1712,30254926005),(1714,1071499419310914807825),(1719,14250078461599),(1733,30252806801),(1738,28105083529),(1771,16447352950415),(1773,8176264848642628),(1778,47270111824),(1784,3428939582056190502),(1793,2198591129836156902953),(1807,4258306302629927437),(1816,2254040225876890908720),(1837,16654588274325),(1840,30255718605),(1843,16661983364269),(1844,19662508932637),(1845,9575449339634190),(1846,24204365973),(1848,25543124622),(1849,16103756617349),(1850,8248834508543656),(1851,2995972833294873),(1852,30254918165),(1853,59087561),(1854,15489718391438),(1855,13081845258906),(1856,32139498158),(1857,30253355662),(1860,5984022775561750540),(1862,15695473642133),(1863,9999031630833676),(1864,174877),(1865,12004196973291532),(1866,2254617815286635663541),(1867,213845),(1868,15489719176334),(1869,8143080477519510),(1870,15491462938769),(1871,2649235659231792999445),(1872,217929),(1873,13769696907328),(1874,24202299088921),(1875,62766766),(1876,32140283086),(1877,211743),(1878,147217),(1879,32806893723),(1880,12806297577132),(1881,19662106279450),(1882,14252499099281),(1884,9867114702975496),(1886,19252869607958),(1887,2113058550847496),(1888,3811381452115504557593),(1889,30256742041),(1890,6128983214411520585),(1891,213819),(1892,2208608547120529364110),(1893,30256742553),(1894,15212555105970),(1895,7982875949593),(1897,9997656972077073),(1898,9998691797842457),(1899,5912986078203382792),(1900,25146769038),(1903,1755617066012769537041),(1904,11548799724179985),(1906,23380884744733),(1907,59063961),(1909,144145),(1910,491939214894152359094280),(1911,146193),(1912,7802947880472556564),(1913,3464679894849179679),(1915,19253272785428),(1916,2114708356470792),(1917,5912387944550011462),(1918,64080572),(1919,5912387943879447048),(1922,168721),(1923,24202295917081),(1924,2143215222108878561309),(1926,4902736167321215500),(1927,7982882241049),(1928,7982875423254),(1929,4263160526942742),(1930,4263157299952153),(1931,9997661133616145),(1932,11969020535539732),(1933,1570135485110602893136908),(1934,548792224456107522533388),(1935,4151348840941320365),(1936,9998211568384537),(1937,19662099985433),(1939,16248049867459),(1940,16248049867460),(1941,1659437721558722568),(1943,16035036089990),(1944,9861050570910740),(1945,8318658069502604),(1946,8177645567419016),(1947,6039122466071680026),(1948,4169151857939541654),(1949,12530342776457),(1950,12599194104974),(1951,1847850862947850018824),(1952,51734700),(1954,59091664),(1956,15828877659785),(1957,3876132708717076),(1959,5660997938939976221),(1960,11757088458169870),(1961,59089056),(1962,16383207119558),(1963,3970782161138690180),(1966,5912986078204957192),(1967,261619953289292855430646852),(1968,59091616),(1969,174925),(1971,7587727005261271560),(1972,28385311468558),(1975,19657938711054),(1976,14595962014345),(1977,11757088458445326),(1978,19257708261896),(1979,14252096430734),(1980,5911824443227778568),(1981,3970500136136675973),(1982,12389946037892),(1983,558200063828146558086152),(1984,7514824228755220492),(1985,1116585389422719347036301),(1986,9579994502144524),(1987,4403268670223391420),(1988,171807),(1991,170781),(1993,16448426692230),(1994,7050432593597062),(1995,30256763552),(1996,9857678894709273),(1999,1588263179654564884),(2000,19670831480345),(2001,7514824228755220497),(2002,31733151931),(2003,16317580155052),(2004,19662107328025),(2006,6026879402484973073),(2007,38401764895),(2008,7442766772962079761),(2009,3826243860245809688),(2010,6677218756628),(2011,55679173),(2012,32806860397),(2014,16799285474997),(2015,2572723937620500),(2016,31317905549),(2017,1792763079078849356932),(2018,22967089928777),(2019,10071468409634321),(2020,3811453721503374023194),(2021,32944525511),(2022,11839114910340),(2024,12390349482628),(2025,6128138514196347417),(2026,12805221734029),(2027,19662099986966),(2028,19670830431773),(2029,849976076203338506764),(2031,1533938093599765516),(2032,11793090740758540),(2033,13237654558650423),(2034,4512199486209101977),(2036,11760318409382470),(2038,5922471102452356),(2039,3176173414194881038),(2043,31855302285),(2044,16384415342282),(2046,14538715573272081),(2049,159513),(2050,58809390),(2052,61196988),(2053,53835437),(2054,4472477100292633),(2055,21239480862),(2056,6556819497172496),(2057,24459406876),(2058,31870767271),(2059,8809381025897114),(2060,31322099879),(2062,15417622195808),(2063,12527377640984),(2064,14592988474964),(2065,23376050819604),(2066,19253279076884),(2067,12526303899152),(2068,30112018996),(2069,6803528219713184),(2070,15693991993988),(2072,25011713076),(2073,16661580728544),(2074,15417355321396),(2075,30112006196),(2076,24190698036),(2077,30112006708),(2078,58812468),(2079,15417622183990),(2080,14043232639030),(2081,548792224456107534854156),(2082,9998691797842452),(2083,4087236386372121),(2085,12390743959582),(2086,12389938653208),(2088,15421656838740),(2089,3665026206672904),(2090,15418159054906),(2091,10878109904407),(2092,12527377607704),(2094,11759150042456590),(2095,3100489518952980),(2097,13768354730038),(2098,32930617476),(2099,64313493),(2100,2253895688062967504941),(2101,2142493235760949637652),(2103,15487425658510),(2105,2093475990794936844),(2108,15487029034641),(2109,9859949053882897),(2111,27834277006),(2112,19662099986969),(2113,14589767231518),(2114,32808217284),(2115,7049260866785844),(2117,2143251672283248353833),(2118,15486490066577),(2119,13764328198168),(2120,14458657797791),(2121,15491464511633),(2123,13237654558633497),(2124,9859944751049745),(2125,1289945344837040302727692),(2126,12599194369678),(2129,17209444358312),(2130,11978433175173),(2131,22962928639519),(2132,7048438648984080),(2133,739295191544033458705),(2134,4257602201547987468),(2135,4295322396969738382),(2136,2198591908025341140650),(2137,16383071587343),(2138,19661701529113),(2139,1117092803933618056209),(2140,10106235355671569),(2141,32930615428),(2142,8315629299849741),(2143,32932976772),(2144,31856875652),(2145,16311526185131),(2146,10068163423646225),(2147,5921439236297348),(2148,31856873604),(2149,9575653082669580),(2150,4277201274961486509),(2151,4510297602468162195),(2152,7470651115350065),(2153,7894105623395871),(2154,4185966819965688333),(2155,17005571305133),(2156,31856875669),(2158,59854997),(2159,14595962014396),(2161,9997661003594266),(2162,4186247600226474569),(2163,6132957785691273),(2164,4041640795969715743),(2166,32930615437),(2167,4312736524929407112),(2168,27418237485),(2169,4060994891174455437),(2170,31870799048),(2173,11687544079538705),(2176,2190053646288632503962),(2177,1660038951218717198),(2178,15489718126728),(2180,30256766665),(2181,16867739141301),(2182,11687544348760593),(2184,14038132087309),(2185,3970782161124006538),(2186,5119330268141073425),(2187,9997661137811994),(2189,3098358543817736),(2191,19596870169108),(2193,14588969297037),(2194,7471473307431445),(2195,3100492473055769),(2196,1389294243636589076),(2197,30254918292),(2198,32945562284),(2199,3158617650145859720),(2201,28641159701),(2202,13219554164780),(2204,5118802021523403796),(2206,8177438602922120),(2207,1922071066547606036488),(2208,16386294125710),(2209,6768196182638650),(2210,13218592620598),(2213,31856875140),(2216,64311428),(2217,11547631627283976),(2218,4263158245243404),(2219,3392345773231579661),(2220,3393052224247634052),(2221,58806312),(2222,16105367754383),(2223,3898195767497658500),(2226,31724753028)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25782,get4 s25782 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25782 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152dc361529a91397cabe01d4e271189f8112bc4ae0484c3f27e8e7d11fc7b211f94112b0c0220484a6f1e89f49288cbbe38949032cea24d23dd38a4e145a32f68e4a3808e79167c78a63398a64f18136423453f0c2829a435998d13fc77e82344df2f98f59136e0d21369a6e12f9c39136c4d212e9a31135c4d6108841e64744d7643842a68644cb6449a121099a4912bc4ca12b84d612f84dd135c4ae70c84d268b44af13584da1309a25123c53e6f5447b2a19811008c47e008847a1ec84ae528a06a3a8847911fc47a1ec8e9651a447b1ec946e008937252897963ab97990ddc2622f0859e772418f09882524e340f706380f50c6cb46415406b28a889a26040231ec831a008a09655140231ec8876218810a451830e21e87a21db847e577847a12380221799b49008ce5e3998e6e0b4887a1e887b61ec876e594898a13f80220dd88425e5806a447978d123c10a13c80466d8447b21e87b211e85961238d0d165c7b61ec8fd511fce467d087fe3cf9b72763874e12f84c230f43772f488423af431b218831a2f487b621e810a1ec98622bd85950c6d15e1ec88f61ec8a6e1eca06e451830e0c68876457887a1e887b61db8bba16890763b1834211f837606445a321e87b2783936684e918206585a23a68901168ca2249e447f21e87b61eca17a0428fd50c6d14621e87a21ed87b216891620c68ac211f9149458c7b21ed887a24085a32f498622bd810a165c3722e9a14512bce964db43771658bfa16883760de810a12b8b9a30c8239457d4a21ec915e240c7b22409799457e052454cea25e44a23288977d452c7fa6d551471e887b281850572f69e824154abf2f68abd450daee13699d544ddc1e68c84da710512f44b84be1339b0544bd9da13099e5415d056638512b0179f9925dc7fe25d51273419d01448c2564d6511f2cb825688f95cd446c0220038149444c00a44b510f3208cdd442ce9a511510704aa2a9423c2522ce93dd30ac87a7b04c0f25689af1c5807d24cc492048491f0a68b2e24c45070398cee14148b72e98b8e51f426b30d82691bbcc2a0f843cf303887621a86ee2478616186860622d94a27b0937a3af8bd22bc8af639e8e7e37784ee3508e1630d8dd21be875a0f3a0de5c389ad303c6ee247861618188b65289ec24de8ba64248e525c395b1247c6168ad48b7185a2b6247870e21a860618686164238bd27b09f2e30580e633b995a6ea8c0e33c836a35e97322939a8622d9ba624195b605a9249423d08e8379f2e3058cee5cc8c0f6ec8d8e6ea4b7f3888f423e59349247c6168ad86ee18594a21ca46ef2df8606186861621a8c0e3a58eae1c6964a4cd92562478ebe2f48af22bd8b4a30586ee3fd850758880ae1414c0f1bf95e61c6933249495be5938d5a2018ea26ec964635e8c0e3fd961e02b9959440d32622693293fdc66e1c6810a0394f136a0833269d493b24e9fb127cdd2e2a9475f27c89f6353815e1d78e91354cbc63a14d1f0958f1275e4a372548ff51dcca366f2826241d8ec635444ab12a87821dc94a512ad46a1dd9745129d5ae55587c6558432712a8d1e12983262ea4d0f85ea1590dfcd0e0df50ff0b288367e149b38429d1a26c4ce7748a04532fcc227d34057351805526dcbde26d403700d8cbd303cbd230349af490931a53f93f63ee95b9116cc6e1168ce5146cbde26b413b31e851a04e48ff82888fe2c68b264f250cb36a8d866e050832cf80691cfc2521cf507f3c892ad41cc00a7be506302b9531414c25202b9d7d33eca3e33e4c6b1868121319cc6a31998e13e2c30e2f18c9a3c89da93b7cb5e76a4e7305a8c51398c65e0ea4e5715485626ff4dd73238ab12e0d97a1099c55119dbee71284221079c8611999912baca4e2549f0679945971658fdd249c9267b8478f1ee8121015c0561e3491f2e08ae621f8c1100ec90600e48432b98ae9137c4ba69944cb21084de68784ca68e44df13784ce70448436939c1a1319c59163cdd6612436b308891d007c01e009819907fc36a1638872210836a163887207f83aa1c4862d389cb1e7624e0f28e8e6127acbf62be89ea2ea4dd73ac98b10ecc0ca0ec4c070068022066426711182652c3da5269048a32289c723679c75228cd863639c6d141ccca65743c717b83c508ecb0e141403b00e88a103fc0fe08e47d72338c0513cc4f21f54d932cea0490a1cb360a14d8b2c99fa5328cb3e32840bf0e580bd037c5a60374aa72c98aa510ec05210e4a0b3958a09360e0fe00a475701490c913fc4fe1d5495b1479725046c11a2564d1f0468d1d344de4e00a4d032f78e0d33dcb367764ceb17ba205326cbe64144c8720aa161301cb1e7cf4baf2d19fc92a4cbbe3264a8b2cb9ded282ce262a4440738a8405274cbca879493b3709e2d24ccbba45b492f1e1a229240c7b281448674dc825651b48573a58eb25d54267021826520ec83a3b0884520bc5aa6eb47d71a9857d182c5e604845a3002802604380f515fc3da0f58c2600284ad) (ReplayFast.packedGroup 6 0x5d98c1483cbe67e4469f1a797f1480cb8e75751f70c2830e55851f321280c10cfc2560cf4ce704b8ce547ad7ee59283ea5c751cb28b80b254c4ce7339833531cc77631c49972658151467ce522f49e1e4678dde64d51af29181e546aca3a54c516f79c9ccd20ad16e20a4d7f35189ba35f519f09590de4388865214d89e078433f32488520c28bc20cf8f2a66e98dd466cbde64c4aeb2f38ae9465ca3a2c780b2334889a54c9e0a246518f2939ea917cca262c780b217c8cd2458dece3bc48671e1916204844975f4952e5f643d309888650b3c2ce0b083d21254ee33b8a045370d5865478dc255d517f04b989e7354dc3334a0a524bc30a7348dc224b516b1ee949d17dc5de17d95bd40bc8ce281902d457c5de17f926905dca1605d50f72f38a4e7994f032f09d7a3c08d8943cdac66e38a9a6e850d76a5996e70442b328482b1432db3e6de8426654505b3b1a089413c2621f54e631808121368cd9e2434d7f3518aad348ca6a7304d030a6830a0958bc2435833d31ccfc68224c0302b8a1a0794be33578ba305ca0b92dcc30e1dd83412d8d68205783c51e1c7860484afb3989f2d2b4cad22be8ea66334afb3ac8ad12b8c1962f89cf92b4c0be6158e9661649a30e49779141c50627d446b8539f1211a48c72ce80ae7ae40d303480b62318ffd255c956348475f2028e2274f8ed502fc0be1d794a23a8918d1d7c0be528915e63240bf02f9169167cb9e2e8a02d141c15e7559edd06ac00669e40bf02f919a1cd81a90c4c80e38341ab06a875d0acc12e2f1894a09b933d06ad19a02f831244081aa48482b22688a3a04b850635f42b302f919a0c4910206a89a20c4910248480be1e8919a20580763948bd239f8e7a31ca2020c1812e2f1829a7ed8ad28848c020398312440921228e812e33b91ca0ac8e9658f85fa3349986647860605442b348498ce340964106acbd21e883a65178c5a7a98a020ac859e4728ad206a9f8a2b890263d3846a47c459f63c8d563569701141c16a2bea1950d3c80238341ab56597164659f1205d40bf167919a06a83962f49f2e472875e7a98a020c4910202f921229c80ae480834e01d8cee039995e3a58cd258f434f472875e48480ae04b98ce5c58cca17881ea3bc8fd266ea2a684c807614140bf0c491020e5823e2b4894a2f998622bd8f7a35e830e7a98bc602f834e3918d567e298fa79b434f2528be628097163579f8a68298fa4069022083905a40190ca2d840bf25298622bd8f7a0e59ea62808b16047813604887b6186807622080be208911e25b834e05783327b9901e40899ba43c82de2b7829e5db97e506ac59e1d781aa46683122dc8bd22b4a21226891ca484829a4138da2633504f48480ae4408a3a04b8e9641397e646b90f67ba504f0a6921245f870a340e1327758d012dccbd23168ad346a98b506ac1aa167d82a3a5982d06ac75e46783124408bc606a92122dc91f506ac312440894a2f9919e4668bc60e9945e3af9ea628081aa39191f27d08f3e3d1904e4088ad27f441ab2c58be6565988a633829a2338cca47a9716184859e22087c2207807624a9f5281098f606a459f1ec87b65e3859e04852030e58826065a0dd47ec77a3d24b733918b7247c51f74b9959547cce9656451d72848c9946bd5967d797e5467c30a0c3955d465d71611a98b9429cb862e78e792adcab68018f852aac30e8714313457831242c91950c4c3124668bce73d8c9630592121d78aaa46b80ae45a8a6e80589a6048812a46799092aac75e45a919a2f383123058a4e2808c122c58c964849cf62aa89a24298e9662198b602b8d56462815e05c91cf02fa0dd429d88a63398ba02b8cca77f8ffe193a0f65f986fe429978d2aac3124668c964848bce3058a4e73d8aaa473982a62d98ce45391912aad8062aa98790c4c31246b9199474e01604851af73d91c90c4c3124668396268431346b89520c4919a2f383a654b92122bb8b1674c815e1d780ae39488420c1a235473d20e46a43134669cf60c491cb5e798852aad19245398890c4d19a0e583a673d91ae293895254b8aee2c59d32057875e0c489a384195911d7caaa4f0431348480ae0a689a247283123a598290c4c31239187fe1d751cb48480ae3868e225f88a4289f49a3268982d471d14e7e351af46683a6484839646b93c2564920e62d51af46683a648483962aa91aa483a10546ace9662e519f01d80e5466d15e465d8ca463ce96631518b29088ce82e901e4098fd23be891636c81e5461c252497517f1c29641101c2ba10151730cd916f77781e945ad4ee3a594e9340d212590a1a2786482b0c3941905dc1767a84407394882a19487aa101875a1278d01459c9fe00a516304a8335457cea23ab98cd144c51218a51036288e966294bab0c282527df4afb7569edd27ad1024c840d32cd80b603441130258afa2ea89ea044499f422899e7a2476b39499ae2e38769452c1862115147789825a2b780c5447c09279d82193d6e1828328859)) (q (ReplayFast.packedGroup 6 0x422894a217889636a8979120d31255c848255146ab56093b261c8baa5dc44174e598165d1841655845f747c9e8a29a865517cc0ce17d43a347c9e8a2809ec22cf86aa25c85f20e280ce17d86520e886861e38fe90e8d1f254ba0160e8827108bc0ce08b46ab47c9ec217c85ff0e7865517dcea65fc428f1f6828d17cc0ce17c42db02b8a1a07a42cf1f187d260e40cf0328ad203391f22f28b3e0b382da8468c0a7619cf654b8a0209c865617d85fe384a256842899a1aa885917fcea612a983a4f4979a624830e09480ae2cd88ce0b59e563c28f162d7901675089ca3639dfd17dd1f20b382da8468b3e03386562f28c0a2808a8676ca12243385fe057898e1e181222ac812a09288510ffcc6633842db03391f22f28b3e2128c0a7b08d2254b8a0219483aa0c2865609c827a0b6812280584aa05b8ea617f983a1f38c51033d1f20b385f62cf80ce0ba90ce41540cf47c82ce17d86862f29d86846884a03383fe19583fa09c46873a998b10ffcea622f43fb252812e2f191f22cf8bca3028a020908dde3848ea660e93d25e685fe0c38b7250b82523c88d8631c86861d191d509ccea663040cf2f29d862cf94d220d82ca0658ae274d9ce209c90820fe8e0a3808c4a35a80ce2c183fe1be427f62493d217f8a3a41842732f28b3e384a25674a827e09c935e2e990fd17dc5f647c884a7b083aa09e87821e3cea62a8478347c85f62129ec20ea8656194830a2f28ea662c941617f9e2e8848f2e6248ef61c489a11ddcea61dd46573a992dd17dd1f22f282ce19783823a986561e0878617d87771dd9839195cea6194830a19593d25e698b2624829a496465725c8ea647c865289593d260e98b209287ce89446533a995a117dc7a65e645df3cf901a7d642cf0328ad217d91f22cf878e0b391f234887c90b3cea647c8b3e17d94d22a18bd22fc85de1db87761e18aa2384a256195827e842983a19482ce7de45df17d878e3a997224f4883e177885e3f09d5684095a11f2d1f22f4884a0ea8c111e3cea617d91f22cf93d25c888be1f298b24b392de457892e5e68e12895a10a22b824a1e3989124bd1f22cf825224b885e49b9cf654b815e62498c22cd80ae357918924bcfca66e82d602b9cf662448bf1dd8aa20ba98391f2cbc63a991f25c885f64f48b3e2f487ca5e68e120baa256842983a09288965968f2e3bd900e1778c0a3af8a020e492de45f9532617815e02b98c274198911f2d1f209485de22f87ca49b983a057a0f245f92dd22fcbc647c8c72217983a3f3a0f276c8ef638192dd1e3c0ae2f48c0a280899a45c885a04a878d0b3c8be39482ce45b47e34ee82525df45f73a991f224b91f27738ea609e8aa217d9722568830a1f88e712a8c7825e6492f2f483824b7483f1f895a117dc71217d47df3598ba117cc84a17c46a3223889245945f325c8725176ce0a54a433f1d68df21d941772a190c505cc9f600a40cb3a9817217691f647c884a0cf94220328b4e17c95a24b7972260e883e5e198b23d19cf654b902205d9891176cea647c884a05c833e50880ca28085f256892de5c8830a1f88e0e17698b204a91d10cfcea60cf469f2f08ee10cfc172568833e4f441731a785f247c884a2f49dce24b8ea660e93d24b797221a887760958b26163917e1f7817288498c11a8d1f273d8bd217c915e2f0983a4f492de624830e1dd82562c98aa202b8a4234586a2225917237781220478d7d24bcea624b91f2773869e21293d24b7858e095919e5fc82ea76c979a057878245f492f47c9dce17c869e4579cf680587860488ea61a8d3d24b79892095812a02b8a4245c469f47c823e1a88392325869d1f7cbc2212983a4f4858e50f98911a7d1f22129dce3a993d216398c240e989117ccea647c869e2d397ca28087de77391f639d983a56892de1dd87ce20f98b229385f2630979a0d7907d20fc77628091f204b879678b98c23c88f2a3cb8a567558fd240398923d98b1e226806a2b68da117cc7de47c869e7738b4e5f28e764b7883e5689cf62939892630816e17c916920fd5a260e87ce1dd91f647c8bc2212883e5fc892e0a98fea5ae98b21ee8d4673d8a4e722989245698c11a7c7de36f8ea61f7869e0b2883639d91f22f08a82212983a4f492de0c387767908d163c88dde472982662451cb2f48b4a2b89cf65f298c21638a02252920e7dc942d45ac7025934e7747c8bd20e087de47c869e8468dbf3a9983a4f48e76568469f3a9983a1a793d11f7cea61f749a3472964d1f7d1f21f78dbe568830a2d3884a2f497ca0e08a024b789a25e68782481858e04b93427ef9169481d1f25f28a0254ba016630a1565ae49a347c87de2f483824b78b4e5f28a023948dbe568884a1ea961639f8dde34989a2163812e4d08f3a45ad8c22959891268d1f21f78bd20e092de3948dbe56892062f0840645a97f224b96b91f7d3d247c833e56889a24b78256433919e5ae88665fc8f2e6b79db23bd98c20578a260f147d31f787d25eb4177) (ReplayFast.packedGroup 6 0x29e441f0018622073a2b607bc87e10941d72129b6d046c9de04641cf001803e31881ce2f780c211884fa1bd83de002898a1ac99ad074c07e256871603041cf00f99fa001412704981d271481ce66641d307481d665e412768e81ce64540e31f2841e6f7405734ea06500fc12601484a60018c7a030855602081ee15281fa117875686ea2b20f7871a038803e0158509152c12611780061298126030855616681ef014851e07b4127129812614cc5327178d8e71545333668db2729441f1f28751049c126118a2b5049c12600184a60308532195841e802854a157441f1068c7a86e8cee16d881e21b822a29989221e6802e1ca86b200f80be150841e66599422a699a1049c4a6049453311884a6001895a8ad80c210f81261748632802412703081266db853280247531f499691b2d9de6968a9a69b46571478e2518cc5b621b8655166c052863871a8ac456f1c6a18d129c59a15b80c218484a516ecee64f2456f166856e0308612802459b11480061438c7a0f7915618c8303019887e00183022af8509160cae20328851155c1da16ea00910fc4f610f454b21b85cd14cc86e16d44a7129a009148ceae51844f73a8845b3ab92dd10fc6ca4b541276f79c121559c5d001c126001858214c8cb610f8b09104ccb61668c4d072c54a43541c707287da65e41b706d995506fc1c606f40070498432116858a32d8412001a2c9116ca9e0498caa11644831488481139d14a35e41271d484e5041c10613d8125139c4e61188531212c1ba6a047db2179c511f3c7ce6db475311484e5153c7521539a260749c291d4dc820749a5506dd9f606d9a81071c1c669781b66a841c707481c667341ff25c81fe65541db0768d31139c4e61d4853314c88ae7164753139875216047cb2e08422107999d109c4266d0450b43c80bd139c7da2a884e60308606186885a260850a2638a7e29d88de21a8756212826a1f2a27a5e2484b1578fda268884a04b96fa3a596fd2a8caa22164aff65599f60749b91263cc8e3849f6d260c98e260875380487512bec3da0f58c2673949bb2e289b926dcb9e26d4aeb685996a0749bf52b8d2a64aa8e9a4a844276e584266554aa31ac8455142c50a2164a9f2a79ca23619ca52a7cd8e3679cad268d26a3ab9265263c98e7268d9e725498f3698dae72849832609c9e3619c99260cd963699cad25cd972153999106fd99a64581be64b455315489726a3854e6a44973159855a6f545536a79bee1549c21158dca670b85626a94957103840a30880060f744a715781fe1299b41157c9561579bfe1539c35255dc2272385566fb455f15a855e6f5456f15b9bfe6f585626a3456f15b8e561559aa915bdc3615b9a9122fc8be712492f5dd948522fc86e6db4867712854e21948af3679c55120c48268e486710d9bdd217c1c66a5485352d88523ad8eaa53e485353c8e9e53d484b512910a513483f005800a03848373a5944d1f2cc6e1d4453336a8db2728448f14c81ba12345336988422685448f6a984226a341db0769a9214a9a8d076c53212341cf07681ce69741cb1f2999a072992d1f3c7ce6a047e70149fd91f8c90671347db21686b23238bde2168e7e87689b91e4d18e067caee54b410f043808f067808e1e445437009bf22a69ae50bec5420be45231f6991606e992d12bc52212b47db07081ce67347d310a841e6fe408f023819d1f3c1c2655454b152853614c9aa91f2c1da0709aa1160c5827168d86717458336a8d9a72b432734184ee160a1863948325188cc7a14386210b1cb1e0b147c761b987e28a98951e9cd56537478f5138d5e5384787536889a53247831e0948e1ff94bd1e0c7e61f394a91ddd9d267f8a9a6834747032984660f903a61346fb0119ad517ac0ae2cd8fd266e85e90a0c2827e8a19d012c04a31746ab12d80cd1a9c38e3dc4687032812a04d929d040ca8604046578ab99f5194ccd265745ff6138d5632645f73568d565b845f38a197f917adef2497451720984ab0e58881129db9e1559b510dfcbfa0df449f1278955120d97a06d9a9511fca9e3cc9f89105cbc22f191010fec36a2ba43a37338f9d0e2ca9a260414f3d88ca1018cb3e2f280620539072274424709183d5026c826026423b2bf823909bca1209b432f1ed847d0c0c50e89642cf2f08d890a3ce1269f42471a9824509fca060cb409b460809901cc51601c42732fd8c1d08bdfde55f81c20c04103040a225033de8247b40cb3ac80ca2b485f210591f27b080ce0e2827a0e891f612a828e19440cf10583a247c9e8a2808bca033822e384a256842824a22586867d18eee09fa21209c87760fe427f3a9827d033c3a21dd91f210585f20e89e8a033822e384a256842824a0b3899a21687ba048886617a8fc5105d1f27b085fe47c9ec217d84160e48655105c3a21dd85f247c8416895824a1a18d52194441747c9e8a2129ec20ea8a5e17ca0ae2f28afa0e880ce1298a0210586aa2f184827348e863cf9d5609287e24018fc2))) (q (q (ReplayFast.packedGroup 6 0x53180e633b940a0d9ccd2652427301e8bce73d832e21e8c167b08a0202f819609c83273a594e109cc2720a1ce9648b42730968dee2ce80ae3328cf63b481f72b78e3d065ce96532407b2f39cf62fc807a1e48a4e254952e3059e8a0ec8ae62bb9d320d981963d583f901ec26603283ee09980ca01e83aa7b08ad273d825607d826601e83aa7b08ad273d82720a1832501ec266032807a0fbd39e0eec0ca0d0ce964e8407b09980ca01e92a60c9c0ca0c0ce964aa407b09980ca0c9984e0329cf660f986635583422b480ca73d983e23380ae290876e01e97520949df20b5812a3c28f0e5a090163b1a0162728ede5ff407b01e8b660c04343032986635588ce02b8a421db83410c0c0ca1ea87ba0c097fd0d0c2562f082d67958fe63c2432709980ca73d82720a18ad20c98a4202b80ca2318e963ff864e3bea0f65ef8342600830e03282d601e82525d54343032a0162d89db10a1c0ca0a183273a598510c0d68217b81c90a1ca42032876e2318e963fc8ec674b8ffa772830e5d587aa600407b032876e1eea2565a0824a04a82d6438807909cc0ca751426708d94ba08ece9652f42373ac82273a994f907fc8ce02b8a1a3d441f74a9983e613828655a41ef7ca9ef5022c08a74c41d34649d5a07441db391874d075dd9216f41d32898ed9072c12a20a41c72cc9dad01ec07a0d041bf17a8f2901ec3362f0807906dd22a4b7923a25d9295060d4fa52987fe4fb41733098941029c5f6029415b02d88e9049d50a77995ed03dd4fa53594c653787a67a540ef4e88d0255b40bb02c995d021c0ba03d407b73c8ad1015ca4202b8031010c182897403f4a9983e28b984500ec03a02a80b24ea403b4ac80b6486403753180b64c2400700d803a00f800601084321438586189404310c850e3f585861bf895500fc03600e803e20b80ed00fc036001803e113815a14c403f00d803a16a803d00ec036010807a11180560998086797800600e862e18a84ee802856221f8d8e6e7407b00d8042021805601e9e927978cb614c407b00d844a010c05600e8006010843e01e8512001803a010812610f407b12081b621f862d010c0361108056001804201e415b341815901ec036110803a120843d015c0c20158606183800631e83de4558301015c0c200d800601e805600e843e04985320219f261c387e5015c03611280c200d840200e800610f81c612089a629f807616888b20158151049c95a120407b01e800680a803501ec44e00d40437fb80363608042072a00900ec00601e803a256407b030807a00e8036186861225586fe11540ef80c8531038cd0a13e8c7a73a407b00d800601e803a80a853101ec03632d8006341807a1628d7501ec0c200d8cb60018d0601e80e22209d52292839a294843a08740e300d803a0018d0601e88820e68cb631e9d5286e83ee03b85a27db80e210e87564299eed038cbf60878a5a27880e103bccb6341a065038c03a00d8cb608e8a8e16880be2d58b123729c6236c81d501eccb61698d75010cd0632d836a09a8c4900fc44e14c403b10d803701e800600f80c207b803600e912635e836a802973227b89ae01081b21c5845e877886e03884fa06f8171038de8214690a9010c00601e80c207b803600e803e26b973210f845e049403b00d81ee030807a001803e34185ae2208076168803a31e8462117a06635b804208081d1010c43e049917a29e899a2d081f500ec0c201e871601f800500dc07a11781ee030807a106803e00180e2303870a1c5807612085a210f821e086886e00d8d7a8028a5267e81d900dc0c2303848210f821e341852616c84fa67ea29686c9e822578a52003803a35c866632280367159aa603b80426a940e331e8d064498c9e35ca1ea29290aa03080e210f9eee0898a5a167886e122821d07bc0c201e800600f8d06185860e1878d7a35da00a10f8cb232f81ee2299732188912a2ba8afe07f88721534223454979907bc9522f7860e75389f6269862206d8872154832663f98ea159990100dcdb200d87e265e41d30748db636b9c55074dc5236c9c95073d86a1f140e312087ce140886e16c403b6859a62645803a696407b00f800621380c28ad81ce0388c7a014807a0f784fa07481ee07e88821d586fe1a385ae1da84e507bc00600f884e8ad81ce31e80c225681d203880520f784fa35181da80285b21d5a1ba21b82226ca8abe02f9c621508422075dc926c68a9a72a41d3001803e213a2b60738c7a03880520f784fa01e895a030843e15b80c2076848e8029a3a16c886e07541cf8ad80c2213862207b41bf06f9bd614b9bed06fc52a14e9c2105cdc567149c1265e890a219803501ec0e201483e1010dbfa7249c7e6c683ba01e83f2221804208d8ec900dc0e26f79a3a715803665e4117223889205c403f0738532045803e00190660304117001803e67e8bde074862231e80c222986a213b81ce342843e06f899a264841e1838fe2861800a0458e5266ba05a09c884288581f6) (ReplayFast.packedGroup 6 0x21e81520488022888826267440fb1ec800102cd4a201e94d61ec81b21ed8bd221e9ea60cb815250a80be4c2828a7cba22209694c602b889a6418926678403f00094a2000807a1db803e1e887b62f4887a3af9ea604880be7cb8b16280802204c8bbe37b80b203e9dca0dd90362dd830e40388f625f40fb4be8d2e3ce40b30088dee1db825a329403f000807a1db910206d807a44080021ec87b62f4832e21e9f2e37b92fe53694c20968bea38688f20a7829a51e93e24248ba61c2a145000c07a1db803e2d380b206f984646e91b246d986652e812e77397ca55a8a021e5830a6139e2e24e8a563c88f2a3cb97ba60f9d563e98fbe3f4900e0c496e6070985609e9752040816205981de1ef97fe12d8e461ff81da1d29fae18f8ace2b68ade3a48d8e03e89160008f69077c2ba74d8b4e5f28a5601e8e52282935e2eb8c4a3998d6a127410301e984652e812e2d39dce55a830a1db879661397ca295983e78b8f2e40381c2615909e3bd8f227558a020d681e21ff8db204097fd070c06a7ef8d2e89a975106fc22602cc03e2d3807a1db8eb23a5984a52f91be470812e2f49dce3af97ca55b8a021e5830a6149e2e2958f2a3cb98423f48f1e3bd900e4278cca86596ea08d985a09e81be5d581021ef980243997be0ae9d360ff81de02c82f627440b364780b2070960e1809a49077d84207780b20d741032d397ca29581b22808bd204b8bc601e8bf239487ae0408bae5a08e6617b8d2e87d83c636e9a72251815e3539f9627f42373328b3204b8bc62268ce677d8a2201a897e097824e23488d637a8de234a894d06fc2f233140d70c2893900fc0d608e986608d97fe3918bea4e7807a61181b21db94ba2f1812e0c39e2e3c88f2a3cb8f363c78ef60cd803e60f82e202b8ad206f87ba5d4814e018825263585ea2de8896259a10a39999210cdd4ba2f18bea4e783362b49e8a2808a5617f433704b8bc62a082ce2de920e22589626139d067c2a20908ec0d60d0841e03582361db83361ee823a04b83f62b49e8a280843a111830e78b8f2a3f499ba3a583ee332975602ba2a666944475cf90525fd443b7a28a0204b8bc62f4a2123a5975660098520949daa0908f2a3778f821a243f704ba2aa3a597550cdc41e03582361db87be0fd968204c8ad22ef823a0958ce60cd8f2a3cb99ba40390de0a4843a5ed8702582443b2f4a2123a5a21a614441f01e812506fde8a28081b201e876e1ef96821a1a256384824a842833622581bd089c0ca089423703582364e7807a61194ba04b8bc61db8bd21eb87aa5a0975209483363cb900e107983e884a21a613441f04b90525d442370358342035807a2fc876e1ea8e521eb9682049813208e8bc63a59756094910642383362b4956e3cb831e403958e11e41273a5858d035c0ca08d407b10780ca049807a2f390b20e092a610780ca049807a2d3952e42c984e01e90b22f39d86049841e03580ca5ff98664719569035c41e03281262f3807a42c83824a9841e032812601e8b4e54b90b2613841e10e80ca2f3807a2d38c0a28090b21db8442035443b10780ca0498bce01e9d8642c9569107c12601e90b252e8226049c43a0328bce01e8b4e3028a0254b9d8642c838273d876e1078e960fb92aa614816e0ee97be110968280581263fb9dc20d7c71258341273a583ee05b83ba5ef835e4938d9a4288712049444305b830a04aa1360f1443b01e90b20feceb208e43bb2338b322fb82a63878b6e42d407b01e8c960e983fa0ee84334c280ca4e743bb01e84320fe8c960e983b910cc07a32583a60fe8eb24bd43fb01e8d222c58c960e483a629a9e8a1db83fa2b484320328bc2095913e55a443332583a6109c22652e44233a994b90fec07a29a9e8a108807a29a9e8a0fe8d222c58c960e483a673d84262b494564f694ae0968dee2fb829a23c8e1a52f44271db842610c8e9e53b443310c8dee3a7946d10cce9e51ba24a4988f0e3df8689109ce9e4fc43fb01e8a6a7a283fa108cad232583a60e4876e340841f0328e9655b43fb01e87aa29a9e8a3ac8ad22a08c960e483a64f6829a2fb9cf652b948e3488b161e094be7d48e1a3918f423d3904643e88ce3a494b235387910fbd8423a5983d067c19e74c43477fe8e8e0d742731788d5e37f41072f9829e3889f323c2901611d904101ec10601e8bce293887a305410701e827204183fa4ee921a73d93aa286876e4f487a21ec87b621e93964db93467b0830e04a80be3558bc209883463c88ec640585de1f7a0ba0fb9311100ce964e641b71ed81224418021041c27201e8bce73d876e0fe87a21ec87b621e81223058ebe7b080222808af602f828a09481064b792b206d9296806928a208837a05792c64b792962f082522338d56275905a406410704a99d226981061be43ef05783ed0fec27201e876e0fcc7b621e81227b080224d580bd0fbc396473427309c83b34c38e964c2427309c922a73d94c602b807a1ec832e21e9ec202f828a0968076)) (q (ReplayFast.packedGroup 6 0xf28375112c0762f699ad0f2c3ca01d8bda1c8810a1c5870a1e799ae3948e020cf84921128b2e148444b2ff83f2148a00a200a24d0f2c35a10880762f68f9e34e99ae382a0161e785a21f08e521c8810a11294d211887560f284fa312844e7ab88e224f8522280891d113c7221c59fa21a4444b2c5a24e148444732386c285d8ab200388aa76642772d18c8e0818aba76682761bb9cb5007c01e360444357295da334976110eceae4f444270a69185107ccd657c40230d684220c280be0ff833609880221dc8b1a2918eae3a896b241a9f6a62c8dde047812a22591a604843fb1ed8ac10edc3b6001402313d80be10782620088b1a2ff8e521e880061e28122186949e0dd830a3a883fa0fc82a6109839a22087c2759864222e8dee62c442700880be0ff83764de83fb1e88ea21c383f9108cea2807441f0ff8335105d34e4cc906e4df43ff02f8ea21c681da0d6a01e0feceae4f4829a76790da3c0853e3778a0228c889604790a614698b10fdceae55843b71e28121008c30602f80222ee8bfe3a88eae0dd843e5e682628228f223b19d5641d9f5e6f283f22878a3228f98c262c989275a870e802a16a14843773ab8ea20dd40232ff866e008812207680be2c68ea23ab83761c685220959d9e377885a35198b228c9e0e66f9ded0ddd5a20d6cbfe03780c1021c82602141bf0d68335061e15253940df037872203781860e18bfe06f87b60d7c35e0cd43431de800501fc07e876885906fc0de06181be218845506fd6762e98b8e85141871c680df0d081be2cb8bfe06180ca0378bba0ed85820dda2890edc1be0d08bfe06180de0ed8f7216080ca3a88a464fa980106fc0ca03781bd078ceae5d440df148818607880de2ff8b2e2ee843e0dd83f33a88eae5fc43777cc99ba41e8a46752432f3a8928d037c0de0618522078832e3ed810a2ee8ea238b95dd078c5220d082520618bfe07887a276c815e001878a04890ce1c2843e802a2b6174829202a8f163bd91ad078c34214881862ff843e078835f001835b1de83073a88239078cbba2ff876e21e90920c1873e1c2a2b5008c022078434303783372ffa0750cbcea249f423720c8bda73385da31241870cb85220d080de2368ea23ab979a2cb8bba0cd818608d9f3242199ba41e9d4a28f8a326038a4a60642370cd97b24fa8a3e28c82365f143372cb8bba0cd9f3242199ba608907a2879d490cdd7b20cd97d90d2cd4621643430e380de3dc94821488ea23ab9a9a5e6983a0cdca1e4fa40a30289e69037c0de0cbcbfe03041330e388263de813237940df2ff80de14881da2ee8eae3a887160aa86fe0cb843d0aac8260e382a90cbd64e38b97f103eca0603e410328381010c6cb1e77d42872ef82850c4ce467a740b328180b10c0c00214542f309e8319034cb3603442bb17e91950a1cdee451425f29088c5044cb02044424f13584c9090c7a21da423b3ab9839037c5220378eae3a886fe10f8bba5fc8e2e1c5964d037ceae23681da0e386fe19b80068028ea260e97f21df96ba31a8882042964e17583ea6cfa032037911e14788a108dca4a5f442273599c05078c77e001403f04d8aaa34b803d077ca2611041db1ec81c300080c106fceae4e741b743a976d05ecfde1289faa20f8219059d5867d797d1058c7f23888e463568161054c5ee02b8a4207241332e38af605e41272a980bd040c5ee04c816e25281e233a8eea2d99f6103ec89a2c788ce11f40b32268bbe054407b52892fd00fdf1e01a400301e876e00f8102049800211c83a658e80be1058a8202c8bd21e887b67a98c5a0488a0200881360988166226a04640d903e4038f3674480fa89c416762498826028bea252830e3919de22de40fb0c391f608f981d02cc07a00f8126000963a10580be0e981021db98b22f487b21e894a23af8c5a0a2977260580b24ec8af662682628068f7a35597ce35e96fa2089439000c12600080fa30a921103ec07a04080024ae812600f876e2f487a21ed94a221e9f2e4a5812248680fa4ac4127040803e032800201e876e4a998466198bd20e0865e4e7983e04998567a29ec22978392613956a232830a40690263b18f4e88b9f425a087ae5ff4127032865e60f83824e7984609581268498745049c0ca0e4869e0c29569040c03e1db83f22f4803e032807a1db81b60e0865e06f8ad27a29ec229783920498bc63a583ee4e8985255b8b3205981025d541bf2f481b6197838200f80ca01e876e0498e9661093a240e985208f80ed06dc03e03280020c041677a28a021db87ba384812204d824103ec30e03e41633c69175040c25244f40fb22682560b39d220d2403f000807a00f80fa040415323390c1040d22a53e946a2f48382197930a108963a31694ea09680f503ec3fa00f800201e8bd2528887a7cb9ec202f82863168e9653694ca4c394e289287d500fc7b210987b20fe40030008c2a00f40b362c93b256098163d2977100fc002528800200f80b202f807a06c80fa0a287b6) (ReplayFast.packedGroup 6 0x33b93e680ca21238a8c9e16d810e1704227487923e2ce825244f8bc64af8d463c1a2c9087c41a1ca80323a595665d2929a4e6830a09480aa2ce9e2a0b596f602f8f0e6088b3e3b1952e7699819028c19a1ed8016093827606687b6005821e09a8e9a001822a089877a028936909ac35e09a427706687b600594a208b426b001877a5e5424f0d6823b001a0aa08dc77a814422f001a0521de821f3a5821d08ac0061de9541089c0061de9275087c23a60d419b1068016066872a0468bd200c821e53e8182529922a4fb930a391829a7d080aa3d08f4e66e90fa0b982b62b294c63a4a2121e9421f106819a1ca811a00c8bd20058e3602381fa3a580aa106804e4fc8cce07494e2086e21279f41fb3a594a9073d46e43993f1066d4a204640eb4c593521fd85d271240330008031028df420a6a171025d22e522930e0a9a16d01fc7fe1fc93d5013c5fa48b403320884a9006c01a50c87fa522402f8069285006c01a1fa880652a401b50d87f25134017005861a028879e01f8812007801a8ad401f0e98881006c07e1bf8812006801618680a21e7801e73f8b92124904a0af8b9a1a586de16c888207c81fa080818a001824e32386c224d81ce00c811a0cc9b3210a9afd007c79e01f88121bf80161a9801e0068dde1868e52028802e2f6811a80281ae01385d6025a1da8a886c27848d1a334961a62340972f68cee2d09361013c3361088b2e094a24e2a28f0a3c399ba7558ec641e9ede7479e0e057855a1598572151811e280821e0139b0a6b884126bb407f007801a02880531ac872900bc0be046802206b9d9e562401f02894a28ad8016028802e33b839a528870e1c6801a186879e007881601fa2a2014911e80285d6432401f005839a025401b006879e03a885a20480a20078729006c0ea66b8bd21e7885a21b8812205801618680a21c6802e33b801a8ad807e13ea192014821a08a973280285ce432401b1e7885a186911e006850209040971868fa1023d22e3a59229005c0161ac80161e7885a007c68e08b40171e78096204801621f819a0238bd27b0801e3e7408f005809621f870e0238bda1438f9d06bc52216e408f204819a3778f7202f843e046802216e8fba562401f35084ee385865a1d640170258812007849241286de16c86e61e78c8673f90ce39480161c381ae0238dda48041af433879e0eb888106ad40a3a5940d044d3323a59335007c096204879e8058e5200581122fc8bd21cd8f9e007a1ae06a8a862cf9e8a16883a20698b123c182c106ac79e02588120448bd23e78d4206a8e161968b59044c096204879e220a01606a870e39480a20eb8d622fe9db20b287661d8849a37486e61b78dda2a18bda08d837e044869633041ab025881203ace521e7920221684fa1d94097394879e025881673f83224804097394879e025886a21f819a5f784ee4e98dd23dd809621a819a1e78e525f784ee4e9896a0288e7e2f4887e301819a80583ce394879e39f93a62e18bda33f801a37481ae13a8e160daa15e03a8022089a00a562816a3c499c9066c79e66ba19a216409702580a206641a723888e629c419b1ca80ff528a2b5025c0a209a879e02881aa03f819a805a14a87380961ca94a20a38276069428f2d4a2bd069e14a29f81a68a890a50a0dd9a66b42770da83e106ac0a206a826b0e18729089d2c249992da089928506acd82028872a06a9d4e09a836a32b82763858a862d18bda3e79cce32c8b120bb8dd509dc0a20da826a1e7885a0a0822f13e824106ac0a21ca94a209da01621b828e5289e7610281aa08b843d0a3c96e80240eb03a828d0a0c69a1994277028872a1e78276394879e0dd87622e58b9a028872a52888820bf8cba0a04377028872a528879e00682760a0e00a10f85d20a0802256283762038e810a0c0ea0a0408f2fc8a862cf9e8a279808d112d53e54d903a54e444755d80b6370440f4828c9248c43bb05b83b90f2cefe51a419b03f81990ddd71e4b691ea8749dbd006c40e1028c3600686650cfd3165568e2e48f428f53e948648a93ee5128e2219142830a393ed013c04e0a0428f521828e5124017009801509dcb461118275005c01600292d10a3c8020fa9be1028c79e01d870a1c580a22f283c239483c9028c0a2046c0ea53e8ea253c40eb3ab8e9653d40a301d87161c2879e2f68e5202883c20f240a3028837603a881a56240eb01d8bda39480a20dd8a86185872204287161c2879e03a85ba80299ae168a0163e782520cf85025628bfa0c788da11e87620a3843e18d896a1b89ce20df811a11298aa1788b29112e07e80e8d920a78f0a3e386ce1b4856a14e9b0903ace521c2832211240a30dd8722042870a01d879e0c28bda11387c220583c2168a0163e78d3a001a00a16e8252893a10203a8b162cd8f4247f97ea62a988e66e834e11a8cda0b5843e02898bd113c0762f68e521c5870a1e783cb1688f9e13e833d03ae03a81f8b3a20080e90c8c79e124a02e1d6832225a4377)))) (q (q (q (ReplayFast.packedGroup 6 0x3478dde0d2951105dd2567888d1e377834a58b416b528811102ac01a00596023a5960501fc0aa1c2807e52181673a5948901fc03a02a80762cf872204287161c28016618804e01f81664fb818253e8b7e7d741673a581cd01fc07e4c340e70e583ce00c40ab00681a9025c03a52886c61ca403b00587b6025870a042803a24b83425cb403b0258616042803a1ed801604680aa0d080bb82a983102ac2d20d690862cb83ae0fd88821f0a24d025c01a8ad403b006803a1c5871a1cb403b005801a00e87b6025810a1c880aa3ab83424e540ab0d09391028d5e21c3931d025c016006803a02596021ed834257640971ed801a00580963ab8342575409757f8e9a581403b5cd87224c28eae4c1401b00680e62f480a21bf841a00580ba025803a02a816a05d97ae05995560e598627a99f2e24a8ff619497c1059c7fe0599f4105dc0a2039801a02e809600e80aa061816a2f4841a00585fa05d83966189ea67cb8b1624a8ff62ad8296657860633496ed05dc71a55887f20668cee3fd8cf205d419b7cb9cf621b887e560997e04b831644e9a3d061c80a7ec81673248f4202f99ba75c403b2f486fe1c6841a0058e964e5937e17e87f205993120e598627a99f2e24a8ff64ea803a0664167005871a4e58e460c385fa1bf937e26a841a1059fb206886064538d8e4eea21233b8ff600e9985025c0ba02880e60068bd21bf871a1068016059816a4a5928a1fc809648e83966189ea67cb892a3fd803a06199aa21a8ec21759985025d296391928a2f481a20258d562cd92c688492b105ace9602e41673a5921902ec0a2039801a2f486fe106801606780ba02a81665fc983a17e816a56883966189ea67cb892a3fd8652624416b0a79f5e0748f4263099ba88482b66244167006801602880e606780ba02a8bd21bf87b610681ba0598cce05a955a0e598627a99f2e24a8ff6657416b1bf8cce17e80aa1068bb2074816a5f696d2884860633b8ff6661416700587b602886fe039801a06780ba06e80aa2f4841a0a781660e598627a99ec27cb892a02f8ff67888e3a657416702a9eea3c29d5619390d23c58ef617e8cce84b8dde2168d4646a816506ec0aa5ec85fa3339eea3c5864e3bd90d284b8dde2168d4646a981902ec01602880e6006819e2f4871a10693d233381ba4c583966189ea67cb892a3fd80ba4eb41bb1c680164e693d233386fe80f93821ed82a61fb81ba02f81fb1aba25506edfae3d0905e3cf90062c88e3e377885a3498d464ed8a3a04b838a3b5419f2f486fe1c6841a48792de4a3829e2cea04e333809648f83966189ea67b09f2e280892a02f8ff64ad80b64798dfa4b28a4e4af409780884860a8808f092a25602f401b0398bd202886fe1c687b61068016006808e0ec80aa0138e9652187f217e80964fb83966189ea67cb892a3fd94c6066ccd205dd9aa21a9985025c5fa02a8bd251681d202f94de7a2a2566b0a2122938c7e746404f07e94a5006c0a20398bd21bf871a106801648b94aa53e930e01380aa0258cce4fc83966189ea67cb892a3fd998621a860600699a9039c11a02886fe1ed8016039819a05d830e10f80aa3a88e965fa819e02f8e122168d4605f98aa0928fa9067c29e7878d1e377834a62a41773a58175066c71a06b40e700587b6028811a1bf871a039830e06b819a02a819e02f8e1206e98d25fb9eea17e8f163bd885a35191aa62b41bb0d68bba2cb833e0a682e627183f1067c6fe1ed8a960ff97ee0a79e1e3478dde0d298ad066c45a4b6407f01f92ea4bb92e2388863a15d40e760d97b24a6939a2ee8e2d028c7b61068016028886a21f860606694a22f48ebe7a99ec27cb892a02f828a039819e00e81ba086821e110995d087c77a0989941086d74660282620d941bb51294fa52994c61fe8cd266a419f10680e606781ba3a583d25679766843a0d64dc41bb06e8e1a0798dc681841e7106841d06ec41a039929a5078cce657419f10680e604f8e360f2808e02a825a652419b1ed801606681ba046419b00587b608b811903ac23600140a31ed841a005819a02881e6528872a00c91f6067841a528872a00c8bd203a936e49e979a5519f420a68f4245399ba5df82b6884976103ac41a528872a00c877a08780ea088821a4c442231de87fe17e88bd03ac77a10694a21ca80322f48bf248e921a1ff8976094a0be02f8b167b0886e03a421f10693d24b7821b09480aa17e9afa65e86ba6db419f47d97464a5939655882520a48f0a3c39d563b1a18a7b79da6607815e0679815079c0a206687b600581bb05d8342088417760e8ea260c40a33a580a103ac41a1ca9c4a11986f280c817684540a3005819a09d80a2087841a1ca80322f480ea552937249f8cce17e80aa074821a5e040eb1ed819a09d80a2005821e0c3841a1ca80322f4877a44580be2a18b3e7a29ec2280886e08980ea02a82520b59df23c58ef604385fa079410f047815e06e84821ae9af903acbd22fc841a03a8cce17e9c56) (ReplayFast.packedGroup 6 0x1877a06f80b900ec022006807658e8119008c01a008963a02f83a600e804250294a22f495d24cc9d3a316962a587903a58c404300e801a008963a02f83a6010804e2f495d274e8c5a19d807e40e8e9658d407f3a5962101ed5125438cf240b9515013d63a02f800218684724fe8bd2574a1be3168cee04f93fe0139401010d63a0e9800211c94a2574a1be4c889ea33b9bb500ec01a008963a02f803a010807a0218b26095807e0c386fe2a083a6000861a2f4801e5749ea674e8c5a1f08a02324809202597c240e97d5025c29e056957262498823b08e4638884de06d40935f398b261c989a0a78e223348df5021c07e1c683a62f495d274e8c5a4ec93d24ea93ba3918d5609f407f1bf871a2a083a658e80021868b222f4801e5748ebe7a99d3a86f87c2280892a0218256324809201f8cd637e407f2f483a674ea0c63a5829e38783a63af9ea624a8af62f48c5a74e95d2000861a0078b220058446333830201f40930e98bd274e95d2024a08202d95d20e98bd274e96123af9ea624a8a022bd8c5a000861a0078016387829e01f9efe0c09579024ce9661d4087021a11e335a1c9021ce964ed407b01086fe1c6801a008963a02f83a6186807a4c294860a78bd25749d3a31694d653e94c65378e220b1407b01086fe1c6801a008963a02f8a820e980021868b222f495d23af9ea674e8c5a86f8a0224a813e01ea026059829e06580b67bf832501fc7c2211883a35e90320fa86d63e390ba38f8dde216920234e836e12c80926f69c0a14d9be501ec07a4be9302013c89a03e8d9a719404300e801a008963a02f83a6000861a010872a013807e2f4801e5749ea674e8c5a00c87c228080863248cf255c8dfa56040874db93b24ea904e4ee407f01f804e1ca963a02f83a60008bd200795d274e8c5a00c87c2324959e112407f013963a02f959e826404f013930a51a963a02f825a0e98bd25749d3a31680f5013c72a58e828a38d963a02f83a60008bd200795d23af9ea674e8c5a86f881e1ba892a04f8d7a013825a0f2404f6c09b2e6ba82fa6cd4043528802100ec01a008963a02f83a6186801600e871a1bf804201393965eb82560a78bd25749d3a605815a602404f1bf871a0e9800218680162f4801e3af9ea674e87c224a81e61008256324804e1ad9ad1013cbd2316802a0e98ebe7a9892a2bd8af22bb80021869d3a574885a4808e7a392804e0c0836e35e80923309ccd013ce96111404358e80be0e994a64bc9472387829e2f495d274e8c5a52594920b1949900ec01a008963a02f83a6000861a005803a528872a0a28bd20078ebe7a99d3a00c87c224a80426b481e633c8c924e54043063912100ec01601340238ad8022046801a1ed801601f98d260c8e4600e871a1bf97ea38880961fc804243b8e9235682aa5c640430e393ca0a791fe18699ba3e58f865c6813202180be23f8041025d3ca39191fe1ed959a1ff8c9206880be3538d5a3558e12168971a62f885a4299cce062a28101fc022046801a1ed861a025838e028807e03a86fe80ea07e06b82aa220829e80287c20fa86d63e68f5e0fa8cce175842d010c1420959e6201040a31ed80161c68239025c022046809631587b6005a0aa03a86fe0c3a1a681f81ae0a88b3a02fa0be38480a1025c11a1ed871a001823601fc022005a0a9008e2b6046802203787b600580963ab80aa1bf807d02ac72a0c183f21088bba3a8843a33e90968999891028c24a2168d4605f40971ed80161c6835d01fc3060d0a07100ec3425e4401b005803a01f809600680761c2810a1c88b3e7a28a0261880a202a8252043928a5fc955623e87fe0398ed62cd97ce29897c1043ca022cf8b3a55480e7094877a0c39dee44fa24e3c28b5e2f187fe8089f6212540ab82c937d028d3765eb928255382522ce830a77b8f0a3c39d563b1a18a76997a629397a1006c09600680a21bf95e63a595e9028c03a2f494a201f800200680a202a80e62cf9ec2618887e043816a7d08f4266e8e9649495da109914e587a21258c410f0c3964e495951e5778b3a0a682521de82de4238f0a0439ed1039c0be01f8bc200e80aa028830e5288002006872a039817606095da47e9519060c30e38c95021de911505dc1760a6951d02ac03a528801a04440a300e809601f801a005924657880a257180e609496025418b3a78a830a77b80be3c28f0e7a29d563b1a18a76995fa29395f5025c07e00e800200586c602580761c5810a1c883c22cf9e8a61885a219880aa1de863a71e87f21fb9316568829e0948ece3c38f7e1a040ab02a829e09481823a59296558880a3b5a24e6058b362989809060d29a60e95663b3830a3c28f0e7558ec68629da66088a4e60640ab1009395025c03a02581fa02a416b3a5951902ac09601f80aa0c3803a5288002006801602f816a0a7825605d87f238881820e598620f38af60c09e1e75e8dde3c28f0e21692023e38ec634e836e1b38ffa8ae874208c4183324829e1039e1e)) (q (ReplayFast.packedGroup 6 0x1d41770579e7905ae0467b18069059ca1a0ee40db1c380d9034ca16034415b7a28ad104fd83e03294c5036c7065d4408b0708e66076813e21e8e6a29b8165020cbce23b81b20b48952293805602081ee0364083020808902dcbfa02d402b076800205683fa00a415b0768eba0fe81e1002c00a005407b12d8079023c4b6023412312d8739004c01204840170058121012c4b6012415712d8995052d49e048414712d8cbd04fc4b6443413b12d905504cc4b6446411b12d89bd045c4b67a0411312d8cdd042c4b686040ff12d8fd503dc4b60f940e312d83d9033c4b60f740c7351812102dc2ca79c40b30008c7e382a10902ac9462e79e35028c14604840970058c75024c10a01f400b114871601d810a1c284b675884b6033800602880aa3d68bda0028092017809619c9aee13199d902ac4b6833a1b221640a312d80ce00184ba13484b63d68bda002805e01980920258672675409b1e28119025c09668d84ba688409713484c670340932628c3d023ccee73d879901fc016014873a01f8fd6216407f0058246005873a01f868e014800a216808e3f888160a0408f01f868e005873a090407f005867a455873a2af8052048807e002805e216898a02f805a21f90f21dd84c66d69aba2a69b69016c4da0169c621b284be6bc8a9a709407f005824501edcf6352405b02880aa2c3405321d887a1e881da00581223f593be15f8d0d004c01201f40370048405009cdde031401f11c801e184803635e8026187963a0e980027a995d286f820e084805233b80160489bc66ef9966682890604d961261c40533638cee00581226808d8686a80e26f040370e98fad009c3a63eb805a11c8052007861e18483a60098d7a7a98cee04c821201e8d5a3a58036671407b20d9449016c3a63258052007861e18493f635684724fe963a02f83a600581224ff8d2e02c8fae500405311c963a02f80264c38b26007861e503861217183a6005812253280b633495d253687862ef8a2a34b891a3fc8fd2401909a25e8dba2518d4e1e38a5e7fc8c19007c01e58e807606a847200781320e9963a01d8cee0459b79007c016048807a179800200787c258e80be00983a65748ebe2d29ea6297807a014808e3248a022c580be0958a8200080160488e960248136025805a55c877e1cd9809024c09200c9581023c016048808e3a593b1023cd2e3a593aa4ee8d5602c405301e963a00083a63af8b4a574a1be02f8026005812201482567d985e66dd405301e800200787c20e98ebe2d28b16574963a01d80be0098016048809a03f805202385e603d408f1f08816204864a4d4808e1ca4053009963a02f83a6574800200787c201e809a03f80763af8b4a2f4801604885ca03d881201499ad03fd3b63249585026c07a0e98ebe2d2800200795d258e807602f802600581221cd809a00c8ec205e85ca25580f660695aa5f440f704d805a1df939a025980d01ec00200787c258e83a63af8b4a5749ea6297807602f802600581220448256324807a1cd809a00c8ec205e89562ed80f6588903a58d40f703d8e9658740f7811902a3e990160c489ce57e405b6be805a68e40271c880fe1c6802603d94a200583b604640f721d841a005871a3f580f61c6813a011841a0058bde45589ba851413b03d841a03c40f703d871a106839a005857e8158af904cc41a04f8cd253140f71c6841a00580f5011c14a005812221e81da04c815a01987a263b804504cc13201d815600581da7a08abd04cc15600581da7a09cda2af814a03c80160769cda21d81567a0813a04880be04c87a213c413305a913604c8a9a450416b13084ce2c3415721e814a1e880160488156011414b1e8887a052813a00581da443812221d8167343815700586be10d807685f800e00281da59489fa0648e6a415832a210414b04e83fa05587a221d80160769e8200081222af811a01d80be098857e03c8149055c7a200581da019887a04e8122056815663b8876343415b44482f241c414b44b9af504ec5963998e6e01d813a19a414300090ad04cdc3e68a412722d8121045c016182410f2e2889d03dcfd60f5805e12b402b5d380ca5194027508a079004d42622280122cf9ec242282f65344013045802a0048c42311802630e8c2e8198bd204c8e96050812634480f62938d46052810e30541432f4802a00480260058c5a05280f647741332f4802a004888e476913234480f62939d3235180ca3059f9a0e991b9049d1da3ac91a1045cc2e30e8c46310a06647880022578c423118c2e0058d4a5e28859043c20a07c811503dc02a222889266d40eb2699cc1039c2ca2088379037cace07d40bb3668daa72c404f09e8bda1c4804d02ac4ba6758a9a68a40a313484c66bb8a9a705409728a8cd237e408f324808e12140870959e3a6ad407f2f69e3d013cb463238f0685d8205010cbc27728262749403b3778e1204940232c88dee0989ac9006d29a3a59295005c02201d801a58e810a1c580161ed803a) (ReplayFast.packedGroup 6 0x4e89d8655b82b205b826e36a9405004ce963ac94be00b858e0308bd2008865e4aa812e7cba21200a8b4a00c80020b483aa0098ad22a180b200480b65ef8042384a256638824a2258d927c08f0d010c0320308bd2008865e7cb82d20ea8b4a0098ad202c80020048a8602d8725009c0c22f480221979f2e0b483aa3a58eb24aaa21261494be00b858e2f182560a1805a00d830e60082ea585993e00940370958a822f19da66ad8f22377920e3908141008ce9600b858e3ac94be0308bd20fb8042012985a00d81423949802015802200783820e493a273b956d008ce963ac80c252f802e16383ee012985a00d814239498020c382ba0b8802258393a21c78059015cc167658a5e4e882e24aa40373ac8e96012985a0fb802e1638dde2889d2e42f8b3240d9d4200d8319012c0423ac83ee2cc8e9600b858e28a94be2f1803203080022f480b27a2801226c8a5e0698dde38492aa016812e01293a2761804e55b97be0c282a67f1834e42e90be5ba9d564018d6e0d480aa859404b02b82523b480de01240433ac83ee2cc8e9652f802e1638bc600c80c20008bd261480422b49ec202c9e8a00489b229c8c3238483820858392080805a4e8956e094890211a913e1f096ea1de81d624c9801010c8ce2528b3228a889a03e8d867af402f3a58eb252f803203080022f491d2031812673d980221683ee0c3802e04780a24aa806661480564e89d8655b83625ef804e61680421c18059019dcf67948a4e7a288c1015ca420308eb23a5825e3fb8ffe0158efa36682d900bceb20309cf60fb8b320008032031885a3778e964749802049814a52f8bd243d89ba26d98522258c7e2808a6a233890e3fb8ff23ff9d2e1938efa00b9ec2765985a2a993a100bce963ac92aa4058be25ba80c22f4805636680664e89d8655b83625ef870600b40674aa82d283d8c020ea81765ef40574058be25ba88ce2cca0ba49389ca057956e2da9e7a773993e5ef9d824e8404b2ce88ee02b82b626c8f161938dde75090d207180372b58e3d00cce9600d858e34b804a0198dde03080022f48eb252f813601592aa28e806e761956e040985288483ee3ce8ad209e803201ec78a6989a6605c811901bce9600d858e3ac806601592aa28e94be04d8d2e37793a22ce806e3848086616406f3a58eb2019803616380564aa85ee52f813601280c2000805a1e29a621cc9a39015ce963ac94be04d8d2e37780c22f4806d00dc06637780c23ac8e9652f80360079b1629a94424e89e8a55b9d9e61640373a58eb252f80c273d83ee2cc8bd204a85ee29080564e88b4e761952e55b985207781660ab877e1e297be029980200d8059015ca4217b812a02080ae07a9162614404b01980c23ac8e9601e9cf60fb9cf60478dde52f808e4aa81322908056012899e38486d9015c5ee52f811e0008bd22d39d8654b80ea55b985239f81de0ab8e521df85f1012d4be6168bc24aa8a4217b81324e8804a8918fba02b8256015956e07298da055a122600408f6c58a6a51093a27a2956e616830a2a99d22663407b0478dde0308bd23ac8e961638d2e878806f19783ee28a8f3a2b48e121aa40670308002050885a393806631e9451019c0663a58eb203081423949802000885a26980ea73d9e8a2d383ee52f985a4e8830e1df8bc201e825679580ae4aa40673a58eb201980c20508e52600800221694be1df806e02380920078a6a01e8159024c12a17b846e68e407b52f8c960e4839e03b406f0009a6204a801e32583920e78a6a55b93a27a28d0261640670308142394980239380022169452163a01252f877e04d9a61016c8565e68ea65d4405334b983e615a0e62268b1e01a8bbe40290123c78f6e78c867e138403b4a98a2661340335d58e965d4402f373804e385402b61492aa2849849007c00e4aa401b2288db202e400f0038ea63a592a5003ce9648a801e0028e9634d8d3e003801600a843e01e927a48692b22cd801a4849ec27a283962808a4e48e92c60a68d5623381064a280d21c29251006c01e0028e96003921a00a927a09480161e2843e0008a960a2802e48e83961cd9ea60068a4e80692c64a28d5603980321649b1d00bcbc2005802a007800a3a5927a1e2800e4868bde3ec91fa37799ae006402b3a58ea24b5809648481da007800a3a58bde0038016486802e48099ae006877e25d923a0e586fe618928a2bd816200a402f3a5800e4868096377803a40a9d5600b801a1bf87364a29fb248e402f48484fe005402b3b08371007c00e007800200a80521e8870a00b8e9a0cb9296486908648a402f485922600b9291007c85a048843d003d4a210f400b007887a01f806e31e99fa0078c0e21b8066002870a016800e25a875901bc87e007d9fa007406700580f61c580cd016c0161d68cfe1a3805a042401f0248016303804600781462f49f2e87a8c7a51d809d016c0163e4806e019805a02f40930058046001c0060268091027c09e6828d8e244412300586b204886aa))) (q (q (ReplayFast.packedGroup 5 0x4802610c8b367b083aa7a28a020008b3e619805a04197ba79e813a0494023004802610c826600880c100ec02609980c200480ca619843200c8ad27b081b20ea9e8a02c802a2f480022fca2120fb89b202b8e120168062053991664999221de89da39697fe0c7847900dcbc62528986400900a40599ba2728ada2b182dd00ccbd203282562c9803204fa21273d865e613803a611800e252a08600d8dde0c3814239497fd00cc2562f080ca05a984600b8dde2a9903640f9d423bd864e3cd80320038a4202b925e07a8db28a94033032944255a830a0ce402f2f080ca00081422168e5203197fe1df897655a9442054801d00ac012009843203082660328bd26198d4e355984e88487920fb984600a8ad2226806a7b182cd00ac26603280c22f480126198d56613a2120fb8d4e1e48d5a5b98d963638d9a009843202c9e8a26c8a5e384800e016806205380ae0949172644991e1e28e6233b402703082660328bd200498660008b4e77383825f2956a0038a02009984604b802e613a2120fb802a8788d2e00f827a00c805a363807900fc01209980ca61980c22f483820039dce55a8b4e5f28a02009984600b984e88483ee00a85ee34b812e2b48052839803e0168dde58597fd00cc266032801200998460308bd26199dce55a83820038b4e5f28a0200b984e88483ee00a8d2e878812e00080b209e805a1e29a6651d9a6900bc12e35582b236a82ad00ac26600480ca61980c22f483820038026611812e2d397ca2809dce55a802a5ff83be3948d260508dde3ce8ad209e805a01397ba0359fb20a9875d00ac26600480ca61980c22f483820038026611812e773956a0c287fe00a8d8e361802e3cf8ec64019e2e01a877a2b4827a016402f04b80ca773956a0c29fb20d597ba2b6802e0138ad100bc06a3c9831900ac01209980ca6198e460309dce55a87fe2f483820038026611830a06897ba00b83562b78e9200a90e900bc01209980ca6198e460309dce55a8bd206897ba0e0800e00998460c28f3e00acec678b877a036402709980ca0308b4e5f28a0200498662f483820039dce55a9cf654b83ee6138d5605b834682e8eea40983c63d391d27e397fd004ce963ac94be3a580c23ac8012332984273d858e2f4a212614894a19792aa38e8dae3638d9e0ac8bc604b956e2619dce400900a4e8901666e8f1e2728aa62b68ad23b3802309282528958059004c0c22f48eb23a594be00b858e008a21219798524aa8012) (ReplayFast.packedGroup 4 0x3678d8636a803204f9cf66119ab63e28ad2384805900ccb3602b91620b6402b004802610c826606c80c20328bd2000800e3498e7e2168d86047812e6119cf643d89ba0fb984e2258b3602b827207f8035003c012009843209980ca61980c2000802a0478032003812e04a984605280c673d885a26e90f60fb88966138b3602b827207f8d5600dd18a5b98ad20578e1200f403300a811e004802610c80c209980ca2f4865e0fb802e613823e297956a7a28c0a2b48aee09580326118a2a8118a9240a894614140332f48a5e7a2865e15e919900bc012009843209980ca0308bd219783ee2cd98662fa88ce00c8d225108b3e55a8ad20a6830a2a0802e3778aa640a9d564108e8a79140332708012009843209980ca0308bd219783ee2cd986661187462328ad24079ec200899ba0e49dee55a402b004802610c80c209980ca2f4986600c8ad27b09e8a008802a0078a6a197839229798460fb956a6138bc6232830a7f0402b030826600480ca619802610c80322b49e8a00a984e293803900ac02609980c200480ca619843200c8ad206c80227a28a022cf802a2f4800200d984673d83ee2cd80ae09c918a5b9815e00f8e127c3403f09980ca0309cf60fb88ce)) (q (ReplayFast.packedGroup 3 0x481120068c2235c8a3601c8021002c10a00280fd008c01e02281da0458e5e03c400b0028bd601d401f21d81c1000c0161aa8002005807603840030008c8277e40130178c6e03d400f00480c2000826603298662f4802610c800e349885a39f8dde39497fe008801e00a802e613402b032823e297956a7a29f422b489f23cf4023099801203280c22f480020038d2639f8e525ff830e3698d9e36a802610c802a00c984e88483ee02b81ea3bb8ef23b18fd266e998e8a98ad2008925d00cc02a004802610c826603280c22f480020038d2639f8e525ff830e390885a3778da6) (ReplayFast.packedGroup 1 0xe01f80061c58001001c00a0018015002c00e00781da005808a002801e005808a07681160118bde2ab8e4e26e810e))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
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
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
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
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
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
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2552:=zu 49 1 [48,51,17] (by decide)
  have Z2555:=zu 49 1 [48,53,17] (by decide)
  have Z2557:=zu 49 1 [48,57,17] (by decide)
  have Z2558:=zu 49 1 [48,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  intro h16 h56 h64 h78 h82 h92 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u18 := (R u82 (m.sepC 17 (by decide)) 82)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u81 := (R u113 (R u82 (R u65 (zu 16 1 [17,0,48] (by decide)) 65) 82) 113)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25782 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 37 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z969,Z969⟩,⟨Z1589,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z1589,Z1589⟩,⟨(R Z2457 u16 16),(zp false [18,29,57] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1131,(zp true [14,19,25] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1850,(zp false [29,30] [40] 1 0 (by decide)),Z1850,Z1850⟩,bk49.2.2.1.2.1⟩,⟨⟨Z388,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z388,Z388⟩,⟨Z1228,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1228,Z1228⟩,⟨Z2049,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2049,Z2049⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨Z613,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨(R u92 Z1441 92),(zp true [22,38,41] [] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,23,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 42 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u92 Z1020 92),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1623 u127 127),(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z285,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z285,Z285⟩,⟨Z1155,(zp true [14,25,47] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1889,(zp false [3,9,29] [] 0 0 (by decide)),Z1889,Z1889⟩,(R u126 (zu 53 1 [49,61,21] (by decide)) 126)⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,19,22] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1266,(R (zp true [19,41,62] [] 0 0 (by decide)) u127 127),Z1266,Z1266⟩,⟨(R u56 Z2068 56),(zp false [5,23,33] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z695 u16 16),(zp true [11,21,47] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1471,(zp true [25,28,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 10 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1063,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨(R Z1675 u128 128),(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 (R u82 Z2557 82) 113),(zp false [29,30,39] [] 0 0 (by decide)),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨Z334,(zp true [26,38] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1178,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1178,Z1178⟩,⟨Z1966,(zp false [3,23,39] [] 0 0 (by decide)),Z1966,Z1966⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩,⟨⟨(R Z506 u78 78),(zp true [7,26,28] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1328 u18 18) u28 28),(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),(R (R Z1328 u18 18) u28 28),(R (R Z1328 u18 18) u28 28)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u126 (zl 61 1 [60,57,53,45,29] (by decide)) 126)⟩,⟨⟨Z808,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z808,Z808⟩,⟨Z1531,(R (zp true [25,38,62] [] 0 0 (by decide)) u127 127),Z1531,Z1531⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 59 2 (by decide)),Z176,Z176⟩,⟨Z1099,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z1781,(R (R (zp true [38,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1781,Z1781⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨Z359,(R (zp true [31,62] [32] 0 0 (by decide)) u127 127),Z359,Z359⟩,⟨Z1199,(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),Z1199,Z1199⟩,⟨Z1996,(zp false [3,39,57] [] 0 0 (by decide)),Z1996,Z1996⟩,bk49.2.2.2.1.2.2⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,38,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u82 Z1353 82),(R (zp true [22,25,59] [] 0 0 (by decide)) u124 124),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1572,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1572,Z1572⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 37 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z985 u81 81),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1599,(zp true [28,37,47] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R Z2484 u128 128),(zp false [20,23,29] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1137,(zp true [14,19,37] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z1859,(zp false [3,5,23] [] 0 0 (by decide)),Z1859,Z1859⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z398,(zp true [7,11,41] [] 0 0 (by decide)),Z398,Z398⟩,⟨Z1235,(zp true [19,35,37] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨Z2053,(zp false [5,18,23] [] 0 0 (by decide)),Z2053,Z2053⟩,(R u126 (zu 57 1 [61,41,25] (by decide)) 126)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1447 92),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2241 107),(zp false [9,24,30] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.1.1.2.2 82),(zb 42 4 (by decide)),(R u82 bk65.1.2.1.1.2.2 82),(R u82 bk65.1.2.1.1.2.2 82)⟩,⟨(R u92 (R u82 Z1026 82) 92),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u92 (R u82 Z1026 82) 92),(R u92 (R u82 Z1026 82) 92)⟩,⟨(R u64 Z1629 64),(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.1.2.2.2,(zp false [23,29,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1160,(zp true [14,26,35] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk109.1.1.2.1.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R u56 (zu 54 0 [55,52,62] (by decide)) 56)⟩,⟨⟨Z471,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z471,Z471⟩,⟨Z1281,(zp true [21,22,37] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2079,(zp false [5,23,57] [] 0 0 (by decide)),Z2079,Z2079⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1497,(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),Z1497,Z1497⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 53 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1070,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [35,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,33,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z343,(zp true [28,38] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1184,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1184,Z1184⟩,⟨Z1972,(zp false [3,29,30] [] 0 0 (by decide)),Z1972,Z1972⟩,(R u56 (zu 55 0 [54,51,23] (by decide)) 56)⟩,⟨⟨(R Z511 u78 78),(zp true [7,28,47] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1336 92),(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,20,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z812,(zp true [11,28,47] [] 0 0 (by decide)),Z812,Z812⟩,⟨(R Z1543 u62 62),(R (zp true [25,47,59] [] 0 0 (by decide)) u124 124),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨Z186,(zb 59 5 (by decide)),Z186,Z186⟩,⟨Z1109,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1109,Z1109⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u124 124) u127 127),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,(R u56 (zu 51 0 [55,35,19] (by decide)) 56)⟩,⟨⟨Z366,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),Z366,Z366⟩,⟨Z1207,(zp true [19,25,41] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2020,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2020,Z2020⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z565,(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),Z565,Z565⟩,⟨(R Z1384 u28 28),(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(m.conC 9 (by decide))⟩,⟨⟨(R u82 Z929 82),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1576,(R (zp true [26,37,62] [] 0 0 (by decide)) u127 127),Z1576,Z1576⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [18,20,23] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z996,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨Z1604,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),Z1604,Z1604⟩,⟨bk113.1.1.1.2.1,(zp false [20,29,30] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z249,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),Z249,Z249⟩,⟨Z1145,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1145,Z1145⟩,⟨Z1875,(zp false [3,5,53] [] 0 0 (by decide)),Z1875,Z1875⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z403,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z403,Z403⟩,⟨Z1248,(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),Z1248,Z1248⟩,⟨Z2058,(zp false [5,20,24] [] 0 0 (by decide)),Z2058,Z2058⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,19,35] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1456 92),(R (R (zp true [22,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk43.2.1.2.2.1.1,(zp false [9,30,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 44 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u92 (R u82 Z1030 82) 92),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R u92 (R u82 Z1030 82) 92),(R u92 (R u82 Z1030 82) 92)⟩,⟨(R u92 Z1652 92),(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨bk113.1.2.2.1.1,(zp false [23,29,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z302,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),Z302,Z302⟩,⟨Z1164,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1164,Z1164⟩,⟨Z1944,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1944,Z1944⟩,(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨Z478,(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),Z478,Z478⟩,⟨(R Z1302 u81 81),(R (zp true [21,25,62] [] 0 0 (by decide)) u127 127),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2086,(zp false [5,29,51] [] 0 0 (by decide)),Z2086,Z2086⟩,(R u126 (zu 61 1 [57,53,45] (by decide)) 126)⟩,⟨⟨Z750,(zp true [11,25,37] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1515,(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),Z1515,Z1515⟩,⟨bk45.2.1.1.1.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 9 (by decide)),Z141,Z141⟩,⟨(R Z1089 u81 81),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1754,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1754,Z1754⟩,⟨bk113.2.1.2.2.1,(zp false [29,51,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z349,(zp true [31,37] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1190,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1190,Z1190⟩,⟨Z1984,(zp false [3,29,57] [] 0 0 (by decide)),Z1984,Z1984⟩,(R u56 (zu 55 0 [53,51,23] (by decide)) 56)⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,31,47] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1343,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1343,Z1343⟩,⟨Z2177,(zp false [6,29,39] [] 0 0 (by decide)),Z2177,Z2177⟩,(R u64 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 64)⟩,⟨⟨Z822,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z822,Z822⟩,⟨(R u126 Z1549 126),(zp true [26,28,37] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨Z191,(zb 62 0 (by decide)),Z191,Z191⟩,⟨(R Z1121 u18 18),(R (R (zp true [13,38,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,39] [46] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(R (R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120) u124 124)⟩,⟨⟨(R Z377 u16 16),(zp true [38,41] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1211 56),(zp true [19,26,28] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2028,(zp false [5,9,33] [] 0 0 (by decide)),Z2028,Z2028⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R Z589 u28 28),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1389 92),(zp true [22,31,38] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2225 43),(zp false [9,18,23] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 5 0 (by decide))⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1580,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [18,23,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 41 2 (by decide)),Z35,Z35⟩,⟨(R u82 Z1016 82),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1612,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1612,Z1612⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z263,(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),Z263,Z263⟩,⟨Z1151,(zp true [14,25,28] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1885,(zp false [3,6,39] [] 0 0 (by decide)),Z1885,Z1885⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u62 62)⟩,⟨⟨bk1.2.2.2.2.2.2,(zp true [7,14,19] [] 0 0 (by decide)),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨(R Z1253 u120 120),(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2063 56),(zp false [5,20,57] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u64 (zu 59 0 [58,57,63] (by decide)) 64)⟩,⟨⟨Z688,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z688,Z688⟩,⟨(R (R u92 Z1465 92) u124 124),(zp true [25,26,47] [] 0 0 (by decide)),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,39,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 47 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1034,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨Z1659,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1659,Z1659⟩,⟨bk113.1.2.2.2.2.1,(zp false [23,51,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z310,(zp true [25,47] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1168,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1168,Z1168⟩,⟨Z1961,(zp false [3,20,29] [] 0 0 (by decide)),Z1961,Z1961⟩,(R (R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120) u127 127)⟩,⟨⟨Z495,(zp true [7,25,26] [] 0 0 (by decide)),Z495,Z495⟩,⟨Z1313,(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),Z1313,Z1313⟩,⟨(R Z2098 u120 120),(zp false [5,51,53] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128)⟩,⟨⟨Z773,(R (zp true [11,25,62] [] 0 0 (by decide)) u127 127),Z773,Z773⟩,⟨Z1520,(R (zp true [25,37,59] [] 0 0 (by decide)) u124 124),Z1520,Z1520⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 57 4 (by decide)),Z160,Z160⟩,⟨(R Z1094 u81 81),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1771,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1771,Z1771⟩,⟨bk113.2.1.1.2.1,(zp false [51,53,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z353,(R (zp true [31,59] [16] 0 0 (by decide)) u124 124),Z353,Z353⟩,⟨Z1195,(zp true [19,22,28] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z1992,(zp false [3,33,51] [] 0 0 (by decide)),Z1992,Z1992⟩,(R u64 (R u56 (zu 55 0 [51,63,23] (by decide)) 56) 64)⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 (R u82 Z1348 82) 92),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R u92 (R u82 Z1348 82) 92),(R u92 (R u82 Z1348 82) 92)⟩,⟨Z2203,(zp false [6,39,54] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u64 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 64)⟩,⟨⟨(R Z827 u78 78),(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u126 Z1558 126),(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(zb 62 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u82 Z1126 82),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u124 124),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1840,(zp false [9,23] [40] 0 0 (by decide)),Z1840,Z1840⟩,(R (R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120) u124 124)⟩,⟨⟨Z381,(zp true [41,47] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1218,(zp true [19,28,35] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2043,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2043,Z2043⟩,(zu 57 0 [49,41,25] (by decide))⟩,⟨⟨Z602,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨(R u92 Z1395 92),(R (zp true [22,35,62] [] 0 0 (by decide)) u127 127),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.2.1.1.1.1,(zp false [9,20,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 7 2 (by decide))⟩,⟨⟨Z959,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),Z959,Z959⟩,⟨Z1585,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [18,29,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 37 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z980,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨Z1590,(zp true [28,35,41] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨Z2476,(zp false [18,30,54] [] 0 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u82 Z1132 82),(zp true [14,19,28] [] 0 0 (by decide)),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1853,(zp false [3,5,9] [] 0 0 (by decide)),Z1853,Z1853⟩,bk113.2.2.1.2.1⟩,⟨⟨Z391,(R (R (zp true [59,62] [32] 0 1 (by decide)) u124 124) u127 127),Z391,Z391⟩,⟨Z1229,(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),Z1229,Z1229⟩,⟨Z2050,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2050,Z2050⟩,(R u126 (zu 57 1 [56,61,25] (by decide)) 126)⟩,⟨⟨Z618,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨(R u92 Z1442 92),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,23,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 42 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1021,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨(R Z1624 u127 127),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨bk113.1.2.1.1.2.2,(zp false [23,24,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z289,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),Z289,Z289⟩,⟨Z1156,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z1156,Z1156⟩,⟨Z1890,(zp false [3,9,39] [] 0 0 (by decide)),Z1890,Z1890⟩,(R u126 (zu 53 1 [61,37,21] (by decide)) 126)⟩,⟨⟨Z455,(zp true [7,19,28] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1267,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1267,Z1267⟩,⟨(R u56 Z2069 56),(zp false [5,23,39] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z696,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z696,Z696⟩,⟨Z1479,(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),Z1479,Z1479⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 48 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1064,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1064,Z1064⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u113 (R u82 Z2558 82) 113),(zp false [29,30,51] [] 0 0 (by decide)),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨Z335,(zp true [26,47] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1180,(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),Z1180,Z1180⟩,⟨Z1967,(zp false [3,23,51] [] 0 0 (by decide)),Z1967,Z1967⟩,(R u64 (R u56 (zu 55 0 [54,53,63] (by decide)) 56) 64)⟩,⟨⟨(R Z507 u78 78),(zp true [7,26,47] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1330 u28 28),(R (zp true [21,31,62] [] 0 0 (by decide)) u127 127),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (R u126 (zl 61 1 [63,57,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨Z809,(zp true [11,28,35] [] 0 0 (by decide)),Z809,Z809⟩,⟨Z1533,(zp true [25,41,47] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk109.1.2.2.2.1,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z178,(m.conC 8 (by decide)),Z178,Z178⟩,⟨Z1103,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z1103,Z1103⟩,⟨Z1782,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1782,Z1782⟩,(m.sepC 51 (by decide))⟩,⟨⟨Z360,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z360,Z360⟩,⟨Z1201,(zp true [19,25,28] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2009,(zp false [3,51,54] [] 0 0 (by decide)),Z2009,Z2009⟩,bk49.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1360,(R (zp true [22,25,62] [] 0 0 (by decide)) u127 127),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u82 Z920 82),(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1573,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z1573,Z1573⟩,⟨bk45.2.1.2.1.1,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 38 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z986 u81 81),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1600,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z1600,Z1600⟩,⟨(R Z2485 u128 128),(zp false [20,23,33] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u82 Z1138 82),(zp true [14,19,38] [] 0 0 (by decide)),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1862,(zp false [3,5,29] [] 0 0 (by decide)),Z1862,Z1862⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z399,(zp true [7,11,47] [] 0 0 (by decide)),Z399,Z399⟩,⟨Z1238,(zp true [19,35,41] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u56 Z2055 56),(zp false [5,18,29] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1450 92),(R (zp true [22,41,62] [] 0 0 (by decide)) u127 127),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2242,(zp false [9,29,30] [] 0 0 (by decide)),Z2242,Z2242⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u82 Z1027 82),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u64 Z1634 64),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.2.1.2.2.1,(zp false [23,29,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zp true [21,37] [16] 0 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1161,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1161,Z1161⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R u56 (zu 54 0 [55,62,38] (by decide)) 56)⟩,⟨⟨Z472,(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127),Z472,Z472⟩,⟨Z1284,(zp true [21,25,35] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2080,(zp false [5,29,30] [] 0 0 (by decide)),Z2080,Z2080⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R Z747 u16 16),(zp true [11,25,26] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1500,(R (zp true [25,31,62] [] 0 0 (by decide)) u127 127),Z1500,Z1500⟩,⟨(R Z2294 u124 124),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1076,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1076,Z1076⟩,⟨Z1731,(zp true [37,38,47] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z346,(zp true [28,47] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1186,(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),Z1186,Z1186⟩,⟨Z1973,(zp false [3,29,33] [] 0 0 (by decide)),Z1973,Z1973⟩,(R u64 (R u56 (zu 55 0 [54,63,39] (by decide)) 56) 64)⟩,⟨⟨Z512,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z512,Z512⟩,⟨(R u92 Z1337 92),(zp true [21,37,38] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2155,(zp false [6,23,29] [] 0 0 (by decide)),Z2155,Z2155⟩,(R u64 (R u56 (zu 63 0 [62,59,55] (by decide)) 56) 64)⟩,⟨⟨Z813,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z813,Z813⟩,⟨(R Z1544 u62 62),(R (zp true [25,47,62] [] 0 0 (by decide)) u127 127),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨bk109.2.1.1.1.2,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z188,(m.conC 0 (by decide)),Z188,Z188⟩,⟨Z1110,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z1110,Z1110⟩,⟨bk43.1.1.2.2.1.1,(zp false [3,5] [40] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,(zu 51 0 [59,35,19] (by decide))⟩,⟨⟨Z369,(zp true [37,47] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R u56 Z1208 56),(zp true [19,25,47] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2021,(zp false [5,9,20] [] 0 0 (by decide)),Z2021,Z2021⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),(zp true [22,28,47] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u82 (R Z930 u81 81) 82),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1577,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z1577,Z1577⟩,⟨bk109.2.1.2.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z999,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1606,(zp true [28,41,47] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z258,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z258,Z258⟩,⟨Z1148,(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),Z1148,Z1148⟩,⟨Z1876,(zp false [3,5,54] [] 0 0 (by decide)),Z1876,Z1876⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z404,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z404,Z404⟩,⟨(R Z1249 u120 120),(zp true [19,37,47] [] 0 0 (by decide)),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 Z2059 56),(zp false [5,20,29] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,19,37] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [25,26,35] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk43.2.1.2.1.1,(zp false [9,30,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.2.1.2.2 82),(zb 44 4 (by decide)),(R u82 bk65.1.2.2.1.2.2 82),(R u82 bk65.1.2.2.1.2.2 82)⟩,⟨(R u82 Z1031 82),(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1653,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1653,Z1653⟩,⟨bk113.1.2.2.1.2.1,(zp false [23,33,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z305,(zp true [22,47] [32] 0 1 (by decide)),Z305,Z305⟩,⟨Z1165,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1165,Z1165⟩,⟨Z1949,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),Z1949,Z1949⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z483,(zp true [7,22,47] [] 0 0 (by decide)),Z483,Z483⟩,⟨(R Z1304 u81 81),(zp true [21,26,35] [] 0 0 (by decide)),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2088,(zp false [5,29,53] [] 0 0 (by decide)),Z2088,Z2088⟩,(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩,⟨⟨Z752,(zp true [11,25,38] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1516,(R (zp true [25,35,62] [] 0 0 (by decide)) u127 127),Z1516,Z1516⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z154,(zb 57 0 (by decide)),Z154,Z154⟩,⟨(R Z1090 u81 81),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1755,(R (zp true [37,41,62] [] 0 0 (by decide)) u127 127),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.1,(zp false [29,51,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z350,(zp true [31,38] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1192,(zp true [19,21,37] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1985,(zp false [3,30,39] [] 0 0 (by decide)),Z1985,Z1985⟩,(R u64 (R u56 (zu 55 0 [53,63,39] (by decide)) 56) 64)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 (R u82 Z1344 82) 92),(R (zp true [21,38,62] [] 0 0 (by decide)) u127 127),(R u92 (R u82 Z1344 82) 92),(R u92 (R u82 Z1344 82) 92)⟩,⟨Z2178,(zp false [6,29,51] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64)⟩,⟨⟨Z823,(zp true [11,35,41] [] 0 0 (by decide)),Z823,Z823⟩,⟨Z1550,(zp true [26,28,38] [] 0 0 (by decide)),Z1550,Z1550⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨Z192,(m.conC 6 (by decide)),Z192,Z192⟩,⟨(R u82 Z1122 82),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,51] [40] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R (R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120) u124 124)⟩,⟨⟨(R Z378 u16 16),(zp true [38,47] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1214 56),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2032,(zp false [5,9,53] [] 0 0 (by decide)),Z2032,Z2032⟩,(zu 57 0 [56,41,25] (by decide))⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1390 92),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1582,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [18,23,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zb 41 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u92 (R u82 Z1017 82) 92),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R u92 (R u82 Z1017 82) 92),(R u92 (R u82 Z1017 82) 92)⟩,⟨Z1615,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z1615,Z1615⟩,⟨bk113.1.1.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z267,(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127),Z267,Z267⟩,⟨Z1152,(zp true [14,25,35] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1886,(zp false [3,6,54] [] 0 0 (by decide)),Z1886,Z1886⟩,(R u126 (zu 53 1 [52,61,37] (by decide)) 126)⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,14,25] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1254,(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),Z1254,Z1254⟩,⟨Z2064,(zp false [5,23,24] [] 0 0 (by decide)),Z2064,Z2064⟩,(R u64 (zu 59 0 [58,63,51] (by decide)) 64)⟩,⟨⟨(R Z692 u16 16),(R (zp true [11,19,62] [] 0 0 (by decide)) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1466,(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),Z1466,Z1466⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,51,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 47 1 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨(R u92 Z1035 92),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u92 Z1662 92),(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨bk113.1.2.2.2.1,(zp false [23,53,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z320,(R (zp true [25,59] [16] 0 0 (by decide)) u124 124),Z320,Z320⟩,⟨Z1175,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1175,Z1175⟩,⟨Z1962,(zp false [3,20,39] [] 0 0 (by decide)),Z1962,Z1962⟩,(R (R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120) u127 127)⟩,⟨⟨Z500,(zp true [7,25,47] [] 0 0 (by decide)),Z500,Z500⟩,⟨Z1314,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1314,Z1314⟩,⟨(R Z2099 u120 120),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R (R u126 (zl 61 1 [60,63,57,53,29] (by decide)) 126) u128 128)⟩,⟨⟨Z774,(zp true [11,26,28] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1522,(R (zp true [25,37,62] [] 0 0 (by decide)) u127 127),Z1522,Z1522⟩,⟨bk45.1.2.1.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z161,(m.conC 2 (by decide)),Z161,Z161⟩,⟨Z1095,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z1778,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1778,Z1778⟩,bk113.2.1.1.1.2.2⟩,⟨⟨Z354,(R (zp true [31,59] [32] 0 0 (by decide)) u124 124),Z354,Z354⟩,⟨Z1196,(zp true [19,22,35] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z1993,(zp false [3,39,51] [] 0 0 (by decide)),Z1993,Z1993⟩,(R u64 (R u56 (zu 55 0 [63,39,23] (by decide)) 56) 64)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,35,62] [] 0 0 (by decide)) u127 127),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1349 92),(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2204,(zp false [6,51,54] [] 0 0 (by decide)),Z2204,Z2204⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨(R Z829 u78 78),(R (zp true [11,37,62] [] 0 0 (by decide)) u127 127),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u126 Z1560 126),(zp true [26,31,35] [] 0 0 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 28 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.1,(zb 62 4 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R u82 Z1127 82),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u127 127),(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1841,(R (zp false [15,51] [40] 0 0 (by decide)) u16 16),Z1841,Z1841⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z383,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z383,Z383⟩,⟨(R u56 Z1219 56),(zp true [19,28,37] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2044,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z2044,Z2044⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u92 Z603 92),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1397,(zp true [22,37,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,20,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 7 3 (by decide))⟩,⟨⟨Z960,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1586,(zp true [28,31,35] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [18,29,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 35 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 37 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z983 u81 81),(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1591,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1591,Z1591⟩,⟨(R Z2482 u128 128),(zp false [18,51,54] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u82 Z1133 82),(zp true [14,19,31] [] 0 0 (by decide)),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1856,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1856,Z1856⟩,bk113.2.2.1.1.1⟩,⟨⟨Z394,(zp true [7,11,19] [] 0 0 (by decide)),Z394,Z394⟩,⟨Z1230,(zp true [19,31,35] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z2051,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Z2051,Z2051⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u92 Z1444 92),(R (zp true [22,38,62] [] 0 0 (by decide)) u127 127),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,23,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 42 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u92 Z1023 92),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1625,(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),Z1625,Z1625⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [23,29,30] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R Z294 u78 78),(zp true [19,38] [32] 0 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1158,(R (zp true [14,25,62] [] 0 0 (by decide)) u127 127),Z1158,Z1158⟩,⟨bk45.1.1.2.2.1,(zp false [3,9,51] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120)⟩,⟨⟨Z459,(zp true [7,19,35] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1278,(R (zp true [19,47,62] [] 0 0 (by decide)) u127 127),Z1278,Z1278⟩,⟨Z2076,(zp false [5,23,51] [] 0 0 (by decide)),Z2076,Z2076⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨(R Z697 u16 16),(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1489,(R (zp true [25,28,62] [] 0 0 (by decide)) u127 127),Z1489,Z1489⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 48 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1065,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2575,(zp false [29,30,53] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z336,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z336,Z336⟩,⟨Z1181,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1181,Z1181⟩,⟨Z1969,(zp false [3,24,29] [] 0 0 (by decide)),Z1969,Z1969⟩,(R u56 (zu 55 0 [54,53,23] (by decide)) 56)⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1333 u18 18) u28 28),(zp true [21,35,41] [] 0 0 (by decide)),(R (R Z1333 u18 18) u28 28),(R (R Z1333 u18 18) u28 28)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩,⟨⟨Z810,(zp true [11,28,37] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1536,(R (zp true [25,41,59] [] 0 0 (by decide)) u124 124),Z1536,Z1536⟩,⟨bk109.2.1.1.1.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨Z184,(zb 59 3 (by decide)),Z184,Z184⟩,⟨Z1104,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u127 127),Z1104,Z1104⟩,⟨Z1784,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),Z1784,Z1784⟩,(R u56 (zu 51 0 [55,59,35] (by decide)) 56)⟩,⟨⟨Z363,(zp true [35,38] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1202,(zp true [19,25,35] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z2017,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z2017,Z2017⟩,bk113.2.2.2.1.2.2⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,38,62] [] 0 0 (by decide)) u127 127),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1382 u28 28),(zp true [22,26,47] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk43.2.1.1.1.1,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u82 Z921 82),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1574,(zp true [26,37,47] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 31 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 38 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z989,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1601,(R (zp true [28,37,62] [] 0 0 (by decide)) u127 127),Z1601,Z1601⟩,⟨(R Z2486 u128 128),(zp false [20,23,53] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u82 Z1139 82),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1863,(zp false [3,5,39] [] 0 0 (by decide)),Z1863,Z1863⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z400,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z400,Z400⟩,⟨Z1241,(zp true [19,35,47] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2056,(zp false [5,18,51] [] 0 0 (by decide)),Z2056,Z2056⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,19,22] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1451 92),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 44 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u82 Z1028 82),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u64 Z1640 64),(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.2.1.2.2,(zp false [23,29,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z299 u78 78),(zp true [21,37] [32] 0 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1162,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1162,Z1162⟩,⟨Z1939,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z1939,Z1939⟩,(R u56 (zu 54 0 [55,62,22] (by decide)) 56)⟩,⟨⟨Z475,(zp true [7,21,37] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1293,(zp true [21,25,37] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2082,(zp false [5,29,33] [] 0 0 (by decide)),Z2082,Z2082⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨(R Z748 u16 16),(zp true [11,25,28] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1513,(zp true [25,35,37] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 55 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1077,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨Z1742,(R (zp true [37,38,59] [] 0 0 (by decide)) u124 124),Z1742,Z1742⟩,⟨bk49.2.1.1.1.1,(zp false [29,39,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z347,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z347,Z347⟩,⟨Z1187,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1187,Z1187⟩,⟨Z1981,(zp false [3,29,39] [] 0 0 (by decide)),Z1981,Z1981⟩,(R u64 (R u56 (zu 55 0 [54,63,23] (by decide)) 56) 64)⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u82 Z1341 82),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2175,(zp false [6,23,30] [] 0 0 (by decide)),Z2175,Z2175⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z820,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z820,Z820⟩,⟨(R Z1545 u62 62),(R (R (zp true [25,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 26 3 (by decide))⟩⟩,⟨⟨⟨Z189,(m.conC 1 (by decide)),Z189,Z189⟩,⟨Z1111,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u127 127),Z1111,Z1111⟩,⟨Z1807,(zp false [3,9] [40] 1 0 (by decide)),Z1807,Z1807⟩,(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨Z372,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z372,Z372⟩,⟨Z1209,(R (zp true [19,25,59] [] 0 0 (by decide)) u124 124),Z1209,Z1209⟩,⟨Z2025,(zp false [5,9,23] [] 0 0 (by decide)),Z2025,Z2025⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,47,62] [] 0 0 (by decide)) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1387 92),(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1578,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z1578,Z1578⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [18,20,51] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 41 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1008,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),Z1008,Z1008⟩,⟨Z1609,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1609,Z1609⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,29,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z261,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z261,Z261⟩,⟨Z1149,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z1149,Z1149⟩,⟨Z1880,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1880,Z1880⟩,(R u56 (zu 53 0 [52,55,37] (by decide)) 56)⟩,⟨⟨Z405,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z405,Z405⟩,⟨(R Z1250 u120 120),(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u56 Z2061 56),(zp false [5,20,33] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z665 u78 78),(zp true [11,19,41] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R u92 Z1463 92) u124 124),(zp true [25,26,37] [] 0 0 (by decide)),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,33,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 44 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u92 Z1032 92),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u92 Z1656 92),(zp true [35,37,38] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk113.1.2.1.2.2.2,(zp false [23,33,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z308,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),Z308,Z308⟩,⟨Z1166,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1166,Z1166⟩,⟨Z1950,(zp false [3,18,29] [] 0 0 (by decide)),Z1950,Z1950⟩,(zu 54 1 [52,38,22] (by decide))⟩,⟨⟨Z484,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z484,Z484⟩,⟨(R Z1305 u81 81),(zp true [21,26,37] [] 0 0 (by decide)),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2090,(zp false [5,29,54] [] 0 0 (by decide)),Z2090,Z2090⟩,(R u126 (zu 61 1 [57,45,29] (by decide)) 126)⟩,⟨⟨Z758,(zp true [11,25,47] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1517,(zp true [25,37,41] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 57 2 (by decide)),Z158,Z158⟩,⟨(R Z1091 u81 81),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1756,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1756,Z1756⟩,⟨bk113.2.1.2.1.1,(zp false [29,51,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z351,(zp true [31,41] [32] 0 1 (by decide)),Z351,Z351⟩,⟨Z1193,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1193,Z1193⟩,⟨Z1990,(zp false [3,30,51] [] 0 0 (by decide)),Z1990,Z1990⟩,(R u64 (R u56 (zu 55 0 [53,63,23] (by decide)) 56) 64)⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [7,31,62] [] 0 0 (by decide)) u127 127),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 Z1345 92),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2179,(zp false [6,29,54] [] 0 0 (by decide)),Z2179,Z2179⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨(R Z824 u78 78),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u126 Z1552 126),(zp true [26,28,47] [] 0 0 (by decide)),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u109 Z2328 109),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z193,(zb 62 1 (by decide)),Z193,Z193⟩,⟨Z1124,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z1124,Z1124⟩,⟨bk107.1.1.2.2.2.1,(zp false [6,29] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(R (zl 51 1 [50,49,59,35,19] (by decide)) u124 124)⟩,⟨⟨(R Z379 u16 16),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1215,(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),Z1215,Z1215⟩,⟨Z2035,(zp false [5,9,57] [] 0 0 (by decide)),Z2035,Z2035⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1391 92),(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,18,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zb 7 0 (by decide))⟩,⟨⟨Z941,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨Z1583,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [18,24,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 34 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u82 Z1018 82),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1620 u127 127),(R (R (zp true [28,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z272,(zp true [14,25] [16] 0 0 (by decide)),Z272,Z272⟩,⟨Z1153,(zp true [14,25,37] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1887,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1887,Z1887⟩,(R u126 (zu 53 1 [52,61,21] (by decide)) 126)⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1255,(zp true [19,41,47] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R u56 Z2065 56),(zp false [5,23,29] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨(R Z693 u16 16),(zp true [11,21,26] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1467,(R (zp true [25,26,62] [] 0 0 (by decide)) u127 127),Z1467,Z1467⟩,⟨bk43.2.2.1.1.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1042,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨(R u92 Z1663 92),(zp true [35,38,41] [] 0 0 (by decide)),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 (R u82 Z2555 82) 113),(zp false [24,29,30] [] 0 0 (by decide)),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨Z328,(R (zp true [25,59] [32] 0 0 (by decide)) u124 124),Z328,Z328⟩,⟨Z1176,(zp true [14,37,38] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1964,(zp false [3,23,29] [] 0 0 (by decide)),Z1964,Z1964⟩,(R (R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120) u127 127)⟩,⟨⟨Z501,(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),Z501,Z501⟩,⟨Z1317,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),Z1317,Z1317⟩,⟨(R Z2100 u120 120),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (R u126 (zl 61 1 [60,63,57,45,29] (by decide)) 126) u128 128)⟩,⟨⟨Z775,(zp true [11,26,47] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1525,(zp true [25,38,47] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨(R u45 Z2312 45),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 25 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 59 0 (by decide)),Z164,Z164⟩,⟨Z1097,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u124 124),Z1097,Z1097⟩,⟨Z1779,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),Z1779,Z1779⟩,bk113.2.1.1.2.2.2⟩,⟨⟨Z356,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z356,Z356⟩,⟨Z1197,(zp true [19,22,41] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1994,(zp false [3,39,53] [] 0 0 (by decide)),Z1994,Z1994⟩,(R u56 (zl 55 0 [54,53,51,39,23] (by decide)) 56)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u82 Z1350 82),(R (R (zp true [21,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2205,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u126 Z1563 126),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 62 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u82 Z1128 82),(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124) u127 127),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1844,(R (zp false [15,54] [40] 0 0 (by decide)) u16 16),Z1844,Z1844⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z384,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),Z384,Z384⟩,⟨(R u56 Z1220 56),(zp true [19,28,38] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2046,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Z2046,Z2046⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨(R u92 Z605 92),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1412,(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),Z1412,Z1412⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,23,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 7 5 (by decide))⟩,⟨⟨Z962,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨Z1587,(zp true [28,31,38] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [18,29,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 37 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z984 u81 81),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1592,(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),Z1592,Z1592⟩,⟨Z2483,(zp false [20,23,24] [] 0 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,38] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u82 Z1134 82),(zp true [14,19,35] [] 0 0 (by decide)),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1858,(zp false [3,5,18] [] 0 0 (by decide)),Z1858,Z1858⟩,bk113.2.2.2.1.1⟩,⟨⟨Z395,(zp true [7,11,25] [] 0 0 (by decide)),Z395,Z395⟩,⟨Z1232,(R (zp true [19,31,62] [] 0 0 (by decide)) u127 127),Z1232,Z1232⟩,⟨(R u56 Z2052 56),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u126 (zu 57 1 [61,49,25] (by decide)) 126)⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1445 92),(zp true [22,41,47] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,23,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 42 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u92 Z1024 92),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u127 127),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1627,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1627,Z1627⟩,⟨Z2522,(zp false [23,29,33] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z295 u78 78),(zp true [19,47] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1159,(zp true [14,26,28] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk45.1.1.2.2.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z466,(zp true [7,19,41] [] 0 0 (by decide)),Z466,Z466⟩,⟨Z1279,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1279,Z1279⟩,⟨Z2077,(zp false [5,23,53] [] 0 0 (by decide)),Z2077,Z2077⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨Z724,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z724,Z724⟩,⟨Z1490,(zp true [25,31,47] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 53 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1067,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.2.1.2.1,(zp false [29,30,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z340,(zp true [28,31] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1182,(zp true [14,41,47] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1970,(zp false [3,24,39] [] 0 0 (by decide)),Z1970,Z1970⟩,(R u64 (R u56 (zu 55 0 [54,51,63] (by decide)) 56) 64)⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 (R u82 Z1335 82) 92),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R u92 (R u82 Z1335 82) 92),(R u92 (R u82 Z1335 82) 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,18,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z811,(zp true [11,28,41] [] 0 0 (by decide)),Z811,Z811⟩,⟨Z1540,(R (zp true [25,41,62] [] 0 0 (by decide)) u127 127),Z1540,Z1540⟩,⟨bk109.1.2.2.1.2,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z185,(zb 59 4 (by decide)),Z185,Z185⟩,⟨Z1105,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u124 124) u127 127),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R u56 (zu 51 0 [55,59,19] (by decide)) 56)⟩,⟨⟨Z365,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z365,Z365⟩,⟨Z1203,(zp true [19,25,37] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z2018,(zp false [5,6,29] [] 0 0 (by decide)),Z2018,Z2018⟩,bk113.2.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1383 u28 28),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u82 Z926 82),(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1575,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1575,Z1575⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 31 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z995,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1603,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z1603,Z1603⟩,⟨(R u49 Z2505 49),(zp false [20,23,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z247,Z247⟩,⟨(R u82 Z1140 82),(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1869,(zp false [3,5,51] [] 0 0 (by decide)),Z1869,Z1869⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z402,(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),Z402,Z402⟩,⟨Z1244,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1244,Z1244⟩,⟨(R u56 Z2057 56),(zp false [5,20,23] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,19,28] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1453 92),(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,29,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.1.2.2.2 82),(zb 44 1 (by decide)),(R u82 bk65.1.2.1.2.2.2 82),(R u82 bk65.1.2.1.2.2.2 82)⟩,⟨(R u92 (R u82 Z1029 82) 92),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u92 (R u82 Z1029 82) 92),(R u92 (R u82 Z1029 82) 92)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨bk49.1.2.2.2.2.2,(zp false [23,29,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z300,(zp true [21,47] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1163,(zp true [14,28,41] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1943,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1943,Z1943⟩,(R u56 (zu 54 0 [55,38,22] (by decide)) 56)⟩,⟨⟨Z477,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z477,Z477⟩,⟨(R Z1301 u81 81),(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2084,(zp false [5,29,39] [] 0 0 (by decide)),Z2084,Z2084⟩,(R u126 (zu 61 1 [60,53,29] (by decide)) 126)⟩,⟨⟨(R Z749 u16 16),(zp true [11,25,35] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1514,(zp true [25,35,41] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 55 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1083,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1083,Z1083⟩,⟨Z1746,(zp true [37,41,47] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk113.2.1.2.1.2.2,(zp false [29,39,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z348,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),Z348,Z348⟩,⟨Z1188,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1188,Z1188⟩,⟨Z1982,(zp false [3,29,51] [] 0 0 (by decide)),Z1982,Z1982⟩,(R u64 (R u56 (zu 55 0 [53,51,63] (by decide)) 56) 64)⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,31,37] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u82 Z1342 82),(R (zp true [21,37,62] [] 0 0 (by decide)) u127 127),(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2176,(zp false [6,29,30] [] 0 0 (by decide)),Z2176,Z2176⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨Z821,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z821,Z821⟩,⟨Z1547,(zp true [26,28,35] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨Z190,(m.conC 7 (by decide)),Z190,Z190⟩,⟨Z1115,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),Z1115,Z1115⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,39] [40] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨(R Z375 u16 16),(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u56 Z1210 56),(R (zp true [19,25,62] [] 0 0 (by decide)) u127 127),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2026,(zp false [5,9,29] [] 0 0 (by decide)),Z2026,Z2026⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1388 92),(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1579,(zp true [26,41,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u126 bk109.2.1.2.1.2 126),(zp false [18,23,29] [] 0 0 (by decide)),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 41 1 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1011 u18 18) u28 28),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u127 127),(R (R Z1011 u18 18) u28 28),(R (R Z1011 u18 18) u28 28)⟩,⟨Z1610,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),Z1610,Z1610⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z262,(R (R (zp true [13,59] [32] 0 0 (by decide)) u78 78) u124 124),Z262,Z262⟩,⟨Z1150,(zp true [14,25,26] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1884,(zp false [3,6,29] [] 0 0 (by decide)),Z1884,Z1884⟩,(R u56 (zu 53 0 [55,37,21] (by decide)) 56)⟩,⟨⟨bk1.2.2.2.2.2.1,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u78 78) u127 127),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R Z1252 u120 120),(R (zp true [19,37,62] [] 0 0 (by decide)) u127 127),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2062,(zp false [5,20,53] [] 0 0 (by decide)),Z2062,Z2062⟩,(R (R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124) u127 127)⟩,⟨⟨Z676,(zp true [11,19,47] [] 0 0 (by decide)),Z676,Z676⟩,⟨(R (R u92 Z1464 92) u124 124),(zp true [25,26,38] [] 0 0 (by decide)),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,33,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.1.1.2.1 82),(m.conC 4 (by decide)),(R u82 bk65.1.2.1.1.2.1 82),(R u82 bk65.1.2.1.1.2.1 82)⟩,⟨(R u92 Z1033 92),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u127 127),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u92 Z1657 92),(zp true [35,37,47] [] 0 0 (by decide)),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 (R u82 Z2552 82) 113),(zp false [23,51,53] [] 0 0 (by decide)),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨Z309,(zp true [25,38] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1167,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1167,Z1167⟩,⟨Z1956,(zp false [3,18,39] [] 0 0 (by decide)),Z1956,Z1956⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨Z485,(R (zp true [7,22,62] [] 0 0 (by decide)) u127 127),Z485,Z485⟩,⟨Z1307,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1307,Z1307⟩,⟨Z2093,(zp false [5,29,57] [] 0 0 (by decide)),Z2093,Z2093⟩,(R u126 (zu 61 1 [53,45,29] (by decide)) 126)⟩,⟨⟨Z772,(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),Z772,Z772⟩,⟨Z1519,(zp true [25,37,47] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 21 5 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 57 3 (by decide)),Z159,Z159⟩,⟨(R Z1093 u81 81),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1768,(R (zp true [37,47,62] [] 0 0 (by decide)) u127 127),Z1768,Z1768⟩,⟨bk113.2.1.1.2.2.1,(zp false [29,53,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z352,(zp true [31,47] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1194,(R (zp true [19,21,62] [] 0 0 (by decide)) u127 127),Z1194,Z1194⟩,⟨Z1991,(zp false [3,33,39] [] 0 0 (by decide)),Z1991,Z1991⟩,(R u64 (R u56 (zu 55 0 [51,63,39] (by decide)) 56) 64)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,35,41] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 (R u82 Z1347 82) 92),(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),(R u92 (R u82 Z1347 82) 92),(R u92 (R u82 Z1347 82) 92)⟩,⟨Z2202,(zp false [6,33,54] [] 0 0 (by decide)),Z2202,Z2202⟩,(R u64 (R u56 (zu 63 0 [59,55,47] (by decide)) 56) 64)⟩,⟨⟨(R Z825 u78 78),(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u126 Z1554 126),(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨Z2329,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(zb 62 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1125,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),Z1125,Z1125⟩,⟨Z1837,(R (zp false [9,15] [40] 0 0 (by decide)) u16 16),Z1837,Z1837⟩,(R (R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120) u124 124)⟩,⟨⟨Z380,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),Z380,Z380⟩,⟨(R u56 Z1217 56),(zp true [19,28,31] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2038,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2038,Z2038⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R u92 Z594 92),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1394 92),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,20,23] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 7 1 (by decide))⟩,⟨⟨Z958,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),Z958,Z958⟩,⟨Z1584,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [18,29,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.1,(zb 41 5 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u82 Z1019 82),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z1621 u127 127),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.1.2.1.1.1,(zp false [20,33,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z276,(zp true [14,38] [32] 0 1 (by decide)),Z276,Z276⟩,⟨Z1154,(zp true [14,25,38] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1888,(zp false [3,9,23] [] 0 0 (by decide)),Z1888,Z1888⟩,(R u126 (zu 53 1 [49,61,37] (by decide)) 126)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1260,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1260,Z1260⟩,⟨(R u56 Z2066 56),(zp false [5,23,30] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R Z694 u16 16),(zp true [11,21,35] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1468,(zp true [25,28,31] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 47 3 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1044,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨(R u92 Z1668 92),(zp true [35,38,47] [] 0 0 (by decide)),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨bk113.2.1.1.1.1,(zp false [24,29,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z331,(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),Z331,Z331⟩,⟨Z1177,(zp true [14,37,47] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1965,(zp false [3,23,30] [] 0 0 (by decide)),Z1965,Z1965⟩,(R (R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120) u127 127)⟩,⟨⟨Z505,(R (zp true [7,25,62] [] 0 0 (by decide)) u127 127),Z505,Z505⟩,⟨Z1326,(zp true [21,31,37] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R Z2101 u120 120),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R u126 (zl 61 1 [60,63,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨Z776,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z776,Z776⟩,⟨Z1527,(R (zp true [25,38,59] [] 0 0 (by decide)) u124 124),Z1527,Z1527⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 59 1 (by decide)),Z172,Z172⟩,⟨Z1098,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u127 127),Z1098,Z1098⟩,⟨Z1780,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1780,Z1780⟩,bk113.2.1.1.1.2.1⟩,⟨⟨Z357,(R (zp true [31,62] [16] 0 0 (by decide)) u127 127),Z357,Z357⟩,⟨Z1198,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1198,Z1198⟩,⟨Z1995,(zp false [3,39,54] [] 0 0 (by decide)),Z1995,Z1995⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,37,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u82 Z1351 82),(zp true [22,25,47] [] 0 0 (by decide)),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2206,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,(m.conC 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,41,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1566 u78 78),(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.2,(zp true [7,47] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1130,(zp true [14,19,22] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1847,(zp false [18,29] [40] 1 0 (by decide)),Z1847,Z1847⟩,bk49.2.2.1.2.2.1⟩,⟨⟨Z387,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z387,Z387⟩,⟨(R u56 Z1221 56),(zp true [19,28,47] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2048,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2048,Z2048⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨(R u92 Z610 92),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1440 92),(R (zp true [22,37,62] [] 0 0 (by decide)) u127 127),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk107.1.2.2.1.1,(zp false [9,23,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z967,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z967,Z967⟩,⟨Z1588,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1588,Z1588⟩,⟨Z2435,(zp false [18,29,54] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 35 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
