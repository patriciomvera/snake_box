import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s42141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114800375) (lf 9298276008120105762874) (lf 57349)) (node (lf 88255274414891845003001860) (lf 3178869) (lf 9003074038853966594068) (lf 88255274414891845003001860)) (node (lf 1107986125593821334) (lf 900812294115098664) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729171) (lf 1144050653250650140) (lf 729171) (lf 729171))) (node (node (lf 9740205152083657170950) (lf 70927023726655) (lf 9445372551661757775880) (lf 9740205152083657170950)) (node (lf 792726454291169416) (lf 107212584484888) (lf 801734195918815274) (lf 792726454291169416)) (node (lf 138551351476396) (lf 1144027564714475598) (lf 138551351476396) (lf 138551351476396)) (node (lf 2097360) (lf 9298086841542593069086) (lf 2097360) (lf 2097360))) (node (node (lf 113811198713999) (lf 3227925) (lf 9445372553860781031436) (lf 113811198713999)) (node (lf 61026049810447) (lf 927848736896958504) (lf 9445777905315035807806) (lf 61026049810447)) (node (lf 614467) (lf 9371729699350954491928) (lf 614467) (lf 614467)) (node (lf 8121032805) (lf 6862999537914772619308) (lf 8121032805) (lf 8121032805))) (node (node (lf 10268893331) (lf 3350935) (lf 792711603501269006) (lf 10268893331)) (node (lf 92487031319405306755432466) (lf 1135017070347386952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14027415749) (lf 954855485616750620) (lf 14027415749) (lf 14027415749)) (node (lf 8657952873) (lf 7084369478396991160372) (lf 8657952873) (lf 8657952873)))) (node (node (node (lf 1597575) (lf 113643749955258445950812216) (lf 9298113886230101524552) (lf 1597575)) (node (lf 56628540203047) (lf 3441021) (lf 792723698129174564) (lf 56628540203047)) (node (lf 31339638497305) (lf 810743600102408238) (lf 31339638497305) (lf 31339638497305)) (node (lf 1630359) (lf 7084324430306089467934) (lf 1630359) (lf 1630359))) (node (node (lf 7379382255801213173892) (lf 1148555360443678910) (lf 7231871349203642138632) (lf 7379382255801213173892)) (node (lf 96218878664843) (lf 1116982327987077144) (lf 882802288551723056) (lf 96218878664843)) (node (lf 69823216705583) (lf 927825091356753944) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925351) (lf 9371720700947792756776) (lf 1925351) (lf 1925351))) (node (node (lf 97316510998665) (lf 3277089) (lf 6494001588452941152268) (lf 97316510998665)) (node (lf 105015105904807) (lf 954870335063883822) (lf 105015105904807) (lf 105015105904807)) (node (lf 14295801989) (lf 9297978751853001097240) (lf 14295801989) (lf 14295801989)) (node (lf 7449976939) (lf 7379562415175108132908) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825410057) (lf 3457353) (lf 6272631656766815633428) (lf 3825410057)) (node (lf 31339638579237) (lf 83572547616792) (lf 31339638579237) (lf 31339638579237)) (node (lf 43435743043599) (lf 900815587817930780) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 9371810779537410097204) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630683653) (lf 8523849851) (lf 116008409301012) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 13087408156) (lf 8707718976887310499876) (lf 8486322024707295297670)) (node (lf 11585104751532957909018) (lf 1116991673299042356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777817) (lf 6862999530218191224862) (lf 1777817) (lf 1777817))) (node (node (lf 13624254603) (lf 17249067201) (lf 8707655911099364409352) (lf 13624254603)) (node (lf 59926403915789) (lf 113260637044764) (lf 9445795912016963928112) (lf 59926403915789)) (node (lf 140200686117023) (lf 9297870665461944008728) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693605) (lf 9371756729744811786280) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3309867) (lf 8707655913298387664908) (lf 12013707411)) (node (lf 3288719405) (lf 864791194952532022) (lf 3288719405) (lf 3288719405)) (node (lf 57729259970569) (lf 9150485864056349065240) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 9298113870836938735660) (lf 1941613) (lf 1941613))) (node (node (lf 12550627475) (lf 3359063) (lf 6494019607249497178132) (lf 12550627475)) (node (lf 12148170901) (lf 92368640737308) (lf 12148170901) (lf 12148170901)) (node (lf 1071970524325265550) (lf 864791188308672540) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528305913909) (lf 9371783759039157452854) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 2617368583) (lf 2072701) (lf 950357389721616432) (lf 2617368583)) (node (lf 57728185999397) (lf 109962102702152) (lf 855775192826708006) (lf 57728185999397)) (node (lf 9224227823600260169882) (lf 1135009370343440442) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 7600896314765679738910) (lf 2056403) (lf 2056403))) (node (node (lf 95117487743109) (lf 3514795) (lf 9002893888271801679880) (lf 95117487743109)) (node (lf 1433647) (lf 864777994370547742) (lf 1062953972912341048) (lf 1433647)) (node (lf 9371806279240076607646) (lf 7084324427007554584600) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7047274535) (lf 9150512894450206359592) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190661) (lf 3408183) (lf 6567707501054132387854) (lf 99516071190661)) (node (lf 106114751766673) (lf 1116999922454822970) (lf 106114751766673) (lf 106114751766673)) (node (lf 128107668971721) (lf 810734797835190300) (lf 128107668971721) (lf 128107668971721)) (node (lf 8523735119) (lf 7084387489496965791790) (lf 8523735119) (lf 8523735119))) (node (node (lf 4362330137) (lf 3424615) (lf 9445534687845413175316) (lf 4362330137)) (node (lf 34638307680295) (lf 810734804009386014) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 1116998268757737500) (lf 1728659) (lf 1728659)) (node (lf 139104664461493) (lf 9372080996614564446262) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 155655) (lf 16577880247) (lf 9298059838636526469184) (lf 155655)) (node (lf 99517145063557) (lf 3375481) (lf 6494001601647080685604) (lf 99517145063557)) (node (lf 31339772813353) (lf 1144006673993547816) (lf 31339772813353) (lf 31339772813353)) (node (lf 974919) (lf 6641584558137745408030) (lf 974919) (lf 974919))) (node (node (lf 92919001325703) (lf 115457138711701987074490430) (lf 7674512142180183867400) (lf 92919001325703)) (node (lf 1044931881915941000) (lf 810737553325326360) (lf 1062942977796014122) (lf 1044931881915941000)) (node (lf 35738356244511) (lf 1135043455203901560) (lf 35738356244511) (lf 35738356244511)) (node (lf 942181) (lf 9298275992726942973982) (lf 942181) (lf 942181))) (node (node (lf 113810124955783) (lf 3408153) (lf 6567707499954620760076) (lf 113810124955783)) (node (lf 61027123585039) (lf 864785690951942188) (lf 9445831948510564352062) (lf 61027123585039)) (node (lf 1613893) (lf 7379508360984463310872) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 9371756731943835041836) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671546515) (lf 3473729) (lf 9445525677347623534606) (lf 10671546515)) (node (lf 133602945179827) (lf 1135020368882270286) (lf 133602945179827) (lf 133602945179827)) (node (lf 13624713357) (lf 810742494416699420) (lf 13624713357) (lf 13624713357)) (node (lf 8657936489) (lf 9297978767246163886132) (lf 8657936489) (lf 8657936489)))) (node (node (node (lf 1335443) (lf 141303956300021) (lf 9298276019115222040654) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 3359103) (lf 8781442902787499622436) (lf 88859811084653856798556166)) (node (lf 66524816023593) (lf 900815592649981998) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385289) (lf 9150359766565317345310) (lf 5973385289) (lf 5973385289))) (node (node (lf 7379454317793767399556) (lf 70927023841345) (lf 9002758780282980319240) (lf 7379454317793767399556)) (node (lf 8633913990596238000266) (lf 1144003925751349272) (lf 1098975073886732336) (lf 8633913990596238000266)) (node (lf 69823216672799) (lf 1143997876691763224) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990891) (lf 7084333443002902364200) (lf 1990891) (lf 1990891))) (node (node (lf 792713258540826760) (lf 3260709) (lf 8560036924712169029644) (lf 792713258540826760)) (node (lf 131404458746027) (lf 878301994975412276) (lf 131404458746027) (lf 131404458746027)) (node (lf 6912811079) (lf 7600896311467144855576) (lf 6912811079) (lf 6912811079)) (node (lf 8255266859) (lf 9298023798844391161900) (lf 8255266859) (lf 8255266859))) (node (node (lf 972861642219094152) (lf 3293515) (lf 7010501419716539875348) (lf 972861642219094152)) (node (lf 64324987412517) (lf 783709907710230552) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929432590) (lf 1135002771930857500) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 9371846808334429126708) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074084997) (lf 8255332411) (lf 950356289807319082) (lf 11074084997)) (node (lf 22542605918217) (lf 107212988088350) (lf 8781695104366632828964) (lf 22542605918217)) (node (lf 12819325107) (lf 864791193677463606) (lf 12819325107) (lf 12819325107)) (node (lf 778333) (lf 9297969747952281223198) (lf 778333) (lf 778333))) (node (node (lf 11476885643) (lf 17249018049) (lf 855758700152291336) (lf 11476885643)) (node (lf 11611234445) (lf 136350381572124) (lf 882803388063350834) (lf 11611234445)) (node (lf 105015911243935) (lf 6641584554839210524696) (lf 105015911243935) (lf 105015911243935)) (node (lf 15906709733) (lf 9297978760649094119464) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3211569) (lf 8781451896792614846476) (lf 1220629)) (node (lf 3288703017) (lf 954863187500105782) (lf 3288703017) (lf 3288703017)) (node (lf 99135754491495030974873608) (lf 9150512885654113337368) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13429788191944845590572) (lf 9372080991117006307372) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10478164980977407000588) (lf 3359067) (lf 9002776801278559600660) (lf 10478164980977407000588)) (node (lf 134702322573461) (lf 100065222246428) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712335) (lf 1135007169977434140) (lf 1712335) (lf 1712335)) (node (lf 112434676557187077582389300) (lf 9150449851752004452406) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 13355786375) (lf 14020102025499227619420) (lf 127550328922168) (lf 13355786375)) (node (lf 57727649128457) (lf 116561319952468) (lf 1098969576328593446) (lf 57727649128457)) (node (lf 12550840493) (lf 954868683783176256) (lf 12550840493) (lf 12550840493)) (node (lf 2056347) (lf 9371783745845017919518) (lf 2056347) (lf 2056347))) (node (node (lf 774698310208405636) (lf 3293449) (lf 9002947931467330224136) (lf 774698310208405636)) (node (lf 61026184060971) (lf 1116999920575774750) (lf 1071971067906097208) (lf 61026184060971)) (node (lf 70922862583865) (lf 9150359763266782461976) (lf 70922862583865) (lf 70922862583865)) (node (lf 108203214782563847118569510) (lf 9372062974519473537064) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 810731505810817156) (lf 3178809) (lf 6125057700878335901710) (lf 810731505810817156)) (node (lf 864788446912544912) (lf 900827140743299136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8560226109437932765320) (lf 900806791724777500) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438094895) (lf 7600923345159537033262) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 319523) (lf 3309929) (lf 1098959680723943444) (lf 319523)) (node (lf 93696104730989123407855654) (lf 900806796556959774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 954873077803057180) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040563618513076) (lf 9150449853951027707962) (lf 9298276040563618513076) (lf 9298276040563618513076))))) (node (node (node (node (lf 1106053) (lf 9372063017957968363702) (lf 9298086860234290741312) (lf 1106053)) (node (lf 125906229436549) (lf 3473785) (lf 8781397866791225835556) (lf 125906229436549)) (node (lf 35737953558553) (lf 837764098355052588) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777875) (lf 7822176178857304195102) (lf 1777875) (lf 1777875))) (node (node (lf 110510650499205) (lf 141304358953151) (lf 9445399573259522048008) (lf 110510650499205)) (node (lf 58827831894059) (lf 864774695634100248) (lf 8781587021274110623786) (lf 58827831894059)) (node (lf 69823350956087) (lf 756688302966538264) (lf 69823350956087) (lf 69823350956087)) (node (lf 843843) (lf 6641602578033813061672) (lf 843843) (lf 843843))) (node (node (lf 7600842271574581174410) (lf 3391773) (lf 6125057699778824273932) (lf 7600842271574581174410)) (node (lf 97318524510351) (lf 1116999921515298860) (lf 9445777915210640457808) (lf 97318524510351)) (node (lf 97926681115941660810297348) (lf 9297969744653746339864) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835899561) (lf 9297978762848117375020) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12282159239) (lf 3195205) (lf 1098956382189060110) (lf 12282159239)) (node (lf 133603213631667) (lf 1144030864524427348) (lf 133603213631667) (lf 133603213631667)) (node (lf 15906513037) (lf 927836086473162780) (lf 15906513037) (lf 15906513037)) (node (lf 8657903697) (lf 7822257255745224917044) (lf 8657903697) (lf 8657903697)))) (node (node (node (lf 872488965) (lf 136905641238745) (lf 9372081032898448162936) (lf 872488965)) (node (lf 100616656707719) (lf 3473791) (lf 9002812838871671652388) (lf 100616656707719)) (node (lf 94300641436780481776877608) (lf 1135002773273673774) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 5973286937) (lf 6715398556030482104350) (lf 5973286937) (lf 5973286937))) (node (node (lf 2885787659) (lf 8658067577) (lf 7674611221371986198536) (lf 2885787659)) (node (lf 26941055131661) (lf 94568939094044) (lf 8707718983484380266544) (lf 26941055131661)) (node (lf 106115691405495) (lf 6641539518842936737816) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990819) (lf 6715425583125804515368) (lf 1990819) (lf 1990819))) (node (node (lf 936845489248256136) (lf 3211559) (lf 6494019602851450667020) (lf 936845489248256136)) (node (lf 131403384938639) (lf 864790088998453300) (lf 131403384938639) (lf 131403384938639)) (node (lf 8486430125394151096454) (lf 9371783742546483036184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 9150485875051465343020) (lf 15906726091) (lf 15906726091))) (node (node (lf 118757524668552) (lf 3457359) (lf 9445471637450629873684) (lf 118757524668552)) (node (lf 64325255864341) (lf 864774701003046936) (lf 64325255864341) (lf 64325255864341)) (node (lf 131405666967695) (lf 864790088797028380) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 9371900851529957670964) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221601413) (lf 16980599019) (lf 950367284923760682) (lf 13221601413)) (node (lf 57727649128487) (lf 98966986424372) (lf 6567833615037838524454) (lf 57727649128487)) (node (lf 12550824107) (lf 1116992772810670134) (lf 12550824107) (lf 12550824107)) (node (lf 761883) (lf 7379517371482252951582) (lf 761883) (lf 761883))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 1062924286098341896) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 139648916504604) (lf 1153019369732112434) (lf 97318390243469)) (node (lf 140200551833775) (lf 7822176175558769311768) (lf 140200551833775) (lf 140200551833775)) (node (lf 16443613413) (lf 9150422822457658785832) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801187861) (lf 3195187) (lf 1098955282677432332) (lf 46732801187861)) (node (lf 97318524526761) (lf 1135014320695902262) (lf 97318524526761) (lf 97318524526761)) (node (lf 128106595147973) (lf 9298113859841822457880) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484325) (lf 7822230230848925761582) (lf 16980484325) (lf 16980484325))) (node (node (lf 105014032031887) (lf 3539291) (lf 8560081965106489327636) (lf 105014032031887)) (node (lf 134702322458773) (lf 113259361976348) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712273) (lf 927843783054671900) (lf 1712273) (lf 1712273)) (node (lf 136905641320661) (lf 9298059833138968330294) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 13356032135) (lf 17249050875) (lf 1044939574134595646) (lf 13356032135)) (node (lf 128104447402149) (lf 138549405024380) (lf 8781695105466144456742) (lf 128104447402149)) (node (lf 16980123829) (lf 927851484065415240) (lf 16980123829) (lf 16980123829)) (node (lf 8389369885) (lf 9150449838557864919070) (lf 8389369885) (lf 8389369885))) (node (node (lf 9961448981879698046982) (lf 3244301) (lf 6051171644292049518604) (lf 9961448981879698046982)) (node (lf 34637904994319) (lf 1144001175226966046) (lf 1099005860212703288) (lf 34637904994319)) (node (lf 8657575993) (lf 6715398552731947221016) (lf 8657575993) (lf 8657575993)) (node (lf 15638257831) (lf 6862972516317008347180) (lf 15638257831) (lf 15638257831))) (node (node (lf 954862087049461892) (lf 3359035) (lf 7010501416418004992014) (lf 954862087049461892)) (node (lf 32439284441139) (lf 954870336271843392) (lf 32439284441139) (lf 32439284441139)) (node (lf 1663051) (lf 1134993975837704220) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983758) (lf 9371810776238875213870) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1368227) (lf 3309933) (lf 9002866873271107174420) (lf 1368227)) (node (lf 93696104730988573316399126) (lf 1134993977180651550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 954876376337989660) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298276040562678857908) (lf 7822320309438543102010) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 1597573) (lf 66528306077753) (lf 9371900858127027437632) (lf 1597573)) (node (lf 8412526037914533249156) (lf 3219847) (lf 7010528450110397169700) (lf 8412526037914533249156)) (node (lf 66524279136281) (lf 954857688666898476) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 6420241643651337650206) (lf 1728711) (lf 1728711))) (node (node (lf 92919001391241) (lf 1153061709118619886) (lf 6494001586253917896712) (lf 92919001391241)) (node (lf 90068884478223274941366282) (lf 900827138058944536) (lf 7010564485504485965872) (lf 90068884478223274941366282)) (node (lf 34638576148527) (lf 819738698689249304) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925349) (lf 7379472340983537303592) (lf 1925349) (lf 1925349))) (node (node (lf 114908697059469) (lf 3359007) (lf 738667308461096972) (lf 114908697059469)) (node (lf 131403519221927) (lf 837765199141748782) (lf 131403519221927) (lf 131403519221927)) (node (lf 13490495621) (lf 7379517368183718068248) (lf 13490495621) (lf 13490495621)) (node (lf 9150634525732254580904) (lf 7822257251347178405932) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 31337759301641) (lf 3342661) (lf 8781713106670514438158) (lf 31337759301641)) (node (lf 8929043885775664726162) (lf 1144050655733727352) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 129756332376204) (lf 1144008871808172060) (lf 129756332376204) (lf 129756332376204)) (node (lf 13577380159482921549872) (lf 7600923348458071916596) (lf 13577380159482921549872) (lf 13577380159482921549872)))) (node (node (node (lf 1409392645) (lf 1121531563521933528) (lf 1071972718918615048) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 107212585435160) (lf 1062939679261130788) (lf 6715398561535624495238)) (node (lf 1531963) (lf 864790094165835828) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 9150368773764572102686) (lf 16711885013) (lf 16711885013))) (node (node (lf 5033517067) (lf 17249067261) (lf 7010555456314998652936) (lf 5033517067)) (node (lf 59926403964941) (lf 107214866432028) (lf 8781695110963702595632) (lf 59926403964941)) (node (lf 106115691372703) (lf 7379409281792660979736) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258181) (lf 7600869298665473605672) (lf 7047258181) (lf 7047258181))) (node (node (lf 3422740499) (lf 3162411) (lf 6567833600744187363340) (lf 3422740499)) (node (lf 8781442908838841073806) (lf 1144013272338382900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 40136939708425) (lf 9150449835259330035736) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 9150512896649229615148) (lf 16040943787) (lf 16040943787))) (node (node (lf 3959676955) (lf 3424597) (lf 8560036929110215540756) (lf 3959676955)) (node (lf 11363716797751741530132) (lf 1116976280136253464) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1071971074416656582) (lf 1116991671687872540) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727329415221) (lf 7084387493895012302902) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 7231862348606289805445) (lf 17114816699) (lf 1062965521945559082) (lf 7231862348606289805445)) (node (lf 31339370061861) (lf 107214867136570) (lf 8707655927592038826022) (lf 31339370061861)) (node (lf 16845856939) (lf 900822189719748666) (lf 16845856939) (lf 16845856939)) (node (lf 614427) (lf 9297978755151535980574) (lf 614427) (lf 614427))) (node (node (lf 1206988891270258692) (lf 3293443) (lf 8781505937789120135176) (lf 1206988891270258692)) (node (lf 11611185293) (lf 878301993499017246) (lf 9445588747533616136242) (lf 11611185293)) (node (lf 9371810785588751548590) (lf 6420241640352802766872) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16443547813) (lf 9150449844055423057960) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840616371656237060) (lf 3424565) (lf 8781713105571002810380) (lf 83418980840616371656237060)) (node (lf 97318524493969) (lf 900827140340645946) (lf 97318524493969) (lf 97318524493969)) (node (lf 128107132035269) (lf 9372080980121890029592) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930598572) (lf 7084369475098456277038) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 104464276177038) (lf 3195235) (lf 9445525680646158417940) (lf 104464276177038)) (node (lf 31339772796967) (lf 139647641436188) (lf 31339772796967) (lf 31339772796967)) (node (lf 942163) (lf 1144016568389681180) (lf 942163) (lf 942163)) (node (lf 139104933028021) (lf 9298113876334496874550) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 40134926082057) (lf 17249050861) (lf 6493884492663606050824) (lf 40134926082057)) (node (lf 97318121808009) (lf 139648916652158) (lf 792726996664057898) (lf 97318121808009)) (node (lf 1135012671697354924) (lf 1144024266179592264) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 17248755921) (lf 7822320294045380313118) (lf 17248755921) (lf 17248755921))) (node (node (lf 87420906365063) (lf 3244303) (lf 639588116658765836) (lf 87420906365063)) (node (lf 25841409253391) (lf 810740302842593320) (lf 1153055653616320568) (lf 25841409253391)) (node (lf 141300197744817) (lf 7600842268271616311320) (lf 141300197744817) (lf 141300197744817)) (node (lf 15503777959) (lf 9150368781461153497132) (lf 15503777959) (lf 15503777959))) (node (node (lf 3691192343) (lf 3522875) (lf 747675607227482126) (lf 3691192343)) (node (lf 63225878470707) (lf 1135014321366990912) (lf 63225878470707) (lf 63225878470707)) (node (lf 1695947) (lf 819747494782369820) (lf 1695947) (lf 1695947)) (node (lf 1144045712428351662) (lf 9298113871936450363438) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 55528894308389) (lf 3457393) (lf 9002947938064399990804) (lf 55528894308389)) (node (lf 135801968418983) (lf 810740301567524904) (lf 135801968418983) (lf 135801968418983)) (node (lf 972894631594852500) (lf 1117009263874179100) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 9298086856935755857978) (lf 8121147495) (lf 8121147495)))))) (node (node (node (node (node (lf 155653) (lf 16712130791) (lf 9372062984415078187066) (lf 155653)) (node (lf 88255274414894044026257412) (lf 3195253) (lf 9003083046053221351444) (lf 88255274414894044026257412)) (node (lf 1107989974220062870) (lf 954855489643642920) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778329) (lf 1144052852273938460) (lf 778329) (lf 778329))) (node (node (lf 9740205152083657170948) (lf 115457138711704186634747998) (lf 6124985639985762959368) (lf 9740205152083657170948)) (node (lf 1044931881915957412) (lf 734173610880778264) (lf 855777391849963562) (lf 1044931881915957412)) (node (lf 1564735) (lf 1117009265485086804) (lf 1564735) (lf 1564735)) (node (lf 17181638864) (lf 9150539910550412492830) (lf 17181638864) (lf 17181638864))) (node (node (lf 96217938911371) (lf 3277077) (lf 6051198665889813790732) (lf 96217938911371)) (node (lf 34637770711055) (lf 810742495423397932) (lf 8781713133058793504830) (lf 34637770711055)) (node (lf 1614019) (lf 6715425574329711493144) (lf 1614019) (lf 1614019)) (node (lf 8121032777) (lf 7084360466799689891884) (lf 8121032777) (lf 8121032777))) (node (node (lf 10671562903) (lf 3375425) (lf 7010555459613533536270) (lf 10671562903)) (node (lf 92487031319406406267060242) (lf 1144024269602144328) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 15906513099) (lf 1116985074618007580) (lf 15906513099) (lf 15906513099)) (node (lf 7449944145) (lf 7600878312461798129716) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 1204363) (lf 113643491687329514818043960) (lf 9371900862525073948744) (lf 1204363)) (node (lf 56628540137479) (lf 3473789) (lf 7010555471708161441828) (lf 56628540137479)) (node (lf 66524279119913) (lf 819750799357165614) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023575) (lf 7379472335485979164702) (lf 2023575) (lf 2023575))) (node (node (lf 7379454313395251101828) (lf 2105473) (lf 7674593206973476683784) (lf 7379454313395251101828)) (node (lf 6862972516324592599178) (lf 1116999920173121560) (lf 1044931877552980016) (lf 6862972516324592599178)) (node (lf 69823216705567) (lf 954846689523630104) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 6641611585233067819048) (lf 1990887) (lf 1990887))) (node (node (lf 114908697043081) (lf 3178789) (lf 6567788564747913576460) (lf 114908697043081)) (node (lf 96218744414351) (lf 1116988376039227438) (lf 96218744414351) (lf 96218744414351)) (node (lf 8412670170696942895236) (lf 9371765728147973521432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742795) (lf 7600923344060025405484) (lf 7315742795) (lf 7315742795))) (node (node (lf 5973155865) (lf 3490121) (lf 6493992585651732906004) (lf 5973155865)) (node (lf 31339638579221) (lf 711652313672171544) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929465414) (lf 927837185984806940) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679219) (lf 7822320306140008218676) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630814725) (lf 8389615723) (lf 950352990869733412) (lf 4630814725)) (node (lf 1384489) (lf 86871082557470) (lf 8781505953182282924068) (lf 1384489)) (node (lf 11585104751532957843482) (lf 1135006071808557108) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711885001) (lf 7084360459103108497438) (lf 16711885001) (lf 16711885001))) (node (node (lf 10403045515) (lf 17249050873) (lf 9002803816279254106120) (lf 10403045515)) (node (lf 11879686315) (lf 113262784528412) (lf 9003083061446384140336) (lf 11879686315)) (node (lf 105015911309487) (lf 9371657641756916432920) (lf 105015911309487) (lf 105015911309487)) (node (lf 7852564549) (lf 6863008542915004121128) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3326251) (lf 8781442889593360089100) (lf 12013723795)) (node (lf 35737416622121) (lf 878307492667850806) (lf 35737416622121) (lf 35737416622121)) (node (lf 57729796874249) (lf 9298059816646293913624) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389501035) (lf 9371900847131911159852) (lf 8389501035) (lf 8389501035))) (node (node (lf 12550627467) (lf 3424599) (lf 765693304271880212) (lf 12550627467)) (node (lf 16443154611) (lf 94567664025628) (lf 16443154611) (lf 16443154611)) (node (lf 1712209) (lf 900819985864507420) (lf 1712209) (lf 1712209)) (node (lf 68727329300565) (lf 7379562420672666271798) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 9597689991) (lf 70926889558125) (lf 116010288349232) (lf 9597689991)) (node (lf 57727112224777) (lf 109964250185800) (lf 882796790993584166) (lf 57727112224777)) (node (lf 12953542837) (lf 1144016569598197818) (lf 12953542837) (lf 12953542837)) (node (lf 1728667) (lf 7822257243650597011486) (lf 1728667) (lf 1728667))) (node (node (lf 9731940485) (lf 3547567) (lf 8560226073697495678984) (lf 9731940485)) (node (lf 26941189349415) (lf 878307491057238046) (lf 1098982770468175928) (lf 26941189349415)) (node (lf 1581121) (lf 7379472332187444281368) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 9150539916047970631720) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235077) (lf 3424567) (lf 666610813934665742) (lf 117108257235077)) (node (lf 106114751733905) (lf 1135014320964337722) (lf 106114751733905) (lf 106114751733905)) (node (lf 128107132035209) (lf 819741997224149020) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523735087) (lf 7600896323561772761134) (lf 8523735087) (lf 8523735087))) (node (node (lf 4362313753) (lf 3178857) (lf 855765297222058004) (lf 4362313753)) (node (lf 34638307680279) (lf 819742003264143390) (lf 34638307680279) (lf 34638307680279)) (node (lf 1744981) (lf 1135012667535654940) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 7379562422871689527354) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 155659) (lf 17114783975) (lf 9371846814931498893376) (lf 155659)) (node (lf 125906229469349) (lf 3408249) (lf 747687701855387684) (lf 125906229469349)) (node (lf 31339772813337) (lf 783720902826508332) (lf 31339772813337) (lf 31339772813337)) (node (lf 581655) (lf 6715371534432717832222) (lf 581655) (lf 581655))) (node (node (lf 110511187370119) (lf 115457101795695841518534718) (lf 8707529810309797806088) (lf 110511187370119)) (node (lf 1400875) (lf 819744752580083736) (lf 1153014971685601322) (lf 1400875)) (node (lf 69823350956091) (lf 1144050654458658936) (lf 69823350956091) (lf 69823350956091)) (node (lf 827459) (lf 9372062969021915398174) (lf 827459) (lf 827459))) (node (node (lf 113811198828687) (lf 3490073) (lf 7010429357724455305228) (lf 113811198828687)) (node (lf 91277957943850287122137102) (lf 878307491996762156) (lf 9445777908613570691140) (lf 91277957943850287122137102)) (node (lf 55531042054213) (lf 7600869289869380583448) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807751456828358694338600) (lf 6863008545114027376684) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12282159251) (lf 3522881) (lf 801718802756026382) (lf 12282159251)) (node (lf 102816485367955) (lf 1144027568137027662) (lf 102816485367955) (lf 102816485367955)) (node (lf 15906463885) (lf 819749693805658140) (lf 15906463885) (lf 15906463885)) (node (lf 7315726417) (lf 9371765743541136310324) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 1597587) (lf 136905775554793) (lf 9298276022413756923988) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 3383707) (lf 9445525689442251440164) (lf 88859811120682653817520134)) (node (lf 66524816023577) (lf 927837190414254126) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901717) (lf 9297933719155262193694) (lf 8120901717) (lf 8120901717))) (node (node (lf 1138699) (lf 8658083961) (lf 6494019600652427411464) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1144021517937393688) (lf 1153018270220484656) (lf 8633913991695749628042)) (node (lf 69823216607263) (lf 6198817661073102192664) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925315) (lf 9150368779262130241576) (lf 1925315) (lf 1925315))) (node (node (lf 936828446616682632) (lf 3309861) (lf 8707610877302113878028) (lf 936828446616682632)) (node (lf 131403384971407) (lf 878304193998700596) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893181639) (lf 7822257240352062128152) (lf 13893181639) (lf 13893181639)) (node (lf 7181262891) (lf 9371810775139363586092) (lf 7181262891) (lf 7181262891))) (node (node (lf 118757524684948) (lf 3359055) (lf 8707601874500905631764) (lf 118757524684948)) (node (lf 64324987412501) (lf 810731505474502680) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858300559) (lf 1144009971319816220) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 9150512901047276126260) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221568645) (lf 8255266875) (lf 950357389318963242) (lf 13221568645)) (node (lf 57727112241189) (lf 94568939913260) (lf 8781713118765142343716) (lf 57727112241189)) (node (lf 12819325099) (lf 900819990696493110) (lf 12819325099) (lf 12819325099)) (node (lf 761939) (lf 9371756724247253647390) (lf 761939) (lf 761939))) (node (node (lf 13624500363) (lf 1157564759124410560) (lf 882780298319167496) (lf 13624500363)) (node (lf 15906218155) (lf 136352529055772) (lf 1044932977064607794) (lf 15906218155)) (node (lf 140200551866543) (lf 6715371531134182948888) (lf 140200551866543) (lf 140200551866543)) (node (lf 16443580645) (lf 9371765736944066543656) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004497941) (lf 3244337) (lf 1044912086343680012) (lf 29139004497941)) (node (lf 4362477613) (lf 954870335600754742) (lf 4362477613) (lf 4362477613)) (node (lf 99135754527523827993837576) (lf 9298086838244058185752) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16980484331) (lf 6715425586424339398702) (lf 16980484331) (lf 16980484331))) (node (node (lf 1302559) (lf 3391835) (lf 6567833605142233874452) (lf 1302559)) (node (lf 12148056213) (lf 102264245534748) (lf 12148056213) (lf 12148056213)) (node (lf 14027448521) (lf 1144014369366392860) (lf 14027448521) (lf 14027448521)) (node (lf 112434528969722038816768052) (lf 9298023804341949300790) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 11208351879) (lf 14020102025499227553884) (lf 130849266360376) (lf 11208351879)) (node (lf 57728185999369) (lf 136350381768824) (lf 8707718977986822127654) (lf 57728185999369)) (node (lf 16980074677) (lf 1116998270368809024) (lf 16980074677) (lf 16980074677)) (node (lf 137453047988378) (lf 7379562407478526738462) (lf 137453047988378) (lf 137453047988378))) (node (node (lf 1171471) (lf 3326217) (lf 9445669789237164769288) (lf 1171471)) (node (lf 34637904994343) (lf 1134996726899245086) (lf 1098992666072973368) (lf 34637904994343)) (node (lf 4362592305) (lf 9297933715856727310360) (lf 4362592305) (lf 4362592305)) (node (lf 16040927463) (lf 9372080988917983051816) (lf 16040927463) (lf 16040927463))) (node (node (lf 954846693886673028) (lf 3211577) (lf 6493992582353198022670) (lf 954846693886673028)) (node (lf 864788446912512144) (lf 927847087293972544) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8560262138234951729288) (lf 927828389891653660) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773485231) (lf 7822284274044454305838) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 352291) (lf 3342697) (lf 1153002877057695764) (lf 352291)) (node (lf 93696104730989123407855638) (lf 927828394321231902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 1117002666804314140) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618382004) (lf 9298023806540972556346) (lf 9298276040563618382004) (lf 9298276040563618382004))))) (node (node (node (node (lf 1138821) (lf 2039929) (lf 9371873836529263165504) (lf 1138821)) (node (lf 6641602578041397330052) (lf 3506553) (lf 9445480653445977653284) (lf 6641602578041397330052)) (node (lf 66524816023607) (lf 864785696119324716) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 9150341752166807830558) (lf 1777863) (lf 1777863))) (node (node (lf 92919001325701) (lf 141304358887615) (lf 7674584199774221926408) (lf 92919001325701)) (node (lf 58827831861259) (lf 864774695835664408) (lf 8781695107665167712298) (lf 58827831861259)) (node (lf 35738356146207) (lf 774702701744455704) (lf 35738356146207) (lf 35738356146207)) (node (lf 942187) (lf 6715389554328785485864) (lf 942187) (lf 942187))) (node (node (lf 7600842271574581174406) (lf 3440925) (lf 6272631652368769122316) (lf 7600842271574581174406)) (node (lf 131403519221931) (lf 1144008874291871788) (lf 9445804950002544263272) (lf 131403519221931)) (node (lf 11953940565910645915652) (lf 9371756720948718764056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129425608) (lf 9371765739143089799212) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1253401) (lf 3227973) (lf 8781505941087655018510) (lf 1253401)) (node (lf 133602945163411) (lf 1144030866671910996) (lf 133602945163411) (lf 133602945163411)) (node (lf 15906414733) (lf 954857684640038940) (lf 15906414733) (lf 15906414733)) (node (lf 8657903665) (lf 9297996781644673400884) (lf 8657903665) (lf 8657903665)))) (node (node (node (lf 1409359877) (lf 9445854497302812360920) (lf 116009886015530) (lf 1409359877)) (node (lf 127005875314855) (lf 3506559) (lf 9445534696641506197540) (lf 127005875314855)) (node (lf 94300641405253634983526424) (lf 1144009972528431150) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8120901657) (lf 6862972508620426952734) (lf 8120901657) (lf 8120901657))) (node (node (lf 5033271307) (lf 70926889590849) (lf 8781415865796572561416) (lf 5033271307)) (node (lf 59926672416811) (lf 107213926793244) (lf 8781505959779352690736) (lf 59926672416811)) (node (lf 106115691405471) (lf 6715326495137909162008) (lf 106115691405471) (lf 106115691405471)) (node (lf 8929278100447367282850) (lf 6862999535715749363752) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936845489248239752) (lf 3227943) (lf 765688906225369100) (lf 936845489248239752)) (node (lf 131404458745999) (lf 927848737702264884) (lf 131404458745999) (lf 131404458745999)) (node (lf 1646665) (lf 7379562404179991855128) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 9298059827641410191404) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269787) (lf 3490127) (lf 6494001592850987663380) (lf 1269787)) (node (lf 64324987297813) (lf 900803498022076440) (lf 64324987297813) (lf 64324987297813)) (node (lf 113813078204559) (lf 900818886352863260) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159701) (lf 9298276004821570879540) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 11074183301) (lf 16980598971) (lf 950373881993625642) (lf 11074183301)) (node (lf 31338833174537) (lf 100066498052150) (lf 792724797640802342) (lf 31338833174537)) (node (lf 12550824091) (lf 1135007171320184886) (lf 12550824091) (lf 12550824091)) (node (lf 680011) (lf 7600878300367170224158) (lf 680011) (lf 680011))) (node (node (lf 1206980094170578948) (lf 3227907) (lf 1098953083654176776) (lf 1206980094170578948)) (node (lf 130304007577765) (lf 139651063988252) (lf 8707718984583891894322) (lf 130304007577765)) (node (lf 140200551833759) (lf 9150341748868272947224) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906676933) (lf 9297996775047603634216) (lf 15906676933) (lf 15906676933))) (node (node (lf 83417800140907063963435012) (lf 3227955) (lf 8707718963693170966540) (lf 83417800140907063963435012)) (node (lf 106114751783085) (lf 1144021519950659638) (lf 106114751783085) (lf 106114751783085)) (node (lf 110514274869385) (lf 9371900836136794882072) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 9150395804158429397038) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87421510402190) (lf 3318163) (lf 8707655917696434176020) (lf 87421510402190)) (node (lf 1098977826827436180) (lf 116557896908828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14027399313) (lf 954865381221548060) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576213) (lf 9371846809433940754486) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 7305658333200028598407) (lf 16980599021) (lf 1071984262045827155) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 138548129792067) (lf 8781713119864653971494) (lf 97318121824393)) (node (lf 16980123821) (lf 954873081829687368) (lf 16980123821) (lf 16980123821)) (node (lf 778319) (lf 9298023791147809767454) (lf 778319) (lf 778319))) (node (node (lf 87420906365067) (lf 3260685) (lf 6124958620587021942796) (lf 87420906365067)) (node (lf 61027123601455) (lf 1144021518340046878) (lf 1153049056546455608) (lf 61027123601455)) (node (lf 11806492703664705568816) (lf 6862972505321892069400) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040911047) (lf 7084333445201925619756) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087250813060) (lf 3391803) (lf 8560027918612425900046) (lf 954862087250813060)) (node (lf 30240126951443) (lf 1116998271643877440) (lf 30240126951443) (lf 30240126951443)) (node (lf 7181295691) (lf 1144001175226662940) (lf 7181295691) (lf 7181295691)) (node (lf 1144045712696983726) (lf 9371846805035894243374) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1400995) (lf 3285391) (lf 9445588731040941719572) (lf 1400995)) (node (lf 105015642841255) (lf 1144001176435408926) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704738771093) (lf 1117005965339246620) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 9150485882748046737466) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138823) (lf 70926621024313) (lf 9298276011418640646208) (lf 1138823)) (node (lf 8412526040113556504708) (lf 3375485) (lf 8707628904894762926116) (lf 8412526040113556504708)) (node (lf 35737953542185) (lf 1116987275252531244) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023635) (lf 6641602572536254922782) (lf 2023635) (lf 2023635))) (node (node (lf 110512261177481) (lf 1153061709118619838) (lf 6567788562548890320904) (lf 110512261177481)) (node (lf 90068884532266470469812234) (lf 927848735823216664) (lf 8707664940288851722288) (lf 90068884532266470469812234)) (node (lf 34638576148511) (lf 837753097467166744) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990885) (lf 7822194198753371848744) (lf 1990885) (lf 1990885))) (node (node (lf 97316511015049) (lf 3473695) (lf 7010501415318493364236) (lf 97316511015049)) (node (lf 105015240155279) (lf 878304193596047406) (lf 105015240155279) (lf 105015240155279)) (node (lf 125908377215173) (lf 7600878297068635340824) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129196200) (lf 9150422824656682041388) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1677893641) (lf 3375433) (lf 9445804900524521013262) (lf 1677893641)) (node (lf 8929061900174174208146) (lf 1144050657881211000) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 129755929673868) (lf 810743593928343580) (lf 129755929673868) (lf 129755929673868)) (node (lf 13577380159482921353264) (lf 7822284277342989189172) (lf 13577380159482921353264) (lf 13577380159482921353264)))) (node (node (node (lf 2483134469) (lf 1153058410315186392) (lf 950352989259120652) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 9663963164) (lf 1071946878650089508) (lf 8486322024707362447522)) (node (lf 34638576115755) (lf 900818891184865332) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 9297942726354516951070) (lf 14564368537) (lf 14564368537))) (node (node (lf 9597722763) (lf 141304359002305) (lf 7231916385199915925512) (lf 9597722763)) (node (lf 26941055082509) (lf 107215269134364) (lf 9003056039848619868208) (lf 26941055082509)) (node (lf 140200686117047) (lf 7600770210677578252312) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258149) (lf 7822230227550390878248) (lf 7047258149) (lf 7047258149))) (node (node (lf 3422773267) (lf 3195179) (lf 792710503989641228) (lf 3422773267)) (node (lf 8781505959783715618958) (lf 1144021519816441908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 57729259986953) (lf 9298023787849274884120) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 9298086849239174463532) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671579283) (lf 3473749) (lf 8707610881700160389140) (lf 10671579283)) (node (lf 11363716796102272647188) (lf 1134990678645768216) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 936862535504150670) (lf 1135006070465789980) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727597867093) (lf 7822257256844736544822) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1105927) (lf 16846315707) (lf 1071972721200316458) (lf 1105927)) (node (lf 26940786647049) (lf 105564056191040) (lf 9002803832771928522790) (lf 26940786647049)) (node (lf 105015911276715) (lf 927843787484020794) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 9371765731446508404766) (lf 1007643) (lf 1007643))) (node (node (lf 95117487743115) (lf 3318163) (lf 9445588724443871952904) (lf 95117487743115)) (node (lf 15906218149) (lf 878304192522305566) (lf 8781587025672157134898) (lf 15906218149)) (node (lf 9371810785588751548574) (lf 6641602569237720039448) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15369543845) (lf 9298023796645367906344) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 3506485) (lf 6051198666989325418510) (lf 99516071190675)) (node (lf 106114751783057) (lf 927848738104918074) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912455598217) (lf 756691601501437980) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 7822239238048180518958) (lf 1957999) (lf 1957999))) (node (node (lf 855771350710796430) (lf 3228003) (lf 801722101290909716) (lf 855771350710796430)) (node (lf 31339772796951) (lf 756691608480841758) (lf 31339772796951) (lf 31339772796951)) (node (lf 1745107) (lf 900825483422728220) (lf 1745107) (lf 1745107)) (node (lf 136905641205973) (lf 9371900852629469298742) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 9740061028098481635332) (lf 16980549869) (lf 630578718380752904) (lf 9740061028098481635332)) (node (lf 128104984289445) (lf 139647641436227) (lf 7010555475006696325162) (lf 128104984289445)) (node (lf 138551351525556) (lf 954876380364570702) (lf 138551351525556) (lf 138551351525556)) (node (lf 17181638864) (lf 9150485867354883948574) (lf 17181638864) (lf 17181638864))) (node (node (lf 96216999387271) (lf 3260687) (lf 7010402336126691033100) (lf 96216999387271)) (node (lf 61026049810471) (lf 810740296400142376) (lf 8781587032269226901566) (lf 61026049810471)) (node (lf 17248559281) (lf 7822203197156533583896) (lf 17248559281) (lf 17248559281)) (node (lf 1908841) (lf 9297942734051098345516) (lf 1908841) (lf 1908841))) (node (node (lf 3691175955) (lf 3211583) (lf 8707610878401625505806) (lf 3691175955)) (node (lf 92484965266054652776169490) (lf 1144019869408149568) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1925323) (lf 837761893560287260) (lf 1925323) (lf 1925323)) (node (lf 7449976937) (lf 9298276001523035996206) (lf 7449976937) (lf 7449976937))) (node (node (lf 88253503491431971867082756) (lf 3482023) (lf 9003056024455457079316) (lf 88253503491431971867082756)) (node (lf 855784546461073558) (lf 819747500822282280) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1098997070630109332) (lf 1135023662652096540) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147447) (lf 9150539925943575281722) (lf 8121147447) (lf 8121147447)))))) (node (node (node (node (node (lf 548869) (lf 16712130743) (lf 7822320312737077985344) (lf 548869)) (node (lf 99517413531813) (lf 3277173) (lf 9445804903823055896596) (lf 99517413531813)) (node (lf 9076653868811560468630) (lf 1116985076229275688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 6346436652957855711262) (lf 974937) (lf 974937))) (node (node (lf 84122371432583) (lf 115457138711704186634616894) (lf 6493920521460625080328) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 878288798956634136) (lf 936842186350592042) (lf 1044928033423917192)) (node (lf 35738356244535) (lf 1135023663994601556) (lf 35738356244535) (lf 35738356244535)) (node (lf 843877) (lf 9298113863140357341214) (lf 843877) (lf 843877))) (node (node (lf 113810124955787) (lf 3293461) (lf 6124985642184786214924) (lf 113810124955787)) (node (lf 61027123585063) (lf 864785690750451747) (lf 9445795919713545322558) (lf 61027123585063)) (node (lf 1630403) (lf 6862999526919656341528) (lf 1630403) (lf 1630403)) (node (lf 8121032745) (lf 7822230229749414133804) (lf 8121032745) (lf 8121032745))) (node (node (lf 10268893319) (lf 3408193) (lf 8707655914397899292686) (lf 10268893319)) (node (lf 102816619602099) (lf 954876383787122766) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027415693) (lf 1134999473395925020) (lf 14027415693) (lf 14027415693)) (node (lf 7449944113) (lf 7822239241346715402292) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 1335435) (lf 113643749955258445145505848) (lf 9372081006510169096264) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 3506557) (lf 8560081973902582349860) (lf 88858040197222780681601030)) (node (lf 66524279119897) (lf 837765197866680366) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108004269683425430) (lf 7600833264370896437278) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 7379454317793297612932) (lf 70927023841401) (lf 8560036922513145774088) (lf 7379454317793297612932)) (node (lf 8633913991695816810658) (lf 1134996726496591896) (lf 1062946276330897456) (lf 8633913991695816810658)) (node (lf 34638307647519) (lf 1116976278524887064) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 6715398561528040243240) (lf 1892547) (lf 1892547))) (node (node (lf 114910844559501) (lf 3195173) (lf 747674507715854348) (lf 114910844559501)) (node (lf 131403384971431) (lf 1135014320159031342) (lf 131403384971431) (lf 131403384971431)) (node (lf 1630279) (lf 7084387477402337886232) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 7822284272944942678060) (lf 7315742763) (lf 7315742763))) (node (node (lf 84628054252196339615170568) (lf 3539273) (lf 6567779561946705330196) (lf 84628054252196339615170568)) (node (lf 64325255864371) (lf 756688309945958424) (lf 64325255864371) (lf 64325255864371)) (node (lf 100948774286038799349235726) (lf 954858784151683100) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111830139851395719213236274) (lf 9150485879449511854132) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 9463472261) (lf 8389615675) (lf 950352991003951142) (lf 9463472261)) (node (lf 26940786663461) (lf 89620802043934) (lf 9002866882067200196644) (lf 26940786663461)) (node (lf 11585104749883086422042) (lf 1144013271063314484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564270233) (lf 7822230222052832739358) (lf 14564270233) (lf 14564270233))) (node (node (lf 11476787339) (lf 141304224751809) (lf 9445525674049088651272) (lf 11476787339)) (node (lf 130304007577771) (lf 116559171977244) (lf 9445804919216218685488) (lf 130304007577771)) (node (lf 105015911309471) (lf 6346436649659320827928) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852564517) (lf 7084369471799921393704) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013756563) (lf 3457327) (lf 9445525676248111906828) (lf 12013756563)) (node (lf 3288719401) (lf 900827140072210486) (lf 3288719401) (lf 3288719401)) (node (lf 99135754527527676485877828) (lf 9371846792941266337816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8389501029) (lf 9298276000423524368428) (lf 8389501029) (lf 8389501029))) (node (node (lf 837756402512576650) (lf 3473751) (lf 7010528441314304147476) (lf 837756402512576650)) (node (lf 99517816152213) (lf 95667175669788) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 954863182198259740) (lf 5436465225) (lf 5436465225)) (node (lf 68727329300533) (lf 7600923349557583544374) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 10134560903) (lf 114852675792889672658419804) (lf 1071972721602969648) (lf 10134560903)) (node (lf 31339370061833) (lf 113262785069134) (lf 1044926379994841126) (lf 31339370061833)) (node (lf 12953542829) (lf 900825488254632000) (lf 12953542829) (lf 12953542829)) (node (lf 2056395) (lf 9150422816960100646942) (lf 2056395) (lf 2056395))) (node (node (lf 11611021453) (lf 3178761) (lf 8707800026287440527368) (lf 11611021453)) (node (lf 34637904994347) (lf 927848736225869854) (lf 1153025966801928248) (lf 34637904994347)) (node (lf 35738356228145) (lf 7600833261072361553944) (lf 35738356228145) (lf 35738356228145)) (node (lf 7986798631) (lf 9371900844932887904296) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136316053) (lf 3506487) (lf 8559955861018387841038) (lf 117110136316053)) (node (lf 7084346957107568115856) (lf 1144016570873266234) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8560262142083443769540) (lf 837756396002066460) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449731119) (lf 7822257252446690033710) (lf 7449731119) (lf 7449731119))) (node (node (lf 1297071879068287000) (lf 3211625) (lf 1062930883168108564) (lf 1297071879068287000)) (node (lf 30239992635415) (lf 837756401773658142) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610181) (lf 1144019866924613660) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705544077493) (lf 7600923351756606799930) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 548875) (lf 17114783927) (lf 7822347334334842257472) (lf 548875)) (node (lf 99517413499013) (lf 3424633) (lf 8560036937906308562980) (lf 99517413499013)) (node (lf 66524279136309) (lf 810742500590780460) (lf 66524279136309) (lf 66524279136309)) (node (lf 974871) (lf 6862945487022662680606) (lf 974871) (lf 974871))) (node (node (lf 84122371432581) (lf 141304358985967) (lf 8781316786604770230280) (lf 84122371432581)) (node (lf 32438747504683) (lf 878301993096364056) (lf 8707718980185845383210) (lf 32438747504683)) (node (lf 35738356211759) (lf 1144052853481914492) (lf 35738356211759) (lf 35738356211759)) (node (lf 876647) (lf 9372080983420424912926) (lf 876647) (lf 876647))) (node (node (lf 6420178585566483398790) (lf 3522841) (lf 8707529812508821061644) (lf 6420178585566483398790)) (node (lf 97318524510375) (lf 927848737165393964) (lf 8781695128555888640080) (lf 97318524510375)) (node (lf 46734143692805) (lf 7822230218754297856024) (lf 46734143692805) (lf 46734143692805)) (node (lf 136904835915977) (lf 7084369473998944649260) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671546503) (lf 3547567) (lf 8707664921597154050062) (lf 10671546503)) (node (lf 133603213615283) (lf 1117009268907638868) (lf 133603213615283) (lf 133603213615283)) (node (lf 15906513093) (lf 864785690750451740) (lf 15906513093) (lf 15906513093)) (node (lf 7315726385) (lf 7084387492795500675124) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 7158066364012550996100) (lf 141303956300009) (lf 9372062998708729348180) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 3408255) (lf 801730897383931940) (lf 88859811120685952352403462)) (node (lf 66524279021593) (lf 954858788178526254) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385241) (lf 9371720695450234617886) (lf 5973385241) (lf 5973385241))) (node (node (lf 1006739467) (lf 70927023808577) (lf 7010528434717234380808) (lf 1006739467)) (node (lf 1417261) (lf 89620801110044) (lf 7674701315354766327856) (lf 1417261)) (node (lf 96111964126363120197550110) (lf 6346391613663047041048) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1925283) (lf 9297942731852075089960) (lf 1925283) (lf 1925283))) (node (node (lf 7674638247921714299016) (lf 3326245) (lf 8781397853597086302220) (lf 7674638247921714299016)) (node (lf 105015105872015) (lf 864790088797028387) (lf 105015105872015) (lf 105015105872015)) (node (lf 15503794375) (lf 9150422813661565763608) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 7600959372857044434988) (lf 16040960235) (lf 16040960235))) (node (node (lf 972861642219094152) (lf 3408207) (lf 8781388850795878055956) (lf 972861642219094152)) (node (lf 31339638464533) (lf 819738704729260056) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405666967751) (lf 819754091852234780) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 9298086853637220974644) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 10000375941) (lf 17114833147) (lf 116009885696042) (lf 10000375941)) (node (lf 31339370061863) (lf 107213927612460) (lf 9003074047650059616292) (lf 31339370061863)) (node (lf 12819325083) (lf 927841588460765238) (lf 12819325083) (lf 12819325083)) (node (lf 761931) (lf 6863008537417445982238) (lf 761931) (lf 761931))) (node (node (lf 7453250302387237781643) (lf 3162371) (lf 936823494652919816) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 138549404860444) (lf 1062947375842525234) (lf 130303739125901)) (node (lf 140200551866527) (lf 7084306412609045069848) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638241477) (lf 7084387486198430908456) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190542357) (lf 3260721) (lf 1062926485121597452) (lf 46731190542357)) (node (lf 4362477609) (lf 1116992774085738550) (lf 4362477609) (lf 4362477609)) (node (lf 99135754527527676485877768) (lf 9371873814539030609944) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104127639725) (lf 6862999539014284247086) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 4228112399) (lf 3440987) (lf 792714902036152340) (lf 4228112399)) (node (lf 16443154597) (lf 105562780467228) (lf 16443154597) (lf 16443154597)) (node (lf 14027448465) (lf 864793387331960860) (lf 14027448465) (lf 14027448465)) (node (lf 112434676543674628493180980) (lf 9371810780636921724982) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 13355835527) (lf 14020088513050675347548) (lf 134148203896888) (lf 13355835527)) (node (lf 97318121824421) (lf 136352529252472) (lf 9445588740936546369574) (lf 97318121824421)) (node (lf 16980074669) (lf 1135012668878323776) (lf 16980074669) (lf 16980074669)) (node (lf 8389369941) (lf 7600923336363444011038) (lf 8389369941) (lf 8389369941))) (node (node (lf 43432789794823) (lf 3178765) (lf 8781695088973470040072) (lf 43432789794823)) (node (lf 26941189316623) (lf 1135014319085289502) (lf 1062977062656868408) (lf 26941189316623)) (node (lf 4362543153) (lf 9371720692151699734552) (lf 4362543153) (lf 4362543153)) (node (lf 16577798375) (lf 6641611587432091074604) (lf 16577798375) (lf 16577798375))) (node (node (lf 954862087250813074) (lf 3277113) (lf 6567779558648170446862) (lf 954862087250813074)) (node (lf 864788446778294416) (lf 927848738507571264) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8560262142083443769480) (lf 954849988058529820) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773452463) (lf 9150449847353957941294) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 417827) (lf 3178861) (lf 8707718968091217477652) (lf 417827)) (node (lf 93696104703966975552176150) (lf 954849992085504030) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 1135017065582231580) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150688575524852891828) (lf 9371810782835944980538) (lf 9150688575524852891828) (lf 9150688575524852891828))))) (node (node (node (node (lf 1204357) (lf 70926621122665) (lf 9150539929242110165056) (lf 1204357)) (node (lf 8412526040113757855906) (lf 3539321) (lf 6494019616045590200356) (lf 8412526040113757855906)) (node (lf 31339772715033) (lf 900814493138354220) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 9297915704756752678942) (lf 2023641) (lf 2023641))) (node (node (lf 110511187370117) (lf 140204578824383) (lf 8781388844198808289288) (lf 110511187370117)) (node (lf 90067113590792198824411146) (lf 878307490654584856) (lf 9445804915917683802154) (lf 90067113590792198824411146)) (node (lf 69823350956079) (lf 783709901133414424) (lf 69823350956079) (lf 69823350956079)) (node (lf 106994141370981130044981282) (lf 6862963506918730334248) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79724190736521) (lf 3490077) (lf 6493992581253686394892) (lf 79724190736521)) (node (lf 105015240155303) (lf 1144021519279570988) (lf 9445831971600308535400) (lf 105015240155303)) (node (lf 14295834821) (lf 6863008534118911098904) (lf 14295834821) (lf 14295834821)) (node (lf 1117020816129425576) (lf 7084387488397454164012) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1677910025) (lf 3260741) (lf 8781695092272004923406) (lf 1677910025)) (node (lf 6863008549520194945170) (lf 1135043456478969976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 129756332376260) (lf 1116987273641295900) (lf 129756332376260) (lf 129756332376260)) (node (lf 7047094321) (lf 9371783757939645825076) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 2483101701) (lf 1153058410315284712) (lf 950352988990685192) (lf 2483101701)) (node (lf 100617059360903) (lf 3539327) (lf 855774093315080228) (lf 100617059360903)) (node (lf 94300641436780481776779288) (lf 819754097892048948) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1777877) (lf 7084333437505344225310) (lf 1777877) (lf 1777877))) (node (node (lf 2885804043) (lf 8658067521) (lf 6567833598545164107784) (lf 2885804043)) (node (lf 24741897609229) (lf 100066497314844) (lf 9445588746434104508464) (lf 24741897609229)) (node (lf 140200686117051) (lf 6862900447727854010392) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876069) (lf 7084360464600666636328) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3260711) (lf 7010528436916257636364) (lf 1204243)) (node (lf 7010555477762724118670) (lf 954870335466537012) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535120453701) (lf 7600923333064909127704) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846282987) (lf 9371846803936382615596) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080612379) (lf 3375445) (lf 747678905762365460) (lf 2080612379)) (node (lf 11363446580124630417428) (lf 927825095786348568) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 131405532717199) (lf 927840484519739420) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306159669) (lf 9372062981116543303732) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 13221666949) (lf 17114816755) (lf 1044928579018317866) (lf 13221666949)) (node (lf 57728185999399) (lf 107214598701110) (lf 7231916401692590342182) (lf 57728185999399)) (node (lf 16845856947) (lf 1144014370574942262) (lf 16845856947) (lf 16845856947)) (node (lf 1007699) (lf 7822239229252087496734) (lf 1007699) (lf 1007699))) (node (node (lf 1206988890263601156) (lf 3252619) (lf 7674701293364533772296) (lf 1206988890263601156)) (node (lf 11879686285) (lf 810737553727979550) (lf 8781505960878864318514) (lf 11879686285)) (node (lf 140200551768223) (lf 9297915701458217795608) (lf 140200551768223) (lf 140200551768223)) (node (lf 15906676901) (lf 9371783751342576058408) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840614172431630340) (lf 3277107) (lf 8781505939988143390732) (lf 83418980840614172431630340)) (node (lf 97318524526737) (lf 864793393975787578) (lf 97318524526737) (lf 97318524526737)) (node (lf 128107132035271) (lf 9298275989428408090648) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676909) (lf 9297969756748374245422) (lf 15906676909) (lf 15906676909))) (node (node (lf 104464276209814) (lf 3514795) (lf 8781442893991406600212) (lf 104464276209814)) (node (lf 1499191) (lf 136349106503708) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1116994970222805020) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 9298086854736732602422) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1122313) (lf 141304224719085) (lf 1099005866588143720) (lf 1122313)) (node (lf 128104984289447) (lf 138551552508028) (lf 9445795906519405789222) (lf 128104984289447)) (node (lf 16980025517) (lf 1117002668415320136) (lf 16980025517) (lf 16980025517)) (node (lf 1040479) (lf 9371810767442782191646) (lf 1040479) (lf 1040479))) (node (node (lf 96216999387275) (lf 3293453) (lf 6493893502061884063756) (lf 96216999387275)) (node (lf 61026184060943) (lf 774711505823563816) (lf 1071986461069115448) (lf 61026184060943)) (node (lf 12953575601) (lf 7084333434206809341976) (lf 12953575601) (lf 12953575601)) (node (lf 16040911015) (lf 7379481350381815316524) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 3440955) (lf 8707601871202370748430) (lf 1237015)) (node (lf 63225610018867) (lf 1116999922857476160) (lf 63225610018867) (lf 63225610018867)) (node (lf 5302214667) (lf 774711497837576220) (lf 5302214667) (lf 5302214667)) (node (lf 1076488969238724782) (lf 7822347324439237607470) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1466531) (lf 3375473) (lf 8560226080294565445652) (lf 1466531)) (node (lf 105015642841239) (lf 774711504548495400) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470204565) (lf 1135020364117164060) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147507) (lf 9298059835337991585850) (lf 8121147507) (lf 8121147507))))) (node (node (node (node (lf 1204359) (lf 113643749955258445950943320) (lf 9372062987713613070400) (lf 1204359)) (node (lf 1368103) (lf 3391869) (lf 9445498667844487168036) (lf 1368103)) (node (lf 35737953542169) (lf 1135001673762045996) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728663) (lf 6715389548831227346974) (lf 1728663) (lf 1728663))) (node (node (lf 110512261243017) (lf 1153061709118554302) (lf 747672308692598792) (lf 110512261243017)) (node (lf 90068884532267569981440010) (lf 954852741401444376) (lf 8781451916583824146480) (lf 90068884532267569981440010)) (node (lf 69823216705591) (lf 864774695634042904) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876163) (lf 9150359772062875484200) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059465) (lf 3490079) (lf 8707601870102859120652) (lf 114908697059465)) (node (lf 131404458762415) (lf 878307492130979886) (lf 131404458762415) (lf 131404458762415)) (node (lf 117111478853765) (lf 7822239225953552613400) (lf 117111478853765) (lf 117111478853765)) (node (lf 1117020815994978472) (lf 9297996777246626889772) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3825410069) (lf 3408201) (lf 9445831922122285285390) (lf 3825410069)) (node (lf 8929061901273685835922) (lf 1144052854756982908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 129756332327052) (lf 837765192095219740) (lf 129756332327052) (lf 129756332327052)) (node (lf 13577380159482652917808) (lf 9150449850652492824628) (lf 13577380159482652917808) (lf 13577380159482652917808)))) (node (node (node (lf 4630618117) (lf 1153058410180968664) (lf 950352989393338382) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 10939924508) (lf 1098968476816965668) (lf 8486285992611741450374)) (node (lf 11584834533905444192282) (lf 927840488949137460) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1777865) (lf 9371729702649489375262) (lf 1777865) (lf 1777865))) (node (node (lf 10403029131) (lf 17249067257) (lf 7674638242969750470664) (lf 10403029131)) (node (lf 59926672416805) (lf 109962102112284) (lf 9445777897618454413360) (lf 59926672416805)) (node (lf 106115691307167) (lf 7822131139562495524888) (lf 106115691307167) (lf 106115691307167)) (node (lf 7852630117) (lf 9150395800859894513704) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 3244331) (lf 7010555458514021908492) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 837769597188259894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729796874309) (lf 9371810764144247308312) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 9371873825534146887724) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671579275) (lf 3490133) (lf 8781397857995132813332) (lf 10671579275)) (node (lf 11363716797751741415444) (lf 1143997877900525592) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1071971074416656526) (lf 1144013269854748700) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727597867061) (lf 9150422830154240180278) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1006706695) (lf 16846250171) (lf 1098994318964588586) (lf 1006706695)) (node (lf 57727649128485) (lf 105562780491840) (lf 9445525690541763067942) (lf 57727649128485)) (node (lf 105015911276699) (lf 954865385248292922) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608356753915930) (lf 7084387480700872769566) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9731940491) (lf 3350935) (lf 7674728314962298044424) (lf 9731940491)) (node (lf 130303739076749) (lf 864777994168983582) (lf 8781713126461723738162) (lf 130303739076749)) (node (lf 9371810785588751483038) (lf 6715389545532692463640) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 9150485872852442087464) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235091) (lf 3522869) (lf 6124985643284297842702) (lf 117108257235091)) (node (lf 106114751766697) (lf 954870335869190202) (lf 106114751766697) (lf 106114751766697)) (node (lf 128107668906181) (lf 774706000279355420) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523735143) (lf 9150404811357684154414) (lf 8523735143) (lf 8523735143))) (node (node (lf 2080612377) (lf 3309923) (lf 8707664924895688933396) (lf 2080612377)) (node (lf 65424767508531) (lf 774706006990356510) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728707) (lf 927847081589604380) (lf 1728707) (lf 1728707)) (node (lf 136905641074869) (lf 9298276005921082507318) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 9740205152082650513412) (lf 1153060609606975724) (lf 7674476113383164837896) (lf 9740205152082650513412)) (node (lf 128104447385737) (lf 139651064135806) (lf 8707655929791062081578) (lf 128104447385737)) (node (lf 138551351525548) (lf 1117005966950203470) (lf 138551351525548) (lf 138551351525548)) (node (lf 1769680) (lf 9298059819944828796958) (lf 1769680) (lf 1769680))) (node (node (lf 96217938927759) (lf 3293455) (lf 8559928838321111941132) (lf 96217938927759)) (node (lf 34637770743823) (lf 819747502097350696) (lf 8781695118660283990078) (lf 34637770743823)) (node (lf 140750441922736) (lf 9150368770466037219352) (lf 140750441922736) (lf 140750441922736)) (node (lf 8121032807) (lf 9371729710346070769708) (lf 8121032807) (lf 8121032807))) (node (node (lf 3691241495) (lf 3244351) (lf 9445480641351349747726) (lf 3691241495)) (node (lf 92487031319406406334308386) (lf 1144021520621748288) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1663115) (lf 900812289282998300) (lf 1663115) (lf 1663115)) (node (lf 8657952877) (lf 9372062977818008420398) (lf 8657952877) (lf 8657952877))) (node (node (lf 88255274414894044227608610) (lf 3506545) (lf 9445777882225291624468) (lf 88255274414894044227608610)) (node (lf 1107989974220161190) (lf 837761899331797032) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9002984002601856041108) (lf 1144030862041055260) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 9298113878533520130106) (lf 8523800631) (lf 8523800631)))))) (node (node (node (node (node (lf 90119) (lf 17114783987) (lf 9150485886046581620800) (lf 90119)) (node (lf 125905692598437) (lf 3252619) (lf 9445831925420820168724) (lf 125905692598437)) (node (lf 35737953558581) (lf 1134999474738790440) (lf 35737953558581) (lf 35737953558581)) (node (lf 729111) (lf 6420223629252828135454) (lf 729111) (lf 729111))) (node (node (lf 92918464454791) (lf 115457138711704186097745982) (lf 666607515399782408) (lf 92918464454791)) (node (lf 1044931881915957384) (lf 783715955561054232) (lf 1044928579018096682) (lf 1044931881915957384)) (node (lf 35738356244527) (lf 1144030863249358932) (lf 35738356244527) (lf 35738356244527)) (node (lf 876645) (lf 9371900839435329765406) (lf 876645) (lf 876645))) (node (node (lf 96217938911367) (lf 3375385) (lf 6493920523659648335884) (lf 96217938911367)) (node (lf 61026049777679) (lf 864785697394393132) (lf 9445804926912800079934) (lf 61026049777679)) (node (lf 1663171) (lf 7084360455804573614104) (lf 1663171) (lf 1663171)) (node (lf 7047028777) (lf 9150395803058917769260) (lf 7047028777) (lf 7047028777))) (node (node (lf 12282175639) (lf 3440961) (lf 9002803819577788989454) (lf 12282175639)) (node (lf 100617462112403) (lf 1117005970372755534) (lf 100617462112403) (lf 100617462112403)) (node (lf 15906463941) (lf 783720896249823260) (lf 15906463941) (lf 15906463941)) (node (lf 8657952849) (lf 9150404814656219037748) (lf 8657952849) (lf 8657952849)))) (node (node (node (lf 1597579) (lf 113643749955257345633878072) (lf 9371900865823608832078) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 3539325) (lf 8707655926492527198244) (lf 88859811120685952419553314)) (node (lf 35737953443865) (lf 864786795630952494) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 7822194193255813709854) (lf 1777753) (lf 1777753))) (node (node (lf 7379454317793767399558) (lf 8658083965) (lf 8781397851398063046664) (lf 7379454317793767399558)) (node (lf 8633859947400709554314) (lf 1135014318682636312) (lf 1071953475719856176) (lf 8633859947400709554314)) (node (lf 69823216672815) (lf 1134990677302804504) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892515) (lf 6862972514117985091624) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559497) (lf 3227941) (lf 7010510422517748121612) (lf 114910844559497)) (node (lf 105015105904783) (lf 1144009973803499566) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302198343) (lf 7379535382582227583000) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 9150449846254446313516) (lf 7449960491) (lf 7449960491))) (node (node (lf 84122707067016) (lf 3244363) (lf 738671706507608084) (lf 84122707067016)) (node (lf 29140480991253) (lf 774702708455473176) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465358) (lf 1116988373152940060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 9298059832039456702516) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10000343173) (lf 8523833403) (lf 950356289538883622) (lf 10000343173)) (node (lf 31338833174565) (lf 86871082819614) (lf 9445588739837034741796) (lf 31338833174565)) (node (lf 94905178124557991190806554) (lf 837769595913191478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711884953) (lf 9150395795362336374814) (lf 16711884953) (lf 16711884953))) (node (node (lf 13624270987) (lf 17249050817) (lf 7674647250169005228040) (lf 13624270987)) (node (lf 11611234469) (lf 116561319460892) (lf 855781789896474674) (lf 11611234469)) (node (lf 140200551866551) (lf 6420223625954293252120) (lf 140200551866551) (lf 140200551866551)) (node (lf 6778560549) (lf 9150404808059149271080) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3178801) (lf 801717703244398604) (lf 7748434236364146507923)) (node (lf 4362477615) (lf 927848737836482614) (lf 4362477615) (lf 4362477615)) (node (lf 99135164195684672269221896) (lf 7822347312344609701912) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8389500973) (lf 9372062976718496792620) (lf 8389500973) (lf 8389500973))) (node (node (lf 1946329101) (lf 3490135) (lf 8707628896098669903892) (lf 1946329101)) (node (lf 134702322573477) (lf 98965710602268) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448521) (lf 1116992771199516700) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 7822284278442500816950) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11208302727) (lf 14020102025499227619436) (lf 127550328823864) (lf 11208302727)) (node (lf 57728186064937) (lf 116559172468820) (lf 1062940778772758566) (lf 57728186064937)) (node (lf 16980123835) (lf 927847086018904128) (lf 16980123835) (lf 16980123835)) (node (lf 1663131) (lf 9297996769550045495326) (lf 1663131) (lf 1663131))) (node (node (lf 11610988677) (lf 3211529) (lf 8781587002582412951560) (lf 11610988677)) (node (lf 26941189349391) (lf 954870333990141982) (lf 1153029265336860728) (lf 26941189349391)) (node (lf 4362592313) (lf 7822194189957278826520) (lf 4362592313) (lf 4362592313)) (node (lf 6912794663) (lf 9298275998224501112872) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136283269) (lf 3522871) (lf 9445399576558056931342) (lf 117110136283269)) (node (lf 864788446912544936) (lf 1144021520219095098) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7969930299079227113608) (lf 864777994168942620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826438324303) (lf 9150422825756193669166) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 303139) (lf 3260777) (lf 1071938082557067284) (lf 303139)) (node (lf 93694038668630720082395158) (lf 864777999537930270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 927851479636181020) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 7822284280641524072506) (lf 9298276040563618513108) (lf 9298276040563618513108))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577781943) (lf 9150512907644345892928) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 3449251) (lf 8707610890496253411364) (lf 125906229502117)) (node (lf 35737953558569) (lf 819749699845537836) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038938879508502) (lf 7084306415907579953182) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 92918464454789) (lf 141304358985919) (lf 9002677715489687502856) (lf 92918464454789)) (node (lf 32438747488267) (lf 878304192119652376) (lf 9445588743135569625130) (lf 32438747488267)) (node (lf 35738356211743) (lf 711652306021744664) (lf 35738356211743) (lf 35738356211743)) (node (lf 942183) (lf 6420241649148895789096) (lf 942183) (lf 942183))) (node (node (lf 7600842263877932630150) (lf 3375389) (lf 8781316788803793485836) (lf 7600842263877932630150)) (node (lf 105015240155307) (lf 1116987276527599660) (lf 9003056057440805912656) (lf 105015240155307)) (node (lf 11953940559313576148996) (lf 9150395792063801491480) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915945) (lf 9150404810258172526636) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12282224791) (lf 3178821) (lf 1044913185855307790) (lf 12282224791)) (node (lf 102816619585683) (lf 1135023667417153620) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027366541) (lf 900814488306286620) (lf 14027366541) (lf 14027366541)) (node (lf 8657936433) (lf 7600896326860307644468) (lf 8657936433) (lf 8657936433)))) (node (node (node (lf 1089541) (lf 141303956283625) (lf 9372081013107238862932) (lf 1089541)) (node (lf 100617059377319) (lf 3441023) (lf 8707664933691781955620) (lf 100617059377319)) (node (lf 94298575369917379513745432) (lf 1116988374764159022) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8120901705) (lf 6641611579735509680158) (lf 8120901705) (lf 8120901705))) (node (node (lf 1812045835) (lf 8658083905) (lf 7231889363602151653384) (lf 1812045835)) (node (lf 26941055131685) (lf 107212987154460) (lf 8560145030894435418160) (lf 26941055131685)) (node (lf 96114251527134608856891438) (lf 6420178589958019465240) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1990851) (lf 9371729708147047514152) (lf 1990851) (lf 1990851))) (node (node (lf 936845489248256140) (lf 3162407) (lf 9445480640251838119948) (lf 936845489248256140)) (node (lf 131404458746023) (lf 864790095440904244) (lf 131404458746023) (lf 131404458746023)) (node (lf 13490512007) (lf 9297996766251510611992) (lf 13490512007) (lf 13490512007)) (node (lf 16846266603) (lf 7822320301741961707564) (lf 16846266603) (lf 16846266603))) (node (node (lf 118757524684936) (lf 3440975) (lf 9002749779680795328532) (lf 118757524684936)) (node (lf 64325255864357) (lf 837753103238774808) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858267791) (lf 837768490630152220) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056519836713138) (lf 9150539922645040398388) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11074117765) (lf 16980599027) (lf 950363986388828202) (lf 11074117765)) (node (lf 26940786663433) (lf 107214061830190) (lf 9445804912619148918820) (lf 26940786663433)) (node (lf 16845889723) (lf 954863186225037366) (lf 16845889723) (lf 16845889723)) (node (lf 1007709) (lf 7084369466302363254814) (lf 1007709) (lf 1007709))) (node (node (lf 1155085) (lf 3187075) (lf 1044909887320424456) (lf 1155085)) (node (lf 11879686309) (lf 138551552344092) (lf 1098976173398360114) (lf 11879686309)) (node (lf 105015642808479) (lf 7379454317788934766616) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638241445) (lf 7822257249148155150376) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801155093) (lf 3162419) (lf 1071933684510556172) (lf 46732801155093)) (node (lf 11215908654132681343016) (lf 1116999922186387510) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 99135754527527676485861384) (lf 9150539907251877609496) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726061) (lf 7084360467899201519662) (lf 15906726061) (lf 15906726061))) (node (node (lf 86441664369572064459407374) (lf 3490139) (lf 7010555462912068419604) (lf 86441664369572064459407374)) (node (lf 16443154581) (lf 109960827043868) (lf 16443154581) (lf 16443154581)) (node (lf 1712329) (lf 900822184887795740) (lf 1712329) (lf 1712329)) (node (lf 112434676557187076642734132) (lf 9150485880549023481910) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 11208417415) (lf 14020102025498824900700) (lf 140746078969912) (lf 11208417415)) (node (lf 92919941079177) (lf 138548129792035) (lf 8781587019075087368230) (lf 92919941079177)) (node (lf 12953493677) (lf 1144019868133081152) (lf 12953493677) (lf 12953493677)) (node (lf 6241820701) (lf 7822284265248361283614) (lf 6241820701) (lf 6241820701))) (node (node (lf 43433863667727) (lf 3195149) (lf 5460875833932270125068) (lf 43433863667727)) (node (lf 61026184060967) (lf 1144001175226703902) (lf 1071984262045827128) (lf 61026184060967)) (node (lf 70922862534705) (lf 6641611576436974796824) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638257863) (lf 6715398563727063498796) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230218758660702340) (lf 3309881) (lf 738668407972724750) (lf 7822230218758660702340)) (node (lf 1466419) (lf 954868685058244672) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443753096) (lf 1116979577059786780) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203773255855) (lf 9298023799943902789678) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1351843) (lf 3244397) (lf 8781505944386189901844) (lf 1351843)) (node (lf 93696104730989123407757334) (lf 1116979578671136798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974708232082422267924) (lf 1144024264971190300) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298262528114529304756) (lf 7600959380553625829434) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1335429) (lf 70926621122617) (lf 9298113881832055013440) (lf 1335429)) (node (lf 8412490009117514285188) (lf 3187075) (lf 765702100364902436) (lf 8412490009117514285188)) (node (lf 66524279136297) (lf 927836090902626348) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 9371702681051725103134) (lf 1777815) (lf 1777815))) (node (node (lf 110512261111941) (lf 140204310388927) (lf 6272640657369000624136) (lf 110512261111941)) (node (lf 90068884532267570048622626) (lf 900809545872900120) (lf 801737494453698608) (lf 90068884532267570048622626)) (node (lf 69823350956063) (lf 810731499300290584) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 7084324435803647606824) (lf 1892581) (lf 1892581))) (node (node (lf 97316511015053) (lf 3522845) (lf 6567779557548658819084) (lf 97316511015053)) (node (lf 97318524477583) (lf 819750800632234030) (lf 9445804952201567518828) (lf 97318524477583)) (node (lf 15369576645) (lf 7084369463003828371480) (lf 15369576645) (lf 15369576645)) (node (lf 1049465172316979368) (lf 7600896322462261133356) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825410071) (lf 3293509) (lf 9003056021156922195982) (lf 3825410071)) (node (lf 8929061901273753084066) (lf 1135043458626453624) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114362766885004) (lf 1135001672419213340) (lf 114362766885004) (lf 114362766885004)) (node (lf 13577380159482921549904) (lf 7379562419573154644020) (lf 13577380159482921549904) (lf 13577380159482921549904)))) (node (node (node (lf 4630585349) (lf 1153058410315284696) (lf 950373879711924232) (lf 4630585349)) (node (lf 127005875364007) (lf 89620399390744) (lf 1044925280483213348) (lf 127005875364007)) (node (lf 94300641436780481642561560) (lf 837768496401563700) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14564368585) (lf 7379481342685233922078) (lf 14564368585) (lf 14564368585))) (node (node (lf 5033287691) (lf 8658034753) (lf 792708304966385672) (lf 5033287691)) (node (lf 59926403964965) (lf 107214597963804) (lf 8781587024572645507120) (lf 59926403964965)) (node (lf 106115691372719) (lf 7084261376612771282968) (lf 106115691372719) (lf 106115691372719)) (node (lf 7852597349) (lf 7379508369780556333096) (lf 7852597349) (lf 7852597349))) (node (node (lf 3422724115) (lf 3326247) (lf 8707628891700623392780) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 1116999922052169780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57729259987013) (lf 7822284261949826400280) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 7822347323339725979692) (lf 16040943819) (lf 16040943819))) (node (node (lf 3959660571) (lf 3391829) (lf 7010510426915794632724) (lf 3959660571)) (node (lf 11363716797751741530148) (lf 954846693550620696) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 131405532684431) (lf 954862082686615580) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329415253) (lf 9372080995515052818484) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 13221798021) (lf 17114816747) (lf 1044951123436044330) (lf 13221798021)) (node (lf 57727112241161) (lf 102265521307706) (lf 8560081975002093977638) (lf 57727112241161)) (node (lf 12550758555) (lf 864793392700719162) (lf 12550758555) (lf 12550758555)) (node (lf 1007691) (lf 9150404802561591132190) (lf 1007691) (lf 1007691))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 8707718961494147710984) (lf 9887652997285959254020)) (node (lf 15906250925) (lf 819744752982736926) (lf 9002866889763781591090) (lf 15906250925)) (node (lf 7084410014100092207262) (lf 9371702677753190219800) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16443547845) (lf 7379562412976084877352) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371454885892) (lf 3391797) (lf 9445588726642895208460) (lf 83418980840616371454885892)) (node (lf 106114751783081) (lf 878307492936286266) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912455614601) (lf 9372062965723380514840) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980484269) (lf 6863008546213539004462) (lf 16980484269) (lf 16980484269))) (node (node (lf 104464276209806) (lf 3162467) (lf 9002803822876323872788) (lf 104464276209806)) (node (lf 34638441930803) (lf 138548129792028) (lf 34638441930803) (lf 34638441930803)) (node (lf 696403) (lf 1135009369000722460) (lf 696403) (lf 696403)) (node (lf 139104933028053) (lf 9150539923744552026166) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 40133852209157) (lf 17249050869) (lf 1153049056546455635) (lf 40133852209157)) (node (lf 128104447402121) (lf 139647641436195) (lf 9445804913718660546598) (lf 128104447402121)) (node (lf 105565599989932) (lf 1135017066924834888) (lf 105565599989932) (lf 105565599989932)) (node (lf 778271) (lf 7600959365160463040542) (lf 778271) (lf 778271))) (node (node (lf 113809185431691) (lf 3162383) (lf 6567680478356856487948) (lf 113809185431691)) (node (lf 34637770743847) (lf 878296496611885096) (lf 1153052355081388088) (lf 34637770743847)) (node (lf 17248559295) (lf 7379481339386699038744) (lf 17248559295) (lf 17248559295)) (node (lf 16577781927) (lf 7822203208151649861676) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080579607) (lf 3506491) (lf 9445471634152094990350) (lf 2080579607)) (node (lf 32439150206995) (lf 1135012670153392192) (lf 32439150206995) (lf 32439150206995)) (node (lf 12175328513094792527882) (lf 810740295393411100) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1144045712696787118) (lf 9150539919346505515054) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1351717) (lf 3408241) (lf 8781587009179482718228) (lf 1351717)) (node (lf 100617327796375) (lf 783718703803252776) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098997070630109380) (lf 1144027563506122780) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523817079) (lf 7822347331036307374138) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1335431) (lf 113643749955258445950943288) (lf 9150512912042392404040) (lf 1335431)) (node (lf 30239724216359) (lf 3416479) (lf 6567833613938326896676) (lf 30239724216359)) (node (lf 66524816023605) (lf 1144008873016803372) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023623) (lf 6862963501421172195358) (lf 2023623) (lf 2023623))) (node (node (lf 6198790635083801870468) (lf 1153061708850118846) (lf 7010510420318724866056) (lf 6198790635083801870468)) (node (lf 102816082665643) (lf 954870333587488792) (lf 855780690384846896) (lf 102816082665643)) (node (lf 34638576082975) (lf 900803493189877784) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876131) (lf 9297933724652820332584) (lf 1876131) (lf 1876131))) (node (node (lf 114910844559503) (lf 3211553) (lf 8781388846397831544844) (lf 114910844559503)) (node (lf 131403519221903) (lf 927848737299611694) (lf 131403519221903) (lf 131403519221903)) (node (lf 15369674949) (lf 9150404799263056248856) (lf 15369674949) (lf 15369674949)) (node (lf 1925227) (lf 9371783753541599313964) (lf 1925227) (lf 1925227))) (node (node (lf 31337759285257) (lf 3424585) (lf 6125057704176870785044) (lf 31337759285257)) (node (lf 1482805) (lf 1144052856904466556) (lf 1482805) (lf 1482805)) (node (lf 1695823) (lf 864786790262095900) (lf 1695823) (lf 1695823)) (node (lf 13577380158383141290032) (lf 9298023803242437673012) (lf 13577380158383141290032) (lf 13577380158383141290032)))) (node (node (node (lf 2483200005) (lf 2056315) (lf 950352989795991572) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 9664225308) (lf 1153011673150717988) (lf 8486322021408760414342)) (node (lf 11585104751532957909034) (lf 954862086713409588) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2040025) (lf 6715425577628246376478) (lf 2040025) (lf 2040025))) (node (node (lf 11476770955) (lf 141304358969537) (lf 8560081958509419560968) (lf 11476770955)) (node (lf 59926672416781) (lf 109964249595932) (lf 8781713125362212110384) (lf 59926672416781)) (node (lf 140200686117039) (lf 9150296712871999160344) (lf 140200686117039) (lf 140200686117039)) (node (lf 7315693637) (lf 9297969753449839362088) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403094675) (lf 3260715) (lf 8560081960708442816524) (lf 10403094675)) (node (lf 1450033) (lf 878304194132918326) (lf 1450033) (lf 1450033)) (node (lf 44535120437257) (lf 7822320290746845429784) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 9150539918246993887276) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12550660251) (lf 3539285) (lf 9445480644649884631060) (lf 12550660251)) (node (lf 12148170917) (lf 86871082516508) (lf 12148170917) (lf 12148170917)) (node (lf 1071971074416623758) (lf 837769590141796380) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 66528306045013) (lf 9297996782744185028662) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 2617319431) (lf 9372081034555501134010) (lf 1153037514493132842) (lf 2617319431)) (node (lf 31338833158153) (lf 107215269789760) (lf 801731996895559718) (lf 31338833158153)) (node (lf 138001528610995) (lf 1116994971833925690) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728715) (lf 7379535385880762466334) (lf 1728715) (lf 1728715))) (node (node (lf 11610988683) (lf 3482023) (lf 8781532959386884407304) (lf 11610988683)) (node (lf 8707655931444491223180) (lf 864780749256523806) (lf 9445804920315730313266) (lf 8707655931444491223180)) (node (lf 9371810785588483047582) (lf 6862963498122637312024) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449944167) (lf 9371846801737359360040) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136283283) (lf 3359031) (lf 6493920524759159963662) (lf 117110136283283)) (node (lf 97318390276241) (lf 1116994973108994106) (lf 97318390276241) (lf 97318390276241)) (node (lf 128106595131529) (lf 783713199668314140) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927759) (lf 9297978763947629002798) (lf 7449927759) (lf 7449927759))) (node (node (lf 4362330141) (lf 3342691) (lf 9002812830075578630164) (lf 4362330141)) (node (lf 34638441930791) (lf 783713206245113886) (lf 34638441930791) (lf 34638441930791)) (node (lf 1990867) (lf 954868679756480540) (lf 1990867) (lf 1990867)) (node (lf 139104664461525) (lf 9372062982216054931510) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 79791760605869319544422404) (lf 2089087) (lf 7674485120582419595272) (lf 79791760605869319544422404)) (node (lf 128104984289417) (lf 89620398440472) (lf 9445525692740786323498) (lf 128104984289417)) (node (lf 138550948823212) (lf 1135020365459718222) (lf 138550948823212) (lf 138550948823212)) (node (lf 2097368) (lf 7822347315643144585246) (lf 2097368) (lf 2097368))) (node (node (lf 113810124972175) (lf 3178773) (lf 8781289767206029213708) (lf 113810124972175)) (node (lf 61027123585067) (lf 878307491728326696) (lf 9003056047545201262654) (lf 61027123585067)) (node (lf 565315) (lf 9297942723055982067736) (lf 565315) (lf 565315)) (node (lf 7047274569) (lf 6715425585324827770924) (lf 7047274569) (lf 7047274569))) (node (node (lf 3691175943) (lf 3277119) (lf 6567833601843698991118) (lf 3691175943)) (node (lf 92487031301390908245950482) (lf 954873085252239432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13893197963) (lf 927833887449874460) (lf 13893197963) (lf 13893197963)) (node (lf 7449976881) (lf 6863008549512073887796) (lf 7449976881) (lf 7449976881))) (node (node (lf 88255274378863047984037892) (lf 3359091) (lf 8781713109969049321492) (lf 88255274378863047984037892)) (node (lf 1107989974220161174) (lf 864783497096069160) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1098995421161226388) (lf 1135043453861691420) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130803) (lf 9371900854828492554298) (lf 16712130803) (lf 16712130803)))))))
set_option maxRecDepth 524288 in
private def p42141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ec1c293c2a7930044009823d0d420a9a9e3c26d27160b3c0f78439278a42c418693c305461a640098216a78b10ec4b753c3861a0a929c5c2cf271243740f782152716084a9e0d0c70f460dec9dfc7cb129e4ee650b8a0091ff433447f83d712df0efc86348ff81820b3c2b7826d271243749dc83bf211243a42f38041218e04dc1bd894f119e23fc4b753b98ade09b416793af83de1b649bfc3cd042915be0609089059e43340f790a303d215bc87486d9275e43541ef83cd042a086c121827b0026005402790e320fa1b849dc93b5044e24c4468893b12a24ef4858837b26fe431a1bdc13706f54ef6058829d0e3e1c9487293bb90f61d629dac2f7276a42c29dcc439271e431c21d90b105521ccc39c939d21c94ede3998758a76b0b84182830326dd4ece153873921cd4ec698e837aa75f15bc87493af0db20b3c0f783cd0436013c02b859ca75f15bc87482cf079a21ec27a8480a75b10c49d5c94f2747285c4b4456fa1460b3c86693a3218e15bc1ea83df21aa4db60f783bf26d94e86991815893cf178c2f390dd11b7140c02b86db0a451c7639982a88adf428c0609089219a15bc121827b21c61adc40c86e10e3a178c2f390dd0a06015c36d85230a661c2c4f388d712da4e8238ed0a3059e4e8c86381ef0e3a437402b86db077e086a38ec0c12112010428484ff0ade09ec87186e1219a206435b824303d2236c467892f044e4e844b588d11322280c288871d0f9d4e869d090cc8e3b0b3c86688192746431c3d880c1206e218438e90e50e8e0efc7838f05274f18e42fe471d8daa1d6439687330e39236e27f86b711b515be0609089059e43349c490dd09fe1b0c02085e7274e438c40c856f125e4ea646788db931e144a2b7d0cd04aa1b840f482270ade0b8400488da92df4c8c0aa48dba11243341b384e308624c8c4b7815511b624129d3c2cf0d9e4e8c86381ef077e08529d2ca1712714e8e0f480c121120b3c86681370f460f641bf894f119e263c50093a32712437427f86c30082179c3e5851110262064299871b21c54e8e86683d903d21e8c0609089026e0dfc4a788cf12d2090c13d90e310324e86991843281830b3c0f780530182439436a93978796086a98ec93114322542060c3cb272e41f402982cf219a07bc10d82130d361ad436786db0db209b487190e921464c7485880c1074a431c0a0931b273f05c40b481870c7606ba060c6e121d2206412180c1273e090c0748363022e41fc05a82f900c24d9c6cd8f4f1266077c46a88f901e14e7e3708023017641fc17c93671dda24bc4678a0102e21d1c2f187ce81831d041ac80e90182165298ec2cf03de014c10d86cf21c64c749cb907d017e0a9c189939d8ef6439a9cbc3cb272d4e6e004837ea73308f400d82a6a72f033c3a08053059e07bc10d86db0b394e5630b8402a727274c47a4993940e264a9c8d0e9271f1ea41cd538d861e0a8a9c5c0532112013c83e802f002a004c27f81ef0d321a6c35a86cf0daa1b6410890e321ca43a42f38513131e264c46788d5125e24e44eb89ef271642c40f5872501620ae414d87490872218423f538b854e0b841898311061a439c83f90a30e421b7c03081e90d2a08b43d183d50732431a9c4c1ef00ae1b6c10b5387940e249a9c2c6c1007e080a9c1c73d01960aa29c0c14126ff1ea49bec45107354dde9bb908926f743341d183b1218e43a422893798db21ea41cd801504354dde029821b0d361b6486690e9074a431c228814107354dd610d86d526e71e34872537191da263c06b81510a25276e46a89db0d294dbe83f90e7018a1ce4153536d88924dae1ca8397002a1a6c10d53698c6a19f29b3c1eb00c20be41144919945624629b2c6cd0e25044e33385968223044400d8112a1c31ea41e387eca17310a4209842b199542b620b842d1a2d42ae6208c830f8e322240ad0ab1032205497b50aba626205c977509f89fe010c289850f213e14f42f39088a13f43a429e90e0a1333a743838f30a12f426484b90ab05d642b284cd0b9213e0b9484c50b985ee0b8c85c5363850e0a0436787129343031439982aa91c32834507898691bf284450988df11c22684485854d0c1606929b0ca1126bf27ec4d0535da14642f417190b0a1bf18f42e9867ca15f32e43818cbe8e3b1c7417d90e70a7a437a38ed0b10a7a42ba38dc71d0d2e1c6a9adc5db0c6a18929acc5c926af15e42dd455d864a4d522a8c55d0aa218929aac7390ee9225e44b87768e6f1cdc3b8535390ba216c3595351a666076c9a7c1bd00594d36296852f04814d2e89d82ed224915be370822a8ad315bc30985688e6f1cdc39a866aa69319140d75347943e26da9a2c1bd01994d0e47089b2a683216444e533fa13242dc12a90bea67b1ce415547798d461aa43d6877511411dde3bc86a10eed4cee32381aea67324744ea8a32a66f06dc22053358e7a19aa0d8c4570552116433541a78362185c0d3445788ae03241545333831206ec0ed5331866209023a9c6cb0e251d363a687530d654cbe0df81d4a65b101c242932b86e20faa994c37107714c9e3198419104119262eb86030c9217b2992d327264a3f242058f9ca64f34e468f84071a1d4c9620e84111f0d4c8e844819d21994c8687390e50efe42f298fc0bd018219aa98ec6ad0d32014c10d531b82820e6298cc1e703fd) (ReplayFast.packedGroup 6 0x26549b8c9f3140910d621a90e9018242f40f7903727960f2c84490cd26e2013c16c821727121b3c86e90e30bce099c40c8e9b274e3a729b8d3cb219a0efc86383cb211210d4874820720fa00e49b8938921ba4f7627f93db8d86179c46bc51302ab04dc3d181ed131e265446788d7129e240c502815506fd4dc69e583cb211200e41df90c703da0b1c16d90b126e2439439280b1053224e446788ed01a905563e5841902a94f2e06090bd27ce4f2a9e9c1ef009e0b6410953cb886a43a49fb90dd0d8613fc0f7821504320b1c16c82db005e014c858937120fa439484481eb01621c942f382990a2624e450b898ea79301ac11e53c7943225229e0c2e1018242f40f782ef05da4dfe873907f26f7031499e53778de2438a21ac6d903de10d49bf5371a162030485e935d05ce4dc4035907ea6e342c406090bd03de0b849ae82e9047a0e0e37a90e6840f081c9bb838321d210d616d843487070e7c10381ef278208640299089009e41f4017801526ee0ab49fb90dd09fe4dec1c1843901821b0c1d590c7072a0b1c16d93db21624fa40588299274a4dc29e0c6d5278d4dde103839f03de085436a93d2840f4dec1c18439073e07bc10390cd26ee431c9bc90e907624f029bcc1ef26f14f0684480530282086c34d839aa6d707bc9b54207a19a081c9cfc2db21c9081e9e090c726f60e0c21c839f040e43a41d8939f2111081e9e090c7040e0e7c06090bd0f524f2a9e0d0cd074a43a49bd82ad058e0e0c1b890b105b241f405882db21ca10ec86a8207073e030485e93c921621c9412190bd21464d7414c893b11a224c49e08227044a1a8c35486e300c2439c83f878f06664f729beca17125d4dee0f590b1058e07b486381eb21620e7c0f7937b2112014c0a0821b0d364df21c1c39f018242f40f7838327f20ab410a82130daa013c87282bf20f94fe61cf838303de4fe436a82db04294fe61cf838327ee437427f81ef21ca10d487486bd27d24f4c16390b1278e0864017804f00a641f484480b126e24e9414d53c7a1ca030485e86cf278d4fde0f780570db608629f5c6bd09fe00f428987c70e914f4e21a90e9073e07bc109805327a642229f4d0e5073e07bc39290b1058e4e24109804f0b3910d606086d921ca42f43c6878f2642438c87586eb105e1c521c1c39f086a431c9f590cd074a4fa49bb90e92162081c16d93cf21ca24ec49e88d111aa24c44a98243018242f43c6878f21c643ac13893b921461e841ec8383001208929fac8d512654fce0f7821b0db61b542ce53f1a7c21c944efc94311bb1a5446e89dea7df013c10d53ed855a030485e81ef002602fc10d907d0daa0afc8725377873e07bc1d183a521124ddc87453eb886a431c1cf80c1217a07bc9f5935d04e2433487183a3074a422487480530db2086c9b9c2db26e54fae9f490cc924327cc49053e9873e07bc1d183a5211243a4163937780a61b6410d45f38be617d431285690b6f141403685b70de614c221ac39f018242f40f793772112014c21a821b27cf1b3c36a937321c54f9615993e388a242c29f0c725052d10d621a90cca7bf1e4c9eec773112643aa21ad3dd058e42c41569377211205040298243073e030485e81ef27be4c6c3d490e905b20b6c224846508da41f487290d502d202c417284e503260a5449c88cf12d21e34871827121460f7c7e587bd08694f7e16d93de8e631cbc398866aa7bf0b1c85880c127b64f3c49d88d112f624e4467896907aa4f749bb90890282014c121839f217a4394224846508da43540b484e5095e064c43f84350f1e204c46590eaa79f0ab406093cf21794f6e85893db21794f769bb9089073e4e7a9edd35d05ca0fcc86a539f828207bc1ca8053273d4f664978a17128d4f5e283866aa7ab06442015377a6ee42c4163937b83de0e7c9bd53cd809e41f400980c1217a07bc15f90e50e3b114438e5377873e4ddc1ea93cd27a243a49e9c3b121994f460f786d90f52086c00a8398a6ef4ddc9e6d3cd21994f3e9c5829720fa1c9416e90e4a79b081c1cf80c1217a0ec487482db0f5243949e5d3c1279309c49e3c78d21c54f0685e828727724efe3c790eaa77321dc41787e8a6ef43341d8937721d14e2e05882b105294dde121839f018242f40f786d904360054017804f00ae4e3c83e90dd089202c415884ff21aa0b9414a89391276233c468893126ee428c13890e30d724dc29bbc4ff044e1a149b8456f8e5a4392060c1ef059e433406090890ade0e7c1d1937707624e2c86390b121d2090c136827b0f5207ac36c90a321c6086c3708015009e4e3c1cc907d087211241ea90d5276a089c9de9399926223fe50c893a8adf030484482cf219a07bc2b7826d271243749c593cb11fe435418a9399042e004411e82390de20f541f990e3218e1ae409b83cd21d2179c40c87a3277e0dfa47fc56f279609b49c593c711fd4e6606090890db243a4167856f04da4e24367856913ce433487188190d6a1a5c9cc90b127964e2c86e804109fe07bc11d823d00b601ac83f80b527824f1486a83f3218e04dc3d1800f0f964ee446653c187aa030484486d921d20b3c2b7826d27121b3c2b489e7219a438c40c86b527964e2c47f90d507e64f029ccc26d03de0c349e482170d2e1a649cc53cb84da4e2c16781ef03d607b485890c7061a4f2410b86970d32)) (q (ReplayFast.packedGroup 6 0xa1c111812d214642c4121893b11a224c49b3907f066610d410280c1217a07bc16d844921ca0e5c35493be84470304866812d26ba428c85881eb0d1a1a4422d896f07aa0f6411190c727f624f446a88d305b2240483e8135028202c4007803921114fee09690b103d6034c14c939b81620b6483e50e1886a04b4060935d01a6090c1a790bc92df10d485180c1219a04b49ae90b103d6090c4b78007044a1b7636e892e92df1a34866812d01824d7485881eb01a60a6449c86dd919e251c09680c126ba034c21a8243217a13b41a7445ba1461b8c87386dd0d221a34342843501820a1c36790cd025a4d7485881eb01a6090c10390bd08b600bc027805700a6082483e93fd21ba422477680b106664e6c14c90d5218e24e427283df119e25a44c7843110264d8c29985110bc6179c87090e888b71a3c21a80c1050e1b3c096935d214642c40f58243040e07bc10d896f077e235c8639089273604dc003845a92df03048668435050e1b3c85181ef04360f644b753f3a7b624e29f2d0e7066641fa9cdc12d01824d7485190b103d6034c21a8243040e1a343478299127624f446888d5219a24c44a983d9273608929e0ca2b14114eb609690b103d64e7e06982990e4a4e7a9b7c93d27ea4d9a480c435040a03048518207217a07bc1ca84650892435486684e507be3e02466c72721cd116e1bf931d04490e36466800e825b10d41218207018242f40f790cd058e4eb4105812d09ca435446b844b079a0efc84490e9218e04dc3d181ed071a428c9e083d906fe25444688931044e0894371806121ce41fc194937a871b433406090bd025a139486a844b058e07bc19093f3054904b616380d3018242f40f7838d21aa116c85183211202006c05f80c5025a41fc6058c1305ea439c39c86f5054a12c4120490188b64f94851445b871a435416390cd018207bc48083d9218e116c9b782a305520ca49fcc73326414dbe1c690d5219a24041ec90c708b64f041ea81e9058e034c21a8243018242f40f78023018a0e7483f86a9054a0d3c9ec93cc92030e3486a82c701a6030485e8901017e0314096907f05da302c60984b7181d24061c690d50182240419493fb264124061c690d5058e034c06090bd03de0a8c153873921ce0bbc77984b11ddd0e3616390cd086a090c06090bd03de0e34467892f1202428c0f482eb07be4ec411382250dc601849b74901a7ca02fc0628900a7cb10d413890e3058e030485e81ef0f1a1e1487290e70e660c9415353d3864601ac15386a10481240621a827121c60b1c06980c1217a41fc09682f127f2302a1c6c94727a610d49d6820b058e034c06090bd03de240458593fb21ca4c843c6873921c60aa437586b3071a09c424190cd21460f7c9f28f0ca7f710d49d6820b058e07bc39982a908d61d629e9c0d3086a090c06090bd018a41fc178834e920303049e98901128e10d416380d30486030485e81ef054e0b841a753d3886a4eb410582c703de1ccc15484670eb14eb616390cd01a6081c06090bd03de4f4c9fd86cf0436013c9fe832b064e43542728f0326421ccc3ac846727594ff60698207018204b460653fba7a610d406090bd21c60a1c9fcc325272d4f4e16380c103de4f4c15393f38e6624029e9c2c727a54efe9df93ed8dd64f2a9f2c80907f94f760f483d906f94f3617093b100c243549e68228a7b7285c4a3834ea7a7004c05f93f2a75b004c154494f83d20b84113822907c2018486a832720fd034e86680c1217a034c36a90e5056642c434c82ad03de0afc83e80bf0552112c86a93e5218e10e415386d921d21b3c87184350486081c40c894f09ca0f5c9d653cd8dc60ca487353b185c207a41ef8227044a1b8c03090e7065641fa9cbc78521cd253e0f687a3129e0df20d8c8610eb1034e15680c1217a235c84480d30072010483e90dd0b26439415990b1018207bc81b80bf0b2606c24a7c3d707b2435419090a281a70ab446b9089018242f40f780d321ca0afc159907d2162013c10d83bf218e0f3487490cd017e03040f79037272e179c4a75397a1ca1af405f8207018207bc81b81550702253e86e81b18b1206c4480c7392641034e15688d72112081c0f780d320fa013c10d83cd077e43a486390cd10e6164c86e86c302aa0e02439c5e70b2643721c0c4ff0d86179c28940d3855a235c8448207018242f40f782b121621ccc43990e9079a21ec10d93ed279a0a9c15490c70872112c09b90d50702235c84483cd040e071c069438183da0b8400380ad20fe0cac19190e721461b8c1f093b10459034e09b81ed01a6240447685e3119e1fbc4a787a10701235e0f78053272d21ce15680c1217a0ac485881ef0e66115c103903711ae086c1df90c7219a4f7486e858710e61d62480c15701a6240450388f08b0f161c33553a9919e253c1bf48d7818242f415890b1055a081c0f7801300ae4f3415490dd218e10e427f86c30bce07b43d1813707024ea44a74435840e030485e81ef086a0ab49c490dd09fe235c10b8215005e013c029907d21120ac485893cd079a431c87493db2199235e21a82ad2712437427f8207018242f435a86d50db2439487482bf20fa4f4c1e583bf2112431c86685e70082235a486ca17129d238e471890ca7d3224c26c53e780e218929e5c8930ee54e9e37587148f9b13fc28987cd132b) (q (ReplayFast.packedGroup 6 0xec38f86a1055a07d40f386c101ae10e4224829b21aa24f449c8a07142e249c09681ff05c20bf417b8243026b41fc9e490a281af035c47a86a903ea0e6c1e08134920b206421848f5828204d60e3908881af003416190930d8242c401d871f0d520ab486681f503ce035c2f188f513e20e6c09a814121120eb4482815693e302c401d82ad03ce10e4232829b127a281c493820303fe106c2108c9c91eb178c006909300760ab40f3839f0782080c844892913e6240c9d040d7858642c405882ad219a003484986c100761c7c354869903ce035c47888f5140e274c49389f104061d241cf83af10c21fbc87453bf8156035a9d6c1e7048e0c1411353a9801a424c186830f2146435412393b0a74700440b4539f99b238640ee8d86a7371a34116451389fe144a9cbc1cd0959427e84f90dca6f34e94491537593a6265a9b9c00d21260ad49f1536d8d8a43a29b5d37d1245162e2c5866a920b241410189d31255438639280b1025a4e9414c45898b1219aa581c52f005927b605880d693cf13fc2f38510931f07d435086a90482251e00e839c91ab006c01182410d460e72468c14103ea003484981e726360e6c1ea843908a20894858893111fe0a5238ec1f5001a424c15682bb055e0af483e90b121ca02fc38e483d801a424c0178043007e437484485f5028205c241ac00d2126010c01d90dd0b2641f23a6c0ad01a11b7e49c892f052e0a543468007045104b6058800d212600ec0f38923025a0a6434387252632439416b896e825b24f446a8953025a428c49d88d11262248c006909300764354006909303ce1b7c98c8685044e0f7c86646df801a424c2b7c2472199088e31b8624825b263c491800d212600ec86a81f1025a438c3788223218e15bc1cf86df263220d486e894721ca20f486e82430f521d324b7d0bd04b243323a6c6c909fe1c5438b88310a66159c28885050bc61d343f7494789fe0034849892300764c6412189ed131e1c949f5850f21d214cc3658716906b0e7c0069093106a43a486683ad21120504467c0550bea05c241ac00d106a424a41ed0e9106b0ebc86646df873e003484986b50d821b1436390e521d243743d485030e9a1fbc2fa90cd075a42222b7c6f103e2003484981e7206e080c0fd86b50d8a1b1c12190e921ba1c5438b882b0aa20fdc037823e8447248c00690930076079c21d822304061a2421ac37d05d30f5c8664223801a424c103c3a1219904b6491800d212600ec35d931901a7098486640c18f524c6a006c435001a088c13890e301824dcc85e400d844604b485880d3040e030485e81ef001a1c7c392872721ca439c36a86f505d2086c008804f27fa0cc49988eed05220b9478090d5098e1dca174c223025a42c4006872721ce1bd438f868d086a09c487190cd018242f41df90c7119e0f5c86a832f27bd003621a822304e2438c00686df21ce034c10380c1217a07bc174856f1dda0cc49fe804f26e915be09690b1018215bc85e42e9825a42c406090bd0ade10d411190cd04e2438c1e690e910320efc863800d0dbe439c06980c1217a0ba486a832f1df21a4c27b84ed1de51a4e41a861510790ba621a90cd025a42c40f580d30486081c06090bd09ca4f141eb829708624e8c49c400d825a42c406090bd05d243541728693077e00348634693886a088c86680c1217a0ba486a84e5025a42c417281eb01a6090c1038eed045e3bfc1eb90c726d610e49f9829685d30ba434948cf825a42c40f5820707960f3484490e9026e1e8c9d489468d27088c34990c7086a09c487180d3040e030485e800d1dda0cbc9cb400d886a088c13890e3025a42c40f580d307960f3484490e90f461adc4a388cf1272275c14c800d0d29251e21a8223219a09c487188190d6e090c10389e314021c2c3e5853313cd1a4e1f9936c8adf0b9417490d488b71cb43ac42e9844604b485880c1217a0ba487386f505c210d413890e30f1a15bc9ef4293838607040164223825a03049ae90a3216207ac21a8243219a0a1c36782230526431c1ec82271262234449d895108b604b485881eb01a6081c0f788d7211204dc1bf86930f460a6487480b1079a4fbc83e445b825a42c49cd93ac8527088c866812d01824d7485190b103d6034c21a8243052643541ef82271262234449d845b05b20b6c83e90e501621c9414c445b877e10d412190cd21460a4c86a83df040e030485e84e5025a42c40f5935d0446089c49788cf12d210c440980d31262234449d898f050e1b3c0f78b031dda086c19b802f009e015c02986eb20fa4374844936301624e2c299829908721a1c9bc85110bce43a2149c43501820a1c367812d26ba034c10381ef0526116c1df8eed04360ccc02793fc88b70a4c111843501824334096935d214642c40698243217a439c393845b27b624060f5892f127208a436ec0070531116e06090bd09c613bc87583bf089211e443c93208527088c866812d01824d7485190b103d6034c21a8243217a0a4c873872708b608a400382991272233c4a384ed21c1116e09690b121ce1c9c0f580d3018224c4468893b053202c483e82dd26410a4e21a822301824334096935d214642c40f5824305260f5436e822685270304096935d216207ac22d93cf12020a4c9fd4901825a03049ae90b103d6116c9cf48ef943223ba22dc4350182) (ReplayFast.packedGroup 6 0x2bec006909303ce0c3418883132146439c2de86e31d72228434a87671d8127be006909303ce0f0c1e090e921121b1401f820088bb04b406b90cd03ea11749d4892f142e248c22f445d9d1e0a8c15293b500361a8411e90a2853701ac12041b1a1aa433400690930536439422e90a30362090c13090e30d921bc438b81f5034e4d240a083c1030e0e520d8d0cd01ae27bc8758193025a07d400690931de225ac50c8a03034e05041e09377073643a434d86a90f421b1440b81b10f914e7631181aca7231b249b6c6f104ea1c524f7c4fb13dd3bc686684e9086e204c40d881721c643a436483c30f5221ec3f449ef90f211e41e081a688bb064c09680d7219a07d40069093048e0f7c9da845d09af079c4b4896d142e27cc4978929044e0894342800104010a6e09690d501ae43340fa800d2126079c360829b21c61d2426b896912da285c4f9892f125207f410085510002428c1ef93b504491d2600690930e8204b406b90cd03ea079c121824721461bc4482907f0aa21d248588725016a0bf414c893d140e249c9c2908902820f049bb839b08ee11fc3d684fb10f91d2618682a3003608f22a8c00d21260adc16090b120fa0c3405f82a289af435414d90e30326135c00690930d82064c09690d5219a07d40f381fd1246285c49789390aa242c4392845d07aa0f7c85186f104ea241411d907f05c204322a8c193025a435406b90cd03ea4ea415182a50036004c0118027018a1aa439c839d20fe439c1ea8187061210bc9a88ef10912386226bc00d212604b406b90cd03ea0adc16090b120fa02fc151830d21460f7c22ec4e7085d0a6e0c9812d01ae43340fa800d2126098414d82b7058242c483e80bf05464ea4186892f2146285c1ef8969085e10cc27183f485374334006909304c21b040c9812d03ce07f44928a1912d60a6c0d343f5a19a206c40c90eb21d20f0c43b847885374334006909304c204b40fa814107824ddc1ca90e907aa2064219412da19a003422e909281af4334006909303ce0ab406b819305860b5c16a90b121ca41f43608725007602c41fa90e304c207fc4918925142e286449c896b05320a6c21c812d21aa1264243842f08bb0eb41d7908926ee43a2096c2c321620b5483e80b1055a003484981e705ae4394392803b0d8243341fa90e304c207fc4918a1712720a6c21c829905c213d43bd90e70f1243ac44984d909ba1ddc1f990a3050a240409680ff20fd0fd626b82c321620b5483e80b1001a424c01d82d721ca1c9436080d7055a43340f3903708ba112427a85b52146091c0ff8923124e24ac50b8a0713a624e447a89ef132e0a6487382e10dd60fd42a890dd0e92218423d83c3078243a41c090888aa31b342a8874910c21c4c23d8647078206b22dac1f507e61bc413a83150475117616190b103ea43542da845d21460bf49b644d7858642c406b81f50c2a188c3d581ad02820f041cd931b08920fe42da90a287eb060c1fa84d6a6ef07d49e7536d920a41fa9abc6d70fd127c640b87c891eb1c9c47a48d1a1ce41fc17dc7270602043605a829881af035c16190b105aa2344058907c81af0bec85180d700d60c5c0a2810c920b0c5c37882752791051686681f5001a424c121826126ee08f2086c2c321620b5483e80b1001a424c01d82d721ca1c9436082fb2146035c18b806b055a43340fa81e703fe248c4928a17143224e44b5829b087227c486a849905fe121c87386f504824f241fb835f04ea438c0868145271e43a41d78904828b43341cf83c308622064874410d804605140ea810c93e30b5c87282fb2146035c18b806b03ea0fcc11c824104ea1bd49ce90e281af0bec85180d7058642c40fa907f13e20b8417e830121aa439c1f990e18dea090403893570ee927c616190b1016a234222fc00d2126079c22f48d185f6428c16190b1055a4334006909303ce0b5c16a845d21ca41f418a83f309ea1b04392803b053224f45038927040607fc20d84091eb10bee16190b1055a43340069093048e16d417d907f016a0be40308687073e0eb41d7908921d21ea4468468780c20be40f3868704521a1434681fd26f22402343c1e7125e24c450b8a19124624ec0fe8687120116d686a82f708b9117e0fe81fb0d8220d4872445d855a003484981e705ae0b5487290e120f90bee866800d2126091c10e80d7058642c415681f503ce40dc9ef936d05f6439c22e90eb05ae0b5422490e520fa1b0401d81ff124a28644b593eb09e24c8c9ed814107820ebc9c8445d8636224c9f9877709ba16d422f845d0cd50bee866800d2126091c15681e70e4e0bec37182271262286449d8299016227c29f9c31b27fd4db618d93df043a035c00683d527e64fec9b690e727ff4fb444982850eee03fc096536da19a00348498247058642c415681e70e4e0bec47a8a1712464db467a840703fa0b5c9fec6c121c94db6866800d2126079c2058411264607f47a783c926d94fee9ef844909ad4fce87593df07aa4fac991844927df05040fa83c107294fae86684f1001a424c1238ccd06be2ec29efc4f90d014f6e86681f5086210bc40b932321d24f3e0a083c9271d4f160f386bb103607f421893a1924a28644b540d781ae27c616a907c920302d417c829891eb0bec3718900825b13e41b540d781ae0b5c87240d7858642c4058800d2126)))) (q (q (ReplayFast.packedGroup 6 0x438a060c10d01824f8a09ac58b21c9030608680c126e641f40069093206e0adc872845508a6162a060c10d21aa035c866800d212604d4060845509f643ac0a1835706b606c485183f707f20c6418b932f1136439c83f8881039a38b20d8c24717e9050e86a80c1021a0e3c1c28391219a00348498143075a42241d790e9026a119c0fa9381216206c427d90eb08aa035c77d82fd2146091c747836318150bf61fb83f9265e226c9cf8efd2676229477c41b181ae07d481b93b505fa0bfc851907f21ce0fdc1fc89050be605b499d87ea828704340608385026a035c0a18e9106c630320a1c10d01820e141ea81350872435406b90cd03ea003484981e7048e098485190e3120a41fc0a182e1061a42c405a8145052a25fc4f9893e828b138c9cb4143a19a00348498247214607d40a28eed00360bf418493b32161030609a81b106ae043486a80d7219a07d423180c11dfe3bb41ef84a7094a428c7848e1b037e0e0c1cc814303a90e0e0fa86a30f561de4120857900d601c42dd40c1a19a07d400680c1212506c609a810d01ae06c423190cd03ea003484980c11d2106c686681f5001a424c81b824704c2428c87186f1047e0074038806f08c60e6434d87ab0e2e1c543218624826b035c09a81b107060f04006909301ae435409a81b10e9243a43628383073e043421c90cd03ce422401f8451040642c44918a1712721d9c74b8e930826123c2088e9d1c0a33140c1864703591d9e86681f5001a424c0f3824704c2428c87186f1120a08ec83f82e1016a0a523a4c3c3070743340fa800d212603047818eff081e3a420d8c135021a435406b90cd03ea0034849838503623c0c74884270852091c1308cdb1e0e428c871845508a6061c402890506ce076c18c8e1b1142125c78441b1821a0e1409a90d501ae43340fa800d21260eb41d7908921d24e0422a90b109ce3a5c12382610846428c8718f2707f22414417889b20fe43ac79582fd11023bcc18c90e6826b043421c90d501ae43340fa800d2126079c81b8243026a42c40d890a307be4ed436f8a1712460e0c1c28431075e43a441e845508a607fc22ec6c70d8243742c390e48863003484981e703fa07ec362883d21d10e0e86684e71e1906c612181352162043421c90cd03ea003484981e704ea438c35d81b105c208bc18c90e70e4e0a5c49e8a07124e07f41cf80c1875a0ebc84480c121d106c6006909321c61aec09a90b1021a435406b90cd03620e141fb83f909ce3c0c77983af21d211541c1889b1e5612ac9978e20870721dc24041b18872435486681f5001a424c0f381b104821bd4873872705fe0a5c7798eef127a101c503892703f906c686a806b00de41fc17e8ef31dde123c70c845303b504d6228810d801a424c86a813508ba438c35d8285048606c409680d7219a1d244918a17127210c41c190e5021a1d9c7768f010932121c9e287ad1e051d9e096800d2126438c35d8749124a28644b590cd07860f0487488190ece138c99184368ecf433487183c321d20f04844812d001a424c35d87491246285c49c810d125227cc5028927140e23c44928a19123e25ac49780d70ece00348499089007e035c1b485510f9e41f2086c00d2126079c170830d062e42c483f872502191f3e866811720fe4c8c27381cd03c91d9e40c800d21261aec23e88610ef61f3c873814d063210dc219848d19b115462a889ed2161154606b90cd03ea4ea49df82a2870710c409681b1026a090c006909321aa117487186bb0e92249450c896b01ae43341c183c115f643ac9918ef08707090c006909307063c0487584e9278a3c0c24c83571dd910c609681b1026a090c006909321aa117487186bb0e9224ac4e98997050a035c0fa855121ca1d9c85882b520fa10c41c183c30782164c84f4431801a424c0fa80d7026a435422e82850aa243943b390b1056a10c483e47678e664f0a218d0d5219a43ac274812d026a1174871881b048606c400690930d761d244928a1912d610c41ea8ef1125227cc5028767025a07d41cb83950f421ea40a090e9211221cc3e54749801a424c0f389ef040200bc01f9089028205a222ec243025a035c86681f5001a424c13a90a307be4ed426b845d21d613a49ed445d825a035c0fa84fb08ba1d244978a17124627bc23b4749801a424c0f38227044a1b8c03090e720fe0c7c1b4811720fa0ad416090b11342439222ec1f5001a424c0f3845d1246285c4978939044e089434686e3000e018414c90e720fe42c4189937a88bb04b406b800d2126079c4f781fd07064ff209ad0d5026a43340069093048e428c13090e30de2251c06b874921ca4e4436487170c8611741e1883715f713ec501c87908f9251e0fa87ab07f2251c11f445d83ea0e0c23f887b106e1eac1fc8396870713ec43c8478826b06c409690d5219a0034849845d216204d41c182b721ca139c5018eb506b62fe2501d0cd09ce27bc1e08925143225ac9918ef1199a1eb627d90ea870704b406b8cc50ece3a4209ac0d703ea1eb49da82ff026a0e0c85147ad998e3a8c3b3c3c1264504d69da82fd0269117686a80d7219a07d4006909308ba1d9c9d482a3054a02fc399907d058243923b3c1f501ae4e0c0d8812d001a424c4978931142e286449189d913de3324991814126ee0e6c87486a90f421eb43d586c5054a) (q (ReplayFast.packedGroup 6 0xc3483f90a300c20f841168933140e25f43be90eb028a10e443b84fb058611f20a2c0c1218e001486a830d21460f84188907f05c2003484981e7028a0bec156887703620dec84483cf09010bee18690a3219a0304863800d21260e84123845e83fb079c21d82b727c104b600290d505c2030486383d7275213a4858843b095d034e05590e501a61df487540d39262001486a800d2126034c87186cb105e433417e936d2145034e49880ab21ca433400290d505c20304863800d2126079c1d093a904c242c421d82b727c24de40fe40ab800a435417080c1218e003484981e7106a1b4409690e305ae21ec9db90b1087602ac8518319062e439c83f80b5053a24f450389270f0243ac27d80d3001a424c0f3820103630e7c24040ab800a435406090c70da204b4871883505ae21ec9db90b108760b84006909303ce0f841258227125e24c450b8a19124624ec10093bd053a0e9c83e80ab016a422483f804d026b045c074412d8da220d400290d505c20304863800d2126079c16b887b0eb21ccc858843b021a41f415a93bd127a281c49382070405043616b86d110f61d64396872f0e661ab43508005018240dc2c9931f021a428c9c88275105620c438b85670c4201c41ff823e821b001486a80c1218e42c421d82e1001a424c0f3821d07c20cf408b80e9009a42241d3837b12aa27cc49a893f01af08b4003829c800b0014006909312de00140069093062a15bc85140058182431c006909303ce0014851831506420cbc19690bd2162439c83f82af05f624f4503892701ad001606090c7001a424c09690b1000a439415b8134800b04b485882e1001a424c0f380050872043415790bd06360c7483f90e7016a1c9c371936f05390436002844f089a10e409690b105c2003484981e70dbe285c491810d106a07fa002c0c1218e00348498005026b081c09690b1001a424c22f8687124641fc50b833311ea439a002c12d21620304863800d2126079c15682af217a0c6c18e84f520fe439c39386e326ce24bc4988a171432248c4ec8135036243a436287a30402001434a41b190f611f209ac0c1218e0034849839f075211e443d90e8825b0304863800d212607cc1878329217a439c371894f125e285c491812d05760af483e90e508960b32096c0c1218e003484980d7840e117a060c00d2126079c86680c1217a096409a812d07f2035c4918a17125e06c48518309064a43541f990b1064e4f3483f43f3864a435418481b1214604d409683f901ae248c50b90cd001a424c06090bd04b223d434393e4864b0c2417081b1214604d409683f901ae248c50b8939125e43340069093018242f412c81e707be4ec4113822521621a3436e430983620fe409a812d219a003484980c1217a0964184828126ba13b41fb430986120fd483f43098362428c09a812d07f2035c4918a17125e43340069093018242f412c81f503ce0bb43438061216208a418486e30dc2435487390e30e724cf49f680bf21d641f42778430836304d409683f901ae248c50b8939018207d4006909303ce0c9486a83f308a6263c0d88451055641fc85882fb21c2439a229c32521aa04d409683f901ae248c50b8939001a424c0f38321065e0cb446890b088a301ac14d828904710fe6060871d21790c9686680c1217a139409a81f508a20b841fc90b1064a10c483e82cd264110c609a812d219a003484980c1217a096421842cd8e6602fc16682a887f3114417090cd018242f42728135025a00348498259055e0fe2228d0cd018242f42728135025a00348498259061242c415782e507f10fde7478ea308de3aa2184d0cd018242f42728135025a0034849825906120fdc05f907d08630aec1fcc14301ad0fde09a80c103ea4cf49fc82aa87eb04d406081f5018a268499e932087074f1c4924309826a030485e81f505e60bc49bf4135826a4f8a17ec3df0dc64eb214dc6f10535050e4928a1912920d3a09ac44921aa030485e82e5001a424c157843903ce40dc22a8453028604d406b4143818242f40069093055e433412c81e7206e0e7c1d790e9107a04340ff81359246285c49c938b27c204d483e410d801a424c81b845c81af43340069093018242f412c89ef0861030606080d7089204b206bc0c10892030406b84f5021a0f0423b410d801a424c0a1907d0076079c844810d21d60bf487282c1270a248c4938a17140e24bc47881c70aa10c06064866a85fb030427a80d71405043606084f501ae11dc08690cd078627bc8748925102e28644b583088287043406080d7219a07d40069093028604b417e90b106020adc87284f508ee0f0c4f783c121d2249450c896b15f643ac40b8309a19a4c8c2788436860307d406b80c102860bf4858812d021a00348498301062a0c6c851868720fd0c06184830121cd0c2606081f501ae050c17e90b109ea04b4086800d21260e0c8518687061241fa1c1c0c103ea035c0a184f5025a0434006909303ce0fcc2da86f509b2438c12088930d760fd400e90eb03fa4fbc1ce892921121e843d489f321d228143e487cb10c621cc872430183ea035c060814305fa42c4096810d001a424c0f3838320fe0bec180893d1dda281c49389ee8707030406b84f50613045c1b442fd817e4e320d8c1f511a9050e22480c0821b0304866800d2126091c13090a30b6a) (ReplayFast.packedGroup 6 0xb2418c7c110410bfe6ba82ff1c0a07744998cc48f5b19043e442ff9aea251c4188e9d15ea2bdc0c787ad1d2a20f425c81d903fe253c6628bf501fa03e407f90df1d1e0a8c4a88e9f08fe2bec30a863507fe100c74d83c1078608f40a687bb239247c437a82ff24052bee74c8e8f10623a7433f88c10e363a843bb84a10ec62bea4a8c94721be3a640c784b903b203f474787ad1d2a20c474e893b118e18543a48ea10e36254425087032601253e0c787ad0c8224ec0d781ab08fe0584468483d9aea251c0c787ad15ea2bdc74b8477129e078c5fa8cc50cfa06bc0d58085011a04740ad883c95f71c0c97e49338c8224ca502c7f707e5280e32281aa93df0fac4f6c44113b325844e0ca1f12e526e642084e4936328ac4af476b8ed6201a4d0d3c112bd265e2a88a08931f28ac4e0860e900f201c40586b2931726344c5497d946225ee4fd89b092ab213444d49479aea3a4c4aa89471c0925be3fd840d2655251e0ef81dd1d2e3314320894703be3a5c0ee8cc50c8224ec74f8bf510623a744a8884109ca28a45158a1b0ba24da474d896b8ce2259e3dd886892ab35d474989330c4e185c30a894f1d2e21cc74a863d0c8218d474c8cc51d36175c0a689551d4223043a4495590623a7420c81790ff619d4423849d12a222145148a2f1456283c5048907138620940d2853b0c1d254641888ab1d39253e0f186411989251e75088c10cfd24fe2e893689277231c33f493986e24cda499c7c917e924be266932e924f22e433f491f8bb605942fd491d8c5e1c0c41249118de21c5a485c6090a9923d6402883691ab1b3c10a48d18972233403181d8864b232419248cd89721a240ff8881837600b2439c4b3265d20f60168835837a074a418cbf50f9f18fc3e4c5d10cf91eb6262932e8f4304740d74781941e258a3bcc8030ffe1aca3b3ca1f143a21aa166c2cd14511d26260889b0cd20752397c85710aa1aca393c859099a2282390c5db0bf51c7e28a85f68e3b1b243ac46f98bb617da054c1410729029e053801101511bde3b5876d0d651b7e31f88bd0cfd1b7642288688d6b191c0d5468d88160faa344c4b90d0f063c0ea45f38c8e0c322dac8a30679162e0de80f303a515be4c689668aa328ac51444f1900a063c277c38507fd13a633a87fd09222212272c6750ffa12a444244af846e1012225c639089511e63fe849107e51176295856c88ab287c50e445394420fe42f64451937221a45078a208897232433f443591920cf2218c64706350fe650789b887eb13140c7932e87e719d442088a9053a22141c1ca1d06fb287c516437b8c7e0ba219ec63f0cfd0cb645f83258c8e19fa18dc18303550c4e3758898861b061c0d5430993aa247217dca1f12210ba6461867e859b28ac4c142c5830e20341ff429d91520a5e4208868852b060c99742078c7220da0ffc1bd03a907f602181fe83f314542fc41b18df21bdc31241458e721dca055c859001b203444d4005801a424c81b80ab217a001415682af057a0aec85890e520fa07cc39982cd08ae11642c5412d93aa242a06bc04d263e03a2002c0ab217a001486a84eb01ad043614f848081af433405590bd05c20304863800d21260e8412c834f0706117a069c927140e23c406a40b583e602fc16482a88157001486a82e10182431c006909303ce02ac87483a90d8a1e8c05a843b21620c44186831320fe428c873806107c21b8c116892f1262285c50c892312a20dfc001856f040102d606090c7015643a43d1800d21260ea400290d505c2079c08690b101ae428c18b80d320fe02d414e893d140e254c21a40d7821a42c406090c7015643a43d1800d21260ea400290d505c2079c1f0837d12aa27cc49a893f025a41fc18f90e70e4e1b8c06b412d816a01849cd829c821b030486380ab21d21e8c00690930752001486a82e103ce0c44186831320fe428c87383e100c21b8c1be931d045902ae0069093028a02ac35a86c121ca04341628733277504360a280ab000a435417080c1218e003484990b1087604b483f8317214604341f0893d140e06c2086c00521aa0304863843b001a424c0a280ab0d76438c36090e50d0a0b840f38297056a043483e41b18d121a140f3893312a6089c0fc837c825b001486a80c1218e42c421d81b121ce0034849814501561aec87186c121ca0b840f380eb016a0cf414e9391127a24ec4178a0714324334875893312f6220409641b1828a02ac342800521aa0b8406090c7001a424c0f3831306320c7c85890a320fe10ec1f08061016a08b49cc829c828b001486a82e10182431c006909303ce1c7c34680d321460f840d890e706260c7c0a290b120fe439421d8061016a1b441168931143224ec14a82ad277506c638f87270e4242c487282c50da24eea069c30d0632233485840ab800a435406090c701560ba400290d505c20304863800d2126079c06990e706260c6418f90b1214641fc21d8061016a0a7449e8a07126615bc11240d38d1e001486a82e10182431c006909303ce1b8c851830d062e42c483f843b016a0a7449e8a0712a6081c1be40ab815643940a280d321cd051600290d505c20304863800d2126079c1898319063e42c4851907f03fa0f84030893d27ea08b2069c0ab21ca001486a82e10182431c006909303ce034c50c8925127625440fe90b10622))) (q (ReplayFast.packedGroup 6 0xf1c9e8533d83e24d322aec6f50ab9431e0f9933c843707bc10d421983de0862291c5030a451ebe2ef87ae88af07cc22b41478bc2051a10ac1ef0429085e0f78216842707bc109423f83e208fa120c1f104810a8e0f982a2847b07c411e423b83e208ea11cc1f1047117fe2ed85fe8bf3176c2fc45fd8bb617f2298c5050a610aae0f982aa854b07cc15242a983e60aa2153c1f3054d030606090c6873707d41cd439d83ea0e721ccc1f507310e560fa8394872f07d41cb531b83ea4c6a9ccc18726754c8631e93209d2713147494bf589762fd2482c1f112094e0e0f99382a72f18f433f539182024d628e4c34523914e362968624a71715e42cc538181fa4dfe0df84c903ad4dee4cb8820a6e7011404f47df90ea167228dc5db0fbe146a189c80b06254db642690bca6cf188c0d544538f8e114a849c5cb0cf92426484863f2125114e2eb867108a541fe4de8a24936f228c33f445390d2054422949099e4e425467082ff085a049c79488b10e0a24244db8f250b9e4da24dbc6330f762544046882692133c9c17f8705024e3ca484a8ce1085a3c8403c89091e4a41fc9b449098c6605344a89367136e183450f890903494d9e31987bb12a24d760468822a67f03cc07c802c92a318cc3388950a643173c33e50e787fa21a2853c5c90b29257e3fb88a5108219c43de8a1d10d10d9e505881c85d3059457d4127824e18fc4af4127824e0bfc85382e912be0d3430a884d03c633a445c863d116e1c1444d88990e360d9c95e50a78c82257a4d9c8e109e523560f788d492bf249c174c12712be0bfc4d990a70c7e049c4d982ff12be0ba4853d0a721ce078c6748ced115a1fdc33a884709164c82514c1e319d926ce32082e9024e0bfc5148429081e106c7878f07030e26ca991c149035526ce5878b1103be06ac0d78e291836056c04281bd13654c861a6888524070b342794a29824e480c17f867f0cfa228c51492fd8ba2307a514c84709164bf45148a2b13064c761a684f2a5fb19d444288870fee306c3b085cd1e71480e4af867d0ba23042427c851109e1aca8e4c21f24a5267e507899e922f263448b50eb83c62e9a873c1e319bd43960f18ce8a1c720945048a2b0cea28a44424953940e254a093c37b024d1f6640287d9106d25ce4238675093a1ff4442437d86fa25ca84fc847093a24e2093c95f1e2a0bfc793909519c218cc216870521c63cac42688b9213e388460982ff1e4e10b433f868121be1854790871b113601e486784d5024e3bcc1a292a2a1c73c9c33a88470fee22ac4128a09145628a4442849d09463c34710818f1d39438645c8ef0a1bb105c866c7fb1049247e31d891ea17b134c0064e9d908e19d44428883090612843b081d91d3a3bca851c0e3005917ae2eb85ea92bf257c0ef90a2a14f10a42138ce886cf0c741b350a392be425484fc1dd19c1425e293854ca12b1904849c67d20ff174460945fb8c7217ea83ec801106d236600789d311b10b1626382c4923f1f8c48f50378afa19aa4afc37b12be3884784895f1c520bfc81b87051c420d3445c8e2d114610a45ee86410fee437c33e8e230b8617343178e2513f320943b089f9142140de4af8e211de23c260f18cac937b27544de4ef18c8219fa4afc37b12bd3bbe036810e9d3f43b484a824b214d26ae51589aa92bf3bbc17f895f0852106c2358f0692bf3bbc17f8ef112bd258e02280e892bf06fc0f183f519d22e9c66e90df0ff6338c384862f12be4cbc0eb861702ea03ac07e80ff124e19f466c8ce519da170c24a8e9f0ed2258a4afc3f519ba1fec0df8483099a13246768cd90cea22b44128a091456257c5148e9f111205d43b481d301fe3392778ceef037e0bfc3208183052a19f4493867f03a6120c26485c311460d3477887a183061e82778cc1b18161c1460f8eed8cea1fdc7764eb99d721e72777ceef06f63c9a777c85305fe3bbc6708ef11e113a7e2538e9e9e132c1c0df82ff1e120fd499781d71826185c0c690df01fa19f411c8f211de6047c08e8079212d3c2658381bf265e075c609861d01fa03cc335873d054d3bc67778ce1085a18cc24184cd098a13247958f0d1de61fdc0bc821f07de257c51589071826437c7908079034a052c2358f029ddf19041fa8295124e19f433f8f0d0906132479585c311461fec7798675068a1c14776c7630f3a222475cc55113e917ee2ed85fa9d53181c30283ee93f7175c31581510f8219bc2f6471f8bb61c7a0fcc5db03f127e63ce85f793f627e2162c3850589146e28d85f69d47133414a45fb8fae17ea4d9c18303a606bc0d580f313653a8692b826b267d26ce0ad808492c719d44b2896313aa283c4d98a2f0b4e195c4454e9f843e0fba4a2c9fb12893a760858f22943b20841fec3fd14393a6e22a89849d3318cc33885d7029a1eec2f68e97811a20824a8c5d7029a254274ac16702be00b2749c18f1d2306fc0ed4e8f8e061532702c5790cd520f6336883c87fb287c50543fb87f6188c1fe4d75922a2754512483d90821fdc2eb862b0f7620f2663c845198b1ef4434490b921620725fac80d11752bee0c38af78c7606aa45dc8bb12a92bd62eb89518f7617b24a7c7030f3902ae26380aa928f16c40884933898e13ba41ec5ed136e26f450f89d5141628b4512881d11061dec432408da68e282a042c08d010a) (q (ReplayFast.packedGroup 6 0x20ec42b88550dd61b2c359545f89424f32a2ec6170c2a12c4277545b809e086aa2cc7f71041515e1ab822f0505272e4e593750a1d51561988774a8a710b43828826a8a312ec397889aa89f2664496544d8ff61034411544b805a51260de810503a5511e3b088410aa2502444380eb09060762a22c5310c49510e32081aaa883286c432543f8bd250f6046881ca84f21144e25095933e26a42a68175284d001684a80049427269c509543b82fa26e43fe9439935228baa1bc5090b3550d6365875328671a8c3f44a27888225e64bc8a26a0fb22f483e5431830a028aa17c0bb01d150b62068820a85721644505429830e509e03a81ae8a5714ac2dc5425830e06baa11c9cd133e4ed29cec6152739508629186d30b31507e0ed941d8206041c016498d80d62632384c70921b91c8e39189c4a83702640d3541983a606f409f802ca82f02640d7541587221ebaa09c7fd08bd1c4638886b29217267c4e6890aa823188c0d7540f830606baa06c5090ad5502e28485eaa81315444d588410ec2220c30485a8a80f019c14154058a121ec437c536d91724db2609c4d303a900160028c12a80710944105401a6c215329ffce970bd94ff633a81790ffa269c5198882a7f7168c4be8882a7f3285c14453f38cda053c3e385eca7e3063c40684d307fd4fbe067859aa7db203426988a0a7d7018c05053e591622104874c7f721d14f8e26693daa7c302849efc01d02d14f6e42c889a923725ec48d53cd8ec6221a9a1c60d104143a63b08882a1ab14242ca50d18af61aca866c4cf277d42c640483890f5d422632b88828c1f183c9af854c9e5718d433d4f29945a11549e04f278c6610944af4f2590821fdc4414f23804605a2790c6cb0ea61a8c3f34f1588324332786c5270b49242e3dd870312153c0e304881c9b1b1b443ac4ce18af619aa4ffc19113fd00160028ce10f92184c9908f210b8a3c8c9ac80ff1b193bce31f88c30cf51f7e9d485150fbd00162e880049c4327344cf8825034215326c6ce2103ba363274ec19b21a13a3e4d8896e961716a44be8886961318d44934b078b461e5c4fed34313f92c1609f81d29213149c74747f1831200b2374c7f708bf210444241978cce1702060c1d3037e1362002c909048633845838b0b0fe24da479285d70c5a3ca40d081970f9e3c9c20c84251e1a3c0c6c681dd1c42063c1fa858b1e2a42240028087011e026c0168f21027e074c0ea80ff01fa120c2698f231de63cac33985270ed21fdc42389a9145e222a002c3f51e2a063c2c58f0326d23c945848b050182001422f8ef30546248c85882910876435426983cf1e5643a43fb90df0f661efc40c88171e421d8c74e89eb0d2a28bc17185290dd142260c79089010e023c01681bb27994f5637d8838a79b0e1c0a34f298fe2067467047f199c24da4792862d0f9e3c9c9e693d50fe23ca486f86811e42228c45c8f2b0e061fdc46f8824a7ab33849b48f25029a36329e9c08d0bd14f3667093691e4a18b43e78f270bae4f340ca87f11e52437c33e86811e42184c45188b91e561c0c33a87f7104a28245058551131e4d1c29c85270bd63c8c32788830eb64f462bc85b88fe34da4792862d0f7619b42f6934714161fc29e7c5270b511fc686f86811e42228c38188268fd71d942d4469b8fe21a6c3f553cd833633829e4c189028d236646c89caa78f211c44253c5820216fa9dbc8b9276d4f0e45c80aaa78319c436e53bf845e100a9dec23127a94ed69da881ca7771ce415453b980ae1b6c10d53b7901a25529dac6090a894ece4268898a70b0e141fd53318cae21aa50fca1f01a942b63b184a711113bb63a08598945708bc1fd4a1f801e23c250cc805107124264848d8c942f011c02585f8941f0644506c0690c49281e28f86f893ff062c01649f383d64fc24f5c8ab1dd923360c788cc91a3063c46847cd8d861f320aac3a502a9278613093c491bf18c446f483d915620f24eec407265107f636381fc93af19c414e49d583e64f4a480c1e91201274e35f851293a310a485649cf83ce4e12112c1e9044926360f8933086ff07b41bf422983d208a2116c1e90459089e0f48226853307ac14c450f89fe143a288c4ff0a2117be2eb85ee8407079c10145a58ce616922f6c5d70bd917a62eb85e88be3175c2f848858cea22120e7c677039d221e33a8886910719d4441488b8cea222a2d4c6730b51168e33985a28b4f19cc2d3420183ce08020fdc1e703f525e64c6897892bb26344ae49c793aa271a4d3c9d5134d24564ea8914934727544d1400f940e003a4c8ca191321249650c89248dd3283c37449a9941e26a24e6ca0f1419256650789589387287c4e14957943e255a3d2ca2b0f49271651589c492e328ac4b84981930227aa4ccc981133115de4e9857691fb274c47e48e993a623a24bfc9f312fd25b64f9896c920727cc4814695942e1a521c6ca17071923de50b88f68f4b27fc3d246e993c21ba234ac9d70d29272e4ee86948cbb274432e49c9939a19724e3c9cf0cb927164e4865c9387272c32e460f938a183a4d4c9c30c1d269e4e3860e8aef26a42bb48d3934e15da007c8d3001d4ec6370822b83d208aa9d6c6cb27714ea631b871ea73f060c0ea48898cea2222993c7fb264d02a60fa80a8870301041c0429b83e20a6a9cdc1f127914e3e0fa938ea69b) (ReplayFast.packedGroup 6 0x214c33555878c8e177428288052b0b061c3125583831e100a07bc0f70afe16eaac0c22f0986100aabfc5f50a45518645484e8887f132c9ed443d887e196c21e47118e1e1c4239ac6eb0e6a1aca437c63f117a200483e889f28c2226a433c8670c9e21ba4ccc7470f351ce606287391331523e319948f1e2955f631987fb02f23c5420c8a0913620fb2abdc5230b2955e626e822f080155de631849b18a955d6378826d0d9e085c008823caae7127c716556f85460a94009956ea6e704849b9557183e60aa4355802caadf1a6410b556d817e0a8aab5c6cf009e085aab4c5630149559e367827d0092085a11fc277047d559649588e900f5558e6e28dd3093a37f2ab0c1dd15d923c64788202aabf077454a5549aa9239d2aaece4f1f9a556e2518fb88e9b071c3a6423f8de2019c11f55598e4a0a62aabc99f212d55560358238aaa7011c051555180ce08f2aa7c0670de208f2a56c05d00f54dae1c383fe8e531ca439594ad10d93a9e9b58ea6aa9b125c248848b1c9923c647880d0aa9712a424e8e5caa93126c7f655478dea08f2757c05f04553a9e03083072a85381e7538eaf0946381aaa2c1a100f5550e3718228aa8313741ff553f8e9e1acaa9ecbb12a772f9c0ee8bccaa7303148635537833a324247fc2e711fe0d3aa58c6f52735387e01d81fa8c1b12842558e1e87d30544a5843e787d218341f35535806a4c62a2ac72d0dea16c4a2a553380764c6247fc8ff0531266619582a691d7266447554878816521aa69c4bd29a554c63fb88ab110554be1d683a3243d48bea9783ad074648baa97d239074e4b32a96c6390fae1be2a95c10526891ba645286e88abf157c366804b0a45030e09f80c30059517e423945eaa53063c25c81d8a84718bc3819422aa4f1e8c9ee55258e062afaa91d5230812102c66955239a1e105475e54f58fee53d2a90c5330e2542663828d7c9d6f1c0c75b4b3f85fe1c1484c4b3d82820e72403cb3d167e201aa8fc01f0042201a982c3d913c119ee2e4867a92bb1f044ae528ba52e4a7c21d927892bb27ec0a889bf12ba0ef290ed28b0742487295ad3830e72115c3355157a51e4ad415782b30562491c98282dd22ad547639c82a4aa37022401654e99c8e53a472b48bb9176185449d5231a63e53cc074522da45a546c91883b12349546e1d783ad23bd48b696791db076648b2a8cc7c126b9545e36a8214931b1bd44c655158c6a19fa2b0c87f29321582a89cd2d0f7a34ba9e3c7f7278d17fe02985feaa23014c02b85f8aa1f1a943558774aa1b1a7c00b86b102d21fa4390550b83d207b41f655098ca6168aa83c6570b4554160ec86670c421702a81c9cd123953f62e48c3ca63718d4a7d87a9263653f2a80c6d10fd153fe31a94f98df253e439054fd8fd21b5c2fc54fb8e421be40a094f980aa05a2a7bc8a5108253d64108997110507e631b81f8a9e7013402885f8a67f53ac99f934fa9d607640eb818d269d53c6403889e81f703d407d802c810f023c043802c85bb013c16e489d8176043a3b5c89b0ed62272a77c1bf03ad53b60858df0a92725cc2b79492a9d706ec0c481d4a9d30dc473254e7a89e143a9e4c1bb279152be0dc884513d9259624d817d295e06e44b28309039d539625981d6a9c7062443954e190420ff443754dda9ba17b2a6fc9fb02a253761b8895aa9b723a44f454d9a13e0df44b954d791624c223f8c18d0fe153560ee8e82a9a703f40eb54d183ba3a224f6c371093627b4a5754cf8b9a1a02a66c62b0c5e34faa63c8c1298d532e3fd87f71b95532625e80fd03b1531e33f87498c2a185c3a44a1394262092a62c63d0ba615b2a61c8ab11623232a60c6750ce63202a5fc1dd1d0952f64588e988d0718f42e986828c1f19cc293860e9f531c0c7d4535d8c564d742f654bb8ba21a02a5cc1dd1c8952de08581d6a95f05f4a5754b581de246e48d81cea9671d849fe54b18f8e47c2a57c49b12dd52b64e38a24a9571f0429c54a98bda256e4ad83b891e34e1c47854a78ff61fdc7f054898c2e19faa36c7bd29113d5e0298e338db2086a483c9070956128472649079c62128c7ab4823894a12742548e328c931c0c4f5453b8a763ef47ef84a11eb914ee2528f67093638e2252c4a50932129c73445398bae14e44da89bf268e263c4718a0b034a14ec41145ef820204c22b0c7fd1a3d14e62eb86490bde14e40d2890711c6263c50a946c8a7314e42a0898f1412208a2aac5610aaa1892376c6ef0dda1892a52c5bb066616e216ec6d505ba086aa51c7f70ff63152a50d07f052d527e3e08c42a93b1ef49bdc84126f62212a4dc7f70ff63f6aa4cc7f70ff6348a2b7c56f1469525e31587bb0cda4ffa4adc9bd12b5525646e892ca92712744b754918f821ef46a8548f932e25caa46cf870f763e22a45c55112e5522650e8cc6a90f05e44ecc371093a1ff484f89d907d523fe47f8948a90b1fec74c5483813a061c9a441739082128c9e08383110905b621291e8802b05cc00a816ca903106470e547f8f762082a3ec6f1048151ee1c883850fdd51e600980a0a8ef18fc47a547588aa21a2a39c7631111234e4ed88d293ab03144ea54719082114a48dc91b0b5151be42384a111094dce0339372a8071ef4a01546d8a6e208aa35d4670bd151a606794678a12165aa32c7c70db9518e37d879ca8c3))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac6815681a8462882b3fc4232ce1556e254955a9daf1c143818ed6acfb30e42068c48acf70814144538d901e4e32b3cc80d098e50aa9dac62f276959de3fd94e0aceb55fc16695d8a87f18aca1f56738fee06e4251884703da56dc5168a2f1382273440e83a508814ed62f489bb268e4d7c50593b4ace31c1440f566f933e15129a1c9cd2685573eae78866acdb1c0c78a566b8c6a1c82581c505160559a622a8866ac931ef4b245667884a10647c05385845e4e12b32c7fb189150164e6899f104e50142a25663901a13444505661845e0a02ae4c5272b91597e43295f9144a18244d1854cacbb17349b4565b829e1142b2cc8cb2a29595e42088451fd920863fd8413104159563648712aca708bcaf854338d2e50ca513ca270db9594634e86af0fd1593e35286af102257bab26c69d0d4a1c4ab25c6ed0e250a6e140829b051159263dd8fb08d4f1a7c35381f103de591e3898282a7ff18ac9ff564588060fec404839aac87128c69356419412154444449c993522722223c42508323e220f6c7f7108e128c87141eb83d607b4223563f82820e6ab1ed2a52c7748e415d914c8a5f08e411d806f0361088e2978222ac734e0c3355197a5fe07348cb56378e660aa274ed08b1d394f6e46084b527b619fab1ac99712393ade3828eb6ac6718ac57a563182820ffa2d5c5ab0cd5464697181cd232158be20c8f8aac5b185430b83feac571a6435487e8ac531aa41555577aaee128c2548c46ac4f230425d800cac4b1a6435487e6ac4721144208ed4a11706740d0908aac430fec201818b0735587e95292ed0f0a4bd2b0ec80d113d5106422942728813a7674e91e4ac37331c38195fea84f19dca1356198e660a92b0bc42528d9585603a8130ac2724640e7549d8fee52722dec1010b79584614f8336ac1f286c2a889b8a80f501c144560d939a5162b05c69b23d14e5611786152729501ea0380a0ac13128c9e353db8c2a4f6aa16c7fb2859581e25f88ba812f025c1048280ac0b0a3422156038c2a185cac05601942e06a2affc3fd103d26261a384870eca13cc3ce85f71311553638187051801123e24784891f81552eaa6954b1cd13a6e2798e9b10cd117631e85cb08b957f61a68ba4abf70d341a582fea70b130c9c253b789a24eda4aac8b912a957e640e83fd10c916fe33e86130b7d57de3fd87f71f9957d6afa87bd0f763e6aafacf9f0f82405aaf9c351045e27fc1508334abe3081414055ef8a0a177431240db81b6038401653d38c564f4aaf6c319062a22820a3c38b0302051aa8bc6110c3a06aa9b3c61526cd4c06a8b82150db221f286dd0db2602098c92355eb83ea07c420055e98c36177c1cd8400a5cf4be48f585e725cd01ce2978072aa971224aa555e780c6011405148318c5620c2af2ca2d13821102562cac5158e00b255acab7156a00b284cc703213127e63fb89f881070594a0d408181020004041481f903e181441353d3a7a6209aa13c1b9284d578e0c3941695b313444068187277d2b5e56b8ad900592bae5758aed005939863b08e60abbf19fc30a95deabc313249975489a9120762aefc84d09aa226aaeec7f7092e0fcaaedc7f7108e1d849fd55d9869613caaebccd52b023482849c63d212557560ec86170cf9574e24584851b9557460c784cf03b1573e83f85e8ab971734ae595cd8c2619f2ae5c1010ede16faae4c7212b7e1ec4284882726c21512ae1d5c318c6124462355c78cea15444c786552b6d57162e6867d0c26185c2dd866703a51ab635381f103e61ab43b88336ab8712142458c54ab7b1c143818cceaa9712142458e5a900f203440354f78fee53da4f6c1b913d950264539408a8a718cca2955278922552a856c3a52a4d241e3fe90ac9047241c43f88229e2b18cc78a47a58bb21e922bbc5010aed55fe45695bcaa571b5cabf5461908251829b9c27326e515fe2bf952aa99b18cca665477919251da83ec63f20f9304e0c78c12a7e718b49f941fd83ce07f24e9c03d13a520f633a883cab83060c43955bf8c6a17e27abc64112750f461e88f568a3718dc28d55bd908e122cadb55bb830e510aadcc7612a0e221aadbc7f71109088e2ed82229d2f1eec74b85e8926720344994a1d8fee287414b455380d2154c29855b3837e5622ad6c1bf03a556ae0c181af0b160212acec5dd0a0a191c4008624ab37231ca8a44518f8e11442f65591ab2a140c357869d086a56acac887e70fd218d4ace85f8ab2356ac21a959b2b2a29d453695ad2b22290453295b314fa56d64608ef0ab6719c445893e52b6328b4ad7c455052d566eacd90a78a06141c85355ad8a0656a43dd8a68ab57566cad355a98c6a1be2accc5070d56141435285cd2b3216eaad3c5030a0e17442ca52498a061414352869d0c7a174c2b2856701361c5274fce9f249209ac131923aab4b12fc27e55a38a061abc34e863b0bf21be40b287e8ab4341fc433559b8d3a1aacaca87590a06141cacd959101ca567e2e88596ab371a74aca86ab0eb2072c77888c108ca566aacec1652b21566e28386ab0d5e17740158027038a217c335559982021dcc2dc51afa45a47a41d091aeab2f09e410b5595918e3bc4a5d9590ab272a8c3818a98a49343b493882492491564652081dd1471563eac69289057a49e2ac6c2af056e4a92ac5c5dd0a0a56164069584ab13) (q (ReplayFast.packedGroup 6 0xfe42e28481144234d407288670af23bb2285c82725764c8469987030ba25abc31587bb0cda1fec40e95dd287d03de1cf882725764c8469988132976232c3e486170ba232745488a932d5e072c1ea80f71a6a142c4998d248a171c0c33687bb0b8a4ed42848af50a1618ac2eb884510ca5104b55965f2bf215cc4fb87f90fea1e7c34a826512d210ba07bc7c92d3203dab57c7ad104e4aec49f8d36ad5b28b4b55c45512d55aa6211895ead4f4d7c84b56a5819e0722369c6d30da21be2b2dc7bd285958ce29380ef0eca27f29e9c0eb26b1209e95d882703ba378a4ddc04d02d5209e0ee88269237171429380ef1235209e95d88130f9252ec30b88cb1376209c20c84251b8224cc6d84827a642376c38187c90c6a377c3dd866d0ba218cc9e988272bbb1424505845510ce2bd63a087470b3a039400249bba642376c38187c90c6a377c33685d10c66072c6e68865083210940ce81a11b8236c457a80f7137637749af85c5212d219642287bb0cda175c9e988270a122824505942708aa15c443287410b29573e3698758ab9b18cc20c87fb1425572e075812eab931d0428495ce88a319b422851918e8e464248dc49f0eca246a3f5c5270fd551fe336965aa8eb26e4a3a8a2ca5ff1f5485852bb89124bfa648c8cb0d0527fe031802c8913122443f81e103be138c40996592d1227fa511c62b28fd27feaee8ca28a6b012c099448983be12244ff853514462f243fd8413192205240b2949717a532465e484130c824c845e7867d0c5e1c0c2e185c9257657245e84a238f5a14d24c7c62b0cda1eec41083fd0db91c2631787088a6b27fc0f081df0cee32a464c8ba10ff6104c0be93210ba21f2464f93690c4e1c0c48e8ca3141228442eb898f0bee14d42938ca12b964f4464a875b068e1e724ffc1df091232444ff81e103be12246548ba1264217443e48c9f26d2185c3818ca30f7624cc2e89369194619b43e486272642327c0e58c9b01ee573436e8ca101ca288c2e28c930bee58cab51c703193d5a863ad93d0ac671d1c3cf49ff83be12244ff8c9185d21eb45ec8bd3058a58ca4ffc1e103be2e8464881e103be32a40f081df091229fc540880d067e0d1c1a58c95192613444ff4c9183c2077c1a68c90ad3f05dc0be8d20ad3b00d410041478382051aa10d4210b2d594e1a38c30abe7024c0b081a693ff08bcb298403011e27fc07a95f2ad371eec36e5579aaf20ffab0ac0eb2c2958ce3dd866d0c820c340a4963307f2288436e87ad179540de81b802cabbb19b43dd95dca6d74d646a640f78f92185c30a86130c2252ec2e8857927a203dc449888d0cd64dac0e256998c2e24cab47c74710cd147628e8a1729e6544402c56638dee598ab46c22f101a1344201549d868e2ea2244c4e30912204cb44949cac3719b4b19549da93a077c0f08c96a93b122427188132d125274b0d81e117755276b0d848909c6204ca4e968991963bc2a4ec81309c6596499094cd293a07845de561ba5fe204c27184892cb21ef43d6961aa93b107ca4e561b83be07846518ca90cda5772a4ec4972939122624481df178e12240f081df0f5a325aae6c66d0bae1b7450d8a25284e51ae4de857128d5122624492ff83c2077c5eb87ad194d4bae072859ca0db5454325c69b25f11226244906d0c96190420f81df26421eb433e85c9257719dc5e48bd1179e2f4c3fd817d232f18bc38185270bae284a8c8c3fd10cd192e836848926d2170c32093210f5a172420f81df0cee2f245e8864b179d41b624487bd083e204c8c8869b03c2077c5d081df03c24c8483685d125d614d6a6686771946327c64c866d0e061fec0be8e970a6a284a8c8d3690b8618d420f81e10cee4c842e885c9175a2ecc5da864b8ff605f431787030a4e50145098a210caa192c66250759366207a244d19110265a2434d93210f7a107c8cb86410f5a19f42e185c90912124c1a395cd1d36260c4c28987135611544e6968d103e1c0c3bd8c7101de169a244c7bd083e12246128c2d257630a2244c187101a1ef420f881309a22b6438d954d103e4bfc83a8a09141612240e686251356115462d85252d1a16928cbd1912d124c843de841f03c2465cae68985130e11544e6881f0e06349c69f95bd8cda1b728cbd19110265a2434d93210f7a107c0f095bd2c3613448cb8bb717664aec5d7561b8f7a33ec6798cf7257719b4b0d51978f92185c40693bea323204cb44869b26421ef420f92bb0c821eb433e85c9098e203442c88a1083e072c8cb81112321465e4098ad90e36553497f84eb232d4aee26388130d364aec0f081df1742078499081df101a131c42c88a10eb65a3aadec8132b7a1c6c978568f993e325438195cb103e32842e285272d1d5a2699081e103be138c9b485d108f65a245d05697935e16a2b44c4c72d114aee24992e2a32f465c18f92baab9b124c1a384f2a7a31724ae693d0a06f0a4c81b56958b9219f2b49c5d326d15a462b885a28a3f147cad4568f9412282c4d584550b46195c3268868ad1b195c3268cc493fb1e744fe85a8ad172ecc2e28bb4ad1318d49b485db101a061cb43942b26b61bcc2988a0f035d26661a58998ad0f20340c3942b0b5a18922e5cbd10b962f3a9abc5f926ae1c829a1c60726855016381862f139a5014304891c8ad314242b456858292280ab41c413083e) (ReplayFast.packedGroup 6 0x1f2c35a8a0102924e940e482b901620a6417084d901860302b97c1e3176d5cb614582deae57218423d4a27908a289ab94c84506e2289ab93d4831805022e0c2808b26915c964cf81a1212d5c8e1668972ae432fb4b8fc1dd17a55c761c28460a78b1154a5b536f9082229c441420f841e1d5416f80df01ce00b24e5c4a1278913fe27f89ca92034dbc480571b80ce158c38d80a72aa61ad40c3823eae33300c03c8c72ae2f1b3429149e78a7e143a4cac5e713ce26543e54ea79d4e080205ec0e9017a074ab8ac8b309115c4e00d8013013d5c463d1837eae1f1b141d9803f04015c0635d820092870f64b804937848e0802114c937128608a40038298ae1b19a40ed54b791525aca581c645160600b404585669c27384c6024ee1897a52da709d70d19a6384c76c81e31b05384eb868cd31b0607747708e12ab73130445d50898aa226ac3b09089039a56e2b86c7ad18095c2e031889cae134c84aa955ab830606bcad592fb823a06ec0e94ee1ab8a3b84a5d92fb0b8a4c8476e57078d460e6aa64c10b2ba14bee4608ee90ec2167c4638ee71082228c99087c90ba224fc76e86170c4e3b8c29385d708a64ff475e8ec728ba3b440ee8e13299212e4755877709424beaa18c1ab2862069ab82c2d92ad547868f083ad074e4b428f0d1eb07424782b81c13702a5096e124825b24b920ae365882b0fd1543e00e8023021d1cbe198898d0dea0444a8787770eea42f434c872eae034df44868eaf0d1e0dfa475c6b90a820204475850eadff1fdc3fd8f8a8187030c0ea56fd81fe36d2b7dc647018706bc0d58063008e030a10cc0490d9e0862b7ccebf11763b02b7bc0c505455bd62f085db02e15bce3578019073605c49b383feade3060c03181aeac0318ec0b19600addf1ea41cb497d92fa16a2b76c0e302655bae0dc817d0936073ab74c013021d5b9e303860b0a995b96318860b03321532b71c00503c6361ab70c93f181542264d5855121115b7e4609514906f191c41b56dd80c20bb411456dba44248dc128920aadb3469c1d5923ca88b06c4a22568389c65a0c99256d78ffa0fbab6ac13f02d15b4e2ed85df0fdd5b4624a94728183060c06096ccad9f203445050898b52169c3049088ab8b03fcae256cd8306076244cc85911315b2e0dd95aaad9318141f9473d8e7a0a9ab63c1652cd55b169fd86532129577e77b883d029a361a503c187100a57aa3edc7db0c72281aaa5c8b92bbd123e247954aa82b2024a0a55e7822a579a84ac62f212914e631885388e531c9439452318bb648c2a86c0292a19511e4539446921718a4485543b8cea50eaa28c80d28a1573eae785968927124c61156c384ea0daab60c55f0096148c36b8838ab03130cac08403046a028ab5fc52d0ac950ae265942aa7ab1ec49ea56bd8dea1dd2b5dc7c72d1d5ae63888288ad6f1124201485d90b621743889353100620e2b5ac5070a06166ab59c84110d55ac62f085df073156e644486092b715abe31c8720acc7203426884052cc5599eb338d07081a345ab55c4ab0dd14f5e2ee93d6ad33250414c5671885259c2b2fc7030f2d59060c39578aaf71a7435787ecaa832114a55c74710d5279620c8fca8a4314842fc4991932227922e3c7bb103914ae2bc85c70a5550fe40684bb113d50f63d680f6811b1f044fd808d103d502e2e295dca7b352ac51653d3a68e502a4f5d43d0bd90d161a289eaa6734ce40e753c5908e3bb286ec70521b919de0c0815b0351082e3b08ddc81ef040407b93d327b2082c68390df297624fc69994cd117234dc3818d3d13f61f043fb943c8417082c23580f6895f130c257420ba7b2040407b90df1a661c0c3e486170c2a1744a5d943f1a7a1fdc9e9893f1a6e19bc31585d7036a19dc0e58d250946211c0f695b7145a28bc17d89c1268e270c4e68571103a1ec4b2f814908820dbcaa083d3278a21e4104820b2af55506220836f2c825502b2fc66f0bd61424b528596ac830524220836f08020f4c117847510f24e242ca5633829a17b2afcc017005205a29ecc1dd27a7040407b8677193a05dc31990df297617443e48ddb11724da43098de51bbe1fdc2eb93d31b9a57e421293d8abf311ac6d853d38fee19dc0dc84a3108e56dc5178a3313520c2429381cf27a63772aeec3412c6554ae1ac9660a9572704221543fa6c203da9ecc14f29554f164e88ccd08323b129dac0350d820802080c1df02014abe2e693c495270c4c3a9d6550ea621f2080c7ad020125562e2898889bb1904af1410192aa14cc07b81cb03c24f6427384ed276a1c0c9b08ca90fee2a4c4448a310bee1e743cc85c30b8a1d043e49369194211ac309857926b216642ca81170202038c29184dd0d9a4aba9ecc1e126c232a43fb849715264f62a08c0552a554f66b20891ca76b107c2158c96a6c322e4a5d52bb8c2a5042871d3d904493bb63fb90e295eb149c2e289fc95271d6c3b18761192a32842dfc5cd020216fa4aac7ad12a9051e0ad81469523104c20f8dac8a3b19140b1851c880b07d40f8840492d30d54094448f892e123a4aac1e121be077c64f48658fc659aa413c4cb0f3f249c30a89548d2b1ec4b3545739b7a053c6fe40f7904e4aec07b87ad1a75142e9b0891c81ef1eb4b5787bb0bc6209c95d8813193a4c842e88d330a16345c07b869b1a0e00540a889fb23f2))) (q (ReplayFast.packedGroup 6 0x7442d544f1898a13c2616cc2d2976302a616cc2d1df218fc3e48c0a985b228c61f8efb189e23040028c2d2dc23bda616cc2d19b210ac9908ef50e0618c43dd866d103e282c9a396331b0d313e61f8efb185a336477e96e12bbd30fe6168cd9118e5b8a616c7ad1815045e08b81d2980703fca944bed8f764f0483f961a97a7265cb0444b5896a22ea534c8bd1de1264621993ab2e21144601986b70a82179c28889910e1525f636082c12a6521be0c195ac8e1b1d844be93e48c9720141ff43f387e61c344378c8287e729a461f870d19060fcc634832d176e321c25a88bb190a1ef432180ab189e10343254bb794d230fc321870d19060cb41f98c6918e6119c642869b17a621043de8f270ce221a45db8a1b2b8215445f686e92d56120c61692f909fa108c1ab8c0298e71c344558c8298bb19c4a554c19802a47a2321cbd30e1a320c62e8c870fee29a461f8c19190a1ef44518671052e286c2a8864326dd31761f988c118d130661f988c718d129a61f98c6908c60cb2500c5f32732011c0b8486f90de2802533c6331dd91c361f9843518d10cb61f98c69065a11bc38649b788322472437c3f318d2531c5f688c11de25c7a388c52729691c361f98c69065a1c342388c848e1b1c3438888b119051c4631f89b70e1b0fcc634870d086a320a386c70d190a0fcc634847106591c3660c871117da1c349908c7307e631a4381874718ba2304340867f0b86172430a8c7b0a4e577461684bf113e1d6cb2f8b0713ee19343d4c4552a811c4660c83f318d2531c386cc8717a619c43fb8c5d108a550450d85511106190e9f2875b27a231ea196c3f318d25c9c1929727065a31741f98c69176e190c38684b92e411c365348a6710de2edc616870d100a0fcc6348c3f190e12843b1863f17a60054858883b029647bc45386eb190a051423991c5051a3062386c3f3119231a2321c32d2e4e20141f98c69096e190c117962107f61ea4a3b4643976e30fc60184212e322edc1f98c69187e2f4c00a814b1192190c40283f318d229a453388f5107647ac365870d28a2321c4538710ae3330fc5db8c0308425c640538bd3002a052c843572799065cacb9388b119095c9e64183f318d25c9c5f68f572e3d5cae641972717da31746418c3f2e565c7eb8f8bb6ae570fcc634972b2b6a321ab95c3f318d23d5c64287bd0fee05cc5e95727865a0fcc6348a6914ce063c25c9727298e321c0618bd3187e0fcc6348bb7002a1094793814b190a231c8f5572787e631a4a638a019156321a196cc3f18ba0fcc6348c4f2e565c9c5f68bd3036e0cb46418f57298e32146438845093a2294a64432d987e31745e9972b2e4e2fb40c183f318d2313c19686470d6a06bc6438047108e12743fe909f02e22704a758a2d097a28044455727989e317424d972b187e0fcc6348f57190a52bcb938c83065a229c643572b976e5c846278bb7187e31745e983f318d2521ca638c86ae4f21141f98c69037252bca648c83065a321aa64c3712bca25ca9e6c1b72c094e964229604a5cb211499b4eef9dde4b9427a92aaa5cb4b94777c4f709f64a7a44bc84127991bbe85e866918250fce1f98bed03be2f4a2bfcce10d65122631e892687e70fcc62786ef190622dc20987fb2e621bbc64188b717a60fcc62787fb141215442448c872da255fc6168c5d0992225a244c6ef190622dc5e983f30afe32142448c5d099a225e14a972e8aff2f4c45c8ef12e5d0fce0c786ef190629a453393a50c820fd462e83f3190a249c33f8c87114619f43fb957f0916170c5178a35139a262c2bf84290186300c2679483185a31cc40ac3470c9115fe48e84f318e60d34b9343f3a74a063c5348a6707e630b426780c287e72f4c33886ef190622cc9d283f518ba211443081b70c82063c2718a6914ce0b8424385af190e1fdcabf83f3145a28d43de82fb138211544c58c3f08861104a5b9425061a0a2c146836f0e8205240ad81611832072406780c30f960cfc2798429180609fc0448273119600b420087630afe225c40a47cb87960b7a061c64101865b322d7c641031e20342698c132d9a07fc331867d0c4a16bc77746ef8dde31743e583f5189d13be40284eea1632f4c5db8c3f002a052c8f947cb97a61b7c643849106f632144549413146225ec3778c5d0c7e078c5db81830cfa5784b9995ac8ddf1bbc388c37b19091bbe36f8c87091622a43e586ef145a5322377c45513821b7c64388a90f965cac61f818f100a122c423863f14d2299c990867d18e653242e185c9146231ec4bd87610a4e16a42d180eb0cb219342b895d103a6110422194b710d21ddc331866906de0a2c3a087b10c4a42c439f840110721bbc388973580e208f2b99d32101d6170c2e48c2d18e631ec3b193cea993211c443945f0ec230b4a648c7aae570e7c27184392e5528063b18c2c8913313c3e58c8308261214500848909e528064c389cd2e6512261a68347180630b450087cb190610e443084e309122fb426a93a529d629a453396cd283a57ccb955733989e1f2c64187fb08265cc648e932118e528063e5886109c62804b448bb68f971f2c9d2cbb71403078c5e947cb989e121436f8c87282628b422a89c105f62f4c643863f1026313c24288450872138c5348a6713ae06dc338893903be110c22094b717da1c941bc86bd0306) (q (ReplayFast.packedGroup 6 0x3bec0028ba720c6077c6564efb9b2e231c5d384b72dc538ae12392a2921318bc4844d979b2e38ac779ca4d14962f74749c4cf296938ae7ab906309ba049c6ae4d979eae0b8c6cb943d1c55365e7ab8005167f077c5e142e598060b9459f8d969c6743ac0024b3f902630b47198e931eae190426e90df000a19f417f8b3f092a170c1a24e939c6630b46498e93000a077c672cce518293a4e2da8e33974e30b47ab80050c82305433e85c31029365e6018d9706f6306a6cbcc0305ca365c715cf5709ba0decba64d9786f633a2672ccad102a57142e28ce485cb300c6cb837b05ca5cec60a8c2d092a0b8c3b182f69b2f300c172800506f616d40c98e330bff0b8c8558e2885cb30b4171876305ca17fc0028495182a078c1bd82f71b2917fe46384b929110b9661682e50b863bcc3b182e3182a1a042e288c7000a125417b8c1b2b8a3ce217bc7f7085658d433242e581d630b43b1887f05c630541fa837b2dee17fc00288c709721a04aef9307252a128417282f71e364b1493b8703120a4c4a2ffcc1505c6125440a8f1b1836211cae285ff1e71205624a881499d73a4c0df967910b21ce4b8e8480983b004c10d4c039e823c447a28e2b07ea3c74b0e8ceb05c630546cb81e3000a3074a9494c71806418c0758f491e763bec42392fd8a4e12842e28b0a9e8b5874b9e4f41ac3a33ac7a097448adf15bc3464f41ac3a33ac0bc92fd1e8a1fec20c8c1d25fa3d1460a862f05c6571479d86730a4e24fc7a085d70e06284a346c17906e21a321c7ca01071e192ab0ec7ad1839520626a80fd2d9951160b296aea5fb1f3c60e529b919213f2711c09d2675363e18f836899c71ec4b634c15a642338c3d68c1499c74c846718e23000a078c6c74f3582164dfa799c62b0f7659da711d3211c453cc618f84fc9e5b053441e4e2399c630546c7974f1c46531cae28f351e5a16d479994bb11923cc49f28a2d268e254449f8f2e8b6b231ca5d42e38b6a0b8c451868111564bf22dac5b52eca174460d50cd831e201486642e7a5362f0a171c5b505c60b9cba480048627134cb0e42e78b6a228c17394bb18350b9e17194c705ce228c778975303ba5d42173c8b11c550b8e45194bb062651140029607185a22ec5fa84b511465204bb3867f0c2a4ecca8e928705c613d495142e385c60b9c932898d231d5d5e6ca975719d15d9e4519397288a00147ab94c70b6a5d8cbad4e3383ba2f0a3a9d5111c650c4e2da88a3109a0c4c9cb8752aec72f0c0ee8ba6a90316d4a228005298e3d5c5fa94812ec62e9abb2c8a30d015d8eba584192ec307746c554819c525204656575b9c521c0c71154458b6a228c45b8d951de24392969d3e728894a6e0ef8bdca13f4a6c27a92d286fb1ff4423909f06fa222a99ad33508c1553e13b954e847705f411d5743a4160e9c92f56d58cda5d6aa96c185035d1a4e25b84fc840f176ca9687d70bf61a4c10385030d9a0154afc88030ffe5b54359884f2e855d7e351880f2ebb0e6c1ff53e1808e4f82a6fc7c1081a537a4adc9fb02a2256a12ed26504ba494abadc6290bd95d16ba28d96aaab077c716423b86e206e44f742398476555411c86a500224d3abacc027005607149eb575783ba38a2baad4bb07e554660a89518aea722c467557519162365aa8cc66f2a315d3e0ee8d8eae9b049c6ca573dae7a33aaba5c1dd1b295d2645a88b71e895d1e66e81e31b155d160ee8e2aae871cc443e574191463bc2b9fce2903be3652b9ec1dd1b2d5cee0f08e28ae230e94b88573991ca01eaaa3c3192a8d5cde31d86f8928704dc4a1491184ea244209ac0bb026905562f3803d02aa274aacbc0492b2d536e38594db00fd5cce5e387bd17ad5cc61e68e32ad975b2c0e9572f81324cea9a8d41d26a11ed6af9802c8f4b1fec3da83750f49513ea2781fcae5722dca1e53ed920a1a4a2ffc5271615015e02b85fea6f7304c33493eca0c703f4ae84b0b8ed22c2a830c7bb0fee4dea823d06320c20f64823431b8c820c6ab93c4c905295c860a685ea8b0f176c3eb952d0b0e21f2b8fc8a32a2958ce3379632ad5f1f74b575719918e1a0274ace950e415b8e1ad84fcadc3024c0d656ab894228b44e093ccad3b0e741e9565f908a175c3dd89c7144a56f221fc8bd087d577e2d88776abbb577424f84a11c2d577670684ab1da952d60c180c2a957302445588a71c260dec603549f83ea07c41fd526f8016001c1ec837f0d1e08aa450d29105f249ba332c8ad0fee2222310c4d50216228433286690b8218840ed4991874a2642a28c7c127fd281633687bb14094eae4309714a68702749a452158302056c35a50b1a83a0c9ca7550ab8fee3574656959b1c4e19bc0a6907f08e2386a83fc7c1084a4ffa7a9c1e30009009600f8025021d33666c38cd89dfb07d40f984609d1f1c0c7e84cc598a65c545f14651908a1ef420f83710ff63bf43288cc528da286c3038e8e9dfb1fec22089ef268625d277ccfab0eca3d4a77bcd871c8d336666c8e489deb107c2038c50818f031c0874d879b0e3a243e38e829b0f1ef43e08e8499b31eec7224c87901a1892506c1851419321605688f185821b044784c838572485263dd6251b1930fe8558c3f07e531ceafa901b202a1f1c7ce45318aae01a42984c698d8a5a72627c7bb0f7a391261fc7bb293d16ae3fb883083a3) (ReplayFast.packedGroup 6 0x2e2e8d7847116652c068d78b3316b609f45c385dd0a0a2c047ab95bb0c822b0c1748b89029256145c28bed114a2e2a580ca9b235e2ccc5ad8ac316022e1491e8471171148f6899827d170e2fb40ee88a515ca2c7ea638b8a96032b0c8d78b3316b609f45c385030d561abcadf95a926ee1ec43f18b892a2a228c46093c11716217c50d8a210fee5d642a889cd097251bca2983fb163e08bc58051af84fa1abc34e839f235e2e1491e959b0fd148f628195a8a35f00ac357839f07362d6c13e8b870bc61f04abd91af168e10341b892cea35f178c01586af073e0e6c00c817104fa0e7c2f1957b170e1f0458881f7158609f45c3895d084a56ec54d4b11a45a46bc1d183a724792c3631f95ee84fb0dec586421984fa0862586cb11168e112c586869d0d5e1fbca3b4b11961a2ccc2258b8500321abc015869d16222a6c0b7814f08160dec5c487ef0f8e47a2588cb0d0896006401592af2b2a2c4457252af961a112c357869d0fde006401588c9106e05c49b34b0da55e29944648b0ca60f12848f74b0d88c611c45c48ac316b606dc2378b0d260e2d1c9dd84830982153c9d28b8b13821ff451688a728dd4eee5a38b0d17121aac352869d004213f41ad83630eb22c7c1208b010e8e126410f926aa60f1a940108805031e12e4831840309fa0d8c11e52bdab824abeac88ae4a52b20140c795eea267140c0a4814d2b7e2e12875d11922660adc8a650e5a0261d947b850aba9e650ba83dd39311fa035400080f09e93014c1e582128a87150c0404f45858e5cc2589d34317ed234e293852911a5153e2a784bd26422c4c6144f298c7a24ea671cce317d9153e25e84c10a9e2c4c619454f8a9e12f445388ab1e92153c1bd8f289e83149ca1c4f29897a22ac7a0454f962612e425e8c231e5225cc51789cd0ffa153c4db84351e893d4e2e486808a9f2c4c25e854f17523d5c6184f49886a3dea2a7cf2912e628bc4e687fd0a9e2c4c25e85c7086a30ba671c1492885171e31487030b8d153e2a78b1307e5153e58984bd098230cca8a88a30c6a24ec2258f29097212f424188470a9e3d7c7bd87fd12e618bc3818a2f1dda27342068419103a3d546718cfe8a9f3ca4423844b162612e425e84830a9e3d1625e8f41962630ba2a7d51511464da42e186350dd218bc3fb8703145e3bb44e6899f103a1ec4ad485090a8a153c2938075281e308c20c8f3d8b9233e2794c4b3097a2c4c6124f0982e20044b744e33914a10648304e19914a1ba43dd8f2895ef059457b4d9782ca10c2672c3cb2ace55ac84381c720f52c4e27b94ba9623060c0b886b4945303f49c094d306b60cd419d81bd27751e7e37688388bff112c3f7456f850251f4144453783065cba172c8472991040624e87fd0ade25ca061cc0305ca17fc061810126c20dec60a95c505c652ec3d688c7000a36546c88d9919261d8424882f682030dec60a90df05c61f243208b11020222e4a638a93000a386438192f2820357140808b110f9219041bd8c1516261fec70c85370f3e3c7a29bc7fb090a14dc5144b118f9219041bd8ce92976231c7a9479f892214de31782e3123a1c0c5048eed135615444238f391e2d04063e4879f000a4e04616812706f63054ae281cb0c2e1904ad680eb21ca0b8c6cb81e319c9030e2ff82e50202300c5e180c30a6e1e7e49d861710e514de0618127182a0dec0028c1b1c661904b93867d185a170c40a8c1e824f13343cf40c386f614dc7848005024e101c2098e191e0e2c4458790e10c82060c06181af035657cc26c8f3b8112056c41ac02d283a20d2784cf571836103420c847119b514de60a837b1e12531c4638f5712762c54a8a862718360b8c6088c1f174e0fcc24e8675108e25cc0bc85d70cde3bb45168a33134e4d1c29b97209e1330541bd82e3000a306c31790eb21c2304460f95c31c4b211c70ec7031dd93866208841319d12c563fe87fb1e8d17fe08085ff000a303c3d697468bff040460188c72976303a172c2e518060dec08082e30bfe3874787943d1eae5d8466e45ff98060b941bd85ff162a38643d68ce89c33300c1bd974a962b0b8c2da943c8bff17fc589c5b5000917fe1bd8e290ff630541718413123a28242ff8cad16264d847164b1382f20b8c3fd8413123a28242a889ab0c5e124417b8f392da2571c3ad8e251c32149495745ff8aa226ac1bd8e29182a43843208e2d0cfa3ce42e68e2485cb300c1728f5705ce0012172d76317b9040660182e50bfe2c4c58a8bf51172213485e8f09000a204c61682e3068e3054299870315264af40808368952721345494f09800a35748708f089df71c0c4c44d979e7a2ede1a387030eca2bd258acd99162a049c5db84dd183d2ede6cc8b151452001258ac8c72976307a589cb1516262fd4002837b2e7d2c569b68b1386f63d1a2ffd3b71b322c4c58a85ff176e133c83194b521d52ede9db8d992aaa17fe9db80051eae33b40ee8e2d20c6307a172cc0305ca365c77d8bb706f636540f181dd000a17fc8318c1a8fb3230c31f87d89e3b00548f54bb7976e3c7477d8d9705c63cec00281dd21553cee78e81e31df53ce629385c50ec2541ca984bb79e3a3bec6cb90631c661fdc171893b08e218d46068f11176d3c7678e906317853c7677d8d5d03c22f0c002835b118e1a4a788c14b0cde41fa77dcd971926)))) (q (q (ReplayFast.packedGroup 6 0x642f1802b15fe05ac07b8ac3087209f435586a5118e0a443b88f2912d759345b4814d1556564c4b54b69a3fa4814381876117052d6e56788c7168b4e5cb268abf2a4a171498885d114812bfe07b8f5717122b0c07b8aff2b6a2b4c41e81492b22510c0c18aae95ff1abc7ab864108721aac5f681492b7656d442f964f03065d6256bc0e50eb10a46adc8290931f13049cf463787fa5a6a17bc7bb257903de56182f724922b5c17b80f7158618dc52088b70c7a4abc57f958b21c229544c78a7487fb0ff4511463794820fcc07b8ac30c6e568c57f463785ee18dc5618503003200ac2fc86f90fc605a487092ae95af2b0c17b924914d92b1e4578b5a92d71d84989432d831e5a3217bcac301ee09f4281801900560bdc196896b156b56fcad483cf02d125ae55a896b116e5934357869d0fce2b1c0f18a992b262a7c55385c50f764c3c2e88a38958f54945408acf158e10ac3dd95ff2b792ad64b588b72c9a10e433980190056009c010884d11725d6485e8ad7157e54945408ab50a4e41dc590c1792b992b5e45c8ad695d7140cac98a9f262a47f42f3930a95af22dc0f19593151a104c9794a638a06006401595bf2b521f8c0b4496b96d22b2a196d0e120ce568c48d85050bba1904ac290e1065a2e045a2898f16fd0cb628285dd0c82561421c90e1003200ac01380210b8a18bc3818a6312d62b145a5841303be26245738b2109aa5b3407e832c94c71c0c2e285050bba1904ac290e1003200ac0138021159e2d4420981df13122bac59284d52d9a03f453a496b8c8200640158027004221143dd866d257a1fcc3fd97152bde060c56b42f781ee2b0c17b8acb16d2246e3d68a6c85ef03dc35586a50ee22b0cb26827d05ee232c899891b129f52ec53e491b916e55fc3b08a2d26261154a9287032a2a2e044b58b7e85ef1aac35287711586593413e8a632afe1fdc3b082f7145e28c44e685f7129e2afc48d88792b4d298e5698a631de241c60f18aaa94c721e4ad38a7c92373bc448d494f916e2474276894e85ef55fc51787610fee22dc33982f714c6149c2e2870326264c348398a390cf2425217bc48b116e0bdc531494f8b8a253a833c8b5116e2e5a82ac1e115012da60f18aa295ff078c51c491b83c62a62384c4872c0903de52f80f71586419c82a8aff16ea09f4a5d88a32492246c3828b69168618bc2e2870914224d7c84b807911fd419e3d6827d15862dd45be80f715fe006435586a50d3a008454a92490e2a1dc4382876116d2029403c90eca0ab2b8c58ecabb0f5a557a48dc6ab0d4a418c3ba937a81ef297c07b88ff8f5a2a5217cc14d17d903de52f8ac316ea10e407b8ae3287a22c44558b7916fa0a46426975881ef2b0c5ba80f7168610640bc87fb08724c743198a5f04fa19cc355802705f259345b4852705220aac07e88ff20aa419c509429184fa297c5618b750c664c7407b8b4308320be45b485272c9a05e43398291163a03f41ac88ff066a087448d90559146522248dc41902f21fec3198a132afa415421d907091ff120c26a8b7d108e22ac776429196ea2d0c3fd827d0d561a9401082e104821dd414842f995864922148c7650ce659345b4929324e241cc29385c505f226a4b4b40f7a63a297c1218ac316ea10e413e86ab004e1a949dd85330b8a593407b9063163a0aac3ba876525264c341468291051e00141af92b911fe465408e90ed03424bba07bcae302ee246c58e80f716fa4ede455943c81ef2b8c0c980f711624edc5bc53d7ab7e0f44ad4491b8372246a9ddcb691586492452f531d94be2b0c5ba870324922da295ec86906cf11541b352af8a0600642838027272e173c46585970b2a1d5c074522d89a642f40c7970c970b0cc40874b4788160dc48ed4b11962248b41d283a92db12b0e56184350c7e1f2452f4ac3968e2e1456192af03be2a02957cb47170a077c67151af8f8e11e2899c847108a2e7a5a3cac3168e18fc3e48a38970f103c98e4b47968e0dec8999587170e1eb452a5133915e22d45cf4b8786f62e1c5c4c7ad14e92e1e5c38b8919c71eb45204b8b8c5226a25c4c973145a115433894b70e8219c40db82fb0306191c2818507035605249f781c8970f2d1c3d68a7c970b2b0c5b6ca850f5a29225adc48b16652d1e0c1959c9667211c3b088869587078c31f87c914812a6e0f18ac694cb140c00c802b2b7e56a43ee816884fb09f45b68a6515862a6a586c80516192b0e0f18ac2963f18b4a3f4b018fee288a532c6410f922992572c1bf27ad09f6580827d1712214c58f8a9b27ae2b0c0df8ae4963f4af4580427d9586218413e8b87003200ac58f8a9b22662d1c599965102d205b63de816c95cb07745724b4788c62c0258fcb0108c62c0413e88612b461abc34e87e7163e2d1c5c38b850f7600640158b3302e2054420691e8963f006401595bb08c605c2580c27d170e2d6c8d78b3317162e245618b1f15ca077454d8ce3160205240b28bed17092c065c58ac3160209f458f8ae503ba2a6c8d78b3300561abc1ce850300321a74adf87e708de0f4c10b941b14c9338e5c58b8904fa22c45c34b1f97162e2413e8b8719c6229458f4ce395862e2c5c4827d170e46bc5998b5b255e2a6c0c18af719c62e12957cb8b17122b0c13e8b8716022d1c3fd91af1666140c20c8e99170a48f6adf83cf2b51) (q (ReplayFast.packedGroup 6 0x9148f6910d2a660d3c362894b24024fd49c7822707c247723f4c245007e07ec98c83ad0d8245341a7894b12924fd44779543000e1a72357c54f03961fa4357877f235644740e388279b362f1c07e833a8fd3138c8d6911f0fd20d3c126923a8fd3071c271894d124207940ce923a8d5f1abc3bf91aa8d5f1dfc91c922f07624e3c926469d838e0342332cd77043e36b2310c8b5092a225a30fc76f0c41065e3b7818309aa042c31081db0c3e065a2fec091267d09f62e895d481db02b40768a1e81d35d04a1e4019803203a413e81df03ba23fc52f40f78d561a7454040e984fa2aec074801901ee5c5456740e981d217f400c80f72b2a2df49db8a5e8bfb006407b81df09c65cac52040e981d21aac3528827124e22e43ba843f8c2a4eca074c0e904fa2d5c5ad801884fb564400cc0f7102603a413e80190d5600ac352843f0bfa199455c87e916ce22645318b5d02d61abc9cb891a8d5f17f40748665151e2ae444c88c70d5d226633280e901ee10fc2fe87e916ce2ae45478b6311323cb45ae489981d2199407b843f0bfa1fa45b38ab9151e3c9c595850324791fa655c8a8f298e1abe0f18b568ccb10fc1fa827d01ee10fc2fe86650c2e06fc44c8813151a1abca6394e501d62a5453a93210cfe228c54f8a9b15561fa454c4a9f95a62afc3f4c7610fd12a6e53e87610fd23cb45bf4a9588c605a2357ca8d0d5e297a546c665100f185c3e446af81ee17f4403843f037e226454a8a8d09c6204c465850300321abc015869d2a2a05ac54d87e725cd2a6e54d8a9e952b10fc42c8ae489d713ac27384ed256113ae95284eb25c12a3645988ad173d199621f892f0cc9201e21584131519199621f81bf113217f407b88132c9e189c31a866510e64cbc54a8b7916862dc45be84831c651fa62938f25146225ec2e285a88ccb03dc409843f2c9e18d431e8627037e22642fe827d2bc24cbc241866511661fa45a58a8d16a610ac83047e98906138c3f484131166006401580270042418454f81e3158919963398aa7171e2d4459294a717022e7c2eb81790ed2149c4d48a2f0cc917f621f80f71026060c2fe88070c822b5a403c43f1d4617f621f818301ee204c07486ab0d3a1904af787f30bfa2d5c56d8927100e2d8cad1841311662d74a4b8149273a19040c195ef1de219f444896cd023a296256dc0e916ce1a9407b881303061904af786af102217f45ab867d0b862b6c5ac88151636418c52c4ae7935e28bc79c4adba1be29622fec1830c8257bc40986af0d4a531c7ab8b6710222d8cad195bb16ba052441e41698a06006401581692ca217f256bc3f52c9d1fa65be907115a51c9e3f4872692d74f8c3f4c623125d10fe21f8ae3155e078c5b643fd8f7622cc3fb83fd13ad10fe21f8ae70fd22bb47ab8a628fd3140c21f8ae72b521abc34e80f7102621843f480e908c62b6a21fcaaf12d610fc576496b8bc62abc0748adb01ee204c13e80190d5600ac3528f57118e12d40b5939715e6246e3b888ab12d510fe07b80e915b609f445893db15e62104b5693e481ef246c21a80f701d22c7456d891b04fa1aac352843f0ee22bcc5578ae3149222bc3b086ab0d3a2bac4618a81ab4e2b5c5404aeb8f5a00640158a8514ca2bac5734b1d966e2d8458e8a5e96c310d448d48998a0e1774ac4443f92361aac3528801117a226421f877496b7077c55c4b3783be2cda5a2c761115e222259bcce320a92cd633691ae81ef2cdc59a80e914b203dc51c81e314812cde59a891b086a297a59ac7cf12352bae0b5814d24092b0e3b087fd11052ad63839096923729b448d80e51503140c283959e923703a45b0891b15d229b428385dd2b661aac34e87592b4d246e565891b03ba2a8a48dc0e916c2190448d8ae903060fd4751964e92372b2c0ef959116e90a460df94e481ef009c010886f2e4e043a074cac3052203dc07488c7297629b2074cac305222e5c07b80e9114e2e6ca63959115d103a656180e92b462ad4074cac305222e5c42280f70a06006428386ab004e1a745c6891b154618b4a3f8b3708de1d64ad380e90b35246e56182911235253e42390e8852303dc5409741087222c4455894f159e0a44569494f9156228c21c8aeb0522253a575c8ab11622a9c5cf94c72ac12a0607b8ac304fa0064015802700422bac5a28a810c662cd45628a632dbe2b3c28195a90f6218d456987f727ca28bc4e6867d103a173ca924b3584fa03dc5758ac3168a2a0400c86ab00561a945ad8b690ee22e0c5c7816b1726231c3b09205029611c459a4b8381ee2bac5618b45156b140c00c802b15692da65ad827d01ee2bac5618b45150210e4a6382912ac12d6e13e80f715d62b0c5a28a8116b6531cb6f81dd15cd2d6e4228503003200ac55a867117264f94516845510d61d04ad383f2968b3d5cad18aff8f5a0fca540c503153e2a04ad48a630f622a9c9e088451436154487496df15552bae07b8ac304fa0064357802b0d3a178c57f816b16b6218442287bb0fce2d1454093c1143615448748aab11824e5cb268aea968b178c3578ac30d3a2d6c43087e70f76211400c802b15fe05ac31580f704fa0be45b48b4511822b4c3b0819d29e92da63dd883d240e23045694b5b8032178c0158aff02d603dc561827d16b62da4553814d14ea4924b268b810e0617142e891f496d3) (ReplayFast.packedGroup 6 0x2be05780d181a20af4160912122860c1c87a40d181a2496495f83072309034615d912b05de4562057c2e323c202cc05792c105de4c5a057d1e10d8202bc8ec92c5231200fc75340b3828a46fa057c2ef0d3900e601c80b3015e0b8c90982ef249d02ce9049229060e45aa057c2bf22220bbc88f4039a44e483c1769174801f04bcab48128801707cc163846508de0b0c057875b020a003c00580d10072431c00d80130046009c0de88cd072a4d3c0e984830982153c27b80d90c2e188c0c18283107602cc0a18ebd1dd23b1c6c1837d1da1050e0a182ed22de45dc40d9172828748ac910881b244902ce10f96db033a0934a978d0280730b0c2378465058e0b2415681f30396138c17082a1097a5744a758143007244541269118807300e40e380b322d609348b74143872a050c01c81c7016645c48b683e1156e2f246bc80870251050e88d9115222e054c87840d18016003c23280af058611bc16582c705920ab408284e301a20ca42a784b909ee0364863828300460e540a181c70cca0e9c1d6889905da462a0a1c14321ee43e488090fd074e4c120a1c2ed269644e444c913f260a4512068c03f020a07cc0e584e329d6075c0ec81bd0c2e060c0c790c7072a0b84068814302ae44f489c83e1074e340c5948dad033605349a79079142e3e120abc245069e252c9c393f526321a14b6e4143a1f643dc1f083a71a06067487c40d1807e071c05980d1048a0d3c4a5938712fa387c1d3918c81a3460c47f917e816702b403080d101e223dc476400b801e119405782c308de0b2c23982c705920ab400592092242050c92c400b820a072c271800b222245a401c81c70e9a23cc49081e5033a482a005c105001653ac0ec818f072a0c140ec818f030600fc05981c7192e06749338c8522f102ce8929127224606741eb8d028017041414584830652130425c84f701b2431c1418023037a0e540e983050c2e188c0c1883b0166051400591252252206ca91400b838e002c6bb825924cd051601f9275225e45f40e38c8481673e2c7c38dad1f1222940e3912e801f02bc161846f0596119416382c9055a003c8d980b3233d003e08284e3001e0ca42a784b909ee03648638023072a055c176915b22c6459c8b0814522c9055e8d191cb239a47648e8814587b20e844f0400f83d204140e584e329d6075c0ec81bd031e431c1ca82e1028a441c8d191d322be473c8e5803b0d8202b403083e101e223e447d938727ea25fc101822d095a0ddc348800e828b138c0a291a92206456c8d280ad00c20f8407888f927ea089412691a6828b09140a2910b221243bc0a9c3e100c2438c1a74145848a00ec1a7894b270e4c644be8685112d0416195953881b31bac19484c1028902ce05782cb08ca0b2415684e3220a46ec01d86c1236a096498c89250f1a1e3c4a491b9237e0d3c37584f705c246dc863935505e204148ae40af858611bc1658473058e0b2415680d9055602bc8de877f237502be15682c9058e11cc165846f0586036415580af241e1dfc90840af859202bc89682c905961dfc89540af858611bc16581c7015e49cc0598bc702a613042a78dbd05ea1da4b7e917a82a749cc93582f3104d02ce1d69266815f071c237846508e60b1c156828b02a6120c26084b900160ecc1d683052dde49a2005c03f139e36bc6dd88f11b7a24a4422800b015e02cc33a89030886055c4bb85d70cda271a0a9c1c7007e0b0c2378465058e0ab4a7587e9072a0c144e78daf104e23c46d68929001612644819261033a054a182c3ad2e850aae904912124b246cc0a1c03b038e46cc92983ad033a273c6dd8c971252060c21881ab120636e431d81590d361eec92d40d9858611bc165846505920ab406c8143060a13042a784bd097213dc15591d923aa1df48e942ab89c6135c18388990d5e071c8a0913b21ea273c123819d018a24a4155896d0d5210bc1cb83d9227122661d383b3075a4a5cb7792a88d5f1d8c6de44d7a2864a9c0e383ad033a0c6c64b430582860364161846f08ca0b24a758305228647540e392b30fd24a9c1d683df1b590c16a75814301b20b0c23782cb08ca0b1c16482ad09c61fa41ca8899060a44f494f9299038e0eb43574305860a23bc89d83ad07be091c0ce84d7085d23be0e388ef12464df417e929711ff0f841d38dac91df23bc12392a5252e0e9c4e748ef807e07ec4be922e9133473c8e6910723960bf4123803b074224c449281fa82870364161846f08ca0b1c1649229222a468c0e3814329d6488c91083df0fd20e54a978dac8fd3063cb224143858611bc23282c70a9e12f425c8307244245ac06282ab0d520e5c90f952f0d5d0366161846f0596119416382c9055a050c17082eb05de0364921924b09ee1e3c92740d988de0b2c23282c705920ab4271824501b212e427b87e9072a0e5c01196288fd31a748ac91ff25ea48bc96e81c70d5f0f646d6469d848a1b0434e910f229e452401f83ad07b2067498c93a1085d1a76122803b12fa248c495937d121a4e4c3c792df23c24bdc902926f0d3903668aa91ef260600ec4be81c712564e4c06c414389c6153ca7586af0fd2050c8ac91ff038e209c1d692f4828709142718899028625f244cc6c1048a138c8879155007e4c64494896d229e0eb41ef819d085d1fa612294eb0dc6050c3f4877f112f))) (q (ReplayFast.packedGroup 6 0xb2c81d82490002176c1758381206a157c2ad90570a46163434b869920b21e2482f877b0f1a416c824831d27950e0601d82470607017caa242eb859640ec01d824705d609260258055206a40fc02f824885d7414c4968981125623a432f85db05d6415c37083030a665082181c70b0f2a1e443c587831032412482f905920b6417443b86d105ae116a175c5db0abe5c5c81a853300be01f2165c92b11d2091c2ed80510b1e414c16590570abe5c5c81a8533006a017c0d0807e8597164c3c59058805f18440178937008600ec828903b0b1e19f2017c2470bb60b2a000c247043a176c30d861d08060bf40008931124a00bc165c6c70d821b1435d905120b2417482b85932076387c156887b059631ec2c6905b105e414c3c3905e805f000449a896d1262249430d861d043a100c17e904f07be091c2ed85e1126e00bc01f903f09ce10bc0c9816a8003186c30e821d08060bf482783df048e176c175890d124600049d8822b20ae1a1449b8043006a41442af90348003091c2ed800100be24dcb8090350d8e415c2af905085fb0e7c1d096b120950bae82782fd20b60f7c12386630cc2197c3088381044e3abc17082eb060640d4824903d023607a44a3867c8703413c1ef861b0c3a087420182470cc6198432f868f0702412c1bf93dd0012089417584a1090e127c824869109f6226c0f48e5a8d23198c30e81d51c9d0e0637090570d0a413c1ef861b0c3a087420182470bbe17841ce839907820f0c2318469207e4174b87892b26ea0e0411282e105d60c0c824903d06d2046c12490348703176c02f90350abe0e048284665808a17742f080bb13fd1946308866a8493092401a83ad033e559449b464592862392158c64505760afc158921a8c8b190c88e82af226d190e15982bd222516ce21484131c15141e36896d28a0b18642d9866a89af22cca4b44af9bfe1f1c6fc44ad8d961fb202bc27300ad0f8616b8368876700641d985c90d0222e407b8a4e8767006428285070d561a943b985c90b710e9e05d81190b6201ac5c2437d807623c21bbc8b30ca10cee01b88ea865707c4397424f8cda093a04bc043012d0ca601894ac862319c4a5b43079156253a182c8ab21d10bd6316972085e71afc4f342ef915e5b4210ac5e10429050e363814285971cb438e42c98c5a58ca163c8a51e490aae3d3882a8543566400c40cb81961cf2134d0a70031097645589f884b718ac4f54257898e5a1a128c8ab2bb5093e3158e96849b22c44854245916a2662116c6332805085630e95e8842322dcb3841fd8cda51920f2c80f095d066e24b955a8287010c289412f87b24b62037c24100de4f9a06cc045285d02fe42d9414815f067c03f40978d8e539c0fe405780ce551a007c3312961002e04b82430016015c0cd8213015e02cc06c82a30036004c05f858b0306003a06cc4bd145102ce07e96f6815f015c04b819b0426050c121800b015e13dc01382a90d321a844648714815f084c12184fd0a9e12f406c96192dee0a8c0de80bf03a600e40c180d12e260b8c12d908101660bb486240578286025c121800b2ade4ebc0f284bd004e080c154802f009208443998057025e13ec057412f8d42090c27e8215025e22fc38a412f8d420efc1fd82432712085412193af0e2e1c542998813025e08b4122824f049a47341299084849f4aa412990c2849b1e8c1278253254a0934950424fa18242ec126c6bd1329091694b8253216908b612193af049a093c67290d32196432484385e72ac504be122822d04ca499c8da925f24c649a435e812e845b42a4850909b045a420a122d2552366494492d822d8d8604ba10ac215045a3a841338265214908b610a909d24a609a49324215842a08b41278251219d08b610a90b704ae4a8a10ac24d04aa094c85f4213842a084cb6d824d04aa489210ac21504ba09641309256842b482c90482672419084e122824b1c55080e0f994eb004e55c41518021020e4d3a0f4c66b0c3a07520a1c00b012e090c1cf81e503d22c4423f887710f6050c1cf81e909fa153c25e96f70546547405f803901a20b8c8f0402783e6004c01380c5269d07a60f981e905460aa425e86a929d60e6a0f4c01b0026008c01388cd0729079610a82130d32004c154419b801613ec0a1c4f5015e0416b7b82a3037a075a057c3112911025e00580af020a5bdc18880c529d6041cab882a90d321a8404b814282af08241e941538d8254d204bc09708fe051646384fc812f13f44648209012e591a0a1c00b020a031415487330d421a6405796f70216006418880fd0e7207cc17f84fd1192231ca5a8e130e2a11fc0a183fb078659ac4518ba517fa2f0460382f90c85050e5d28c0717f610643a3961e825f1e8c4ca4129ac4a5a7204ac645012a06a2082c0af0016075c3318669037a4ad4151833b09f65222057c00b09c613d42a784bd097213dcb0c82a52dee0a8ca8e86990d52004c01181bd017e0e740e98183015e00e47a2821b08e20414094812f05c6050c93b82f522f9050e17782ed233504160a1810524b1050e0a1927305ea45ea0a1c2ef05da4662097c129057e04bc17782ed21fd04be89682f521e504a608291b324ba4484929925b038e06744318ca6820b04a418392a723aa4b1494e8105258504a68af9189230245fc8c38105833a04dc1ec88171321) (q (ReplayFast.packedGroup 6 0x19c01686630cbe4dcc04f811b019900263e387bd1e7d001e78387bb1e09000600090450cc619842ed85e10c3618740048007007e0b5402d83c1009a412c09a816b00c257b418a904f07fe11840ed83d7091e557427d8ef080c3016c2ed85e1007e01340b5800705aa04d400483cf20ba0f0433186610c361874030846309f613d40e9905f106e413c44d83ff102e14ea030c03f00b6013400382d50bb617840b583690c3a184409081ae80b700fc003861100b6049433e405b80024114003803f2a2e40fc0ce805b0596184427d867e80b7198c30e8317062a40f40e9904f09ce07345d1835b196d00fe003800900c21874308903b007600fc81a825f00b6415cb80892b11d201f481f81ad033e40ec194903d207e071c2a18081174101f682b90350c36187430883cf20ba20e440c807d207a06bc0d085431772020608f905280b700fc81a825f207600ec003800900c200048228905207a0174056805b00fb0684194405b83ce23944738925040231a4345905d071a0f0c1e7904b026e40fa01fc0070002411432f85db007e098482b855f02721b2448885630b2d00fe0038001208a0024139806703e2198c32f85dd0bc200fc1e78047005a016c48280cc80b7417430d861120ae20e440c8e12807f40ec81f9517038e54da003c06100024114824825909da016c81d82bb1c3e24944a4834f05c2001c01f90570f1a1e4c3c2879520b2417c82d90530dea5154396903d0ee60bc4449904e800f412481d82bb04b2018470f892b11d24e4c81a81a1000d016e82484ed04b2002430c861d0c2201f481a81af0342016c666846f05fe0af482c85930102414482b856b0a82333a02dd035006a412412c806103ee0a240409059276a0af4495809711d2016c03d408180024114378803500c2164c36490510d8e0804494892b12da23a421b80811026548204bc25903ee07ec494892512da2524217834f07aa0b842b7407da09213b412c8009000241140f8806700fa046413b90570f1a1e5404b9058823317742f082ff08de036c5ff407da0920004822825900c20af482c859320a2010c3638201125224ac4b693750a1e164c82880450a6601f482b853d012f1644829407d80ce1bc413b823f0d92029438c83d5027500fe378904920760aec0fb85db04ee157c17f905105be1b2438b8533012d001e824903b057600ec81a807b000e0352017c5411db9002608c903f033a0464a8b8001208a00fc81a8067023240fc03085df0bb6178430d861d1a1a00bc1399373199240ec13090570de2157c11f823d20a20c542f383ff20ba00241cd402f80c20004822803f206a412412c8cc904ee415c03e802f01771e3482c403f823240fc0308001208a07c42ef85dd0bb61874308807504be067c0d68cc91a1a00fc82e970f0bce24ac82888e900fa1bc413a86cd209202ec359815920760aec3a78cda82b341240fb9059057a0b7c66d40bb8bb60144b8b8533010101f682e861b0c22415c41c88191a1d00fe03086110232187403a81ad207e067c12f8cc9007e000482281f7005e41649da892b26ea23a403e903b017652b481e40bba0b201d40f886610cbe17742f086190c2201ac05d802d00a241441799053074e1cfc0ac890520ae15ac2a08d0882b3177c2ee85db05125ae4256407d80c2097c0179059276a24ac4748119207e067c000904503ee033c160832900fa40f416f8139120a1b5c82b87892da621dc82f41398cbe166a08cc5db002a187430885e102e2011c0d7407d805e197c171905f10ee5b4c36b859a80c3177c1cf83ad075e0e8481f905d209658fc03e903b0012415c130807d2076177cb1f85e1119e05648288061206901f602696f480c300bc82c800920ae15041608096805f21ec28340098bbe1b2c9d696d320be11b443d82e305824162000c21d000200241cf83a105fa0854224904a8013091c2ed802f125623a400486c70d821b1435d905120b2417482b85930abe40ec81a803b00be01f403d8533033e504481f4009800200241ec904b0bbe0f542f084490739002609c903b005e09248288043125623a4491890d26fa0004123821d03ee0a0c1818009206a017c75782250dc6416c08c903d05da412427a82d506d204940304119a06a414408c822705d64122113c663067e0a0411389470b621ddc6098bfa844f40d482886190c22414c2b3853f1801046608c806180fa14fc829400984fe412400482ed063a045481e4009844e0894347800900c20dfc81e904b03ea199218ec61b0c3a0bb481e86652bd6294a181c2e1044e0894371806120b60ccc81e427f89ea0b54090827f06ca0b8418e82270dc6416a141c21d0c36187482b86e127623abc1138061206a0b8481e8665022a57ac57e828305d713d4165c2d506d104e6017824920a2010c495892926e2240c491890d26fa00041238139059505662ed85e1008e0f240b84139a6ea04e482e82eb2096056481f819d038e5c0a0acc047079e5bd209dc193102610ca09cc483043a40cc2ea861b0c3a056481f83030802412c1ec97110f4642b409c8009027610e411582250dc61b9c17085130dca416c2f289a712ee110c42289f120be13dc9f443038bbe178422483c1073505660ce81c70bce0562175c5df0bc211241e1839a859700bc1249051008624ac4748247060640d2124c92b11d2) (ReplayFast.packedGroup 6 0x4c846ed40af917e21544269477015e17fa0acc6df0242018442a884d10b205646d78db11b722304a638d6103f6203425d81e7085a58846bb822f1b36127ca8a869b1b6e1eeca6b41e780c205646d888c102422134b6f81e71b7107ee0ac80611b6223046dc8121109a36b420c96df03cf36dc3dd869b11624be20d6c8dd04510566426813b0d36064c00a8155035a05620edc1351ad906b60b7819f826a0fca0b7c8c129750566090884d02761a6c0c9801502aa216441f8df9095e19b40a793f30c5a51fc1fc847f144221b45ea83610f1e475a09dd6df02a9014e0298bcc826b10940a787c123d1027e04f88f482471d9496a4121826a2134090885900c2378c460812317ad0486426813510b2375c0308de30242223c25d84bf098237246d48d710dbe37fc4b280ef0d022f5c2e68df4826b19a409a813b131e0556426885908f504ee09a8ef1026a2134030813b2b6a22f480d80e918d904ee42695b51ce504de36686cb0df104d609d8135118250fc09c81370242213436f96df002a1a6c0aa842508163f720aac14b03ba361c8f4413b827204dc030884d03ba39ca09cc84d10b2531c23d4137826a0484030884d1a7604dca638cc0826f213442c8d2f107e2304a1f8d2113da1b7c6aa4135909a223409a8ef10d0217445dd4135911a04d444a884d10b2048c23d4135911a213442c867f08f61d24092c1dd17e10486030884d1f3e0484a638e48824321346dd8121109a0184ada8f9e824713f41b0847e82430774688411b83c632c208cc1df019b190433e80bb8ba22f82057c8010c7e41f404fc6cb107502663d68bee812f078465240818c6a4d5a03fc7bd0f8e3f5a03ec6410cfa17445f8407b83c63302030c859109a138c23d405f92e2260a029c8a32879013e3d686df183e013c3d880c3178619c423c81df00f5013e02f8061009e0bfc20782e303be014cb938a690f5a304460f848512e628d44c595fb09e5018603087ad00f73bcc60740618f5a2cfa027c04f00bf1eb45e1405b8b9a17ba027c04f03be014e3d68bdc809f41f432381830a6e433499d86b5008e022460f8c0f0922305406182e31496307c5268c0f282628c44bd867d0b86172460b87610a4e16a4075941880831834ab98f1e807f0c9cb7b403786465bda019c1df01e100be9bc95588003176c0009043006600bcab382190abe0b6416d83cd07960efc828903b20b24174826903f20961b0c0aa402f8002410c019804120ba00dc8289057005e41242ed861b0c22413441c8267103200fc02783cb207e179c1f98ee3013206746a7403f8002410c01f80370cbe016a027c001208600cc01f80370092197c029821a8083177c2ed861b0c221b641e687ef0fda21dc41d403f807e0004821803300920b64b98905d20ae00dc82886b90bb60e7c1e583bf209a40fc82588190bce01043d183f3132a048c29e9052806f415c0009043006601242ed861b0c3a184446d86db009e0b6401b945a809f176c000904311b600cc2ad86db20ae012432f861b0c3a18442cc82db277200de10b9731077e09bc04d905d107241348258401208a20641ec8c5080674134027803320ae0004821802f209200dc9dc82db017500de0179049206a00cc82b8001208600dc81f819f04ca0cec828404f8066415c81a8001208600dc81f819f0c2218740d6802f209209942ed86190c360f3482e88391032353c66985e7040a414467488db00c215b481d858d057e4162019d0350002410c01b903f033e184430e81ad005e412413281ef0cbe177c2ee85db0d9e00cc81d804f04e21bc466886b300be0f3482e85e720a2236c9c485590e9e166202fc0012086197c46a93f700a70b6c2cd40378bb6178430e861100a60f2c01b404fa08a017c018802f209209940cf807b11ca013c03e904b0746250a03ec5df0bc2186c30e839b2d6e0e62027c02f209209940009043073e0efc4a1904a8067000482186cf206a00bc8248265009e0b64b82821b11ae09c41cf83bf207e41148258033033e250c02f9738807f00bc824800120860b7401f905880c31864308856b0b1e15b201fc78d20ad00de0d7816e805f000482182cf0002410c01793af007e40d40009043005e0f4481f8033048609b413d9045209a415c02f86e1006e41442a080af11ca4df411583d507b24d34825403780be000482183d1207e00cc2ed88db277214cc1cf83c7015e1914825402f807e0004821861b0c224174030802f048609b413d9045209a415c41c86b7103200dc36d88d6806f415c370903500be000482186190c2241442b580370a821c2c4f189e926fa23a4115807f08160f647d283c5209500be000904300a6417481a86190c3618449c4821720a241343679057107215ac40c826b005d0186826803f206a40fc01980012086176c30e8611033e06b4030824304da09ec822905700be1b8435b88190a22414446d853329b5018601f9035033e000482186610cbe176c30c861b271241442f38cd104a609ac82290572aea241418c95ed20b617046a987611a8d016e36a859a807f00048218279007e3d2400090430cbe176c16882d300b604e201fc00120860b3c81f904d0002410c02482790bb6186c30895972ace4e2436c905720a2417441c85e710323b8c12a90452a2e00fa02dc8db0ab61662000c001209900fe2ee85e103e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x354a152c2a505461a6460e42f18ea61be2124c24905830bc41608c8285e3445415b913085db0bb47a6849d1e950bb625084a71efd0aceac79217056648e2175c2bd056646aa017c0b1005e25f210cd1e1043246c216ec28d09424712138c27111a90b6e15b91d285b3563493c42bda38e470415e91a085a747348f282b323850b46032935a85971db4405942a85071bc4aa88282854f10fc33f4283830e4e649a4871a84ff20340c7840304734dec00781d8845305940d3400d88de0d741b0800d09f208a477882828453003427c8ef10452003426084b909660d841ae94ab17fa30245fd8101174908a61ae836117f106463de88410ec654c433895b0825f2104ad895b6801b13ec1a9836106ba0cfc1568465059e11cc21a812f05722fe400682a70452064477488b11dd5064645388ab1dcd00360c8800c84533bbc9238255075e0eb4984937723e504be27182cb05a22be47588ebd04fe3acc114849929d608e4777926d072a04ba168d5150d360b441148e1285a35454a758ef1072a005458842cb87ee3aac7568ea5081a1ef4458906c857706dc51342b9a9d6063c0ec87e92ebe4e6a153d5dd1c0d0a0e5d28bdb03ba2f0213fc8ab11625be213dc67d0d0218fc4654279881a257a114c27b1c123afc6bb8eb31d62077c24d8eb504f208a475d8e192b6a3b0213cc813127e09e213dc27b1b0a3b4c70a8ec902fa10344ec81df03ba3bac76d95b519a909ee13d8ec31c1a35ec45881df1d9a19c420687fb0f7a09fcb6f8ecf02a24ffa13fd62328ea3b5213dc27b1af2382c33881dd199622c46638a1b0aa2582476595b527563b1213dc7bd295e10341b88d5b12b63844b8f94af081a1ef41b881b70ce21feca3694d9144e18cc70b8485195656d4707427997fa301c5fd8bf9180a52bc5ed426d8b7216ec3ad80eb2672222a133c3972dde1eac41b4265aa1e3c22131d40514410986320940e84bf193ca7a425990861c8c43541a9830606a2129c85908c10926158922724fa0ad48a0423f8cda2104454842b0fee1eec8738a22847b060cad695b30afa5bc4087422b89ea22ea0e1c2a701960a940e1866a8437581c25a82a483f7115cb1c416f82de07ec90c82b9223507ee16082b7226905be8a99241056a4a320aac139217205520acd0eb05720b0490b4155884e103c68f413b88360d0c27940c5818a043a09cc139199a42e4669413982723b1420c8ed88273104485c8ec682431aec131931881a717342de406182aa0184426885908fe0d4c46095a4815f215442b86f729e102b61138cb080c3055405680610976527a030c0d3015a05540ac80611512531c115406181a602b4afc81ef0d3e07d40aa81590242018442a884d015e178c3f78b10815f02bc45181392dbe2a7209cc1f502962d1ca8a8b48815f06dc33880af029607bc0fa88c123c246c2057ca8715162a7424c86952e5102b6069813b002a05bc0aa806102b2048409c80af03ba02b468e94af0dbe353a056c151015a10d410d8d1e815b05443e3883f015902be0ee84bb109a2304057869b03f6054467d8d4f093e1ef4a6b41fb83f633ec6a7849f0f7a47c20fdc7c707d2481c24f88b119f904e6069813b02de05540ac8061024207ec09c94c7015e32f465f8151043504e60aa81fb01a604ec00a816f027205640908855109a052c46094c7015e50fc6c3869b240e475c458878f0f262ba490091fb0d921cd20fdc0d3027600540b7815502b2018442c8855072e2134a6386df047d05be0aa94c703f605bc0aa41fb81a605641138be08273034c0aa81590242018442a884d10b20cfc09c847f09f60b5c27a82d505860d841ae82cf03220e5c129824910b221541cb884d08fe0ab4069815502b204840308259047a097c130909f10c607ec96b426187420e940fd924484bf216442a8397246a4b1c1d481fb25c509665fb825f04b20dc46114259a5024b348a388630e4a071c05892cf0532476c49e80151326178c2fa89d32591094e1298255047a2fdc12c92d104bf10242108cf084b310ec90e42559dde491c1d092d884a7089c36f93971c5e3824053871b047a436a124c227049108f624f849917c5064642a8859101a5884a1f86f5047a00740c8975c849322c436f8e46848f1c1411241fb909a1b7c0fd4243819e5cb211fc69b1b0e08fc65f8cbd29be32ca11fc14b23be47a421294e88457077456a42299c120774664401180224f7a113c1dd17550896aff93c081a756d40aa40ad836e19c41b8849b088225d44bb897112b224541848a1b07760ee40e496eb10da00ec1608409015a034c4be421b91622fb210cd23f074648ca10bd7170b35085611984028403004c79141cd8f5a31aa074c8b1198d018636f812102b219c40308859107e07347f48f8d0f7a22c44348a25144226f44e689fb1fce03a472e88591fd218d442c86690cfe304c4478fb9273e4c9c69240e99fd2077469280e918ad07360e6885902b2531cada8e4103ba34120e6c12102b256d43388859107e07343de88b110d228944de89fb0402531cb6f8e62840321640ee96df1a55073642c8d2d298e0774732415982aa05644608ef1039a1b7c65241cd824222c40e641fbadbe1a6a0e6c15511823bc40ac8c970242216464d94c7191e52bc64c943f09761ef4409884d2dbe1a6c984849f039a3254798919c83cf) (q (ReplayFast.packedGroup 6 0xfcca5d88c11ffe241c9b783af1ec90d5e7fe84351ff6077473194c71ffe21041ab8f650ec60b1c516845518ba11bc78c435783ba10bc73142b1886a2bfc21f835726420ac46518d931bfa37e46f4847308de211c1fb94cd0e0637ec6db9673084a1ef46b689cb29ea12e40c78da50ec253b40ec42b186ae10fc9909755118e0ac46738d4f1a7e11bca668703078a3432158c357087e10e41eb8f3f205a11bc7d794d91fae077474182b107e50f5ebaa88c709f60d5c21f9321299a0f7c23783f3087e4c8420d843907ae3c9ca6c8fd903ba0ac474243d7887e0f5c1f4441ba04640bc7d896490e06109411243df9e86077471383f301864c8479785d12b8a3cdc3818ae70a4e17144cf870d2c2a425a1e2cd530fee0f146a8867129224af21e3d55715cd0d761ef8e4486af10d457f843f06ae328c6fe8df90c661fdc9908de907ee1c0c21d8d6d037207b418a83f3085a36943e48d81096e4e521abc437087e4c841e2975509ee0d5c247835d205e25cc7ec435d98ba28844e6835d12e60f1c7eb86e907e6106c25ac0fd04f90d766a9902d1fb6408ca4d89b686af0f140db8357205e354481587f7062a3de41f99063297d0d5e0db8c5d143628944b8855113460d5ca2f83f30f9258b41b7844109460d7474190631eed0d7616383070eb64f4473f90631ee90d5e9908d53205a408c1ae9027299a1c0c2e283f3212e0ad42e883571dc912be08581d8895b153cb6643618972527c1b0448f945a28bc22a89cd18ba35448159021294e26dc7ec445ba9aa353a22bca1b18b910fe46097548877531c3448dfd03661fdc18a842f1b4910de2da83f2886706dc33883ba885f418c1f94427ad56517a20dc49d094639521fbcdf91b8a37a4381948e87d33e147d88d0d12e61ff451789cd264210d47d189b71f5d0f7e6b68cbd1d0e3a147938e8287af10e46db8d0d056252e21eac7a91459017e242837100be13ca121c7410485017e02f844087a353aca0e81d8879310341b8893912de10f41f386571096182c48085a4841f08d440696cf2bda598c3b7855d041d0f1e4b9945f1eb50f164238845205d0eeeaa0897927490ebe3ad87610b7e3fda1d6c18303fe1ed21d4c0ef0fd50e9e2f99631140109be13782de87470fd473742cd859a241a1d0c4c3071d0e7633192d287371cb416f438f830e13bc1c7439986be59ea06ec0dd21450e5e0858018872b07747374393831e12e440284030c961a240dd81d9118a11c427e938f27d90b9625181b905c90d0e32a8342871b540c57343818b8a3bea1b2d43d07e50d86320942511a2011cadd435d83ba0fccae28e8686af01d41f9836302662e4c5c880e306ae37f40ee8e8686b71714216850b05690d5e25c933e869f2b9c3b085272d890d0e32993fa86775a9c5084333aa224fe2197c84109ca1d9c5164303895603bc58542eba7f6194c9fe42b989462cca15ac63100f22ad2159ce031d1a07746ac42b18d12199c25c818f20c6571400c87c90ba21854202933f01c6165c025813306c60ae20d4c6410351031e03686190cd614140634143a7a2031c3354009a89e050a003c009000d0136026804702550a96043813082b3056494490eb056a48e201cc47100723622120c9a10d19086e17591a2823f176c33540d18d62202401683930f5d02ee00b802902e102b615982b0807f00e405d811f08e216d40564039860600e4423811f118e11c46b081b9094603441458443138228b401f945f12e6366c6d6869306b62f1a068c21b067e034401c8303023e11c46b084a3108e231c01f9157096e36b43fe84e5145e27347ab837b272e325c6dc89b71b65086e06880390606047c2388d61094606e442388c7007e3bbc5e3835b09fa12dc6d684e5145a270422083d924ba0cbc96287610b7e36d2068c0390606047c2388d610946231c6cd828d01a20d0401f927e81a311c427a928f007f22ac1bd8db88073231c233847308e20cccb03822b01a2366c19d960711762fd401f821b2c325474ab682a3054a1a8400d824100710cee18184710666581c0688d9b051a2fd46d6822b06f636e47ab8c9708320d0493c40d186660344238811f01763d5c65840d1860606dc05d88bb0906581c5fa811f118e11c47ab93970d020a9c6778d031a12170c3ad817d0e22342ca6780ac8073034401c433388e236f405d8f571a250ca6381808c864f05440a58d2a85b350749a742b185b2488212ec22f0fd105160c38a2b045e5914201814126cd02b67ab80ac8177047c23881dd118e02ec340411f8606119c23984712b723d5c1bd811f0a9e12f427a828d04ba24ec31a8617002a0c641a091c1033a49e208fc11f0289097664b8d1319de343c0db87f711560c5208fc37b1eae0c0c233847308e213ec12e833f2b7224ec31a94890d020054b7b811f05621a042e193971a2633bc6848d0f09421922158cc21188a0a3425082b105b9097627d833f2b7211cc238835b06ae0c9c49d939729121a0430b86270e36029c085831f0b860754334930117f23a7c12e8d130ec2342a12ecc41188a30f4aa6842d04b90c9e27d831729110ac60ce928281b33d446cd814d19dd02f602280d9017909261588248863b06dc18a431985465bdc06481d2862b211c14684a127b251ba181c46708e216d461b42fd893a12a472042f1a7720bc2179c1510296) (ReplayFast.packedGroup 6 0x562c0c3880d2bd6134ca5a40998dbe03fc04c86412b16061c40695eb0f5a037c749853a81bf1b7c07f80990b5e14ea04cc0ff21c202644518ef101fd02660ef8099086603fc32086df0a6a32246178bef1d46317c0aa80df1c2613e499096950cfa31d463e85c30e0e262206fc18314da29ac320866f2be64d0ca0781ab18ea02240a4815b0c5200b40de94490afa037c0e98c7d01d61d942e28527085e16a43a089ad27a6166a04cc6df03be03fc04c948109aa29ac53694b48a77077c5f7453783be19f4287c5d117dd123e3aa953e8867143c28986df091e14d462f8c1b191210cc61745358f5a03fa289c0ff0dbe3a8c288450f81fe1b7c287851183be0262287c4e32e4e11f2285c7e10ea221f227ccc51081e3012247c48f1f7a12347b343af82c25b820aac347185d03fe36f81e309f21b7c0f1850b1a5a05542878cfd090e2a84551880d09a6063c9b68d5518264dec37781d929d62ee433188a301f203fc86f8347086635246a085b719d2171431280db0cf20eba287c4f920c62ee2285c1e30dbe13e41fa81548a0f317c2438c2e8a0b15c42cb44f58bc621843e3960a82ab1b7c0f184f90dbe078c27a8d2d0a0a05546aa88b90dbe1a042e88bb882ab1b7c67e83471a3e12140db84e30cde22d41dd8ce9177257146a4876501ca4c84a5d85d10f92350430b85c5075e224c95b835f02aa4ba21d7c1d5255a199c1d745058dbe078c26a84b5177113d636f81e309ea13e60ef8cbe875317141d444f588362ee2272c5c9271513060c789328977054406c448f890e12147ae443f901a134cac1443b89aa10eca75801905b110ee26a861f0216188c0ec4437899a4d020fac4cd037e1182039c18d00e500a60ef8be0802f07d400b802903de05ac1e9433785160cda20bc741085d0f9e26a83d086eb03ac18542218cc6074a021c7c7091a101c2798e9b130626143a287431362255c9a383b9077a17b4b6a85f106ea010c754822109fd0f7e0f18bba87af077c5d143958eae21f215ac5c505690426a24810900590c9e32084d318264decb6690df0cc616dcac2428f87e6418c741421f86ba19f207bc21f1d52437201dc1b7091a0dc49968939076a27741f3843d02f605fc327884910961b14110828f039200ec46c407795fe03dc03b83d7064e353c45b84130ff60e5467d848d07be354c483843b145d0f7e67d8347116e22e42798987139a24749cb8d3e872b353c0ef8cbd0826552c6a983951a564e041f943d780ee03dc1938d1d1a9e077c65e936d1aa60fcc86f95c520c634fc6a38cfb0747171440a4395aafe28bc4e687f7116e10da1abc47501850c9e0f18077864e05b41ab8d3701ee0fcc80a8fc702f221840ee8e6f21be571480294bb201a22e403b901886af05b480a8d3701ee0d5c455901926da0e521abc35702da0e8c69b40778fee19d431987030b8a149c57389cd133e26a448e881d212e15142ec842500ee1f321abc16d202a34dc31980f71fce07741f98e6f2b8a418c86f900d1ed6401438185c526da40645739725139503de1ef835707be03dc0b683d7082e34743fd81df082632f42478d2b07e64e0467d8347091a10fc279448f83be32f420987fb07ae12141f9843f09e60d1c67d83e908b7232ca5d443f930e10ee4e68437923a4c8469f441783c60f7e0b690151a6e18cc07b8fc70832405c1eb84172032232c42084371ed6129c776870307bd10de0b68fc707e60774737843727023f9a21bd48f0e061a0c802441782da405407b83d7082d10be3cd89f513ee26ac22a93310b4d106e403892e882f05b47e38d3703ba0fcc73795c5201a0fa47b5876507ee4c8480243f78ce61fec20c87030b8a24742938a09164226aca8443e989aa12d207bc16d07ae03da1d1c1dd07450f7e9cb900487af0f5c45b88b520550f5e80a88b1202d0f161a3870315e903de0b680f7202a0d5e0f18d4e81ef05b407b88cb2ea903de1ab80f707e50d76269818f101a173c609937b03b2198c33485b7217a19e431240f782da03dc1ae43af85ae166207bc0f70ba220343e48617075e134c609937b080a4cfc33380e30b32165c396804b2b9e0b5c09943af83c632f21aecb6f16e239bc2e895c521be063c60984d326f64034802866703b24cfc3ad85270e06171407580e313fa165c19f853486af072c22d83f302da50f21a2c70506890d3e1c1945e83335b9c0cc891c82db05b4193c8a32ea909b60dc8847094609b20b6caff086e0d5c0b6834f086a0c9c741434f86ae05b49ed834f06ba0c9e4398617064d0d76a4d9321197a3a1c73c8e851caa26dc50489cd0aa22b9c16396a11cfd0d3e1ab843502da4f6c1fa834f06b90d5e21b8aff086a05b49ed8357194637ec6fc8dfd0fee0ebc1638a2f139a08b42318db6875f1d6c3b093d11be10d5e0e5843508b606d4990843502da4f6ca66835703ba354468e8d531a7e1c0c0be84a9137221047768a33091e105c1848ce707e600340e780e50ba2572a1abd321299a05b49ed81dd1aa2354c69f88410e061fdc1588d0d069f5174193c7c907e50ac633887bd257905b6158816d0c823bc47ab95b50cfa23247fe93211ffe170c2e48ffb1fe219d442087f71fee1c0c1a7416d886e0ac421a8ffb1a56374c7fe83af1f760d5c00a8f910d360c9c0b643afa6423fc421a8ffb0e061fec78a8a090aa2))) (q (ReplayFast.packedGroup 6 0x3234423848b115e19d40db863f09c629c453a8c310ec6517c5168a3103be0bec4e089c3128a2fc422184410ae2060c145836f0d6a52d4a07814909b2011c0e48805019e100410e8067061603ac0e99345110100ce00180290f9e02641ef8c8d18c229c453a803318a63a4c2774033891622bc53a8a710c7e25cca6c8a351886262c0ef8b8717e2301c218818326760ebc79d4003808622d4014863f0f9e0264001803301fe077c0498283145a2b1ca2f82cdad2a30aa141d399030e201424589c108aa4b944eb836f0f620886200883904ee0a0a049c48b006619d445a863f0bae138c2af84d9145a28cc51a89c113164b941108bdf17c60d1c3fe9695264213cc5f58be907b6149c0494221830603040ff940f00c65a5408740ff806622d431f84e3184a295c52c8621068e1d8c5168a3103be11542fb8be513ae1ec4a5a84d9100a09ec41c85c328c500ce31f84e3016e122c019880503c60f5c5d4949d031e18843b18a2d1382115497289d706de1ec420088392d2a4c8496996c30eee4192019c0b7091606dc4208675116a18fc33785d70abe00cc0f18a2d146228cc51a83470ec62eb44e089c3128a262c27987fd25ca0f641ed969526420c2c5da8bb30b42024e31489a68007010c014863f0f9e026417080ff0126201450395871d2608840ef85f302920c5c00182cc86ff5a545f5431783be122c271964106de4b944e082cd945a5a545638bea8443281cac38e9301e3077c5f2409381fe0b8402188410cea22d4014863f0f9e026433785d709c60b340db848b03be024c5f189730ffa28b45188a33138211544e1897b2d2a4c842219541017209ec5f58be90e560a642e187610a4e18a44a085a9134e23f40bf80f081270b3424584f9116a024c1108c350a7a2fe2110c18309160b8445a863f0862056ca07814902c2000c516845f062e1fcc08380d584422832001c48b09f206dc4208675116a19bc2eb82fb13824d1c22a89c303924b9422189d72a8202e439587b7053224f44a08953272615dc06a8ac7000600f451a837f0bd6262c3148b8726423002049c2cd0cde138c218847b0292060c99d8089012606dc0ad8317145a0becb52848b036e210445a89c108aa110c188954105161d04027836b86a21f2a18bd461158e294c52a944b18990b3645a8c4714ae296459a849128c230dc51a898b03be2e1c5f28bfd030657cc99d921504b3022441a40ff85c2010c01487cf0066201405b848b03c60f5cae8818f099e433408584032bfa2ed400783170ec24aca019c8410cea22d431f866f0bae02dc0db848b03c62eb44b987fd145a28c451989c108aa270c4bd96952642110c188954101722ed4b458bb32ab21d8429386291282269c2d488fd02fe00ca05bc1e3175d028e247859d0b32145c868404380521f3c04c80b70a7e318c6198487068e078c5de8845036e29dc45a863f0cde178c0c180a3188a05443e384530086289c3148c5506de31e44028a010802388c2f0842e8147078c5de8c33068e29f453c88b50c7e138c21894b5281e058426c880501fe0dac051408b811600b2051cc332d2a4c84640877701461d948328a0e81ff10c40b0863f281e48540c18c3314fa29e433785e32686022463c96c1005a06f4a2481d3190222742be80eb0eca171420b859a816f1f3c04c80290a7e318c0f18bbd108a06dc53e8a79116a19bc05b8c4503fa114c50d86070c0a26c49968e9318a902de0c18c63108a29f453d8a7714f222d431f85d708624854a5a8e93281e05842418c55283a074c33181bd1de200b4045808900ce283463c8c090fe61ffc414882d0c521c1c5c3840f167a4bc4965906924ca260c4c28987231e1edc3e183e5138a11544d480b704b2234a014c0290a861f3c04c8c8d01fe0b341fa84ee859b310c4578c5303be12442038bf12e4e594c61882cd09e503fe64688af09c603fc277c1df17e103fe0a38a7514e23234278972710de060c2188c53186203ac0b08763120e04245188c7f12f64c8413d8c770b864f3a014c5430f9e03fc277854f0ad6158c24a84f9005115ae2b585e3074115ae0ef8be3166a2f822a7c63f0bc65c9c43781830d6a5a5413244ef908222d42a7818707ea13bc26185630ad618822b1c1df17bd153e42088b50a9e158c2af856b945a115462e81df0acf11a45ee4563908222d40ef8be328c228b422a8c5d08d2013a2a7c1472e4e21bc0c1843102c2157c51684550a9d157ea3086211845153e42088b518ba11a40758c0f185a292c5268c1528c21d8c0848a31182e25ec2e293ce885f18940d8973481ff03fc1fa87cf013214fa07fc5430f9e026445a866f14ee31542178c4502a2077c5f9972701fe30ca217cc550cde14fc0a38a7d14f222d431f84e32e4e21bc0c18431186603ac0d78161068e042464087770eca10bc63c809d18120dac20792a6885f1714217874708d2307a2a1c7cf0a86078c1fa83d68a87150c3e783de8a871f3c2a1854f03c62eb22a7c841116a078c59a9461175628b422a8c5d08d22e9a2a1c7cf013215060f18bbc8a7f077c5f9453dae462e1a29dc5d125d514d636687168a27133c34344f9915219bc3e396c928e1114624a849119e110cea5085ec81ff0d1c02140998a26026407f90e10dbe14d46208c8918be054442288b508a218a49908c74872b0e5423b40df8c82) (q (ReplayFast.packedGroup 6 0x384c0de951b035d0c460c38283899e0f42121d4f32a220b7a081c443048621aa057c0af0ed502fe2e292908133077c0f180030c7e0dec04c81030bb654549b486df11460dac27c87ad148a29245f88bf317be0c44338862117c628b440281870be64e6422a828326b6283c2ab829717ca554c3d880be89f30dac36f944526d2176c31f81df09c61eb41888be3100a061c2f9939926b6580450785572aa65604b20963f0d465a5429843118dbe2fcc1bd8bf1288a2f845248a4526d2170ca8a88a30bb618fc248946109f253642038a2d145e28d43d88be508aa267c4c5966b2b520c445c384f302c614245ed878d0fb65a54990858110ba2fac5f4866b0a4e152414980752a590dd6b2e944526d218fc40281870be64e642bf935b0806100429884c30d4658fa1b5d44506f6138c23d87ad06d60dd4a22837b07ea157c6298c43012630c22afc86f07ea06fc3d6836b06ea060ca8a88a30ce2157c1f2ca2d08aa0a5c3d883d9ab52140c9b485db0c7e1f6cb4a8581004a19ac229879f26a50dd6a8a88a30dbe51149b4837b0c7e138c622847b0b2230cc2e183f510de31541f280eb080e13cc4c189ab2d2a4c8464087eb18f10daea2284e306f65c9c23d41038006078c0ef8aff0133169404c893f174502669b485c32a2a228c36f837b0c7e040c1b5880501321f3c5d78bbb293a2ea45de86710ec6517c5168a3108aa17dc14b93d50f390266532837b09c6026423d436b86f6040ca8a88a30dbe2994271836b09b21f3c5d78a37177652745d68ba9177a06dc24288450abe13e40498763145a28c451a87b1175627044a2898b2cd61104279816707b20dd49a7436b82060deca8a88a30dbe4da43e78baf17762eb45de81b7090a2114338946109f2164ca6c8a2d0f622e945d589c108aa59acad4858f0b1a110caa0828b06d62e9a2d3c97925c9040e2d3810307ea1b7c3e78bad17522ef40498baa8b4f040c1fa81bf26d2170ca8a88a30dbe29942ed837b0c7e1f743e78a37177652745d68ba9177a51843b18a310bee1e7437d88390fb6114a081c3f50dbe29941bd9381099257849bf8a3717762eb45de94eb031a040c3388479082e1ec4a7f45a58f9e0fca02fc1b7108a017a2d0c7b10771164e24888af0a7916461a38c328aff176c86f965d25a513a631f84e8817f02fcb3595a900aa201431f857f1071079605f84c303ca16422bfc70f0afd13a6274856d05250aee33882ba8b234d4c99a86b28b0f59aca7f94fb027a10022bfc29309d115de46195148adb058c29043d78f2e2c1c4fb86570ecd0e561eb88c31de2298c3ec87d70fb60e521ebc8c307ad03560c1960126d2365c2ed863f100a2c3450385f327324d6c0ae80d50aae4b4c2b5c5312e0e10022b1c183161a281c7494099900a063c26784050fba02640b3966a8a7f299429f454faa1e4cca2a1c70713f914fe0fc95f90c7e4e5c2e7851527521f4441796bf09d114460b3815f05b113e63388478882f18e43ee8e94872b105c1ca44e98bb61f6c25dd3530afd123e0ae81632839114e401877926a6338220bc8510bf61f5c31c85db29f257e409e884f0ef21bb441943d7837e214c2c3415b83e207cc19a4099831e201401440898e621d62001c0890132000c0f188af11463bc46ab40f983c62ee205ec509082d02ee0f183d68113000c22980bd017603e4247808902a2077c337815b17de30bc62f81550306517c0db8847145a28d44e093471316110409d84f31c260e949a185ed0c5231d20adc7ad091d02ee24780bd01120e7c22980030132178c0ad80bb14d629b462f94d91d26314205dc2a10175123e05e808902a20e7c0ef81e308a6000c04c85e31772005465f8d2d2b8a53646a48d1f20c633f486f87770ed23504152c5c50ba247da05ec08903be114c00182a5017a2fbc61783f50126314205ec7ad01790a9605e972702b7000c28840bd8112077c0f18453000612ec29f848f1aa902260f18003011231043d68d0e8113114c001854309f2022407c854f185e317ca2f8847145a27049e684751835022627c82a50c82077c2298675000619bc2eb854f14d629b45f78c5f1d26060c0db884709163144274853d145a384c4e089c308ea57cc2218571281e06ac05e828b0112056c016941d2689153e3d682a589f2077c0f1845300062ee465f8d2d2b8a437c423848b1a92350459987610b8a149c5168a31138225ec2d485d10f9203ac30b858b03a606ec1528cfd279a11d467442a589162a8c55090631a3e14f470983590549150e23584f88a7f214c5dc8cbf097657141fa90df037e33f46a48d1f1a821d8c48385c50a4e28c43e4897b2d22194227cc4f90006026428bc4e32d1113e60f1800301322ee422dc4e308b512ee5dc9381197d123e229800310822c7c27c849519f910be2a8845e81f312542458f668177060c320842f017606aa042c0f90306162cae280190109114e001809903c6355c3d68c8a885f19040c180fd2d95105e2b88594810b021401681610351103e0da81b71cc903560c194490212035401643e598aa123461943db97562ecc18bc62928e10c2e46d859c80070dec00140c7818e189207fc5e30975024e24a88af068e241c033c4072405010e03a940e806705241864029899e0ffc2018387046a4d42001c0290f9e026433785d7000600ccb2983df18c2) (ReplayFast.packedGroup 6 0x18d4493801101be08f63d68bf281bf00ec42980110c6a176c14a972710de4da40e885d1047900460f1803b00221f8c00180df04034da42e186350df214249d487c92d2a2ecc5da862f0e06149cb378ae681bf00ec5848083927e2ef2008c03b14c618d42ed80df272e173c28d81f9275214543ef8201002257e43e988750b2a53cc016857b027a020a174cbe90b262faa06fc0df0c6a1f2405d40df800624fc06f841f08562eaa06fc099000600ec49f81e3176622dc38180df177a22e454992f281bf22dc3fb891d141227342a88ae72afe0bbc5da8baf1e6a2ea2041c6b30a5a1bb42b2406d901e06c42c3403b8c6a1f2404c951509c6232c298803b030e5804ad1806d14e213bc0c382c109a60f42036d515007618d4001809909c64eac036841f0852020c17488cb01be2f84af18e088107000c036842b2756545401d86350132138c46580830f922e8a041c80d26d218d42ed818f1826134c9bd827f037a076431293bd0b5a5a341b5810e80db5454451803b010618d4298806d0f92000c9d585e717ca0894381870517d2520c5ed45318c6a1f2405d806daa2a00ec31a85db0132138c0c7806d11960dac643406d8076063ca8a93690c6a176c04c84e31196304c269880d26f606f40ec86250b5a01b4087968d04fd126e33685c68477126c11d4393908e14c212bc2571ded0c9e2dc967c81ab0fd406a42c1864e16ba15bc3f5072509fe269827e805f0adc01742bf85820afc321409f900a027a1fec3fd00050ee633683b883eb21640fa403988e600e2153c8b9054d048601a812085eb19bc17a45ef82da377a2b6c63b0ad902664098098805700acb7945e58a02234a262c4c519d5171e45986368b6719b4799423b908a08ea29bc2772e3514c624e94c8877b22c42e343b991665a6a12bc81319b104360f990b081f3053c83f403b927e00ec0018cc50826077c5f8867103c60ee4086403b927e03e40c1800300762bdc2dc403b810603e40c196010006204ca8a88a326d2170c31a84e3119614dc12b8c5314e229bc5398c6118861fec21d84852ca630c42798983130a261c4d8897105f6255ca02803b2d0a31da12bd3210ce203e4001881309c6545446585370106060cb0088a326d2170c31a83bd2d2a095a1decc47189630d43de83778e06089212bc25718b230ec242837684af1fec317825728da294461e843b0e062624610425794ae30dc21d87030f7a1704612834720e903e600180f9082610ac49f8bac81f324fc1ef80832a2a228c9b485c30c6a000c40984e30ce2232c0f18baf175a06dc24280f9280a05569908bb281f3211451b898712ea2884aec84f3088621ac5d3833f293a0a2c3a082430875020e04180f9030e54549b486350bb6000c40984e31196095cb3c95850de614c40d7410d97764eac5d140f9927e020c1fa83e301060fd400193ab02a9020ea8a88a30006138c0868413085603e4662943d0b7a16cc0418cb281f34da431a881309c603e40c1886f281e2bdc08e85b8821b0ef4086893f09dd0f8e5f881dd17750ef60018671021a17941dcd3ab2a2a228c9b485c30c6a178c3d693212d2a33145f48beb0ff618bca028703123a19cc2938987141628444ab935f0a8a142437c85f90f6205240b292bd29c22f8432a8747077a0ee4509800907c62e1a2f3c7b10f7a5b1c5f045e5821a4da400193ab0ba205560f18ba2821b5454001881309c60554001881309c603e6a8a93690c6a5a542e888cb01f20432230d3212d2a4b4a086c859037e0fd4086892f099a075c98d818d018a11822efc891269d04361fa810c8bbb104c2158cb28bb307e41e793a889770e141fd823304620a4c25d45d590b64bfa2a7c495091633ca0f2c2010a9e4e8c08741c1a9fe07040c581e48b8312142468c248b7f2b9c74045bd8826107c71f45bb8ce20a5c9e08e688a971c0c317854a8927124c0ef848d17bd124e2498be28b73104c20f8c348aff318c62c857f18b516de0ef8cb48b275014573457f80be2b9a147d3b927ad03e626084cd037e21642ed828f1c0a04342a7405f8c6a1714a0240038006026403b805f03be026449f80f917de14de0c18af682ab3a8c465413b9a5a343ca6c8d5680bf545445181df0c6a04ec04c893f01f231445f78c410ada060c02f8927191653640498c5f2bc230ba02fc09902763bd407c81df17de060c5358c5114da545445184e31912232c75183e718be055402f40af89aa02ba1c5c3c1078659aa147c5db037e2164335857b0afa133477e8ae50c6a157c3f8802d1d2201b49ad951f04a71f9428f410d899206fc42c8ae51dfa1324b9381bf0c6a176c42c810d0cd6157c2be87f1283e057c1c593c8821b4c6c265810d04a504ee04c8003027614dc0ef828e8a6f04ec04c81e303be24fc5dc853717dd04de09b87128abf059c2904537a0c6133c31a856d2d9a5a54a75801914d650720f2c6350bb6147ca7d81e48a0f176c9cb85150a3a173c3ef931f160504ee04c800300ee18d409d809909c6141c33f821f1195141e04c81df09f324fc5f7436b89a6063c86f937b0b6e076209dc099000601dc04c863502761f2407c413b95f618d404c8537013205740b1891f030e18d4778936d07ea228c33e85c30b92173c2e8801918ea29ac6208c8b185e317c2838c7d28be211c2938a351616262c075813b03a6)))) (q (q (ReplayFast.packedGroup 6 0x1eb4019407d916e03c2019c0df000618ac019807b010a01f408c8c43191a29d45388c6117e2060c74988b707ce314c0b095f3012a1fec2098485180e55340608824810b01ec3d6808481e34374060c8e1170d0216001803300fa01ec6468c6117e230c4b29848703060b0445b8c530ff6104c2798983130e26c44e680f7123a301c9a18c7680f7077c019807b010a051c1f48003116e02140a38033000603040f18cc119fe57140c784d326f6352c0ec875b21be03ac1e28d42818301f4019800303c634bc67f8d21090a1fec209834709e6261c045c9cd123a4c846a1408580660f7a03ec1df011600cc042972700f9021608c8033011602141fa8e8d058a3922042c08b0066046427180851d4601f2042cc8d1d1a2e747db80850181022e0ef803303c635645dd841b198100ce0ef800301be1eec08c803301e203d40458ad901f61eb400188b317c22f6c16284290e0a08945f240fb901a13440c384050c82562c749408b8f5a000c459811901162f8c5f087fb082616cc24d8be50e8e159a045c2e111661eec31584d51d46065cb6694eb0032041c04583b914422734410821114a630d41d68bfa81174e7c333801929d65b340c188b3188e295c61b808b0ff6104c2d983ad02c20254127874103521424af3859a81eb03c401980df03c6000c3dd811903ee134411e906319622a145418247196a06dc42283b9143628844b889cd042232acb46822f06b2062c1fd836f088a0a2c19a80f501f6021c141c2092cc1091e459938508d232ac6569191042108f600188b31746123c1968baf174a10a412341f7916607dc1f48cb30bba1fec2d9824f0e8214243a3853b195907de4598bab175a124c23484130b661d1c5d340f18132145c01980df03c62ef4091938120c608f2019c1f70f5a037c1c9848901e207dc1608641000622cc0198be483ef037c1c9848901e2078c00188b30f760464008809903ee0a0c6588caf196a121c0db83b917da0aec50d8a2102920dbc4b889cd274a32b410883471956071c102835f07a64c8407290af1e4244fa141c80d000622cc3dd866f0c56063c26995c5080a006460986ef267e198c333836b0c4a19e407185972b9216620fbc80d03c6000c45987bb17462ea45d7818f09a6121c15d836f07fd03c614187ad0506000c1dd80f103ee2f8a1ddc641000622cc0c183bb188e4c8c5f643bb91661eec31587fb08261704174849b068e3092141c1e30006124c14185b7196617743fd849a8507000c0f18283068e0eea141c28319e10eeeae281e3000622cc3dd866f0c56123468a8cf11a3606dc1dc8487077619cc5128cdd2cbe26f42b883c90bd1123645987bb0c561fec20982e9093612346794493975a07dc5d744898726037c0f181190912124c75182c50199124e24783f519620e14263962d0f91123e5d584c1174512260f1800309121eb400181e309123a8c45987bb0c562f7c5f18493091d122645987bb0c56122420d8caf19661234247c34705d112265d68ba9091a5274174403380662fb21e4c5d101ca519a174c41305d10e4e04c84e311963bc40a3c09909c6232c0f194bb177902160a3808485d326cc410428399e607de3fd81f6847b000c0f194991a4634c40fbc4130935048e0f18cc28233077c001841f0022026409188b700ee18ac33781510f822574a54808d007607dc1b787030e0a1fec08c81e3047a19043fd90e10506437c76f95e31fa50a0ea518c792906302211ec39f002a08f46618489197108f611e90df1a324db46a2423d847a4db45de423d98aa22e410c41198006048c04c801100ee107c45b803b0ff60234382870302a208f408c87ad17d22f6ca418be282330e7c271811908f60fd47518c911fa5046620f839f09c611ec1fa8ea3023108f61cf801101321a6c0018077083e1f040a88c188247000c20f8011013222b43fb803b00ed046664694a309ad037e008809900ed017e00a960a807719bc0a894508023077c08c805f01be00ec0088003115a247c31a84e30f5a140c61b8a5117c255fc51793692642170c61d9405102a0c9c7498c208233077c01d8011123e017c08c90e11c95046602f803b0022247c31a8ef111724da459c8b3b2b56311202fc1df2642017a045ca5914ae0f44612405f8006017c3fb88ad083e14c443f80df002200ec3d6856d0a06022c0db83932afe28bc17489cd030624746258a61050630a2045c7ad0c6a5a542bf405f83be037c008803b0c6a000c02f90df023222dc86f851d083e247c778818311724da48498c6314f229f42e18c810116520c604870513120a0c619408b94fa29e4631818309c6280c62a815d01520dc42428123091e074c0de808a8247320461984d90eee048a02fc03b002218d43d6805f0233249c5f9405f800622dc01d8503002215b43d6841f01be18d4778818311724da4b4a8c63190229e463c85c30e06149c02f8989130e25d44d78c3307a2120c26795d909e6528c62a834d123a24e450486571362168c3af83c881bf004406f803b123e04640ef8003047a107c00880df0a5914c61a382ef092a480a296c8b705d1140e31a8503003209a437c88750cf514563b0879d13ea13be4d585511e7108f600884ef0076037c0ef93c3047913be0ef8003116e037c01d8011123e16f427782e9a6d2170c31a87ad26425a5417444ef8076) (q (ReplayFast.packedGroup 6 0x129c08c41ab9a0a386468841979ab234046918d311a2619c40db84992e521ef43e3813b0313112c0b641559c9e397473a94d91c85051e0008d251a0e345ca6c8d3c807b119401e412fa642049c0978e311c5e38dc31782791c7504be2538be2824f2fc440981190bce095a01ec001007a32dc078c7ad17cd00f607887ad023621bc07582950906060c32081bf00025a24b4a867d003200942e1831b04ca176c3ed84530c4a00f4292883f024e3dbc5859010824f120c000867107ca2104a0988870ec63d6208dc00118dd03c607881bf000234ec69c8d0719ea345c69e86710c7e1ff4253845f145a115414b87b10f8e34dc9b494f90312074c2e883d881e3204c07882950906596400095f72bea03ec08c90171f3e03dc7e541198ce204ba07dc0012bee3e847e6901901ef103401d40cd800231b461c8c6f0ce21ef406640f1800234ec6838cf51a2e34f433887bd094e0336ad89412818f203c10a40bb8ff6104c41240998f621eecb63807680f71fdca39899721b900f60c185db0c76031a019c671198d00464208c5c801f15543894003801e100a000c1df00f61eb403d8641000200f400188ad002210a420984ed17b62f8ca418be902460dfa008c0330132004403b866f0bae000401e86750006291c5218be5036e211cabf848b145a27044e184430e5602e40784033800200f403d8033023211ac066407b8132004403b866f000618ac2eb8001007a1fdc45686750066218408c807b01ee046c0f190df196a02ec85781b7108e55fc2458a2d1dda27044e185dd09da11042b8812306de32ec23a85cd018619f418a86132c5a529465740f7806611ac000803d0232046a05dc1e3197101ee00080bb007b01ec3d6803c81e355fc51a898b145e2734245862b0fee22b4412853128b2576438086fd02a900f60788011013201ec03b866f000618ac2eb86410cfa170c0c188ad0cea03dc07d8147082606ac0938149036e211cabf848b145a28c417d89c1268e270c2fb81c903d6110c2f685eb0e5600f20a3c07b0c82060c33e85c30022026403b80f101ee03ec170866f000618ac2eb88ad0cea051c0db88472afe122c7768a2d145e28d438086fd1382270c4e6898b03d6110c280872b01725164aec81558f66277c14c4147a642316207dc66f000618ac2eb88ad0cea03ec0db88472afe122c5168a3105f627049a389c30bee110c395814703d606ac0a485ed039217ac01ec7b30f7e206401e84ed09fe1d743ce41478fee22b42988eed18521c1458940fb984a316424a834526862ff207bc0f10022026403d80770cde000c2eb86410cfa170c0c187f7115a19d440a870301ee03ec20981ab0292096c3d987bf024e06dc423957f091628b451789c1138642540f584430e5602e42f2412794b2295c7498c4681f7000c03d864101e21fdc456891d141227342a88ae72afe5a5462d40f78b8619043fb8675184a55fc51790950a4e0b3207ac4cf293e037a078c07b0c8219f443787a10066004408c807b03060fd443797270006190407a846b1876424c07840f58cfa170c3fb88ad102a308c209891d139a2b9c16640f184ca280a03dc0030066218408c807b03c603c40aa90df1a12349c0db88472afe122c51689c1088603d468c9063024e33da07ac0032afe28d44c5848b02323424456803310c2104caec835681e3078c03d80030fee22b41fa815521be4e0468c8cf7082614c203dc0030fee22b403d95c503c603ec078906301ea247420984ed0246346a07aca09139a1544573957f1a5103c6001803300f6078c07d95c50fee22b443081190a9e03d407b81b7108e55fc48e8a2d082613b44e080f10886048c67c8127851a0d5a091c5c5016d03eeae287f7115a4e041fa845101ee247420984ed19e2346c2e2864881ef1fdc50489cd0aa22b9c1778cf881eb34a41d18cf281e357146858d030b8a418c40a8cee81832734573407b8006004404c80770c561fdc456803310c201ec0f1870308d62ebc0db88472afe122c5168eed138210a42098441174a2eb41b7847501860c545d484cf145502de3818514812b149c4d48ae6800300043d6800100664d840918001006602549b080330132000c08c80c103c6437c6a295c51a9a149c2e288b70e0610e42e887c90c2e02dc83187771a020d1c3b289fd256e4c3438d847504ea0c6445040b7916e218469194990826121448e8a1508ea262caec80c2812b00040199361012a078c6984095800622dc00180012702571486f87c90c2e56b407581e31a0235145db8d4c800300cc04a800121c203c405b81e30066552c5d140f180664db405d40b7816e000c008809900ee00cc0f1862b109a22e42718ba9293a2eb42438413116e0ba43d8887d07c24aaa000c0950232004400180990002150432080770c56318c5f98a79188a29f40c18e9318aa121403e8c09075e503c79d81aa81bf5b341cb94b48003025401988610232138c2a086410b22037c1b480c318c62fcc6198c451de2060c243828d063249ec00084d910f221c4186927d01ae0f2c15f40df8066046423a8c448183078c68940958066046404a90e108d6311204ac1e3006602ec0938bbc810b18ac3dd843280f7078c08c8baa806701ec019809910fe145a03dc07b013200cc43f845a80f70f7c00180330022026403b83fd09ce2812019c1df00f6) (ReplayFast.packedGroup 6 0x5744085813b031205b45dd8671108206b46878d0b12ce286c2a893e4835b51c43158bb8831357440858019096e53ac015818f06a618d4a8694ff07a24e3c1ff964510120c8ca808242827700ac0c48d1280f7000403d9689196d01ee000807b16f22ddc7498d3a80f75a240008d251a0e34e40198a25137a27ec03d40df80fe037c23284c300020fd465b838f00022b7c571807081bf01fc23284c300020fd47218e731cea39c442087f70f7a055450d8a210aa22734441875b0276584411780de82770d4406fd67f1c1d01fe03f821106a604ec21a81ad01be077c71f8e411c8e392417e8e19023205b449f85e683bf077c72c8e571c9a21043fb8033143615449f28e5321263944125c62f0e060ac20efc7fd29b2399c732867110821ef413c88690c5e286c72f85512126398444141ad85c2037c7348e8d1cb62bbc5788e4b1d1606dc4228371006619c420687fb0f7a286c510946d044a26c44b887a512b2180c3038601088a0edc1f687290d76092c37081ac81bf0b8425684bd02161ab406f413b83be12f494d813b04aa0bbc3388841059a05b4315896728e2286c681948b1a0904ee09d8d1e85df34bc69094d91a210b3625e94eb29fe1ec42b0884102aa286c2a888830eb60ba41778973059a3412177cd1f27ca346a174c4bd1dc2042ca8242cd8276536413c862f27ca349c8498d2884ab12f4a758d591a4634c46898d570ce206dc4228371293203dc206803328da05b450d86070c5e53fc4d8897107da3514a19962b088a08748498771066d084603f814704aa084215fc7c702a9099e0008b551682536459742558002099c12a82ab8f5a30e2133c00104cb1eb46244255800253643d68c56842300040d8c7ad18dd06aea6c8fc882ab19c414b40d58002055203fc0d508ca5c9c03f412fad2a39b206ac46501a9049e07b816c81ab000468b8d3b1a0e34f465b8671108213249bf94eb01d6042c69a81271a6e1f1c06a8296824f19c49b494ff0b861ec414b9409143503561c18ac280f7596469b403d807a01ec09781ab01aa56ec0158325029239047248e2f1c96391c5f684a102da24fc09340d580023e347218f9f1f423d3c25080d51f3a0464b2c8c72835711ecadd814900560c940d581b11d1238ec73387f7108e12844428a2d268e27ec0fec16d127e2fc20d8c325036238e473284a1032213e40b641b18ce256ec0a487bd010a16ec0b68a1b127e1544163876317bd06ae7468e691d162fb40b6893f17e500ae0c384b906c22c34ad1802a81ab061c320880501aa17cc50085e10282065e2308400832351c40fe8605085e286a097c07b000204bc6838cb119de34146898d110d1212840dd84351a1e06ac0d88118825f01ec09781971982330c6578cb5032232fca3b87b1069e16ea0cbc689037610d40c481971a5e33fc6aa8847094256dc516934713f605b449f8bba832f10d433881971a5a33f4a2f8a2d08aa0a5c0fe81b18f6253fc0b641978ce21ef414b8a1b144a15444de82c713f605b49b4876319e60c1c79e41898d1210d40c784b903b206ec6ac8aab155234c46ab87bd0066289451089bd139a27ec0b6863529fe4e3cb3f800d19ae1fa41ff806b05560ccc466412f8002349469d8cf51a7a517c516845503fa34dc49f8bb080f701ec23283f500ff00040784071900a061c9ad85db0c820ffc2018391036201c4274407b88ca00041fa8cb6807b00f423d819700f6138403f8823025e062472b8e3f1192099c27e833f059e09520c4c07b00fe04bc4118189086a391a0c4d4d904ca399a097c823025e39640c48e48825f0464627893f025d0626a6c81e31ccd01fe7468e5b1c7a392c7348671094a06dcb9487bd0f8e0624745407b842201ec15f82cd00fe10d47c342cd886a3f7203fc3250ce23ef47ae945f145a115414b807f127e314215fc07b04220afc19282c18f5a310215fd4d9057e099421a900084cb53643388265282605b451687c72b5d0afe0c18483094e4e7cb668f6707662c64b7d4265927e112c62f407b8422060c32088132c9e01ec0f78f891efe0bb470c816d127e30d20f7c7f703de3efc7af946f145a4d1c13289fb02d9099649f8c5283df19c43de8119052e120c50d8551058e1d8c58b94b480f7060c320826505da07bc7aa827502da18ac03d8ebf282e310a13ac93f188507be33888410232504c3d887bb145a05b417d89c108aa545449f966b10d605243a08c37036e110c0e4828b019e13ec16f81ef09ee52d2132c7f70306536407b816d127e4da4b0085c318c2091ea6c81830ce21ef408c82970906129c50d96cd29d62c64a2381091ec5084604e8fc1042210d47ef42119f163f840198a25137a27ec0b6893f18a902761088fb71f2a027421a8fb4813b211433887fb047a05b4b24862b17da4af40a48fa90e0a06a404e8ec0847b24fc6224211842208f421a9030847b060c338821502da1f1c11e81b706e2289c2418499273e5b341d98f7d164e5bea11ec4352005085649f844b191508463fd80f702da24fc64681f78f7a19c420687fb2642318c0db946d2e5218bc24c8f72832f00f40cb847a83bf32cc6618cb129b232d20cbc19703be07dc21a8d1e83ef10d409d41df83be34546788d031a4207ae25081e38f7a04620efc1df05da34440d5811902da1ec410041df90265364a898d2f19e6))) (q (ReplayFast.packedGroup 6 0x2147d28f87188257147d58527296504be420893f26d230d461d85c3019a53f2093cfb51f165bfc20c8e99047a05b2019c1930066300c093812f21be32340c8816d035232220c8c4b92126437c0c781ff03b20fd40c4810f03ca088c4048080818b0a7c06241278296064c09784b907ea0644093816d002a06a464490012b8a418c81487771ef61d8498341a98fee3c420c8d031204a3234212893f065205b2097c193025e06440b680150d3604d42328106832324fc0a3cc5329b21194630412fa0623f8464694a701ee04ba093c4b929d60fd40c9893f031253fc6448c6118621ec43198425108e1d8ca7a41079fba53648004033a64200ca05cc841020d00ce05c8c150c62051c09383f50065051e7939471183604be49f816c824f3d1c60f8f13127e2c5409340b98ce2064c05c84b907ea53ac01988411e4e2c7c0b6893f031253fc62f8c2f0f620d3c36e4033832604bc31a893f26d2322c63c8c630b8610941318032817302e44208f27163e05b449f936918ea31442e180cd0277172463e40b98ce2064c23280b9127e04be0b680150d362c7c09a8107908a400a05ccc8b2946318c319961680f700ac05c807a81eb171406640b9800202e47398e750002390c5f38841163e24fc73740b98c7e000405c87c91871033631887fd019902e631f800101ea041c05c8841163e169207ac0f50c7e0004083c7c918d903d605c80f5127e0004402818f108219c42ed863f03264da4b4a84610b86319ca238a1b10d21ec42c340f58172210431f8193000224fc62487fd29b2315c0df853f18ca18c49b496950b86319c066c7610a4e0baa05cc63f00021f24637407b805601ec0008e431ce639d47938e7080f701ec03fc3f508f501ee0c980012cb201dc00a8c730d36053416491e907f24c9451080fb02aa111a021c001019a31aa015c02b06f62184061800100f63d5c021807f1cea00047ab8e7101724c8473540b98c8219f42e180011eae05c4097407f9eae2184061800108da01fc03b80b91fd240747ce94d901ea3f2205cc861018611b41708f57020e03d43fb86750cde175c320867d0b863d5c000813b1f1a2cc45968f81036e211c24e8973145a28bc4e089c30886110439580b906f20a6449e81eb139a18ac2eb8703212a207429487bf13b504ee3fb866f000205444fd87c101ee26d412d8fb90aa21c0c18381ac820f00045bd8b7d1d2603ea03fcf570002041c5ba8fe916e640747ce807f0355041e0c196011eae00040c881a90276051c08381ad29b23e648498f96835b3f148498fc28277060cb008001035a04ec0f5d3211f2d06b62cf8019099e527c188413b82760004a6c93211f8504ee000813a8353060cb0086410cfa170c0b8800103525a547cc41a9800206a4083c4cf2ba253ac085810700322dac9a841a98fee593c13383d1090606a40db8847278e28b451789c1139a00f422041a980025a547f241718fee1d840b88527068506460c196010c8219f42e180011f422dec5be8fed00fe0f447e695f709060644990900a83230dc4206862f0e0624745048a0b142226c44ab935f12de182cb73854500ea14240d495a902921682021cf570c8221840618001008638d47218e751ce21fdc2368e5d01aa06dc42384a128de28b451789c1139a110401e8e6b0cfa520c2e183451c1d05c63fb86750e062b9c2939094828b1f0404ec70304b5010e7ab804300020732021c09d1eae00040218144828f3f948498fe2828b1eb40008141a642319209dd3211fc5010e320867d0b86010cb4a801916d656ac63340438e0618bc5738527133e010c2a6409d9eae190433e800116fa2dec32095ab18dd01ee239807b000232dc23681470002418c5d8407b88e6000467a8d391a0e34f43fb846d1a4a211c250946f145a28bc4e089cd266e00f4020d3211a6500f6317891d0e060e9440e402b807a300c000800500560104601807b182a14cc04e8e291c3604ec716409dae4e11fa03dc001000a33a46768cad19b612f460a94eb0c5e5aa413c82ff19ba0fd406f402b807a300c0008005185a00ac020c8c91de200040028ced19b6112c60a831702d900ae601807b028200ac7148e1b1c5a01040f1402b8002001460a8c03005605140b68629013a51c478382ed1c323c0204ec001000a00ac04e8f12828b24fc6068001000a00ac32081832c9e300c0a2817129b207bc7874171a6d2170c0c196011e36091c78541458002001449f8f1303ee08520a0cce919be33b40f58cda80f70004002807b2b8230547148e1b1c5a14cc09dc62f0fee2104bad82b080f733a46768cad19b6078c1fa84a719b900f603d803c81bf12f412e407f83065804188407b80fe037c03d813b06a62324349413b900a000409d8cb71cba390c7398e75030e0504737819109060e9a0a0c18700023974402863f0bb64d6c29293990be60dd49b48075141a155c2e18e6b2aa60514abc848306de4ddc97295a9107225d428486fb133e152209dc00120c6158c5d8407b80f612dc09d81ad0c82061cadd9425028a052402381df02da095c0b8866f02820ffc3f982111d12392470a842327fd08462dd8a25137a586cb6a93211cf5077eadd8641284a12dc0a28187127e0574b2282352e1106b665a8cc1198632c465f8033143628942a889bd13f605b431a93e52d2a32ea09dd0630056) (q (ReplayFast.packedGroup 6 0x5b40a384650f5a30fc62095770231051e337815128e21f1c042862902aa286c2a889b926423f3a006c01d127e4da42e1800d1806051c6448c430fee11940ef8c611862582442384a3068a28b45178c0713822734a419337007a31da0a3c93f028e310a006c93f003a21040068c151836303409dc7f704950036420867126d2170c49f95150c8206d410381872b7650940a4815d00ea11940ef813b03c630dc610945f09460d14516800d17f20bec4e084550392110c43584f7019e0a2c3a0826f2c8904ee9b485c3036a30bc62f945f093e28b45178a3308aa267c18481550f6204ecb9b81cf26421424303860b0a8e31d20f1c7f703c61ef40b984ab1849081e9b485c3127e19042329577040e310499085c9187605c461e420783c631441728c5e827730bc077813a83ef00c421a803103ee34446878cdb0fee07f40b687bb02e6119468241fd927e089a0fbc03103ee300c674867110821ef44348a25137a27ec0b6893f174d07de0fb816d03fa35544fd89b508ca1544b048d2e83fb054433794710f8e0214302817308ca34b20fbc93f17722eec0f184a308ca2eba074c0e91a2607be3d68c4481d3007401880e911923bc4076c63f0f922ef2074c01d006203b407481ef0f5a307a0f7c16d02a211943d681ad991632345f68c6281d3190449f93691916307c64685c30f7a19c40d6942500ea119463181df01d230cc5128a21093e268c4e682bb2cfe3024a418c790c5e1c0c2a68609007906b649f8c8d19163154a57846518c503b60188d571ab233b45de893f02da0bcc5f684651a6100c600080310556341a06acf9d287a30e2018c001006200cc06a80d101da06b400087ad03770fcca388629028106b6402818726b6176c31f80710be64e6413d84612d2a05742b540718f5a20140c3935b0a4a210450395870c7e000403884c304f65a5461385c30606319a068c0010c7e034206ac0010066232c06a86710002545403b815128e202143149397200d035680d943d18d9010e1b29014806311ec0008033008618fc06a80ed0c7e000400281ad04ca12a40184043806600040e884a90376010ca1e901a83a33f24a1e8c488377000425481e3008606c63d68d38835b00041328671036a00040be89b909521ff4204832f145a28bc5188a330e820bec22a878112f60c240aa81cf0f621f1c1d883a501d607241f880cf043a18fc3d696b526425a541f98c6514b62ffc13d8c670bb61f6cb9b83a910ba1604613866b053e0d44226833481db1eb463640318ce206d4000817d13721ff41978a2d145e28c451982fb08aa267c3c0897b06120554a8583eb039e1ec43e383ab0f721f141b981c9087200143d693212d2a29741f98c6504f6319cb9b83a90a4e170c0768509184e00c414f85490f1a1c1c37f8bff13e60d4493c418b85ae0b5427240d5800203463e48bb0806700040d88d3c8057000480e943d18dd0076019802b003901e69c6884e8057218423980c2803b00cc0158001003a390c7d0807906f6571486f8f9d1f323e5c31987f70a4e1c0c2e28e2115cd01e60008c38803b00cc00e802a80db19bc2eb934713860bd42b8943680ab2ffc03c8c64803b000400e8004805f1d8c3b08f688047170c31a85cf0b9207ba00ec02f0002035473a801d1cde06a41bd8e70803b5454000819315be2b8c43b88712b5253fcb358055003a008c0c5813f01a201b40d640d5805e03540dd81d106f6064c00a84250842063c0a580011db22dd45b981a10d0231ac0f2d0910b164bec04341d18326005406a842502960004461901d18d6571486f9063201e401c3bb8761054906ee06a84252a2a00041ca8b730326298c0c7887710e256a4a7f966b00da015400e8023037603440d6c1e5023d03560a58193000206b406a81d1002a01dc0d48c6b2b8a418c80787770ec2479a0e8c93f03a254520f7cc650b26319a0e8c1930bb6063c43b887129fe007401181bb0a264da4a7581d303a2043a0f2c51f21a101b631a85db00d906b646182071e390356000811b2b8a437c831901320161ddc7b885c50eca1744974402f805e11b406a41ab80022f9a054c193084a4c92017c00108da00bc054837b2b8a437c0c481011f923f147e195f7084a0e320c4cfb91fd23f947f1876107ed02a6236802f000201ec0808c4880f7000462b402f8296064c0008fcd1fda102c1b880a9118621e443b901d01f618d4a7f94fb259a53ac31980012bee0dc40db840b02f2052c24184d90d1a27bc17089611362193c17d8957138228240e483b5087a43740174033805600cc03d40a9a3d602a49684033886a00cc0c48e471c92392c338819102da05340424191927e2f820c4c03303123a2474681a903f906260a58033032619c40c4816d002a1a6c12b862d086604d47454189806624fc5f781279e4e2fca019c033024e300c7db818903224c847d3419187ea3e4c42384b9031e07640758c432b8a418c7d692fd1ea906267d981931f12111c13a816d002a05348f5846509ee3e4c24e91e2824f4c84093412f829a19c4b7f80852c5e3a62093c6710066064c09383f5025e05b400a862d029a06242198085187e3e94ae290631f561ddc77c82a483133ed45f68f94825f12e4a7583f5127e53fc6208c0d188a30dc3d881190312128461041278066049c4208671025e05b42eb862d029a) (ReplayFast.packedGroup 6 0x7745f740898da60222041d5151192020a015c023003a00ac00340a990822c7a01dc74729c100ae21a814b032600ec054816d002a00ac46391eb03ba10942058e56805718b40c9801502961a6c09a802b28e25342054c635127600ec041c93f010607745f88f2717dd020e49f8c8b0326077409382b28077052c0c982ad0076005404188c712765c648f586170842109420581a11c262d345a781e518a1020e0b6862d032600540a5847f0d3612cc1488135005651c47ee840b1912478c07e84a71ef500ae01584f5206100ee0c982ad0c6a24fcacd828f02d2545423f84fb0522538ca7f962b1b1a00ec04190ab0491020e148951509f618d4acd893f0bb60ab422c81c313aa043450b828126421c6c1098c071e4e301201dc2912a2a13ec31a893f0bb60ab401580ad08b2070c4ea810d142e0a04990871b04263022011c01d000e008c156848106f6020c156847707ea000401d8077035200f201dc93f007500f60ee8e70807700ec156803c81070ab423b800107ea077473a4023800e008c00e4071855a11dc240885310ee21e42ed82ad05e21be42c4815880470ab4240837b00e219d40548023055a11dc00080831f9205e43fe81dd1ce2437c9c095c5200e3db40178777201e18c4483906b1e81020e0d48079927e01da038c0230002407449f80fa80470ab4240837b0046046a01dc1dd0355008e054800118d600040d480770076008c795403b855a120431a847710a6064c43b87210df253fc09f811f0b0219f2018c3832825007600e8007006201c401d80791eae16d4113407986f601e201dc071007610d404186410f5a4c84b4a867d0b8603447d38fad02e23eca068c84118ba286c2a88c41060a30f204ecc51060a3132041c6410cfa170cb4a93210f5a020c644808598fe05c463b40838c8219f42e1969526421eb44208c5d14364224638813b18f900ee21a803b1a22343c3fb88410ce207f40b687bb0c5605cc08c92bd1756341425484ab0f92437c6818cef2c063ada01dc2ad007605b400a869b02a2020c068932108fe13ec27b808523ae47c43e48341069212a430a86170c4e51c4aeb8cfe80e301c41bd8071007e01c403cc8c71eae16d49cb959b02da19bc0a88bb901da2eca038c07100f219043d696950cfa170c04e8c431082317450d8be10aa200640c195c106c2511c7c789731f050276320867d0b865a54990843502da19bc0a880e901aa095c7448e7d0fee027206ac1510c825a5400c9321086a19bcae08361020e0354076c7f7028903a60a89471057e20f43148a1b1cf6407c0c1944680f324fc03c8c4300f224fc5f0884118ba286c320969526d2170c49f8183288e30f203cc6412d2a4c849b485c3089601e40748e891cfa05c474040e98c825a5499093690b86112cad195c106c2041c06a81711faa53647fc40d59fa253647fa4079927e112c32096951082317450d855100f22fbc1828bea80f3210462e8a1b0c825a549b485c30896568c49f81832b820d84a238c4d29b2316a038c071086a01e2068c1510106481a03cc16d0cde4c8403c8d111a1e342442087f70f7618ac38192bc80f305b499082ad08fe02143e486170c4e21cc03c408587b62eea041c7c72922355203cd471198101c6225893f175600ee49f863517722eec3de815526425a5450d8bb309de2ed2018c01d000e00ec018837b000201c43d6943d1a7101c603c8032806300c431f87c9006200040198071187206ec63640718c7e0004636867110821d1c62e832f143631242a8807118ae0ae4b4a8c668063232c778803080770074003803b01a20dec04280010106390c7398e6f108251c415f86050c52286c735855111061d6c3b0852b1cd9020e3d681830c7e5a5433e85c3010502162bb800101e24da43d685c30b92060c041c00118da319c420944708ad00ee00e800700761eb403cc6412d2a000433e85c3264231ac021cc6702e2319201dc2ad000232dc69c8d070fee00ec69b80f71a2e00f61fa8476807724fc019c001176100760038033003a10d40f78f57007a05b401d87ad191900ee3d6803b191500f649f8c4526d2170c49f8f570c82322c64693212d2a1ef4b478c7919022894510862f0e06268c4e6965b212e50a462a401d81da344c019803d2b3605b4233801c807b355c68980331ab2020c0b6803b93f60fe451096ba803b05446ab8d3117da35642da8bbc800f00740ee8006805710942058fde801b58345104007803a001c43080c308e60dec43080c3007600ac000803100f203540068043039a0004a1e862b18ae4c84b39870318c900362ed81870c8206d400087ad0eae09a46358a5b18ae1fdcb048847094628b451789c1139a110401e800d18c901e6430846d018500ee1bd800101aa00c40158001007601dc0e887fd01ee073201dc031005600040e686410cfa0004a1e8327004500c60008d39287a2ec2006c51b00f20032015c37b00550036283815d03f1001e00e803101d207dc21a801d001a05b4337803b18063054003862902aa51c42198a1b02921544add89b91dfd00ee0b681472b760524232808503be078c3fb803b13f6108c4da85512c12318426e8ed2810b19bc04282c128e21f1c302862902e64c847f94147828e073c0f1c7ad1885073e0b681cf03bf1eb464441cf82a219bc3fb80f70f82096c9908e8e828f))))) (q (q (q (ReplayFast.packedGroup 6 0x43fb8531091655fc4238a2f1c3a1e046d98da1046a418c6e142639bb2373c6e882558fee0e3209fc42b0002138c5ec8bcb0fee14c4abf819503c628bc06189cd08ea09545e3966b29fe040409f85131791090e4098243047f000427190df025d089e64781898002138ca1e812e81b3204c00084e3114608fc43b88b9044e0364235847501864c8449f943d0312571408b842b04ba37bc6fe8dd91bee1c0c2eb86730a4e171459089891b96418c6d5425d869600040ca8dcf024637420cac48b2ce9045e0008ca9193e32841a5812281b3174400084e3264224fca1e801504ae10ac0ca95c501b236f46f78dfd0ae637dc3e085c523f10366ae287c90c2e24fc00a93210ba2000427187f70a62097407280c308ee0d2c0df9381022e369406c91cc84bb04ac09980fd067e096e6d081231b4506566b98d611ad206546b64257800232a464b8c8f193e328c3fb841f2b8a20c40608ca0844f08fc45c80011146095c2359321049618cc2158bd9179e089c5e54257847e22e4438887704964c8412b93692cd653fcad4813f0b02047a12bc42b000200545ec8bcf178e0fcc0cac6750fee1f040a78539032a423a12acbc70b560fca125c0011741091e00084e3025d090e00081e1031108fe409800109c6228c65388cb085608f42e881e11ae2106cae290df08fa375c6fa8ded01ca1714381812b131203f46d4423d80022f5a11ac7fb02f24caa113c48b1c49088e0ee943d0065086e0008bd884331494a6242158c561eec3368432842719b495e41578f62055a105c0770bdd081e336896683fb00045ea41f780022f645eb81f7174107e6000812e83ef08fc1f941ef9bd237bc6f58b011bd907ae33681e58f7618ac50e415387ba272207fc1152e15036606c80ff029e325200dc01b28f100d601a956502a5078e61381df80022f120e8c4bf113d073e5e4840d178d07369d58bbe83871b3c9d341bb9a7a10647e641919b3e06446e641b5841637920d5c1ab2ba637642488dbe835737346f2849d1b8105160a281ab090e12546ec41ab9b3a122c6d541a9978a0d1c5e6415d82ba3782077cba901de2ed20c8c28d000906266478d651ae635bc0b4848b108e10ac533416bad4632920b4cd6f0e0635a20aed43d179905463b08df2828f36ac3b28df6828b367c6e684a11bc904ee3dd95fe80ab01545d8412f977e04a65e681e11741032e5ec87631789002e156800b0195049e0c783fb293e233403581d8812b19d46608d551a86352c2b0969f012902d60938d5480a34e0c2ca859900a2148c34c80b4824f330469781b52c12211c25195e4823732fc69684a30b4e0042012c641004a5a5400c4037806e56a2012c641296a5b34b4a86ad00490416adf80378b1a4da2013c73b10bd002ea75847108c6002c01b8105004e57443548128821b1fdc42082f6804f009c1544107804e58da081d063031e0c6207dcfe9287a3972026c7c90c2e4c84316866f0ba2052400095c5009a03a4017962d090603ec5168a3105f64d1c4bd85eb0a1216742ca80cf0ae2199c0e481d3036e03ac7f18fe50b8a3c3207dc889110e1fdc4238fe881ef00040ee8e4e81e3406ca1e8e7281d319d40008189108e03a40db80ed80da28b2074c84712e63f241828fc480db053433782fb2d4a01b2065c21b057a0abc16d404d8ba21eb449f80fd0f92013430b8b0502d502f6a1e8cb680e3211c0db8675000219bc0a680710392033c99084e500da319463389ad145a3ce2038c66f108e06dc33a8001121e244c48b855107f201c418385c918cd027e337961b137e0fe448b8a210392196c4b34083836e19c44b9849d145a0bec4e0845502060722038c5d705ea02f432e403b9e3e3d1cb4093c0805734dc3dd8d38804700046244007803a001c1568001004600ac01f8fa108ee00ec03881930002545400a8f9b029a0dec7c08f9d083247aa01dc2ad007e11dc000803b00e30fd40ee8e42807700fc00088c31f3a0ab423b885303263e0420c803b00ee00540a6904103ba390c0df8e051f321d841fb81ea807700fc00088c31f3a3e0420c819310ee0ab423b88530c6a59aca7f813d027e077408f80711c865784065402b80460074003802b01060ab4240816d029a19bc316847f00760fd404f94770f620774074409f82da05340c9809e80770ab4240847f086a05b40a68193002a1a6c8f59207291a105420c8ebd01da05b40a6866f0c5a12cc27e83630075020e00e80070056008c156848102da0534337862d08fe23240ee803b01060fd412b80e99c9210cc725408382da0534337862d010603a412b84331c9103a6403887281073edc0978fb4807730fc6228433188500ae00382ad08fe008c00e802b07ea07740c8402b800e0ab4240847f004600740ee8191003a001ca718193127e112ca7f8c45188630d462087b10ce21ff431984190075008e00e8193004600ac0418467118e03a400a801d029607748f58421084a068484880f106f6143cb8c40f18972063c15b94eb09fa59141398e1281d3008cacd8082813f00540784083800e00ac011801d055a11fc0a5819307ea020c00a80e9013e03c634d920701db077412b409f896218fc40294771076027ca3d821904e20fea074c16d0c5a064c00a82ad08fe0fd4464869b026a077474594711d11020e156847f07ea020a06ac8c901a3) (q (ReplayFast.packedGroup 6 0x9845d840fda7322ec2004c0970006002406cc1dd17cd002631f88bd012e218400188a3264209ecb4a85c3001211f42788c6f1892319413c8c66801322f4430827b0b8618fcb4a93210006228c2349657001231bc6248c65019a319a004c8bd2cae0ab42e1863f2d2a4c8433888a3031e31bc62b8c652982319c0db86310ec2149ca23899b14360ad40aa96b317fe1ec43a08205219a28640f187770df6517c91d8545145a01b400440978006378431f87c900062f3202ccbb900ba55da01ac0332732008a001c8a3012e01643d680fd0312016427180d910c2228c01a88cb01fa025c0ad87ad0002358464787bd0c66000c6b1942d14164d1c9f981de8007016427180d910c2228c01a88cb01fa025c0ad848101ca11ec2e8880d2cf2131c3e481330256185c1af800282b71eb4000815b0f5a0624000819708d235741a58747039a1d6cb3c8d6303d316cc0efc93f1ad907363d68001047e24fc0b48d6d05321e620cbc00110c2138c23e8d6501ca17443d68001047e04cc0b48d6903160d546b589551abd056e2158226812f03f402c8035000235bc3d6809681fb016406c886109c600d446580011146065c3d685d108364c8423e847b01ca0e7c0e1813305ae0b3c1af82c32172426438d92ed246e4a1c8a580b106f9038626a80fd04ce056c070934e8387571400c83f520c610fc0c784d326f611f40f886f5047208c42ae94eb0eea0d7c10280db0735065eae288610002138c6f985d108364c8423e8deb01ca17142938267026604ac6d3833f06be03ac3b285431b05016606c80350002073406c886109c600d4465805900c2120423d8001099a06fc0fe93210e4e0fd449794ef04e207a40cb8617031a26342be867d018a043c2c2858305960c7c16f93630386077c84c92a280b3036443084e3006a232c00088a300b207360e681fc80b30984135885908d213340df8ae50e4e24bca778efd03d2185c39c857d0cfa07d43f885850b020f041df805884d707f4123d3210002138c51e8bcb179e2e84215824717921fec242966d093628541f9898b0c6a157c279843b0351091e0008ba1085620341ae843f031e134c10f936904724efc1f98bc52c5a1eec24383c325c508761c483fe841f134c0c783312666083a0cbc0011521044623484e3099a1c9ca778d8f09d501fe1fa82c5025d01763209424809f0f041ff40358c7e1f2445e800117b2138c06c8861009e120423d863f117a0004451884100fe065c148824703264c84b4a827b00320abc2e18761110e28bc5188a350f0225ec2fb898b006a0a7c51e8bc9177e2f1c5e78b350ffa05f45c38067080e149c1f983ef17820cfc2d485db0ada087499d80eb06720a1c0c286eb05261cda01ac5c3055a000427188a30352137c3bb81110f3a1e6c27992b321b2464c13582cf00ba00d492142918002125c2488d62832f0aa403fc0d9009e18fc45e88a300fe503c073c84110c20004148407f89c6218403f404f917a086c45180d9117a18fc430800109c6039c1558469055204bcb4a827b04de0abc2e1946109221d8451881970bee091402742b180020d2c5e142ab9146036445e80e7108218fc430800109c611f415581ab048e5a5413d81af034e4aec15785c302ea0f3c3b08839110e1bec5178a310f0217dc3ce833f09da077c5e496d7043a57c20cbc8410c7e218400084e30352065cb4a827b034e4aec2e183cf10721bec15787611d72221a157c00117a10aae06c88a3117a039c154c63f284a091a0efc001069a2f02073c8410c7e2184000826101ce13c41484197832e12540ef40e784c2210431f88610002039c148cba1041b000427193212d2a09ec5e48bcf17a2170c06641978002138c0d481df174200043108a3513160a445e440e789c6218423e82610c7e4a54402818f2bd6065c26790cd0052100c1ff80e7041a08dc1e083c300b2286428c8534832f000427181451742000427181a9178a1d8c3108a3513165a542798777033a068484690390782065a139c273178d0a96516800128c22f6214cc7bb2cd227da148c41109e50a2e3d88a1884f321040664275878228aa139d3f307e509c62bc85c92d2a4f4413d888d0ca1019ea30849100cd099e07e896881b30364320940f04e203643d6826708d6000445c84750186230c06c88a317b200045ea8641000250945e58bc908260652138c2671172230c43b80d90c820004451827108da030c1398d6f1ae6358420f8001069609d42798491284a358a13ac7f7130e27342d5891d1ada1c7c6b4427381b21eb413388b900022f64133846d0186230c06c800111462f541a584970c821fdc139841f09e6260c4c38551139a2d1448e80010b9619f2138c2671172230c06c8001114609c46b78d731aca35843fb841f2afe28bc4e6891d1ad2437c5df42718f5a00045ec8641114609c4a12826e84e700045e34271800205f45ea8bcb29262f1a137c0011791099e06c87ad0479036600088a301b2099413388c3117238040f08d6f04de11ac6dc81fd01270fd49c08dc70126369a137c0011c023754134841d082236e46e384751b2a2f54ae29063020605446d38777051a06848594269908e122c0008bd52b8a437c0a88df31bd6221c2e280cd146a371c4c5906309e60d1c6d34267800203646ff80010f9e2f5a132cca51186329a11ac42b0c66) (ReplayFast.packedGroup 6 0x7cc9c181fb023e1a6435086a90192071415195710fe208bca0e84cf061e0c84408822700e6003c02a954d219d0796108805b0006079410cc46b18ad084621c8009102601dc02d800303ca21e443888b908ea00141088bb100e231ba108c6410cee069c0d78161079618740c280d702b207be9c183012ae10796020805b000631b2037d5a112a10106020806f127e000c02d80410012204c43088cb114617bc082818b9b82070c0bbd43d1acd04163fd85b3049e1d043a385090a760012037c009102601bc03b893f008101be004804100b6204c43088cb0006228ca1e806f0f5a1f240458617083624cc65b94851c9d022e4308e5d1a4a070c74c87fb1f7101be3dd886108720be45f6822508fa052437d8705034e0e64666404180b6000c5e680091026228c001805b10c2232c037804103ca01dc045953b14b618d4990818b043e31946338c4907ee1d942af843b184d022e0c98861000a11f401b83690e8e3a742658a5f14b6059c117953c8083204c0828041011611a40bb8d2481172184002847d06d20db43a393850b663122020c7bb087208940bb8703008101be00488131146000c02d88611196022c0f280770c6a176c0f7846918ae0844448953b09a613540f18219040a0a2414086f100dd089e14482810ab21bc49b242118006016c004881310c2232c04588a303ca01dca9d82112cd61ec41e682250df61c141448bfe8423296c52f93690c6a176c1e583cf02ce56a49a7822f03c6084413f821997fe14bc8e48c4884230a24140829b0ab208cc9b241ef8c6a2184002847d006e1d1c42c8e9d254a48c41e5963a83cb064c74c82f90ff654f462b84c11891022e40980031146022c08284690f7605dc69282250df61c14b3d8ccc82ef069c0a48bed00f5022e409808b020b01dc1148bb0811700143a387bb10ce28944de961b0292069c5d8405b8012228c27b847108c611bc27d88c1020a0a8449f816d0bae18ac0f2805b159a375c70187ad194e022c0598d7081171fdc33a817703da582437d8703145e37b410c89a880b711bc238846303ca0a8402d8b9d0f5a35640ee80b31d19016e49f816d0cde11bc061846308e21fdc0458193029a07749ff87b1002e02cc73381cd108e1fdc71d805b1d020c1451789cd2642247473e408b88de118c238808b0f5a34ba045c7f70186211c0e687ad19fe016c6a58305011628ba0f2c93f02da204c33687bb03d607946cc8dd92a8228844e6881f0e064c840f741e5927e05b40f587bb0542204c11381e5029a077417c821116ca02ca0f2c7bb0cda18ac6988ced2a82089451286fb0e0626f46a285e90ba615a2082c8c109f611c427b80091146041464688a3001213dc27d88c1020a11c45eb846f0186118c23881e5046218d453a8a7118c207740e68bf11862099e2af822e8463064c3fb846308e205b4337814d03ba4ffc3d8801714ea31845f881cd186208bc1048c070e0a0d24a4791cd18a60f04ae883fb06464a2a104c2090512598437d948f18a5079623881e504522eea0f2c46308e205b43158c61177609840d38bf1079607b437d87050512301a082c46f08c611c40f2823117b211bc23181eb02da00dc5e58bc30e8e4b849528e9d093a12841a483cb17922f14b308bc0806f04141e78036846308c411c816d0c6a4da42e18c63183e211462e8a21280a4c8463c4239902605340d642318fee3a640f8816c845f53ac16c41f1a6d21fdc338863303e21d1c00894e1143628843d88551139a56a416388250eb61bec2c6961e83e34da42e186350c6630546088703280a07744e58a2f15ce2f7460582c703e2305a0f2c1e517421904a1281a7299605240b2949702d9079623181e5177a089e3209425034e05240b2816d17da525c3fd8fc083cb11bc0cb867103ca05b431a93690b862e9c0088a1b14421544a0293e51766424c5da41f18eb60ba20dec671175e2e9c1ea9608832f069c0a48165042a05b2004c1970f9e00240018197119206c64618c6c832f002400188a3032e406c6f088b908d611d480e8fe9000a211c0de81b103ba39c4ae2900f039a437c7b6900720c603d47e441cd908e109a0dec00318d6065e00484f708e213ec6ff8b97172a32243d68d5503ba3a24059d33f00b31744b7640099146002427b846308de13ec46088c900b20a8449f87ad0ba21f24099816d0262038c33680eb025602cc5648e011baa365499f95411ade286c0bb81b90946584a059c66d01c6033c3d681dd029a05f4a75933f096a02cc4dd8b9916be2c3c16e8b2282fb103c7458e29039235d4008412b994a2a846ab8d2d19d24cfc008811b197e286c1b789192c5a5bac68f40598012232446088a302562f5402c82611771016623784631772322c5f78c1b0c82509402c801100623142095c00926422324460846f08c6228c5ea81dd1916317c5f78c1b18ea004450d855112e6517c6288c2f031e57440858c7d0b8a511a04bc689031e031c0de81d926c608bc118810e8013218400180970012232c09587ad0ba234e4990900703ba24fc73880772b8a106c807847d1fd219cc0728845036e04cc16b835f00da3b644ce82b48257002407ec00318d5002631f87c90c7e22f400188a300124c84b4a80fd025631bc5d88c4918ca53046338be7288a1ff44dc817d0a4e0fcc51785d71715056ea938e4e8257))) (q (ReplayFast.packedGroup 6 0x55c3a3908b0796059c1e782032b52163c1244157982a293417f8c0f0e06049c95e816702ad065e00e826111822ef400e8261118e2eec08587f708de118c00e826109ee228c0cb8635174e28e451b8baf063a099c5d44197908219c40b689670c56286c08685510df61c0c9f28bb308ba2ed2085c01d04c2232446388c109ee00244518bb91912322c23180b9021600dc237846314da29ac60d8c5f0e8e07348458511185d042e0b6814d0ce2175c33a846f08c6306c62f8011036e073450d8a25185e15444e28915137a25cc2b881c905ea314406785092ba2165c075810b0b86502463e401d91820024451801d032e073c0038ba103eb10945e341cf9182228c0cb800711922f520cbc01d118e08440cb846f006e118c1c5801d118213dc00488a301aa073c5d08bbf03ea2f62116c1a1218107d65e584a3178606843a390d6839f06f42168419039e07745f941cf83ba2f745f28be317b607345158bde837b2ef40de8ba281ab23245dc80d517a900760cb863500122304451822903260074a1288c9039e08a40c9801d17a9065e0b688c9118e230400488a3032e1a6c00381f5044f0054113805b1bfd089e003866d015218ac3dd8227021a0a5c37d8219143611742a893e5194210946da42279b7a1094654421982d61c0c2128db2815336e465280a91c0107d60b68641284a069c0a48bd503ea20f46dd840d1b9107d66de840d1b95065e237846302da232446388c10012228c990819703ea08465dd81fb824a2f5a0fac1e5299a1eec0f3874710ce28944de961b033a07ce3368bb30e0604345de41e78cda3054381810d19da08e46cc41e59772075e0688bd4838f38046ea84a31add065e99086410cfa5a542e18197010b32240428c8c832f19040d381492d2a19f423784630cda071c3dd81972c360fe451088670dba1d1c78f41c78cda306c3a385c3017221ac50d8c8b038b2fbc8448c7c83371d941fb40bd817a34e20bbc703027704ec10341638946128471a415f8e8e04065f38c6f18da31241f989b90cda04020adc02f21c904061c196b281fb31ac1f98bb1026a30e2046c08d2a923f32044c5db011102360cd815a801b34bc2518cc08013000c004800d011a03f408088b9117a05160a2893f179905166f08c9d1b621a6c1058121802a04d2080c003001a02346f280fd00120404461863f08f61f244518c9d1b62230c6f18841163e17bc31f81291ace0fd46e081212d2a3772090d3690b86210406681e682030234001800d01fa327400488a31bc204045e6943d21be359c6ed83f52b8a37046ee81b507ed040664e8de10c6637946d88dcd02ba211c0808d671b822f3486f90631bb6051470e40fd8006003404680c58f5a2f32046c00d0012000c4518007117222f406287ad011a036e49f8f9f01fa34ea046c8a3000600240068007117222f406287ad08f612040af893f055a0184639869b00ee0054a1e808d2b8a06fc49784cd29d6006477e818d00be036c0e39150811b32dc5708add1c8652f40a58b1f12ba02343fc87f5211e210c35d94950241057e45180030012003400388b9117a03143d6813d927e3e7469c80fd8296017a062c009001a228c00388b908f61204001813d01fa0314636405f98e6017a062c8bd1172228c5d8953d07ea06fc4978727099a31240eb818d0ff63a6403b9369263616c406240fd801200344518007117a03f2062c0c503e904f6004800d1146001c45c800318da000c004800d1146001c45c847b02b2018445e8641034e06bc0a4861d030e061409e815f00ee568c0b18a5b206d057ea4b87fb0045056645e8c6a801b002445188c1118e2324003800d127e05b434d87ad002a0106020805b03d65924654857323d1016e6dd8135194d01066dc8dff194a053c27a400d8012228c46088c9118e001c5ec8041001e001c006805b17ae5ccc5d0863329ee1d6c065876105d22f4202dcd711ac2323c0f587bd0c6605b4a7b86350ec25a546b5400d80b611945d0863317ae5ccc5e1800d2d1d016e3fb8bd7178e2f2c5d08bd30459010600780070c82503c5df8bd9000e1904a079425034e05240d78175008211945eb973317922f0cb07968e8083532c0208e031bb236f46b9823b1b9501065e580411ac2524c6b14041ac1228b44ab9733178e4ca45e4400f800e2f52004c00311460024409805b0082003c6f188b91bca1fdc5e6815d1ace571486f8ddd071a376a08fc26102ed0326afb80c11f9a404c805817900e5030640980e8801f010402d8009001e032440980031146047c45c846b21be3fb407d8fe30fee571448e80c11fc9047e00188a3119603c420d8fea81c708cc09b40c9801e24fc451800f0012016ca1e81b70872204c00180770cde032443b8879117211d486f82a1000a1eb400b811f2b8a057c0a685d100a2056406780e303924cfc4878913090615444e693c72016571480987031e2a3f342e29063250a0a347b84159861605620afcd3d1a66095469a411f836e32dc73a8e6b0cea1fdc423891d00da282a064c009102601dc007804100b6000c45188cb01e20984ae281c31a7640447e587fb02f201cc990900880e719cc8cb400f8082016c001800f043231b2007c43903ca18d42ed804100b60024409800326d208a4636887710f221c445c847514c6219437c9231000a0f2c0af816702b2) (q (ReplayFast.packedGroup 6 0x34cc692802b1a2e34dc42287030ff6084a001c009000600bc018803d117a3784007805d1b61003e001802f006200f445c88bd1bc2003c00488a3023e327420c818a807b003c3e78003006200bc00780091146232c6f085d10f5a327421284191b623704235847502ba359cae290df20c6040c6ee81b51bb606443bb80be806300bc0078009114613dc27d88c1118e232449f816d0f5a01ac231803d054217443e4932100b204cc018813080d71a6c113404d815237fa018c0e50c5a11fc00b806b267e00c420c8dc91b96370c336801c806337fc70081c71b2a371c336874700625aca01ecca9194e2104093402f801e1f3c0468099001e002400188a3005e013420d803c80a3599c992403d807a077404b403d8f92185c499803d287a1064727404d801e0264046802f1172064c004800308f611f402695c503860064028813906be081407082810ade0a6c0c681d90262074c44886790ba60e72028c19313a210547e4404d8132003c046802f117211f423d80090006228c07880fb009a50f4216841905f2383c727807706be0814af886352d26038c144404d800600f2017c0090006228c465800710f211ac23a800521be001c0c985d10f9224fc02886150c2e01dc05995c5005e40740dd8fed2016404c83187771ee20a342e2815b252100be00387c90c2a185c49f8077016657140a690df01d2418c0178777034242341e0804c816703ec0db81dd1ce239d421684190cea211c70780f700da55e451683bf2a56058c9e3408d811a18fc3e4800e811b02640078003114602ccae282611a6a34e404688791172437c0038d3d1a6611ac57387030c5e17142938d25133e09442a285710ba24352046c0030132002400780b31146232c20d82611a7634e423d847d1a4a070c42289d102720d7c102808d05120a0431a96930de204da059c099001e000c45187ad0179026600788a309ee13ec46088c7119224fc00382a10132064c06e80b3002f1a7c35887e7002d037604c88a31182001c2378463001e24fc0b688c9118e13ec27b80090542001c2e887c9026604c4067806b013e534420c81dd1cb1027e0a6866f013e07740be4099801e228c46088c9118e13ec27b80dd127e05b4337800708de118c13082a10f92016413e9321267e03ac5548aa501322a5a06ec8a31182001c237800f09ee13ec231893f02da230415088a3000e232446385d10f921eb402c9321026604c4075810100d7185c30a949f2c5a100c1c3806b01b90406313866f0202355c6ac8d311a8a526438187bb108a4af2080c6270c2619bc2eb8561012a04ac04c87bb197205cc69340958ac2330469780952d3e15e413640998c4e04ac00ec7030219003e00e8003001e2f3200ec003001e02644618c6d117a31bc420801d1146001c1308bb10c7e002406b846918ae06840d1827b26425a542e18c6518ce0334624818f288e266c50d909727821bec14540d798da2104002847d002213c450d8c490aa2241c56181e31e6a319a04cc01d001e002400188a30132001c45c847b18d63a8c1fa96668133007400780090006228c130809901ae31b45d88c6b18ae21e445c8475085a1064637800517fe31240e681e3099e09d4432807100ed035e23584691196406c69d84c513c9031645c8c6c81330074130800f0012000c451886111962ec46358419189213049f88c5707160be403b408d9a72345c3fd867100ee00ac3158967257a289437d8703137a0a241428d330bd20d4431e933d28190076007801d025e000c007801d01890176212840d193a01746e0401d803a228c00388bd001e0024001808d1872109463540979ce21094721408d803a003c4518007117a00240018bb118d61904a128326803b003c0018bcd001e00740c980032a79020e4098098803b003c001801d010621e443888b908d611d401980050c8219dc0d381af284a05841e5861d030a136c04680d703de05ba041c003114631b401988130452069c03b81490f76586c5f683f91442219c03d84690e8e001200ec00f000600744618c6a803b003c0018c6d001e000c4518c6b117a007401992bb0c7e069c1e78839035e06140b094250cee08a452f8a5b020200b43a08747000a0b54990857d042d007600780031146232c019863f0452069ca128149079631bc00e8469006b057c002401d88fa00d4420808300f5003e00488a31182232400e8097000e04240fa800e821309840038ba0812f007446488c7118213ec27b800911460984231846f02162e8404b8dff1c06375c0618acd159e10b420c87f71b0a372434481b3062a059c6d44097914613ec46088c71192007408584f7001209845d0846f08c62f54319842d0832025c3a3815702122f620abc341147a29045e08bc902ce2f12084c19d107a05b401b822c812f53ac60a8ab31562079c17f8d8b0a6605b40c780970c6a07640638109026e0cca093cca50cda259c315810d14361bec0b5855108ba4f94650410b803a231c46084fb09ee0024451810b032e049c0ab4167850608ba0abc46f018610b42318c61180e32345388a75039a30c4104822e824f00240858197083211bc231801d118e230427b88a302ae08e40b6838b006e307c62a8a7d0e8e049c0b3908a82af19c4004810b032e1064216863308de118c00e84fb09ee228c3fb88411e5a05b49b4838b006e) (ReplayFast.packedGroup 6 0x2e46488c71182228c005893f02da0034003869b002e009c3d68dbd024232a2013c62b0d361eb4990801500b619b40f582190219005e3d6804c801b002c49f816d11820a8446488c709ee000c451846308de003400b8e031c0237646cc866d2a821d1c510862b15a201d42e887c9264200443098def1ae6093401585c5022a4d646fb4017801a11bc231800b127e05b446082a11192231c27b80031146009c3d687c92642005c309801105661eb42e8862b00ea1eec016874710ce289451089bd12a234c46a28cc3049a00ac2e2811526d500b667682f91e3d009e5cc87ad0022355c0ee8e8a801b11bc231800b127e05b446082a11192231c27b800311460034013862b005a375c0618acd0fee1eb43e493210022329c30a86171bda35c438181b9291e07b418a8dc9085a36a49df8d84805b002c49f816d1146230446388c908c611bc00680270c562104336810d040e1c0c50d8551058e0c143ad93210079009e49f816d0bae37fc05c8dd51b2a19b4aa08a1b0aa225cca2f8dc71b4e418c6b781c7284e0ae444385711be6003e3ad80d2801b11bc231800b1182232446384f70006228c49f816d0bae0a842e887ad0f924c8400b86150c2e004400780c3004e00340168419085a077472c8e151cce4efc0e68e3a805b189c30980b5012a0dbcb16400d8fee030c3e486270c264c843d6800d03ba399c73e81cd123a38ec4e693910b7d00366978d43001a3892013d4d11aa9003e313866f001e3cb43dd810d02321c0cb2190ae80231f2430b85d12b8a12d413e933f03aa03fc0258112801f210433786750bae103cbab8011143628942a889c5137a15c40078d2d023625cc1b7962d1a3d003e17a9469013d002e460800f1146002c0038bd8801f2304451800b000e009c46488c7001e36ec6ff8425005a329a007c8411182228c0058007004e232446384fb09ee000c990800f08ca00c49f08081006d00c69908641004a5a5433e85c317aa013c5e5400fa64221040078031014e4f8402c803782da0134336862b0f761fdc10c92bc80631d1c99086412d2a19f42e18bd50fee00dc6da8de70f7a18bc381836710cd003e6c48d95001e1094649400b9182002c5ec80311182231c0058c8c8063002c23784631192231c46084fb000601d4451932100620174035816c80634c8432096950cfa170c60f87471916020c4338a25134632044848c788017231c018800b17ad00b632093212d2a19f42e1802c8063228c27d88c1118e2324231846f001600c44208003264201740b6866d00761d1c4358a1b144215444e68bd50fee0b1c18283bd0eb600f69e88de6807730546ca8c930c62079a018c64126425a5433e85c30075003e320867d0b865a540188d94801711bc23180271192231c27d84f70006228c990803d014e006c02e86a712c605b400780c307c632246308a751776073420c814d1862314c1178275031e031c024800b2caa515a007c16d0cde4c8446488c111462104020800f1e5a1fdca6687bb257a1c0c5d9400fa642228c5dc8c1b0022286c5128c75137a003c17a85c90af2519a020c1e51e5a53340f9403da642232446388c111461904b4a867d0b860214320867d0b865a5427d88c109ee0094990846f08c6232445188410ce200f4041804102aa05b450d8a2102ca1544adf83050a12508c6384041908218ac103810d14361c0c2a883051cee58247f7403d983600440e28a1a804f232446388c10006228c013803d000e4c849f0808102da1a6c0204081a64218d4290966b2b7e0204b4a80a12866154c3d382d080b318d4290828f2cd650d4a03403d88de118c01388c9118e230427d84f70006228c990805d02da00f402c8c8d00d637646f78e01108a05da035cc8b04722ef202cd321014e1a9c03a88a300b2030c5eb86750036258c2eb80750cde32243fb8c6118ee29d45dd81b7108e0734381891d029a30c450488df045e27142e1804b0a09016645181eb17aa228c0f58841177205343168c1b18ba286c5128c5f18ea04b40e681a5185e003c0ba84ae801f15444208c7d0b8a0334007809c807b000c27d88c9004e4c8402e816d08c6231c46088a303ca533401e805903f6356202cc1f304722f6201ec8a3118e009c464816d00b200f40fd8ba080bb029c2ed863504a6157c05080652c96501c1e683cb2cd5016601388c707c611bc23180271192230427d88a3007a05b406a81f1037900f60f581e4804f190446488c111464c84b4a8027000e00f2027cbcf0c5e05c43818db52ce635aa01ec6410cfa170c5ec864100772f545e8803782e22f3a018c641182a05c46c8402d9bfe380c6f681711be9009e320867d0b865a5400c84fb11824c8446488c70006228c231846f006205b42ed8a172d8e2bdc0b2803728621ec41e687d500ca0604adf86a7005a14242c785810076030c0568027060100ee0278c15007a00ec6cc404f8e8e58f201ec641182a306c0b887031b22089478b403188de118c320867d0b86230427b96952642232446388a3010a00c43a38c15007a36647a38f1f01060dda01ec1eb183500c63209695006200f418681870292013c3f99497191500f664585b318a900c633681eb2d66286c2a88c7d10821d84561936f0fe63144017c30d030e013a015c8450bae19b43dd8207288251ac512400f831e511a004d4cd1a76)))) (q (q (ReplayFast.packedGroup 6 0x2ec200fc00b10c200a440988cb002e004c00188a300862f9c02380770c6a285c2ec93eb0142007c010806500d2177c9ad404785f201ea022c81310c24c840044029801600a46f087cf005200c60058bcc8053218400b80130016228c014800708f622f4738815907ea014409e402990c2005c0058029008a00c445e841b1ce10116005802908d2218400988a32a7a31ac45e80d718dd00a60228861002e002c23e8029008e012c02640478ce2002c02688bd1ce23fa47e48845036e22f400595c5201e19cc0bc8b7516e6000c008893f0ba203943e493211126135480a8627200e3db42eb814d0b8a149c3b291f7008e0f04a1092e925b615c40a9404d90c200da025c8bd038639c2014c00b10c211f40228671002e004c00188a3004e315c6358a5b14be21140db88bd0c7e31bc33a804b031e4c84b4a802904f6006c6338c270b860124a23945f07e6286c51696b30e8201b2025cc57108a3124990969518ca03d46334049900a063caf592950bb6283c20b40458026002c69c80130f9e010e0058bb08053063c40284cf005243341ff8403008a029c1c482370b9e028a00bc0170396004c4518189002e078402180170002004c3e78ca48087005c0058013000204a200bc00b0086014c00b4043802e004c00588a30445010699093e10101005e009800b002e218446180410059005e00580171bc21f3c5e640178016004c00b88bd0083077469c40178016004c00b8037801600c63e788ca802f072ca9e4013802e1eb400988b900620004320800b11462f64b4a93210cfa2f4401b800c802f1eb400988c303fa00c2009c03100021eb45eb87ad002e002c23d80131026232c751802700264eac01840138f5a00c4009803d917a07f2009c00b1196005c23d80310002000c451801317ae00f401340138c825a540018183037e5c9c14a886f0eee113c031810f0286004cb7a86b4807b190433e85c326425a540008075001a2f1c5ec8bd10a4e210424b8761110e28b45178a3108aa267c4bd85a30c9a0a74a5b87b10f8e0fccad485090a921bec3c6883900ce20145e440318f5a00c445c800b002e228c0038de5118637843209695264219f46ee8ddb006f170c0b84031801631b400b800b0062204c465847b0006228c751864100ea5a54990867d0b8630e45f38c67001a1ef4293862f0e0615344cd935f135628441d4967f289a078c5ff8ad9189100c600b800b179a228c0ac8006802f1eb401b80310c82005c23a82b11172228c0009695264219f42e18bcf17b202dc5e84017806e000400b8bd6806f1eb400b800b018a00da01dd0dd1db500de018800b1146190433e96952642170c0218c6e80631eb40188001002e07f44618bd680631eb40184035801631b2018c017004500b66f188c31bc1009645c88bd2035008e00581b118d5005e3d693211146000c00b802308d2002c430881311960b1475180250062000403a83f32d8e0594adf87b10a122f3c317870305ce1d1c4338a251442268c4e6802c8063000431587bb05ce1d1c4338a21139a20845e44025804611a4005800510c2005c40988cb114600945e687471026002c00180751146020c03b886702ca1764adf8a25144214244d189cd18ca18bc381802d9e06152a012c2c5000a1d1c3dd8867144205044e696650779008e0118025030600040058861002e204c4658641000601d4451821f2d2a4c8433e85c315ee00bc31587bb005a36fc6e88dcf1042149c3819400805f00046f48dc51be218bc381833b017500b6000862b0f760ee451089cd049a20846e140258016009c00b93ab0047002c5e680170106204c320800b11464c8433e85c3004a01dc0b295bf0a123194a118022804b190433e85c32642005c041800b000601d44518023049a3192011ca21278201ea00bc7ad002e002c01188bd043631ba011c1fd18d5005e430800b10fe232ca2287ad002e11a4005886110fe232c32080031146009401181bf2e4e0a54218886f0892113c0018063079e002c1b4886110fe232c99096952aa61ddc0a1861b107209dc01681a9208e09bc6e0402d8016218443f88cb1146000406b4025900a0e841868187070a0f3c11040238c8221fc430969504f6170c0118bcd052209bc15794130ec228c42fb82451785008e43f8861000200d200bc00b10c221fc46586410006005c218818307820f3c01188050ac61004aa78a188047002c430887f1196005c2188003008e0524011921508fa228c43f84d910c21904990969504f6170c01583f30396120c01280011792000433685d70032210433a80750ffa25cc23c853d145a28bc51987b70f864d1c22a899f2d661d0c0168761005e18a429385eb212e4fec4d38a3f1476143437f857502f605fc46c402f83062af412c8d7c805b00640c18d7f15820962012cc490cda0b8424182ad108225cc5168a3105f6270422a897b2d661d0c0068c67179a1d8429381b7039216a422180b120f65a6200bc00b10c221fc46586410006228c00b8805061a061c1e083cf0802286429b827a8047002c430887f119611f432080031146008c00b8431030607fcb6680630c824c8401296952aa60d44087401787e64c84b4a80168057315c0008bca802f005c013cbe700022efa011c805005d005e2eb800d0c52005c0118bc8802f50ec29382af18cd00366328001179d) (q (ReplayFast.packedGroup 6 0x3c00b8c8f003622e465380110016000c45181c31932008420d8c9a80431fec20980012b8a328453f88130936328c31a8a1726d25a4c21d85c302d6262464a400f8036008445c800b001e11ec00280130045003e010800500360004005807f0036001445c8013001611f40fc802b000a0004520802100362034269818f080a10fc008800f0856002c001937b111a015c10e820f03522f14243929e8043003c00d88b90022204c00280010026000c451823d00425ccc5e4932714164d1c02082728043228c0028011003622e4007823d0016004c0fc842b000200940df846917922f0c3a385b300420fca012c8a30016004c002801103f2091c00d40218c6a0224088401b8022204c00280010016228c46588610036009423680c306960084ae290df00520fd49c0842b299600b46fb8def1b96051c1fb402d800214c412d4021800a0044007800b1026232c01088770026000c01693e127520052016c0012cd6067c5e340258042006c00880050002228c01680252b8a437c01490630856098c11a8df71bde0e046d5402d8042006c005801110260014000801311465a0ca6581ab004a571486f8263005208d46f78dbd1b96090448e40298016004440988cb21be008443b80050002005c00988a31952080412b40258022204c00280130036002c46588771146003c430813e8043006c00580111026232c43080050002004c0018075114611ac23a80c30042571486f8117085618cc12e82631bee37bc38185c51312425c6d589a520c6262c0d595d88043002c00888131196218423a80c308d6001400088a3001e2f642158001032a2f2a00dc00b0022204c465887710c2001400080170026228c6b98aad155e323c12187f7085611ac23685310186357c1a5801b0382007e6b08c8f002a076a00dc001191e10ac3fb829109e608fc4c395031ad100460028001002e004c451801b0022218446188b904ca35bc70090df1bd6007c6dc841d04d2024c6ea401f800257146f985270b8a054423584751baa36544238ac701ea28b45188dc7138225ec83185a31b4e196438440118036001400080170016007c45e8d6f083611ec0e180050002004c00f88bd0036005c6b78003000222f46528dc7082257146f98acb159217440089321112613546f58da70b8a1d94974401f806e006e00280010036009400f8020804b00f400240219146002c009800508f6232c010802387ea07e2010c00117ae00045ec863f01cd006e00280010036007e4618bd48037001401e80210016232c009800f0c7e00140008003114607e400d821b003e2f5a00dc63f0092176400d40218016232c00280010026008423481f909e22f5c0008bd900020fcc5e48bc30cda0a943a393c4804300140008bd71146002c0098005119607e4007800100062f64990863f003e000405390cd07e62f2c00081a90c7e2f140658621145a28c422a85f704f656f42e187b10f3a1bec50c401f90820832007c0130496001600b80130016000c03a801f000a32746b38de3005a18cc45c8de5001e571486f8ddd0052376a007c031000b007c009800b1146001400388b9117a009469d8f9f084a036c0624005803e005c009800b114600840118813006a00ec43c88b908d611d4007807921be571400280430206418c0228fed1fca3f8c7b0834102450116ae2877702b6437c022901320163dc42e2828d0ba24a42022c1b72b8a056c33a884701da54c2021c0c103760322007c00b007611d4002846b117221e40118013002e007c01080351026228c73a8e5d039a38d403c81b70bae19bc0a6800f121e26d40e482f5019e14242e8859c801f211c33a8551138a0c1ca988571001e39b201dc013002e007c0108023006a204c0058003114639cc46581c32b8a3f2c80880790ff605e420c863300ea053403981a52012238c04d8a15007500d6005800300ea34ec65b88b92b8a437c69e8d351a6618bc014c7030b8a0f1a011c021003e005c009800b1146009401495c5004600d4461846b08ea437c80e900f1fd200148038847039a17140668f6d20c63f2201ac00b003e00843e7901a804734ec4618d388043004c00580031146008c0108043006a21dc45c846b08ea001402286350df2285c637936918ae156c0e693eb18ca078c38195d1291e3122022c03508d622e443c80210046204c005807718de01c462b4035803e00d2021c01700162f9a011c01f004500a673988c31ce1007e009800b10c200a4409801f028a005c005801f1ace004c64e88610052204c46588a30086070c6e08419020a24fc105404380162f3400fc00b10c200a440988cb002e004c001801f00c211ec02180452b8a0fd426681bf0032014477e933f127e023c0488c730d361c6c76b92f0808b011440988611c86025c0a5893f00bd011620d8cb68087218440980411026218434d801501f9007e00f800b0052204c4518045008e11a40028747008601e2023c045003e002c43080291026232c00b80131146011c0e1893f00ee0be404584191f71011e00f800b0052011440980171146397417c8078808b007c00588610052204c46580170026228c65b81c3083624fc022401f8016007c23480050e8e218401488131196005c00980031146008402180770c6a285c2ec93eb01420194034935b11223a445f340438f7601ba010c00b0026) (ReplayFast.packedGroup 5 0x149c2e2800f002354540b6400f8ce622c400185d70cda2c845e4943f2c4e1d6c03083d708de1d1c5e1400d801218cc5eb8bd1298653045ec87030a4e17143fb876115ce21049f293fb139a267c5198653123a5b944d3400b91620072004c003272e2f3a000c0031ea6002c019800b000203640058033001600040048003272e00346358c670e0617140078a93002600049b68c490ff605e420c884d18ce18c452d801900064e5c2eb866f029a54649ae860f18721ec403a80550a1621f4057874b07c20a1cb5e82a6801f171429386730e0618c40008c6f0fee2b9c45589cd133e001c41296e508d626a4015865304a1002e5e6812f000654545d0800b00064e5c5ea800d17a20fcc45b8703085619cc29385d716422f241ae825517b100260018f53002254f400d8011001e000c9cb8017003e34e469d88b12a2a002200fc01118d6000c007801700224e5c636800d18ce312445887030ce6149c20c906f1641006e008953d001e000c4b5401180063d4c0fe801108f60064000800f00064e5c11e88b32756009c5d08a3d179600345e88703085621142e2898902762f141f98253015d005e189922d065610fa008c1fd0006003c0558001272e08f445993ab004e2e840068bd1179210dc3ad83f6801f000c7a9800f18de003c6368c6b00060044009d515041500464588841042a19b44b38a1b0aa20b1c0da814d1761003e001951503ee07f2005c0030d01001631987f701f21f0412f40038016000c4518017000a0004008801b1172003c01080131ae257146fa801f1b920fd40e1847a803f00045678acd0c661fec00f8d8500fa0d6c24185fd1bd9007e566808f013610ec6f6819b1b51004e0028011004210ac007801b1172204c00080170026002c00180751146008c23d8061003e57141fa84cd037e53bc00c94eb1dfa03cc08e933f010e4da4048871b21321a6c01287bb25e1007e00081df0002204c2f1869b003d008e007801b0046106c00d8023000a000400b80291ac6131c40684691aba1d1c5578aad004200440098003114600b46b685db0c6a285c2ea85d904a6283c25d80a4805b10ac40980010f76219c51089cd103e08fc0b44029804611a40028001002e35743a38011004210ac00788a303d1008e0088021000a003c00d88b90016000c03a88a30046070cae2842b000224fc9908025005236fc6e88dcf02f21fec03940298002211424d813b0ff61c0c6e14025800200bc6f885c51bd1008e00280110042003c00080170026228c6b288450856204c000823f127e05a409d8d6c8043003c00d88b9000a000400b80130016323c010841b08f5008600280010026))) (q (ReplayFast.packedGroup 4 0x1e5de84711156001a005c66f177a000c9cb8bb30c5e002a004c00500020024a6380d10006545431980010012531c002816d0cde0534006886108ce11cc5fa80c3007e077421287c117ca53745f1400d80020014004816d298e4f6c09281dd17ca22c417c4009800a0004001939700120034430846708e211cc06180070d0219fca8a803f0b86185c0b68015191631d40eb8c5f290e314425c81d901d631f46458c5f290e314425c94eb108e06dc0a586730a4e1d842d489ad135e01b44cf8107056a52ac16e80df185d00360048c7d0006545400480050002000c0b6866f191632240eb86810cfe170c30b88a710e6511c0038c5f143611bcaa08c1a8013001400080030c660024233847108e6001c171867f2a2a00fc0b681dd029610943e0866f29520dbc4558bf318c6537c62a84b92c5900260028001000600346408c7f1e4e229461e84630012316a006c0032a2a000c9cb8001001a149c339863302da175c0a686812986170c0038463035a1fdc3818ae7139a267c0cc89a8801b000c63b8c79114a001c2318c5900130be4008400597422f54000800300122184233847108e600e406184250cfe545430a816d002a053c0029607276608aca8e82d310f604d2002cbd117b210943b088ab000900260008003001200345eb8bd10e06) (q (ReplayFast.packedGroup 2 0x581c5fa8baf175603bc4b28bac801700140048001000e531c5d18bbb001601845d59627175a52bc9ed8bae8017000ca8a8009177600042318baf108a11bc5d380050ce2001ca638ba3176a000c9cb8bb30a4e18bc0b687bb2d1622c4381874728164af41eb8ba90fe61d6c0e840078006001c5dd800b0021) (ReplayFast.packedGroup 1 0x18ef1000652ec001833d00063d4c0048bb9001200140008007298e2e8c005846708e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42141 : (runProg 6 (evenMask 217) (s42141,get4 s42141 0) p42141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 54] [40] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h78 h92 h94 h102 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3031 107),Z5750,(R u1 Z3 1)⟩,⟨Z907,Z3842,Z7288,Z907⟩,⟨(R Z1410 u92 92),(R Z4790 u8 8),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2210 43),(R Z5191 u78 78),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨(R Z166 u8 8),Z3220,Z6747,(R Z166 u8 8)⟩,⟨(R Z1036 u92 92),(R Z4052 u78 78),(R Z7578 u92 92),(R Z1036 u92 92)⟩,⟨(R u94 (R Z1571 u78 78) 94),(R Z4888 u8 8),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z5296,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z336,Z3415,Z6900,Z336⟩,⟨Z1164,Z4288,Z7811,Z1164⟩,⟨(R u49 (R u1 Z1697 1) 49),Z4978,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u56 Z2639 56),Z5432,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u107 Z542 107),Z3613,(R Z7108 u92 92),(R u107 Z542 107)⟩,⟨Z1279,Z4616,Z1279,Z1279⟩,⟨(R u102 Z1970 102),(R Z5082 u78 78),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u56 Z2845 56),Z5588,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3075,Z5805,(R u65 Z27 65)⟩,⟨Z954,Z3876,(R Z7424 u92 92),Z954⟩,⟨Z1427,(R Z4813 u8 8),Z1427,Z1427⟩,⟨(R u107 Z2239 107),Z5212,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z189,(R Z3263 u111 111),Z6799,Z189⟩,⟨Z1071,Z4110,(R Z7645 u92 92),Z1071⟩,⟨Z1587,(R Z4914 u78 78),Z1587,Z1587⟩,⟨(R u113 Z2511 113),Z5326,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z391,Z3472,Z6947,Z391⟩,⟨Z1185,Z4400,Z1185,Z1185⟩,⟨(R u102 Z1775 102),Z5000,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2682 49),Z5464,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3656,Z7189,(R u16 Z582 16)⟩,⟨Z1309,(R (R Z4733 u8 8) u78 78),Z1309,Z1309⟩,⟨Z2009,(R Z5106 u78 78),Z2009,Z2009⟩,⟨Z2893,Z5616,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u45 Z3108 45),(R Z6194 u92 92),(R u1 Z44 1)⟩,⟨Z988,(R (R Z3980 u8 8) u78 78),Z7464,Z988⟩,⟨(R Z1489 u30 30),(R Z4835 u8 8),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5236,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨(R u65 Z227 65),(R u112 Z3300 112),Z6825,(R u65 Z227 65)⟩,⟨Z1114,(R Z4162 u78 78),Z7684,Z1114⟩,⟨Z1608,Z4935,Z1608,Z1608⟩,⟨(R u49 Z2529 49),Z5351,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3524,Z6978,(R u65 Z440 65)⟩,⟨(R u56 Z1205 56),Z4474,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1853,Z5026,Z1853,Z1853⟩,⟨Z2734,Z5497,Z2734,Z2734⟩⟩,⟨⟨(R u109 Z663 109),Z3716,Z7215,(R u109 Z663 109)⟩,⟨(R u94 Z1339 94),(R (R Z4752 u8 8) u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R Z2048 u111 111),(R Z5128 u78 78),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2962,Z5662,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3158,Z6450,(R u1 Z100 1)⟩,⟨Z1004,(R Z4014 u8 8),(R Z7523 u92 92),Z1004⟩,⟨Z1518,(R Z4857 u8 8),Z1518,Z1518⟩,⟨(R u109 Z2323 109),Z5261,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z285,Z3337,Z6867,Z285⟩,⟨Z1148,Z4215,(R Z7744 u92 92),Z1148⟩,⟨Z1624,Z4956,Z1624,Z1624⟩,⟨(R u49 Z2579 49),Z5400,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z499,Z3574,Z7042,Z499⟩,⟨Z1241,Z4544,Z1241,Z1241⟩,⟨Z1880,(R Z5060 u78 78),Z1880,Z1880⟩,⟨(R u56 Z2795 56),Z5532,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z783 16),Z3787,Z7247,(R u16 Z783 16)⟩,⟨Z1371,(R Z4771 u8 8),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5154 u78 78),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2990,Z5707,Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u107 Z3041 107),Z5759,(R u1 Z9 1)⟩,⟨Z923,Z3858,Z7399,Z923⟩,⟨Z1415,(R Z4798 u8 8),Z1415,Z1415⟩,⟨(R u43 Z2222 43),Z5195,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z175,Z3236,Z6758,Z175⟩,⟨(R Z1041 u92 92),Z4070,(R Z7593 u92 92),(R Z1041 u92 92)⟩,⟨Z1575,(R Z4901 u8 8),Z1575,Z1575⟩,⟨(R u49 Z2492 49),Z5310,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z344,Z3433,Z6906,Z344⟩,⟨Z1168,Z4331,Z7817,Z1168⟩,⟨Z1731,Z4982,Z1731,Z1731⟩,⟨Z2648,Z5442,Z2648,Z2648⟩⟩,⟨⟨(R u107 Z551 107),Z3617,Z7117,(R u107 Z551 107)⟩,⟨Z1284,Z4668,Z1284,Z1284⟩,⟨(R u102 Z1976 102),(R Z5089 u78 78),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u56 Z2851 56),Z5596,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3079,Z5850,(R u65 Z31 65)⟩,⟨Z959,Z3880,Z7431,Z959⟩,⟨Z1431,(R Z4817 u8 8),Z1431,Z1431⟩,⟨(R u43 Z2244 43),Z5219,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z193,Z3268,Z6804,Z193⟩,⟨Z1093,Z4118,(R Z7650 u92 92),Z1093⟩,⟨Z1591,(R Z4920 u78 78),Z1591,Z1591⟩,⟨(R u113 Z2515 113),Z5330,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3493,Z6954,(R Z400 u80 80)⟩,⟨Z1189,Z4424,Z1189,Z1189⟩,⟨(R u43 Z1792 43),Z5005,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2699 49),Z5471,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3668,Z7194,(R Z613 u80 80)⟩,⟨Z1316,(R Z4737 u8 8),Z1316,Z1316⟩,⟨Z2021,(R Z5113 u78 78),Z2021,Z2021⟩,⟨(R u113 Z2928 113),Z5624,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 Z3124 45),Z6402,(R u65 Z64 65)⟩,⟨Z992,(R Z3984 u8 8),Z7480,Z992⟩,⟨(R u94 Z1493 94),(R Z4839 u8 8),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2297 45),Z5245,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z237 65),(R u112 Z3309 112),(R Z6840 u92 92),(R u65 Z237 65)⟩,⟨(R u94 Z1129 94),(R Z4178 u78 78),(R Z7690 u92 92),(R u94 Z1129 94)⟩,⟨Z1612,Z4939,Z1612,Z1612⟩,⟨(R u113 Z2549 113),Z5361,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3546,Z6989,Z459⟩,⟨(R u56 Z1214 56),Z4490,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1860,Z5039,Z1860,Z1860⟩,⟨(R Z2759 u38 38),Z5508,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R Z696 u30 30),Z3733,Z7225,(R Z696 u30 30)⟩,⟨Z1343,(R (R Z4756 u8 8) u78 78),Z1343,Z1343⟩,⟨(R u112 (R u102 Z2077 102) 112),(R Z5136 u78 78),(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,⟨Z2968,Z5669,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3181 u30 30),(R Z6551 u92 92),(R u65 Z118 65)⟩,⟨Z1008,(R Z4028 u8 8),(R Z7529 u92 92),Z1008⟩,⟨(R u94 Z1550 94),(R Z4862 u8 8),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u109 Z2327 109),Z5267,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3357,Z6872,(R Z294 u78 78)⟩,⟨Z1152,Z4244,(R Z7756 u92 92),Z1152⟩,⟨Z1632,Z4963,Z1632,Z1632⟩,⟨Z2600,Z5416,Z2600,Z2600⟩⟩,⟨⟨(R Z506 u78 78),Z3581,Z7068,(R Z506 u78 78)⟩,⟨(R Z1251 u120 120),Z4556,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1886,(R Z5064 u78 78),Z1886,Z1886⟩,⟨Z2807,Z5544,Z2807,Z2807⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3799,(R Z7255 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1382,(R Z4775 u8 8),Z1382,Z1382⟩,⟨Z2176,(R Z5159 u78 78),Z2176,Z2176⟩,⟨Z2994,Z5714,Z2994,Z2994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3047,Z5772,(R u65 Z19 65)⟩,⟨Z929,Z3862,Z7408,Z929⟩,⟨Z1419,(R Z4802 u8 8),Z1419,Z1419⟩,⟨(R u107 Z2226 107),Z5202,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z180,Z3244,Z6763,Z180⟩,⟨Z1057,Z4081,Z7620,Z1057⟩,⟨Z1579,(R Z4905 u78 78),Z1579,Z1579⟩,⟨(R u49 Z2497 49),Z5314,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z350,Z3452,Z6932,Z350⟩,⟨Z1177,Z4360,Z7836,Z1177⟩,⟨Z1755,Z4989,Z1755,Z1755⟩,⟨Z2669,Z5452,Z2669,Z2669⟩⟩,⟨⟨(R u107 Z558 107),Z3633,(R Z7135 u92 92),(R u107 Z558 107)⟩,⟨Z1293,Z4690,Z1293,Z1293⟩,⟨(R u102 Z1985 102),(R Z5095 u78 78),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u56 Z2857 56),Z5602,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3092,Z5872,(R u1 Z36 1)⟩,⟨Z970,Z3884,Z7442,Z970⟩,⟨Z1435,(R Z4824 u8 8),Z1435,Z1435⟩,⟨(R u43 Z2251 43),Z5223,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u1 Z200 1),(R u56 Z3275 56),Z6812,(R u1 Z200 1)⟩,⟨Z1098,(R Z4130 u78 78),Z7663,Z1098⟩,⟨Z1599,Z4924,Z1599,Z1599⟩,⟨(R u113 Z2519 113),Z5340,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3500,Z6959,(R Z404 u80 80)⟩,⟨Z1193,Z4431,Z1193,Z1193⟩,⟨Z1833,Z5011,Z1833,Z1833⟩,⟨(R u113 Z2713 113),Z5478,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3684,Z7201,(R (R Z617 u80 80) u92 92)⟩,⟨Z1323,(R Z4741 u8 8),Z1323,Z1323⟩,⟨Z2032,(R Z5117 u78 78),Z2032,Z2032⟩,⟨Z2946,Z5642,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 Z3139 109),Z6422,(R u65 Z68 65)⟩,⟨Z996,(R Z3998 u8 8),Z7501,Z996⟩,⟨(R u94 Z1497 94),(R Z4846 u8 8),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2301 45),Z5249,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3320,(R Z6844 u92 92),(R Z268 u8 8)⟩,⟨Z1133,(R Z4186 u78 78),(R Z7696 u92 92),Z1133⟩,⟨Z1616,Z4946,Z1616,Z1616⟩,⟨(R u113 Z2553 113),Z5370,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z478,Z3555,(R Z6999 u92 92),Z478⟩,⟨Z1228,Z4508,Z1228,Z1228⟩,⟨Z1866,Z5045,Z1866,Z1866⟩,⟨(R u102 Z2777 102),Z5515,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z764,Z3741,Z7233,Z764⟩,⟨Z1353,(R (R Z4761 u8 8) u78 78),Z1353,Z1353⟩,⟨(R u112 (R u102 Z2090 102) 112),(R Z5141 u78 78),(R u112 (R u102 Z2090 102) 112),(R u112 (R u102 Z2090 102) 112)⟩,⟨Z2975,Z5678,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u94 Z3188 94),Z6609,(R u65 Z130 65)⟩,⟨Z1019,(R Z4042 u8 8),Z7558,Z1019⟩,⟨(R u94 Z1558 94),(R Z4869 u8 8),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u45 Z2339 45),Z5274,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z321 u8 8),Z3375,Z6886,(R Z321 u8 8)⟩,⟨Z1156,Z4251,(R Z7761 u92 92),Z1156⟩,⟨(R u16 Z1644 16),Z4967,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2605 113),Z5420,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3589,Z7074,(R Z510 u78 78)⟩,⟨Z1255,Z4568,Z1255,Z1255⟩,⟨Z1890,(R Z5071 u78 78),Z1890,Z1890⟩,⟨(R Z2834 u120 120),Z5550,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3816,Z7270,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1386,(R Z4782 u8 8),Z1386,Z1386⟩,⟨Z2180,(R Z5172 u78 78),Z2180,Z2180⟩,⟨Z2998,Z5719,Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3067,Z5778,(R u65 Z23 65)⟩,⟨Z933,Z3868,Z7415,Z933⟩,⟨Z1423,(R Z4807 u8 8),Z1423,Z1423⟩,⟨(R u107 Z2232 107),Z5208,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z184,(R Z3258 u111 111),Z6794,Z184⟩,⟨Z1065,Z4088,Z7635,Z1065⟩,⟨Z1583,(R Z4909 u78 78),Z1583,Z1583⟩,⟨(R u113 Z2507 113),Z5318,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z383,Z3460,(R Z6936 u92 92),Z383⟩,⟨Z1181,Z4378,Z1181,Z1181⟩,⟨(R u102 Z1770 102),Z4993,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2678,Z5458,Z2678,Z2678⟩⟩,⟨⟨Z573,Z3641,Z7167,Z573⟩,⟨Z1304,Z4726,Z1304,Z1304⟩,⟨(R (R u102 Z1993 102) u110 110),(R Z5101 u78 78),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u56 Z2862 56),Z5610,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3102 u92 92),Z6018,(R u1 Z40 1)⟩,⟨Z983,(R Z3976 u8 8),(R Z7449 u92 92),Z983⟩,⟨Z1466,(R Z4828 u8 8),Z1466,Z1466⟩,⟨(R u107 Z2271 107),Z5232,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u1 Z213 1),(R u112 Z3293 112),Z6821,(R u1 Z213 1)⟩,⟨Z1105,(R Z4148 u78 78),Z7679,Z1105⟩,⟨Z1604,Z4928,Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z5345,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3517,Z6971,(R u1 Z420 1)⟩,⟨Z1197,Z4466,Z1197,Z1197⟩,⟨Z1841,Z5018,Z1841,Z1841⟩,⟨(R u113 Z2720 113),Z5491,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3710,Z7210,(R u45 Z634 45)⟩,⟨(R Z1330 u30 30),(R Z4748 u8 8),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2043 u111 111),(R Z5124 u78 78),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2953,Z5653,Z2953,Z2953⟩⟩⟩,⟨⟨⟨Z87,(R u109 Z3147 109),Z6434,Z87⟩,⟨Z1000,(R Z4008 u8 8),Z7508,Z1000⟩,⟨(R u94 Z1501 94),(R Z4850 u8 8),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2310 45),Z5256,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z3325,Z6860,(R (R Z273 u8 8) u38 38)⟩,⟨(R u94 Z1138 94),Z4208,Z7711,(R u94 Z1138 94)⟩,⟨Z1620,Z4952,Z1620,Z1620⟩,⟨(R u113 Z2557 113),Z5379,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z485,Z3566,Z7031,Z485⟩,⟨Z1233,Z4520,Z1233,Z1233⟩,⟨Z1875,Z5056,Z1875,Z1875⟩,⟨(R Z2782 u120 120),Z5522,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z3767,Z7237,(R (R Z775 u80 80) u111 111)⟩,⟨Z1362,(R (R Z4767 u8 8) u78 78),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5147 u78 78),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2985,Z5696,Z2985,Z2985⟩⟩⟩,⟨⟨⟨Z161,(R u94 Z3199 94),Z6719,Z161⟩,⟨Z1027,(R Z4046 u8 8),(R Z7568 u92 92),Z1027⟩,⟨(R u94 Z1567 94),(R Z4875 u8 8),(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨(R u112 Z2478 112),Z5279,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z331,Z3385,(R Z6891 u92 92),Z331⟩,⟨Z1160,Z4262,(R Z7768 u92 92),Z1160⟩,⟨Z1660,Z4972,Z1660,Z1660⟩,⟨(R u113 Z2617 113),Z5428,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3596,(R Z7085 u92 92),(R u43 Z522 43)⟩,⟨Z1267,Z4584,Z1267,Z1267⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5076 u78 78),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R Z2838 u120 120),Z5575,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z898,Z3829,Z7281,Z898⟩,⟨Z1401,(R Z4786 u8 8),Z1401,Z1401⟩,⟨(R Z2203 u110 110),(R Z5180 u78 78),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3007 43),Z5736,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u107 Z3033 107),Z5751,(R u1 Z5 1)⟩,⟨Z908,Z3843,Z7290,Z908⟩,⟨(R Z1411 u92 92),(R Z4793 u8 8),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2211 43),(R Z5192 u78 78),(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨(R Z167 u8 8),Z3232,Z6750,(R Z167 u8 8)⟩,⟨(R Z1037 u92 92),Z4054,(R Z7589 u92 92),(R Z1037 u92 92)⟩,⟨Z1572,(R Z4891 u8 8),Z1572,Z1572⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z5300,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z340,Z3417,Z6902,Z340⟩,⟨Z1165,Z4319,Z7812,Z1165⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4979,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u56 Z2645 56),Z5433,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u107 Z545 107),Z3614,Z7110,(R u107 Z545 107)⟩,⟨Z1280,Z4620,Z1280,Z1280⟩,⟨(R u102 Z1972 102),(R Z5085 u78 78),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u56 Z2846 56),Z5591,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3076,Z5806,(R u65 Z28 65)⟩,⟨Z956,Z3877,Z7426,Z956⟩,⟨Z1428,(R Z4814 u8 8),Z1428,Z1428⟩,⟨(R u107 Z2240 107),Z5213,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z190,Z3264,Z6800,Z190⟩,⟨Z1089,Z4112,(R Z7647 u92 92),Z1089⟩,⟨Z1588,(R Z4915 u78 78),Z1588,Z1588⟩,⟨(R u113 Z2512 113),Z5327,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z392,Z3488,Z6948,Z392⟩,⟨Z1186,Z4410,Z1186,Z1186⟩,⟨Z1781,Z5001,Z1781,Z1781⟩,⟨(R u49 Z2687 49),Z5466,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 Z584 16),Z3658,Z7190,(R u16 Z584 16)⟩,⟨Z1310,(R Z4734 u8 8),Z1310,Z1310⟩,⟨Z2017,(R Z5108 u78 78),Z2017,Z2017⟩,⟨(R u49 Z2902 49),Z5619,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 Z3113 45),Z6298,(R u1 Z45 1)⟩,⟨Z989,(R Z3981 u8 8),Z7465,Z989⟩,⟨(R Z1490 u30 30),(R Z4836 u8 8),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2276 107),Z5237,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u65 Z231 65),(R u112 Z3302 112),Z6827,(R u65 Z231 65)⟩,⟨(R u94 Z1123 94),(R Z4164 u78 78),Z7685,(R u94 Z1123 94)⟩,⟨Z1609,Z4936,Z1609,Z1609⟩,⟨(R u49 Z2530 49),Z5352,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3525,Z6979,(R u65 Z446 65)⟩,⟨Z1206,Z4476,Z1206,Z1206⟩,⟨Z1856,Z5027,Z1856,Z1856⟩,⟨(R u56 Z2736 56),Z5498,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u109 Z664 109),Z3719,(R Z7217 u92 92),(R u109 Z664 109)⟩,⟨(R u94 Z1340 94),(R (R Z4753 u8 8) u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2049,(R Z5129 u78 78),Z2049,Z2049⟩,⟨Z2963,Z5663,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3169,(R Z6454 u92 92),(R u65 Z115 65)⟩,⟨Z1005,(R Z4016 u8 8),(R Z7524 u92 92),Z1005⟩,⟨(R u94 Z1546 94),(R Z4858 u8 8),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u109 Z2324 109),Z5262,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u102 Z286 102),Z3339,Z6869,(R u102 Z286 102)⟩,⟨Z1149,Z4216,(R Z7746 u92 92),Z1149⟩,⟨Z1625,Z4957,Z1625,Z1625⟩,⟨(R u49 Z2588 49),Z5405,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z500,Z3575,(R Z7043 u92 92),Z500⟩,⟨Z1244,Z4548,Z1244,Z1244⟩,⟨Z1882,(R Z5061 u78 78),Z1882,Z1882⟩,⟨(R u56 Z2796 56),Z5535,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z789 16),Z3793,(R Z7249 u92 92),(R u16 Z789 16)⟩,⟨Z1372,(R Z4772 u8 8),Z1372,Z1372⟩,⟨Z2155,(R Z5155 u78 78),Z2155,Z2155⟩,⟨Z2991,Z5708,Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u107 Z3042 107),Z5760,(R u1 Z12 1)⟩,⟨Z924,Z3859,(R Z7401 u92 92),Z924⟩,⟨Z1416,(R Z4799 u8 8),Z1416,Z1416⟩,⟨(R u43 Z2223 43),Z5196,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z176,Z3237,Z6760,Z176⟩,⟨Z1042,Z4074,(R Z7596 u92 92),Z1042⟩,⟨Z1576,(R Z4902 u8 8),Z1576,Z1576⟩,⟨(R u49 Z2493 49),Z5311,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z346,Z3437,Z6909,Z346⟩,⟨Z1173,Z4332,Z7826,Z1173⟩,⟨Z1745,Z4984,Z1745,Z1745⟩,⟨Z2652,Z5443,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z554 107),Z3619,(R Z7118 u92 92),(R u107 Z554 107)⟩,⟨Z1286,Z4672,Z1286,Z1286⟩,⟨(R u102 Z1979 102),(R Z5090 u78 78),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u56 Z2852 56),Z5597,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3080,Z5860,(R u65 Z32 65)⟩,⟨Z960,Z3881,Z7433,Z960⟩,⟨Z1432,(R Z4819 u8 8),Z1432,Z1432⟩,⟨(R u43 Z2245 43),Z5220,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z194,(R u56 Z3269 56),Z6806,Z194⟩,⟨Z1094,Z4120,(R Z7651 u92 92),Z1094⟩,⟨Z1592,Z4921,Z1592,Z1592⟩,⟨(R u113 Z2516 113),Z5337,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3495,Z6955,(R Z401 u80 80)⟩,⟨Z1190,Z4428,Z1190,Z1190⟩,⟨(R u107 Z1815 107),Z5006,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2700 49),Z5472,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3680,Z7198,(R (R Z614 u80 80) u92 92)⟩,⟨Z1317,(R Z4738 u8 8),Z1317,Z1317⟩,⟨Z2026,(R Z5114 u78 78),Z2026,Z2026⟩,⟨(R u113 Z2934 113),Z5635,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 Z3125 45),Z6406,(R u65 Z65 65)⟩,⟨Z993,(R Z3990 u8 8),Z7483,Z993⟩,⟨(R u94 Z1494 94),(R Z4840 u8 8),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2298 45),Z5246,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3312 u120 120),(R Z6841 u92 92),(R u65 Z239 65)⟩,⟨(R u94 Z1130 94),(R Z4180 u78 78),(R Z7692 u92 92),(R u94 Z1130 94)⟩,⟨Z1613,Z4940,Z1613,Z1613⟩,⟨(R u113 Z2550 113),Z5362,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z471,Z3547,(R Z6996 u92 92),Z471⟩,⟨(R u56 Z1216 56),Z4492,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1861,Z5040,Z1861,Z1861⟩,⟨(R u102 Z2768 102),Z5509,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z724,Z3735,Z7227,Z724⟩,⟨(R u94 Z1350 94),(R (R Z4757 u8 8) u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u112 Z2080 112),(R Z5137 u78 78),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2970,Z5670,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3182 u30 30),(R Z6557 u92 92),(R u65 Z126 65)⟩,⟨Z1009,(R Z4038 u8 8),Z7542,Z1009⟩,⟨(R u94 Z1552 94),(R Z4865 u8 8),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z5268,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨Z300,Z3359,Z6873,Z300⟩,⟨Z1153,Z4246,(R Z7757 u92 92),Z1153⟩,⟨(R u16 Z1633 16),Z4964,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2602 113),Z5417,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3582,Z7070,(R Z507 u78 78)⟩,⟨(R Z1252 u120 120),Z4562,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1887,(R Z5066 u78 78),Z1887,Z1887⟩,⟨Z2828,Z5545,Z2828,Z2828⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3800,(R Z7256 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1383,(R Z4777 u8 8),Z1383,Z1383⟩,⟨Z2177,(R Z5162 u78 78),Z2177,Z2177⟩,⟨Z2995,Z5715,Z2995,Z2995⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3052,Z5773,(R u65 Z20 65)⟩,⟨Z930,Z3863,Z7410,Z930⟩,⟨Z1420,(R Z4803 u8 8),Z1420,Z1420⟩,⟨(R u107 Z2228 107),Z5205,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z181,Z3246,Z6787,Z181⟩,⟨Z1062,Z4083,Z7624,Z1062⟩,⟨Z1580,(R Z4906 u78 78),Z1580,Z1580⟩,⟨(R u49 Z2499 49),Z5315,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z351,Z3454,Z6933,Z351⟩,⟨Z1178,Z4366,Z7847,Z1178⟩,⟨(R Z1756 u38 38),Z4990,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2675 u120 120),Z5453,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z565,Z3635,Z7149,Z565⟩,⟨Z1296,Z4692,Z1296,Z1296⟩,⟨(R u102 Z1988 102),(R Z5096 u78 78),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u56 Z2858 56),Z5606,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3099,Z5903,(R u1 Z37 1)⟩,⟨Z971,Z3885,Z7443,Z971⟩,⟨Z1437,(R Z4825 u8 8),Z1437,Z1437⟩,⟨(R u43 Z2252 43),Z5224,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u1 Z201 1),Z3277,Z6815,(R u1 Z201 1)⟩,⟨Z1099,(R Z4132 u78 78),Z7664,Z1099⟩,⟨Z1601,Z4925,Z1601,Z1601⟩,⟨(R u113 Z2521 113),Z5341,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3501,(R Z6961 u92 92),(R Z405 u80 80)⟩,⟨Z1194,Z4444,Z1194,Z1194⟩,⟨Z1837,Z5012,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z5479,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z618,Z3686,Z7203,Z618⟩,⟨Z1327,(R Z4742 u8 8),Z1327,Z1327⟩,⟨Z2035,(R Z5118 u78 78),Z2035,Z2035⟩,⟨Z2949,Z5650,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z3141 109),Z6426,(R u65 Z69 65)⟩,⟨Z997,(R Z4002 u8 8),(R Z7502 u92 92),Z997⟩,⟨(R u94 Z1498 94),(R Z4847 u8 8),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u45 Z2306 45),Z5251,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3321,(R Z6846 u92 92),(R (R Z269 u8 8) u38 38)⟩,⟨Z1134,(R Z4188 u78 78),Z7708,Z1134⟩,⟨Z1617,Z4949,Z1617,Z1617⟩,⟨(R u113 Z2554 113),Z5371,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z480,Z3557,Z7012,Z480⟩,⟨Z1229,Z4512,Z1229,Z1229⟩,⟨Z1867,Z5046,Z1867,Z1867⟩,⟨Z2778,Z5518,Z2778,Z2778⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z3756,Z7234,(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1357 u92 92),(R (R Z4762 u8 8) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u112 Z2093 112),(R Z5142 u78 78),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z2978,Z5679,Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z139,(R u94 Z3193 94),Z6677,Z139⟩,⟨Z1021,(R Z4043 u8 8),Z7561,Z1021⟩,⟨(R u94 Z1560 94),(R Z4870 u8 8),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5275,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z328,Z3376,Z6887,Z328⟩,⟨Z1157,Z4252,(R Z7762 u92 92),Z1157⟩,⟨(R Z1647 u30 30),Z4968,(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u113 Z2613 113),Z5421,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3591,Z7077,(R Z511 u78 78)⟩,⟨Z1257,Z4578,Z1257,Z1257⟩,⟨(R u45 Z1904 45),(R Z5072 u78 78),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2835 u120 120),Z5558,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3823,Z7271,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1397,(R Z4783 u8 8),Z1397,Z1397⟩,⟨Z2197,(R Z5175 u78 78),Z2197,Z2197⟩,⟨Z2999,Z5722,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3070,Z5786,(R u65 Z24 65)⟩,⟨Z934,Z3873,Z7419,Z934⟩,⟨Z1424,(R Z4810 u8 8),Z1424,Z1424⟩,⟨(R u107 Z2233 107),Z5209,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z186,(R Z3260 u111 111),Z6795,Z186⟩,⟨Z1067,Z4096,Z7639,Z1067⟩,⟨Z1584,(R Z4910 u78 78),Z1584,Z1584⟩,⟨(R u113 Z2508 113),Z5321,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z385,Z3464,Z6938,Z385⟩,⟨Z1182,Z4380,Z1182,Z1182⟩,⟨Z1771,Z4995,Z1771,Z1771⟩,⟨(R Z2679 u120 120),Z5461,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),Z3652,Z7171,(R u16 Z576 16)⟩,⟨Z1305,Z4728,Z1305,Z1305⟩,⟨(R (R u102 Z1994 102) u110 110),(R Z5102 u78 78),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u56 Z2864 56),Z5611,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3103 u92 92),Z6050,(R u1 Z41 1)⟩,⟨Z984,(R (R Z3977 u8 8) u78 78),(R Z7450 u92 92),Z984⟩,⟨Z1477,(R Z4829 u8 8),Z1477,Z1477⟩,⟨(R u107 Z2272 107),Z5233,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3294,Z6822,(R u65 Z221 65)⟩,⟨Z1107,(R Z4152 u78 78),Z7680,Z1107⟩,⟨Z1605,Z4930,Z1605,Z1605⟩,⟨(R u49 Z2526 49),Z5346,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3519,(R Z6972 u92 92),(R u1 Z423 1)⟩,⟨Z1199,Z4468,Z1199,Z1199⟩,⟨Z1847,Z5019,Z1847,Z1847⟩,⟨(R u113 Z2725 113),Z5492,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3712,Z7211,(R u109 Z657 109)⟩,⟨(R Z1332 u30 30),(R Z4749 u8 8),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R Z2044 u111 111),(R Z5125 u78 78),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2958,Z5657,Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z88,(R u109 Z3150 109),Z6438,Z88⟩,⟨Z1001,(R Z4010 u8 8),Z7510,Z1001⟩,⟨Z1503,(R Z4852 u8 8),Z1503,Z1503⟩,⟨(R u45 Z2311 45),Z5257,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z276,Z3326,Z6862,Z276⟩,⟨(R u94 Z1139 94),Z4212,Z7720,(R u94 Z1139 94)⟩,⟨Z1621,Z4953,Z1621,Z1621⟩,⟨(R u113 Z2558 113),Z5380,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z488,Z3569,Z7038,Z488⟩,⟨Z1235,Z4528,Z1235,Z1235⟩,⟨Z1876,(R Z5057 u78 78),Z1876,Z1876⟩,⟨Z2787,Z5526,Z2787,Z2787⟩⟩,⟨⟨(R Z776 u111 111),Z3769,(R Z7238 u92 92),(R Z776 u111 111)⟩,⟨Z1363,(R Z4768 u8 8),Z1363,Z1363⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5148 u78 78),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2986,Z5697,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u94 Z3202 94),(R Z6721 u92 92),(R Z162 u8 8)⟩,⟨Z1028,(R Z4047 u8 8),Z7570,Z1028⟩,⟨(R u94 (R Z1568 u78 78) 94),(R Z4883 u8 8),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),Z5282,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨Z332,Z3386,Z6893,Z332⟩,⟨Z1161,Z4263,Z7805,Z1161⟩,⟨(R u94 Z1666 94),Z4973,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨Z2628,Z5429,Z2628,Z2628⟩⟩,⟨⟨(R u43 Z528 43),Z3608,Z7091,(R u43 Z528 43)⟩,⟨Z1275,Z4586,Z1275,Z1275⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5077 u78 78),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u56 Z2841 56),Z5584,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z904,Z3830,Z7285,Z904⟩,⟨(R Z1407 u92 92),(R Z4787 u8 8),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2204 u110 110),(R Z5181 u78 78),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3009 43),Z5740,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u107 Z3035 107),Z5755,(R u1 Z7 1)⟩,⟨Z920,Z3847,Z7291,Z920⟩,⟨Z1412,(R Z4796 u8 8),Z1412,Z1412⟩,⟨(R u43 Z2213 43),Z5193,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z172,Z3234,Z6752,Z172⟩,⟨(R Z1039 u92 92),Z4056,(R Z7591 u92 92),(R Z1039 u92 92)⟩,⟨Z1573,(R Z4892 u8 8),Z1573,Z1573⟩,⟨(R u49 Z2490 49),Z5301,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z341,Z3418,Z6903,Z341⟩,⟨Z1166,Z4329,Z7814,Z1166⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4980,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2646 56),Z5437,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u107 Z547 107),Z3615,Z7114,(R u107 Z547 107)⟩,⟨Z1281,Z4652,Z1281,Z1281⟩,⟨(R u102 Z1973 102),(R Z5086 u78 78),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u56 Z2847 56),Z5592,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3077,Z5816,(R u65 Z29 65)⟩,⟨Z957,Z3878,Z7429,Z957⟩,⟨Z1429,(R Z4815 u8 8),Z1429,Z1429⟩,⟨(R (R u107 Z2241 107) u111 111),Z5215,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z191,Z3265,Z6801,Z191⟩,⟨Z1090,Z4114,(R Z7648 u92 92),Z1090⟩,⟨Z1589,(R Z4918 u78 78),Z1589,Z1589⟩,⟨(R u113 Z2513 113),Z5328,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z395,Z3489,(R Z6949 u92 92),Z395⟩,⟨Z1187,Z4416,Z1187,Z1187⟩,⟨Z1784,Z5002,Z1784,Z1784⟩,⟨(R u49 Z2688 49),Z5467,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z589,Z3660,Z7191,Z589⟩,⟨Z1311,(R Z4735 u8 8),Z1311,Z1311⟩,⟨Z2018,(R Z5109 u78 78),Z2018,Z2018⟩,⟨Z2916,Z5622,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 Z3115 45),Z6350,(R u65 Z62 65)⟩,⟨Z990,(R Z3982 u8 8),Z7466,Z990⟩,⟨(R Z1491 u30 30),(R Z4837 u8 8),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2277 107),Z5241,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3303,Z6828,(R u65 Z232 65)⟩,⟨Z1125,(R Z4166 u78 78),Z7686,Z1125⟩,⟨Z1610,Z4937,Z1610,Z1610⟩,⟨(R u49 Z2531 49),Z5353,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3540,Z6981,(R u65 Z449 65)⟩,⟨(R u56 Z1208 56),Z4480,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1858,Z5028,Z1858,Z1858⟩,⟨(R u56 Z2745 56),Z5506,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z665 u78 78),Z3721,Z7219,(R Z665 u78 78)⟩,⟨Z1341,(R (R Z4754 u8 8) u78 78),Z1341,Z1341⟩,⟨(R u56 Z2055 56),(R Z5132 u78 78),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2964,Z5665,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3179,Z6482,(R u65 Z116 65)⟩,⟨Z1006,(R Z4024 u8 8),(R Z7526 u92 92),Z1006⟩,⟨(R u94 Z1547 94),(R Z4859 u8 8),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u109 Z2325 109),Z5265,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u102 Z289 102),Z3351,Z6870,(R u102 Z289 102)⟩,⟨Z1150,Z4228,(R Z7747 u92 92),Z1150⟩,⟨Z1630,Z4959,Z1630,Z1630⟩,⟨(R u49 Z2590 49),Z5407,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z501,Z3578,Z7048,Z501⟩,⟨Z1248,Z4550,Z1248,Z1248⟩,⟨Z1884,(R Z5062 u78 78),Z1884,Z1884⟩,⟨(R u56 Z2797 56),Z5536,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z3794,(R Z7253 u92 92),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1374,(R Z4773 u8 8),Z1374,Z1374⟩,⟨Z2169,(R Z5156 u78 78),Z2169,Z2169⟩,⟨Z2992,Z5710,Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u107 Z3044 107),Z5768,(R u1 Z14 1)⟩,⟨Z926,Z3860,Z7406,Z926⟩,⟨Z1417,(R Z4800 u8 8),Z1417,Z1417⟩,⟨(R u43 Z2224 43),Z5197,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z178,Z3239,Z6761,Z178⟩,⟨Z1044,Z4076,Z7608,Z1044⟩,⟨Z1577,(R Z4903 u8 8),Z1577,Z1577⟩,⟨(R u49 Z2495 49),Z5312,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z347,Z3439,Z6913,Z347⟩,⟨Z1175,Z4344,Z7834,Z1175⟩,⟨Z1746,Z4985,Z1746,Z1746⟩,⟨Z2662,Z5444,Z2662,Z2662⟩⟩,⟨⟨(R u107 Z556 107),Z3620,Z7124,(R u107 Z556 107)⟩,⟨Z1287,Z4684,Z1287,Z1287⟩,⟨(R u102 Z1981 102),(R Z5092 u78 78),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u56 Z2853 56),Z5598,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3083,Z5861,(R u65 Z34 65)⟩,⟨Z962,Z3882,(R Z7434 u92 92),Z962⟩,⟨Z1433,(R Z4820 u8 8),Z1433,Z1433⟩,⟨(R u43 Z2246 43),Z5221,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3271,Z6810,(R u1 Z195 1)⟩,⟨Z1095,(R Z4122 u78 78),Z7661,Z1095⟩,⟨Z1593,Z4922,Z1593,Z1593⟩,⟨(R u113 Z2517 113),Z5338,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z402,Z3496,Z6956,Z402⟩,⟨Z1191,Z4429,Z1191,Z1191⟩,⟨(R u107 Z1818 107),Z5009,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2708 113),Z5474,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z615 u92 92),Z3682,Z7199,(R Z615 u92 92)⟩,⟨Z1321,(R Z4739 u8 8),Z1321,Z1321⟩,⟨Z2028,(R Z5115 u78 78),Z2028,Z2028⟩,⟨(R u113 Z2937 113),Z5636,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3134 109),(R Z6410 u92 92),(R u65 Z66 65)⟩,⟨Z994,(R Z3992 u8 8),Z7484,Z994⟩,⟨(R u94 Z1495 94),(R Z4842 u8 8),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u45 Z2299 45),Z5247,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z244,Z3317,(R Z6842 u92 92),Z244⟩,⟨Z1131,(R Z4182 u78 78),(R Z7693 u92 92),Z1131⟩,⟨Z1614,Z4942,Z1614,Z1614⟩,⟨(R u113 Z2551 113),Z5363,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z472,Z3548,(R Z6997 u92 92),Z472⟩,⟨(R u56 Z1219 56),Z4502,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1862,Z5041,Z1862,Z1862⟩,⟨Z2769,Z5510,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z732 16),Z3737,(R Z7228 u92 92),(R u16 Z732 16)⟩,⟨(R u94 Z1351 94),(R (R Z4758 u8 8) u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u112 Z2084 112),(R Z5138 u78 78),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2971,Z5671,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3183 u30 30),(R Z6561 u92 92),(R u65 Z127 65)⟩,⟨Z1016,(R Z4040 u8 8),Z7545,Z1016⟩,⟨(R u94 Z1554 94),(R Z4866 u8 8),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u45 Z2335 45),Z5270,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z318,Z3372,Z6875,Z318⟩,⟨Z1154,Z4248,(R Z7759 u92 92),Z1154⟩,⟨(R u16 Z1642 16),Z4965,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2603 113),Z5418,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3585,Z7071,(R Z508 u78 78)⟩,⟨(R Z1253 u120 120),Z4564,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1888,(R Z5067 u78 78),Z1888,Z1888⟩,⟨Z2831,Z5548,Z2831,Z2831⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3810,Z7268,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1384,(R Z4778 u8 8),Z1384,Z1384⟩,⟨Z2178,(R Z5163 u78 78),Z2178,Z2178⟩,⟨Z2996,Z5716,Z2996,Z2996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3063,Z5776,(R u65 Z21 65)⟩,⟨Z931,Z3864,Z7411,Z931⟩,⟨Z1421,(R Z4804 u8 8),Z1421,Z1421⟩,⟨(R u107 Z2229 107),Z5206,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z182,Z3252,Z6790,Z182⟩,⟨Z1063,Z4084,Z7631,Z1063⟩,⟨Z1581,(R Z4907 u78 78),Z1581,Z1581⟩,⟨(R u49 Z2505 49),Z5316,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z380,Z3456,Z6934,Z380⟩,⟨Z1179,Z4368,Z7848,Z1179⟩,⟨(R u102 Z1768 102),Z4991,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R Z2676 u120 120),Z5454,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u16 Z570 16),Z3637,Z7164,(R u16 Z570 16)⟩,⟨Z1301,Z4722,Z1301,Z1301⟩,⟨(R (R u102 Z1990 102) u110 110),(R Z5099 u78 78),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u56 Z2859 56),Z5607,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3100 u92 92),Z5978,(R u1 Z38 1)⟩,⟨Z979,Z3886,(R Z7445 u92 92),Z979⟩,⟨Z1438,(R Z4826 u8 8),Z1438,Z1438⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5225,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨(R u1 Z206 1),(R u56 Z3279 56),Z6818,(R u1 Z206 1)⟩,⟨Z1101,(R Z4142 u78 78),Z7666,Z1101⟩,⟨Z1602,Z4926,Z1602,Z1602⟩,⟨Z2522,Z5342,Z2522,Z2522⟩⟩,⟨⟨Z406,Z3503,Z6963,Z406⟩,⟨Z1195,Z4448,Z1195,Z1195⟩,⟨Z1838,Z5014,Z1838,Z1838⟩,⟨(R u113 Z2718 113),Z5480,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u45 Z622 45),Z3707,(R Z7205 u92 92),(R u45 Z622 45)⟩,⟨(R Z1328 u30 30),(R Z4744 u8 8),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2038,(R Z5120 u78 78),Z2038,Z2038⟩,⟨Z2950,Z5651,Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 Z3143 109),Z6429,(R u65 Z70 65)⟩,⟨Z998,(R Z4004 u8 8),Z7505,Z998⟩,⟨(R u94 Z1499 94),(R Z4848 u8 8),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u45 Z2307 45),Z5252,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3322,Z6857,(R (R Z270 u8 8) u38 38)⟩,⟨(R u94 Z1135 94),Z4202,Z7709,(R u94 Z1135 94)⟩,⟨Z1618,Z4950,Z1618,Z1618⟩,⟨(R u113 Z2555 113),Z5372,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z483,Z3559,Z7013,Z483⟩,⟨Z1230,Z4514,Z1230,Z1230⟩,⟨Z1869,Z5054,Z1869,Z1869⟩,⟨(R u102 Z2779 102),Z5519,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z3763,Z7235,(R (R Z773 u80 80) u111 111)⟩,⟨Z1360,(R (R Z4765 u8 8) u78 78),Z1360,Z1360⟩,⟨Z2102,(R Z5145 u78 78),Z2102,Z2102⟩,⟨Z2982,Z5691,Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z141,Z3195,Z6682,Z141⟩,⟨Z1022,(R Z4044 u8 8),Z7563,Z1022⟩,⟨(R u94 Z1563 94),(R Z4873 u8 8),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5276,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z329,Z3378,Z6889,Z329⟩,⟨Z1158,Z4254,(R Z7763 u92 92),Z1158⟩,⟨(R u94 Z1653 94),Z4969,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u113 Z2614 113),Z5422,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,Z3593,Z7078,Z512⟩,⟨Z1258,Z4580,Z1258,Z1258⟩,⟨(R u45 Z1905 45),(R Z5073 u78 78),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2836 u120 120),Z5566,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3826,Z7278,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1398,(R Z4784 u8 8),Z1398,Z1398⟩,⟨Z2201,(R Z5176 u78 78),Z2201,Z2201⟩,⟨(R u43 Z3002 43),Z5723,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3073,Z5787,(R u65 Z25 65)⟩,⟨Z936,Z3874,Z7422,Z936⟩,⟨Z1425,(R Z4811 u8 8),Z1425,Z1425⟩,⟨(R u107 Z2234 107),Z5210,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z187,(R Z3261 u111 111),(R Z6796 u92 92),Z187⟩,⟨Z1068,Z4098,Z7640,Z1068⟩,⟨Z1585,(R Z4911 u78 78),Z1585,Z1585⟩,⟨(R u113 Z2509 113),Z5324,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z386,Z3465,Z6942,Z386⟩,⟨Z1183,Z4384,Z1183,Z1183⟩,⟨Z1772,Z4996,Z1772,Z1772⟩,⟨(R Z2680 u120 120),Z5462,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u16 Z577 16),Z3653,Z7172,(R u16 Z577 16)⟩,⟨Z1306,Z4730,Z1306,Z1306⟩,⟨(R (R u102 Z1995 102) u110 110),(R Z5104 u78 78),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R u56 Z2865 56),Z5614,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3104 u92 92),Z6118,(R u1 Z42 1)⟩,⟨Z985,(R (R Z3978 u8 8) u78 78),(R Z7451 u92 92),Z985⟩,⟨(R Z1487 u30 30),(R Z4831 u8 8),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5234,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨(R u65 Z225 65),(R u112 Z3296 112),Z6823,(R u65 Z225 65)⟩,⟨Z1108,(R Z4154 u78 78),Z7681,Z1108⟩,⟨Z1606,Z4931,Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z5349,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3521,Z6974,(R u65 Z434 65)⟩,⟨Z1200,Z4470,Z1200,Z1200⟩,⟨Z1849,Z5020,Z1849,Z1849⟩,⟨(R u113 Z2726 113),Z5493,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3713,Z7212,(R u109 Z659 109)⟩,⟨(R Z1333 u30 30),(R Z4750 u8 8),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R Z2046 u111 111),(R Z5126 u78 78),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2959,Z5660,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 Z3151 109),Z6442,(R u1 Z89 1)⟩,⟨Z1002,(R Z4011 u8 8),Z7511,Z1002⟩,⟨Z1504,(R Z4853 u8 8),Z1504,Z1504⟩,⟨(R u45 Z2312 45),Z5258,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u102 Z277 102),Z3328,Z6863,(R u102 Z277 102)⟩,⟨Z1140,Z4213,Z7727,Z1140⟩,⟨Z1622,Z4954,Z1622,Z1622⟩,⟨Z2575,Z5387,Z2575,Z2575⟩⟩,⟨⟨Z489,Z3570,Z7039,Z489⟩,⟨Z1238,Z4532,Z1238,Z1238⟩,⟨Z1877,(R Z5058 u78 78),Z1877,Z1877⟩,⟨(R u56 Z2792 56),Z5529,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u16 Z778 16),Z3773,Z7244,(R u16 Z778 16)⟩,⟨Z1364,(R Z4769 u8 8),Z1364,Z1364⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5150 u78 78),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2988,Z5705,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3205 u110 110),Z6725,(R Z164 u8 8)⟩,⟨Z1031,(R Z4048 u8 8),Z7574,Z1031⟩,⟨(R u94 (R Z1569 u78 78) 94),(R Z4886 u8 8),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z5283,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z334,Z3388,Z6896,Z334⟩,⟨Z1162,Z4266,Z7809,Z1162⟩,⟨(R (R Z1676 u80 80) u92 92),Z4976,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u56 Z2633 56),Z5430,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u43 Z531 43),Z3609,Z7094,(R u43 Z531 43)⟩,⟨Z1276,Z4588,Z1276,Z1276⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5079 u78 78),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u56 Z2842 56),Z5585,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z905,Z3831,Z7286,Z905⟩,⟨(R Z1408 u92 92),(R Z4788 u8 8),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2205,(R Z5182 u78 78),Z2205,Z2205⟩,⟨(R u43 Z3018 43),Z5741,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u107 Z3037 107),Z5758,(R u1 Z8 1)⟩,⟨Z922,Z3854,Z7292,Z922⟩,⟨Z1414,(R Z4797 u8 8),Z1414,Z1414⟩,⟨(R u43 Z2214 43),Z5194,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z173,Z3235,(R Z6754 u92 92),Z173⟩,⟨(R Z1040 u92 92),Z4066,(R Z7592 u92 92),(R Z1040 u92 92)⟩,⟨Z1574,(R Z4893 u8 8),Z1574,Z1574⟩,⟨(R u49 Z2491 49),Z5302,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z343,Z3432,Z6905,Z343⟩,⟨Z1167,Z4330,Z7816,Z1167⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4981,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2647 56),Z5440,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u107 Z548 107),Z3616,Z7116,(R u107 Z548 107)⟩,⟨Z1283,Z4664,Z1283,Z1283⟩,⟨(R u102 Z1975 102),(R Z5088 u78 78),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 Z2848 56),Z5595,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3078,Z5842,(R u65 Z30 65)⟩,⟨Z958,Z3879,Z7430,Z958⟩,⟨Z1430,(R Z4816 u8 8),Z1430,Z1430⟩,⟨Z2242,Z5216,Z2242,Z2242⟩⟩,⟨⟨Z192,(R u56 Z3266 56),Z6803,Z192⟩,⟨Z1091,Z4116,(R Z7649 u92 92),Z1091⟩,⟨Z1590,(R Z4919 u78 78),Z1590,Z1590⟩,⟨(R u113 Z2514 113),Z5329,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z398,Z3491,Z6951,Z398⟩,⟨Z1188,Z4418,Z1188,Z1188⟩,⟨(R u43 Z1789 43),Z5003,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),Z5470,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3665,(R Z7192 u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1315,(R Z4736 u8 8),Z1315,Z1315⟩,⟨Z2020,(R Z5112 u78 78),Z2020,Z2020⟩,⟨(R u113 Z2921 113),Z5623,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 Z3121 45),Z6354,(R u65 Z63 65)⟩,⟨Z991,(R Z3983 u8 8),Z7467,Z991⟩,⟨Z1492,(R Z4838 u8 8),Z1492,Z1492⟩,⟨(R u107 Z2278 107),Z5244,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u65 Z233 65),(R u112 Z3306 112),Z6833,(R u65 Z233 65)⟩,⟨(R u94 Z1126 94),(R Z4168 u78 78),(R Z7689 u92 92),(R u94 Z1126 94)⟩,⟨Z1611,Z4938,Z1611,Z1611⟩,⟨(R u49 Z2532 49),Z5360,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,Z3545,(R Z6982 u92 92),Z455⟩,⟨(R u56 Z1210 56),Z4488,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1859,Z5036,Z1859,Z1859⟩,⟨(R u56 Z2749 56),Z5507,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u16 Z682 16),Z3722,Z7223,(R u16 Z682 16)⟩,⟨Z1342,(R (R Z4755 u8 8) u78 78),Z1342,Z1342⟩,⟨(R u102 Z2076 102),(R Z5135 u78 78),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2965,Z5666,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3180 u30 30),(R Z6549 u92 92),(R u65 Z117 65)⟩,⟨Z1007,(R Z4026 u8 8),(R Z7527 u92 92),Z1007⟩,⟨(R u94 Z1549 94),(R Z4861 u8 8),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u109 Z2326 109),Z5266,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u102 Z292 102),Z3352,Z6871,(R u102 Z292 102)⟩,⟨Z1151,Z4232,(R Z7753 u92 92),Z1151⟩,⟨(R u16 Z1631 16),Z4960,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2591 49),Z5415,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z505,Z3579,Z7052,Z505⟩,⟨(R Z1249 u120 120),Z4552,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1885,(R Z5063 u78 78),Z1885,Z1885⟩,⟨Z2801,Z5539,Z2801,Z2801⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3797,(R Z7254 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1381,(R Z4774 u8 8),Z1381,Z1381⟩,⟨Z2175,(R Z5158 u78 78),Z2175,Z2175⟩,⟨Z2993,Z5711,Z2993,Z2993⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z3045 107),Z5771,(R u1 Z18 1)⟩,⟨Z927,Z3861,Z7407,Z927⟩,⟨Z1418,(R Z4801 u8 8),Z1418,Z1418⟩,⟨(R u43 Z2225 43),Z5198,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z179,Z3241,Z6762,Z179⟩,⟨Z1056,Z4080,Z7611,Z1056⟩,⟨Z1578,(R Z4904 u78 78),Z1578,Z1578⟩,⟨(R u49 Z2496 49),Z5313,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z349,Z3451,Z6914,Z349⟩,⟨Z1176,Z4358,Z7835,Z1176⟩,⟨(R Z1754 u38 38),Z4988,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2663,Z5451,Z2663,Z2663⟩⟩,⟨⟨(R u107 Z557 107),Z3632,(R Z7132 u92 92),(R u107 Z557 107)⟩,⟨Z1292,Z4688,Z1292,Z1292⟩,⟨(R u102 Z1982 102),(R Z5093 u78 78),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u56 Z2855 56),Z5601,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩⟩,⟨⟨⟨Z35,Z3089,Z5862,Z35⟩,⟨Z967,Z3883,Z7440,Z967⟩,⟨Z1434,(R Z4823 u8 8),Z1434,Z1434⟩,⟨(R u43 Z2250 43),Z5222,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u1 Z199 1),(R u56 Z3273 56),Z6811,(R u1 Z199 1)⟩,⟨Z1096,(R Z4124 u78 78),Z7662,Z1096⟩,⟨Z1594,Z4923,Z1594,Z1594⟩,⟨(R u113 Z2518 113),Z5339,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3498,Z6958,(R Z403 u80 80)⟩,⟨Z1192,Z4430,Z1192,Z1192⟩,⟨(R u107 Z1819 107),Z5010,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2712 113),Z5475,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3683,Z7200,(R (R Z616 u80 80) u92 92)⟩,⟨Z1322,(R Z4740 u8 8),Z1322,Z1322⟩,⟨Z2029,(R Z5116 u78 78),Z2029,Z2029⟩,⟨Z2942,Z5640,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3137 109),Z6418,(R u65 Z67 65)⟩,⟨Z995,(R Z3996 u8 8),Z7487,Z995⟩,⟨(R u94 Z1496 94),(R Z4843 u8 8),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u45 Z2300 45),Z5248,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z247,Z3318,(R Z6843 u92 92),Z247⟩,⟨(R u94 Z1132 94),(R Z4184 u78 78),(R Z7695 u92 92),(R u94 Z1132 94)⟩,⟨Z1615,Z4943,Z1615,Z1615⟩,⟨(R u113 Z2552 113),Z5367,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z475,Z3553,(R Z6998 u92 92),Z475⟩,⟨(R Z1222 u8 8),Z4504,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1863,Z5044,Z1863,Z1863⟩,⟨(R u102 Z2770 102),Z5511,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z750,Z3739,Z7230,Z750⟩,⟨(R u94 Z1352 94),(R (R Z4759 u8 8) u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u112 (R u102 Z2086 102) 112),(R Z5139 u78 78),(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,⟨Z2972,Z5677,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3184 u30 30),(R Z6565 u92 92),(R u65 Z128 65)⟩,⟨Z1018,(R Z4041 u8 8),Z7554,Z1018⟩,⟨(R u94 Z1556 94),(R Z4867 u8 8),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u45 Z2336 45),Z5271,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z320,Z3373,Z6884,Z320⟩,⟨Z1155,Z4249,(R Z7760 u92 92),Z1155⟩,⟨Z1643,Z4966,Z1643,Z1643⟩,⟨(R u113 Z2604 113),Z5419,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z509,Z3586,(R Z7072 u92 92),Z509⟩,⟨Z1254,Z4566,Z1254,Z1254⟩,⟨Z1889,(R Z5070 u78 78),Z1889,Z1889⟩,⟨Z2833,Z5549,Z2833,Z2833⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3813,Z7269,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1385,(R Z4781 u8 8),Z1385,Z1385⟩,⟨Z2179,(R Z5164 u78 78),Z2179,Z2179⟩,⟨Z2997,Z5718,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3065,Z5777,(R u65 Z22 65)⟩,⟨Z932,Z3866,(R Z7413 u92 92),Z932⟩,⟨Z1422,(R Z4806 u8 8),Z1422,Z1422⟩,⟨(R u107 Z2230 107),Z5207,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z183,Z3255,Z6793,Z183⟩,⟨Z1064,Z4086,(R Z7633 u92 92),Z1064⟩,⟨Z1582,(R Z4908 u78 78),Z1582,Z1582⟩,⟨(R u113 Z2506 113),Z5317,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z382,Z3458,Z6935,Z382⟩,⟨Z1180,Z4374,Z7850,Z1180⟩,⟨(R u102 Z1769 102),Z4992,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R Z2677 u120 120),Z5457,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 Z571 16),Z3639,Z7165,(R u16 Z571 16)⟩,⟨Z1302,Z4724,Z1302,Z1302⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z5100 u78 78),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u56 Z2861 56),Z5608,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3101 u92 92),Z6006,(R u1 Z39 1)⟩,⟨Z980,(R Z3974 u8 8),(R Z7448 u92 92),Z980⟩,⟨Z1439,(R Z4827 u8 8),Z1439,Z1439⟩,⟨(R u107 Z2270 107),Z5226,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u1 Z207 1),(R u56 Z3282 56),(R Z6819 u92 92),(R u1 Z207 1)⟩,⟨Z1102,(R Z4144 u78 78),Z7675,Z1102⟩,⟨Z1603,Z4927,Z1603,Z1603⟩,⟨(R u49 Z2524 49),Z5343,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3506,Z6967,(R u1 Z414 1)⟩,⟨Z1196,Z4460,Z1196,Z1196⟩,⟨Z1840,Z5015,Z1840,Z1840⟩,⟨(R u113 Z2719 113),Z5488,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 Z628 45),Z3708,Z7207,(R u45 Z628 45)⟩,⟨(R Z1329 u30 30),(R Z4745 u8 8),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2041,(R Z5121 u78 78),Z2041,Z2041⟩,⟨Z2952,Z5652,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 Z3145 109),Z6430,(R u65 Z71 65)⟩,⟨Z999,(R Z4006 u8 8),Z7507,Z999⟩,⟨(R u94 Z1500 94),(R Z4849 u8 8),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u45 Z2309 45),Z5255,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z272 u38 38),Z3324,Z6859,(R Z272 u38 38)⟩,⟨(R u94 Z1136 94),Z4206,Z7710,(R u94 Z1136 94)⟩,⟨Z1619,Z4951,Z1619,Z1619⟩,⟨(R u113 Z2556 113),Z5373,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z484,Z3564,Z7015,Z484⟩,⟨Z1232,Z4516,Z1232,Z1232⟩,⟨Z1870,Z5055,Z1870,Z1870⟩,⟨(R u102 Z2780 102),Z5521,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z3765,Z7236,(R (R Z774 u80 80) u111 111)⟩,⟨Z1361,(R (R Z4766 u8 8) u78 78),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5146 u78 78),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2984,Z5695,Z2984,Z2984⟩⟩⟩,⟨⟨⟨Z156,(R u94 Z3197 94),Z6685,Z156⟩,⟨Z1025,(R Z4045 u8 8),Z7565,Z1025⟩,⟨(R u94 (R Z1566 u78 78) 94),(R Z4874 u8 8),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5278,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z330,Z3382,Z6890,Z330⟩,⟨Z1159,Z4256,(R Z7767 u92 92),Z1159⟩,⟨(R u94 Z1655 94),Z4970,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u113 Z2616 113),Z5425,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3595,Z7081,(R u43 Z519 43)⟩,⟨Z1260,Z4582,Z1260,Z1260⟩,⟨(R Z1913 u38 38),(R Z5075 u78 78),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R Z2837 u120 120),Z5574,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z883,Z3827,Z7280,Z883⟩,⟨Z1400,(R Z4785 u8 8),Z1400,Z1400⟩,⟨(R Z2202 u110 110),(R Z5177 u78 78),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u43 Z3005 43),Z5732,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3074,Z5799,(R u65 Z26 65)⟩,⟨Z941,Z3875,Z7423,Z941⟩,⟨Z1426,(R Z4812 u8 8),Z1426,Z1426⟩,⟨(R u107 Z2238 107),Z5211,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z188,(R Z3262 u111 111),Z6798,Z188⟩,⟨Z1070,Z4100,(R Z7644 u92 92),Z1070⟩,⟨Z1586,(R Z4912 u78 78),Z1586,Z1586⟩,⟨(R u113 Z2510 113),Z5325,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z389,Z3470,Z6943,Z389⟩,⟨Z1184,Z4396,Z1184,Z1184⟩,⟨(R u102 Z1774 102),Z4999,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2681,Z5463,Z2681,Z2681⟩⟩,⟨⟨Z579,Z3654,Z7188,Z579⟩,⟨Z1307,Z4732,Z1307,Z1307⟩,⟨Z1996,(R Z5105 u78 78),Z1996,Z1996⟩,⟨(R u56 Z2866 56),Z5615,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3105,Z6182,(R u1 Z43 1)⟩,⟨Z986,(R (R Z3979 u8 8) u78 78),(R Z7452 u92 92),Z986⟩,⟨(R Z1488 u30 30),(R Z4832 u8 8),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u112 (R u107 Z2274 107) 112),Z5235,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨(R u65 Z226 65),Z3297,Z6824,(R u65 Z226 65)⟩,⟨Z1111,(R Z4156 u78 78),Z7682,Z1111⟩,⟨Z1607,Z4934,Z1607,Z1607⟩,⟨(R u49 Z2528 49),Z5350,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3522,Z6977,(R u65 Z437 65)⟩,⟨Z1201,Z4472,Z1201,Z1201⟩,⟨Z1850,Z5023,Z1850,Z1850⟩,⟨Z2731,Z5496,Z2731,Z2731⟩⟩,⟨⟨(R u109 Z660 109),Z3715,Z7214,(R u109 Z660 109)⟩,⟨(R u94 Z1338 94),(R (R Z4751 u8 8) u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R Z2047 u111 111),(R Z5127 u78 78),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2960,Z5661,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3153,Z6446,(R u1 Z91 1)⟩,⟨Z1003,(R Z4012 u8 8),(R Z7512 u92 92),Z1003⟩,⟨Z1505,(R Z4856 u8 8),Z1505,Z1505⟩,⟨(R u109 Z2322 109),Z5259,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u102 Z283 102),Z3335,Z6866,(R u102 Z283 102)⟩,⟨Z1144,Z4214,Z7731,Z1144⟩,⟨Z1623,Z4955,Z1623,Z1623⟩,⟨(R u49 Z2576 49),Z5389,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z495,Z3572,Z7041,Z495⟩,⟨Z1239,Z4542,Z1239,Z1239⟩,⟨Z1879,(R Z5059 u78 78),Z1879,Z1879⟩,⟨(R u56 Z2793 56),Z5530,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u16 Z780 16),Z3774,Z7246,(R u16 Z780 16)⟩,⟨Z1365,(R Z4770 u8 8),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5151 u78 78),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2989,Z5706,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z165,Z3211,Z6742,Z165⟩,⟨Z1034,(R Z4050 u78 78),Z7577,Z1034⟩,⟨(R u94 (R Z1570 u78 78) 94),(R Z4887 u8 8),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z5292,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z335,Z3412,Z6898,Z335⟩,⟨Z1163,Z4276,Z7810,Z1163⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4977,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u56 Z2634 56),Z5431,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u43 Z532 43),Z3610,Z7107,(R u43 Z532 43)⟩,⟨Z1278,Z4600,Z1278,Z1278⟩,⟨(R u109 Z1931 109),(R Z5081 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2844 56),Z5587,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z906,Z3833,Z7287,Z906⟩,⟨(R Z1409 u92 92),(R Z4789 u8 8),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2206 u110 110),(R Z5190 u78 78),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u107 Z3028 107),Z5742,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42141 ok42141)
