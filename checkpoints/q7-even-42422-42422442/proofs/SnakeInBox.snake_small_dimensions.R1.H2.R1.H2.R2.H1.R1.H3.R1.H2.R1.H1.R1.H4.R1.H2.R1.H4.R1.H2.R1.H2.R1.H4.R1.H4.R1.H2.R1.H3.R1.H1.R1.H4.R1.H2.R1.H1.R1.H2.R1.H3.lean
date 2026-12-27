import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s30592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 9003074054247129382960) (lf 57349)) (node (lf 88859811120682653817520134) (lf 7600815246673852039192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738222026797) (lf 15570985064) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843423) (lf 93468420816916) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605869320014209030) (lf 3391835) (lf 1153055660864077932) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 8265006123018195828766) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 5460866824533992112136) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 134151559610406) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671497359) (lf 107212585271320) (lf 10671497359) (lf 10671497359)) (node (lf 12819161231) (lf 113261241024556) (lf 12819161231) (lf 12819161231)) (node (lf 129756332376260) (lf 8781496930589865377800) (lf 129756332376260) (lf 129756332376260)) (node (lf 17114734831) (lf 8560036937906308562980) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282224791) (lf 6862900443329807499280) (lf 12282224791) (lf 12282224791)) (node (lf 7852154917) (lf 1144019866925105216) (lf 7852154917) (lf 7852154917)) (node (lf 972894631594852500) (lf 8560081960708442816524) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800631) (lf 8707800042780114944038) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597579) (lf 3178789) (lf 8560145037491505184828) (lf 1597579)) (node (lf 57727112241189) (lf 102264782405656) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356244511) (lf 1044957720103157796) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 9002749779680795328532) (lf 843877) (lf 843877))) (node (node (lf 6198790635083801870468) (lf 3342697) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416781) (lf 116558836432926) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503794375) (lf 7010402333927667777544) (lf 15503794375) (lf 15503794375)) (node (lf 128108608430249) (lf 114361021104176) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175837705) (lf 1080971124496269356) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695672337) (lf 113261912113206) (lf 62125695672337) (lf 62125695672337)) (node (lf 8191291231262545068174) (lf 7674485122781442850828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695729) (lf 7674638258362913259556) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302683) (lf 6715389541134645952528) (lf 1302683) (lf 1302683)) (node (lf 105015642841255) (lf 131955220676686) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 8707718963693170966540) (lf 1777815) (lf 1777815)) (node (lf 1144052310303654074) (lf 6936777505910978658346) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 1153049060572987452) (lf 13221568645)) (node (lf 7046766601) (lf 9371954879332323426328) (lf 7046766601) (lf 7046766601)) (node (lf 140200686117047) (lf 950363986791481392) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990851) (lf 7231970434992514236436) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 102265856147496) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614661) (lf 127552476479496) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 127555966140476) (lf 15906726059) (lf 15906726059))) (node (node (lf 792713258540826760) (lf 12886237248) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16174686377) (lf 8855364999165921312826) (lf 16174686377) (lf 16174686377)) (node (lf 15101206735) (lf 97865930522636) (lf 15101206735) (lf 15101206735)) (node (lf 132507057856689) (lf 9002857874867945439268) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12617678988) (lf 7379562399781945344016) (lf 12617678988) (lf 12617678988)) (node (lf 3691323417) (lf 1004399483054063624) (lf 3691323417) (lf 3691323417)) (node (lf 6510288921) (lf 97866064740366) (lf 6510288921) (lf 6510288921)) (node (lf 141304358985919) (lf 8707908131370195288106) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 1153051260133146692) (lf 10134610055)) (node (lf 1044931881915941000) (lf 6863008537417445982238) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 4362592317) (lf 1004417078730031164) (lf 4362592317) (lf 4362592317)) (node (lf 16443613413) (lf 103365099356196) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731940485) (lf 774708755769425936) (lf 9731940485) (lf 9731940485)) (node (lf 11879669927) (lf 116559507521576) (lf 11879669927) (lf 11879669927)) (node (lf 8560262142083443769480) (lf 6936741458422261956616) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726061) (lf 130855843250256) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108257235091) (lf 16107724912) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816619585683) (lf 8855365002464456196160) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178546321) (lf 8707601870102859120652) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577896691) (lf 1153051257985663012) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368227) (lf 9371954874934276915216) (lf 1368227) (lf 1368227)) (node (lf 138001394393267) (lf 140752454778892) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056415) (lf 1153019370671587342) (lf 2056415) (lf 2056415)) (node (lf 141304291655872) (lf 9002866888664269963312) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 7010609522600271380530) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 756688308603781144) (lf 100616656707719) (lf 100616656707719)) (node (lf 68723570860077) (lf 15973638254) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 104463537258516) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499207) (lf 3440993) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416811) (lf 9371810767442782191646) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115941660810297348) (lf 6936606350433440595976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 103365502009386) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 837759151492251678) (lf 13892706443) (lf 13892706443)) (node (lf 855780697633505422) (lf 11543740460) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 129756332327052) (lf 1153025967338799112) (lf 129756332327052) (lf 129756332327052)) (node (lf 17114718439) (lf 6567806592340562624548) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677893641) (lf 8264852992934283558928) (lf 1677893641) (lf 1677893641)) (node (lf 958525) (lf 927851482723237960) (lf 958525) (lf 958525)) (node (lf 974937) (lf 1153018271025725452) (lf 974937) (lf 974937)) (node (lf 17114783927) (lf 1153049059096592422) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1089541) (lf 3326245) (lf 7674728343549600366652) (lf 1089541)) (node (lf 2751782921) (lf 8265006119719660945432) (lf 2751782921) (lf 2751782921)) (node (lf 69823350956063) (lf 1099000915631702052) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 8707628896098669903892) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399558) (lf 3309933) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723149) (lf 131951999451166) (lf 59927477723149) (lf 59927477723149)) (node (lf 15503777927) (lf 6272559592575707807752) (lf 15503777927) (lf 15503777927)) (node (lf 1080992019110461640) (lf 134152230699056) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 82209907429028706310520840) (lf 12215148598) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 62126769446929) (lf 12214829110) (lf 62126769446929) (lf 62126769446929)) (node (lf 1712209) (lf 6272559594774731063308) (lf 1712209) (lf 1712209)) (node (lf 13577312605488242360368) (lf 9002803831672416895012) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671579275) (lf 94567664025616) (lf 10671579275) (lf 10671579275)) (node (lf 135801968418983) (lf 123159530176596) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827015) (lf 8560226075896518934540) (lf 1827015) (lf 1827015)) (node (lf 14020088513050675216444) (lf 7674692304856976687146) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 1153052359107919932) (lf 11074183301)) (node (lf 97318121824393) (lf 1143997876692549656) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819325111) (lf 1044951123838697520) (lf 12819325111) (lf 12819325111)) (node (lf 7315726437) (lf 1153024868632461332) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 8265006128515753967656) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035269) (lf 17180983304) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 17181409340) (lf 16846250155) (lf 16846250155))) (node (node (lf 936845489248256136) (lf 13423370312) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751766697) (lf 1008908579434659898) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178595529) (lf 114358605185036) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314385) (lf 8560172045895129923620) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10551960982613777399822) (lf 105562780467216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362412057) (lf 140751649439752) (lf 4362412057) (lf 4362412057)) (node (lf 14564368537) (lf 129751902421006) (lf 14564368537) (lf 14564368537)) (node (lf 140204578824383) (lf 6936777509209513541680) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13356032135) (lf 3424585) (lf 9003056057440805912656) (lf 13356032135)) (node (lf 10994736873683535806474) (lf 100066161770526) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 106115691421873) (lf 950373883335802942) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547813) (lf 127554355527716) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988677) (lf 10939924496) (lf 11610988677) (lf 11610988677)) (node (lf 12819243175) (lf 139649252048936) (lf 12819243175) (lf 12819243175)) (node (lf 1925323) (lf 7231916385199915925512) (lf 1925323) (lf 1925323)) (node (lf 15906676909) (lf 130857453863016) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408773) (lf 17046986878) (lf 14295408773) (lf 14295408773)) (node (lf 837769598262853778) (lf 8265096213702441074752) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745107) (lf 6936723446222775697420) (lf 1745107) (lf 1745107)) (node (lf 16846315699) (lf 6936768496512700645414) (lf 16846315699) (lf 16846315699))) (node (node (lf 3020234789) (lf 9664692240) (lf 3020234789) (lf 3020234789)) (node (lf 105015911211163) (lf 140752454844436) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 1153024868229808142) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 9002893910262034235440) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 9002857882564526833714) (lf 1335429)) (node (lf 15503646887) (lf 7600833261072361553944) (lf 15503646887) (lf 15503646887)) (node (lf 8389107757) (lf 1004396186398179364) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 130851816718356) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124898317) (lf 109961766567966) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490495621) (lf 1152998479547695112) (lf 13490495621) (lf 13490495621)) (node (lf 13282160193960349040712) (lf 127554758180906) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7600770206283894702214) (lf 837761900606865448) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071961176731336846) (lf 9371783759039157452854) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929465414) (lf 1153049057083326472) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 8707628904894762926116) (lf 1974385) (lf 1974385))) (node (node (lf 84122707067016) (lf 9371657637358869921808) (lf 84122707067016) (lf 84122707067016)) (node (lf 4093943829) (lf 9372026963314640552008) (lf 4093943829) (lf 4093943829)) (node (lf 974919) (lf 7231970430594467725324) (lf 974919) (lf 974919)) (node (lf 8523849851) (lf 6936768498711723900970) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 1153029269363392572) (lf 4630585349)) (node (lf 26940786647049) (lf 7600959361861928157208) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216672799) (lf 1044957720237375526) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876131) (lf 8707655917696434176020) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 3285391) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292621) (lf 139648580960286) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 91268592222216) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110232232) (lf 107764085456946) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 114908697059469) (lf 1144021519950659638) (lf 114908697059469) (lf 114908697059469)) (node (lf 11216124835161333661712) (lf 7822284280641524072506) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62128917192783) (lf 7674512144379207122956) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 9002812838871671652388) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403094669) (lf 100065222246416) (lf 10403094669) (lf 10403094669)) (node (lf 1107986125593821334) (lf 131956428636256) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1630359) (lf 1153049057351761932) (lf 1630359) (lf 1630359)) (node (lf 2089087) (lf 1153024870108856362) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3277119) (lf 8781587032269226901566) (lf 1105927)) (node (lf 128104984289445) (lf 92369580261406) (lf 128104984289445) (lf 128104984289445)) (node (lf 17114325179) (lf 140751649767472) (lf 17114325179) (lf 17114325179)) (node (lf 7315693637) (lf 1153049057888632852) (lf 7315693637) (lf 7315693637))) (node (node (lf 1206988890464952330) (lf 3539325) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 130303739076749) (lf 9371810772940340330536) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 8560027915313891016712) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930661) (lf 134153170223166) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 12483264570) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101206729) (lf 134149814779916) (lf 15101206729) (lf 15101206729)) (node (lf 9445818464107210014928) (lf 8707800041680603316260) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 999903581552459926) (lf 109960827043856) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 33539064487979) (lf 1004396184787566604) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 7674584203072756809742) (lf 761931) (lf 761931)) (node (lf 9445881518900173848766) (lf 7010609521500759752752) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 22541666230281) (lf 3539279) (lf 1153051260938453072) (lf 22541666230281)) (node (lf 11611234443) (lf 7600896314765679738910) (lf 11611234443) (lf 11611234443)) (node (lf 106115624304816) (lf 1071984268823871592) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047274535) (lf 17181212708) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 734173610880778264) (lf 1171471) (lf 1171471)) (node (lf 16040583345) (lf 7379535393577343860780) (lf 16040583345) (lf 16040583345)) (node (lf 14027415693) (lf 9002803816279254106120) (lf 14027415693) (lf 14027415693)) (node (lf 13503584177088541573222) (lf 134156257230956) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3691241495) (lf 6715299469142098378768) (lf 3691241495) (lf 3691241495)) (node (lf 499763) (lf 8855446067257749012544) (lf 499763) (lf 499763)) (node (lf 1744981) (lf 7674611223571009454092) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 7231970444888118886438) (lf 8389566549) (lf 8389566549))) (node (node (lf 774711505958748292) (lf 6862900447727854010392) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7010609527555859234970) (lf 14966669354) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1126021966727823514) (lf 7674728318260832927758) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3178761) (lf 8781587024572645507120) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 9003074055346641010738) (lf 1335431)) (node (lf 1384489) (lf 100065759117336) (lf 1384489) (lf 1384489)) (node (lf 12953559213) (lf 1004400584444756004) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062288) (lf 6493992585651732906004) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 92919001391241) (lf 3178857) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055082509) (lf 113260301500446) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670170696942895236) (lf 6272532570977943535624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960348811304) (lf 97868346441776) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 44531361898509) (lf 819749701120606252) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941055115281) (lf 864791192335286326) (lf 26941055115281) (lf 26941055115281)) (node (lf 100949364644899552838074382) (lf 6272532573176966791180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856913489) (lf 6567833613938326896676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118757524684936) (lf 8264898028930557345808) (lf 118757524684936) (lf 118757524684936)) (node (lf 1499191) (lf 8855392031758801862734) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 8781496932788888633356) (lf 1777875) (lf 1777875)) (node (lf 17114816747) (lf 8707655929791062081578) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 1153035866433257532) (lf 4630814725)) (node (lf 57727112224777) (lf 8265096191712208519192) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691405471) (lf 140752455024682) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892515) (lf 8707664924895688933396) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 8264961092519480180776) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485877828) (lf 103363220307976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 17181327410) (lf 7449960491) (lf 7449960491))) (node (node (lf 97316510998665) (lf 102265521143866) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686289) (lf 864793391358541882) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 90169349013516) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363537) (lf 7674692301558441803812) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10335977612) (lf 8264979093723850162192) (lf 10335977612) (lf 10335977612)) (node (lf 450601) (lf 139654083887216) (lf 450601) (lf 450601)) (node (lf 6510288981) (lf 1153055654421626892) (lf 6510288981) (lf 6510288981)) (node (lf 14093884494345342271550) (lf 7674728333653995716650) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 1153055657777070142) (lf 9597689991)) (node (lf 1044931881915957412) (lf 6862963501421172195358) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 140200551833759) (lf 1099000916571226162) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906709733) (lf 91270471270436) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3441023) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 8265069178910537269288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769540) (lf 6936723444023752441864) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429734148749317144620) (lf 134153572876356) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030800529) (lf 8855337980866691924032) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101206673) (lf 6567779557548658819084) (lf 15101206673) (lf 15101206673)) (node (lf 9445818464106941382832) (lf 8781695104366632828964) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 303139) (lf 927820696397660176) (lf 303139) (lf 303139)) (node (lf 94905178124558541550600218) (lf 950362884863918092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 614427) (lf 7674611224670521081870) (lf 614427) (lf 614427)) (node (lf 141304358772929) (lf 8707709976285125509168) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 79790579942186610048679940) (lf 3490133) (lf 1153051262549065832) (lf 79790579942186610048679940)) (node (lf 12550758539) (lf 837756400431480862) (lf 12550758539) (lf 12550758539)) (node (lf 140750441922736) (lf 140753327874156) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638257863) (lf 103365233573926) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365067) (lf 819744752580083736) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040419495) (lf 105564659515436) (lf 16040419495) (lf 16040419495)) (node (lf 15906513093) (lf 7231970428395444469768) (lf 15906513093) (lf 15906513093)) (node (lf 140203907735783) (lf 17181868148) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282175639) (lf 8264825971336519286800) (lf 12282175639) (lf 12282175639)) (node (lf 4094058533) (lf 1080969472007602240) (lf 4094058533) (lf 4094058533)) (node (lf 119311307415701) (lf 1153014972490792972) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706416615636) (lf 8781496947082539794470) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1026915284114751620) (lf 8855148807692109463576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9224218816401005428890) (lf 14966816828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 794719) (lf 1153051256509267982) (lf 794719) (lf 794719)) (node (lf 3178765) (lf 8781695110963702595632) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3293455) (lf 1153051258790969392) (lf 90117)) (node (lf 12282306727) (lf 8264898033328603856920) (lf 12282306727) (lf 12282306727)) (node (lf 68723839311931) (lf 15571083368) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 96766955749396) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605869320014209028) (lf 3318163) (lf 1153055660998295662) (lf 79791760605869320014209028)) (node (lf 26941055131685) (lf 8855301933377975222302) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663171) (lf 76974940848136) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 17181229094) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124972175) (lf 1144003925751349272) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040583335) (lf 116559775957036) (lf 16040583335) (lf 16040583335)) (node (lf 114362766885004) (lf 9002857859474782650376) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175194319) (lf 8781397866791225835556) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159239) (lf 7084261372214724771856) (lf 12282159239) (lf 12282159239)) (node (lf 7852154901) (lf 8265069196502723313736) (lf 7852154901) (lf 7852154901)) (node (lf 1098997070630109332) (lf 8707655913298387664908) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783987) (lf 1153035864956862502) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1335443) (lf 3195173) (lf 8707718990081450033212) (lf 1335443)) (node (lf 3288670247) (lf 837753101896597528) (lf 3288670247) (lf 3288670247)) (node (lf 69823350956091) (lf 1062965521542905892) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 1153011674492731412) (lf 876645) (lf 876645))) (node (node (lf 7379382255801213173892) (lf 3178861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124849165) (lf 123155906297886) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512007) (lf 7674485120582419595272) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388457) (lf 127555160834096) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44531361882121) (lf 11544059948) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416572945) (lf 116560447045686) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125297806) (lf 1152999579327774732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722499121) (lf 8560081973902582349860) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269907) (lf 6862963493724590800912) (lf 1269907) (lf 1269907)) (node (lf 105015642841239) (lf 1080977168588996686) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 8781505939988143390732) (lf 1728711) (lf 1728711)) (node (lf 68727329366077) (lf 8707664936990316838954) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10000375941) (lf 3178801) (lf 8781713131959281877052) (lf 10000375941)) (node (lf 97318121824421) (lf 131951596797976) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575583) (lf 950367285326413872) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 7674692292762348781588) (lf 1990819) (lf 1990819))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 9371783751342576058408) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 129751499767816) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 129754989428796) (lf 16846282987) (lf 16846282987))) (node (node (lf 936828446616682632) (lf 12885450816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953460881) (lf 113262180548666) (lf 12953460881) (lf 12953460881)) (node (lf 16174948559) (lf 103363488743436) (lf 16174948559) (lf 16174948559)) (node (lf 141303419347153) (lf 1153024869706203172) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302559) (lf 7600923328666862616592) (lf 1302559) (lf 1302559)) (node (lf 532521) (lf 846751502306869256) (lf 532521) (lf 532521)) (node (lf 5973286937) (lf 103363622961166) (lf 5973286937) (lf 5973286937)) (node (lf 141304358953199) (lf 9003074050948594499626) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 1153055658179723332) (lf 11208351879)) (node (lf 1400875) (lf 7084369466302363254814) (lf 1400875) (lf 1400875)) (node (lf 4362592305) (lf 1062965523153518652) (lf 4362592305) (lf 4362592305)) (node (lf 15906676933) (lf 104464611000356) (lf 15906676933) (lf 15906676933))) (node (node (lf 11611021453) (lf 819744752043212816) (lf 11611021453) (lf 11611021453)) (node (lf 12819243179) (lf 123156577386536) (lf 12819243179) (lf 12819243179)) (node (lf 8560262142083443753096) (lf 8707628889501600137224) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177957) (lf 134154378182736) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295408787) (lf 131952335093872) (lf 14295408787) (lf 14295408787)) (node (lf 133603213631667) (lf 113262583201856) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353681) (lf 8781388846397831544844) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846332147) (lf 1153052357497307172) (lf 16846332147) (lf 16846332147))) (node (node (lf 1400995) (lf 131951059927056) (lf 1400995) (lf 1400995)) (node (lf 103916399583387) (lf 1004392886789505044) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826971) (lf 7231970431693979353102) (lf 1826971) (lf 1826971)) (node (lf 1157564758318907584) (lf 1153025970023153712) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 7231970451485188653106) (lf 1106053)) (node (lf 127005875314855) (lf 9371702677753190219800) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362575917) (lf 2097363) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 107762072190996) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 3473761) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124898341) (lf 7600959365160463040542) (lf 33538124898341) (lf 33538124898341)) (node (lf 11953940565910645915652) (lf 7010393326728413020168) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243913) (lf 104465013653546) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10671480967) (lf 10940039198) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176731369638) (lf 139649520484396) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1695823) (lf 8707800026287440527368) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 6936741473815424745508) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330573011789929414664) (lf 8855148803294062952464) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 303125) (lf 116561655005256) (lf 303125) (lf 303125)) (node (lf 729111) (lf 8707664920497642422284) (lf 729111) (lf 729111)) (node (lf 16577781943) (lf 1153051258119880742) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3162407) (lf 8560172059089269456956) (lf 872488965)) (node (lf 7046766631) (lf 105563317338136) (lf 7046766631) (lf 7046766631)) (node (lf 34638576148511) (lf 140751649669156) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925349) (lf 9002776801278559600660) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399556) (lf 3342701) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90673421238059478307602444) (lf 1080950780309930014) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486430125394151096454) (lf 6936642379230459625480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461608) (lf 17181311024) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10035389090457605750792) (lf 13087719478) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11215908654132547092496) (lf 139650191573046) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412361) (lf 6493920523659648335884) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312604388730732592) (lf 1153018272636338212) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550660251) (lf 6863008529720864587792) (lf 12550660251) (lf 12550660251)) (node (lf 855784546461073558) (lf 131955623329876) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023647) (lf 8707800028486463782924) (lf 2023647) (lf 2023647)) (node (lf 14020088513050138345532) (lf 8560136020396645777450) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 1153055657642852412) (lf 13221666949)) (node (lf 128104984289447) (lf 6862945487022662680606) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015911309471) (lf 1044957720908464176) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852597349) (lf 1153025968144105492) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740152582155) (lf 3441021) (lf 24740152582155) (lf 24740152582155)) (node (lf 130304007577741) (lf 8855301938875533361192) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 6272631650169745866760) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 114361960628286) (lf 15772246187) (lf 15772246187))) (node (node (lf 936845489248239752) (lf 13826023502) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318390276241) (lf 131953878499386) (lf 97318390276241) (lf 97318390276241)) (node (lf 132506252353743) (lf 127552744914956) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419314353) (lf 8781532974780047196196) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10551960982613777367054) (lf 864770301614358544) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1531963) (lf 140752454746120) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 130851414065166) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099734106334) (lf 8707664940288851722288) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 1153049061915164752) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 819742001921966110) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 141300197744829) (lf 1062965523690389572) (lf 141300197744829) (lf 141300197744829)) (node (lf 15369543845) (lf 129753378816036) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155205) (lf 13087408144) (lf 1155205) (lf 1155205)) (node (lf 11879637135) (lf 6863008545114027376684) (lf 11879637135) (lf 11879637135)) (node (lf 1663115) (lf 7674638242969750470664) (lf 1663115) (lf 1663115)) (node (lf 1080994218402152620) (lf 134155988795496) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 954846693886673028) (lf 17047249022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1089973376620322978) (lf 8855392024062220468288) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728707) (lf 6494019602851450667020) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 7674638259462424887334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274378863047984037892) (lf 139647641436176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138001528610987) (lf 14161313828) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 7674701296663068655630) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 1153029268558086192) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1153024870645727282) (lf 1597573)) (node (lf 15503515783) (lf 8855211858086892765208) (lf 15503515783) (lf 15503515783)) (node (lf 106115557187757) (lf 950356289404665892) (lf 106115557187757) (lf 106115557187757)) (node (lf 1585320401457315920) (lf 134150351650836) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110510650499205) (lf 3162467) (lf 110510650499205) (lf 110510650499205)) (node (lf 59927477723179) (lf 7822347315643144585246) (lf 59927477723179) (lf 59927477723179)) (node (lf 117111478853765) (lf 5460875831733246869512) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960349040680) (lf 129753781469226) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1187857) (lf 864783498371137576) (lf 1187857) (lf 1187857)) (node (lf 1071961176328683662) (lf 7600923349557583544374) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100948774286038799349235726) (lf 1153051256106614792) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946281) (lf 8781415881189735350308) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972861642219094152) (lf 7084306408210998558736) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7852236837) (lf 13422788680) (lf 7852236837) (lf 7852236837)) (node (lf 581655) (lf 7674692288364302270476) (lf 581655) (lf 581655)) (node (lf 8389615675) (lf 7231916403891613597738) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 8560226102284798001212) (lf 2483134469)) (node (lf 57727649128485) (lf 109961363914776) (lf 57727649128485) (lf 57727649128485)) (node (lf 11732696719620923932726) (lf 140752454991910) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1925351) (lf 9002803822876323872788) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 3342703) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577771) (lf 1144001175227432990) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166948361) (lf 93467615510536) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992018976014504) (lf 114361155321906) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 97316511015049) (lf 954870335869190202) (lf 97316511015049) (lf 97316511015049)) (node (lf 11216124835161333628944) (lf 8265006138411358617658) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53331750412305) (lf 8707529812508821061644) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107185) (lf 1153019372147982372) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12684845205) (lf 819734305340571664) (lf 12684845205) (lf 12684845205)) (node (lf 1107989974220062870) (lf 15033401440) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023575) (lf 8781713105571002810380) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902529118) (lf 8560145027595900534826) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1153035866567475262) (lf 1006706695)) (node (lf 128104447385737) (lf 756691607138664478) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200551866527) (lf 140752455073840) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693605) (lf 9003074038853966594068) (lf 7315693605) (lf 7315693605))) (node (node (lf 1206988890263601156) (lf 3359103) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812884109) (lf 8265042157312772997160) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311039013001) (lf 8707601867903835865096) (lf 119311039013001) (lf 119311039013001)) (node (lf 68727060930605) (lf 17181425726) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 116561319788628) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 139650460008506) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948553) (lf 17181016076) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014896) (lf 8781587017975575740452) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 999903581552459918) (lf 900799098633388048) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 34638576115755) (lf 950356287794053132) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 1153011674090078222) (lf 1007709) (lf 1007709)) (node (lf 9408965512754617893054) (lf 7231970450385677025328) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 40133852274697) (lf 3375445) (lf 1153052360450097232) (lf 40133852274697)) (node (lf 15772000427) (lf 8264979101420431556638) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620231151792) (lf 140753059340392) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927719) (lf 93469628776486) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789811215) (lf 756694357796782104) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040468623) (lf 7600896322462261133356) (lf 16040468623) (lf 16040468623)) (node (lf 15906463941) (lf 1153018270757289992) (lf 15906463941) (lf 15906463941)) (node (lf 13503521126143666995278) (lf 17181802604) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10268893331) (lf 6862873421732043227152) (lf 10268893331) (lf 10268893331)) (node (lf 417829) (lf 123158187999296) (lf 417829) (lf 417829)) (node (lf 64327135043605) (lf 8560054939110678544396) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615636) (lf 7674692302657953431590) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1026915284316102818) (lf 7084261376612771282968) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 9224227824150620029098) (lf 14161412144) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321749) (lf 8707800029585975410702) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 9002947953457562779696) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 1153051258925187122) (lf 1597575)) (node (lf 26940786663461) (lf 819738703387082776) (lf 26940786663461) (lf 26940786663461)) (node (lf 105565801365676) (lf 950362886474530852) (lf 105565801365676) (lf 105565801365676)) (node (lf 140752589668568) (lf 6567779561946705330196) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 110511187435657) (lf 3211625) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416805) (lf 927828392979054622) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 6493893499862860808200) (lf 1630279) (lf 1630279)) (node (lf 13282160193960214593576) (lf 103365904662576) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 26939175854089) (lf 837764099630121004) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695672361) (lf 9371810780636921724982) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858300559) (lf 6493893502061884063756) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913457) (lf 6936768495413189017636) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118757524668552) (lf 8855193839290336739344) (lf 118757524668552) (lf 118757524668552)) (node (lf 3691405351) (lf 116562057658446) (lf 3691405351) (lf 3691405351)) (node (lf 1827033) (lf 1153024868095590412) (lf 1827033) (lf 1827033)) (node (lf 17114816699) (lf 8781442906086034505770) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9463472261) (lf 3260715) (lf 8707908141265799938108) (lf 9463472261)) (node (lf 3288670217) (lf 116558433779736) (lf 3288670217) (lf 3288670217)) (node (lf 140200686117051) (lf 1004400585250062384) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990891) (lf 9002812830075578630164) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 100066832859176) (lf 103915460059277) (lf 103915460059277)) (node (lf 99135754491495030974873608) (lf 104462731952136) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040960235) (lf 104466221613116) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697043081) (lf 107214866972730) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686381) (lf 9371810782835944980538) (lf 16174686381) (lf 16174686381)) (node (lf 62127843385361) (lf 91268860657676) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363505) (lf 8560136017098110894116) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12617728148) (lf 8855274904083629555728) (lf 12617728148) (lf 12617728148)) (node (lf 450585) (lf 17046683772) (lf 450585) (lf 450585)) (node (lf 5973385289) (lf 90169483231246) (lf 5973385289) (lf 5973385289)) (node (lf 115457101795695841518534718) (lf 1153029268155433002) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 8707800059272789360708) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 7600833264370896437278) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 17114325151) (lf 140751649783858) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 93469494558756) (lf 16443580645) (lf 16443580645))) (node (node (lf 11610988683) (lf 3473791) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488486540) (lf 8855364989270316662824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7969930299079227113608) (lf 8707610875103090622472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788191944845590572) (lf 17181474884) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1220629) (lf 123156242071648) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 109964048269376) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174948497) (lf 6936714439023520940044) (lf 16174948497) (lf 16174948497)) (node (lf 9445818463007429755056) (lf 1153049058962374692) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 319523) (lf 116557896908816) (lf 319523) (lf 319523)) (node (lf 105016045559987) (lf 1004406080392364044) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007643) (lf 6936768483318561112078) (lf 1007643) (lf 1007643)) (node (lf 141303419248833) (lf 8781496952580097933360) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 1153052362060709992) (lf 79791760533807327459983364)) (node (lf 15772115115) (lf 9371783745845017919518) (lf 15772115115) (lf 15772115115)) (node (lf 140750441906352) (lf 140753462091886) (lf 140750441906352) (lf 140750441906352)) (node (lf 15638257831) (lf 114360350015526) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 10939990040) (lf 9731956875) (lf 9731956875)) (node (lf 12819193999) (lf 8855337969871575646252) (lf 12819193999) (lf 12819193999)) (node (lf 14027366541) (lf 7674692286165279014920) (lf 14027366541) (lf 14027366541)) (node (lf 132507192058063) (lf 6494001601647080685604) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546515) (lf 83572547584016) (lf 10671546515) (lf 10671546515)) (node (lf 4094058517) (lf 9372026958916594040896) (lf 4094058517) (lf 4094058517)) (node (lf 134704738771093) (lf 6567833600744187363340) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706416615636) (lf 1153024869840420902) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10846928731713944436742) (lf 86871619387416) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 9224227823600260169882) (lf 14161576004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 1153055654555844622) (lf 778319) (lf 778319)) (node (lf 3195149) (lf 9003056039848619868208) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3326223) (lf 1153052358302613552) (lf 90119)) (node (lf 11342766215) (lf 8855193843688383250456) (lf 11342766215) (lf 11342766215)) (node (lf 4094124077) (lf 15839420524) (lf 4094124077) (lf 4094124077)) (node (lf 2089183) (lf 97866467393556) (lf 2089183) (lf 2089183))) (node (node (lf 84122371432583) (lf 3375457) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538393350187) (lf 105563719991326) (lf 33538393350187) (lf 33538393350187)) (node (lf 1613893) (lf 6272523563778688778248) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 96768432144426) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892722831) (lf 819744752982736926) (lf 13892722831) (lf 13892722831)) (node (lf 16040386703) (lf 123156845821996) (lf 16040386703) (lf 16040386703)) (node (lf 129756332376204) (lf 1153024867827154952) (lf 129756332376204) (lf 129756332376204)) (node (lf 17114718443) (lf 1153012775078117412) (lf 17114718443) (lf 17114718443))) (node (node (lf 6715326495144419672198) (lf 7379409277394614468624) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499749) (lf 8855365006862502707272) (lf 499749) (lf 499749)) (node (lf 1098995421161226388) (lf 8781442889593360089100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880247) (lf 8707908129171172032550) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3227941) (lf 9002866895261339729980) (lf 1597587)) (node (lf 26940786663433) (lf 7600923333064909127704) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356211743) (lf 1062972118612672548) (lf 35738356211743) (lf 35738356211743)) (node (lf 876647) (lf 6494019607249497178132) (lf 876647) (lf 876647))) (node (node (lf 7379454313395251101828) (lf 3195245) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477723173) (lf 1008893186271871006) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503843527) (lf 1152999579059339272) (lf 15503843527) (lf 15503843527)) (node (lf 128108474212521) (lf 129754184122416) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44533509398541) (lf 13087637548) (lf 44533509398541) (lf 44533509398541)) (node (lf 62126769446953) (lf 123157516910646) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125265038) (lf 81373255860236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129454063665) (lf 8707655926492527198244) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269899) (lf 7600833256674315042832) (lf 1269899) (lf 1269899)) (node (lf 135802505322675) (lf 9372026966613175435342) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023635) (lf 1153025967607234572) (lf 2023635) (lf 2023635)) (node (lf 14020088513050675347548) (lf 1153019372550635562) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 9003074060844199149628) (lf 11074117765)) (node (lf 92919941079177) (lf 10201563160) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114341567) (lf 950373882396278832) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 8560136008302017871892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577765) (lf 7379562412976084877352) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 130851011411976) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 130854501072956) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638247921714299016) (lf 13087801408) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16174817457) (lf 116560715481146) (lf 16174817457) (lf 16174817457)) (node (lf 14027448465) (lf 104463000387596) (lf 14027448465) (lf 14027448465)) (node (lf 141303419347121) (lf 1153025969217847332) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10551960965571011592206) (lf 8265006115321614434320) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 532505) (lf 1044957718224109576) (lf 532505) (lf 532505)) (node (lf 15101272277) (lf 104463134605326) (lf 15101272277) (lf 15101272277)) (node (lf 141304358887615) (lf 1153051258388316202) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 8707908152260916215888) (lf 13355835527)) (node (lf 10994520700901422022666) (lf 7600878300367170224158) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 4362575921) (lf 140751649865788) (lf 4362575921) (lf 4362575921)) (node (lf 15906676901) (lf 107763145932836) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187981) (lf 878307490117713936) (lf 1187981) (lf 1187981)) (node (lf 11879669903) (lf 131952670539816) (lf 11879669903) (lf 11879669903)) (node (lf 1663051) (lf 1153014972222357512) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 17181573200) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268876933) (lf 1335420) (lf 10268876933) (lf 10268876933)) (node (lf 133602945163411) (lf 927847084676726848) (lf 133602945163411) (lf 133602945163411)) (node (lf 8855446076609906933904) (lf 9002749775282748817420) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443662515) (lf 1153055656032239652) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 1080943083728535568) (lf 1466531) (lf 1466531)) (node (lf 105015911276699) (lf 1099000914557960212) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728715) (lf 7674692289463813898254) (lf 1728715) (lf 1728715)) (node (lf 1157564758318907584) (lf 7674728336952530599984) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 8560136024794692288562) (lf 1138821)) (node (lf 127004935774343) (lf 6715389545532692463640) (lf 127004935774343) (lf 127004935774343)) (node (lf 8389140541) (lf 2097375) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517712) (lf 127553281785876) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 3490145) (lf 110511187370119) (lf 110511187370119)) (node (lf 24741897609229) (lf 8265042151815214858270) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295834821) (lf 7674476113383164837896) (lf 14295834821) (lf 14295834821)) (node (lf 62129454227529) (lf 107763548586026) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13892706439) (lf 13087522846) (lf 13892706439) (lf 13892706439)) (node (lf 1071953479747289230) (lf 7084387493895012302902) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523106831) (lf 1153035862943596552) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 7674611236765148987428) (lf 17114718415) (lf 17114718415))) (node (node (lf 84122774184073) (lf 86871082516496) (lf 84122774184073) (lf 84122774184073)) (node (lf 958501) (lf 123158724870216) (lf 958501) (lf 958501)) (node (lf 974931) (lf 9002812825677532119052) (lf 974931) (lf 974931)) (node (lf 1144050111280365750) (lf 1153055656166457382) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 8781532987974186729532) (lf 1409359877)) (node (lf 57727112241161) (lf 864774699660869656) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216705591) (lf 140752454975524) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990885) (lf 1153014973027663892) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3162479) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 9372026940224896368670) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 1153002877594271752) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 103366038880306) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10035389090457605734408) (lf 100066497888310) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11216124835161333661736) (lf 1144014369366966326) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62127843434569) (lf 6567707499954620760076) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107241) (lf 6936777502612443775012) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12550627475) (lf 7084369458605781860368) (lf 12550627475) (lf 12550627475)) (node (lf 1107989974220161190) (lf 14228095060) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826967) (lf 1153035863212032012) (lf 1826967) (lf 1826967)) (node (lf 114852565098911132447113276) (lf 8707709972986590625834) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 8560226103384309628990) (lf 13221798021)) (node (lf 128104447402121) (lf 7084306415907579953182) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551866551) (lf 1062965522348212272) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047258181) (lf 1153029266679037972) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 105564391079976) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906181) (lf 6936714436824497684488) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 127556100358206) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 113260637421646) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833321) (lf 1080966173472718906) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085573265) (lf 129751768203276) (lf 123709085573265) (lf 123709085573265)) (node (lf 132506789224625) (lf 1153029267752779812) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 86441664369572064459407374) (lf 9371810759746200797200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638710399027) (lf 950349690724188172) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272217) (lf 134149948997646) (lf 15101272217) (lf 15101272217)) (node (lf 9445881521099733975230) (lf 9002812845468741419056) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122313) (lf 3440975) (lf 8781713142954398154832) (lf 1122313)) (node (lf 10994736881380117200906) (lf 9371765731446508404766) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 141300197744817) (lf 140752455336016) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074085041038983332) (lf 130852890460196) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11610988677) (lf 89619862355984) (lf 11610988677) (lf 11610988677)) (node (lf 16040468647) (lf 7600878308063751618604) (lf 16040468647) (lf 16040468647)) (node (lf 13893197963) (lf 8560081958509419560968) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 17181769832) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 139648916504700) (lf 2080579607) (lf 2080579607)) (node (lf 1089971177395601554) (lf 116561118134336) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990867) (lf 6567806579146423091212) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 8560081975002093977638) (lf 2007157) (lf 2007157))) (node (node (lf 95119098552453) (lf 6198817661073102192664) (lf 95119098552453) (lf 95119098552453)) (node (lf 102816351084699) (lf 14966620196) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 8560145012202737745934) (lf 1663131) (lf 1663131)) (node (lf 3252619) (lf 8560226095687728234544) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 8707718984583891894322) (lf 1138823)) (node (lf 127005875298439) (lf 94568200896536) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953559227) (lf 1004399484933111844) (lf 12953559227) (lf 12953559227)) (node (lf 141302345441489) (lf 17181081620) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 92919001325701) (lf 3195235) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964941) (lf 8265069173412979130398) (lf 59926403964941) (lf 59926403964941)) (node (lf 15369674949) (lf 78074452492296) (lf 15369674949) (lf 15369674949)) (node (lf 108807456308923179341512744) (lf 134151828045866) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9346855575561) (lf 13087604776) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 8265006136212335362102) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 1153055654153191432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946257) (lf 9002776810074652622884) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118757524684948) (lf 7379454313390888255504) (lf 118757524684948) (lf 118757524684948)) (node (lf 7852236821) (lf 139651399532616) (lf 7852236821) (lf 7852236821)) (node (lf 974871) (lf 8560136003903971360780) (lf 974871) (lf 974871)) (node (lf 8523833403) (lf 7674638261661448142890) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 8707800054874742849596) (lf 4630618117)) (node (lf 2751766537) (lf 8265069170114444247064) (lf 2751766537) (lf 2751766537)) (node (lf 106115691405495) (lf 1004399485335765034) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990887) (lf 1153018271562596372) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 94569274638376) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729259970569) (lf 96766150443016) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 129754318340146) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 12483584058) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686313) (lf 8855301948771138011194) (lf 11879686313) (lf 11879686313)) (node (lf 62127843434513) (lf 9002677717688710758412) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363561) (lf 7010609514903689986084) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12684845197) (lf 7084387473004291375120) (lf 12684845197) (lf 12684845197)) (node (lf 9076653868811560468630) (lf 139653010145376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002143725928598) (lf 9003074034455920082956) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14093884496544902398014) (lf 8707718980185845383210) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 1153049060707205182) (lf 2617319431)) (node (lf 128104984289417) (lf 9371702681051725103134) (lf 128104984289417) (lf 128104984289417)) (node (lf 12819292319) (lf 1062972119552196658) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 1153051256911921172) (lf 7852564549) (lf 7852564549))) (node (node (lf 1206988890464952324) (lf 3383707) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 6936768500368374268044) (lf 8855337967672552390696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 8781388844198808289288) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788193594314408036) (lf 114362363281476) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12013723795) (lf 1144030864524427348) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 7600959383852160712768) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027399313) (lf 6272631652368769122316) (lf 14027399313) (lf 14027399313)) (node (lf 8892402629997261095088) (lf 1153035864822644772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 999903581552427150) (lf 8265069165716397735952) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 67623924949035) (lf 1004399483322499084) (lf 67623924949035) (lf 67623924949035)) (node (lf 761883) (lf 6936723447322287325198) (lf 761883) (lf 761883)) (node (lf 141304358904033) (lf 7674692308155511570480) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 1153055658985029712) (lf 40134926016521)) (node (lf 102815948431499) (lf 8855274911780210950174) (lf 102815948431499) (lf 102815948431499)) (node (lf 140750441922748) (lf 1071986467847127148) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040927463) (lf 96768163708966) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961376916589078724614) (lf 774708756306296856) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819194023) (lf 8855274919476792344620) (lf 12819194023) (lf 12819194023)) (node (lf 13624713357) (lf 6936777487219280986120) (lf 13624713357) (lf 13624713357)) (node (lf 140203907735787) (lf 134156391448686) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671562903) (lf 7379382255796850196496) (lf 10671562903) (lf 10671562903)) (node (lf 417813) (lf 1008911877969543232) (lf 417813) (lf 417813)) (node (lf 102762974726248130400632900) (lf 8707628891700623392780) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443654372) (lf 8560136018197622521894) (lf 16443654372) (lf 16443654372))) (node (node (lf 8412490009117514285188) (lf 7600770210677578252312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9224227824150620029082) (lf 14966718512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402717) (lf 1153035863346249742) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 1153035865627951152) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 1153055656971763762) (lf 1204363)) (node (lf 2751782949) (lf 9371765728147973521432) (lf 2751782949) (lf 2751782949)) (node (lf 1564735) (lf 1004406082002976804) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 6936714443421567451156) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110512261177481) (lf 3228009) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538393350157) (lf 8265096195010743402526) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302198343) (lf 6567680476157833232392) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404873) (lf 104465416306736) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361898505) (lf 878304193461829676) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 109963377180726) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967695) (lf 6936615359831718608908) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856716849) (lf 7010555471708161441828) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 92368640737296) (lf 1269787) (lf 1269787)) (node (lf 4228309031) (lf 123159127523406) (lf 4228309031) (lf 4228309031)) (node (lf 1777863) (lf 7674701295563557027852) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 9002803834970951778346) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 8781695117560772362300) (lf 10000343173)) (node (lf 7046832169) (lf 123155503644696) (lf 7046832169) (lf 7046832169)) (node (lf 12953575607) (lf 950362887279837232) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 1153019371074240532) (lf 1925315) (lf 1925315))) (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884139) (lf 9371765736944066543656) (lf 130304812884139) (lf 130304812884139)) (node (lf 99135754527527676485877768) (lf 107761266884616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 107764756545596) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559501) (lf 1080971125838446656) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460905) (lf 109963645616186) (lf 12953460905) (lf 12953460905)) (node (lf 62128917192721) (lf 93467883945996) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347177) (lf 8707709969688055742500) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12617728140) (lf 102264245534736) (lf 12617728140) (lf 12617728140)) (node (lf 4362526761) (lf 1004392885984198664) (lf 4362526761) (lf 4362526761)) (node (lf 5973385241) (lf 93468018163726) (lf 5973385241) (lf 5973385241)) (node (lf 141304358985975) (lf 8707800044979138199594) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 1153035866970128452) (lf 11208302727)) (node (lf 1044928033423917192) (lf 8855211861385427648542) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9371810785588751548574) (lf 140752455090226) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15638241477) (lf 96768029491236) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155211) (lf 3506559) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 113260972589096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 8781397851398063046664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177963) (lf 127557308317776) (lf 16175177963) (lf 16175177963))) (node (node (lf 5704458261) (lf 123158389555296) (lf 5704458261) (lf 5704458261)) (node (lf 8855301943827363070096) (lf 7822347334334842257472) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132506252353737) (lf 7674584201973245181964) (lf 132506252353737) (lf 132506252353737)) (node (lf 1990771) (lf 8781713118765142343716) (lf 1990771) (lf 1990771))) (node (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 105016045559979) (lf 1062965519932293132) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608356753915930) (lf 7674638246268285353998) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304291786976) (lf 9002857881465015205936) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 1153055660595642472) (lf 79791760605864921497911300)) (node (lf 15771984011) (lf 7600923336363444011038) (lf 15771984011) (lf 15771984011)) (node (lf 565315) (lf 140753864646772) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 127554489745446) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 13087473688) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040583339) (lf 109962706092076) (lf 16040583339) (lf 16040583339)) (node (lf 15906513037) (lf 8560136001704948105224) (lf 15906513037) (lf 15906513037)) (node (lf 16175194343) (lf 6936723459416915230756) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159251) (lf 6346391609265000529936) (lf 12282159251) (lf 12282159251)) (node (lf 7852236851) (lf 12885917760) (lf 7852236851) (lf 7852236851)) (node (lf 134704470204565) (lf 6936768482219049484300) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443539668) (lf 1153025969352065062) (lf 16443539668) (lf 16443539668))) (node (node (lf 10847144912192706764834) (lf 9371657641756916432920) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1548349) (lf 14161674320) (lf 1548349) (lf 1548349)) (node (lf 1040479) (lf 90169885884436) (lf 1040479) (lf 1040479)) (node (lf 3244301) (lf 1153049059767681072) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548871) (lf 3375377) (lf 1153055656837546032) (lf 548871)) (node (lf 15503532199) (lf 92369177608216) (lf 15503532199) (lf 15503532199)) (node (lf 8389107771) (lf 15839518828) (lf 8389107771) (lf 8389107771)) (node (lf 1826975) (lf 103364025614356) (lf 1826975) (lf 1826975))) (node (node (lf 92918464454791) (lf 3408225) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055131661) (lf 864777998195752990) (lf 26941055131661) (lf 26941055131661)) (node (lf 11953940559313576148996) (lf 6493884492663606050824) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 97867943788586) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480971) (lf 878301993499017246) (lf 10671480971) (lf 10671480971)) (node (lf 16040583311) (lf 131952938975276) (lf 16040583311) (lf 16040583311)) (node (lf 129755929673868) (lf 7674701293364533772296) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943823) (lf 6494019616045590200356) (lf 16040943823) (lf 16040943823))) (node (node (lf 1253401) (lf 7600770206279531741200) (lf 1253401) (lf 1253401)) (node (lf 499733) (lf 113263120072776) (lf 499733) (lf 499733)) (node (lf 729159) (lf 9002803818478277361676) (lf 729159) (lf 729159)) (node (lf 17114783975) (lf 8781695105466144456742) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 1153025970828460092) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 7822284261949826400280) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823350956087) (lf 1098994318561935396) (lf 69823350956087) (lf 69823350956087)) (node (lf 106994141370981130044981282) (lf 6936741465019331723284) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 3244397) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 9371954882630858309662) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165191) (lf 81372987424776) (lf 13893165191) (lf 13893165191)) (node (lf 132506789159081) (lf 130853695766576) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44533509398537) (lf 837769597188259894) (lf 44533509398537) (lf 44533509398537)) (node (lf 62125695639569) (lf 131953610063926) (lf 62125695639569) (lf 62125695639569)) (node (lf 8781650092016033906830) (lf 6051198665889813790732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510795824) (lf 8781442902787499622436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1532059) (lf 8855211853688846254096) (lf 1532059) (lf 1532059)) (node (lf 100617327796375) (lf 13825441870) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728663) (lf 7674728317161321299980) (lf 1728663) (lf 1728663)) (node (lf 14020088513050675347516) (lf 7231970447087142141994) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 1153051259596275772) (lf 13221601413)) (node (lf 128104447402149) (lf 139648178307096) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200686117023) (lf 1004417077924724784) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 9002857866071852417044) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 7600923341861002149928) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147913) (lf 134149546344456) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 134153036005436) (lf 16040943787) (lf 16040943787))) (node (node (lf 936845489248256140) (lf 13423108168) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16174686353) (lf 123157785346106) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573321) (lf 107761535320076) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057660081) (lf 7674728330355460833316) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613777399830) (lf 8855301925681393827856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 335897) (lf 1062965519663857672) (lf 335897) (lf 335897)) (node (lf 14564368585) (lf 114358739402766) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889967) (lf 1153055656434892842) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 8781695128555888640080) (lf 11208417415)) (node (lf 10994736881380184383522) (lf 8264961087021922041886) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1441187619047702576) (lf 140752455172156) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 114360215797796) (lf 16443547845) (lf 16443547845))) (node (node (lf 11611021453) (lf 1080971122617221136) (lf 11611021453) (lf 11611021453)) (node (lf 16040468651) (lf 11275305000) (lf 16040468651) (lf 16040468651)) (node (lf 1695947) (lf 6936768480020026228744) (lf 1695947) (lf 1695947)) (node (lf 16175177901) (lf 129757942218856) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295441557) (lf 1597564) (lf 14295441557) (lf 14295441557)) (node (lf 133603213598867) (lf 9371873836529263165504) (lf 133603213598867) (lf 133603213598867)) (node (lf 696403) (lf 1153011673955860492) (lf 696403) (lf 696403)) (node (lf 16577880243) (lf 6936741474914936373286) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 9372026932528314974224) (lf 1351717) (lf 1351717)) (node (lf 138001528610995) (lf 140751649538068) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056403) (lf 8560136005003482988558) (lf 2056403) (lf 2056403)) (node (lf 141303352131776) (lf 8560172052492199690288) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 8707709977384637136946) (lf 1204357)) (node (lf 12282290311) (lf 6862963498122637312024) (lf 12282290311) (lf 12282290311)) (node (lf 68723839311917) (lf 1004393987374891044) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585320401457348696) (lf 129752305074196) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403964965) (lf 8855337962174994251806) (lf 59926403964965) (lf 59926403964965)) (node (lf 15369576645) (lf 8707493781512778776584) (lf 15369576645) (lf 15369576645)) (node (lf 62129453998121) (lf 114360618450986) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892837519) (lf 89620801880094) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176731369614) (lf 102266795671606) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 61028331806735) (lf 8781695088973470040072) (lf 61028331806735) (lf 61028331806735)) (node (lf 9372026984762366017742) (lf 8560054952304818077732) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 119307280490633) (lf 711647914283483152) (lf 119307280490633) (lf 119307280490633)) (node (lf 958485) (lf 131954818023496) (lf 958485) (lf 958485)) (node (lf 778263) (lf 1153019370537369612) (lf 778263) (lf 778263)) (node (lf 2056315) (lf 6567833617236861780010) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 9002893916859104002108) (lf 2483101701)) (node (lf 3288670245) (lf 9371810764144247308312) (lf 3288670245) (lf 3288670245)) (node (lf 69823216705567) (lf 1004399485067329574) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876163) (lf 6567833605142233874452) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3211631) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511147) (lf 10604216350) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729796874309) (lf 90169080578056) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 104465550524466) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724190736521) (lf 1144014371850010678) (lf 79724190736521) (lf 79724190736521)) (node (lf 11216124826914660876304) (lf 7600923351756606799930) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523123217) (lf 6936642381429482881036) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419363565) (lf 8707664933691781955620) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12550627467) (lf 7600878292670588829712) (lf 12550627467) (lf 12550627467)) (node (lf 1107989974220161174) (lf 139652204838996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023623) (lf 8707908114877520871436) (lf 2023623) (lf 2023623)) (node (lf 14020088509751603462204) (lf 8781496949281563050026) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 7231862348606289805445) (lf 3244351) (lf 8707800055974254477374) (lf 7231862348606289805445)) (node (lf 97318121808009) (lf 7600815249972386922526) (lf 97318121808009) (lf 97318121808009)) (node (lf 12819325087) (lf 1071972721602969648) (lf 12819325087) (lf 12819325087)) (node (lf 7047258149) (lf 1153035863748902932) (lf 7047258149) (lf 7047258149))) (node (node (lf 1206973497100812292) (lf 3506557) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130304812884133) (lf 864783495753891880) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502109321) (lf 7231862342004387381256) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930667) (lf 129755123646526) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10134659219) (lf 14228414548) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 9372026955618059157562) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178595473) (lf 130851279847436) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419117745) (lf 8560226089090658467876) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 999886538786652302) (lf 8265042144118633463824) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638710399019) (lf 1004392886252634124) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564270233) (lf 17181032462) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099197104318) (lf 1153019372953288752) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 40133315338247) (lf 3457359) (lf 9003074071839315427408) (lf 40133315338247)) (node (lf 12550774955) (lf 7084387480700872769566) (lf 12550774955) (lf 12550774955)) (node (lf 141300197728433) (lf 1062977069569114216) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449944167) (lf 134151425392676) (lf 7449944167) (lf 7449944167))) (node (node (lf 1417357) (lf 107212048400400) (lf 1417357) (lf 1417357)) (node (lf 12819243151) (lf 100067101294636) (lf 12819243151) (lf 12819243151)) (node (lf 15906513099) (lf 8707655911099364409352) (lf 15906513099) (lf 15906513099)) (node (lf 69826572574799) (lf 130857722298476) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3691192343) (lf 5829855753602429288464) (lf 3691192343) (lf 3691192343)) (node (lf 1089973376418857106) (lf 9371900858127027437632) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728659) (lf 6936741460621285212172) (lf 1728659) (lf 1728659)) (node (lf 8389566579) (lf 1153018272770555942) (lf 8389566579) (lf 8389566579))) (node (node (lf 125905692598437) (lf 6346391613663047041048) (lf 125905692598437) (lf 125905692598437)) (node (lf 138001260109995) (lf 14161362986) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 1153025967741452302) (lf 2056347) (lf 2056347)) (node (lf 3350935) (lf 8707800048277673082928) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1153025970157371442) (lf 1204359)) (node (lf 8486322021408760414342) (lf 7600878297068635340824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12685107373) (lf 950357388916310052) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564909264) (lf 6272631656766815633428) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110512261111941) (lf 3228003) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538393350181) (lf 8855364983772758523934) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295801989) (lf 6051171642093026263048) (lf 14295801989) (lf 14295801989)) (node (lf 13282128667113555558440) (lf 17181261866) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175854093) (lf 1144006675268616232) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605737) (lf 105565330604086) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644900102929432590) (lf 78074720927756) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946225) (lf 1153014974101405732) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 972861642219094152) (lf 7600815242275805528080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7852040213) (lf 8265096221399022469198) (lf 7852040213) (lf 7852040213)) (node (lf 103367511432038938879508502) (lf 8707709956493916209164) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816755) (lf 8560081977201117233194) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 8781587031169715273788) (lf 4630683653)) (node (lf 7046766629) (lf 113259898847256) (lf 7046766629) (lf 7046766629)) (node (lf 12953575611) (lf 1004406082405629994) (lf 12953575611) (lf 12953575611)) (node (lf 1892547) (lf 6936777493816350752788) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3408241) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 7084369471799921393704) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 97865662087176) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 134152364916786) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559503) (lf 13087752250) (lf 114910844559503) (lf 114910844559503)) (node (lf 12953460909) (lf 105565599039546) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192777) (lf 1153002877862707212) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 7231970443788607258660) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12684796045) (lf 7600896307069098344464) (lf 12684796045) (lf 12684796045)) (node (lf 532535) (lf 16107143280) (lf 532535) (lf 532535)) (node (lf 1777753) (lf 1153051256375050252) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 1153025969620500522) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 1153051259730493502) (lf 2617368583)) (node (lf 792726454291169416) (lf 6715389548831227346974) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 17114325175) (lf 1098994319501459506) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 1153055654958497812) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940491) (lf 3408255) (lf 9731940491) (lf 9731940491)) (node (lf 8707709976289488486564) (lf 109962437656616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906121) (lf 1153011673687425032) (lf 128107668906121) (lf 128107668906121)) (node (lf 110016824881924623630630956) (lf 129755526299716) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607913) (lf 8265042170506912530496) (lf 132504104607913) (lf 132504104607913)) (node (lf 16175079633) (lf 6493992581253686394892) (lf 16175079633) (lf 16175079633)) (node (lf 9445818464107209818288) (lf 8707908128071660404772) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8191210140077751713934) (lf 113259361976336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550665754) (lf 950357387305697292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007691) (lf 7010510423617259749390) (lf 1007691) (lf 1007691)) (node (lf 141304358904001) (lf 8560136023695180660784) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 8781713156148537688168) (lf 40134926082057)) (node (lf 129205167038635) (lf 102265185058846) (lf 129205167038635) (lf 129205167038635)) (node (lf 1153027620231151792) (lf 140753327775852) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577798375) (lf 97867675353126) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593089371192508422) (lf 878296495538143256) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11476983951) (lf 102266124582956) (lf 11476983951) (lf 11476983951)) (node (lf 15906463885) (lf 1153019370268934152) (lf 15906463885) (lf 15906463885)) (node (lf 16175194347) (lf 17181818990) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268893319) (lf 7600743184681767469072) (lf 10268893319) (lf 10268893319)) (node (lf 958515) (lf 131954281152576) (lf 958515) (lf 958515)) (node (lf 102762974726248130400632852) (lf 8781415867995595816972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443654356) (lf 8707709970787567370278) (lf 16443654356) (lf 16443654356))) (node (node (lf 1026913085091496068) (lf 8264852997332330070040) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9224227824150619963546) (lf 14161510460) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369941) (lf 1153049057485979662) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 8707908134668730171440) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 7231979464182001549372) (lf 1335435)) (node (lf 22542605918217) (lf 7084387477402337886232) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356244535) (lf 1004417077119418404) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564909264) (lf 8707601874500905631764) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110512261243017) (lf 3309929) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477755949) (lf 8855392005370522796062) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893181639) (lf 6936615357632695353352) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404841) (lf 107763951239216) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44533509398543) (lf 1080958479508570156) (lf 44533509398543) (lf 44533509398543)) (node (lf 62126769446957) (lf 8265069186607118663734) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297862) (lf 7010402336126691033100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 7231916400593078714404) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3959676955) (lf 9371702673355143708688) (lf 3959676955) (lf 3959676955)) (node (lf 34638307680295) (lf 1008919574550937678) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023641) (lf 8560145011103226118156) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 1153018273038991402) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074084997) (lf 3326251) (lf 9003056046445689634876) (lf 11074084997)) (node (lf 57727649128457) (lf 1008889887736987672) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691372703) (lf 1004406082808283184) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925283) (lf 7010609506107596963860) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 7084387486198430908456) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485861384) (lf 114358336749576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 114361826410556) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559497) (lf 12885426211) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879653521) (lf 8265069188806141919290) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 96766418878476) (lf 14027448521) (lf 14027448521)) (node (lf 132507057856721) (lf 8781496945983028166692) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 103364428988556) (lf 837748703850086416) (lf 103364428988556) (lf 103364428988556)) (node (lf 4362526745) (lf 1004393985495842824) (lf 4362526745) (lf 4362526745)) (node (lf 6510288969) (lf 96766553096206) (lf 6510288969) (lf 6510288969)) (node (lf 141304358985967) (lf 1153035865225297962) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 1153049061109858372) (lf 13355786375)) (node (lf 1044931881915957384) (lf 94568603549726) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1581121) (lf 950373883201585212) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 97867541135396) (lf 15638241445) (lf 15638241445))) (node (node (lf 11610988683) (lf 3539327) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 927833890537193512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262138234951729288) (lf 1153012773199069192) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057873069) (lf 129756331606096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268876947) (lf 16107462768) (lf 10268876947) (lf 10268876947)) (node (lf 3959873587) (lf 8265069192104676802624) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 8560027917512914272268) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852679219) (lf 9003074047650059616292) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 1008885489690476560) (lf 1351843) (lf 1351843)) (node (lf 103916399648939) (lf 140751649472524) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827019) (lf 1153018271159943182) (lf 1827019) (lf 1827019)) (node (lf 141304291786944) (lf 1153024870511509552) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 1153052362329145452) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 7822284265248361283614) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1614019) (lf 140753864745076) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 129753513033766) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 89620399226904) (lf 9731956871) (lf 9731956871)) (node (lf 16040419471) (lf 8855364991469339918380) (lf 16040419471) (lf 16040419471)) (node (lf 15906414733) (lf 8707709954294892953608) (lf 15906414733) (lf 15906414733)) (node (lf 140203907735759) (lf 7674593222366639472676) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546503) (lf 6715326490739862650896) (lf 10671546503) (lf 10671546503)) (node (lf 3422855189) (lf 139650862661696) (lf 3422855189) (lf 3422855189)) (node (lf 1098997070630109380) (lf 7674638245168773726220) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 8560226090190170095654) (lf 2023543) (lf 2023543))) (node (node (lf 10847144904496058220550) (lf 7084306412609045069848) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4362575931) (lf 14966980688) (lf 4362575931) (lf 4362575931)) (node (lf 778271) (lf 91269397528596) (lf 778271) (lf 778271)) (node (lf 3293453) (lf 8781713125362212110384) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p30592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfd41fb8363234547e633d86aca38315a48e051f78a7247d60398cbea3e702dc01351f1807a021485a919301ae06f28f7c18108aa42428f6c073196947ae0838026a3c31e448d2488d8c0e22328dcc79123c202ea446c4392131205642a885911aa223c40a888d2372071a8ced19d02da22440e3881f90ba207a8f4cec7071a39828f3c5590c3147961c98f32a3c72224409c8bf102547860cd91a4918f232446387aaa3bf215442c88d5111e205444681c70baa183a8edc60723b5477629c8ee4a3b7113c84c51d98c0e45d62279174a3af181422381d10bde1f328eac605088e42428e9c7990f2e19128e8c56d0f2e1daa8d8c6590d59207640e91b108cd160e2b485828aff12342bf51cf81ca15142738502a39b17d42fc8855110a231423386110e461eaa8e5c6590dd547262328e9ca38f060484851c58ad215fa8e1c88f111947060b38582a37f054c1b451bd82da4632055c60508b61c043e840a98152002c05551bb8f36106a8dcc58b0c1d46de38287090c891be63c984030f511bd637a86f90c8946262069188a36b066405a80592325460e2fe9182887f181c21f818103a146ce20387a8a307183c44288d5102a234c8c151998bfa466207ec17f01f903e60d480f9039d46c64478858a35f1e4484991a5235b22148d5c8d511a546a60b381baa34f0e1c0c551a58bfa1e0421887b4a34709ec32251a18896060484c519f84220ed28cec5c10c1d466e21485ff233317d48bb9185118e162446488870c1d465e0cf87930bfe05c41af842b07ae212c4648817038d46563c084272309464e0b2815f004d464685787a8a31f2324463518d8bfe10840cf81c6a31721e444788cf0f5146263d490af212521de45f8876a30f159c2dc85772162424a8c2c5fd0f2245dc3da8875918e232446b481190ea23244085183838e16543da518188a21f328bfc175032942be85788c6a2fb03cc095517b911e20728bcc1790f120eba8bbc7910f5145d60ba9098a1c7180487141eb807207aa8b9c5c70b0145c62468580905701f441588c10fe145be34286830b6945b63cd916b8f121f3289ec1e10d0a44f20abc63b0c7e055c1b7513f8cce44fa8b4c6590d55459e0f180b9057609fa458c6c101720afc13f41fd873a19cc0fe4851818617c241dc851116220ea8b2c63b0dd5458e237841a906b079441a51618d7245728afc0610b694576059826883fb076410e81fca2b719e426d448b88fa122a8acd0ff1041455e0f2876906d921964418864a2ab13dc2f851538cc21dd28a8c4f50be1453e33b8644a29b0ac413f51438e26450a8a5c4a3004d452605880d2a28f11f42b98488a1131ae484451458afa1de28a1c6b50dad450632d9116a27f15f43be513d80d2085a44ec8bd113944ee35d86eaa27306bc0d68026a26f1cbc375513588ca0cb23fdc8c30ff51fa641c87ed21c100263f48008a267199437551318cde1c6c349511da23a0cca897c47d0caa15cc245508b83be422a896c4f30be144ae2f5850483ef077c32f81f6a2531994893c1df03ed449603285b483e3077c02282cd03e11fae0ee87eaa1d319a40f9c1df03e51fae05887ea9157077c874483582a643d23f5c6d911461fac41a82688fdf1fbc4555123918220aa417c1df009a19ac0fb47ed8fda20ba133c6b704cd448635e86bf0be1447e196911d90562304421511b8c8a009c10a8645004e1e2c88cc183076507e60ef86690eca07e4007836ca22f1d943ba511581620a1c1325113905a20de4618836a2231d14375510f834e0fd2886c6692213077c884510b83be07e2884c04503f1441e87f87f8a20b11fc026866b0931440e0ed81fca203077c32f81f2a1ff230441a50fd8b420eca87dd0b5037d1b6e36d88a981a622a43ffc8830ffd43e62e38582a1ef1ff4431c8bd10c543d63b2836ea1e702c414a80d2a1e3077c0f850ef83be013433581f4904b22f441250ed8d96031413f50eb82a61d941ef836ea1d319a43b2836f001e07e2873c7f901a5225e3f688970c4d439641a88c11145438e2e28618a1c3077402b81fea1bf201c86ec8d51029436e32e86a8a1b317b428150d783ca068c0d3836ea1ab276c3b889e8a1a7015433881fea1a3079485a802702a606e2867cb5b219b0f1451950cb834a03142f850c98eca431e32d8772a18b0d4c07181468d6718042e5855f0c3103f607e90bc8d631acc31486b0a18718042b485c50b6943060b581b8a17f18042a084e70a4142f60d081cea153180c85450bb899a130c2da50b987f242de3cf879d0c89138e0d4802689bb138c2ce84dc8d8b077c33581f88d871b1436185f0a16b068c0d28026a167173c0cc50b1910e1a6e46488748d331a6c3108698a15f232444350ad89da149a12ec1df03c209723dec6050b6a1ef42f8458f8b2a163c3da50ab8c06127c273853f0a4142a624f8524a14f1e6c3e746178c02154430b50a589ce1402851ccb1073632da850c79b0ed20dba84fc7b50337207444788dc8323066c2d0819087e70f8c061827e87e30fcc2f783f0a13b19bc35c86f2a137196c35450998356074284bc09f09bd425638c87152075424e2fc85b90be6183a848c1a103a1423e84783c507762c5a847ca2b076e286205dc171038d02de05b80bb0be1423631f862b211701240fc508983ba0f3c133508782a60db2842c1d903d5) (ReplayFast.packedGroup 6 0x42d40dd50a58a86429207ec099032103e60ba80f901fa464a95dc78123bd4ae62738526a56f05d485e52b58b660662959c86f11154ac60ba8198a55f164c28952698856067c934526182ee4982956c5d903894aae8d5886b0f221bbc3d985910a2d4aa602e8258a54f16bc29352a588b20742951c5690be21604950c4f503714a7e217923c8bf705b4079818b102617ea94ed1bb0be14a6e2d981d0a533172c30c5297830211540e85295893a03cc2fd8869097920460ae8811251f17dc0ae928ea52706043c48459075d4a462f58506a51f1dc42bb528d8f1211643e95187833e461a945c86f10354a26020803b0a114a1e2eb87b2a50b176c3da520f84f20fda05dd0dd2356483c05d52838f12115c3e652818b8a187a93fc6d91126226a93cc3ef0be121b601e80a29033037493f45fb903221b42fd51a5886249e48d2527f89d6140a43fc69310fe226a93ec6610dd549ee27485f09187060c461527991ba45ec0e55277820a148a93ac7030a4546b68d6860ea4e7196c84d92718c6a1dd2937c0e1038149560bd8026a3bf1e443da51898b4242f23bec4e70a3d1dde3be862d0eed461e3ca842b213d458e2ec8512a16318348588576902320440c5515d84060eca88cc20922314536363827e8d8b01343625143a1ba2214309511584060eaa869c4ef0be1209e41387ff01a9269e24f84d891ab00f402085809193017c2da48c382fa009a2fdc5fb24a923062fa9188917f17e48ef48158bf2205245ec5f3230d22ee02286c491670c5c4d341eb8cae07aa456c649228522960f1914c9143076c8ae48958ca2122a447c2c922c5217611690d28bff077488a426783ba099a0e4c5ff039107ee0ed81fa8c2717e430941ff83b607fa134c1dd04d109960ee826484d70774135426d83ba09b2243c47d090d122623e84888a2717ec28945778ace15da2bac5670ae918462fc86108f6b17f43da41cd8bfe07320e2c5ff0389072e2ff81ca8f6f17f43db47b38bfa1eca3ddc5fd0f7514662fd85188a2f17ec28b45118bf6144228ac5fb0a29213642e884c90fb223c43e47f3917a1fca43fc8c310fd218646188609047230c411489391862292405c8bb1015165e45f859690f7232443d4841919221022eec8d50bb9212646a884890a7214c459488390a62282433c85310cd200e44188028feb220c3fa46279182189a004c8c10011220646088ac8c4f224c313487f912a189a2eec87f0bb921ee44085dc8b2f21ec2cb487d90fa165a916c795033e48b2936c6710403076c100460b8bf2182a935c65b0ee949a60b881c78bfe071a933c5c10c1b17e43065265803a0dba2bfc5c70afd498e0d0817503a11ee62fe87b8a3cf18048f352398b9e48e28dfc1e5237d45ce2b49172a25f00dc897516183ba458207ec60701f942f630390bca1eb079487a50a78c0a429a856c603215942860f290a0893311fc24c476b8ada1daa1f9c1e307e505662b7815883eb077c0fa421783c2085a30ec6010c39186e300861a8c33180430c45858ad216122c0c5690b01148630185208c3f180430f44ab890212aa13fc1e304fd148e30185228a3f180c28f45258c061492293c6030a4d1f4e30287d28f9718143e547cf8c0a1f3a1b7c1e506dd0db60f2836c86d307941b4436b83ca0daa843c1e5210d075630381d4839f181c0e750998c0e42620e8c60703a11f3630287cc8fa318143e852458b964912915c44b245547463c191d09163078c45850ed83c643b230bc5cb0c2d4986013919302e6064a92fc6010b96157430c525d8082140a92dc0e50379075e30381d6a3df181c8f750918c0e424292cc60701fa035c097802702f642f292bc0e5037149560e285d90a25494e00b816aa4a3139c282524f820249360d5844f03a7181c0e951c78c0a11648e3524b8c6a1aaa924c1bb037a05a40b180d7004d491e425881681f3181c07c52458c02154430c524390f2233a8c0c6050f364602902c1752409183e2fc860ea48316c4270523f8a82140291ec5ff02da071a91dc85508cd21a645f8868a47305d404d8192a46f04040a448d391aa17f446987b4a46b1e542fe842d0f021ed28c1d1830b16162484f52098c024822919c607246545ae303845922d548ce22d81d0a463127425e519d8bfe467205dc5ff086202ea90fc605243d33761208cd690f3223c43c480d90ba203266acd0f19aa088466e486b91aa21aa917c6750e1d269e1928323134d45d630091748aff15a42bf51718ad245c245cc8bb117115262a490a8a45b10bc84fc5fd213d48ae30381810356075a914c5b10b5e0eba8b6c7890c0a45b2913c4e70be145b6226916ca44b0c141d9516da2da1e6c3e992238e021f9a905c0eb037d0eb62fc85f50f22482a1d5c3ab0b660eb284fd09f038d48860b381790b9206528d0c6072341487e226916ca43b026c859521ba16a06e290cc0e50295485e0488085004d43e62b490f8a42b111423852138b9e0652425c8c9109546d60d0860702ea173484890bd0c3611ac0de91b503751c1638292118f061e1c322520f8bb6469242dc85d10b5483646d886f917621ba8dcc5ff086246e2905c7b5235a183a904c5630c39481e0908eaaa40b181c2299098a40718048f751a3a16e468a900c38f031547fe21a841508e147f60d0843e8c1716fc29b860aa3f715b42f851a38892)) (q (ReplayFast.packedGroup 6 0x7fa56dc5330a7a2b6a978c5b925e150760ff86951107220c419541380b20442195d413065545668ac8268a837173430d5419870e0e2c7a05417806a121c87b80ce865f02c4197541580664212197c6b9065e504e98a82688c43188431286d8a823219c3fb540f816209a29adc44326b5503607181c0a81717348f35409893a14ac28954078b9a0652a02c34308e1500e1c583751e3150061c583751e5d4ffe70a838b1ce11bee37d84a50a3d4ff627385430dc6125428053fb89361bb429353f989a219740208498a7ef16fc295860ca7eb054405e8026a7e716fc9cf53f181de06fa959c5310dde4fc43d985890b2218349598510a7e3236c46e886f238614442c3860ca7df059c92b53ed9afa3c6c1538fd89dd33bbc75387211dd14fae15c93b4a7d3059c2c053e79172222a9f2c4ad0d514f8e9f18fdf1e560a8c6c453e3a7c63d0c14c8d9aa7c70a5c14e8d66a7c34f847d58f3b05063f5a9f0d3e1050a0a5c78753e19e460a2c7cb53df998239f410f8e68a7bb00f405353cfa79e3c5c6bc82a31f614f3e9e782910516359a9e7d3cf1e854f6e9ed8f39051a364a9edc291051635729eccfa91ae20a8c78653d79aa60a8c73853c9a7ae4f246b7828f1ab54f2614a93c8a7af365c79e828d1f594f569ea829105463c429eacd75051635829e9c01900364842858c66503e93ede1e88fb6a04316e48584fb39f660f4c1e68faa9f6740841e88fb2a7a3150430f53cf9b360a347d853cd9a7a0a2c69c53cb9e72364c14c8fd4a7930a9c78553c7808a43c29e2cfcf06ee0dd41b990071c6a4cfc7954f159e2a3d7c1448f28a78735947af82a11e514f067958d6705423d829dfc3d31d2d4ef61b98e70a7770dcc73153b9849e43c2784cf0927723f2c1418f2ea7730a241478f189e133e8c7c7829b1e114ede9db8f31071e386a9dbc38d071638ea9dac66503e54ece2e2861aa76319dc3c653af8a2a174430653ad8b3e02aa9d5c7cf0fa21e1c8e953a9888642429d3c11b1b9d4e960f081df04b54e8e024804d0b014c06980860ea7431a7c37e8758a73f17d4306539d834e06f29cdc5d70a214e660ea85ed0b62149a9cbc76522a547ae9b49383212206840e9816902fe47aa9cac7750cce16029c9c7750b094e462768026a2e3171c8b8538f8086011c2c0526f82d249ba9c6c087271703fc0a05389834206f2924d0b52491138e9b481d503a605fc2715387a4221f429c2c0fb01fe009a9c1d09126d206842d0817f03a606e42c080b5008e009a998c04526614e063c987a8a6ff155490c47058f9a1c143e7537d8b82183a9bdcff5024236b292cc10301c3051c0a480e124b120a6441882891a71e5446953799d323a6c1e88e84a6ef17ac28053758b4216c426f53738b42136a9b8c63b0ef14d2e9b8934b06fe0dec73053719c0a3ab41c88e5e875b1e041d65197880e465a923d24707ad4dbe3b888bca6db461c243536b8ac2052a7e4c2831f9105ee0bd888ca6d305ec8485367834206ea9b2c299054e38c29b1c69500fa1fd444f536184de0fc29afc5eb0f9d4d7637787b8a64f05bc993525582fe49529adc10103a5475e3ec91d6a6b3110c08081d4a3af186c2cf85a123ad4d5e3808752a6ab156430e5353821e074a983d30703994d4622287d0a69f068c0dd534d834e10540dd534b9c0e0de46fe53498eee3be22fdc49d0bf5462e8c58576904b20943fe53478b7a17dc3b8928f10ee232c8d95341a6824d249a38f91054635aa9a4c28305320a5c6b7534785160a346be5341a6823c6c6ab82911e0d4d069a08d55053a3c2a9a2c28305360a5c7d6534385160a3c7ec5341850e0a146ad52538016494a99fc049267b19a4885533b801a00740b545fb80e617ea99cc5d30c1d4cde33c86770b694cd6387830ca64b4c9429053338be615da992c3070a3d4c7e14582971f3d479698f932523ca404a992c37d07023d0a98fcf65263e412a991d3212649234e469860ca6434c841be9322a6631994168910aa64b3b1c9928eb6a65f054c0b55243a48645da996d1c30c194cae3b29086a65321dc46587aca64f05b4534532586f239ba991c3931cbd4c8675683811cc14c7e1bc901ca63b09bc1fb427784ee191298dc04302d54c662ab861ca62f0cb498ac83710894c4e68b8c95024236fa970c53d0c2145ce0d392e08927124c0b49172a6231fbc36c530f8db2439413448d391a62212986c00d01454c2e05f8026a2671b0489953098f124bf2983d28b0a2d4c1638087cea34f062c8d3837507ad4c0e84993018176221297fc4830be14bf638087d0a5f71c0485352f980ea04aa97bc4850a054bd68c18aeaa5e710541a2843708e54bc62f9860ca5df1dc48d95119840644641d58361004d4bb61078026a307067c217879523054bae3329108a5d3080c12c46a58d421a9432252e7840a095a8d9c79323654b963868310a5c7139c179851ea5c31e6c1fa52df867a2ad2956c0f3255a145296ec27b07ed4b6e07981c4a53f067c94f518790ce20a246cc171230d165e3c0859711b14abe95781c4909b0f5c42688d0a5b313ac28352d7a386183a96ac7630ee94b4e24b8580a5a317240b39170a59f1e6c3e952cd893e147a965c08b259305dc0c952c7a3861842962c5b303294b0e2f68504a58312643318504a57f041c0858026a4eb150c2739274a57b) (ReplayFast.packedGroup 6 0x4b52a71c059014153867078189198505f61d583b302fa0dbaa6fc20f07654b6e0b692daa9bb1e4c3c88b4ea803500470f83731c71536e3c487d0a9b3166c2f854d78c0a43b405c85f10f3209faa6ac7652969534e33086630b09534625184e0a99f199488554cd820a051aa65c34523fd53263349126a98f19843b954c59f623e7c14b8f16a4ef129c293454f8a9e1c0c93b54c384de0c2a9cad3950b05530605f8310a97f043401354bd8876429a954d2a904c1503620c940ca97742bc8d946f58dea4bf2a5cc6df0c8943f62cf90fca5534aa40515309887a11c2976c31125da0c3a91cc4410fae4c2207cc0f9247105fe0d0909103a602d40bf54b780ba0292a5ac6690ee952ce3df831088e70cdc23954b1933601cc56a52e584060cf497251c18eda2c462e491c094db10942108b1094c329845368a7aa95f22cc18e8ab4a95b0c9418f8ab4a957058c0b48026a95318642ce8524a63706ec98d81bca66b3c949a18f98a63b11443cd902298eb3134637871b18e9408e0d384172639405631c81e30c7e4cd2807c1a501b606f27dad00f1f6a40541e89022a01f403c7d683cd1f45403e1e983cf201d529e13f862b22154e96240856b0b69498631886390d524e927e1c5a124c13e7617182e107653c5678a8f9d05360a0c7e14f9da0020a3c7ce54a582e60562962c59f2589528e0bb806aa94317bc0dc549f834a13b40634d279a66349c14d8d2aa93b07940f083b092a705e44a98198a9370d1c0a38739061d5266251806a94db1084536549780b200ec052549588a2460491192ce8107235c42583d6810302040008082926324c44979192920f115c3c4817922b924164828907004d524e0bb808d03254dc63159370a8e31e243c1836ca71b167430c454d8a9a18642ce85a10a4217b40e7417f82fe053c0134a6d883e108c5364bc1867e4e325decbbd178120462de8810a34b05c48d248c18ee22302a27c1e1289d50de2139436a81f0a1ca0750218be64082a0cc38f28314d0e1419342a773199ca3852a5807e4ee2947c181254907ae2de928e83b307640f54895806a2252875c1e521d552460ba888ca91f17142c0548d82f2501a9cdc6ef27361edaa44c81d03914e462928523094e4e4237ac7870f06474c37a87cea90f14ac24e85108957017c26284aaa8ff11fc320862f290d4ace3ca92b29a1f0d3c68751c988c24722a31c1a126b5343e20c80e305b525767de8fef050a40d24a9c59f07611ebe23f93e90c8218bc3bd893308320d3c0718471038210dc3d7493b882a10dc23849338c7a18bca3e948b0dd51ebea31815b08fe4fa43d7895312761014a3f47af82b611fc9f48411291224cc687895d0ee215dc43b88cb0f5e1b34a3e548b88fe120c072855b0a0552260ad847f27d22544a3fc95d28fe1e4c4b3495d8be617dca05895ca8ff343c4b3918b8ee2462a687c5b90b7625644a4925f1a1d4cb699688cea8c7518c20c8924a8c752241a180130c5e442c893946301c6026423d8471029611143a1940b28fd5226320802506de4c8aa31c0130c5e0d3c071841905b60b7c893809928c611c291fc47f090648fa781c5c52389343e23f84810c6e18bc2e5855f09b2136c04e86aa99ab343c66a822d04723c0aa43c775238952162ac8502a9071e842f854818b762542a3fc63d0c5e1bac20c834f0fba11eaa3ec47f090603942835067a0ca3fb438b9066a8eb15542814f87a76e0dcc7104f59849e07d2687cd0f1f0e087c7ac53db8ac251d29bad37521654f669ed93d8a8f710bc3dac7b528f316540e3547783ce4f2415293d487d30fa42f84fc99f923cb29f4c5c927d151d623f84810136173c26d547384a251a2452c0b9114951c62be8498a8df0c84a3747a78f4e174c3d7546f8da61c9a60ec5d30bb64672608d46f183a30dc14b8c10983b0a1460e546f987e30541458c34a8db10dc4584c33985a319c14b8c52983f51b460f4c318dfa1bdc3224c0797ea2fe414f8c0698430b843434c0f98f2319c1528c2c97972fe460382a517d92f160f281e307f12efe5fa8bf9052e2fb242ec1db10b92ef65de874b186630b410f8bca977b2efc6078c21045a2ef25dfcc31177e08845e24c31843e08e4618546d988e0a5c6304c1d85063072858c045216151ae5f68bf505062fc2a34c65f28cf01140fa546597da301c14d8bf4987330e41468be0a8c70bec0a05461833e48f2a2fc6050c021f82a2ec65f04a600fc0fa544b849a512a197c287065d516e30286010e9e1f8aa2cc6050c021d143f154578bc6178498e543d84e609c4a27943d042d515618486810e1d514e39e9168a8a31354052544f8c6e084c013544d80ba016418652ed84e24bb2a19d43315112c362178b0ca89719eca24c05d042d30be35b8268978351246178bc1043e3052a24d449043608945de5449977e08c460754478d6a1b62a22c03d01490cc698a833091b31e0446c54438e360cb2a20c20704b12986214842708462982a1fc825019950f600d8644a8771ffc06654298c0a181ca1486050c0e50ec5268ad1885e2b42a1dc6050c0e1084a1cc42314a950de218842d14dd50d602a9424a86710ac59d5431816609a2100c055040150be35c8268a85b19bc34a542b80ae5092a14cabf14962b0e2148ac2a84f015c0ff54258ce607faa11c6e10c89508602b941f8ce2))) (q (q (ReplayFast.packedGroup 6 0xf6c1d95629890611fc28347a58f4a0e243d54ddd8f221eaa690cd2102423772b13cbbb213e2ca2b12c56f0ada0db2ae2c40f2b894e6e3dc85912735588e8e19562ac432064a55561b901e204c86e88892c35575e85582f32bc149de2739276aa57575ca958b58abaf14dcaeb561f8bea17cc5d653058fae4c12b0ed1c322f6586e9be85d52479427e2e0816d08621e049808c1d0baa427a963d2c711b9586693e8506a34b03cc8d2516390d6437407981cb0392164c8b1561782da072aabbc5c12ac5180e30184e70a8655dc3be55f1889257c48d156158b620ecab09c1151a1129268b68a48ac2313ac063560f8b924e5297fc56b25fd58362fa87aaac171b9c28256098a7a184ab03d0b50be157fe2998b54938357fc4e0853d16b15816283850909ce1592b01cf171ec20a546b35601880a2ce23bcc62f0c821de2affc5390a6e271aafec5f522ed57ee1b094a4abf304142a295f789ce148aafac7932b3317d4ab190afa15e1eaa9fec7930da6566237dc5690c06139c2a186fb27f9489e3019226abe714cc07992af90d643742ed85d7255d429630184e70a861bec85286e30dba47eaa5fc4fd09ee147a084c109297d57c61088310abdf1a54af6c4872bd7218444d55e981e64ab2972c44125c94ab695685930a2d579e36983210e55579607786e905be19ac28355e38e1a5786273853f2599577e2288704aa9301cc095502182ba40829fed3fd2a9147ee32290b723f557763c484410fa1576e0e292ad0baa21ac4429266a75f206c86e886f110a4ebaa9bd5370a0556e6adc82d8aa5714dca9555d9867e5672aebc53116a957562f681b8a3e7169c0bb91f2aba7066c0e655d182ce064295ac59f2569483e89c920f004d467e224919eab9f080c12b43d990960f62a95c52b16c10976a95825c978b069c5e255c98d665722ae6c28f1d1154d61019534ab9714a40a355c981ca156492d95c78bda4b029dcc04b27710826104806aab8b0c7c23355c3854e3a92ae0c0e5028156fe40a8466ab7b3aac2328ec8ab7719ac24c55b985fe1d52adbc85310652b0e2108ac2a5af4b5c42c55b5809243c2457c893115d56ce6648e71043e3a0a9f3c171084a072a536c42914d91ca69f38728ab630894a1a55af88c2118c74d51c9a3923aeaad6c1e503c60fc2ad5c049299155c62aa9570ab5302640a555a780c6085aad2c6630cc24712438c871103e071297bc6630dd521e631986ea86b302641ac4575a38621e430685750a524bdaad1c6c107e50d661ac814aab4317dc8c5525d8bda497485a559f8bda06f2aced3850281566e31f86ea8f4f10443d3559988121eaaa9dc5f72a75565e91187e0ab2b0ce420d515f80ca457a8cec5f52339564e3a587e6ab230164013558f8ab6052a960d2c10a0556362ac90e2ab17156c28452238f12115c91155898ab6051aac3c79b2ac15516aa28886a95f216c23354ad8aae1862459c8b3295e52b44cd5585881e0c7423347a78da61e9a40ec81d038d560e8db9540ab03080c3c48457076555fe20b9566aafb494c4365579a83655e430c557b8e064e32abcc5570fbd4b269f785c902ce4fa40d281a3092e009c90b92c8aaef168c2f85575891a171c8a5808909b54dfe04d833926fd55ce2289172aae3039c0a5556f81de07029c6c541271a1df2ab6c32901e65222950c16725424fa2ab5c5410c3155a624a8f02a88b06640ca83b3041e5112ab3c0ef0379559637380ef0a09558e2fa860eaac31c04aa04a318faa4c624bac9750a6a14ec518497592ea14b44bb555f884a1144769555d8c1245b2aadc72f259d55668b687e0aaaf4c741ae4b0d88622c32aaac4170375554e6c48cf3022a377aaa8c44904060d04188554f8f121134967554d8892408a725c45d202e392c1bf8f4490f7139443d554b8fda1ff2aa4d0b70be1551e20687a6a5f71f5422892faa29712048a55545a31e1e9aaa1c807025555063c484570fa554fe3818754aa7b0cec2ae86a70ea954ee0ae918aaa731e2422b87d0a4130a0c7a14b3b8f221e4c59d48c78faa4822354c6590d5120ae42e80551055215e42b85db118d54de2f681bea4471f3491187d2895312a4343553588920c42a99c1a50be154c604e84e0aa5f18c43218774aa5b1e2438082030fa61e5c0be53a58c5249c2426c84d23654e3e31786410ee93e16a3f938f21691e367ab821d1f0918de31b86410f1a4e9280ac1e12029520e320863d0906520aa95c6310c721aa2276c48309da464aa94d3370d51549e31886390d555496318863903c2077c3548258a2bb05e48ae815f0406548e1d983ab0f0a0dba8aec179258a45729b5c09b26d554866168be906fe3172a8fc34908f554760ad934caa3702a466455198c5618cc3555517894e009aa8ac4d50d61544e02494ceaa2311143ee550f8c5618b43d0550d82a60dba822d04520020a5c7af550b836217c249dc3431275542687685f0aa0f0a5c7b055058d8209faa81c0870412095aa80c1df03c60b52a7fd331037d53f62cf85a10761426e13082570cf6426aa7dd0a10be153e619e847aa9ef069c3cd83f6a9eb128c26f54f3867a11c2a78c04902d54e9e66493a71d550d463ed835108f553be3c9918aa6130cdc98454ed8b3e16841d754eb8ec61e82a74c4a3011e137aa73c62b0c761dd2289c0f30a2553963b187a10c56) (ReplayFast.packedGroup 6 0x361c7fd8cf1005602047f484f9093240043358f29054e209cb5756d19a7e045465a4ae1ada2506c3ec819102ce2b8203dc8670fee01eab6ad0f701a55b4e0bb88c8ada35b44255d2850b9a059c5889395274a1d842a084aaada3506c3ec8ae18eee3aa4b6383c315c21dc457356cf97e61ef2b66c45b21215b26b648e5cad970a5478348798c5221e2b64ce85051a34fa9b8d37124f95b1e5be877116d95b160bb91f3243512ae94285cd27d251fc9ca88d50956190c86184fb02ee486ab61c9510ee2259ab60c1e103c60c32b5fcbb70ee22eaa8f9c17323e54d0e0af8165013e022ca9284eb004d42ee33b90bb0d6142569a1909520661c4c81a5343a06e40f438f90429e7b3cf49a293431f213cf678d8f3d05123c2ab5ecf43043a3deab5dc0dd03795ae611a82291df95ade7b9821d1e714c1e12891008c97127429780f3260d15ce29a95e8891300b432584b50ae61224b5ad5eb0d2d5ace16092a4ad630f7c1b756af8ca60a9ca0a56ada71206ec0bfc04302fd5aae21c8474ac47588c46756a98fb64c62b53c44308e15a963ca842d01055a8e19b847a81070d7c0419234a5af4b5c233527ba4f61912b50c5412bed21363c9884cad3f1e4c1af840710994ce622d9262a50b173430c523da47a221240ac855267220548d5858925095a762259262ad37060484856998886498ab4bc177011a42caad7d0471e860a3c7d854318dc61912076c0df01da009a8e4d5af2391404621b827e8fd31fa44504f319e62381c1c78ec69e630e1c1c48e129d17197424c4e498d6e50c271dc4b1090d38de1ca8ebb079a0f4c7444e1b9c9239c21e8c6330d590e561e683d11d1509ae05886b704d5019e89e821700ce16d21c8cb570a5e2d7a1bec015001a02921bdc37b072238dc1c983791c750dee1be837b1e820e0c796437b86f60e54798437d9c3638741be8e209c6f0e4471b83811c8d0e461cb839106fe4042b4ac1191a7d4f567558dcf022e354a9e4d3c927aa0aa41498d54ad27538c02c926302215a46059916101ee200c41e4833906620fcb47c1ff000a09a2b46cec91da611a475541d78bde075aabac65d0d5d4fd62e5861e8127173c8a58027011a136a044c14b028e06f40e0809301124fd2249c555092645c4246881902c655d4a55551b822601cca8d568b883203bc9c4535388864d4aa77c5f729dd57262ac95c901ca496c0e085ed0096140aae4d58d2b915a260ad948cad0f1154931568582ce4d32b41c32913394efe76993bf1d715a0610f82311edd392670a837f1d7138f67248e3d1c460dec7994e3d87220de471e4e499e8639241bf9012acff341425a9030acfb1c6c390907eacf71e6c3ee4413886e104ab3cc6ef2479597e0ef81e104ad5526aa4965e8103193425a808128235044243426584ca444c8815677919e470c9785675acea3ff438c8ff4aceb1c7438d906aace71d941b55671833e05c421581ccab130394ac4556589ce150cab2566f8c9219c425b871f0d2959b6326885d2cd7121c9f6c86110594ab629992ac9ab74fb46ad54c1a98209fab34c6c904fd581e0c8819902ca169c2d681772c0d2e162998b84accf181c0d092fea47b21ac8d58514833710a43c887b7033648f2b32c7d92765598e15a83df2cb60dbc00e94a6acc300fc0fb565f9cba08f473441d38342074a9f6d65f27da0a5c14c8d96a7db597c6c182a327d9597e15282a7053635f26add65f1ab6355c15493ec9ab70a7c6ad565f9e4a358414e8f3caa9308bc11b8ea2934f117c8474413866e104c238453f8a7e269a72bce5707163d92906c5690ada1dea438c5392a9105ee0d0843902f610549a6931b271205a40bf46ff8f121f4a28ac5170a2a1644943454d820615322edc5210b62073a2c9c5332bd2221443886fe8a33072c0e485930b2a17642ed8519241a1eeab2ec65b274a1abab2dc00f001a0f7c15a827f0c760dbab2cc02b0c92595e25a8486acab0ae4a675653822627045ab853b16e159463778eeeac9f462c2c49184ac8310a4b20564d821a49daac1d1d32b0559068d590dd2c8157a643590dd2bd14ebe40d93af2c9721bc2c385168dff184430985d10dfd4ab62fa8610a2c703cc86e886b22c610743e886ed255957ee21494978a66144e8b188850a25450e2fa93fc94db450ca304a6194da2982982c44526094cce2dc9332835b06b4afd5493825e525aa1ec5cf292549be0f0943ca233112488c50e7806a439a924d26f24912e1629e853917094bde97b8502ac930c8457b52a7a54e1f42b23c75909f21d4ab1fc5910f7552ee2fa94bb2ac51e962fa8887231e1e92a3dc77122ed4a2e0cf91ab21ba1e54a3d5051a6fa221c34d81eaa09f1dc45a2504da0a2413c389904c8a2703cc299963f0c2617542e8858703924a2c28946ff8b161bfa438c5d50c211bfe07988710a29180e37f8602a95f52bc44856458dce141ab21c53322c559060e481cb0bb6163ab1fc5330c22458c442563d8e921cf428455178902545ab1dc6e70aa61412aaac1a72aa958e607786e704de0cec20b82da974b14cc5d2547988a24b3a3dcd0dd23561edc3dc85db28f14ce6214885510b222fc8d591c32672163ab1bc2db22520b526adc2a11ab558d63b887a6ac6717d42dc918aac630094009816aac5f054ca78562d8cbe422a8f1d1e3031558662be9618ac57)) (q (ReplayFast.packedGroup 6 0x5732b7dce9305163b0a651c67119455be60db8e00adef330c14a8cb29eb300fc7ac56f5aa1a435c0dc56f38836069c89056f1ade2396c1518e88ade30a441468e60addf0a0484586470cca0a04983802b009243c410c82432d6a0a547738ed72dd639fc33895edabda1a5ab5ace931d223a347399659096a19c4b5a56ed871e3a52b75cee7096a3b5ab74ce9105223b02b73d6e71d260a4476156e785520a5474456e5adca34f41418d38adcb0a641438e5aadc70a1c74456e19a860a1469e56df895a028ab6dd6db1d0d5b761f0876906dd5b6e70083831d295b661c78ea8ad9f3a641c18ea8ad8b5b1415082951d095b1674982871d495ab669f8d4d051234f2b50c79308065a7e2de953aad1f10a43dc56839dbe3b743898ee08a2b207c46f881b10de03cc37785148b1f235c40b87950b1e46328c3d18703b121b643680a3007606e2b2bce9d08de3aeaabfd28f0bde4a32aabd2550b6948ee214928b080648ea0cbc1670b92065aa92c35501320502a43c49d0a5e145a91ed23d25e14d7e0b385c922fd04a6064812898e31c5c3908c70a50f4a1ca43527987da49e2953d35f254d53ee2a08502a96700fc0c854458e1a5a829c4c10121794e0e0ba90bd05de498a8c5c5f70b76462a9a1d41b00d21f7a965d1b3118a233c86e91c3231a162cab152b1833e467294ed38302fe4e22914c1a1082a10e4b564fc39f8606628acd59f0a0d413e0f281e107553fa632696569be319cc35c968e9143448c87f90e10c4a2282651c1ff11061a4a572cca3096a37c2570c4b51e8d232e04f90b2911f4afc17d936890ef43b4360885104fd151e2bf856484bb10942108b0e831b0dcc80c41318f8217c2034c35f15c2151c034941b0fb218140c68131081a3b1c20d83c305023b1c44782af05820b1c7788e951cde354435b96af016245620c6c605034e1e6c97f806928361f64a0587d52aae4a142e6855110ee1144483825d031a232a570c54728160d7c03492850c0a27a42a08131174e4ce455780f31b9a0bbc1798ed1084a1084594954f16a1151ea0585cd0eda2c4486a835f00d20c54a0d87d90faa4a142a885412672209c2a381a715c20ffc56545478eda2c4443b854707fa06f407784f106ba0ffc4838acb119718143cd88cb0be1151e3b68b1121aa5b0c18a860515c21e6caab8451120e097446585f1031b13ac8c9818d0a8d2b865658421033e52240798ba70ee22e6a565d04f16a104c62e68777271e059c0988643272929e61ff840d14f1264e35b80b101a6441c13448cb88a21e6c2d29625259e0b9c1fd425d83ca078c1fd418d82ca063412e8fc290ef06540dc81bb0b4e4a723d3c56d06dd0d7ea05924506bd12ae215969e86bf1734a0d87d909561f5494286050a8225044a28b7716fa2d6c0988b6d0bee16ec1af815b0aee21dc46587a723662be44598b3686bf0d7c0ca47bd8d1e3baa1afc5a702f20d7c0d381b9253a06ea098c5cd026112ae3b68b112d8d0d7e58b8b6316fa272459b8793080e0d7c99c8a8501e610acb38819f248d064e0bc944482634fa40b392cb0956125ca5096c5032501a6a05813100d24a14a0d87d90faa150499c87bc91cf056cad048b3834e55fa3dec9c9150a2ddc5be8b6306420c9c0798af9159a4c744838b37162e1e4c203819f2ce210ac1af92468647059c2558190826301a4a05832328361f540988329120e49ca191c32328361f5499c8b0700d2506c3ea8131263a241c5a58aa9164e465c5db44ed8f8a0c32191c069063a0c7ca0d87d52816278a18dc31d11cd04c6098968315c904c6192832313c502064598af901022b2c190899281030c6418d89c680d3020494284ed00d204c427887bc826302d409894fa8f7b01a404092b1036218149658fe928365b64b6187c10f7e0c3cb6080b9232501a604092b103621734302941b250a05dc2788ae117e61ef42f8922900d252ca570c0652d9d13b62e68ae109da49860bb854781160662276c5cd01024b2c7f492850a8e4ac40db96c328361f64b6387d515c24d0c93084ed2c0e1f048e45343836e18149a195252392464c3e287c1016a149c2d180b6a56317349588194a9f74ce408852b181024b2c7f496c329f617bc95881baa9f72b84302808125963fa4b61941b0faa03ac8f992452a494b2e94284fb27d14ac60408ae128361f643ea85cd0c0a06dc0c892cb032a025404f81732a4a5b1401380db23754a7630280ef09e24a72914c6050f823f3627885f08103020425587772562020425587771d52506c3ea8fcd01022b849a1815f013e549404a808b216a06342e694fb17e618142f887bd0f82428491454fb8c0a486cb1294faadb32fcc2f8521b86ee3a627e6d41b0faa2b8404084ab013e025404581b91f9a549490d4fcd8eee190486b96c31c660dd47e656d7834e06e2958d6c31d5149ce1db89b084c33aa474c83811cb902062e692b1250a1544a0d87d5010209849398b1084c309847f4c7771d510986570941b0fb25b1c483882704c233c61db8b2884c31dc45918425232e3a742288b448103506c3ea8ae1250a15449308541281608643ec8187032205940b380812da236fc3bb8ea92d8e3a8c69f82611969209e55787711541098601582612b763a7c25a966d1cea018c1828301040e4ad48e48111259e1f4c20d802103de474a040c77721aa) (q (ReplayFast.packedGroup 6 0x221444388490b2d59862fa84030f2610840cf918d102e212c2cbd18f07ae0ddc37c416f82de165c91a55ed8f2a1bbc3db55cd88fe120c28055438c02069c97f553b8b7a1034a9d54b98f222302a49c5c90b01509e30381ab25fd3e1e9db83751f0d50461299660a81f5734b7d53c78bce17842da4b4f88422d3a372c6e5297120ee219883b04d901ee35a807aa74744848e55241a166173c920539b86e2406a9adc2b507be529a9acc6b7281d4cce08b8de8a53717d4b3b92eea49f5ba46a5523d822e320a1a8c41906a145363b893328353558c2c491de80cf110c1cc86070202493c9ad9359068645342f481a90b4216cc03386330d0209fc187514d8202493c9ad834306120c440d4914ca41f14c4377923ca3d70efc50a51478ce20992870cbc5241d42762f685009fd317343ed861a9c1714d47054e8da35621ac377853527353a069228afc9c774eec7574e0b885214620e7c1750202073a28cc6ef0a2a03cc28c4dff878a2be26ded1ff15ed351e9d1933c97db39f411b8e58917710f423c489f80623fa242fc44107652016b5c8cd890071554282472d84623962244c56f0ad217a498d43e1888647aa055c447260a02ac2f7929a83f318d4357412f81e657a4aa140f78cb21cb437540f580ae438407a88031061002636681f901ee5bec1408489083604bc14a8d39001239940da8bed17d620141f09150900b07e407b86cd2df604bc14a8d39036e37f4348c3751cbd12260fc80f70d9a5bec09782891d1a397207bc009025e0a5407b941d1a8e0a04022933d1db206dc1c78e0a81ef002409782930d9a0a04b7388bb1d7900b60c4802d00fd01ee38a86730a1e03dc37988531009002600481f90d2239a4244885e80a7014c0188651096238ec08e807a90bf37f41ba8e5f22822202244c1f90d2204bc14a8d39036e1222348c009091204bc14a86911a9606dc1408045267a3bac1c78e0c8d2304bc14a86cd050214fc98396ac8a7f0a046de4009891204bc14a828903f214fc25a80090d2206dc69c46918d2206dc69f4691ad6606dc64140378b924712004c53f096a1224097828903f200246fe8ca72d66380a004c1f9025e0a540048d390a7e12d4657803b095e0a2472e8691006e12b4328888106ea397c3b287770ae232bcb07848b0152028c42f82192d260164891867121c236ea440c38f1cdd002629f84b5091204bc14486cd00120e3c75496b3198d1a4609c813d197d14fe244812f052a0a240fc8dff0a7e39740f88d3e8a7f37fc244853f03e204bc2448dff0a7e194414a86cd0502002487896b31aa201246418d25228e217c4329123113e217469d82ed1a9e1c4c33786908a7f1224097829503f234e429f8e591d020bac6dd82ed1cda1944243866f0e261adc42f88810de2427473887b10a1e11bc3ef874f1ccd3a362378e708a7f07e429f8e73195d14fe74681f9025e0a5469c8dff091204e429f517f807604e405a949305e65784a08453f852a34e401d86710d121214115966d21c236ec05a949300b2538c2e781b722fe14fc0884e8d83f204bc14a8d3909123a0601b96ea9bff1224097829503f237fc01880372dda3a0414a824f1d193a0614a8289284e32d26ffc489025e0a5414481f9050237fc72e8d3f008a4f1a6ffd5ed0ce21224097829505025ad41218d3b008a4cf4740838f1bfd5ad60fc95ed0ce219bcb5a56ef836e380ab76cd392dd706dc6fe4dff836e37fab5ace5905da39b2b49d6931962090c65756938492093c72c566d8ca259aaaf6c2190ca257b2addc89f0d2d509e1408e5d1a7e00fc9e3d33d036e3aa41c78e029d1b0a046578c83008a4cf40db8cc7071e329a244c12f05120a4c0fc86cd2df63a6c244824f04a2090c65c8ec11cf239ce25a80312cd9122636681f909125bea34cc045050243c2097c1f91cb61b34140812f00123a548788049284d122614093c72dcd04be0fc8e5b0d9a002409796931d1104be10c95bb1d1a19440fc8e5b0d9a0a040978009260e5acc1218e951d2232cc73986712d6a1224b7c8d3c825f07e472d95bb1d1a194409784ad04321b3414096c51d0a5ab4022933d1d2a442432f8e910e421a6444d88612df2451e01b9146ab7707e472d941d85021b12097c1f91cb60a0409786c51d1904be36681f91cb604bca0e95bb1d120024b49c3891d2956ee659848500123a54a1396ef036e34f2a13c38f1c01507636696c52d5a3a1414f8e89036e380414081f91cb61b34b6296ad008a4cf4b764dbd8cbe4422097c1f91cb61b34140803f28ba3a44324941d2d8a3a14b568721053e3a2499e8e952cb208641228e730ce21a4c44c889b22462184a138dbd025e01640518b11036e56ec700912f1d19596614094e1807e43c2a0ec1f91cb64a9614092a4a8230bbcb4951f9844219c402b941c84034fe412a84d1162202a20fcc28f054e34f436695cd07165be20a6c24b23f1002614090e9267e19a499e9109043200a4026803f28225b14b7b9307048659647498e0f1dae5bac77394e11cfe0774058847d0ce2015403f87f122460024100814d073207e475a5659852a38047468e911ce612d4b2c818900aa1fde43387f700fd504610c82811a4a5ab46a68d4719064c1c12186511a9634ec25a80550312504403f56e7adce350c69e82931a995bee72d8e6b05263982ae6d6fb054a) (ReplayFast.packedGroup 6 0x422c6944fd99fb24bbc6b582931af94bbe15482951f213f666c18f9905223f626b0cd6105320a841438f109ac335546b082831ae93556144829b1aa949b614c82a1184506361c6818c81a7226444d91230ff649b400080d2a5db10348cc52ab8cc24832950c5690be13e367c6907d045a3452889ce2107b63e1a723c3c51485388671094191c3a0e347234e21a8320e141c48e2084cf07ec8898266a50f1ae494352958d7202c4943d435222609a21f4c3eb07d101ee02b80af00f5453e3c2914ea4cf5b94b644d0b896a342a40ac429102949363cd95de9ed7561c7b541d9807207622fdc5c30bf5492e20a96aa892704c42494ee98cae3ba2724c2891c9144ce15c9132a47f596c9ad40f78d7603da918c76124d5467e1619472a33b0af4ad150b185a242c28bad23f0155446eb6095f08aeb16e42ba4f7fad824bb27b6d04f22353dae22b952c9e4717dc9774f018f16467a77dc5ed25412c362148b0c9dd300e42454dcd833e17d420195be9a6b08441d941d98cae4db40ec4d2d8b9a1f9a64dc29b054234e2572c61b0ac925ae4b58ae51e42089c7a74ae58442086c7f6496b9efe3dac1198efe89c7138c10e822304563c8a271c4e3045e08dc7b644e39df608f4780402183c6003401080bf09c507ce0f990f10c56003413f494b9a6a0ddc69649159dd2245438b871b1dcd245675287131d45240677b8dcf0a1e3b9246fcef71dca1c5477947a58c5a492a3bcd06b20e21c4c83945fb8a5e17ea31bc0ef0dd5146629a85188a2b14d428a461180123a92289c0f12aa10eb6398872f1b5a045c7fa41c98f0207221afc6ef0f021eca0e4c6ef250d070e347923081cf11fc24194848157039c05589370c7a18bca45947d11661baa073c0ab126e07240e1963f082a039c0d38025263507260e180ab126e039c47e89452a861e3c4b3963f2a7625420e1c0ab126e070c48681c901e249320e4c1c3121a039c4a580ab126e259c47e895911d614cc2fa9267110a07244b592ab12c20f144a28345082a5a9a0e4c79b284d070e073894b015624dc010801b0386044447588fd12b20d7c37680f30a6607244a285131b9e10943f387e12b0e24aa1afc16d01e614cc9d795da839323ac2c988eb11fa06744b580f30dde258421b8345061e09bc49281c92a6a427c49541c991fa23ac009801b122a02840388319193506760d386050f364bfa073c8eb015624dc4a5847f004a039c48680f3033a256429993e912a24bc444290dd2bd2590c376841d039224ac21893e712d62514a3c841528e245ca0e4c6ed2a9e25ac377842912c2532c4a2419d929623ac073890d01e6006c01081110c8218bcb1f87732d863732073c0ab126e039c8ba895881cf02ac49b80e7240a25aa073c0ab126e52444a281750c0e1ec4073892b0c6e109c2db83ad12cd039e055969d126d02ae073894b12ce06744ac85f503920d7c48691fd1256518c47580ab0a66237c4b5435f839206744ac896701ce252c0cf85f506be23f48c1919d12d610ac572435f88fe4fa4480929b12a107264a5819d12b225844b385310bea1e4c3088887231e4ff449280ef2c521b343d2419d81ce117c1e5894b0c7a19042b586010ef23fa41af928512c225ac3d094830ab2599c0ce88eb121a03cc9db842f03912b9691c892a920314cc29588eb27b62522055c7d7015523be37695dc8ef358fc1e58641004a0dbc3bc96312d8621c675b83751c25192e7d78f9b052e3c4a28bcfa91f2a0a5c786413181ca51d2073c13112b2252c07385330a6223aca45896081cf04c44ac80e72c8a254494d896682634914073c517026225144b0894b08fe120c4ac894912ce14c49f98793080617d4443918f0f564ff436689252c52140407385648a2f18041e5856b0c96145c0d094828a2f04c44b0864b128a252c4a4896b121a127429696610dde236c46e886f22f6145c94f80f311fa502c475464b929204c44a2864b103711fc24180e52909202e7b08db7051a3f12325c0690026006c051864b23de116c47e88eb00e632ec20f892a8c9701a44a5963f290223f448688eb237a206c405816d033e1084297807301e6192c94a812b0e362582098c9451296008400d81311292522c43888ef022201a447e963f2902004c00d8069014611fc475890d0a5e01cc0b680f30aae2b9494a48ef8faa4eb2438c641079618f43d0966728ee2494475896b12ce243418e923a826304c44a445d783020752098c94512b2522ca3b9693124a10041e5863d004251dc13f894b0a5616fc3098891101a221c8c7888510d6008400d80092dd204c4078811128124ce42eb85d10f5623bc480831d10e104c63808605090615acb7595cd2c523b0c3a78130add71c04302847f090615ac3a187450a063afc098c30f036a04c2b74c0091dca3a5c779874709fa3aacb5ac2871aa55a4e1e594770fc22494200841b1d9159de7d88fdf0512411ab22c5c728fd523ea47933f1e0558fe2e2947ea8ef11fc24180ef2c894eb69d6861a83af11648b5818103ad3abe8fe8b26872b3aec1ca8eaea76f03cc3ca8535103d4b6e0cf92da9f0f3e1c1bb93b6a8eb11fc241947491770d0c45d4473888a11ca9e4d47727914b1e0d985f091bf4b1c91a481f903e237c40d886f0dde10bcb1f8516a20f441c617566d8f42599ab30c4232bd9165eb30858b2ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x46da93dd0b724f505860b094a4ae3714840555719a2421baab8bc44920195c561e289faae270c7450a538581564e12b88c68f15d15c3e1ee83df075d2ae61db83c315715c361538d42ae1705dc0428198a65b14d43778e8d26595c262a0877cabef043cafb5243a48615da0a6c65902995c1e3b88bb2ae0b1a3c25f54238dd2508a3e8c54124a11cee3c4879b089a1cea229ceab08c63b4a1fdc7e70fa106ae22981ab07f55c0e16b931f05b546468c89562a36f1c3405591b6ae03026c0a2560b8aae582a095c0730a5e04aab64c6e70ea93ba6774905cad8b3bcc1658d52ac973624691811f1b5958263908edcabe317ac2f683f48f77067c3ca842f0f7555c638c8fd6a42b0d2490a50af8bea1e4c20390aea45b4a2c44296090b1616249165335813655c2970d33525c153162f58502a95f0bfc0a2535d8a661e042138e8d26ba1bbc44288db2c965822a18c6dd2861508629380aaa6c71b8413982daa68b13ec16f4083885e067c3ca840701054cd619494ae9b5f36bc99a8f3b0552357a99ac2a5054e36526d7cdaf1eae0a8c81d5187885e57b20bdc17b082a10e4ad64ee9a30e3ba289bc63f0c6244da98fc04503ed0dee0f281df06f53cce1e283c3140d365e8038f65046234526bace951cde0a0c75445178a2e365c1458d749b2f365c79c418d9e663c6414d818c9e670dcc1bb93c29e5f57c4799838d20393c666ac8f1905423cba0fcc62d03f14826784911d86ea30ea7c9c28b1f253f6602a867126c53eb688e94209e7b16742cf86869e4b3e5c6c082911fad3c46143829d1f553c1e25a882a9b2f145c1428f209aeb3ea41418fd4987f30fc6ba828b052e3a126bace5d050a396a61fce611d120a0c74d4c37a98a30dc9048fde986f4c7c1428f2a8a3f1204241851f015530d679e8c35186e0a1414f8f10986f3c941498f06986b3cf49a282a5266930c605c827e97b702e48084bd58e0602ac6184bd197a230fc5ea829118692f465ed8c37053a2f425edc287050a2f6a6b7cfd91ade35d41438d969aeb35bc7d6829d1ae935be14f82a1051235ba61dd6c52d9230ec70c56ff8c861e1401383650ed5570ea9183b302a64b126b0c0091d2635847524e9380123a4a6b0c2831cd5326e6b08c9b1cd60a646a64d619cba570c69f4c559ac231527c7c2871c5f38bc1bb8e329c6300fc12290f09a670a847c74d2b9a560a1c14a8e309a5734ac1448d32adf7422c316950cad974994b2d910a9f33351c8e24d6b85060a646bc4d57adf63caa62acf9918aa0a9cb654c559aae0a3c6b54c3bad8a0a2470f4c25984a2f3c61d829b06e6315261dc37318753096b7f8c15984a0a8460a56ff86e60a9c62a52478f2a067c2179247253d5bf6b3485f0a807500c1c583731c5d500ea018e18adf73e7c1468d88adf3400c1538d88adef309c3d396ed86ee305ab75cd671e560a1c78b56c984c60a0cb644e579cae5ba61c6838f1c454996315862d24ca09fa9bdc247220134369bd8d0cadcb0dac1b4863b003a09fab64c38b1c4a0a3c71856c59c52389414d8e16ad830a1c1448d372d5b4cc472a56ab862a049c08d8d20ad4f0c549e0829b053236dab49cee71dae12bc76f566784e20b62a6cc1a707ed1c26384878728f12fb65f6822b043a39a2763c5410c391cae29e872a8ec31e5c3b087d29c6f4ecca0d816a9c0f0dc47039025106a47a2703ce3706e30dc475694d9070a0e2472f95ab1d6d0dc61b9837706e20dd47638e612b56381aa6ccead070e3812996c8b50e4d455e1f8915707ed47a68f48e610716381a8f4c385070e37f2812d1e907120e147374e879cce0dcc7594e379c6e3cc487a800f299138de024950d0c5a449a1cac3951c6e53641e78e86a01314f49964e3f9e6a40241c6838b204a20d471f50099e6a0dcc80454b18ee23be2502d4b1140959860398cba812302440c856458fbe1872ae9d5dd2bb51eee28f85210dda03c4ae987baab1f0d6cac756438f360fea7cccd611e4a3e641468d8290b3119c42a8859035346ac8e181a8862f0c7418b899c84bb0974534841f14ed58c638a871d1d4957c61b983771ec954261f99508abd35b14b5654478e26511aaefc651006a121aaeed5dd023e049c64a55dd996a04746df55db9d4232fc0908d488e771f4c39d87ccab9b19941628f5909f20b1488290ef04a21382adfc64f04724212ad1c28d0522306a415c22d10554a1e058821f051a4a1a415c02b105556460048d4d1d260a3473555438cbe094435553878cca0b3c84547998f2e1e648db9386aa5b3884a869322a9b338dc7564fb1a04e3ec480954cb83c2078c1854fb187a63ec2a45d197164d42be857860ca90b56943a994838cba196c8e2548187762ca2a3ec00f0149403610183b49f673ecc80654758ee22c8aa39c04903ed1e9e2b787a6a88717a40dc543b8eaa1f8aa13c2fb0fa547ae1508c62941b47ac50644c98bca15a488284c90a0915ae0f1856d0ad61b043328644a8331e8c63e54098ce6440a429c6b9285e1c6c337883f10a61bc29f3c23d2885219ea1d883c9003219c40080d4a7b7169c2cc8198a76f168c2cc84df09f613829d7c64f044219c434a53ad895a02a2863c56d0ad2431a9b6c77116054d6e01d856b0ade02d4ac852ff8b32536203dc11900f54bc6339942b25df56dc3794d97850a365a694c2810512) (ReplayFast.packedGroup 6 0x52c901d5950b3e480aa22c3291442067c21094892ada03c4a228a368ae7285451b85350ae55b46b89845f1f5e5d641e28975083603bcb8a897b06520ff4510819f08425224ab696d12e5e28da4bac97b248a117c3ef84172ede28544ba9715146e15ce4d3954f0dda51bc2b988b4aeb33ebcbac8faf1c8d5dbe0d384e70a8255ac9c696450f7e4bfabb6c6ef0a6a51babb4c7b10fbd21d643a8f22ac871144b21575988be4d0a4a6d2bf021e2532b89d72308be3ebc9a14427884e10a4535560b8502106a5c4d2451711480e1799478969f05b45a740df89d6037cb054faf9f5e1f6c9019237aeca28aa901cfaf0fb61f545bf8b7d0aae480c8718b6ca4071e441fe969e9f5f5d943ea8faf23db0f145234fafaeca3eba74fccb51d3e12d47514fafaeb25da491b97692eb23ebc2ab8dd921c6068492f97592e260efc74591ed24062bba8f6d1ed24062c72b89c3bf240626c27d7c97b0aae438c6ec925f034228ec3bb8e8b1f5e5c4c7545769aece5d64bb4976b8aae438abb4d7690ac64862bb4d769078a2342a3dc0f3168523461fe89fb147617dca3d8429118a2344945885b1442561420b8a14aed31e444bd953b13b55d9eb9197658aae4a12adcc7932d3d48de2b192369d1703bc37385090372012c8828e8b2b7147b618e91eca48717dc9214d1b8246346abacc7d50fb61d3cbac928516fa438c5b68b7f0f220ff4b4f8a2aaeb31d3c94283411e65462684885a10c3137668c486189a330024661487f90fe35c408e8d1890ff04540918dd88a9326542a489968d5f12b4357475f8ebe21fa67dd75919f552162cf9484aec35d84644576382aa0da267dd03319f612d4814576199c20a34666571b9ad236546448e731b2156c61438d9289031204241971aa61b005498655a3983630f414c8bd89afb56c46738d7d02463f5256dcbef2b462f6256acf3b1b2a0a347d5499b93362b6c29c95d715a95d76b788d42ae9b03748c992bca5df0a9c6cd4ddba5de376c67355b7aeba32e2a8dd74d2b6d1bc635a86f0a4ff1924a8d86b724fd436e24690daaebf01cc65c4ddb9bb63f529d7d3af1d355d766a181151b855ae638b911e9193016c464437d89960df23e3ccb91a86048c75f46c38d8619f43e3870ea97b49dc2b254b785ce0b8ca5e975ca88f04e401d94b6900b2014b5c821d199922a64549446aeb35d6481584b719f15d6625784b119f940eebaf903a99ff333467f828f19c15d5ebac903490533ccc1e38a2a8c9f19c43278693105250527bbd7571eed5d7e79d828f1f555d76b3487ceaeb740d479c82a71b255d667d4828f1e715d5e77e828f1ecd5d5625a91f8aea319c434955b7ab6e35f26edc11d1bb556c6ad89750aaaf181caab50bda4aa42f29f6d3ed091556c609381211b254f469508776a5df4bbc67d811f193d4ebe9d78dc2a24b230c1d840d5ae1216749e840d1808a0134283400381a2000c06a493d822256c4892431b863624f2ba9c02b00f95d46644974f824a32faba6d74d1912045c64f574d8236048468e56d582da01cc900566b834605aaad8c061022151460938ebe9be343fc6f8511fa23e56c29d7c11b19714c4e33786731ee94bbe093811b1bc9452633992ef286922660f190b72cd11fa635b82950fd1195e32b8039043e0154258966b28491a5634a882528291a560199148890f19c434a88991136448c43081ff0002121a988c28101ed20ce35b824da62220ca09dc05d049a04ea017c02f287e4c4a7d6c7251f59208e119864f0ce24ebc44c889b2246208c0ff8001210904ee01d813b28a150b6389942c9eb319941628f58abbf00d4b6a8486900300d415088012bbd505e0919416ae970a04a6757218ee22c22b3fc0af022a0332651ca3d077e2c921aec28106b92deeb3f9040962b2ccc58a919716e92d3e0cf972082af055c2f84aad955a328c5a78b7a955b2a0c556842314e9328e214842f16692ce621784291671163e3248ca287b3163c0cf83d8ae8b5d14781574986425d1e2179656ae8b13e487151658c5a4592364c6c90f415d0e74a8ea9050e3542ba0c0091ddd5cfe0048e0eae7b0024761573b89d243b480895f0ae730a64730570d9d865c347305737ab4a5c62b9ac7912d3d53861128f04a1e35384878804903215cce43a92ba9a8f17243628d47006d34d63c58d349f5f1dc45224f3f9e7e36641468faeaa530eec59545838b9254a42c15731a81627a2b97c2c9058e1f4213bd0b704ed5cb63c8879316a51e162e481792c1e160c3c28765075d5cae3b88bbaa733110c9a9810f273156de67381151bb51bc633981ff2b6e1bc2975c28105060a1c73092eb1a8559be006966eaaf31734abc566f89d64b0213bc27707ed37362108dccab7f1034584417ba92205ea9c8c51f2721511e32494469aab0a846aa485f8f12217aa8dc22d2cdd06ae3cd81aaa62700bcadf51f3895a546a2bac5f30ae90eb639983ac903f1e5440f40f58b5a47ca059c0b301e947e632791f88b1f10bc2c7488f83c6223a91ed3132da2046c91e55298eca583a978c50f25e1329608b8ca4a907520ca94572988ae4452b93c6c5291d5c9622d8704ae470f1452254219fc6045c6f747998902120ca1047058f321c12b90c421103956761ed91bea42f485cace4b2d884a2cb2b8fd1b728f147d629d91f4909b0dd4426571da3a2)) (q (ReplayFast.packedGroup 6 0x1ecc9a188cd0fbe04bc35991e701ca1564073958d12ea167c2d0933b007a494c9ee90d1134e28be22b900c92eb039492b8a2f0bda002c96048cd919a01a44ba8a89878a25ea4bacb1b078a2a6454488cd00d21ecc1fe8975288a27ea58dc3c5119a01a45224a99919a01a43d98e46951323348e38069134d233646887b3aeca1f548f688cd0f66158c87181930d662a2420d80e306a6431437392c31d152a263d98563250a064c1a3908f0f66158c94290e30c321acc09785a10b3e03940d381470372016401e932f2e2e4f72517d2570bda497400892c0927b09c4a4f48d183261f7a466c1932ed122d6a2a830e8f671ec40c987df2eca064c3d887df0f665c8c1e2897b2ed623423d9c12f0036064c3d887b2903f016c02f90c28f67497c3ef401b83421ecc00d886c8f670684436930d0016006402c90bc8b6f14d48be45158a020b4c28141938fb6064c5db85150326105420c846b07fa1f6c3ec8bb916965b4452191fd2e6a2aa4ae28bab2e4e4eec923451586461ddc3ed81932d7e11ac93184150fb2571476841938fb2064c5dd8193083210543ed87d908de11ac097860107fa5cb428a8a472d3e2ebcac685c52e4e491445a4515a50a498c2948ab106461454a0589ea8a2b2c2c1908b53175e1ddcb9596351fc2233421588b916564914af3915d2e222e520c9c515025e11ac0c987b30226105423783fd16a22abc0cf96a516525cc4522816d16a210bc3598b930ab20394bb98147174e03c4296881e8a2b14542db81928f67074c09a91888b6f206cac6846f08d604bc1fe855923ce03940a385b700b21ecc51d894f07764974591925729da238601e932e8f6703943c895a12e6a056c47d925d24ad1456a058193883210543ed87d908d60ff40c98b090a2a29141dd8b2923fa5d2228ac46b24c610640c98b09082a11bc09783fd16a227a45578321085e067cb528b29244252340bc877702be548c7f08e31071a3c720c9c46b08de064c20c8415025e0ff43ed87d90c02491447087b30a2a1714b9388b48a2b28ec28a83bb2ee62c8a470c1a12122016c43647b38ae25cd4ae84193883210541fe81928eff0c8486a4193a50a14a493185cd2ad6064c1918b4513b62e6c5818aa106421b4c217932c83271734ab592450bee238436981931bba26f453b8b43118a03ccb3c4193a7fa231446691ab1172064c3d9898c832748d4217918723be2c843bf915d032523863c88e81256a5a248c548b591aa15a405480a32552016ca4147b3aeda2a62097c12f11c23ebc2ac80e52136480cb2245d1945e2ce42e8893c8b2316445448b6716de03cc29a96352d3e4abc46245918b2214d4bac45d196762c6c59c87b711ba45ec2e88a7d253e2cba2e8d72f14fe4b6c59845918f221b4c58d946f116a22dc43591ab231e1ecc6ee85910ba217dc2888b5c94c703cc531416f8bfa05ba49ecb81150e14645b2412fa48a23849478faf0c020ff45bb89c916b614ec097841701de4d0c3ef8b7d211e28ac8e3878900e656e45428cbf0ad217142a08b630bf603cc0ad8c950372069449e412f91c24a3c7d78b77139249145ad853b15f20c84a44976f26861f7c5b1908f14564684aa78073150a1bb4097548988362386237909b11c14ad652f921995ee020c577509b8ab24862470c46b11c25a6c7d7841508de1f6420c92b5248a426c4f18b8f2b8a598284dc46b11c25a6c7d7841508de1f6420c92b5248a0ff4a94909b13d25224557552993d62e545858073064232d284dc3fd08d610543ec84191f5e11bc95a88e12d365dcca949727078e426cae7899ca1373ebc235841508de1f6420c92b507fa2384b4d83c72ee654a4b9392452912297cab6909b14a15226aca807329125d1c59e5595997632d42179648aa535cb428a969f175d1456b9a89db168a2e6c28a8aa091c33ebc235841508de1f6420c92b511c24914a9496d12b2a5202b68d6d1164d56561fe959507760f1cb938b1d13622bbc55d807321370c84369909b2e8a33baacac3bb2e6a2c8a95ac8e1256a1714ab597752d36215e521897b148e28545228a3710ae5654bb85775948625ec5238a21142a291450c8a372b2a10b4bb852b5a56a5a6cae8484d8bee2132bb9d56b271a16742cf85a1244a42faae8c7771486291451d88572b2a1dc47f052b58eee290c5238a21148a286451d95950ee210b47f048e1a48a18042e6928524c657440c892b5033255ac0db81b302ca169c055977321da13bc2758fc3127a077c91e8c5511c15dce2f8950f09325c642835749976e2d444f48aaf2e922eea901d203028556e659b95b916d95dc6369932c96371bbc58d5759ae6a2d72b9bc5e922bd50ce65a8ea304723972568ce9d1a8a048465d4abf949a2b4455f45158a2a4b6a80ac13d20292c6e5128b5d2e6a2d92586cb0d28662c6ab89ca8708622c62a1bc5692e6d207e0cf881f039928be5c08b6f2e5e28ba59cd713286e5cbc59c8a86ae5f2cecb4f543794fe10bc5984b0d961a50dab89ca1f085e27cab68c3bb148557165dc8b4b085e2aa242bc85713f556564bd8321142952261909488aadb2a44039898ca86f50dc5314857948e10bc510481d8da60c7cae2881d0baa215aa44c0731d01480e90191e6a51f52240d0845f1f5e1f7c9a1928f134d522622f8faf2686117c7d796d10fbe479c2ac80e50286) (ReplayFast.packedGroup 6 0x2cac558926916a5447e077920327e10dfe1bf8a44861f0c3c5928bb315464c748c8430f8692447c1a4931d083217d41bf85c1264e558c4428887111243748c78813242a26c45348b0f033e518496d91b3080e071420e8b210eda480419b80f10e1a46b4036951b056e0c3a90ac349263a0eec1bfca1906fe27ea901c6e7258547ce07795670dce51dc0e0950122b2494c02590b4a237446c5574349a2ae10648f3834908f6480c8f987dd01de559c37394772a0242d48ac82df2d2e4412901c41902ce55ba8f9c419242a479a223c44724c5479e20984191c0d478eb838ba891b32d4446c8b28a3af1c7c7eb51ada64646fc710414f829e16d28d3c08f29a109de0d790b72272009c1fa836704ed46468cb8b46a30f0f044d8517d9eb608d468844738fb211ca7f0c53b1fc1458e3cd913907ed04a60788128a2af1064074914382ca070288fd48114891f6e3ed93b291b32abc46c8bba81131554044501782be485a7dbd1bf269e0da21bdd52f06f534267db9016847f17b428182d10a0108c6a198231195e08fc734421b8436447cb4094e099bf3f8c68481211b49086e88f8cd70436337a88fccf32d023caa13ac4f9268906be0d7801d04e9223607793f12c6e012416a466d89f619b2118d433046608c4660417b911a05ec2d0947ea237589c522436d86da4c8a86fc5c102da478c9be40fb81f60364138949aa1a30a847ea50c58d761c3a586c60f110a2c3494580bb161d2c3653b8b0d14d1403657793011615402600b947c8e5314f419380750d1e1ca49fd84bc9fe30c9c3944fe1864e4be27ecc38d1bf9070e03a81c29f5f01d4b824f7fa0a60f3c7df4f1d8a662d82394c60b0a6e1a3c3944ec7a77a3ae21cdceb907363a0a6d8c7131fe1324664882411b613a366648eab0242354a745c59f0f064e5213ac27522ad193e110864e9ad7089488f4d57844a5ae2414c21910513556275973a973712c4a0b48238506208a240c2a11735038624080e08b230d142c84573856215ca694c02b2cfd3296324942c8413060c1044c9d814e1f9a64bc249288d325605381ba831b0c540c64c938f32446a5d6c7991efd2e9e1168fd8973734a46aa4b6fa5565bca5a1c18723e52cee0538e9a96731904b7f4b31821e02ac95f479f8f3e4b72033c34f06aa019a58dd657073a39e23dac4290f69174e21485d2961b46b491a4a9f8d9217c254cc28124ce541464d4a7588de499a530d6a72df24f02517c1a91bb927e6237968c934f355c6b596ea835323140d488ce91df35e41538f16902b0c7442c47b588ce174e42a881521ba46ac2ea85d30f6923462dc885687af0f5c2c583770d6523362dc83fd0d65215e2fa91908d6717d442b41d18d6607440554857ac464e02408c45924c5175e22c85d6900f17d480491428f5b3a5c2378e848ba3002477945918e021114a6587d70e02111497e94850e0915ce05c94b686ff465c51041d18e1a54e20c9cc9719260dfc64e415d93f229d4b508a9e8257329464840e78442337a06ad1a11651029e053941b014e4d5406a96a901ce25ec05393b321aa276c20c841507fa27a42fb89e3137a26a40f5879302b9039e05380d50c3a150429493b308321054b54861707fa064c8eb80e71486291451d8a33146e27ec5108a150bee1dc407987930da61eb446290dd10d659c4a4388ef1431039e8eb80a72766186c2cf841903a204ac073415d8da64ca2095c15d02da15cc0398811173604ac5814573970e2e2c8b1887303d505763bb88272ada2a84663815d2afa384a095c3210255039e8eb80a727662eb40ae80e683a3475c9d98bab15522e844038b8e8327029c06a861d0a82186c2d08419082a5aa40c993a910ad064e05380d52d52185c053861b0b424ecc20c841503264ea405393b30eee0ff477c882703a24db4190968d1d562b2c2178b95067a47ca0e8cb0906425a345a8842f177503560e880d51391074654480d581aa164451540d5919a16441fe81d10ba2035452289fb288a105c2b945d1814e186c0d085a124650746466859103a223442e88a3691a327ec7058a4683a323342c880a70c3a186c0d085410b42074451b83fd083a0ca4233841d10aa3a3452348cd8b22233452146b388ae1c122c8c9a7078a029c30b8a6100e617442c88a2f0eee5b1c68a80a9261a504c6fd908f243e106c077833511a236e22e8c0a71d8d164605386b3078a269c5be83fd0b224ecc2e8459187fa105c57c8a2f0b2129860538a60934f029c30d85c5134e0f1454c80730eee5b1c68a4a99814e0f14530c61716b528be05393b281ab029c06a48d59bf6234608b9006825703cc2979163025523360539318900f05742fd47b394c22c32095c80702551ace053861d0aae186c2e28193ad7e4d22097c16d00e62042073cb93174e17ec55740d58e1a0352053c0a703261ecc07380691455039e46880a70f66064c91b40a7919a23543598187032604bc8f380e52b1a1564073859f0b4225d401e932f24a6029c517908e919b235446687b303260ff4ac68a989097212c8d348d59636061c0c9812f0fbe2cc42e288d5248a028c40f8789211d2cc6598816d119a1ecc0c9812f00da20445b64b31825e061c4d387b303262a1258dc7d5119a1ecc0c983fd2ed62a665bf973516d916de96d90df0b6d269e922801a919b064c5be87b38326))) (q (q (ReplayFast.packedGroup 6 0x518c8d78a58825b1e4483b80d70b7217cc29e93030c1a296444281a123564d4c1af8af28207040c070412981ae17cc21f860b110e463c09483fd0dde2c22094c12d156a04a424d85d901ae17cc21f860b110a46ac2dc81c3246a53cc221930114b1070e06b89a115d648b452b844329e504b6094849b0bb2035c2f9843f0c16222443485370b7204b44d08aeb1fe2070c91686ed15da4e6452b412d81ae17cc3058885235648d457b41298bb2035c2f9843f0c1622148d5886b0e2212b430481a7082a2c2421b94f3156a04b48f081c9025252449a980a90aca28448fb89a4825b105421f80d70be6182c24d84370bb2224440694f3156a069c4d08327025916ee0e9935301e2483c576449b9612035c2f9843f0c16221c34d849b2a3a4532096c0d70a6e01d409680c9037912f619e91fe893747f42ec843f0fb604a455a892b0b762c22094c97d01ae17cc305888b11722244406888910d214dc38884ad0b721824193868f1f5e070c7f880750e56121452d86ed097a1b3424d84e72c0a04a429347db887e035c2f985d92306035c2f9860b111622e4448880d1112204c43485370e2212b42dc860913461f6c55a83270d1e3ebc03a872b025a121436680c92c091f6e06b85b91256283cb6a90208ddf1dc4afe45d99612035c2f9843f0c1622148d586ef15de47842ec46ef81ae18243d8843f0e221f7445d45778aee2c222ecd46314bd16ee88d89ee887f2c2421f857781ae17cc8288a148a334bd406b443f960e10fc06b85b90be61ec48c183451b7a4032042c55b01ca563cb378085232625d221fd69914bd066e1dd8eae825f035c0ad9721117903ce96f847081af2c1406b8af911ee2c24585843f14be04bc50a80f3291a4d3490c40f3960a035c57c812f142a3fa458385cd087e297c5848519160617dc47b8b0b0b76066c740815b26da15dc439886b2ad62c0407986ef290d04be582843f14be2c2428c8b03033604bc740443f960a035c57c8925124606848da843f0a9a285228ccb0501ae2be41918a150a32297c0d0843f0a9b0eec57745198bb2066c58280d715f21f6c58390e311ee2c2c28c854c8bb32c1406b8af921c60c8c50a8e8111ee2c2c49289230336029c20e929d14be10bc57b934d02b617ec2a645bb960a3a042dd85c316060c8c50a419b960a3fe44d440d781ae2c141e297651429035e5828e8101ae117c5828b092686285458388f722ba5914294819b0a9b1504580419b88521e440cd45118e165c220cdc6ef093a1edc0cd88db0bb221bc28840d79612103458280a701ae06ec0d08a5e81af239c52f8b05014e06840de804311ee035c2a64563a6d22cc40e9454d9d0212b400d91ef014e2854baf83bb1341035e05381a1037a153408080d70156376485e85632029239e5828e81161245743c880a706462c0c2dd95bf14be239c9b3515d91ee2c2a8abd0dd2c2d23de58288f715f201a4892c3c51429446e9a38a5891ef2c1458496650fb223da84dc2ef1d3541de91a88d7231e3c8c58444ab833e12aa833c0eb2e992d3e2018b4e9fff08747ba48f78eee4db477c48f591ee23d41f04ff9814e5722044c0e501112d0e18a8b4317493e66b3b8285053e3f126d8c22b2ea1348ead78d231ec20a4c78b4d2385160a947e24d1182ce4d9a5acc5350a5e2d62687cd11043e3e22586cb0d197d3256389871520d530e6b3a900520f61c948394bc197823fb47fb87151ff12f065e0871f0e323ffa5e0cdb11fdd2e96833871d0e4641da5a1c71b0e4a41b2586cfbf1eaa3e0c83992871b592ac661c8c2c93f727ec15282a31a9927ee69c82a91cd5279e2748504927b5ad474b492b887a4572308c611050a3a4a494ce712d1a0a0c74b48d991b20a5c1528ea491b3397414f8e6a91a30aa4801484b9a7e350c14b8d3890370e3477c48178ee22342351c6c50ab6562c3ad86a322111ef63628f988f5f29d4bae454fade24f34bae441985ce0b943cc44139ce23bcc1538d52869f2e944f341318ab65b22041c4190262020c1a7841323ce038cacf95011782153c055924923e511ce2e085f521be0e1c1c788568827479c0988083069e03f404c965f083211ec07187af06b254943a4874304be343c03180bf23250dfe0bc95c3075504c620c8130804b003c0128153224905460829384826304c4041940d069e038ca80881b037a17b42f7837f02a256340b5803d21350dfe2e691f12c0d04c6041834f08e2544423d4089826202221a8c47f239e02aa19bc68f17250c3e06d893c8107020c20c930881075a2c1a8830f010610649938b29136229a41bf8b2b0f22491458e80730b860cdc2098471161e10740cf94612516205c407884a86ff10643ec86172a3e2d0c58e435181062ca4187835101062c9c20c900f125624a450c91570b9a0dfc4fd81672d2e49843bb8b1d15761ac4a3a87bc86ff501c0bb837e81075a2c041830f08e61f6420988d893f7464c1bf40838776020a239c4192d450dfe64a837b2169020e187837f116611cc52389fb01062882239c419061e49148ab85cd2ad602ac19b80ef0382059c3bb9567034622cc1b485ed2bca540424c90b522b24984894932286ff1064239434993b63c8c4dc412baaa604ac08d81211a450c3eb4588b3061e2c945d9919115450c3e1a488b306fe0c3c2e0911b2ac617d44428b0d21ba) (ReplayFast.packedGroup 6 0xecc7d88f2d051e44447da441b8822101449c441983c6077c0418067186a07941cf83f10c86454ca96439f8106019c32181e303be07941cf8c3522a64c8a1cfc4190106019c32181df0c620794236839f26461044202877b12b624e4b42924b087610d447f890f12da427c49644198c86077c31881e508324c8c3bd846d2765106604180670c7e078c0ef8631186a5aa4375439f83be07947a183732025095e12b81e303ca0fc4041806703be078419e891103d23cd477e839f209e249a12bc1e303ca0fc4041806703be3e84796825703d20cf448843b386a2020c033840503c607941f881df07a638fa1a8c08300ce10140f181df03ca3e841b98f0a84af077c0f28fc88413403c03341eba046019a0e4c0a726cd038e0718066833b004c0f1930a82f70a8c7874129882e019a06bc25f2c5a095a04cc01301fa02640af8165036e5762055c2e50ba1004e4b380132c7e25642fa947f0b8e252423f93e911fa4e3c2c2815b0156251406b890d21be01cc1a888ea81af004ca3f85a10c7a19040bd91d52cd902ae009847f27d20f1447e4013802602ac06b80130c7a18bc8ba86370411004e094863d0c5e004c37586cd12b2067424180ef2d8625444b389450aea233caa34013ad8606743f386410c5e1dcc84080ab08fe004c31791cf0766019c0e4900708323f1c147910b1ec906764ac80831266020c094896700ce06743ee863d0c5e1bac3208773085a106a0cec0830252259c033819d03d510b6369896083d725844a888eb03d624da20dd6c32101035e2a580d687c323546dc43c783420d5219cc33900cd0ece077962886bf0a94795435b8c225cf21aac0a703790c6e98e806685bb35bc16dc2db00cd0826055847f090653ea0f5c5b9100d072618d8321063e23920e2cf992cee3e7c149900283873ac41bb8ed8833739dc1b98e58825302ac2a180d78e06147a044c0091d863a249758e9a80ef0b749e4806680db13a4890850080cf01b404480d700ee2be4584806702f24884581877726da4dbc77c815b08d60e2c9628191076638c4737406780ee2be40368067033604a42238b0a8337022403b8af9082a2bda094cb090336297a03bc3b708be022420d806701ae18240948b0a80db02240e1841b142a15340e18af723fa2c2406b85c12ac6221c34d81eb16062224409888521ba1e4ca5d8a5f0eda05b40cf8473038a01b4078857f15fa5b5403b89a9156a0d54ae041c3811210546ff8a14825345b457740899612070c58180890252069c8d4412983862c0c044816724423edc09441c78bea4b2a0e1c0d72126221c34d81c30ae21ddc79841c381ae056c8a6419ba32e2bba094cd47269502260448a1481f30704a1e9066811303e4044854d089a53dcaa7812905ce11c2094c12901ad04be0d3925a82530224aae854c81132bdc044854d078a2be407c8441280a26a2044c54d078a2be407c80d70b822c24ab1888910d2221486e808902da4b6c0cf81c501e248e406b8b090bea2c0458392e52bc6139c55a872915f903e658580678336019c58180d701f2059c50a909f15de04a457c83c7156a2c242fa9183097a2bda094c067160603e40b3912481f3066c0338b0301ae2c242fa918301f22c446a385830eda4d2c1fe919b15f25a1457b40f98336035c58485f523061e4407c812f07fa06ec0d38af681f32c243c8819b01f2019c58180d70eda04a2097c0d710ae170450a4129a1f22bf44d48a1500e611ca07cc0f914be035c0948b090bea460c57b412980ce2c0c0948a1512462494964412982524d346ff412982b6035c094812f0336070c1fe81b7038e17040b6961b117e062c0368141062a119c4fc8af8838f019c58181671429070e0338b0302ce28540cd812f124604a40338b0302b6035c2e0816d183a5874b0d818b11ba01b43db86ed0f32492406b816d213e17040338b030f620f141e38af9156a0d540a485290c26221486e81c70baa070c3de859d041240320e1d50315dd066e07c8a5e825f03e452f8429085e2be449d8af68253019c581816302d2248c0a840f9825e2be409480671606066c0e180f91419070e0cd812f15f204a422792631419066e0949687142904be094806716064d7c47a41299bfe47f40338b03025204b60d0935301560f82094c3bb123103e620d8d1081e7112469a91a280cf019c57c80d729722c22033c06702522bf2033c0670aee05e42e7812f032902268fe8a5e80cf2bbc06b85b90be64c0452f8067292228545778067087210541e080f280cf04b40e481c30252035c2dc85f30ace17e43c080670a1602ac044891f15f62bd491a842d11ba234c21b8a5d033603e450940899612110c584835b0252246c57880e501124dac1fe9735141d019e09480d70b7217cc033860d110a46ac91a8af515e20d6c2b0843e80cf04a406b85f30ace17e4294849b123e248457d8af515fe48d424f88d706be2974033925886bf1e543c0835e893714a4094835b161210fc221c875246910fe06b891d12362bc4579925914b2427c50780e526d5072657b9077039110de8bd8171033e0734286887c86bf05c40cf887b0f75072657589a101ae17cc8c18a5703424d4c576853325362c22096c0d7025a2bac0e489a1245a295c0d084430b75072609681c38386518c52b41c381ae17cc28c412d81ae41dc584812d1346)) (q (ReplayFast.packedGroup 6 0x27121bdc37b2dda309a1bdc373071a315a199cc2d06e63172130cc2d071a31fa0e1cf55071a41d207bc81b1ce1026604185190b7602648e586c108d6019c1fe87af01ee150a04cc0990b76020c03381c314ea14620e1c08322ca16ec20a96f5013215340339387296a033eba196db071e152a056c0a723c5026604186c10dd6198c323927d233a44cc2dd851908d6153443c806708be029c3ee8605082a54148769265002a02b405f8819013215c4ad292a10b3a53b43df90ad2982151c10b8113043209841bd829903860ccc2fc8035019e43dc24545f99e921c6c7a541c3908a1fec06780350385026604184150d821baca828519233a16ec0dc926508d6029c3ee860524fa44cc2a6887900ce004499d91790bf20264130837b053239bc3bf96be86f7182c1bd83771ac9182e1b9838d1b1917e6a8280150c0a1b0410b94c10f7e21dc13096f705320dcc5eb45bb8b76176620a88b08b774cc42a680830b7649f40db85d88aeb037407585748bb3176472e838d071638ca2ecc08300ce1764141838b071a38aa2ecc08300ce37f41c78d748b771af4315933109ee1534041916500ce10540db877528d6055c7c34519810645948a984150a9a146423c458b985a2f8414c8c528a33020c2dd854d22ca019c28c89a7233a162c0dc4519883a020c033946d0a3116ee2a691332662020c033857b927a3aaa2bbcbef18a20a1c5ef454d8106153419e93b48a9b020c8b2854d298e11bc7978e57082a54322bac01324aa42422a6c08322ca15342ba94d30ac21bac36286c10acd15d62a6846f0106459403393870aea15dc2bd84150b1754347974577ab4a50dc37586c1156115d69c3854d233a159e23783150106019c6a98e71051a1eb22b0d1530b09153627f808322ca454c0db85848a973e3c4a54543a60e4dec18541578f4e055a28fcf13054635da25ec4bd1e86359c1548f60897b12f49779046897b0a9425e451992521436738828b1d2d142e06181bc897b0a8c6db449b9ea20a8c6d5448393f65c32240cebf055235220d5c083035511fe23f848306ea120471244839a6635b223fcd2b05120a541ba8d7a889b11fc1ba844c888f111c1c78375203111fe7e58d8b050e3e8a239c2f70281110e2218e54889b34ac71444479ca60ddc71c444386ea406a220cf191f960a646c5443f810610540d4443bace6395a20cc38f1e290a9e9b28d2684af095c15390010532095a20bd2c7182a2f3a1d9c1b719350dee60b81a91ab10d46609926d1799095e6da829b1b0d06367c38261036e06320f9c18d04c1073e9c394b3299d06ae19e81f2835343b405c81b52df906060048ede8023004412b8940803f5cccafe401186a2007c0d581a9002206dc4b281810c8618c41bd81cf082e019c3ba83b286f70f1447841ab8022056c4b2835126de0dea00fc3b703ca078c20c81ab0022056c4b281a907fa0d4400f801908760decb4e85b90ee2490c498443b83ca078c0d5801112ca06a41fe818106a206dc20b91a100ce23e449785c10f22215c3b683b2883300440ad896503520ff41a881b3076e24d43c9963306f64a5c1e288f886f7059c4a740118046004400f801906f6106420e83b7078a10ec482926311f110ee47d96871215106620c835112ca06a40ef81e5078a10ec21f85b90882255221fc43f25d9110620c86432c1e240a21dc5f507fa190c0ef81e103ca4b5c18a83c31f0e1db4935919904b2245a20cc35112ca190c20c8793118210ecb07894e88770f1447d441986f61064484841b834e106a20cc1e303ca06ac49a437b8c86077c31881e506f607940ef835112ca10640d483fd088225a421d89348883466c21fc76d1f0d10ee3cd8605034e4a8421d84f52dad10ee321863127250ece0f181df2b22499c3a283b2873f3a5c738828d1aa50dee3bd8f868353190c0ef863103ca0dec0d483c5073e23fa0d4c37b0c86077c31881e503520e7e0b3877b264506a61a881a9126a23ec20681df03ca170499086b2839f077c0f28419126906a61a8839f2b5a10740f181df039e10340d4439f978a1e3c1cf896d11820f141bd895502ce240a21cc2831c4510de58889da835306a42fa8ddd10b21b3418a82d6886b22cc033442d8bea207418f858b25ad06060c0893504ae0d4430481a708361f8c32181df0c6207941e28f2f1c361dec2be93e911f5106e0f181e52c85073e22483b71259060600983510046004420d818112c606841e288ff256e4ce4b4381cf01e225344b6892d26ba23b20c0c3b708360f140c091ef11f1060620d817506a20f140c084030bea5a1c593938925c2238a0c0c41d083e108c0c09263120506060c0933911f1106e1a881df03ca242c4b28419838e0ddc1c68e5e8767077c0f28f2e86a30d444ab41818f1207840f2845903020ed21cfc79b17890d460538350866b0cd4033439b83c6077ca80934100cd0b5e16b8c3500cd095e12b839b08d611bc04181e303c20e7c89b830a873f095c1cd846f0106019c0f181df03ca3c2462a81b722390e6e12b839b0106019c0f181df03ca269c0db8e1a8737004c12b808300ce190c31f81df0046004400f863103ca11a47b6839b125a0d143758b270da6406c1b98f60873707840f2839a86a3190c0ef863103ca1dd499142578106019c0f181e5073e0fc420d863f03be18c420c825706a2) (q (ReplayFast.packedGroup 6 0x197c3aa4aff8d0e191257ed41d0a012bee32684af0cde57ba57cc64d096a2e9a57bcd8f1a6e0e0c6dc4af584e2031a2bac1a10aea06f2579d0930ee25512578c77115d92bbe5768b2682ff07240bf83c695db2eac9108a4285030a0461841a9850206a2575c2812d951b16140913a8c630a04318430f85021b1206bc28101ad073e14081ce80cf0c3c0334ab5a66a019a098c13100cd1a8e14086a281f703ec0334a75ac76019a13bc27700cd08fe11f806694bf4d840334a5da23e019a076c0ed00cd2236446806684eb09d403341af835e019a52dc28121e1020e041806690f30a0443c45158a2a019a06fc0df00cd2966140946694af0a046aa4a158502459244cc2811131236e46d806694270a04b8c4a11ad8a019a507d70300cd28369b1806693f70a04a4749f9aace019a4f7d66700cd26a6140962c934b0a0488649a385025bea4d0c28126f525f61408e3092eb0a04b72496d8502542243bc28110ed25a614091ca92cf0a0497b4081850202024b2c2812a09258e14093a28dcb1b940334961850256d24afc2812201256e1408b6e92b30a049834957850243a24aac28126e125461409108929f0a04808494d850246ea4a4c2812cd12516ab280669283530c033493d8502586249dc281267924e6140927c926f55540334935ac72019a499d37f00cd24c6a9e8066925f0a04a89492d8502535a495cbad00cd24a614094a6924f0a04a2e4925850251a2491d26f00cd2486a2b8066923f4fc4033491d85024f1248dc28127692466140933e92230a0484548bf850243ba455c28121d9203614088aa8dc31b8403346eb85024232167c2cf00cd0b461688066858b0b1403341ed83da019a374c28122150b26164806685830b0403342d385a6019a166c2cd00cd0ade15b806685770aec03342c38586019a163c2c700cd0b2e1658066857f0afc03340ef81de019a074c0e900cd0fce14083f2857b0af403342b98572019a15ac2b500cd0ab6156806685670acc03342b18562019a139c27300cd0abe157806684e309c403340db81b6019a0fac28103e91b7e36f806686a70d4c033434d869a019a19dc33b00cd1b9e373806684ff0a0413f42df85be019a16cc2d900cd170e374806683df07bc03342d585aa019a1a5c2810dd50c8e1a5806681b30364033417f889e05fa0b7cbb11ff2278c5d8832302de257c554880d148505be9228b8f248a01cc48885410b86061c7fc808300ce029c4af8bb715522ee45d088bf1d5e006c24e8b4b08122f0c0b749118c32168448c4323976e246c5d883230c32172c2ce92851ff2029c5dc8b8f122201cc5a5891d269a2e840ad85fa923b020c03380a709ce4e3485f932505fe0bcca7980a9196a32e41428cb292372ec4191928514850c8e1918bb081eb03d40ca43238106019c5db8bb912362d2c9a6815b0646290c2a88b8f0bf615045d04323976e1e441918bab0822462c2a88b8e9237029c488c42f033e020c03384092372244248cd3a9155124464888eba922f11143824911887a2c9a487cb3111cd2436aa68066921713ac01349098892537a482c5f70ee210a43c8964e92074d0c3f348ef81d623ba47fcbef11fe0a141418c1a91ff30f41458c128fab1f5437a48fd89ba154c3f348fb9a7e0a7c6a648f991f623e47fb48fb850a0a7c7e048f985263e5a1d9c0830766019a47bd59d2ce6151a47ad1231be1236681a8f3905363f5207cc8d91d86398414d8e9a8027004c07c40f3802603ca13bc01304ed0426009810881db004c07648f18026560a2c8c0130b2123be009974c91db004c9d5489980262262475c0132aad239e00990bc91cb004c93d48e380265c9246dc0132845235600994308deb004c37a470580261c12469c013229d1b9600986e49187004c7e148bf802648a245dc01324a9223e009888e81eb004c07a48b980264932459c01321c1024e00980929117004c96448818026429243ec01323f51bee00986fa90f7004c92e417f802605fa43ac013295521ce00988c290df004c89c46a580261a92435c0132231206e00992bc9027004c8c9480d802646d2405c0132421201e00991d28fb7004c87d47bd802642d23ddc013216d1ebe00990b88c8b004c32240278026009a3d6c01300221ddc2be96208f33202cb01828f11dd1b160e095130d8a456219bc33715cd1e061b89025265647a207ec3dd07b64822042c01301fa05940088781010a42d492d4085802603f400881672d2e02143c0834308e211ecb8585cd2a211e061a180130f02005407e81b70022059480b478180260d0c07e8011232606dc0b384eb0f024dac042478181fa06dc0b281671276020c03380991006141c882849927723154932818c81fb004c00892c9010603f487887770a8d18c6318959a8eff0a9411a821d19b51cae3958f5705163f02395c2a505263c3a394c23704563bf2377cfff1e75126e24d975a8d5b004c8b1449b89360a941548d5c8d3745f411b8cdc8d23020c5ed425784ae4f0a321d475165119067a08f5f053e3ca231ec36b1f0d18de05387e287730ee458b426f84de019a317c07705ce356a309c083281e019a308c4ad0d5917e6a958b5716be14b45b845bb8fc6386a2a3c547071622022a5c54b07161a422a5ce0506e637f22a3cfd91c25150e05386050fc61ddc13045199e662b32245c9c12ca6) (ReplayFast.packedGroup 6 0x38608080670a520b2400880a7010602b409480e1154a29cc37395f90f2614ac2498ab5153a54ec4fb41018dce0044164852901c20b4c3668101028e04a40088083020a14ac28a8a831556124c499815c8a2b020c082852b00220ff40568b7909262bcc5b5410180220b2429480e102520b4c0418531028e04142958101015a2cbc5b2849312662d749a38a24820314c4008852901c204a40898a9b069e124c4998a93268e27d204dc80b28f1019e04d81010e06020c2b086370e1614a416782d30592004427388db0a2a53342ed89c1015a019c0dc81a10c0f181c29e8539151d181e4c285371315019e273804b2582058c08480672a2e14822edc56d002242ac248810d0f7a489c3b487631e5d158604185290202029c5b984e70a86043c0d085da8a8702b40538aa2869f29c407089b6857b00440538aa701c22782080c09b0d761b9c3878635020204a43d041018dce026c2a18129014e2ec435d870f0d021bb415e82d305921b341a7830702022e8429989e2869f029c5d883fd06121074ae587b929ba17d43d588c523561edc1a7454381361aec373870f014e020c3f18529059e0b4c1648543060e051c31a815108aa113c1b593a51e5d150e04d86bb0dce1c3c31a8083057a0b2400888b502020544303810b020e06842a188b90ad221d489685608a8714f429889d682a3029c40a80ad058e14f4298898682031b9c15e809b0d760b2445a870f0cfe19d433e80830a520b3c16981010a564e942bf81510b9e16840419225211d054607f801109b2138424881510ade150c43d912c8137020c3808c9d013522e609480a701060b1c931884d0a6a276c4bc831f268e26e2426c0a7173e2cfc5cb93471469205640a8b5f0a6a271240ac53d0a62270a163c2c70a6a165a3dccba30a66279204dc2cf013618b43308f2f1cae16ee0a9812906dd026e380870d0022029c04181d11172238c04d85bb0f722cd4a458b788f73029c58a853116ca2cbc8cb8b128b772a0453e85311505026e041870d0e020044471852b0e0a0c1c0e882d30592029c05685bb01360edc533409b8a5214f4298898714ca051404d83bf13e916ee2948bb1164e2a5c29983bf13165c04521452b814e17e405685bb17622a3c2958a968b77029c2dd82c70a5a2a322ddc5370a622a2a163c0a7152a02b45af417d858e002421681f102f910b619e842c8b2f029c4c480ad138910b6163842d0011144e1ef897482fb0b840be442d85c606d4216854b049e090c0c883ab211d10b605c82c7014e0f7c3d38949115624b42f883410fca30321d8c0a70b7505f616380090a8e152c3b283df12ea1e9c171817d0b5606a20e5c3b714d102b605683b119e102b605683c5085902b628981cb076202b45dd91832442587a289c3b1120e0f0c5734453871e5cfa216ca45076302b40e5819f08420ff43c985f50b2d0c7e05389de815b029c1db8b25039610841e283c3147a2b8c18f80a7176a1e540bc819f07fa02b45d988cb24422e345d4884d23150c7e05383c315c60f1451e83b7120e2c920e7c3fd29dd02b63b68b110159072e289842d0396117c60a41cb885a073c28981cb08be029c1fe87e124421ddc0568bb3176a2ea4214890520b20dd41ed901c839f072c2168513063e0c540e78789014e117c3f08129258a06dc22983dd0af5073e09481792e1e0ec491087770f6a073c4be95e9036e06423dad2670d4706dc2a343b1ac560ec218fc42d0a26117c0539559039610b4289831f07fa1ed435181a70252487c755834115d207a473881f112c206e2351c45f1206487c5dc431f885a04a428981cb08be0ff4388831f0f6a240c90f92210eee2ebca588bba8a2710b41db80a707fa144c09486a316562c944d88b2908522052289c5130d4710b40e583b7034e4fbc59483b7014e2c94591936f02b6495a289c3b7014e2c9421680a7076e04a422f801107fa2ca42898b270fce1b4c579918111722c8c779859f2b49174e2e48bc28a2710b405383b7034e1e6c30281cb08be26c430194951642169495685f1110a3becaf988c1164510b6289842d03960edc4838b0e8a270f0c560442d96a60ff45e781cb16a252e48cd91c11689072e5ed842d078a28ec0e583b7078a0f0c28985d3182e28722e9c1cb0252424c1e18513110e463c1e2845f0ba658d45219587148d174e0538a488a27424c44283c50be616e41db83fd08521ee4a5c964125ae1bb450d8a0901e20c54a9a41cb814e072c1e28a38839704a42e980a707fa0f1451f87710bee1a8c2149177230a231486e87b90dda0f0c5018595014e0ff440e8bb10a26072a351c0a70ba6117c8b680a7078a2902216cbdb078a029c2168a3c8ba7029c651442d878a291422f80a707fa04a460b8a470fc210a48cd85d3145e561421688591e660e3c1c6876d0d9a25ec521831516de1a8c0db8a60982f117c1db8a19182b029c8b64a2f8bea10a45174bdb878a28825ebc43712e52f3e0538b46978b156c1ac4bc382ce4a8a5e0c813037129b62e08a6c975b539c13f4bab9156141a5d3d1c113b52e960b492d296e31db4588882696df1614a0e8e2296af5aac69081151afd2d2e363827e9687197c4ac895105b92cc6332834a96170d840134b09a0023fcc38f8ffa960f19943624b0598ca2f7c14e8c5096072f045a187211749038608080e09603)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4c6db49758bde1f462a78877090505ee0bd8d728e0f1f449c684e70e0e259a4adc6c10bf5255e1ad8957053a0a5c1428e5b266234f24abce8505220a2c69f93311cb923467ef88d11b1114362868ec8929f32cc1458cae926b257c48d875292671d3439f80de92633b2477982a51ce1242649480f8920f068492d490584de2412471c71915f51a561468694835306a415d4025803a0092113c2271f590d4e0188af88307060c484413186a604c242aca570105212e34c80829067256c03346c98ed21b2240ecaeb0569205662a82d88c8724e403345fb929e020a16ad34105a915fe22495ad0f760fd43cf83630c89155e0f287650c8910a6144883285bf103c40e41c9876e25c206fcd5b05bd03561db864280375aa406a801b1ff2272206ac3c50aae4a147fc897b003728c4b54957901aa28ac06a94ad0b42037cb54801b078e03bc5be840923b62cda00dc0d5248a28c406f96a92af2044c053801b2ebe2d6a06ad4ad0b4249142ab90e31462037cb549579014e10a41e380ef23120c740e4909b081e10045a883bf01a907260e4840f0802476c51141c98392476c5228a210f26056c519918b147510a62ab8dd901bd0f665f783d9050a0a4c62643d9987a0a2463142dba6821d1403b40dfaaf6037a131c81519d1037e2ab92852d52037cb8a8a8481bf155c94296a91462037c8f68b7e81bf155c94296a911c624cc053879105b6098c5b183d901be155c05384111d7d037e2ab92852d5228ac0538a5d02b6037c2fd42638682098c3c8842885b724cc3c88557250a5aa416d83d908530f1451b91a514310f665b191a5162d0b6e3c88557250a238c1a096a9014e098c5b18a2b0a5e2d6c2e586a7234e037c208969f16da15fc3d6917081bf155c94288e30b961a9c8d380110682029c37380df01de29744838931109644ac89f848f16722f52131c7910852215437380ef126a0b6c1318bdb08060f6242ac429063a103c91d8fd1089251ec214831d2b0a48ec42a9157144117ee2fd8b5a92675aa4bb38b7c811b02349448026921f01ac01348cb8d32232a483c0ef0dce1422482c449209e242458583f091c75aa428c48cb917e246c28446c987de1b2245cc8b91826308c14f8c1a917322e414b82a5189922e6631829b187922d66a88ee3024a3aa20cec0590339038607088b51a2e04946df48b5823e5a5243dd5dd1d42371c08d8cbe909b42a48049390909703a40f682de904b3fbc1528f2090430a5c7a44815852e333a3e4c2971e8d1ee63dc884b053a5ce23dcc84b1d360a8c72e464f92ca0ae2303cdab053e35fa23fc6e92e962c02235cca9050e3202226c47f283a269448c94d50eee1f243dc864f089a181c3dc846b08f206e43a190d88f93507448c87770b0253544ab820329f911ae235857a88ff11fc49d800d247e50744ab877729ce09fc1ee91150c9e1ee69f4908e88ff1b344d289190cd2535423f47ab9b1e0dd469b47a19892312c2f8470b9af20a246db46f59aa63bcc1508eaa8c9f24ec0068415175918de3f094952c15181ea7389388a3320a428c45f98bf20e341b98c588bf330a41bb8c188bb717e42ed8e6f0bf30e341b98eb68bb70ddc72f454d868a15322cbcebf1a920a8c73345618ac21c74391907e8ac341c438b90728a57556c37a43b59e8a0ed482a4515876e124c9468aba892702b4528448b904250521dacf7d0c9e36921c0c1210199064e0c98381197e047c08c8c86870304745ab4193832634840938d1a8667029c30287e12a410c7ea1f9084859f1e9c62d8c2b070231f2164c0a7144e28b450f929b145107463d3837a8387059440996d3118506ce41a80f6820b1d9ca864067863e1b9c03382cf010604a40828e87106a070a082c6e702520c7c3708067059e020c27781b30c6e04140e18f2e820b18dc9558835020906ce277831f0dce04a437085c3059e020c64e81b30022074438291bf1e5e181416487c927a104161998104838706cc3d3950d0ed20ed431b826121a6070a1dac7a70c0a434c1a7cee3071a399a18fc6e70106327418f4349904a000a18fc5c3059e386c88b8e5685a71ecc72542c98022202c96a87ca858f2a1c4f98a6f268e29fa15ec789076905767338eb307023b8a0a8c0a70fc21f9c380957f2672423a082ce1b1e5e53ac96340e19d42352408b8dc680cf0af40a88105015a0384033852905a6029c04186e7176214ec29a815d058e5784546415d814e57dc5c18011025206840ae848b10990af60a88105015a038403385290592029c0418597063e1b9c5d895f7014e04a44dc80830b2e14a44ea852d139e05741a488b9118a107422d91ab2bda0af20aec0110b8e2e9424691711032058c4874151820a02b4070808302ba124c1a781510dce262a249c6cd07fa14f429986e7170a1ee4579812917322d0496895f50b82290a1a7c15d020a02b4070852905a60b24366801107fa124c29889d9025206841a787932c1a233c8e19577091625da249c0e10dce0b4c366801107fa279409481a113761e4cb0688cf238655dc521848ba56e042c0838bc082bb019c29495f7020a02b407080670dce578430341058106029c03380e10dce040624581012bc2205478e89c682032ec4af0881481c3019c16480a70106040407086e72bf217e404180a716ea00440948493156a2ccc5b493471451) (ReplayFast.packedGroup 6 0x29c4e349cf866e50742f489f8938f1f9c6398c7718a22f245ef8721024227924e2c5a30ad2166419b95cd117e261c350856a930f2fbc1ec84ff130d27062d185990aaa54c24dbd41d066d26864d08bd917ba0a7c5e949a1934247ac61e49a1853a0aa46264999933231da4cdc247124925e611e9134911b15a44818bdf18a231f45e4812121a9035606a96c68aef17a40dd433783be15bc2cc888d0aee011434c89510cbe53a419b4577911a25e42a885530bca168c2cc85072e9600fc26f8959133602642bb499b930e44cc5f74999853e31424cacbef130f261c5ec828517a5261e1488287187915de89987e70aed22360ef85e90bca03bc283806705721b84162891f009217a448f856d0ad215bc2d18599111a05ac352909692f317942d185990a02140c26d84d9124e0b424abc28b1799217e42f95a2929f253c14682911c39253e71382a31c2d220e4418d76917735cc4bc8d94910736141428d9890bf2f4c14b8bcc909b3f541518f20900b38840a993228fef3ea4ad88fd48a3f3cfc28f82910516358a3eecc2b052e31423ecc78b2c2a1a1a3dad74b15f9192e33092d522a90f9e39287190c963f6c1458f2687cb0f9c1f291548113255c044478188de02643eb816f01061054933946b0f6a13dc0da94e527a11c1e075833688df05bc6b0808288db3984762879d1d790cde06e8026846f30145f582a517ed08a638f8719130d07d625a889f00621fda010d099004222ea0b7c083067a08dc29488cb02de0d1419b8229164e1e040fa87d908de020c24180b903c603ac439885f0fb908a6041846f0fb21e041a28343067a08dc0b783370e0e08a4236831516360a94731839d1cb11f660fa834506860cf411b816f066e1c1c3c0846f01061b044b487d883eb0d141a1833d046e05bc19b87070f0211b42378083001208a43ec81f50a9e20148bf931106252016402894f046a26823ecc99501051c1e4cd8bb0866f05bc11b8529067a0d0c04187d90e2a1b4c00483370e0e078c17382e50232047429a853d1a9e33145cf803b10991f660b78237067a1f6429a853d0a76220c56995d715b1220e0418345067a1e0411b8529045221e44419169138107d619e846f03ea020a441c781067a11bc4cc80828fb3020c1a1833d0f0208dc0b7846f11061f641148999936e26560fa8bec8fb31f644ca488386860cf411b816f2bae220c4cb85311331220e041833d0f0208dc2948229110627065f688bf1eb21372441c083068a21e419e9168845339fc4418229043a249c735470793be14c429b89d92bae274a0b7c2370f020cf41a1846d02de14a44e0899c82df0d140b782370a52020c38386d30012271417382e529511c1e1a2816f046e1e0419e8083138e14ec29486b1139e2b5c4418bed21621c1a4e7c53b0a6a2e1a4e3c2370a524a624e2c5350a762e224e0c6190b9a43f48c3897a8fb314dc29d8998821b129c0868520846f0cf42378083046e1f640fac66503e91f6611b846f137208dc1a280830fb226ee360834a8fb308dc23780830a9e13f43ec41f58c2607d24dbc33d068a020c43c91b08fb33a3c75f828b1ccd1dfe7348d4b05463b0211bc77f046d05be30487d902dd08a673f82291985220e73f822b1dcd1dfe19e846f01061ca64b086990381184e024804503810cde17382e51b9508de23780830906184c19b82e505ce1e0419e8343068a11bc04180eb046e1ca43bf80a5297a243a3c6cf4f054a41923bfc4ad121e54543bf8e6b070a3b0a3bfc77f1cda36ec72c8e692856220c652477f854a3b0473c8ec51b861c4c8fc47298c260b9419b82e70f020d0c1a2846f01062f2c394878d0efe243c27d94f52979243e7338edf054a3afa3c6c7810c26078c17280b901d6215419b808308de0d0c19e823717961ca417383450f7a206c3c686ef118725242f848558b4e168c2b7890e8f1b03ac05c81e309ea21542788153197e1374013877f11865a0c502477f8b3a1684035472981d602e417281e30f020cf41a2846f0d625464452934d0e521bbc27a885509e2054c013914b26e65262394c5a70ade526401346ef834e59ec2f842378f020cf41a2846f0efe08dc39486ef2a2a5ada11bc46f068a0cf43c0877f010608dc5f695151ccd08de1528237043a1e34a8a8f808eff020c402877f134339641148cae866f184c173833d068a11bc3ec89a1066e18541a287d90c1205bc173833d010655ac57386d315d2594456e43378c1205bc04192990d62425476f82a50da60cdc7a749a18f020cf41a28bed248a1ac24c5d75713160a4c1528f0c93173ef41458f508c2711bc309498599960a4c669478188de1e0417080832dce0b840418985281d26260e081bd007a1ef23cec039046e238a3c0c33d131242c423791e9131206c4021846d05c20cf4858898b068a11bc3c0821113420fc4a6c879d29ee0d842bf91530fba55a40b549a1867a11bc703498985c20cf423780830a9e26240e0498b85c20cf42378083136e26ec2a789a1131526ee4db969703c211bc47749b98cc240924dbc2e108de020c19e89b7032226242a781e101ba204c1078780936f3d6464b854e92fb23bc4be498b917e3d649ba49898cca01240fa4985867a212a0bdcad502f60a444c249879b66410c1518f5c930b0a2c6af497d8f7a06f2395c72b207525e61428d8092ef)) (q (ReplayFast.packedGroup 6 0x34ec8fc8d388a2b0a8c28a48619b9e04646a9485f868e0d1448089c28e6701ec19d8745090507a619d807b10b21d1442f87470e660d1c1a085230816366c7a19049207237a408c81e90a1e265a42fc2e5279d148eacf852290b301ec241833a83eb3e3468a906303ea41f2414d71317010db6402836c8f3f319461582a518ed1e5699581b107e91c0e4e4840f13d10b6e16d93ce8137078c13d809a8de711440d3879f01351b5677f82a51f010236013808d1192172424c454990161f2a029c6d500a63d84689907f1bf23e2c8309071023a12c4287821f0a91014e1528f4d1eaa374c0298cd68dab411c81c90311bd2014c6824609a19218248239039209237a47bd86b52d7a4bc2304c7110c120a947b18f4d1eaa3c146e98f650d6a1944339850f0f461bcc45786d48c133d841c990808b27164c30482a51a2637e47c590792eaa4182304d04120623dec7398d048b273d6c7a68f051ce6335a25ecf45204e0a9482b449383c2513c43e4475881611d21dcc2390442336a1d5c07b1a460cea1bfc8ab153d066e3f084bc82fb0d141a080ab81560f0c1db8aba81570ee4566407b867601ecb59860903d205f203dc34500f620a403d833b03d20d141a384930f2a1edc1a083b902f2296c8598b5b00ea32ba03dc07b068a0d1c24987950f6e029c1a0819b01561d143a38519159249048ee8ac483370d041a2849306760b8c170851914b6066c28983df06fd02ae1a08345068e124c3ca87b701561bb4381859327061462055c795068a124c1a083470f6e029c564833b0e22002468c8e932e821ae42e8874f10b206041758533229239fa03dc345068e124c3ca833b06821d2c3a0874d12be01ec05587b710be2164171819b07be582a0cdc3ab033638ec1ce8ab690bf0b8417588598302002468c811d1b9101ee19d81e90682257c3a687370e8201ea2c9c0a7159229342c98ac682fb0d143ca80a70fc239c203dc07b1cd606dc0be48039eb63c141168cd687230e4429c95fe82af055c4b64383a0360e0c72a47b7803e27323cac49306760d14380894d2a820ee4304c34509260d0456644938786124a2fec01f1321177605387e080f7564469c8e6b1cda399c17282e11b7601ec72c4515823236ea249c0a706822b8c28a82ef0926498c2eac341068a1462249c341092514561a0851503a6124a28ac3410baa145422d84550bba0efc55e451585e202b419d8345068229544a685148bbb116c95b8a0a8bab10741a08345015a0ff418a885914a64adc22a908e8b2b007c4cf442b9136218444f425d8b2a0974542842b162d169e05c82e30f9e429c4a4459584ba2cda2c6c2911d2d15de17393508ad7298c58944758822580222fcfd319ce3f5c7398f68886f10341ff8a228863217cad1829d0546304a217c0ef0a0d04b623a816f08e1043e087812d12f507262f488c90f7904b620681cd23362632087c10f03921e4400f8d111182276a087c45f0c12007c3d887e1021e26f42018ec8821f5a744bd401f821e007c8d0812d1319007e08784151362272400f83bf12f5007e087812d003e47644c7401f825a043c00f969d1319007e2bb83fd039a007c2fa9195025a043c8ec897e803f04b408784150aee0ff44c189cb2d3a498c0e689ad083a007a0e6c76d0ee210da096c10f082a200a087c57707fa17f42d3812d0f2a043c217819f2d4a26cc2fa92b112e210c446288cf21ba46ac8e191df0f6e16542c4858d0dda07349cf85dd01e2143c29484e50a4626ba087c5a7136204b41fe83bb246a5a9446b85d5231e043c4b7898f08630ff42b5938082eb0eec4bd410f877625ec096923511ba470c1fe96a50baa15dc0088175256e043c08581071026484c4eb93f713a104b60968973086226d44c044318b4e26ac2188986936b498c20e8987937e04b42d389ab0aee0ff495d88d7231e57f43b6877117ad04b62d389ab0aee00441fe83bf213e26d44c089bf2e6a04b44ed45a78b4e261cb4389b7951227224c3c5a7102f2634401c0ad1391169e4f491fd0b4e276c9108577137a263421792b112f5169e3c8857707fa205a2bbc0a713b915ae7918ba68333169c2cc8803033215dc2f4856d091210543d394b5111a06e42b59331088d22362b4856f29e1200e2bb92a5010515de44682c3254a223402285690ade4f6c0b593db111a467c4018569066e44142bb856b18d631bc5e384b5219d223640185690bca0cdc8828506900722342f4880329fd22369c392ab111a32745f3838f18f922369988569066e44142f287470a05200e49782c48d4b2694161456b885a07c2264c91b05890cde19b882f10060cdc2b4866b0ada168c2cc89c109925734128824f09c2154c2a8856b0ef61f9c764941918ed15aea0e82c08993223419b81df0ad6507416680670d4a132412f456b936e15ac446833703be1a9412f80ef09911a962f2856f0996023c07685048ad7223419b804d0ad2077c2f4856d0ade15ac37086a504be027c0b5891e8ad70cdc27f85a30b4a261c4e29133139e15aa4e0c9c1066d273e343872f1609223619b888d13835074041488d866e168c2cc8247048a13842a993b71382090c33589cf0ada15a43bd888c939f091c12293b7066e01342f485690ade43024e3c649085319c42144803866e273ca0e82cd0bca019c28284cb0992200c53a82c10106) (ReplayFast.packedGroup 6 0xf7c40e40fd85c211ca07dcaa1015a2db207ac4531de103a655f80ad019f50e452540b587be22ac0ab408d811a003c763408d811a04a400781b2812b0044470818f038502360078e572282386c007c0a7001e06a406781f9011a038c04a87e10fce1d240a59411016a3e1c07d8776816b07e40678067011a038c0d480a70fce1d240a59411028e02d402c87e1012a03f4007801110ea1ddc074869d0d3e4f72074d1d10bf23e1c00888070322191206ad1070199025604a808d0122004444580cf01c607e40d4800f1a5a1ddc3a48359029607dc0c78f86812b02340488011019e038c0fc80672e161ef40dc8813012a50444f74095819e023407181f90352029c0a587490fcd02460b28090811b03f4067801101aa4b543bb81f302ce172404680e901e9023606781a9014e1f9c3a4806725860354067877703e64fa40b380a703521f8493587e70e6a1d843a48605246203f496a90c703f2019c00780110be205840cb870b05b20bec9118733032602ac04a808c832f4fa40089411009a065c0bb890a83e706a405380d501fa4b543f09223211d06460db806706f60b6436592c681ab064406a80cf001e06a40fc85db059a504405387e7136e423c3a492930e52576a0c8c1a90bb9035600785db0322003c58880cf035207e42ed82cd2822029c02481f7048e254c3f381b50e92035445a41b5a4e6272207ec65b0cbe003c2ed40cf83e6033c29f81b7036a06a400780a724d6431c0fc960b06661f843f3864b0e6a03f43b041f3819e14fc0db800f1f0d033e00781f312b211344d48593019e165c15084470e7a44ca0f9c1a903e61cf464e42a7834e23920fcc1a903f107ce0d480a70bfa06a400780a7031a48c431b41a9801e020c20a816f0c7a06a4153881503e6309422088ab0cb6431c96a92c6854f06a431e816f0106003c22689a90d0d06a6041853f0c7a05bc20a8083001e0634a73916708dd003e8a0800f010610540b7863d0f4e0e8c40e88ab04ae06dc1cb81a884af095c153950d0ed20e341a842a7854e0e3c2d38e188747003c31e816f0106450420c865f12a257a20aad5d50a0d003e8a080a70bba05541d183df07b6564c3f387490e6a1cf49679471001e11fc20c43a3ac1605520fcc0a72b2505562ee914102520e8c58881550dfe498c22c91bf11ee0646a08819082ab055405387e70e92564c8a088b5059a1a8a0aac3a30bba04a405387e70e6a05543a6873b01c648740fc836b2a1a5284ab0474d8746029c3f387492b261cec07195a88e7717741d18733a672205a37fcb71015a5b1a1d1c5dd0252029c3f3873502aa5b348a085dd0252029cac987e70e921cd41d186ff01c6052ca0885468dff151ca0882cd0dfe1ca60538519136e1ca4353894507210e8e1d191be8dff052caed89b68747054c850954082ab0554bb183a321421bfa394c0ad2e290e5e1cb8c2907162f921cbc38d071e2f8a153c397054d106640a81b708311c2e05b90cb05b11b6e40587d287470e8cbb14697806a194436d438180560e02343c4470b260a842cb4419883230ea220c4412805164e2c9894a8c7b1cf404c4609a22618f21c1c3152d4e0e0c3858db7053e366c2268db90c121ba4316966306ee363a1c1c31505420a7414390471f8a113484086870092596c1c1468785420a748238315089a42041438fc50dd218b4b31837720351826024965b15ed03ee19c80fb01fe562207dc083211e231c07180110106115c91180fb10ea52822fec0530fcd1756ab9892c88831104a008f1905420dd4693444185360dcc22045a79a4e0a8470f4597ad9e38ba2c9c38f06ea3632295c8330c8510ae25a867108561a5a05ac0bf016a205220bc6611016181449c887708a214aa15ec87305790d460db8351082d145602c805d06122d2c18844bd828248f43db80ad0bf90d76029835c885b06dc21643ab80364d0a1bfc1df03c60b5a1a3cda31b3e1c4c6d043459d763b3c1528e6286832364412829f052e3d4219dc84d1afd08065ac8b610a762d520f4c8ef228625f20d6c7bd2d7621d20bec1c11f0a06ea029c05300f60cec1a0872882b31144a7b4053867601ec029851502fa056403d89b9035a175400881e903620d040bc807b01e6381a0d6c1590baa07a403d8e2126961d9433084ff29261dca0acc3ab00a717540c381e900f60d1c19d83450682078c17382e305ca0b8405c82010c12164c3a5874d0b4e05f40bc879f097a014c02385970f7a204c01381ad0d0e05641b2837e8d0f2ef4a144597a93201ac33c95748b27182410081e905c20b94173807b06761c442cb875109f6164a2cbc01b03d202e42cb817c8c1317540f482e702fa05e43a0820105c20b9403d88b1034e02e40f186e301d615fc42a878b1e021a1c1f785a922a908060f482e105c60b9c03d82010e8222c437181a702fa1f642bf420182fa17540bc8341068e0b847ce878904024e0c172927500360d145f68a5115d22b344ce8ae32bf62b722cbc33b068a1f84911873b1291080619d8341068e0b8c17082e705ca175403d874b0e9a165c268965d0401165e38893e90a0222ac30495f08a473b6c7768cc91ce63a0a28ac745281d0b6e67f8985054a0a2c67141e9803601ec19d82db03d201ec19d83450e220b9c17282e10e6621643a087470a463b242cb877f10be0e4425685151a2e))) (q (q (ReplayFast.packedGroup 6 0x18b4ab481a92836029c055412d818a19840539322818b06a4053941b0912020c0538601025a0314a074383870623421dccae1197d0e8e16080f6872f002477942d380120b4a1a2c0091c35095e0048ec684634184390905e820317ac94894a1127a199c3bd40a9945a2a1c58c8b75213e2e02051c03b0172002405181bb034e06a405482e311622422054c03b017206ec0d381e3103614541ae824f23d1028e0d481b101520d74173824f04aa0b8c051874528b213fc27e8101181230045fd8beb0f3a2ff2080c8b109fa06a400480f522e659143f140a3817200240d481b101520b8c1ae8255049e0b9c051834500a60e5c11b8bcb1f9a4544487810108c211b476040a3817206c43009245014622ac4a492a12af9028e01d92450146016c05481a90036002405c81b105c60d7412a824f04920b9c1188257002a1f7a12bd2450c023f34871957c846309ec0f185990b4a179c30c8f9d02c21e5433640a9801202a41d18c0701f2249c00480a9074600ec0d88231248a095c92980a2846306a4004823101720bf41dc88ab09e21144a1d43b987d2230a1d1c4f711620fac9988391977e542c5f58bf3052e2fda054c03b017206c40f181a9001202a40518027248a15bc0a985d50fc102a602c805f00ba02e40048515062209ec05484f709fa1cbc29088790e1e181400a84892a1502a6054800901f102a64978009180e08c4054825724a508c61188bf2815302e428a800900b2017418880a92392023c0d881a907460ecc93a89c907223b7c750829f1d7d0ece0d487e6874702e47e68739072f00543f140a9acb202a492281a9001203e45df84f70e5e02045f986ee818b18ac2fd80c3018a0fa42f884452a1d0dee63a8c7118921c4c6274359abe222aa1a8c29d191d0cce14f82a9190d0cbe7ca82931fa90af612f88f9053e0a4c38f8f9484bf097c39191d684bf40cc3908fd484af438c27d89fa83f33e541488d7e83e722ec7888f24835306a40b78009010607cc12b81f901f2011405c84710bf618ac3744257835207cc0b78009017211c4041895b0bf61bac07c4231980a0a7c5fb41f9a69a22c20f9c08302de002404441a982de020c00481a90397072c0f9829d05223a120f9d6e31d35072eb708d3e83530024041816f02ae1ee40c8c1bd273a0694327415782ae3b0c752829d1a99055e0ab82a911f5055e74d82a11a85054639e872f0952235207ac8b107de4552060c5ef0bc617a41f688768157435c0dd81532635003e0079044802b1e6c4a4400f8c820a9414d8fdc801302ac041816f001e026400a8781001203040a983df21ea06dc4558256818300542ed80ab082a002405580150f02003c04c8083115606dc89f8506802b0024055816f0106003c04c8014810b020c20a8baa801f02ac0b78083001e002400fd387002b06dc22695e902ae0542007c00f015605bc1d98008801f02ac3c0816f0fae1d0c36e919d001e0214041841511560a0413f8503037202fc89f8167002a038486a4015916a007c4f5400f81561e048ce86dd0e861f5c0b78083001e1054455828104fe140c0dc8015001a02fc99d848d028e21b4954923d04621652004c0ab02de020c00480990e861cbc38880c1089a4cc448d974b01f6086401f81572e860e3c7018d251c0238442358191065d03062a393970a950026055816f010600242a38c9b0a963584a3287652d6215bc21f4009889a03ec0ab800901e902ae0d481f3018202acb05844d034e03ec0ab800903724cc407a41c3807e5d2a055c0c103e6072c10c81a9001e019c16682b50156070c0fc96d9071e3bac778872104bd07e67068e031c1e38246928e010e4207e212fcea91de23a546a88ed103f302c42319317185d070e0e1838f018207cc15a82cd0352003c7068e031a4a380405885dd0f621f144298e10838702ac0f982b5059a06a400780a71d523bac74a8d5101621f843d887c510a63bd207dc87106ee0e3c70240ab83e6072c05580a70fc25354b94908e818307cc0d480a7270e03040a981572dba070c0949597237d030606081cb040603ea0e1c1b72bd1030605380c10fc105460e18151054235041bb8d50818306a40f99387018206dcaf4960b04f20f7402480ab00220af484741519d6a0ddc77840c183e602ac4469387039606a40a8800f014e0ad464e87e10c0a1c04185830d0eaa1f04963825f0182146c09a941283e702ac847800f03524ba40e5c0ab0a31070e90d8ea883674f7c66a8713077239aa0d4c0531939065e326842a8323049c0908d3082c3168c2b68afe81f7423c055c0a70fc24ce405380ab015a2a8c05581930322029c3f0916d02c202b41fe8a770d6616e42df80fb25a22a420c9c0ad0395064605387e10fce02b41db8a6b07863dac529418fac16019a055c0ab16f905863b68b110dfd02ae05387e1015645b405592212d8e2db40b08165814e2dca0b0c8cd166d02ae0b080a70fc21f9c00781910156582c0b28701031d02ae54280a716e6064c0728bc50155064e2dc879b034e17dc3b883fd1392183c42b88852be6180c5b141918c0a06440d3879b0ba62db20c8c0a716e617d45b68b110eda2cdc54284ab162d058605387e10c0a1f9c0079263238e48143e087c52c1605840c78b6d02cb029c0b28b72831f019c2948755069a02aa0b2d29b166d05860d085d282af) (ReplayFast.packedGroup 6 0x5acc0648245043200fc04680672822002403d80851ffa3dbc80186710d6e1924126408dae961112042c711048a5acc004807b1ede50447fe86710162086405380672006030c32487e90e3e377c7fa81350a3a159425684cb2bbe3faa03dd6b304325044004828700ce01ec04280c3011a02543908067072d0256388828700ce02c400480a720f21adc9ac8723065643fc8358113022e37dc28e856521ce132c118408d850e019c0588009015a118c1db8329011a41e49ac8839107a1fb43ff81fb00020332046c7210ce2415c05983071bf1021603d828700ce02c410c94110012021483c8671012a09a4311808c812b20e487f87ed1086440c1db832c811b02341968847113a36c2046c3b701a636c2042c07b050e08649ac8839107e43fc3f687ef10860cb41db8621220501ee143806701620914a0880091f123e2c39086490d6e4c3a01bc009071e34da010c02104de01ec01b967300420ad412b407b80420ad421d8037811a5a6c0748095011a00dc01082af01060024080810302ca01ec04280fb08c63aaa07dc5f500420ad403382bb055e00241fe8fe31b4a415c7a292e1064a0d24b57408580122ab41e28af120b101ee04a80ad006e2aa40808789011a00243e68165006e008403382bb0106004404280fb00f5021601082b500ce0aec157800901090596080808d0042019c15d800902ca1e243e692d50cce4a420b2c037012a03a408081030eda1ddc2b880ad07fa061c57683fd012a02b407481030eda061c04681010eee05940b38784830f170435988570f2229ea0b2c5f5015a008403382af00120ff44f889fd0df2108c8c288cf1fc6415c2c491c30e461832081c5430129021604290808203064c04a40e9812a02b40748101076e29aa080c095078a0254074808d24c60edc50d40e9811a5a6c04a80ad155d0256010808316fa00840418b37020604040748095006e008403382bb055e020c0048b1702ca061c2fa802100ce0aec0418009031a4a4421784e509ce4a0c5b192b316fd063601080830576019c0b28943127e1e4c2fa82b5055e00241fe8485091a2d6c9f985bf110e2224857918f10d21b4436787a90eda1dbc5888a2b031a1c84345868f1b123cac313848a831b12fc25c8073093a27242a28b62830f3fd483885610e4241ac284867521b50596294853124a22d8a081c0370042020c5bb4101806e008415a806705760abc04180090eee5b1c8408b77010b3d943298db9200e1c8438b872320fa420c83a82ff1bf60f840578085043254546cb40fba522125438240e98042020c0b240958042020c0538b7307760e640108083012a28ac0468021056a020c008800924c62db40b38b110b064fa416986670e0902561cc808d0042020c0048571012a498c3bb96c704ba416204ac5f30ae200dc01082af010600445218a1f145a0b243b884ab0a5214f429882c71392040c512408d811a008415a82bb055e020c0048777059e03a407d82611e5e47bc1d2827105f6115c04a84bc81f7002472b40e9811a1ddc01082b508750236010808300120bf4046953901d2059c84740e980420ad40048e8b0f961e5c1b58e1a811b008404182af07620ad404640c3887e41ec83c87171ff902d601a889521ee0332042c033063d01eeb6380ad104d00de01082b5011a00dc0108711056a019c15d82af010600243a9935705fe0be4271825903a603a41da403780420ad403382af00120bf404687528043021401b854d010a00dc360960b0042014c321403780f600dc05a800900f60f7c76340b580f602141f186a5123206e203dd60b00f602d40428343067a03ec9068bad115602e4061827d25b214140dc83ab0afa4ee41be85ad21664cea07dc62b0cce229496c827e80f70214b05846905ca0b9c4558011001215cc2bb87cf11da4a9c2cf807b0686252496c8505091e2b9205ac0850356074400480fb04c21b2405a40fb810a06ac2ed4085810a03ec875844d04ad03ee07d8085810a0084b0540fb889a021407d960a810b02142ec80850022002404c86e3122e0404042841512ca0034b2a86c10d9253ac2ed4101810a026420a8965001a59543608009260a0404955858b07550406042841512ca0034b2a86c1001207442c5896c81f70f7c1a24085801202140db841522ce18eca73862b12a211e421e8608810b040407d843d0a260634a0e808482031054455877729ce15a41f9827f003a43d40c383ab254216443cb8100830f113461240fb801211e201bc41500430f74008800908820ad4a0e80fb135225849c38049004206dc96c8447030e00dc37f81f51025111e22082b501f60f744b083df222a423a07dc3df01f507d6028808b040a07d2222c0090de9110600483df1e5d10ee0048f2f1cae0f7c8df43b180220ad41ee82fb04e20ec40b4816711ce117497485188763019c00482fd0ea60ad421d845d00ce00243a992e90762160c28c443b8012115421d83b0887f59f480187130e424012215cfd52ae23f6a20cd037054a3d4a1d5c27f29d622ac42840c5818a0eaa0bec20910ea05f21f7c1c12cd606f21f6c661137504b65968ab2818b0fb404180c512a206a409680a712610fb605381a92836122406280830c0207040de939d122225d21edc0730b6d04b60d484fd0c3903160d480a7018a020c18794f90d31031609680c50cc2)) (q (ReplayFast.packedGroup 6 0x181a18fcfef053a36aa16cc1a908f50b4e00489a0859f0a7c1af42cd80123f7c9998d9a8593002428642c787920ef450b42c189d654ca15dc00929b1099e8db8266819f2afc56180ce856b002475f42af80120b5427e82d6850700245f78adb0522255a044c009011109f60048ec884d70694b0842698012153a0f4c00903d1099e40583fa838300240d089f8826b00240e04103879e0e7413340f780121b9c9f18c37116213dc61980f70dc61b740f184fd020503de00486e727c630dc619813501ee030606080f482074e84081413580121f746324103834e21f207bc009123647940818e3c8043020c07b82e1004103de041813519220aa407b8d12826b020c09a82a91aa509861308269096233941428cf2844f047c11342699fd60a147dd42619fea0a147df425d900e1f820ddc0090375015e02b86f084af00247bb424d90265292118c3bf136107d60d487de83e31e44acc41d38346009a0e8c18900f1073e3268486838b458441e87ff015e143c08c80cd00025a4203fc7ed281101e6a1a88310fea1ae402a807f00f214bc29d9148836f249415b41ab8ff634a20cbc65b0aad064e0048ec2831f002448341878012037c39e93e282cb00240b293ca8207002448c8103030e06a49f1418d80124f8a0c3c0091232040c16a93e308620e6c36086611272006c3ba87e10ec6105a0b2c00906760a5c14e8d5c82c30024348847682ab00242b688ff03c61b043224103801224640818c1111fe0584094815482c31af435f950a82ab002448c810311fe304433084f72a161d8c0088644825318d48a941038cc213dc93880090172246444c8390820316940b040fb80123d5481c828b1f7d03e600487e3186d03a60048ec081ab002429f8ec081a700241ad40c98012196c44c855707e902d60048c3e816700240e240ad8012303a04cc009090502360048930810b0024691407b801203e2033cf63054a41fa01bc009281d00867e282a91af1007e148897680130084033801f019201ec0338083283a007c06480091232113401b81548013002401b80ad00cd00de03380830132246a004c01f0192019c041802100121114497803702063f1a01bc06701060e3c01b401f80ce020c00f80d30119007e00f8009010a36e41c68d66803f007c042c067036e03a200fc01f00ce008403dc5670109007e3b680670106007c00480b3123220343d5406781aa06dc0048d5301aa061c0048067227e3be2033c009030e3be40048edb001203540db8021025202d43cc81650ca2019caef80b11d2d019e00480d5036e008409480b50f32007c41a8067005605940ad84b300f63c5c1b98fa480f702c435b90f30d2e1ff43fc886321fe22540e7826a80cf002406a81b7004204a405a879900f6335c0198066816b01ec0048cc9001203ec160920701f60b040b280d502b6061c00f802100120ff477c8e971d5620d489f80b10d6e040475c8edb100202d434b84b307aa56820b2c3970253007c0c7406780ce01ec010800919ca264c68940d5803e582c06a4103850e401a059c009134a07c499881650165035600480d5059a4ffa06ac00927fe061c160806700f6008400480d51f8e34548038db90252420206ad4d500121eac06a807b0012040c65640d58582064c033818d024203520c9c0091c6a0dd47e7418d8012110a06ac021001206341ba80d51c59063601080091f4a0356058802b01a9061e00f960b030d00de00496e9031a38d414382892d5a00da0c6c01f004200241c7838d06ee38b478b89a31f49061e01080091d2e063403d8009030e33220c6c009059a06dcb7441878eda00241d1806700123bcc6a98eab025302c488380b1070103ee00f960a81a7008400480d2803f00840048129003e03ec0db839e81f7002407d8e14803f007c07d8129034e01ec0108009283a25640c38e2d195a3934728864d031a34dc0f89331085a39520c6cbe903320a540588e551736199472787471425061e094802100124e1c2e841359a26418483c81971f15007e0948135003e04d407d81290042002471696c11c6904d607d81290042002404281b71c5a10e471a40fb826a1ddc07d410380f600241ba8cf681f7040c0ad800901f64cc472b4165885a420209ac15b0252002409a8585283a395a09ac56902b604a40d380210012040c09a85810b36192c2e84135825226940048667222e386a07dc0fb0251040e0ad96d6820302c4015886704d503ee00480210ba103de120907881330d5c04c40e98106008400485d126624ffa069d3310ba101ee03d81b700124ffc03d82cd26625acc4d280b3071e03a4069807b2d665bba074c07b059a4cc4b5989a501660e3c00481b71ca9034e03d82cd26625acc4d280b3071e00840048289036e38b2061c649047a10a2059c02100123f1c8408289200d02b601080090ba2020a053ce971ce20a0c755407b80f602360048d52810b008400489a7011901ee03d80091d8e029c3b2808500f616ec00493fe814f01ec00480f6810b0024064807b0042269c029800900f600840648799156202b429580a7010902b600480c900f6008404c8798814f0a34738408d80ce0b62042c02100123c5c1c68fc680f7021400496b32822032401f808d00ce01ec89386471d563bcc77686b70e421faa04ac3311c91021601080091d2d01ee01080091d2e) (q (ReplayFast.packedGroup 6 0xf0e1bb8457084a0f0c58e43d787ae115e0348b8e87af169c97d8b9486b70f5c1bb835b063602ea1adc0690b4e0d6a1ebc0690b4e006c1adc31b172101a61bb83b7163a01a416fc5a7172901a603491c7152101a616f80690f01067e210819f08061e4c8e690dd10920f5c8c642df803e1c441bb87e7243e2cf4376842108ae0d6a0b8c171084a0b7a37dc3ff04f9169e00f85a717261ec41bb87df02c1169e2d387b106ee006c05d45a7803e1ec42d387df04fa1bb61bb8b9308062cf22d3c01f0f620ddc00d87e117261dcc59e445588aa0d6a2cac59501ca156cae34377803e2d6a1b5c37706d50f0e02984490b4d02ee5c68b950efe2a4405d812f825e274205dd5fb170e1bec44296412d1e02ec07886ed163a55441e18ad68df7069c4a390930df62e2a3bfc77f0f03007c867477fad3a0edc58e477b866a037a3bacff307263c823b9c40304f915de00f87e704f90d1639e873f0689151600f879b0fc200e2288c0df05020b5a252c0db07a1120e37380ef01bd0f4613882d4868b15141be84b1070107de30981f6864b069c2bb431f803e423a167c4a50a2106a6192831f03250586206827c810717bc0de403981ee088200fc1a9068a4bcc00f8083011a0d140d382cf003e020c36089bb037a25a40b0866309fa0b9c170803886bf16e419d42cf803e0b24041429b8c560f42110c221059e0a6c24142cf859e541a110c35f059e400a01ccee51dda3a0c76d8ef71ce2088401c88e285b337441528df2803f0b6400f44c9917e246c2ea42d985b2212a1acd0b101a50d5e4cc8442867b314c231829f18f105be1488f9a80432c24834872120dd007e1ab801f067a132200fc35702de020c952827d12b2507400f8020801300241ac442b801210aa3b8c00919f51dbe0049536832300240c842bd80120af212fc00904bd10660048418865f002419741cb8012072a0abc00902ad05f6004817c8157002405543ef80120fba3b6c0091329147e004851e801f002400747638012220a0f9c00903e50dfe004837e87cf00241f34761801220123a9c009129d1d4600488b88e9b00243cf474580121fda22fc00908bd1cee0048fb286db00241b6419b8012066a399c00917a106b600481ac8e570024887415980120562379c0090de51ca6004971a82f700240bd470b80122622382c0090fa11bfe004890e8df300243dc46ef801224ca11bc009046d0f6600483d885b7002416d46eb801224122bfc0090afd08a600482288da300246ed46cf80125d82365c009249d1ab6004872a8d4b00244c546138012184a187c009061d1a8e004891e8d23002447f468b80122d0a343c00916f50d0600483408aeb00242ba420980120822317c0090c5d19b600486ac8937002424d448180121202009c0090025199e00495728cc300249bc40f3801203ca097c009025d0e6e004839a8ca70024acf464b801254b2323c00929ed09de00482768c87002452f4275801209d20d7c009035d19060048d7c8c7b002456d463780121f1a313c009275d188e00495b68c430024a28460f80124c4a306c0092e79182600495f08c0f002450745fb801236ba2fcc009141917de00489f88beb002481245f3801247a21b8c00906e117760048fb085bb002416e45178012145a1cac0090729122600484888bb30024b7845d5801245622e9c0091e6116fe00488b28b77002484a45b980124e7206fc00901bd16de0048c928b5b0024ade45a7801247222cdc0092b5916660048c1e8b2f00244ae45958012496a2c9c009177d164600489208b1700249f0458980124f6216ac00905a9161600491728b07002440d458180121f6a2bbc0090f5d15ce0048d688adb002477e4567801236522b0c0091ee9155e004902e8a9f00246c8454d8012378a2a3c009203d151600490308a87002467c453180123e9a297c0091fa514ae004900a8a37002475e4515801240aa289c0091ee1143e00490288a1b00246f2450b801240b2272c009206d12f60048fda8973002468044b3801240f2255c0091b3112a60049048893b0024762448b80123de2243c0091c39120e0048f4288ff0024785447b80123cda03bc00900ed11e60048e6088ef002466642d780120b5a239c0091a5d11c60048e2688df0024720446d80123ab2235c00918c111a60048c5e88c700246334453801232aa226c00919e9111e0048e42888b00245fb444380123192220c00917f106f600481bc837f00240df43f780120fda21fc009206510f60048cfc887700247eb4439801240fa218c0091a0510be0048f68885b002478d442980123f5220bc0091ee510560048d92880b002464443fd8012350a1fcc0091c890fd60048dd487e7002473c43f1801233621f1c0091d350f860048cb887bf002467343dd8012379a1eac0091a390ef600483f8877700241f843b580123ea21d8c0091d110eae0048f66874b00247d543a380123e421cbc00919c10e460048c9e870700246e14381801240e21bec0091a090dd6004904a86d70024809435f80123f7a1adc009204d0d5e0048083068a069c1ab81a907050d5e0048083125e482cba5429b8536064a1a4c411080a2d221a2c2d90687002470342d9867a0b6219dc0091162142c4b2433180122cc489986bd0d7e2f444ca85f085b3002416c432b866633ba192c009064a43446c943258552) (ReplayFast.packedGroup 6 0x1b0411b8968825f1b040978968850f041c14381570c82046c2bb842f16750a1e32083df080a0a8414c8287032611dc1cb9133023713e439f87430875004e29783190462046c1be80130e86064c144839705ee189a08dc3190462046c13e80130e86064c14485d70aa60bdc1d180688baf15341ee84b50b83154c034452f84fa0ecc11884250a171544034443b8aa61a1c034413182620b0c27e843b097b0b9c306449f8f7e1bb221dc131058613f40c980d5283a1c4c25c848b1ce6142a098c0e501de041c19084fb08bd004e098801309f6154c034842587c203a425a851a876b0f7c212843a87470e9425a85308263004c3a181930e721d3c38883a30ab6041c09883b5085e12f459d842980aa10a2217c12107f910a637887b108ad0ed61ef843d09721ad432487110db2229c44e913086a7153c1a985668747004c3a1874f02ad0a861ef82a1080904c61f8842f024215ca009c23100a6004c1d1823702621b9ca5782dc874708c411b80e28027014c08380130462190499881930e2208dc15b849f076a10ec217842924fe0e8a1dac127082e10fc4e383b4893f0f7c1f8843d138e0e5a009c053020e1b44320825b00261d5417f82d688b30f7425a854c88ab16e41a140e1828e038408342cb8e861bb2119d38b020d05060a0823281fb03f417b8233a47a041a0afd3d30fcd028e1398093a7a607d2040c6050dd9004e07282cb020e0f8c00983e109fa1882009c0e505960f8c08380130e7a02041c1811f2a2a0ad2040c73d00761f7ca714013a16211e407282cb07c6041c0748233010212b400981e103c61ee41f983b10652208a040c4ff00d213f4211401381ca13fc16583e301de00ec165808106b21d0c05c80a30026057c049435986b202d2219c4330e461c5425e4433886610a2225c80b08ad10ce38b84e4884b12d429742cb86ba0b2a119c479046603a2211c2b50a3612bc0744345885210ec257852e825f0d14097431b8972142c25a84b2862f0fc428984b50ac108c626e877100d107ee3c284090ee507c6219884f0fda440c0fd8625000a20ea0ebcdc5022a35120e6c4b500d1071e5f78c69079e11a2047c08f00d106d616285088343069c302870911c9067e24f806882eb059ca498135084a03ba0b8c2370dcd043e2e5806882174fd40344107820e03143f741078f6e27743f581070f2e27aa083c7eb12f6041c4c6817113c627743db89e9039a071c4de95870369041e4f487b7081a27a40ba817113c62774474819f1362043c2e08107137a561c225922b13d607c4366805304de190c08582dd06c203b2087c7b712f6043c40889ea820f067c4d889dd0f6e1704359810708ae27ac2118454820f067c4d881a102ea23a42eb810b020e435443a86a2833f27743db83bf12f6067c99c89ea82eb1edc0ba9272833f0efc08741758e0605c44f18175137a561c22b827c82eb05d43db89e913ba55dc44290dd237a47bc4c6417593d205c44f189dd0f6e25ec087817913d620444c69587137a3734ac0831682e305d44c689dd02e225ec2e087110fee0ecc11881d708b2487c3c741758e221fdc4ee87b702ea26c41d989e9243e067a0bac17502e31c443fb89dd13c61edc1d989e90ff626340b8819f833e26f20b8c7f7076627a43fd898d13c61edc90f89b102e20c6a3fdc7b7240a09f420189bc8fef27ac4ee87b70fd61e5e08789e88f1f26f40d087b729b645ac17f878f0f2e27a420195990bba543436986a2846325ec11887b68fdf25ec3f5c3c50f6d1fa617f82f305a91f9e37381f48fcb17a40de43adac960eb408c81251bbd0eb61d68df48fc7014ca9f40f985fe0b7200fc01f01f1097600f825c84cf007c13347e1803e20a22fec01f0bf906d600f81b488eb007c23a40a9803e02a2381c01f0e05080600f82008337007c0cd456b803e15aa28cc01f0a311f7e00f89028fbb007c47e4081803e02023d9c01f0f65033e00f80ce87f7007c1fd47db803e59123ecc01f2b251f5e00f96c68fa3007ca4a47cd803e516a3e5c01f28bd1f1e00f94588f8b007c56447b9803e244a1aec01f06b91ede00f89c88f5f007c5ae47ab803e2d9a3d4c01f14491e7e00f8ac68f3b007c53e4799803e2c4a3cac01f16bd1e4e00f8b648f23007c5ba478b803e2df23c4c01f159d1e1600f8a2c8f03007c4ff477f803e2cda3b9c01f143d1bb600f87e48d2b007c5c04603803e2a1a22ec01f08b9169e00f8b76846f08dc2f485e30bde014c2d384ff283a0b540d388768b4f014c2cad41d00f516362c68d528a97507416b4237846e06f22a2c73d01ed115e00f87e0846f507411b84ff00a6006c16b80b90a8a252211bc457046e119e2b48337220908de27f823688af13fc27a85f1283a014ca324425884a50742fa4425a83a44fc0dd854b0346069c87a43d789ba01a21e1c01f0fce15ec37a91330319027e04f806886ef4914034435b89ce4b3403442df803e006cb22412f8d0e1d0c3b840bb8d1e0246346869480d30ddc866806915224ce416f406980d22e3c1bb80bb0842024400d8b8d13a22e4ca4b8dcd170e0c744a240bb81762cf2048c0bb167a02445c983770842006c5c692b11465024600880911116165205dc45706ee0f5c05d812f07ae115c3cd835b06ee2e4c20781a7171a0c743018b87255a224442d8467083a0f0c54892630f01))))) (q (q (q (ReplayFast.packedGroup 6 0xc5e25784b5197d0b6e01e82f500ba1cac0a985be85573fb467684b11fcd092e125801285430a5c732429b9cd20a5c75142959e9e0a5c7f6428f9cce0a5c75042878a2e162c25783451f263c7a0ebc1d7197509b6230839d0ad501be037801284cf1004009425785ce3082125c32b06660d4209fc13f049e0d72118cda7191a36a40e6c4dd039908b619785968443185c03441e784e604c20edc41d0f66445406741d199ee3f3c0908d8e836303bc09a41558b9e01a209bc7cf076649143544131816a18fc319863b11b60b5a097d44d0f79007e05a86330c7e18ec3158325003e421c49b40f385ae1af435f86330c560554a3585f0803f0b5431d86330c5618fc47882af01e603bc3ed801e81e70b5c05a86de81ab18cc8b440cb9dbe3b8438b8ea0813314443e8807d88ae088203cc6ed044101be26e80690f1a01bc15283b880df342c82d4057883241b2021d3d704f900c60ef813503d2184c0d683ee805b552c00140299fca12d47f64013825e15dc0188013005a00a48cf8231013219a44fd855100d2015c0218079018a58ba02bc029002600b4018919f046204f41ae824300ae064c06a807d0432041c18b806f0b1d02660188951005901f60098031005a00a48cf8231027a0d7412181308087015c0c98043002600c40168029233e08c409e835d048608642a184b9087a10c422986510c1e1c4c89795eb0d2501e602b81930086004c018802d0052467c118813d06ba090c10c854309720fc421e8431089a11f4328860f0d6a1c4c0ed875e80af00b400980290062467c27e8230808700a4009802d0062467c11884fd097a004a018c01300620bb4009803105ce010c39b860d0cb21b12021c02d005208c427e8029002600c4173819305b61ab412b8e7308f60a3c29840318086004c17080308087010c1f0802906f9010e01680310172078c02b847707160e341b9845308621134021865b265620d40d8887301e5015e0098079006200b423c82e500ae110422285f30bea0dcc236883509e249e202bc287020d00c624e83e108f20e2c02b802900fa08c432c8479006200b4009851b00f20d7412580990cae0fca04cc46b08d2111c0d88a1280fb00b427e805788f2064c14783b0805b015c1af83fd005a176202bc02d013100c601480130e8e1d04118402d8052004c0168031053500b6009802d03a200a41ae82510e5100c62948013062a079c02b86cd005a0aac42088b707c207442b980550052153c0188113026e0f54065856706a612d4116807d0fe2448ca1587268197004c128891a805b004c1f081d100ae099c4ac8029002608c40168317019604dc22c40cb8052004c083807501960a5415083dd074a0bcc177831b0d7250d4416883704da0f2c39d892f101a0fe41c78438852b00a40838013019612d442e83970a9a20b429882f305de20dc18d85470d7209b41e583d30a5624bc406846f071e155a016c29506ba0864016851307ea158432682f3113e122c432866f2b7500b61ae821900aa0e8c1ee82f3096650d441887f5005a24bc1fc43a380aa0d7410c885d1ce620c43fa802d125e11ba1bec51b01d239cc1f94295822604dc2a683dd1e0e0fd2133c3e103a204540838267052a0df41f9811510561b2a14ac9590025099e02b8013067e4faa02bc3e103a200a4133801303261834097829504fa109402b854f0a2614541cb81131055015e02b8113074603a478383f28747159c739857280af0d7417382e5074612ac1ea85670ae61c4c02b43a385ca041c15081151ce60fd214ac02904ce08c43068013074601a42af82948747099c1be4397820e0454172854c86fb00a421242a1820e045417283dc84cf004c133874b04f9099e009825106ba00a413382510d62550c2af85cb22b5099e306801304a20b8c32f81df04fa1e94376951904cd074600982e103a2183214dc959046107460098243123500a60e883fd005207440098079052b041c1728622805300a40c982951d25015e10c80570f621bb2146c11d02460f52144ccbf054214320e8c01300f213ec08381d105ca0f84143c2b5023a0e0a0e8c0290c1901e6009805300f106260c985bb05ce1a9438f86ac829b011c025813480f33fe42bb4029829a01e4014812f09fe198c009834b09f2123424b81d1067e06220e8c6e90d9d062603488bf0536162425b817a829b13fc08384f90c6d01e60978286805304bc27f86630512441424c8029009613e427989bb00d2004c2c486cf096e259c362817b0536147c0a6821903a20a3403c81890ea611ca146c3ab051a15ca03cc079071611c20e8c48708fe07442b642a1823a045420a42898cc604bc14c89bb05110a662f385e10bde284a144c12f04fa13fc00982990f8e0a2214cc491034a068c0d38a150c62452c1d985cb2b9a25543254289a83a18f4896412f80a6004a08dc4df00d1004e08d80e50512004c27e811a8027004c08d807b0542266c2ca83b500d20a642a887dd04f9004e03d8299025e041c08d84fb0a7e004a150c11b00f60a64097810709f614fc009845e853304bc144c107056a0f8409383e2830f177c3da412f81ca046e0ab81cb025e046c0c38231050f198c4dd4187850e046c2ac8576823704bc14381870236051417f8758830f04bc3a18237046104be3608969025e01a41438555030e1a9c465412f825e) (ReplayFast.packedGroup 6 0x65e07790b1124a22fcb494095807e115404a819701c6249445f829f0845065e0cb82b5053e03ba0cbc7230a72058406a831d01dd035600d87c4812b115404a80d501dd0366087861881ab249414f80e8812b00fc22a90b10d121c84236809501c60d6445f82f9053e146c0e783f2812b1154858868908da03bc1ac82f9053e0bfc18e82b507e6089c1c1403f807e086406a83590c0e02540cb8219042d032e06596311d4e1c8c7774095807e035406c82d72822025206cc219044642c406c4223807e025406a941105a9025604a8cb5044632c2112d54f02e9087e6418cb52e9e041a0dbc2ab020d065e0cb821f044a39720cbc0950e5a39d206ac0d501b104ee447811081b3025406c8e75045e396206cc223043a397206ac03f043206dc22a4095807e0294a088219007e02940cb809502ea00fc052865f0cf6078410c82f70602569c1ac839506c6181c32286e501a9025606c809505ee0c0411d83e119660f3c65d409581b2025411d83e0812b00fc0a0814909f6029410c81b70cbe296485880d902761c443a480951d2e3bcc6e78edb0d6e392432890e50dad025620193a70e22025209dc2190cbe29640b0832701c5036601f80a5043204ec06c8197a63e050206cc03f014a19ec10c82f70602569c06c839502ea0d8ca3994b50ba504ee0529411007d03661f18e850cc20f3c1d08e9c814b00fc33d81e10432065c5fa8bf31cba08d465a944b00ba04ec1ac82d705aa04c432c803b0c8a234c11e82f501b202941d883b485eb009c37583650cc205d211ec03b02f221cc05080d88277065c10c803f1cba08d465a813b28960bdc17a80e0827719ec09d8316832f00fc33d823d043204c41b881970be90c5e1a883a485eb078418b827305f20bd405c82f7007624ac439803f0cf607843b0865b032e234c1d7414990f6052218bc03f00f61b04181c54512d108f601f82f7062e0c6403d9311060608f4a25431984de0c5e10c83428607086422a807b063213f40a4423d84de069c2db865900f5065621d82dc807f06547518241007e32d20cac2192a92065410bd0b108a900feaa48219007e0654b2c8216807f552401f821907c653241c48ea8842f0b4422a4195843208f42378471053e552411d8223198239f402e803f062e085c18180a1014a05e40aa81952b560e247754303807e0a7c1d1830305f23b341ca82dd1d220f3c1d483a701b21bac0ba43a3922a11b42238160862f00fc340891508da0584223868108da18d4314805d1802300c1bf80a1014a0e8c8b7817902e6248c18b4471847a3b9a236cb0308d911be11e80e888db1d540b04395872a0eec0ba435181be1bbc32c861082170d4408541758efe0f140ba428393760a0a235c431021d0cbe273832e876b0ed42da4175944205d40628b4688c3006c0b0417582ea2882045c08b03d105d60ba8777168a174c2b8815b08c111a6071810688cf1b9c0b04461959622f2119c3390465117e23a801288b7014c0b04459905e037a229c37d08491136071845486e7067c292416186e6058422d8161238e058493196d082ff05fc227859a82c305842d3432f833e14820b0c161089a2d3419783b30df511361978aa906e60ecc90f955f164d058619781608227044cb6f40a58226029221cc1130871028608980a08223044c088435d82264eb20a5c11306b9041e0a581068287050c0834147828e041a0a4c149020d0fd61fa8106813b027408343398672041a071c0e3020d111e2ad8106867f156408340e581ca041a09ec13d020d04e609c810686470c8c0834087810e041a149c33f020d03fe07f810681b3036408341338266041a0c7c18f020d06260c4825e82070a4c08141518032054214dc29b01d10a3e14782b48393178c0e444458b1a09f216cc2d90a1909360d1824c80cf019c25440c181820afa15ec6cd057904b60968694882f1b5420b443da736064a21dc2e101f90d661ac81ca803f09ec00f441b88361bca012c59b0cd9008e011802484d7037413540a5895a029221cc4ad0ac910c62568498885f12b4358406989c201a2212c4d900d1106626d8068882b132c0344401891a01a21fcc49100d10fd62aa806887e3133403443df898a01a21eec4c300d10f56260806887a71a9c034409d813a01a204bc09700d10ef6350806887731a7403443b7891e01a21dac4c700d10ec626b80688757134403443a589aa01a21d1c4d300d10e5e2678068871f171c034438b894601a21bec4a100d105861d9816086e70dcc197c0c5065d0dce2d38bb717622ee4a5c83b7078a2bba11cc26f0779039e4018d0f0472039a04acef31d563a5c04a8dce86a71c441d943518aba01a219bcda52c2637ba08ec11d19160464650411d823a048c68f43339bd6367408a8d0684af16cc2d88256850b0a14753425f84be064a197ce470b4d0cae17b831baba605160a28106862f03b416e4285998a04846a741f98e8a07e414e82851ae1080649385a3066e2fbc9ad852100d20c5c18e8285040211a218bc5e90bce310c62284af0f410aae65a95db024634fa14bc5e508ce1402130c261002500a626e8069052e0aac0148cea855712bc25b8ce8852f13741558068852b13b422e426389ba01a40098263052a0c5c2588ced052e334218bc8211fcd098e26e806900260c5c13184b70f9200a2131c2630025)) (q (ReplayFast.packedGroup 6 0x5843329133013e0484194800709f202f49d293e50a1502f66a88f030fad027e0e5803f013d02c602a80b1003a02f407082dd0b3e050474686ed05f60fea070c45500aa007405e800502ae07bc0f680e11d1a018c3a4814105ba3cf41cd825d0b3e509c22b40f982ea10dc203878481c318549d985cd07dd02f602a80bd019b1d0c74640bd80aa02bc058c6151d1902be1d98e8c813f3a1473a92951a7d0076031800508aa01540a0839b013e199439886c503da0ae4746830715a202c427c801d021e0eca00ec3070e621b1435d851d003a1644057922f0e1e19fc08d401d872a05d400e8441079e2fc200ec51d01c202f400e80cc817b1e9c1b780270ed202f486940e1802e0184a9183688163050439886650d8a1aec28e84390c02185401887e502be457a057c7bf0f860094b9b83f6813f03e40a0406382820c14746814108aa0014123800100aa0a140ca82f70cca1d0c0e5816103da001c1f18e850282018c1cd8301040e080c5688277013d001e090871b1a9500160028e5d01be0f8c1c983791d524e5c74c400581be000409083fd1a720e4c1bc8d51272e3502000c4550002037c0578cae800332d41f08c83053a05040f68001057232cc0588005198203846588305050a1c6ca17931512f100166418cb507c20a7400082b9196602c40ee8055007e091c6588465000a0a1433986b9285e20e43f681ff2206001c1cc90a309f232f4081875d0eca225c32a8cc682070f848438387194d001639f81410a3a0c1c35d922f15a21ec41e7839d03e100066648cc305ba32d402a814100020bfc3a482850e2e0582000ccc305ba32d41f08c83053a015401f8cc10c921c840b0873901fa0a1465886b500020cb442288930db100061f0829d081a22b44519123283e000400288a881c3330465a83e119060a7402a803f057232cc66480b10ce20a740a0839b0e86058438d82850a3a0c1c56883cf02ea17fc132883907321fb40d7941f00a2009c066d369022102be1f0839306f2331c9cb8cb680ab035410f81b7024e041a019c5a10b621092015c0d500563aac0818033024a03bc6a940338056040c071802f8736041c0a380590e1500ae07080530066332405780e51aa6050c01582e51d2e11140588323058a033473887fd0ff200bc3f98eed0cb20bac74195b311ea0154ba98ef70cea1842057c0e100a60584021815d01c5010e32985048067038413e80d50272354c0198ef305520ce2019c1391aa604cc6e780af1eb239c402180330566033474b87f9038a3bdc1768e83043a2282070c45b01aa14ec070827d01aa03bc21a81c11aa6194c43081750412140c09182e519923a5c02c83df079e04449928ed281c318746068c0b04fa03540a582190276058429d853d0692069c0de815d12c613fc77680e10e320b9c77b415d91be0b9c2e84149865e067c971413b80a6040e0048eaa81eb1c4429d842f27ca21e419140e19db60f5c1278e710592076206ac09502b9032e20e83cf0c8e05d2061c2df0dd902d616b84ff05a9027e1e78174812b035474782b5012a02d40c082911eb235248cf84ff013d02d604a80b5049e035474782c51dbe1adc1618d4901620ad409a95ab1dc61e8c34b882f1da902d604a82c51dbe035474782b5197e02d476e809f048220bc1a6824302c239ec38980551dc2040c1788eca816b025412881f6813f3b7465f81cd1da902567508009012a00fc06a8e8f056a032c04f82d11a92038405a80b1060e0c141298ecb1cf63b741e7839d228d027e750809501aa3a3c76f80f5048a094c73d8edd013e030a07ac0d51d1e032c01f82b5029232fc18383051d9639ec02a810281973a840048095056a3b8407a82d1019611b41298247197e39ec2328d6a81eb3a84004809501aa3a3c15a8d49016a02c4129942f1dba43fc232884327cd035606a815d027605840298ea101c202d404a800905fe03d20aece67070a0ad209dc71101aa047c15682b91d4202d476f809504a6027a08fc0d5090244cc76f40f58572094c23640d581aa0ad47508009056e0e1473340d585ce3b841588bfd17fe034c360805316620fb4060815c81a73b7c37f919f1dba1c4c22d40b5abb6041a04fc7232c1102763cd8456808b1d6c0b04009812a035400480b50df201ec36084ff0172011417f809f0606098c047809d012e04ea04fc19f297d0116004807b016a1be445880b903c60a3c2c980d5012a0524047809d012e009c437811f0ade03d46dd838306f23702004c0d5012a0024044913307a608dc0e183d68013077c06a809502ae034c02280b9042e0bfc17e8149011e027c04e8027064205842c182370a02058cb178008842f032c236819787a6058206ac0d5056a0a3c14f829d1dbe4cc46a440d581aa065ca0e8217053e108c4938012842f5a4c76b89270962330a0cbc0d5032e06440e54197a662035605a86f900f61b0427f8303044d025601f8455012a065c10b80b500f60a3c111822f1376039418e80d4845f025410b828f00f6065c32c8663044f0a6c21184af0541088e29c80e4842f03bc22a419788aa065c07741cf87fe101c3c44197812a065c01f80d908aa02d403d8321051e0c740f188b102c21f140d382370a6622043cf419781ca115204ac03f08aa42c404a81931dbe11940cb80d901ca1f14858853d0a664c7c0b087e30f3d) (ReplayFast.packedGroup 6 0x28a0c9c0ef031f033c02680df05aa0afc17d831a813f0134067809f008e010409dc32b05a9027e0f080cf009a03bc16a82f7013e160402e831a813f013425281e108aa081443a8813013d04e63dd81ea825b198c32e846c822f1f84213812c81d303a408b8192822b284466481151b9d033e0268275019e0fe409c82e505c20ac409d81e3019e0f5420a81bd0f7a528c1f7413b819e100209cc04d09f213ec03b40fd81fa0b52067c139019e01340298274819f04ec026843901de13e413a807703c60cd413782e105c60b941739277257206f42f787bd008216bc3e985b103aa0ecc067413b89f204ec09cc3390271033e217833701ce033a09dc0c5027603bc04fc09f026904ee09c804d027612540c78335085d063e0778077078e0044062843501060b9c9d9807702c20cd417082e305ca09cc1ae818103ae1f4c0d980ce82771d3c9d94139809a09d2056c0ad08561c9438e84b2822f1c4c24e4107ac8e041661c8160814731b4629871d18f5025639783ac80a3005c0b18580809b03bc09a811700a203bc335804d027220bc929857d0af2100404a84f90146021c11940a381de06f42dc80a3066a03bc00040a381de08640ef824f00b2072416e8105020e028c30d410781de07040ef843924ee5c7417e80a303b604ea04ac13900a203bc0de92530802045c0b0882f25860b14083853b0129041e0438106822f014409c81b124a61004335804d086220bc1a68051002e045c37380ef05ba06740de92c30002111a08bc5790dce03bc417834d05ba006c028804d0cd6077c2dc81bd028205d40e48253010e0414139844b2c8e0bf408b405181de00c2016c7771a1a014401683290fad04e6335804d027220bc0ef926103d10086010838904bd061625d8587097d060640581f482d30c940ba416782c20ecc61c415580ba02820a8c03d0391045e1668117079a04ea0a2c3b31dc902be05781e50ae904eea108da4822f37847e781171b1d04a6331834a81eb32fc1448063079e21fa05dc1df0c6201da057c57503c60e52056c42b087e1c6c272407f8a6a14f458f406f8a3e05ec38c858880a336e468a812320e900d60f281e30b3605d42ee8035079e0f347d2403583ca078c2cd81751a121772016cd89024633ca002ccdf079a0742001c005005a05c40168003015e0eca001c0050c6618a41a58161005a1004001867b0d0230e416282b3006a41ac6d68f5501763efa01ac53b0671000e01685790c3e0014319862906960584200816702d2058c2b480350cf219dc33a842f0efa02b410c80f51f0641cc63685b5000623248af8d0d0289000e6d68051031e000c0c287fd073201fa028c1131a1900d60168579000a1004279806f02d215a400881ad0c3e0014319862906960584086803518720b142fa403580a219f407a906b1f0636b4636868f283e23248af882d197e06ac6fa402d80de05a42b880050022140c7818819238a139c43a838f00a200b40948f3d0dfa05841d980f520d63e0c6d6905d0d1e1a34a0f803527d904a631a820d042a44a41b6402d8022206443a805100de47141c7859f1e06140c2738571000a18cc314867b0cea02b4094816106960ecc217802d0432504407a8ee91ea904a633a867b0c6a054437380f70d3e24d2016c0ad02c20d2c1d9842f043203d47c18dad20e63434016942481eb14dc2968b9c815b1d043ec8161069610bc07a82c505660954586406f825200169d28181015a14240aa813b02c218a400880ef01ca14044a8818909ce001c29a83410d4a01bc17382e504920b8c12b85751a6a00120c0c0ad0a1242740aa813b02c218d4319862900220ef433b881901de03ac072850112a214ec0ca86a5114a0b8c43581bb210e1822056c181015a19d433c877d02aa0ef409d8161032a095419a8013000e14b41a7419581be03bc072853b06810606056815500220ef4314941d052e07b421880ef16224b0c282831f0d46177c275857910e64cda056c0ad283a03bc021415f821e1714218415d8a6a001a0a1c49b0bf618bc11440ad827618d40ae83b31cae050c843950d243e02b4077912b121902b60cd874d015a021427a927882bb05540ae813b0c5206040ca8f3d02be011c31741958276058431a86290022187c0fa878703125c7c23a418182aa03bc3bd415f88d617142bc83b31cad057631a820b06d90556021813b02c218d43198629002203bc46580e502960d042888751034214ec03c814783ea088209dc0530275050e31a86291c364514797413b8276006c319869f0cee050c98f809901dd050e22c850882771bf4236413982aa17242184133988a313438a8c4e824f10cc0c9412588a205d2012c4510049047630c80d50a76043a076c0ed07a1046e2b785e50bd22bd4013410387ea11a2066c40502320e42058cc8502323262057c0c5026a438c04fc04b07dd018e08e833280ab05dc0b980ec807f067c003401d86fa01a2003c41108161e4a002c189209a0b6413684168003001400d8007007e0004031801d050a001402a8ea51cea1c442148e8c80ab00fc0ab87110242353469d8d570b5a006c2144007800a033402a4005815e1154000805502c202c400e828500c600140a0839b000e0b740ab8915017e07bc0f6809f17e618049c6850b27ca19e433b80e191d602f68af8110813f048438b8d4c800f))) (q (q (ReplayFast.packedGroup 6 0x118c93c8f2e81b70fb41518c2d24f2176a06ccbe11ace49e430540879856110c15282a318ee13f45ef40738dda02ca02ac02f03d2044a018c5ab1f9900be01780e50b7206f42f185e9010600c414984c90e0900c601780e5037a06942dc830f153100be072833908aa0e6c03980e5067211540178233006203f412d402f805e0154043825301c608cc018408780aa1132017c055067200bc157826f088e0cfc2bb8175080e0ffc3c54073810e1c2a038c17500e203e420383ff14da1e4202ac0d9005e0cfc22380550cbe039406d8b0700e60b7416987cb093e432c5a581a7122206fa06dc9270026197c23a81a708360cc437686f480ab036402a80e501bd03660178447067e04f406c829309920ecc20940d9805e04f422383f50cb221e44dd861104a209a2063c6e7008502d60878166815f01340da40a592d204a41eb408182de1d8a03fc165226607e2037c5e50a05015632c8545069626ec098404380aa1422017c0e5008601bc01783390526014c072896910f2196435f86110a060eac45f807f08bd01be01782930672014c0b080e5010201bc35d865312cd01be072802f00a6058419c8293010201bc04fc6530a0501be0b08663117e26ec03740818a1222fc0a1407f8c6226ec43c8a1505060e7c3e382a680e71bd4583818c80e30f2c53c84070c0501a639e80692c7900be072802e80d308dc02ac04d01bd014600c8041010210c2023c0ef0dc2279a002c8c90225000e0028339066a014c0a6805505de0b940238377009a000c218866301de01da001c1610a76013430080f1019e12142b484952502171407780770dc201a4062918906ba32fc03988f313da1e040c0805122be0424013858114020b040018e0b100e282a034c53b1fc2202403a868f10d20612023c0cf000a014c0b08339008e14ec1ad8068808f00142fe800500aa0b941778047019e01347aa83811f0641cc8298fbf211220e43f681fc80ab033c06a8055000a014c0b08339019e14ec1b9806980a6058429e85351739015604f8047000a014c0b0833506720c54067853b0a6a0dcc0628055062637640348175089201c41638a01077e2aea038c79f0f520f043cc406982c214ec29a80690f5210043d793470f2501a629a8069149e28045a78ade80d30f2451b4055819e0014171918904de05d400282b105c60acc13981e3018a014c0b083390a76033c1b98535066a01543ce879f0f520edc20092c3225601c40b687af0d461b6c2de815b0f56062c945880e80ab033c002805302c20ce429d8373018a14d419a8055078a280202ac26f02ea001415882e30566033c0298161067214ec1b98535008e01541e489f480ab14ec210806307560d1c08c8dd7045637b2023c00500a6058419a8339019e0bac174809f0a760dcc023817500aa01fc0529449018a01a2052c07f000a0bac17081e1029a083c13580ef1026160203fc00500a6058419c809f0a760534077840107dd01a60b0853d0a6a1e5403f80ef083e018a02ac00505d6033c02981610672027c29d8373066a084418f81610a7a14d40628ab90f29011e00282eb019e014c0b08339013e14ec1b9853d0a6a0b8417481e1029a0cd402680a50c5218cc33d868504261a0c034886f02aa0e5c1fb85eb278e015402340a5800a0ba417083bb05d6033c02981610672027c29d83730a7a14d40f0814d066a013405280af00d2197409c406980d2167c08794790dda1a6c56c40af8a760784026838b227a21bc2bf83610cc6009c06d8076814b0eec0f0805d02aa0e5c1ef944910de05e41d493c707ed028e7bf827c813f033c06a404783c2046c2c8886f10fa031c249817322dd00160238005009a029402684e280b71d640b04047800a08640268047090610ba023c04d000a0864067812d008e120c35540478756013402380050cf60ee41d9821a808f01340678005043200440238601025a027c33d86790cee02d400d82cf04e2058421783f107f208843f380df01c60c9c09990bb11d6016c188830d04e209bc439845c813f033c0028219025a006c3554047800a0864067812d008e18e41bf95270d5e514c0854047819e04b40028219008e033c096815f0c31011e0238041031e1f5421783f880b7011c071815f01c1012e218801b028d00b63ac8104800b027c02d830b019e001423682bf08aa013412c400581de033c096809f00b60c2ca65831104e2001407f8135009621d49fc843102050016051809f00b60c2c13889410622532c067812d009a079c06c80af0202033c1d5864107ba04b406c804d01be05d4373877d0222018400293c70fa6013406f86e702c2033c3f3802c800b202c46993b103020012057c04d01be028c04f805b061609c418880cf025a041c05786e70cf24f92083c0cf025a027c02d8311061609c405180d9299604060be8059000103662ce83f1015e15e409a40af88621df400581108147016c05740058ece001202dc09f00b601340f38193009a02d40f180cf025a01049fc843108da04041cb86e701b211b4020812d020e060437681c90c0a1f04896405b81de064c020804d094a079c1cd82d500a209bc01381750736013406f80cf025a1b9c02d92810103060440f405b809a037c373816100b6033c05180870102073c05640a382c2100429d8144810305842008569019e04b430890bb0102) (ReplayFast.packedGroup 6 0x52c12880e7010d02f603b82dd04a2052a035c02f00d602f434582d6817b052c128803680d700bc29d85350a7a0004988835b00d6052c12a837700262e7c207879480d7196406b80cf00e602f427b84ff005e14ec000801901d605a406f80f325fe061c07e89270b46106202bc001005e02441908057188e31140358517045a077c32f80bf019e0412035c09100ae0004069806b0351034e32c80f080d7024400080570a7e0d0202bc001005e052c1288057020603ea02bc001005e052c128806b05ce02f402b80d30935040e017814b04a200043528659019e4c4408380c3024a040a002c10f0849000600280ef0001002e388800a802b1c4400a412b8e224312043c711010d031e0638160816b1c4405a40a58e22029203fc71100fd01a6034816080a31c4402841298e22060208fc711040102ee38880ba82331c4408f40c38e22030a08bc2db02e900960128174822b08e40ba411182e20582085c3cb052904261e58348820f1c4414c4105854e05d204ac09502c1040e388813682030f2c28840ff846e058201cc03902c103f61f28174819303240ba40f98a8a058207bc71107d903c638889ba8137026c0ba40e98e5605d2073c15902e903961e5864e81c71c4458340e18e222cc206fc2bb02e903761e58b4a81b70f2c14040d98e221b1206bc7110c6103463338174819f1c4443c40bf8e22285205ec71112d102ae388896681530f2c4b2409d8e2244ca049d63d02c1024621a8174811b21f40ba408b8b3605d2041c1eb02e901f68c0817480f70f2c4584079879622aa039c7bb02e901c61b3817480d709ec0ba40658dba0582030c73502c10176397816080b31c040b040558dee0582029c6fd02c1013e388870e806b1d5c0b040318dc6058200dc73d02c100660d38174801b1c44376400b8032060446440018002142c01780c500160d7400d8005019e0cd41cd85f9001a18542fb85d5026a170c0c08150801b0014000850b005e0314005835d066a15041e393d500b2044c00681108017000400580c50a31005608880930179002e00080c5078e150400d8601000a033c0178011001618542ea82090912170c3708181017a0cd40a0400b801600041e38541000a00bc19a82af025602fc97381108017077c00080c50036001406785f70baa04d430981a30f7a170c37082c5028201840328e3724a606048614001800a033c017800b002200542ea82c508aa007c00040158016170400a83b31ce1007e047870a802b001400585c1019e115410c81d907663b6a005c01f0022002c04584548017007c00280cf005e005421c84e70a0e00440f4800b0bee068c37085c3006a0b2c0848030806b020c21c87df0e1a1522018c005019e139c283802f02560b14159949f0062204c02785808063129c0bb927705da01aa00fc02f003e001406780150872139c2838135007a044c25380590a4e00c438682ca8063007c0178135007a044c02c93d5003e00bc00a843909ce00141ae8219019e141c0b082c5056609547768e711d2e02446a9401f800a033c01780150872139c28386cd0062007c08a8140803f0054018827d0b7205d40028209026a0704067802f0872139c28385c30a3a007c01a8001058a0acc9df83352c9a0bac43a80ab039e18d430880e6803f16e400f4031802a0eca00fc529083a01c200ac005019e1b9c2ea4005802a001400f80df05ba00c42f681a5034e03444944031800a06f200fc02f003e05841908015000a0e6c018850b0a820f1c06283550b7203640d2833b0e162a64583944c8063005400283c3003f0054002874301ee06442bd4005800a03ac06e801509fa007c494807a803f13f400284750c190016075801509fa00bc0d38053003e249c02a86010036142c2a080c506ba044c122803103060014228879b0b0a58947e6400582c205fc062860100e60012018c059002a169401886c3289a0fac18840058642044c0c1805d000901ce0b083210c2a3aaa02ec3d906f6313417e86d3022e310202ac1a700aa00c43e881a700aa13f400a805d1f9a115c19e405d89fa005422b835680631694018405580a603ac00a84fd06fe1e6c02e80730166170439c944d00a9017600a84fd01d6007c3cd86c91276027421e891d053e0dac1ba401f80a6069c075801509fa13c415794650ea23f341f4879b00f201f43cd8015003e00bc00d8541018a0d74089805d00b20c44387922f2881014e27e801500a601ea03cc0150b82142c03c405381d6005427e837f00a6113c2b140538a7e014c00a84fd06fe069c0dd801301d61a6437480d70c5a080c102908703d2199c046405389f60054017801b0a16014c0b0408d88161044054405386423a7a00ac02f00a6052c00a8199048604fc128808d09f6117c0d380db0a461f34376879b1f99036e3008053011a13ec017814b002a094409f82430332069c7e6879b03ea148a06cc01302ea099c204860303f60f6c3c9408d8b72005409f845e810f07d41cf4015810e13f400a8268810f00dc00ac015011a021c3e682e305ce014c06c83b302c2142c06d87d30b4a1e1c865827f0c564f9423a80e881b7179c2f7892d01050366043805303e9005604387cd05ce014c0fa81a704f20054a3c85a51f9a16e2046c4fd06bd021e0298087011a28541f6864a810f0234043805309fa13bc1f680d901b6)) (q (ReplayFast.packedGroup 6 0x1804010800d000e078c0048011000601043f482e70086170c0af861f02520724351801b07be007401c811b029d0076008801b08020014012800900820004006800700060b9c02185c302be078c02380210c3e04a40e492530d45006e0128001002200240208005001a001c00182e70086170c0af861f008e008401780510225005e0898017003617140b5401b804a180401080010016187a008c025001a0004004876f007a001400385090566170c03794c503c6011c3008021001e0044110810f08a604a400588db0072054c3d6876a80230004002800d0ede002401e802f0226003c003850905660d7410282588013001c010800d000a003c000802f0012000c28483d7056614ec00d8029027625ac194825b0f01002600680010fd20b9c18d4007804a00840068005001e0004017807705aa170c008853b000e043c01883d7003a000c01680090256018c01580cb004500c60128021005e14ec0878005066a00c400080470c02003401380410802028400592532885009e0188001000a009402386010042003401a802e8023001400682d5066a00c403b85c3000200940238601004200bc008835d021e009c01ac06f006a1dba013c025005e0d740878031000200140238601004200b402080a10016179c0e380828023001400680770b860b54012800f000200bc01383d7021e00b4004801d01ea00440414027800232fc002800d05aa0cd4010801b004e00ba018c0250042000401782210a760d7400d8cbf004f01d45034025801a0014000802f004e009432980910a06013401687e927aa218417380a2805b0014001804d001a0bc417e82d4804f0d4c0104025800a012a011c87f0161008600680050002116c063401f800a070200cc023293a009a008c08b00e5003600280ee80130bcc001400780020522002c02f000a116c0048011001a02fc06b814b000e023c04b824f0e0e160c0b18153298e176a008c009005e00140a5800708b6003406b801e801b00bc002814b000e093c004845b001e00041bb800d0d4a0b9c2fe8778801b00240028377000200bc0a58007049e116c0078189011e025c29a853d02120044042802500190046002800900020b9405e40078012001422d800f00020f5c1db8011000e0b9c078837706a61de40338c950e3241e2003c0110012000400783d7076e1214002845b000e00dc27f80d902f61c6428f401180020024007941d07ad0026002802f0002116c29d80d4800f00042c486a509fe3d1c7dc828b0a1d0016000800501fe003c40c84610112002401880a9000e016c04d8456800f0224000800501fe206400480a9003201940188011000e00bc17f805d00a6025462984f7011900260008005001e1184236804500b2115a003c001001100160178321000a14ec000802d068204641164005800200b40028007283a0d02003c02f0002003c016846d000e0bfc197815d04bd001e016854b000b0004007802d04be00bc1908007045a0af429a9003007e0012003c02d000200bc190800f00524a249bb846d06fe097c02a80b905fe037417e832f01d200ec0138071000e14d41a094b5004100ee000800f0052017c0028ffd20061c7c772402d80aa00bc190800f0002033c27f84f70052015c03d802d00be043401d8425000a167c05a807d025500ee000802f0642003c02a84ff00ae03dc04e853b0eea0d12016c055000200bc190800f09fe00a401d80570172027406b80270ade00b429d81130b320304126402d80ae1b0402a807b09fe033c0078001005a1094002859f016a01f417f832f009d00b602a800f000215bc02b807b0d82033c2d4819f0182034402780c30059015e02a8001005e0c8400784ff005200ec06b80cf00ae029c143946b0d22145c2c583e7000a0e2c0cf812b0f7e02dc0e99154800b003c000800506a5015e02a8001005e0c8400784ff005200ec27b80d701c2038c0c3811f025e01b202ac02f0642003c000815700fe015416a81f301c61c6404080ac80ab00bc000815700fe14f429d8535019e003c04e80f10d82198c05280ab103253143b784e700f2045c01e805509c6096402f800515b101561cd802f0642003c000802702a6001c068804f0855012e00080ef0006027a01cc0ed004d00d601e800b014100ae144828d0199006e00091f5005d003e00780010055003e007801b005e000408e401b86a6003e007800108b600d400d806901de03fc28084e900f21a2c080403588b6000401c803500d6015407780db016500e622d8001022203e4233881901ca249c2bd8261032e42c2007c087001e000401c80ef018d00e6043800f08c2000407f803900360184049850109d214fc22b8099044a1e0c918836c8073006401c865f00ae012c01c4087801e116a035c0010dea031a02bc951125e06e2025c53f0de9003e00780908027000402682b90a11003e01780570a7614d4000832100d6034c02580b9010e02ec0098127124e0eac33a82fd0d8e10b484e80c9071a003a05dc00101760bfc05ec32f000d02ee000835b000d021e035802f0a7614d4000814b05ce09541ad80070025012e03580d3005e14ec00085090cba10049fc83f9010e052c173809b04a2012c0cd4087805e0c84000824b0636048c17f8d830e2a3612035c02f00d602ec05e8659017e033c043876d0e660412043c02f00d6) (q (ReplayFast.packedGroup 2 0xa409082308013001c001800d004a0004002804d0ede012428485c300de011c00b802e800f000c006801f004a0004002804d0ede012428485c3298a01bc11f92271032004c05781df008e1804010800f005e088408783d7006604a40058015004e21d412280192c5e0c240858114800700040028025008e) (ReplayFast.packedGroup 0 0x1280c500420034002800f000200bc001804d015e001c29d8009197e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30592 : (runProg 6 (evenMask 217) (s30592,get4 s30592 0) p30592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h60 h64 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,Z7683,(R u1 Z3 1)⟩,⟨Z960,Z4945,Z960,Z960⟩,⟨Z1521,(R (R Z6274 u16 16) u80 80),Z1521,Z1521⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7175 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z166,Z3735,(R Z7851 u64 64),Z166⟩,⟨Z1095,Z5272,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6714,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4116 u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1191 87),(R (R Z5491 u60 60) u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R (R u102 Z1990 102) u110 110),Z6853,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u87 Z2822 87),Z7406,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z557 107),Z4773,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1316 26),(R Z5788 u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2203 u110 110),Z6977,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3018 43),Z7553,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z7771,(R u65 Z30 65)⟩,⟨Z993,(R (R Z5009 u60 60) u124 124),Z993,Z993⟩,⟨Z1575,Z6332,Z1575,Z1575⟩,⟨(R u49 Z2490 49),Z7200,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z188,Z3800,Z188,Z188⟩,⟨Z1111,(R (R Z5300 u60 60) u124 124),Z1111,Z1111⟩,⟨(R u107 Z1818 107),Z6740,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2664,(R (R Z7337 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z365,Z4356,Z365,Z365⟩,⟨Z1217,(R (R Z5690 u60 60) u124 124),Z1217,Z1217⟩,⟨Z2044,Z6895,Z2044,Z2044⟩,⟨Z2853,Z7428,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4801,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1397,(R (R Z5847 u60 60) u124 124),Z1397,Z1397⟩,⟨(R u107 Z2230 107),Z7012,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3153 u126 126),Z7579,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R Z7790 u64 64),(R u65 Z65 65)⟩,⟨(R u28 Z1009 28),Z5050,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1605,Z6462,Z1605,Z1605⟩,⟨(R u113 Z2518 113),Z7258,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1132,(R (R Z5370 u60 60) u124 124),Z1132,Z1132⟩,⟨Z1864,(R (R Z6774 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2714 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4578 u60 60) u124 124),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u87 Z1234 87),Z5734,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u102 Z2077 102),(R (R Z6921 u16 16) u80 80),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2879,Z7459,Z2879,Z2879⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z4859,(R (R (R u78 Z723 78) u80 80) u110 110),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨(R u28 Z1421 28),Z5984,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2249 43),(R (R Z7057 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3241,Z7623,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R Z7829 u64 64),(R u65 Z125 65)⟩,⟨(R Z1041 u92 92),Z5247,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u28 Z1626 28),Z6580,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2553 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3990,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1175 87),(R (R Z5405 u60 60) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1888,Z6809,Z1888,Z1888⟩,⟨(R u102 Z2770 102),(R (R Z7385 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z489,(R (R Z4712 u60 60) u124 124),Z489,Z489⟩,⟨Z1292,Z5770,Z1292,Z1292⟩,⟨Z2094,Z6942,Z2094,Z2094⟩,⟨(R u113 Z2921 113),(R Z7485 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4897,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1499,(R Z6100 u64 64),Z1499,Z1499⟩,⟨(R u109 Z2320 109),(R Z7127 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7665,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3394,Z7697,(R u1 Z18 1)⟩,⟨Z970,(R Z4950 u126 126),Z970,Z970⟩,⟨Z1528,(R (R Z6282 u16 16) u80 80),Z1528,Z1528⟩,⟨Z2435,(R (R Z7180 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z174,Z3760,Z174,Z174⟩,⟨Z1099,Z5276,Z1099,Z1099⟩,⟨Z1755,Z6722,Z1755,Z1755⟩,⟨Z2628,(R (R Z7323 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z342 87),Z4210,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1195 87),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R (R u102 Z1995 102) u110 110),(R Z6862 u64 64),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R u87 Z2831 87),Z7412,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u28 Z579 28),Z4779,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5800 u126 126),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u43 Z2213 43),(R Z6981 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3044 107),(R Z7560 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7776,Z35⟩,⟨(R u28 Z997 28),Z5016,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1582,Z6344,Z1582,Z1582⟩,⟨(R u113 Z2506 113),Z7223,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z192,Z3816,Z192,Z192⟩,⟨Z1115,(R (R Z5307 u60 60) u124 124),Z1115,Z1115⟩,⟨(R u107 Z1830 107),Z6751,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2675 u124 124),(R (R Z7341 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z376,(R (R Z4502 u60 60) u124 124),Z376,Z376⟩,⟨Z1221,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1221,Z1221⟩,⟨Z2049,Z6904,Z2049,Z2049⟩,⟨(R Z2865 u64 64),Z7432,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4810 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1401,(R (R Z5854 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u107 Z2235 107),Z7022,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3181 u64 64),Z7599,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R Z7795 u64 64),(R u65 Z69 65)⟩,⟨Z1021,(R Z5056 u126 126),Z1021,Z1021⟩,⟨(R u87 Z1609 87),Z6474,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2523 49),(R Z7264 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1136,Z5377,Z1136,Z1136⟩,⟨Z1875,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1875,Z1875⟩,⟨(R u113 Z2725 113),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4612 u60 60) u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1238,(R Z5745 u126 126),Z1238,Z1238⟩,⟨Z2081,(R (R Z6926 u16 16) u80 80),Z2081,Z2081⟩,⟨Z2883,Z7469,Z2883,Z2883⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4865 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u28 Z1430 28),(R Z6026 u64 64),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2272 107),(R (R Z7064 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3252,Z7634,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,Z7835,(R u65 Z130 65)⟩,⟨(R Z1065 u23 23),(R (R Z5255 u60 60) u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1653,Z6606,Z1653,Z1653⟩,⟨(R u113 Z2557 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4038 u60 60) u124 124),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1179 87),(R (R Z5416 u60 60) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6822,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u102 Z2779 102),(R (R Z7389 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4726 u60 60) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1301 u90 90),Z5774,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6950,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2937 113),Z7503,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u26 Z894 26),(R (R (R Z4901 u60 60) u124 124) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1506,(R Z6232 u64 64),Z1506,Z1506⟩,⟨(R u109 Z2324 109),(R Z7144 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,Z7671,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,Z7703,(R u65 Z22 65)⟩,⟨(R u87 Z980 87),Z4959,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u26 Z1537 26),Z6300,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7185 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3764,Z178,Z178⟩,⟨Z1103,(R (R Z5282 u60 60) u124 124),Z1103,Z1103⟩,⟨(R u102 Z1770 102),(R Z6730 u64 64),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R Z2649 u60 60),(R (R Z7327 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z348,Z4270,Z348,Z348⟩,⟨(R u87 Z1199 87),Z5662,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2017,(R Z6877 u64 64),Z2017,Z2017⟩,⟨Z2840,Z7419,Z2840,Z2840⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4783,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u26 Z1324 26),Z5813,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2222 43),Z7002,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3108 45),Z7569,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R Z7781 u64 64),(R u1 Z39 1)⟩,⟨Z1001,Z5022,Z1001,Z1001⟩,⟨Z1591,Z6384,Z1591,Z1591⟩,⟨(R u113 Z2510 113),Z7234,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1124,(R (R Z5311 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1850,(R (R Z6765 u16 16) u80 80),Z1850,Z1850⟩,⟨(R Z2679 u124 124),(R (R Z7346 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z383,Z4512,Z383,Z383⟩,⟨(R Z1225 u23 23),Z5711,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2057,Z6911,Z2057,Z2057⟩,⟨Z2869,Z7442,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4846 u60 60) u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1410 u92 92),(R (R Z5863 u60 60) u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2239 107),(R Z7030 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3211,(R Z7604 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3610,Z7805,Z88⟩,⟨Z1028,(R (R Z5205 u60 60) u124 124),Z1028,Z1028⟩,⟨(R u87 Z1613 87),(R Z6490 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2528 49),(R Z7286 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3879,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1140,Z5381,Z1140,Z1140⟩,⟨Z1879,Z6788,Z1879,Z1879⟩,⟨Z2745,(R (R Z7375 u16 16) u80 80),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4684 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1242,(R (R (R Z5750 u60 60) u124 124) u126 126),Z1242,Z1242⟩,⟨(R u102 Z2086 102),(R (R Z6930 u16 16) u80 80),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2887,Z7475,Z2887,Z2887⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4873 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1471,Z6052,Z1471,Z1471⟩,⟨(R u45 Z2299 45),Z7076,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3262,Z7652,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z158,Z3688,(R Z7839 u64 64),Z158⟩,⟨(R u87 Z1071 87),Z5261,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R (R Z1672 u80 80) u92 92),Z6678,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u49 Z2579 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z4054,Z300,Z300⟩,⟨(R u87 Z1183 87),Z5455,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u102 Z1973 102),Z6827,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2809 u23 23),(R (R Z7393 u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u43 Z531 43),Z4739,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 (R u26 Z1308 26) 28),Z5779,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2155,Z6965,Z2155,Z2155⟩,⟨(R u26 Z2965 26),Z7532,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R Z930 u90 90),Z4926,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1513,(R (R Z6244 u16 16) u80 80),Z1513,Z1513⟩,⟨(R (R u109 Z2328 109) u110 110),Z7152,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3351,Z7675,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,Z7728,(R u65 Z26 65)⟩,⟨Z989,(R (R Z4999 u60 60) u124 124),Z989,Z989⟩,⟨(R u78 Z1559 78),Z6308,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2483 u80 80) u110 110),Z7190,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z184,Z3793,Z184,Z184⟩,⟨Z1107,(R (R Z5295 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1781,Z6735,Z1781,Z1781⟩,⟨(R Z2653 u60 60),(R (R Z7332 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z357,Z4322,Z357,Z357⟩,⟨Z1213,(R Z5670 u126 126),Z1213,Z1213⟩,⟨Z2022,Z6888,Z2022,Z2022⟩,⟨Z2846,Z7423,Z2846,Z2846⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4794,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1360,Z5839,Z1360,Z1360⟩,⟨(R u107 Z2226 107),Z7006,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3145 109),Z7574,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R Z7786 u64 64),(R u1 Z45 1)⟩,⟨Z1005,Z5042,Z1005,Z1005⟩,⟨Z1601,(R Z6448 u64 64),Z1601,Z1601⟩,⟨(R u113 Z2514 113),Z7244,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,Z5358,Z1128,Z1128⟩,⟨Z1858,(R (R Z6770 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u49 Z2694 49),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z391,(R Z4546 u126 126),Z391,Z391⟩,⟨(R u87 Z1230 87),(R Z5715 u126 126),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2067,(R (R Z6917 u16 16) u80 80),Z2067,Z2067⟩,⟨Z2874,Z7455,Z2874,Z2874⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4854,(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u28 (R u26 Z1415 26) 28),(R (R Z5870 u60 60) u124 124),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u43 Z2243 43),(R Z7036 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3236 u64 64),Z7612,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R Z7817 u64 64),(R u65 Z115 65)⟩,⟨(R Z1037 u92 92),Z5211,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1617,Z6528,Z1617,Z1617⟩,⟨(R u113 Z2549 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3883,Z276,Z276⟩,⟨Z1144,Z5398,Z1144,Z1144⟩,⟨Z1884,Z6797,Z1884,Z1884⟩,⟨(R Z2757 u38 38),(R (R Z7381 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z455,(R (R Z4700 u60 60) u124 124),Z455,Z455⟩,⟨Z1246,Z5757,Z1246,Z1246⟩,⟨(R u102 Z2090 102),Z6935,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2891,Z7480,Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4887 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1490,Z6066,Z1490,Z1490⟩,⟨(R u45 Z2310 45),Z7101,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3300,Z7656,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z162,Z3713,(R Z7845 u64 64),Z162⟩,⟨(R u87 Z1082 87),(R Z5266 u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R (R Z1676 u80 80) u92 92),(R Z6700 u64 64),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2604 113),(R (R Z7311 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z328,Z4074,Z328,Z328⟩,⟨(R u87 Z1187 87),(R (R Z5470 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u102 Z1981 102),Z6849,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2818,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z548 107),Z4746,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1312 26),(R Z5784 u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2196,(R Z6970 u64 64),Z2196,Z2196⟩,⟨(R (R Z2996 u90 90) u124 124),Z7536,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z934 u90 90),Z4933,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1517,(R (R Z6260 u16 16) u80 80),Z1517,Z1517⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7169 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3372,Z7679,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,(R Z7684 u64 64),(R u1 Z4 1)⟩,⟨(R u87 Z967 87),Z4947,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1523,(R (R Z6276 u16 16) u80 80),Z1523,Z1523⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7176 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z167,Z3756,(R Z7852 u64 64),Z167⟩,⟨Z1096,Z5273,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6715 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z335,Z4118,Z335,Z335⟩,⟨(R u87 Z1192 87),(R (R Z5496 u60 60) u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R (R u102 Z1991 102) u110 110),Z6854,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u87 Z2823 87),Z7408,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4774,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1317 26),Z5797,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2204 u110 110),Z6978,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3037 107),(R Z7556 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7772,(R u65 Z31 65)⟩,⟨(R u28 Z994 28),(R Z5010 u126 126),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1576,Z6334,Z1576,Z1576⟩,⟨(R u49 Z2491 49),(R Z7201 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z189,Z3810,Z189,Z189⟩,⟨Z1112,(R (R Z5304 u60 60) u124 124),Z1112,Z1112⟩,⟨(R u107 Z1819 107),Z6742,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2667,(R (R Z7338 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z366,(R (R Z4358 u60 60) u124 124),Z366,Z366⟩,⟨Z1218,(R (R Z5695 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2046,(R Z6900 u64 64),Z2046,Z2046⟩,⟨Z2856,Z7429,Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4802,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1398,(R Z5848 u126 126),Z1398,Z1398⟩,⟨(R u107 Z2232 107),Z7013,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3176,Z7584,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,Z7791,(R u65 Z66 65)⟩,⟨Z1016,(R (R Z5051 u60 60) u124 124),Z1016,Z1016⟩,⟨(R u87 Z1606 87),Z6466,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2519 113),Z7259,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1133,Z5372,Z1133,Z1133⟩,⟨Z1866,(R (R Z6775 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2718 113),(R (R Z7366 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4579 u60 60) u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u87 Z1235 87),(R (R Z5735 u60 60) u124 124),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u102 Z2078 102),(R (R Z6923 u16 16) u80 80),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2880,(R Z7460 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z724,Z4861,Z724,Z724⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5993,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u43 Z2251 43),(R (R Z7059 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3242,Z7628,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R Z7832 u64 64),(R u65 Z126 65)⟩,⟨Z1042,Z5248,Z1042,Z1042⟩,⟨(R u28 Z1630 28),Z6586,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2554 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z287 78),Z4002,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u87 Z1176 87),(R (R Z5409 u60 60) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1889,Z6814,Z1889,Z1889⟩,⟨(R u102 Z2772 102),(R (R Z7386 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4714 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1293,(R (R Z5771 u60 60) u124 124),Z1293,Z1293⟩,⟨Z2095,Z6943,Z2095,Z2095⟩,⟨(R u113 Z2924 113),(R Z7487 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4898 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,Z6176,Z1500,Z1500⟩,⟨(R u109 Z2321 109),Z7138,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3314 u126 126),(R Z7666 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,Z7698,(R u65 Z19 65)⟩,⟨Z971,Z4951,Z971,Z971⟩,⟨(R u26 Z1530 26),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R Z2456 u64 64),(R (R Z7181 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z175,Z3761,Z175,Z175⟩,⟨Z1100,Z5278,Z1100,Z1100⟩,⟨(R Z1756 u38 38),Z6723,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2634,(R (R Z7324 u16 16) u80 80),Z2634,Z2634⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4242 u60 60) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1196 87),(R (R Z5507 u60 60) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1996,Z6870,Z1996,Z1996⟩,⟨(R u87 Z2832 87),Z7414,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4780,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R Z5804 u60 60) u124 124),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u43 Z2214 43),Z6988,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3045 107),(R Z7563 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z7777,(R u1 Z36 1)⟩,⟨(R u28 Z998 28),(R (R Z5018 u60 60) u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1584,(R Z6346 u64 64),Z1584,Z1584⟩,⟨(R u113 Z2507 113),Z7225,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z193,Z3817,Z193,Z193⟩,⟨Z1121,(R Z5308 u126 126),Z1121,Z1121⟩,⟨Z1833,Z6755,Z1833,Z1833⟩,⟨(R Z2676 u124 124),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4504 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1222 u23 23),(R (R Z5706 u60 60) u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2054,Z6905,Z2054,Z2054⟩,⟨(R Z2866 u64 64),(R Z7433 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4838,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1407 u92 92),(R (R Z5857 u60 60) u124 124),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2236 107),Z7023,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3182 u64 64),Z7600,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R Z7796 u64 64),(R u65 Z70 65)⟩,⟨Z1022,Z5197,Z1022,Z1022⟩,⟨Z1610,Z6476,Z1610,Z1610⟩,⟨(R u49 Z2524 49),(R Z7271 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z250,Z3876,Z250,Z250⟩,⟨Z1137,Z5378,Z1137,Z1137⟩,⟨Z1876,Z6780,Z1876,Z1876⟩,⟨(R u113 Z2726 113),(R (R Z7371 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4664 u60 60) u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1239,(R (R Z5747 u60 60) u124 124),Z1239,Z1239⟩,⟨Z2083,(R (R Z6927 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2884,Z7471,Z2884,Z2884⟩⟩,⟨⟨(R Z749 u16 16),(R Z4866 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1466,(R Z6028 u64 64),Z1466,Z1466⟩,⟨(R u107 Z2273 107),(R (R Z7065 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3258,Z7639,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z139,Z3680,(R Z7836 u64 64),Z139⟩,⟨Z1067,(R Z5256 u126 126),Z1067,Z1067⟩,⟨Z1655,Z6638,Z1655,Z1655⟩,⟨(R u113 Z2558 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z4040 u60 60) u124 124),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u87 Z1180 87),Z5443,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6823,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R Z2782 u126 126),(R (R Z7390 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4728 u60 60) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1302 u90 90),Z5775,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6959,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2942,Z7506,Z2942,Z2942⟩⟩,⟨⟨Z906,(R (R Z4902 u60 60) u124 124),Z906,Z906⟩,⟨Z1507,(R (R Z6234 u16 16) u80 80),Z1507,Z1507⟩,⟨(R u109 Z2325 109),Z7146,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,(R Z7672 u64 64),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R Z7704 u64 64),(R u65 Z23 65)⟩,⟨(R u87 Z981 87),Z4962,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1547,Z6302,Z1547,Z1547⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7186 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z180,Z3765,Z180,Z180⟩,⟨Z1104,Z5292,Z1104,Z1104⟩,⟨Z1772,Z6731,Z1772,Z1772⟩,⟨(R Z2650 u60 60),(R (R Z7328 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z353,Z4274,Z353,Z353⟩,⟨(R u87 Z1200 87),Z5665,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2018,(R Z6880 u64 64),Z2018,Z2018⟩,⟨Z2841,Z7420,Z2841,Z2841⟩⟩,⟨⟨(R Z613 u80 80),Z4789,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1325 26),(R (R (R Z5814 u60 60) u124 124) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2223 43),Z7003,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3115 45),Z7571,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,Z7782,(R u1 Z41 1)⟩,⟨Z1002,(R (R Z5026 u60 60) u124 124),Z1002,Z1002⟩,⟨(R Z1594 u23 23),(R Z6400 u64 64),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2511 113),Z7236,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3825,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1125,(R Z5312 u126 126),Z1125,Z1125⟩,⟨Z1852,(R (R Z6766 u16 16) u80 80),Z1852,Z1852⟩,⟨(R Z2680 u124 124),(R (R Z7347 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z385,Z4532,Z385,Z385⟩,⟨(R Z1226 u23 23),Z5712,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2058,Z6913,Z2058,Z2058⟩,⟨Z2870,(R Z7443 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z703 78),(R Z4847 u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1411 u92 92),(R (R (R Z5866 u60 60) u124 124) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2240 107),Z7031,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3232 u64 64),Z7607,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R Z7807 u64 64),(R u1 Z89 1)⟩,⟨Z1031,(R Z5206 u126 126),Z1031,Z1031⟩,⟨Z1614,(R Z6492 u64 64),Z1614,Z1614⟩,⟨(R u49 Z2529 49),Z7288,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3880,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1141,Z5385,Z1141,Z1141⟩,⟨Z1881,Z6789,Z1881,Z1881⟩,⟨Z2749,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),(R Z4688 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1243,(R (R Z5751 u60 60) u124 124),Z1243,Z1243⟩,⟨(R u102 Z2087 102),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2888,Z7476,Z2888,Z2888⟩⟩,⟨⟨(R Z774 u80 80),(R Z4874 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1477,Z6054,Z1477,Z1477⟩,⟨(R u45 Z2300 45),(R Z7081 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3263,Z7653,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z159,Z3707,(R Z7841 u64 64),Z159⟩,⟨(R u87 Z1072 87),Z5263,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1673 u92 92),(R Z6686 u64 64),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u49 Z2588 49),(R (R Z7307 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z309,Z4058,Z309,Z309⟩,⟨(R u87 Z1184 87),Z5457,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u102 Z1975 102),(R Z6828 u64 64),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2810 u23 23),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z542 107),Z4740,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R (R Z5780 u60 60) u124 124),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2175,Z6966,Z2175,Z2175⟩,⟨(R (R Z2993 u124 124) u126 126),Z7533,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z931 u90 90),Z4927,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1514,(R (R Z6246 u16 16) u80 80),Z1514,Z1514⟩,⟨(R u45 Z2330 45),Z7159,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3353,Z7676,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R Z7729 u64 64),(R u65 Z27 65)⟩,⟨Z990,(R Z5000 u126 126),Z990,Z990⟩,⟨(R (R Z1567 u90 90) u126 126),Z6314,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7191,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z185,Z3794,Z185,Z185⟩,⟨Z1108,(R Z5296 u126 126),Z1108,Z1108⟩,⟨Z1784,Z6736,Z1784,Z1784⟩,⟨(R Z2654 u60 60),(R (R Z7334 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z359,Z4326,Z359,Z359⟩,⟨Z1214,Z5671,Z1214,Z1214⟩,⟨Z2026,Z6889,Z2026,Z2026⟩,⟨Z2847,Z7425,Z2847,Z2847⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4795,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u28 Z1362 28),(R (R Z5840 u60 60) u124 124),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2227 107),(R Z7008 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3147 109),Z7575,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3522,Z7787,(R u65 Z62 65)⟩,⟨(R u28 Z1006 28),(R (R Z5044 u60 60) u124 124),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1602,Z6452,Z1602,Z1602⟩,⟨(R u113 Z2515 113),Z7246,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,(R (R Z5360 u60 60) u124 124),Z1129,Z1129⟩,⟨Z1860,(R (R Z6771 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R (R Z7362 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z392,(R Z4548 u126 126),Z392,Z392⟩,⟨(R u87 Z1231 87),Z5716,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2068,(R (R Z6918 u16 16) u80 80),Z2068,Z2068⟩,⟨Z2875,Z7456,Z2875,Z2875⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4855,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u43 Z2244 43),(R (R Z7053 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3237,(R Z7617 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,Z7819,(R u65 Z116 65)⟩,⟨Z1038,Z5215,Z1038,Z1038⟩,⟨(R u87 Z1618 87),(R Z6530 u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2550 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3884,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1145,Z5399,Z1145,Z1145⟩,⟨Z1885,Z6802,Z1885,Z1885⟩,⟨(R Z2759 u38 38),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z459,(R Z4702 u126 126),Z459,Z459⟩,⟨Z1247,(R (R Z5758 u60 60) u124 124),Z1247,Z1247⟩,⟨(R u102 Z2091 102),Z6937,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2892,(R Z7482 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4891 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1493,Z6068,Z1493,Z1493⟩,⟨(R u45 Z2311 45),Z7109,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3310,Z7657,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z163,Z3719,(R Z7847 u64 64),Z163⟩,⟨(R u87 Z1083 87),Z5267,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R (R Z1677 u80 80) u92 92),(R Z6708 u64 64),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u113 Z2605 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4110 u60 60) u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1188 87),Z5477,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u102 Z1982 102),Z6850,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2819,Z7399,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4748 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1313 26),Z5785,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2197,Z6971,Z2197,Z2197⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7538 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4934 u60 60) u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1518,(R (R Z6266 u16 16) u80 80),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7172 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3373,Z7680,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3390,(R Z7686 u64 64),(R u1 Z8 1)⟩,⟨(R u87 Z968 87),Z4948,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u26 Z1524 26),(R (R Z6278 u16 16) u80 80),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7177 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z172,Z3758,Z172,Z172⟩,⟨Z1097,(R (R Z5274 u60 60) u124 124),Z1097,Z1097⟩,⟨Z1731,Z6718,Z1731,Z1731⟩,⟨(R u113 Z2617 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4206,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1193 87),(R (R Z5500 u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R (R u102 Z1993 102) u110 110),(R Z6855 u64 64),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u87 Z2828 87),(R Z7410 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z559,Z4775,Z559,Z559⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5798,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R Z2206 u110 110),Z6979,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u107 Z3041 107),Z7557,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z7774,(R u65 Z32 65)⟩,⟨Z995,Z5014,Z995,Z995⟩,⟨Z1578,Z6336,Z1578,Z1578⟩,⟨(R u49 Z2495 49),Z7215,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z190,Z3811,Z190,Z190⟩,⟨Z1113,(R Z5305 u126 126),Z1113,Z1113⟩,⟨(R u107 Z1827 107),(R Z6747 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2670,(R (R Z7339 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z369,(R (R Z4360 u60 60) u124 124),Z369,Z369⟩,⟨Z1219,(R (R Z5699 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2047,(R (R Z6901 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2859,Z7430,Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4806,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1399,Z5849,Z1399,Z1399⟩,⟨(R u107 Z2233 107),(R Z7015 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3179 u64 64),(R Z7587 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,Z7792,(R u65 Z67 65)⟩,⟨Z1018,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1018,Z1018⟩,⟨(R u87 Z1607 87),Z6470,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2521 113),Z7260,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1134,Z5373,Z1134,Z1134⟩,⟨Z1867,(R (R Z6776 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R (R Z7367 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z402,(R (R Z4580 u60 60) u124 124),Z402,Z402⟩,⟨(R u87 Z1236 87),(R (R Z5740 u60 60) u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u102 Z2079 102),(R (R Z6924 u16 16) u80 80),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2881,(R Z7467 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R Z746 u16 16),Z4863,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z6012,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u107 Z2269 107),(R (R Z7060 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3246,(R Z7629 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,Z7833,(R u65 Z127 65)⟩,⟨(R Z1063 u23 23),Z5251,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u28 Z1636 28),(R Z6598 u64 64),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2555 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4012,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u87 Z1177 87),(R (R Z5412 u60 60) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1890,(R Z6817 u64 64),Z1890,Z1890⟩,⟨Z2773,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u78 Z496 78),(R (R (R Z4722 u60 60) u124 124) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1296,(R Z5772 u126 126),Z1296,Z1296⟩,⟨Z2100,Z6944,Z2100,Z2100⟩,⟨(R u113 Z2928 113),(R Z7488 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4899 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1504,Z6228,Z1504,Z1504⟩,⟨(R u109 Z2322 109),Z7139,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3315 u124 124),Z7667,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,Z7700,(R u65 Z20 65)⟩,⟨Z972,Z4954,Z972,Z972⟩,⟨(R u26 Z1532 26),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R Z2457 u16 16),(R (R Z7183 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,Z3762,Z176,Z176⟩,⟨Z1101,Z5280,Z1101,Z1101⟩,⟨(R u102 Z1768 102),Z6725,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2640,(R (R Z7325 u16 16) u80 80),Z2640,Z2640⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4244 u60 60) u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1197 87),Z5653,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2003,(R Z6873 u64 64),Z2003,Z2003⟩,⟨(R u87 Z2833 87),Z7417,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z593,(R (R Z4781 u60 60) u124 124),Z593,Z593⟩,⟨(R u28 (R u26 Z1322 26) 28),(R (R Z5808 u60 60) u124 124),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u43 Z2217 43),Z6990,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z3047 u124 124),(R Z7566 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7779,(R u1 Z37 1)⟩,⟨Z999,(R Z5019 u126 126),Z999,Z999⟩,⟨Z1585,(R Z6348 u64 64),Z1585,Z1585⟩,⟨(R u113 Z2508 113),(R Z7226 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3818,Z194,Z194⟩,⟨Z1122,Z5309,Z1122,Z1122⟩,⟨Z1837,(R Z6763 u64 64),Z1837,Z1837⟩,⟨Z2677,(R (R Z7344 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R Z379 u16 16),(R Z4506 u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1223 u23 23),(R Z5707 u126 126),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2055,Z6906,Z2055,Z2055⟩,⟨Z2867,Z7435,Z2867,Z2867⟩⟩,⟨⟨(R u109 Z663 109),Z4839,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1408 u92 92),(R (R (R Z5860 u60 60) u124 124) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2237 107),(R Z7026 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3183,Z7601,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7803,(R u65 Z71 65)⟩,⟨Z1025,Z5198,Z1025,Z1025⟩,⟨Z1611,Z6478,Z1611,Z1611⟩,⟨(R u49 Z2525 49),(R Z7277 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3877,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1138,(R (R Z5379 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1877,Z6784,Z1877,Z1877⟩,⟨Z2734,(R (R Z7372 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z414 1),(R Z4666 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1240,(R Z5748 u126 126),Z1240,Z1240⟩,⟨Z2084,(R (R Z6928 u16 16) u80 80),Z2084,Z2084⟩,⟨Z2885,(R Z7473 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z750,Z4867,Z750,Z750⟩,⟨Z1467,Z6042,Z1467,Z1467⟩,⟨(R u107 Z2275 107),(R (R Z7066 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3260,Z7641,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z141,Z3683,Z7837,Z141⟩,⟨(R Z1068 u23 23),Z5257,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1660,(R Z6672 u64 64),Z1660,Z1660⟩,⟨Z2574,(R (R Z7304 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u102 Z292 102),(R Z4042 u126 126),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u87 Z1181 87),Z5447,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 Z1931 109),Z6824,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z519 43),(R Z4730 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1304 u90 90),(R (R Z5776 u60 60) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6960,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,Z7507,Z2946,Z2946⟩⟩,⟨⟨Z921,Z4921,Z921,Z921⟩,⟨Z1509,(R (R Z6236 u16 16) u80 80),Z1509,Z1509⟩,⟨(R u109 Z2326 109),Z7147,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3322,Z7673,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z7708,(R u65 Z24 65)⟩,⟨Z982,(R (R Z4963 u60 60) u124 124),Z982,Z982⟩,⟨(R u78 Z1548 78),Z6304,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨Z2478,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z181,Z3767,Z181,Z181⟩,⟨Z1105,Z5293,Z1105,Z1105⟩,⟨(R u102 Z1774 102),(R (R Z6732 u16 16) u80 80),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2651,(R (R Z7330 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z354,(R (R Z4304 u60 60) u124 124),Z354,Z354⟩,⟨Z1201,Z5667,Z1201,Z1201⟩,⟨Z2020,(R Z6883 u64 64),Z2020,Z2020⟩,⟨Z2843,Z7421,Z2843,Z2843⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4790,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u26 Z1326 26),(R (R Z5815 u60 60) u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2224 43),Z7004,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3121 45),Z7572,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,Z7783,(R u1 Z42 1)⟩,⟨(R u28 Z1003 28),Z5037,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1599,Z6404,Z1599,Z1599⟩,⟨(R u113 Z2512 113),(R Z7237 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1126,(R (R Z5324 u60 60) u124 124),Z1126,Z1126⟩,⟨Z1853,(R (R Z6767 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R (R Z7349 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,(R (R Z4542 u60 60) u124 124),Z386,Z386⟩,⟨(R u87 Z1228 87),Z5713,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2059,Z6915,Z2059,Z2059⟩,⟨Z2871,Z7453,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z705 78),Z4849,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1412,(R (R Z5867 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u107 Z2241 107),Z7032,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3234 u64 64),Z7608,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z7811 u64 64),(R u1 Z91 1)⟩,⟨Z1034,Z5207,Z1034,Z1034⟩,⟨(R u87 Z1615 87),Z6520,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2530 49),(R Z7289 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3881,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1142,Z5386,Z1142,Z1142⟩,⟨Z1882,Z6790,Z1882,Z1882⟩,⟨(R Z2755 u38 38),(R (R Z7377 u16 16) u80 80),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u65 Z446 65),Z4690,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1244,Z5754,Z1244,Z1244⟩,⟨(R u102 Z2088 102),Z6933,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2889,(R Z7478 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R Z775 u80 80),Z4884,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1484,Z6056,Z1484,Z1484⟩,⟨(R u45 Z2301 45),Z7086,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3298,Z7654,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z160,Z3708,(R Z7842 u64 64),Z160⟩,⟨Z1076,Z5264,Z1076,Z1076⟩,⟨(R (R Z1674 u80 80) u92 92),Z6690,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2602 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4062,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1185 87),Z5460,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z1976 102),Z6830,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2815,(R (R Z7395 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z545 107),Z4742,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z5781 u126 126),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2176,Z6967,Z2176,Z2176⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7534,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z932,Z4930,Z932,Z932⟩,⟨Z1515,(R (R Z6248 u16 16) u80 80),Z1515,Z1515⟩,⟨(R u45 Z2332 45),(R Z7162 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3357,(R Z7677 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R Z7732 u64 64),(R u65 Z28 65)⟩,⟨(R u28 Z991 28),Z5001,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1572,Z6316,Z1572,Z1572⟩,⟨(R (R Z2485 u80 80) u110 110),Z7193,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z186,Z3795,Z186,Z186⟩,⟨Z1109,Z5298,Z1109,Z1109⟩,⟨(R u43 Z1789 43),Z6737,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2660,(R (R Z7335 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z360,Z4328,Z360,Z360⟩,⟨Z1215,(R (R Z5677 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2032,Z6892,Z2032,Z2032⟩,⟨Z2850,Z7426,Z2850,Z2850⟩⟩,⟨⟨Z618,(R (R Z4796 u60 60) u124 124),Z618,Z618⟩,⟨(R u28 Z1365 28),(R (R Z5844 u60 60) u124 124),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2228 107),Z7010,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),Z7576,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,Z7788,(R u65 Z63 65)⟩,⟨(R u28 Z1007 28),(R (R Z5048 u60 60) u124 124),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u87 Z1603 87),Z6458,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2516 113),(R Z7247 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3854,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1130,Z5362,Z1130,Z1130⟩,⟨Z1862,(R (R Z6772 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2712 113),(R (R Z7363 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z395,Z4576,Z395,Z395⟩,⟨(R u87 Z1232 87),(R (R Z5722 u60 60) u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2069,(R (R Z6919 u16 16) u80 80),Z2069,Z2069⟩,⟨Z2877,Z7457,Z2877,Z2877⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R (R Z4856 u60 60) u124 124),(R (R (R u78 Z721 78) u80 80) u110 110),(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨(R u28 Z1418 28),Z5972,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u43 Z2246 43),(R (R Z7055 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3238,Z7619,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7822 u64 64),(R u65 Z117 65)⟩,⟨(R Z1039 u92 92),Z5218,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1621,(R Z6532 u64 64),Z1621,Z1621⟩,⟨(R u113 Z2551 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z3885,(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨Z1146,(R (R Z5400 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1886,Z6803,Z1886,Z1886⟩,⟨(R u102 Z2763 102),(R (R Z7383 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4704 u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1253,Z5768,Z1253,Z1253⟩,⟨Z2092,Z6940,Z2092,Z2092⟩,⟨Z2893,Z7483,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4895 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1494,Z6086,Z1494,Z1494⟩,⟨(R u45 Z2312 45),Z7112,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7658,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z164,Z3722,(R Z7848 u64 64),Z164⟩,⟨(R u87 Z1084 87),Z5270,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6710 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,(R (R Z4112 u60 60) u124 124),Z331,Z331⟩,⟨(R u87 Z1189 87),(R (R Z5478 u60 60) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u102 Z1985 102),Z6851,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u87 Z2820 87),Z7402,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z554 107),Z4769,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1314 26),(R (R (R Z5786 u60 60) u124 124) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2201,Z6973,Z2201,Z2201⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7545 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z958 u23 23),Z4936,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1519,(R (R Z6270 u16 16) u80 80),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7173 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3375,(R Z7681 u64 64),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3392,(R Z7687 u64 64),(R u1 Z11 1)⟩,⟨(R u87 Z969 87),(R (R Z4949 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u26 Z1526 26),(R (R Z6280 u16 16) u80 80),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7179 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z173,Z3759,Z173,Z173⟩,⟨Z1098,(R Z5275 u126 126),Z1098,Z1098⟩,⟨(R Z1754 u38 38),Z6719,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2626,(R (R Z7321 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z340 87),Z4208,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1194 87),(R (R Z5503 u60 60) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R (R u102 Z1994 102) u110 110),Z6857,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u87 Z2829 87),Z7411,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z565,Z4777,Z565,Z565⟩,⟨(R u28 (R u26 Z1319 26) 28),(R (R Z5799 u60 60) u124 124),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u43 Z2212 43),Z6980,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3042 107),Z7558,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R Z7775 u64 64),(R u65 Z34 65)⟩,⟨Z996,Z5015,Z996,Z996⟩,⟨Z1579,Z6342,Z1579,Z1579⟩,⟨(R u49 Z2505 49),Z7218,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,Z3813,Z191,Z191⟩,⟨Z1114,Z5306,Z1114,Z1114⟩,⟨(R u107 Z1828 107),(R (R Z6748 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2673,(R (R Z7340 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z372,Z4470,Z372,Z372⟩,⟨Z1220,(R (R Z5702 u60 60) u124 124),Z1220,Z1220⟩,⟨Z2048,Z6902,Z2048,Z2048⟩,⟨(R Z2864 u64 64),Z7431,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4809,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1400,(R (R (R Z5850 u60 60) u124 124) u126 126),Z1400,Z1400⟩,⟨(R u107 Z2234 107),Z7016,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3180 u64 64),Z7598,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R Z7793 u64 64),(R u65 Z68 65)⟩,⟨Z1019,(R (R Z5055 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1608,Z6472,Z1608,Z1608⟩,⟨Z2522,Z7263,Z2522,Z2522⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨Z1135,Z5375,Z1135,Z1135⟩,⟨Z1873,(R (R Z6777 u16 16) u80 80),Z1873,Z1873⟩,⟨(R u113 Z2720 113),(R (R Z7368 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4610 u60 60) u124 124),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u87 Z1237 87),(R (R Z5744 u60 60) u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2080,(R (R Z6925 u16 16) u80 80),Z2080,Z2080⟩,⟨Z2882,Z7468,Z2882,Z2882⟩⟩,⟨⟨(R Z747 u16 16),Z4864,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z6014,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u107 Z2270 107),(R (R Z7062 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3248,(R Z7632 u64 64),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,Z7834,(R u65 Z128 65)⟩,⟨(R Z1064 u23 23),Z5253,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6600 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4036,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u87 Z1178 87),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6820,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u102 Z2776 102),(R (R Z7388 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4724 u60 60) u124 124) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1299,Z5773,Z1299,Z1299⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6945 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2934 113),Z7492,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,Z4900,Z883,Z883⟩,⟨Z1505,(R Z6230 u64 64),Z1505,Z1505⟩,⟨(R u109 Z2323 109),Z7140,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7668,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,Z7701,(R u65 Z21 65)⟩,⟨(R u87 Z979 87),Z4955,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1534,Z6296,Z1534,Z1534⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7184 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3763,Z177,Z177⟩,⟨Z1102,Z5281,Z1102,Z1102⟩,⟨(R u102 Z1769 102),Z6727,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2647,(R (R Z7326 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z346 87),(R Z4246 u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1198 87),(R (R Z5660 u60 60) u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2006,Z6875,Z2006,Z2006⟩,⟨Z2834,Z7418,Z2834,Z2834⟩⟩,⟨⟨Z606,(R Z4782 u126 126),Z606,Z606⟩,⟨(R u28 (R u26 Z1323 26) 28),(R (R Z5811 u60 60) u124 124),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u43 Z2221 43),(R Z6991 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3105,Z7567,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,Z7780,(R u1 Z38 1)⟩,⟨(R u28 Z1000 28),Z5020,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1588,Z6356,Z1588,Z1588⟩,⟨(R u113 Z2509 113),Z7227,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3820,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1123,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1123,Z1123⟩,⟨Z1849,(R (R Z6764 u16 16) u80 80),Z1849,Z1849⟩,⟨(R Z2678 u124 124),(R (R Z7345 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z380,Z4510,Z380,Z380⟩,⟨(R Z1224 u23 23),Z5710,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2056,Z6908,Z2056,Z2056⟩,⟨Z2868,Z7440,Z2868,Z2868⟩⟩,⟨⟨(R u109 Z664 109),Z4842,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1409 u92 92),(R (R Z5861 u60 60) u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2238 107),Z7027,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3184 u64 64),Z7602,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3609,Z7804,Z87⟩,⟨Z1027,Z5201,Z1027,Z1027⟩,⟨(R u87 Z1612 87),Z6482,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2526 49),(R Z7282 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3878,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1139,(R Z5380 u126 126),Z1139,Z1139⟩,⟨Z1878,Z6786,Z1878,Z1878⟩,⟨Z2736,(R (R Z7373 u16 16) u80 80),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4682 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1241,Z5749,Z1241,Z1241⟩,⟨Z2085,(R (R Z6929 u16 16) u80 80),Z2085,Z2085⟩,⟨Z2886,Z7474,Z2886,Z2886⟩⟩,⟨⟨(R Z772 u80 80),Z4871,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1468,Z6044,Z1468,Z1468⟩,⟨(R u107 Z2277 107),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3261,(R Z7642 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z148,Z3684,Z7838,Z148⟩,⟨(R u87 Z1070 87),Z5258,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1666,Z6674,Z1666,Z1666⟩,⟨(R u49 Z2576 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4044 u126 126),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u87 Z1182 87),(R (R Z5451 u60 60) u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u102 Z1972 102),Z6825,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2795,(R (R Z7392 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R u43 Z522 43),Z4734,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1305 u90 90),Z5778,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6962,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u26 Z2953 26),(R Z7511 u64 64),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z922,Z4922,Z922,Z922⟩,⟨Z1510,(R (R Z6242 u16 16) u80 80),Z1510,Z1510⟩,⟨(R u109 Z2327 109),(R Z7151 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3328,Z7674,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R Z7711 u64 64),(R u65 Z25 65)⟩,⟨Z986,Z4995,Z986,Z986⟩,⟨(R u78 Z1553 78),Z6306,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R Z2482 u110 110),Z7189,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z183,Z3769,Z183,Z183⟩,⟨Z1106,Z5294,Z1106,Z1106⟩,⟨(R u102 Z1775 102),Z6733,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R Z2652 u60 60),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z356,Z4310,Z356,Z356⟩,⟨Z1212,(R (R Z5669 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2021,(R (R Z6885 u16 16) u80 80),Z2021,Z2021⟩,⟨Z2844,(R Z7422 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z615 u92 92),Z4792,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u26 Z1327 26),Z5838,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2225 43),Z7005,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3143 109),Z7573,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,Z7784,(R u1 Z44 1)⟩,⟨(R u28 Z1004 28),(R (R Z5039 u60 60) u124 124),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u87 Z1600 87),Z6416,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2513 113),Z7239,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3827,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,Z5353,Z1127,Z1127⟩,⟨Z1856,(R (R Z6768 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u49 Z2688 49),(R (R Z7351 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z389,(R (R Z4544 u60 60) u124 124),Z389,Z389⟩,⟨(R u87 Z1229 87),(R (R Z5714 u60 60) u124 124),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2066,(R Z6916 u64 64),Z2066,Z2066⟩,⟨Z2873,Z7454,Z2873,Z2873⟩⟩,⟨⟨(R u78 Z714 78),Z4852,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨Z2242,(R Z7033 u64 64),Z2242,Z2242⟩,⟨(R Z3235 u64 64),(R Z7611 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R Z7814 u64 64),(R u1 Z100 1)⟩,⟨(R Z1036 u92 92),Z5210,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u87 Z1616 87),Z6526,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2532 49),(R Z7292 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3882,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1143,(R (R Z5387 u60 60) u124 124),Z1143,Z1143⟩,⟨Z1883,(R Z6792 u64 64),Z1883,Z1883⟩,⟨Z2756,(R (R Z7379 u16 16) u80 80),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4698 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1245,Z5756,Z1245,Z1245⟩,⟨(R u102 Z2089 102),Z6934,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2890,Z7479,Z2890,Z2890⟩⟩,⟨⟨Z776,(R (R Z4886 u60 60) u124 124),Z776,Z776⟩,⟨Z1489,Z6058,Z1489,Z1489⟩,⟨(R u45 Z2309 45),Z7087,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3299,Z7655,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z161,Z3710,Z7843,Z161⟩,⟨Z1077,(R (R Z5265 u60 60) u124 124),Z1077,Z1077⟩,⟨(R Z1675 u80 80),(R Z6698 u64 64),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2603 113),(R (R Z7309 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4064,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1186 87),(R (R Z5461 u60 60) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z1979 102),(R Z6838 u64 64),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u87 Z2817 87),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4744,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R (R Z5783 u60 60) u124 124),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2178,Z6968,Z2178,Z2178⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7535,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z933 u90 90),Z4932,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1516,(R (R Z6258 u16 16) u80 80),Z1516,Z1516⟩,⟨(R u45 Z2335 45),(R Z7166 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3359,Z7678,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,Z7769,(R u65 Z29 65)⟩,⟨Z992,Z5002,Z992,Z992⟩,⟨Z1573,Z6328,Z1573,Z1573⟩,⟨(R Z2486 u80 80),Z7198,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z187,Z3799,Z187,Z187⟩,⟨Z1110,Z5299,Z1110,Z1110⟩,⟨(R u107 Z1815 107),Z6739,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2661,(R (R Z7336 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z363,Z4354,Z363,Z363⟩,⟨Z1216,Z5688,Z1216,Z1216⟩,⟨Z2043,Z6893,Z2043,Z2043⟩,⟨Z2852,Z7427,Z2852,Z2852⟩⟩,⟨⟨(R u45 Z634 45),Z4798,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1371,(R Z5845 u126 126),Z1371,Z1371⟩,⟨(R u107 Z2229 107),Z7011,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),(R Z7577 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,Z7789,(R u65 Z64 65)⟩,⟨Z1008,(R Z5049 u126 126),Z1008,Z1008⟩,⟨Z1604,Z6460,Z1604,Z1604⟩,⟨(R u113 Z2517 113),Z7257,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,Z5363,Z1131,Z1131⟩,⟨Z1863,(R (R Z6773 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z398,(R (R Z4577 u60 60) u124 124),Z398,Z398⟩,⟨(R u87 Z1233 87),Z5733,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u102 Z2076 102),(R (R Z6920 u16 16) u80 80),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2878,Z7458,Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R Z4857 u126 126),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R u28 Z1419 28),Z5976,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2247 43),(R (R Z7056 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3239,(R Z7622 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R Z7826 u64 64),(R u65 Z118 65)⟩,⟨(R Z1040 u92 92),(R (R Z5219 u60 60) u124 124),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1625,Z6578,Z1625,Z1625⟩,⟨(R u113 Z2552 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3886,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1147,(R Z5401 u126 126),Z1147,Z1147⟩,⟨Z1887,(R Z6805 u64 64),Z1887,Z1887⟩,⟨Z2764,(R (R Z7384 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4710 u60 60) u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1255 26),Z5769,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2093,Z6941,Z2093,Z2093⟩,⟨(R u49 Z2902 49),Z7484,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4896 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1497,(R Z6098 u64 64),Z1497,Z1497⟩,⟨(R u109 Z2319 109),(R Z7117 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7659 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z165,Z3733,(R Z7850 u64 64),Z165⟩,⟨Z1093,Z5271,Z1093,Z1093⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6712 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4114 u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1190 87),Z5490,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u102 Z1988 102),Z6852,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2821,Z7405,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z556 107),Z4772,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1315 26),(R (R Z5787 u60 60) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2202 u110 110),Z6976,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2999,Z7552,Z2999,Z2999⟩⟩,⟨⟨(R Z959 u23 23),Z4942,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u26 Z1520 26),(R (R Z6272 u16 16) u80 80),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7174 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3378,Z7682,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30592 ok30592)
