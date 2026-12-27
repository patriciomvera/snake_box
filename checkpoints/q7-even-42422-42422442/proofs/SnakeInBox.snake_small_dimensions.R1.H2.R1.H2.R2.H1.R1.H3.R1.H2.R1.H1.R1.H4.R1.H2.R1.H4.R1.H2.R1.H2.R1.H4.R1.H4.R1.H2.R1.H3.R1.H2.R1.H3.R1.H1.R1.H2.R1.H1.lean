import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s37155 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136355885498580) (lf 116010422517772) (lf 57349)) (node (lf 29140078370853) (lf 918841536031588368) (lf 6493992582353198022670) (lf 29140078370853)) (node (lf 66524816023593) (lf 9371873810140984098832) (lf 1071986461069115452) (lf 66524816023593)) (node (lf 2023641) (lf 837764092986343468) (lf 2023641) (lf 2023641))) (node (node (lf 40134926082057) (lf 140204511772910) (lf 738665108095467528) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 94568939749420) (lf 9002893894868871446548) (lf 8633913990596238000266)) (node (lf 69823216672815) (lf 8855274908481676066840) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876131) (lf 9150503890549486485550) (lf 1876131) (lf 1876131))) (node (node (lf 44531361882121) (lf 3211559) (lf 7010555456314998652936) (lf 44531361882121)) (node (lf 96218744414351) (lf 1080976073842098252) (lf 9002839860469435924516) (lf 96218744414351)) (node (lf 57729259970569) (lf 1144001175226843166) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 8855337975369133785142) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 88520954929289) (lf 3375445) (lf 765702099425329164) (lf 88520954929289)) (node (lf 31339638579237) (lf 79173159026704) (lf 855780690384879664) (lf 31339638579237)) (node (lf 1071971074416656582) (lf 109955995041832) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8855513644349823500462) (lf 7822338331533634011208) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1335431) (lf 16577781943) (lf 950352991003951142) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 774708756306296856) (lf 828740400788733966) (lf 88859811120685952419553314)) (node (lf 34638576115755) (lf 7379409281792660979736) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777877) (lf 9150485875051465343020) (lf 1777877) (lf 1777877))) (node (node (lf 2885787659) (lf 3187075) (lf 6789041405042750504968) (lf 2885787659)) (node (lf 33538393350157) (lf 131954482479156) (lf 97867272781874) (lf 33538393350157)) (node (lf 1144019321196232862) (lf 7822338305145354944536) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7047258149) (lf 1144014369366392884) (lf 7047258149) (lf 7047258149))) (node (node (lf 792721505079378056) (lf 3162419) (lf 8707691939896383438856) (lf 792721505079378056)) (node (lf 35737416622121) (lf 131952335093872) (lf 9003056033251550101540) (lf 35737416622121)) (node (lf 128107132035209) (lf 1080950779504230430) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 1080966172667019322) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080595987) (lf 3228003) (lf 828755793682972684) (lf 2080595987)) (node (lf 64325524299813) (lf 7822203192758487072784) (lf 8781713125362212110384) (lf 64325524299813)) (node (lf 101553901283135817486237712) (lf 102262903357480) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722695761) (lf 7822347340931912024140) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4630683653) (lf 1121531563521933496) (lf 116010288382000) (lf 4630683653)) (node (lf 31339370061863) (lf 1144003925751349272) (lf 9002947934765865107470) (lf 31339370061863)) (node (lf 35738222026805) (lf 1143997876691861528) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728715) (lf 9372026947921477763116) (lf 1728715) (lf 1728715))) (node (node (lf 1171471) (lf 3178765) (lf 882793497022201864) (lf 1171471)) (node (lf 129754184655012) (lf 927848738104918074) (lf 747687702123823140) (lf 129754184655012)) (node (lf 1663171) (lf 774706000279437342) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 927851479636181044) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182836929063844724740) (lf 3244349) (lf 8560226073697495678984) (lf 10182836929063844724740)) (node (lf 91882494649641645491191848) (lf 6862873421732043227152) (lf 8560145025396877279270) (lf 91882494649641645491191848)) (node (lf 42336231399437) (lf 9371873817837565493278) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057627309) (lf 9372026955618059157562) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10551960982613777399830) (lf 3482023) (lf 1044932977064558604) (lf 10551960982613777399830)) (node (lf 105015777091751) (lf 819734305340571664) (lf 1044936275599523896) (lf 105015777091751)) (node (lf 132505178546321) (lf 1080976068271767592) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057856689) (lf 1080977168588996686) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 13355786375) (lf 8389615677) (lf 134154579509308) (lf 13355786375)) (node (lf 1400875) (lf 89620801880094) (lf 6789194534027151147028) (lf 1400875)) (node (lf 35738356244527) (lf 783709906368053272) (lf 35738356244527) (lf 35738356244527)) (node (lf 1769632) (lf 9150404811357684154414) (lf 1769632) (lf 1769632))) (node (node (lf 113811198697607) (lf 3424537) (lf 6494001586253917896712) (lf 113811198697607)) (node (lf 61027123585067) (lf 136350381572160) (lf 8560081973902582349860) (lf 61027123585067)) (node (lf 7822338331541218279556) (lf 9150359766565317345310) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454227529) (lf 131949717749812) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12282175639) (lf 3375433) (lf 1044913185854963724) (lf 12282175639)) (node (lf 63225878454323) (lf 7822131135164449013776) (lf 1062942977796046890) (lf 63225878454323)) (node (lf 129756131049668) (lf 927836086473162792) (lf 129756131049668) (lf 129756131049668)) (node (lf 132507192090831) (lf 1144026463994478656) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1319071) (lf 3473791) (lf 936853181466918924) (lf 1319071)) (node (lf 1515577) (lf 1143993478645547024) (lf 8707908139066776682552) (lf 1515577)) (node (lf 134704470204565) (lf 783720897457799212) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 792708306778325000) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 90119) (lf 2023543) (lf 116012436029452) (lf 90119)) (node (lf 88255274414894044227608610) (lf 954870333050617872) (lf 6494001589552452780046) (lf 88255274414894044227608610)) (node (lf 94300641405253634983526424) (lf 9371900831738748370960) (lf 8560226103384309628990) (lf 94300641405253634983526424)) (node (lf 1728663) (lf 8855274919476792344620) (lf 1728663) (lf 1728663))) (node (node (lf 84122371432583) (lf 1148555360443678910) (lf 828737101985054728) (lf 84122371432583)) (node (lf 33538393350187) (lf 878304193596047406) (lf 90170691387428) (lf 33538393350187)) (node (lf 105015911309487) (lf 900803493190172696) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892515) (lf 9150666020136072118318) (lf 1892515) (lf 1892515))) (node (node (lf 10035389090457605750796) (lf 3326247) (lf 8707655911099364409352) (lf 10035389090457605750796)) (node (lf 131403384971407) (lf 1080977173353726030) (lf 1044925280483246116) (lf 131403384971407)) (node (lf 99135754527527676485877768) (lf 819742001921966110) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 918834387863830582) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715631349909) (lf 3490133) (lf 855774093314916364) (lf 101715631349909)) (node (lf 33538661834773) (lf 774698305040252944) (lf 1062946276330930224) (lf 33538661834773)) (node (lf 1071970524325265550) (lf 8321925160) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 9371864833728054919240) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1597579) (lf 8121131113) (lf 1098994318696153126) (lf 1597579)) (node (lf 100617059360903) (lf 878301993096364056) (lf 9002839848374808018958) (lf 100617059360903)) (node (lf 94905178124557991190806554) (lf 711652312329994264) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777865) (lf 9150503889449974857772) (lf 1777865) (lf 1777865))) (node (node (lf 11476787339) (lf 3252619) (lf 7674485120582419595272) (lf 11476787339)) (node (lf 59927477723173) (lf 878304194132918326) (lf 882806692772347960) (lf 59927477723173)) (node (lf 4362592317) (lf 9371864807339775852568) (lf 4362592317) (lf 4362592317)) (node (lf 7852564549) (lf 927843783054671924) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3391797) (lf 936823494652952584) (lf 1204243)) (node (lf 62125695688721) (lf 136350381604984) (lf 8560054953404329705510) (lf 62125695688721)) (node (lf 8560262138234951729288) (lf 7600959365160463040542) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930605) (lf 9150485882748046737466) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1269899) (lf 3309929) (lf 1044928579017981964) (lf 1269899)) (node (lf 93091568025198314593222676) (lf 9371729694952907980816) (lf 9002839868166017318962) (lf 93091568025198314593222676)) (node (lf 14027448521) (lf 113254932676648) (lf 14027448521) (lf 14027448521)) (node (lf 62129722499121) (lf 8855392030659290234956) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13221568645) (lf 1121530463204868280) (lf 116010422599730) (lf 13221568645)) (node (lf 57728185999399) (lf 89620801290270) (lf 738678309751390228) (lf 57728185999399)) (node (lf 68723570860085) (lf 7379472332187444281368) (lf 68723570860085) (lf 68723570860085)) (node (lf 1663131) (lf 837765192095268910) (lf 1663131) (lf 1663131))) (node (node (lf 43431850270727) (lf 3326221) (lf 6493992579054663139336) (lf 43431850270727)) (node (lf 26941189349391) (lf 102265521143866) (lf 8707610890496253411364) (lf 26941189349391)) (node (lf 42336097181701) (lf 86865713889310) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449927719) (lf 1144024264971190324) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268876933) (lf 3326271) (lf 8707908112678497615880) (lf 10268876933)) (node (lf 132503030849709) (lf 7600743184681767469072) (lf 792726996932493354) (lf 132503030849709)) (node (lf 59928820162573) (lf 9150666011339979096094) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 918844280247222336) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88521357615247) (lf 3309941) (lf 936849882931986444) (lf 88521357615247)) (node (lf 135802102669479) (lf 7822257235954015617040) (lf 7231979461982978293816) (lf 135802102669479)) (node (lf 679955) (lf 1117005965339246632) (lf 679955) (lf 679955)) (node (lf 1085498367919587504) (lf 1144027563506499662) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 11208417415) (lf 8389500989) (lf 1071972722542493758) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 94568939094056) (lf 6789203541226405904404) (lf 90068884532266470469812234)) (node (lf 35738356211743) (lf 954846689523826712) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 837765196524503086) (lf 876645) (lf 876645))) (node (node (lf 7600842263877932630150) (lf 3408159) (lf 7674593206973476683784) (lf 7600842263877932630150)) (node (lf 61026049777679) (lf 139648916504640) (lf 6789203550022498926628) (lf 61026049777679)) (node (lf 5302198343) (lf 6715398556030482104350) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 139646433460276) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12282224791) (lf 3539273) (lf 81367887151116) (lf 12282224791)) (node (lf 92487031319405306755432466) (lf 9371657637358869921808) (lf 8707718980185845383210) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465414) (lf 94566321848360) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192058031) (lf 113258019799104) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1319065) (lf 711647910458277904) (lf 936856480001851404) (lf 1319065)) (node (lf 66524279136309) (lf 900799098633388048) (lf 1062953972912341052) (lf 66524279136309)) (node (lf 1098995421161226388) (lf 7822203208151649861676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867093) (lf 950360685572194312) (lf 68727597867093) (lf 68727597867093))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712130803) (lf 950356287928270862) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 1116999919636250640) (lf 6494019603950962294798) (lf 94569074278532)) (node (lf 136351858475160) (lf 1116971880747565072) (lf 8781713156148537688168) (lf 136351858475160)) (node (lf 1108004269683425430) (lf 918828887084367916) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 7379382255801213173892) (lf 8523817073) (lf 936823494652559368) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 107214061666350) (lf 828755800662409258) (lf 24741897609229)) (node (lf 140200551866527) (lf 1080947480969347096) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990851) (lf 9372062977818008420398) (lf 1990851) (lf 1990851))) (node (node (lf 97316511015049) (lf 3260715) (lf 7674647250169005228040) (lf 97316511015049)) (node (lf 131404458745999) (lf 1144027565989544014) (lf 7674701308757696561188) (lf 131404458745999)) (node (lf 114912455614601) (lf 8855274911780210950174) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 1080963974449463350) (lf 16040960235) (lf 16040960235))) (node (node (lf 119307817394313) (lf 3539287) (lf 1062939679260966924) (lf 119307817394313)) (node (lf 64324987412501) (lf 8855211853688846254096) (lf 8560145030894435418160) (lf 64324987412501)) (node (lf 44535523155985) (lf 1080963973643681832) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946225) (lf 927851482723237960) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1089541) (lf 113643491687329514818043960) (lf 116009885728810) (lf 1089541)) (node (lf 1035927981531652258) (lf 900827138058944536) (lf 1044913185855340558) (lf 1035927981531652258)) (node (lf 102816351084699) (lf 83566373699608) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 9150512896649229615148) (lf 14564270233) (lf 14564270233))) (node (node (lf 909820593553129611) (lf 3350935) (lf 6567707497755597504520) (lf 909820593553129611)) (node (lf 130304007577771) (lf 1080963977066709046) (lf 107762877497404) (lf 130304007577771)) (node (lf 35738222010417) (lf 9371873814539030609944) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443580645) (lf 109955995140148) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 3506487) (lf 7231979435594699227144) (lf 10134659219)) (node (lf 35737416605713) (lf 139648916504700) (lf 8707655927592038826022) (lf 35737416605713)) (node (lf 5302231115) (lf 9371846796239801221150) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 918836586887086138) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12550627467) (lf 3260781) (lf 855780690384781324) (lf 12550627467)) (node (lf 34638441930791) (lf 1080943082922737680) (lf 1098976173398392882) (lf 34638441930791)) (node (lf 14027448465) (lf 139646432968744) (lf 14027448465) (lf 14027448465)) (node (lf 7583965233) (lf 9150666036628746534988) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 882795696851320965) (lf 8523833403) (lf 116010825252920) (lf 882795696851320965)) (node (lf 57727649128485) (lf 107212987432990) (lf 1098966279941685268) (lf 57727649128485)) (node (lf 68723839311917) (lf 774702707113295896) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369941) (lf 927837185984856110) (lf 8389369941) (lf 8389369941))) (node (node (lf 43432789794827) (lf 3440913) (lf 7010501413119470108680) (lf 43432789794827)) (node (lf 61026184060967) (lf 109962102112320) (lf 765702100633337892) (lf 61026184060967)) (node (lf 97926681115943859833552900) (lf 1116979577059868702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 1144026463994478644) (lf 15638257831) (lf 15638257831))) (node (node (lf 954846693886673028) (lf 3440961) (lf 87970459795468) (lf 954846693886673028)) (node (lf 131953275027628) (lf 684626316519211024) (lf 8707655929791062081578) (lf 131953275027628)) (node (lf 100344827939109294114947140) (lf 9372062969021915398174) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1117002666804314176) (lf 1957999) (lf 1957999))) (node (node (lf 105014166282383) (lf 3539321) (lf 1098979471933243404) (lf 105014166282383)) (node (lf 100617327796375) (lf 9371783738148436525072) (lf 8781505964177399201848) (lf 100617327796375)) (node (lf 1728659) (lf 131949717749800) (lf 1728659) (lf 1728659)) (node (lf 1085497268139327664) (lf 1117009264142909524) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 13745036271623) (lf 114852565098911132447113276) (lf 1098994320709419076) (lf 13745036271623)) (node (lf 129204361732267) (lf 13086752808) (lf 828743699323617300) (lf 129204361732267)) (node (lf 69823350956063) (lf 1143997876691959832) (lf 69823350956063) (lf 69823350956063)) (node (lf 942183) (lf 927837185984954414) (lf 942183) (lf 942183))) (node (node (lf 1187857) (lf 3522847) (lf 6494019600652427411464) (lf 1187857)) (node (lf 131403519221931) (lf 1080973874818842696) (lf 9002812838871671652388) (lf 131403519221931)) (node (lf 15503843527) (lf 783713204902936606) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803303) (lf 837769594571014198) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 31337759285257) (lf 3539277) (lf 90170691190796) (lf 31337759285257)) (node (lf 133602945163411) (lf 819734300642836496) (lf 801737494722134064) (lf 133602945163411)) (node (lf 100949364644899552838074382) (lf 95661806960680) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485263) (lf 116556554731584) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 319523) (lf 107212047810576) (lf 1062963868517138444) (lf 319523)) (node (lf 66524279136281) (lf 8855355968876922372112) (lf 1062957271447273532) (lf 66524279136281)) (node (lf 680007) (lf 9371729710346070769708) (lf 680007) (lf 680007)) (node (lf 112434676557187077582389300) (lf 936823494854443016) (lf 112434676557187077582389300) (lf 112434676557187077582389300))))) (node (node (node (node (lf 1335429) (lf 17114783987) (lf 950352990869733412) (lf 1335429)) (node (lf 1026915284114751620) (lf 107212048400400) (lf 7010555459613533536270) (lf 1026915284114751620)) (node (lf 34638710399027) (lf 6420178589958019465240) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 1116987273641459756) (lf 5973385241) (lf 5973385241))) (node (node (lf 900803498022609028) (lf 8389599297) (lf 6051171642093026263048) (lf 900803498022609028)) (node (lf 59926403964941) (lf 10939269172) (lf 828759099197292592) (lf 59926403964941)) (node (lf 140200551768223) (lf 7822320290746845429784) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876069) (lf 927841584031383604) (lf 1876069) (lf 1876069))) (node (node (lf 97317584773257) (lf 3211569) (lf 7010591485112017682440) (lf 97317584773257)) (node (lf 8781505959783715651726) (lf 116561319788628) (lf 8560226089090658467876) (lf 8781505959783715651726)) (node (lf 128107668906181) (lf 900806791725056030) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 900822184887844922) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969714099905612644488) (lf 3539291) (lf 91263491948556) (lf 7969714099905612644488)) (node (lf 31339638464533) (lf 783705503489703952) (lf 8560226095687728234544) (lf 31339638464533)) (node (lf 62127843418185) (lf 900822184887795752) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211025) (lf 9372026963314640552008) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1409392645) (lf 136905641238713) (lf 1044951123436044330) (lf 1409392645)) (node (lf 26940786663461) (lf 1080971123154092056) (lf 8707718964792682594318) (lf 26940786663461)) (node (lf 1126004372998078618) (lf 954846689523728408) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 679963) (lf 9150539918246993887276) (lf 679963) (lf 679963))) (node (node (lf 81000834017446539126980612) (lf 3178761) (lf 7674512142180183867400) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 102265520652346) (lf 1099005863165591656) (lf 1062946280693907620)) (node (lf 11806208975238779568176) (lf 9372026936926361485336) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 131948912050228) (lf 15906676933) (lf 15906676933))) (node (node (lf 1220629) (lf 3359035) (lf 8781505937789120135176) (lf 1220629)) (node (lf 62126769446953) (lf 6346364587667236257808) (lf 8781478932684030279718) (lf 62126769446953)) (node (lf 15772278987) (lf 918821193724297246) (lf 15772278987) (lf 15772278987)) (node (lf 132507057873069) (lf 9371873833230728282170) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1261716) (lf 3211631) (lf 1062946276330831884) (lf 1261716)) (node (lf 105015777091763) (lf 819734301314039824) (lf 8781713126461723738162) (lf 105015777091763)) (node (lf 16174948557) (lf 1080973869248479272) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 9372062994310682837068) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2617368583) (lf 16846315707) (lf 116012436029500) (lf 2617368583)) (node (lf 31339370061833) (lf 1080953531370700830) (lf 7010501419716539875348) (lf 31339370061833)) (node (lf 11658900734477227950124) (lf 7379481339386699038744) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 778271) (lf 1144009971319865390) (lf 778271) (lf 778271))) (node (node (lf 81605370723237347941498886) (lf 3277077) (lf 8707601867903835865096) (lf 81605370723237347941498886)) (node (lf 34637770743847) (lf 113262784528448) (lf 6789194542823244169252) (lf 34637770743847)) (node (lf 117111478853765) (lf 6862963501421172195358) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 1144027563506122804) (lf 16577781927) (lf 16577781927))) (node (node (lf 3691241495) (lf 3195205) (lf 828740400519954444) (lf 3691241495)) (node (lf 1466419) (lf 711647909451644944) (lf 8707691958588081111082) (lf 1466419)) (node (lf 130305886871749) (lf 837764092583575592) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438094895) (lf 954875276826345536) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 855771900802154638) (lf 3416479) (lf 127550328635404) (lf 855771900802154638)) (node (lf 9076653869361651925142) (lf 954842291477413904) (lf 8781532985775163473976) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 139646433460264) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8255332403) (lf 9372063014101892137072) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 40133852209157) (lf 115457101795695841518534718) (lf 1099005866588143720) (lf 40133852209157)) (node (lf 129205167055019) (lf 918828887084204067) (lf 882786895388966932) (lf 129205167055019)) (node (lf 34638576082975) (lf 819738703387082776) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892581) (lf 1144009971319963694) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854089) (lf 3260709) (lf 7674611221371986198536) (lf 26939175854089)) (node (lf 105015240155279) (lf 1144024267454660680) (lf 7674674287159932289060) (lf 105015240155279)) (node (lf 1646665) (lf 954849988058710046) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 1080963973643763766) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 84628054252196339615170568) (lf 3457359) (lf 10737909772) (lf 84628054252196339615170568)) (node (lf 1089971177395601554) (lf 927820693310341136) (lf 7674674293757002055728) (lf 1089971177395601554)) (node (lf 114912858267791) (lf 95665833492520) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407143362735) (lf 1144046255204073536) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1368227) (lf 79169334018064) (lf 1071986461069115404) (lf 1368227)) (node (lf 31339638497305) (lf 7822347307946563190800) (lf 1071971067906097212) (lf 31339638497305)) (node (lf 974871) (lf 1080958476085526572) (lf 974871) (lf 974871)) (node (lf 136905641320661) (lf 116009482878988) (lf 136905641320661) (lf 136905641320661)))))) (node (node (node (node (node (lf 90117) (lf 1117027414004498644) (lf 116010825220108) (lf 90117)) (node (lf 55528894308389) (lf 927820693310562320) (lf 6789140487533087719438) (lf 55528894308389)) (node (lf 66524816023577) (lf 8855391997673941401616) (lf 1099008059235991612) (lf 66524816023577)) (node (lf 1777815) (lf 7379535393577343860780) (lf 1777815) (lf 1777815))) (node (node (lf 79790579942186610048679940) (lf 140204511772862) (lf 747672307484426248) (lf 79790579942186610048679940)) (node (lf 8633913991695749628042) (lf 107213927448620) (lf 765702107344224292) (lf 8633913991695749628042)) (node (lf 69823216672799) (lf 9150422813661565763608) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925351) (lf 9150512897748741242926) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398541) (lf 3227943) (lf 7231916385199915925512) (lf 44533509398541)) (node (lf 131403384971431) (lf 1117004870861127756) (lf 855774093315112996) (lf 131403384971431)) (node (lf 57729796874249) (lf 6863008537417445982238) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117024664621465800) (lf 9150485880549023481910) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 101715631349911) (lf 3391829) (lf 792723697592205324) (lf 101715631349911)) (node (lf 31339638579221) (lf 1143993478645350416) (lf 882802288551755824) (lf 31339638579221)) (node (lf 936862535504150670) (lf 112155286732840) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9372026984762365821102) (lf 8855355999663247949896) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 1597575) (lf 9372063017957968363702) (lf 116009617293350) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 878296495538143256) (lf 7674674275065304383502) (lf 88859811084653856798556166)) (node (lf 34638576050203) (lf 7600770210677578252312) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368585) (lf 900814491796176940) (lf 14564368585) (lf 14564368585))) (node (node (lf 5033271307) (lf 3195139) (lf 639585917903945736) (lf 5033271307)) (node (lf 59927477755949) (lf 10939760692) (lf 1098976176351641650) (lf 59927477755949)) (node (lf 1144019320927797406) (lf 8855355973274968883224) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7852630117) (lf 102258876825652) (lf 7852630117) (lf 7852630117))) (node (node (lf 936836693155233928) (lf 3195187) (lf 8781478916191355863048) (lf 936836693155233928)) (node (lf 26941189333009) (lf 131954482577520) (lf 8781713118765142343716) (lf 26941189333009)) (node (lf 8560262142083443769540) (lf 1116979577060065310) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 1116994970222854202) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3959676955) (lf 3309923) (lf 93462515236876) (lf 3959676955)) (node (lf 64325524299797) (lf 8855220860888101011472) (lf 9003074054247129382960) (lf 64325524299797)) (node (lf 114912858317001) (lf 1144016568389681192) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695729) (lf 9150512914241415659596) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 4630814725) (lf 1121531563521802424) (lf 950367285326413872) (lf 4630814725)) (node (lf 26940786663433) (lf 1144021517937393688) (lf 8707908115977032499214) (lf 26940786663433)) (node (lf 35738222026797) (lf 6420241640352802766872) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056403) (lf 1116987273910353964) (lf 2056403) (lf 2056403))) (node (node (lf 17043571204107) (lf 3195149) (lf 936836692550746120) (lf 17043571204107)) (node (lf 1433647) (lf 1080966176089964602) (lf 7010510435711887654948) (lf 1433647)) (node (lf 1613893) (lf 783713199668396062) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1080973869248479284) (lf 1892455) (lf 1892455))) (node (node (lf 10182981059645083369476) (lf 3277117) (lf 8707800026287440527368) (lf 10182981059645083369476)) (node (lf 91882494582086001678942224) (lf 684626312492679184) (lf 8560226090190170095654) (lf 91882494582086001678942224)) (node (lf 59928551710733) (lf 9150539910550412492830) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 1116994970491748410) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10551960982613777399822) (lf 3178869) (lf 101159096745996) (lf 10551960982613777399822)) (node (lf 105015777091735) (lf 837748699823554576) (lf 1062950674377441336) (lf 105015777091735)) (node (lf 16174948497) (lf 1117004865827602472) (lf 16174948497) (lf 16174948497)) (node (lf 132507057660081) (lf 9372026966613175435342) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 10134610055) (lf 8389566573) (lf 950373883335802942) (lf 10134610055)) (node (lf 90067113590792198824411146) (lf 107212987924510) (lf 792714902304587796) (lf 90067113590792198824411146)) (node (lf 35738356244511) (lf 837753097467363352) (lf 35738356244511) (lf 35738356244511)) (node (lf 1704096) (lf 819750798014988334) (lf 1704096) (lf 1704096))) (node (node (lf 113811198828687) (lf 3473689) (lf 6789149491433807593480) (lf 113811198828687)) (node (lf 61026049810447) (lf 136352529055808) (lf 8707655926492527198244) (lf 61026049810447)) (node (lf 8412634141899923931268) (lf 774706005648179230) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 1144046255204073524) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10671546515) (lf 3408201) (lf 1062927584632881164) (lf 10671546515)) (node (lf 92484965266054652776169490) (lf 8855148803294062952464) (lf 1071950177185005610) (lf 92484965266054652776169490)) (node (lf 129756332400836) (lf 954857684640038952) (lf 129756332400836) (lf 129756332400836)) (node (lf 132507192090799) (lf 954876376337989696) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805829785) (lf 3539327) (lf 1044939574134423564) (lf 10805829785)) (node (lf 35737953558581) (lf 7527172381168909221904) (lf 8781695115361749106744) (lf 35737953558581)) (node (lf 1098997070630109380) (lf 7379481350381815316524) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846315699) (lf 950356287525617672) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 155655) (lf 8523817079) (lf 129756532932620) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1080943082922860560) (lf 747675607495917582) (lf 88255274378863047984037892)) (node (lf 136901614297241) (lf 9150666003643397701648) (lf 8707908142365311565886) (lf 136901614297241)) (node (lf 2023623) (lf 9150422824656682041388) (lf 2023623) (lf 2023623))) (node (node (lf 110511187370119) (lf 8523849849) (lf 74770817318920) (lf 110511187370119)) (node (lf 26941055131661) (lf 107214061174830) (lf 1062939682751217700) (lf 26941055131661)) (node (lf 105015911309471) (lf 918817891968090136) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990891) (lf 1080959576402952238) (lf 1990891) (lf 1990891))) (node (node (lf 10035389090457605750792) (lf 3162411) (lf 8781442887394336833544) (lf 10035389090457605750792)) (node (lf 105015105872015) (lf 1117005970372755534) (lf 1062939679261163556) (lf 105015105872015)) (node (lf 99135754527527676485861384) (lf 9371765731446508404766) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8255283307) (lf 8855364996966898057270) (lf 8255283307) (lf 8255283307))) (node (node (lf 101715094446217) (lf 3359063) (lf 882795691481792524) (lf 101715094446217)) (node (lf 64325524299827) (lf 7379472327789397770256) (lf 1071953475719888944) (lf 64325524299827)) (node (lf 1712209) (lf 100059853537320) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 7822347338732888768584) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1335443) (lf 8121131065) (lf 950356289807319082) (lf 1335443)) (node (lf 127005875364007) (lf 878304192119652376) (lf 855761998687207438) (lf 127005875364007)) (node (lf 105015911276715) (lf 9371657641756916432920) (lf 105015911276715) (lf 105015911276715)) (node (lf 2040025) (lf 918828890305691692) (lf 2040025) (lf 2040025))) (node (node (lf 13624270987) (lf 3260675) (lf 8559928836122088685576) (lf 13624270987)) (node (lf 59926403915789) (lf 100066497396790) (lf 1044936279357980728) (lf 59926403915789)) (node (lf 35738356228145) (lf 8855364980474223640600) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564517) (lf 1080966172666970164) (lf 7852564517) (lf 7852564517))) (node (node (lf 1543675923) (lf 3359031) (lf 1044909887320457224) (lf 1543675923)) (node (lf 35737416605737) (lf 136352529088632) (lf 6789194543922755797030) (lf 35737416605737)) (node (lf 8560262142083443769480) (lf 8855337962174994251806) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722466349) (lf 900822188377571386) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1532059) (lf 3342697) (lf 1062942977795899404) (lf 1532059)) (node (lf 1499191) (lf 837748699420852240) (lf 855781789896507442) (lf 1499191)) (node (lf 132505178595529) (lf 131948912050216) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584161873) (lf 9150539935839179931724) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 11074183301) (lf 2056315) (lf 950367285460631602) (lf 11074183301)) (node (lf 57727112241161) (lf 837759151492251678) (lf 801728704534691860) (lf 57727112241161)) (node (lf 68723570860077) (lf 7600833261072361553944) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056347) (lf 95661807009838) (lf 2056347) (lf 2056347))) (node (node (lf 25840603766799) (lf 3211535) (lf 6567779555349635563528) (lf 25840603766799)) (node (lf 61026184060971) (lf 107214866972730) (lf 8781397866791225835556) (lf 61026184060971)) (node (lf 46734143692805) (lf 900806791724859422) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040927463) (lf 1080976068271767604) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295441557) (lf 3350935) (lf 8781695088973470040072) (lf 14295441557)) (node (lf 132503030849681) (lf 7822104113566684741648) (lf 7231916403891613597738) (lf 132503030849681)) (node (lf 51132458639373) (lf 1080950780309930014) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994218401956012) (lf 927851479636181056) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 105014166282395) (lf 3252619) (lf 1044936275599491084) (lf 105014166282395)) (node (lf 105015642841255) (lf 8855274904083629555728) (lf 7674701319752812838968) (lf 105015642841255)) (node (lf 1745107) (lf 113258019799080) (lf 1745107) (lf 1745107)) (node (lf 8892402629997261095088) (lf 9150666041026793046100) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13356032135) (lf 8389369917) (lf 950373883738456132) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 107213926793256) (lf 801722101559345172) (lf 90068884532267569981440010)) (node (lf 69823350956087) (lf 1080947480969248792) (lf 69823350956087) (lf 69823350956087)) (node (lf 942181) (lf 9371783754641110941742) (lf 942181) (lf 942181))) (node (node (lf 7600842271574581174410) (lf 3440927) (lf 8560036922513145774088) (lf 7600842271574581174410)) (node (lf 97318524510375) (lf 139651063988288) (lf 801730897652367396) (lf 97318524510375)) (node (lf 13893181639) (lf 6862972508620426952734) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 837769590544482358) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282159239) (lf 3375437) (lf 855765297221763084) (lf 12282159239)) (node (lf 92487031319406406267060242) (lf 774698303698042896) (lf 8707800044979138199594) (lf 92487031319406406267060242)) (node (lf 100948774286038799349235726) (lf 1144008871808172072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 1144027563506122816) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1319057) (lf 878288798419763216) (lf 1044942872669356044) (lf 1319057)) (node (lf 35737953558553) (lf 9371846788543219826704) (lf 1098982770468175932) (lf 35737953558553)) (node (lf 729171) (lf 8855220876281263800364) (lf 729171) (lf 729171)) (node (lf 68727597867061) (lf 828737104602660872) (lf 68727597867061) (lf 68727597867061))))) (node (node (node (node (lf 1106053) (lf 17114800375) (lf 1071972719321268238) (lf 1106053)) (node (lf 125355869642914) (lf 79173158985744) (lf 765690006005432334) (lf 125355869642914)) (node (lf 136351858475160) (lf 9372062961325334003728) (lf 136351858475160) (lf 136351858475160)) (node (lf 1777753) (lf 927836086473326636) (lf 1777753) (lf 1777753))) (node (node (lf 900799099506311300) (lf 8523817025) (lf 1044909887320064008) (lf 900799099506311300)) (node (lf 59926403964965) (lf 1144009973803499566) (lf 93469226270762) (lf 59926403964965)) (node (lf 105015642808479) (lf 1116976278525181976) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990819) (lf 1144009971320455214) (lf 1990819) (lf 1990819))) (node (node (lf 97317584773263) (lf 3309867) (lf 8560090965708674318344) (lf 97317584773263)) (node (lf 7010555477762724118670) (lf 1144027568137027662) (lf 8560145024297365651492) (lf 7010555477762724118670)) (node (lf 119311039013061) (lf 9150422816960100646942) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846266603) (lf 9372026953419035902006) (lf 16846266603) (lf 16846266603))) (node (node (lf 119309428072601) (lf 3359067) (lf 1071946878649925644) (lf 119309428072601)) (node (lf 33538930286629) (lf 9150359758868735950864) (lf 7674728336952530599984) (lf 33538930286629)) (node (lf 62127843434569) (lf 1116992771199516712) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211049) (lf 9371873840927309676616) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 872488965) (lf 136905775554793) (lf 950363986388828202) (lf 872488965)) (node (lf 1035923583015338118) (lf 918841536568459288) (lf 1062927584633257998) (lf 1035923583015338118)) (node (lf 138001260109995) (lf 819738698689347608) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711884953) (lf 927836089560449068) (lf 16711884953) (lf 16711884953))) (node (node (lf 42334217707533) (lf 3482023) (lf 6789068426640514777096) (lf 42334217707533)) (node (lf 130303739125925) (lf 1080971125167358006) (lf 127554087092284) (lf 130303739125925)) (node (lf 4362575929) (lf 954846692208443416) (lf 4362575929) (lf 4362575929)) (node (lf 15638241477) (lf 112155286831156) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013707411) (lf 3178809) (lf 7674701293364533772296) (lf 12013707411)) (node (lf 62126769446957) (lf 139651063988348) (lf 828753594928267302) (lf 62126769446957)) (node (lf 13893214411) (lf 7822338308443889827870) (lf 13893214411) (lf 13893214411)) (node (lf 110016824881924623630434348) (lf 8855364999165921312826) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10805797013) (lf 3309933) (lf 882802288551657484) (lf 10805797013)) (node (lf 34638307680295) (lf 1116971880478572560) (lf 8707718984583891894322) (lf 34638307680295)) (node (lf 14027432137) (lf 918844280247222312) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107241) (lf 1080976069077368908) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1105927) (lf 17114816755) (lf 950367285863284792) (lf 1105927)) (node (lf 31338833158153) (lf 900827138461597726) (lf 6567779561946705330196) (lf 31338833158153)) (node (lf 68723570810925) (lf 9371720692151699734552) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369933) (lf 1080959575597154350) (lf 8389369933) (lf 8389369933))) (node (node (lf 43432789794823) (lf 3457297) (lf 7231862342004387381256) (lf 43432789794823)) (node (lf 34637904994319) (lf 109964249595968) (lf 7674611236765148987428) (lf 34637904994319)) (node (lf 117111747322053) (lf 86869740421150) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 1080977167783411764) (lf 16577847527) (lf 16577847527))) (node (node (lf 1237015) (lf 3506497) (lf 738668406630367244) (lf 1237015)) (node (lf 1080961229026328720) (lf 9371630615761105649680) (lf 8707664936990316838954) (lf 1080961229026328720)) (node (lf 100344237589254090412032012) (lf 1144001175227432990) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574799) (lf 109959484866624) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 720663361889681550) (lf 3187075) (lf 104457765879820) (lf 720663361889681550)) (node (lf 135801968418983) (lf 900799095143661584) (lf 7674728341350577111096) (lf 135801968418983)) (node (lf 1744981) (lf 1144046255204073512) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 9372062998708729348180) (lf 1990771) (lf 1990771)))) (node (node (node (lf 22541129293831) (lf 2089087) (lf 1062965524495695952) (lf 22541129293831)) (node (lf 102815948431499) (lf 113262784528424) (lf 7231952420594004721684) (lf 102815948431499)) (node (lf 34638576148527) (lf 819738699360550936) (lf 34638576148527) (lf 34638576148527)) (node (lf 942187) (lf 1080959575597252654) (lf 942187) (lf 942187))) (node (node (lf 9346855575561) (lf 3178789) (lf 6789167505832317108232) (lf 9346855575561)) (node (lf 105015240155303) (lf 1117002671837872200) (lf 828752495416639524) (lf 105015240155303)) (node (lf 13893165191) (lf 9371729702649489375262) (lf 13893165191) (lf 13893165191)) (node (lf 136904835915977) (lf 9371783759039157452854) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10330428896601853558792) (lf 3359055) (lf 93469226123276) (lf 10330428896601853558792)) (node (lf 133603213598867) (lf 837748699420753936) (lf 8560090987698906873904) (lf 133603213598867)) (node (lf 131405666967755) (lf 900815587817930792) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485231) (lf 1144030862041055296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 352291) (lf 878301992559493136) (lf 1062977062656868364) (lf 352291)) (node (lf 35737953542185) (lf 9150503874056812068880) (lf 1098986069003108412) (lf 35737953542185)) (node (lf 679959) (lf 837764092583641132) (lf 679959) (lf 679959)) (node (lf 112434528969722038816768052) (lf 950373879711924232) (lf 112434528969722038816768052) (lf 112434528969722038816768052))))) (node (node (node (node (lf 1597573) (lf 16577880247) (lf 950356289404665892) (lf 1597573)) (node (lf 1368103) (lf 1144003925214478352) (lf 8707655914397899292686) (lf 1368103)) (node (lf 34638710399019) (lf 711652307498156056) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 94566322012204) (lf 8120901705) (lf 8120901705))) (node (node (lf 1138699) (lf 8389533761) (lf 6124958618387998687240) (lf 1138699)) (node (lf 33538393350181) (lf 13086752820) (lf 96767761154096) (lf 33538393350181)) (node (lf 860289795624386718) (lf 9150485864056349065240) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7315726437) (lf 1080963973643681844) (lf 7315726437) (lf 7315726437))) (node (node (lf 114909770817673) (lf 3244337) (lf 7231952413996934955016) (lf 114909770817673)) (node (lf 8781505959783715618958) (lf 1144030864524427348) (lf 8707800041680603316260) (lf 8781505959783715618958)) (node (lf 119310502109321) (lf 918821190502973470) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 918836583665762362) (lf 16040943819) (lf 16040943819))) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 1044926379994693644) (lf 7969822186296669536392)) (node (lf 64325255864357) (lf 6862972500923845558288) (lf 8781587024572645507120) (lf 64325255864357)) (node (lf 44535388905489) (lf 918836583665713192) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584210993) (lf 1117002667073142856) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 2483134469) (lf 136905641107641) (lf 1062965521945559082) (lf 2483134469)) (node (lf 31338833174565) (lf 1116999920173121560) (lf 8781505941087655018510) (lf 31338833174565)) (node (lf 1126004372998013082) (lf 1080947480969150488) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 614427) (lf 954857687324721196) (lf 614427) (lf 614427))) (node (node (lf 9887797121270329483274) (lf 3211529) (lf 792721504474628104) (lf 9887797121270329483274)) (node (lf 1062946280693907620) (lf 107214866481210) (lf 6272640672762163413028) (lf 1062946280693907620)) (node (lf 565315) (lf 1116976278794076184) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 136347495432244) (lf 15906676901) (lf 15906676901))) (node (node (lf 46730922074131) (lf 3391803) (lf 7674728314962298044424) (lf 46730922074131)) (node (lf 62125695639569) (lf 6420151563962208682000) (lf 9002839861568947552294) (lf 62125695639569)) (node (lf 13893197963) (lf 9371864810638310735902) (lf 13893197963) (lf 13893197963)) (node (lf 130307900154029) (lf 954865383906115642) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1310868) (lf 3244399) (lf 1071953475719790604) (lf 1310868)) (node (lf 101717107957927) (lf 7527091316375616405520) (lf 855785088431390776) (lf 101717107957927)) (node (lf 14027432081) (lf 1117002666804314152) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074417) (lf 1144026463994871884) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 9597689991) (lf 16846250171) (lf 127557509644348) (lf 9597689991)) (node (lf 57728186064937) (lf 1080971123556745246) (lf 9002749779680795328532) (lf 57728186064937)) (node (lf 11658900736126696718380) (lf 7600842268271616311320) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 14564335777) (lf 6863008546213539004462) (lf 14564335777) (lf 14564335777))) (node (node (lf 96216999387271) (lf 3293461) (lf 8781388844198808289288) (lf 96216999387271)) (node (lf 25841409253391) (lf 116561319460928) (lf 792723698397610020) (lf 25841409253391)) (node (lf 125908377247941) (lf 774706001621647390) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 1080980466318344244) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268893331) (lf 3227973) (lf 78069352218636) (lf 10268893331)) (node (lf 32439284441139) (lf 6715326490739862650896) (lf 882798990016872490) (lf 32439284441139)) (node (lf 130306155323589) (lf 94562295316520) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361578709332567834670) (lf 1080976068271767616) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 855771350710796430) (lf 3441021) (lf 129749620326412) (lf 855771350710796430)) (node (lf 9076626847213796245654) (lf 1080943082922835984) (lf 8560226100085774745656) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 783720896652492844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 1144046255204171888) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 22541666230281) (lf 140204578889967) (lf 1071986467847127148) (lf 22541666230281)) (node (lf 6862972516324592599178) (lf 918828892922937388) (lf 1044916484390223892) (lf 6862972516324592599178)) (node (lf 69823216705583) (lf 837753097870065688) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925349) (lf 9150485876150976970798) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898505) (lf 3309861) (lf 8560054936911655288840) (lf 44531361898505)) (node (lf 131404458762415) (lf 1144024269602144328) (lf 8560118002699601379364) (lf 131404458762415)) (node (lf 57729796874311) (lf 1080950779504132126) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052579048063176) (lf 1116992771199598646) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10330573028832560988168) (lf 3539279) (lf 127554087092236) (lf 10330573028832560988168)) (node (lf 1089973376418857106) (lf 954842291477217296) (lf 8560118009296671146032) (lf 1089973376418857106)) (node (lf 131405666967695) (lf 1144009971319816232) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773255855) (lf 136347764326464) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1400995) (lf 107212047908880) (lf 1099008059235991564) (lf 1400995)) (node (lf 66524279119913) (lf 8855364976076177129488) (lf 1062977062656868412) (lf 66524279119913)) (node (lf 103367511432038938879508502) (lf 94566321913900) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641205973) (lf 116009617113100) (lf 136905641205973) (lf 136905641205973)))))) (node (node (node (node (node (lf 155653) (lf 134706416615636) (lf 14160461836) (lf 155653)) (node (lf 55528088969221) (lf 927848735286345744) (lf 738668408241160206) (lf 55528088969221)) (node (lf 66524279021593) (lf 9150539902853831098384) (lf 7674728344649111994430) (lf 66524279021593)) (node (lf 1728711) (lf 7527109346167288709164) (lf 1728711) (lf 1728711))) (node (node (lf 79791760605864921497911300) (lf 140204511707326) (lf 765686706262343688) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 837765199141748782) (lf 801730904363253796) (lf 1417261)) (node (lf 69823216607263) (lf 837753101896597528) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990887) (lf 927837189072076846) (lf 1990887) (lf 1990887))) (node (node (lf 44533509398537) (lf 3260711) (lf 7674638242969750470664) (lf 44533509398537)) (node (lf 105015105904783) (lf 112163273277516) (lf 882795691481989156) (lf 105015105904783)) (node (lf 99135754527527676485877828) (lf 819741997895434270) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117024664621449416) (lf 900819989354315830) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 101715094462601) (lf 3424597) (lf 828752495148040204) (lf 101715094462601)) (node (lf 64325255864371) (lf 6420241635954756255760) (lf 936845484885508144) (lf 64325255864371)) (node (lf 1071971074416656526) (lf 131948911951912) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9372026984762097385646) (lf 9150503904843137646664) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 1204363) (lf 2039929) (lf 950367284655325222) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 878297595049787416) (lf 8560117990604973473806) (lf 88859811120682653817520134)) (node (lf 94905178124558541550665754) (lf 8855148807692109463576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 9371846803936382615596) (lf 16711885013) (lf 16711885013))) (node (node (lf 2885804043) (lf 3219847) (lf 7010402333927667777544) (lf 2885804043)) (node (lf 59926672416781) (lf 139648916504628) (lf 101165807665208) (lf 59926672416781)) (node (lf 35738356260921) (lf 9150503878454858579992) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 900822184887795764) (lf 7315693637) (lf 7315693637))) (node (node (lf 936845489248256136) (lf 3227955) (lf 9002839845076273135624) (lf 936845489248256136)) (node (lf 35737416622097) (lf 1144046257687216240) (lf 9003074047650059616292) (lf 35737416622097)) (node (lf 7969930299079227113608) (lf 86869740617758) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 102262903406650) (lf 1941613) (lf 1941613))) (node (node (lf 1302683) (lf 3342691) (lf 882798990016725004) (lf 1302683)) (node (lf 64324987297813) (lf 9150368766067990708240) (lf 828760191998033970) (lf 64324987297813)) (node (lf 14027448525) (lf 109955995140136) (lf 14027448525) (lf 14027448525)) (node (lf 7584194641) (lf 927853681746493516) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 10000343173) (lf 9187586568371679461560) (lf 1044951123838697520) (lf 10000343173)) (node (lf 57727649128487) (lf 107212987236382) (lf 8781695092272004923406) (lf 57727649128487)) (node (lf 68723839311931) (lf 6862963498122637312024) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728667) (lf 9372062976718496792620) (lf 1728667) (lf 1728667))) (node (node (lf 43431850270731) (lf 3244301) (lf 6125057697579801018376) (lf 43431850270731)) (node (lf 26941189349415) (lf 1080971125435793466) (lf 7674593222366639472676) (lf 26941189349415)) (node (lf 46734412161093) (lf 819741997224230942) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1117002666804314164) (lf 7449944167) (lf 7449944167))) (node (node (lf 10182981059645284720644) (lf 3162431) (lf 8781587002582412951560) (lf 10182981059645284720644)) (node (lf 91882494649641645491191824) (lf 7379382255796850196496) (lf 8707908129171172032550) (lf 91882494649641645491191824)) (node (lf 59928820162629) (lf 954849990743326750) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152652) (lf 9372062984415078187066) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10551960982613777367054) (lf 3228021) (lf 855785088431357964) (lf 10551960982613777367054)) (node (lf 135802505339063) (lf 7379535378184181071888) (lf 1071957873766400056) (lf 135802505339063)) (node (lf 8855378520966094717072) (lf 1144026463994478632) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132506789224625) (lf 1117005965608026190) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 11208351879) (lf 8389566525) (lf 1044951124778221630) (lf 11208351879)) (node (lf 90068884532267570048622626) (lf 1144003926154002462) (lf 7010555462912068419604) (lf 90068884532267570048622626)) (node (lf 69823350956091) (lf 83567179104280) (lf 69823350956091) (lf 69823350956091)) (node (lf 14497218720) (lf 837765192497971246) (lf 14497218720) (lf 14497218720))) (node (node (lf 6420178585566483398790) (lf 3522841) (lf 747672308961034248) (lf 6420178585566483398790)) (node (lf 34637770711055) (lf 10939760704) (lf 8781442902787499622436) (lf 34637770711055)) (node (lf 8412670170696942895236) (lf 9371720695450234617886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 136347764326452) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12282159251) (lf 3424585) (lf 1071934784021839884) (lf 12282159251)) (node (lf 92487031319406406334308386) (lf 9150296708473952649232) (lf 1098971775351881770) (lf 92487031319406406334308386)) (node (lf 1695823) (lf 1080958476085461032) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 1080977167783411776) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805829777) (lf 684626312694005776) (lf 1062953972912341004) (lf 10805829777)) (node (lf 31339772813353) (lf 7822320286348798918672) (lf 8781713129760258621496) (lf 31339772813353)) (node (lf 972894631594852500) (lf 7527055302971760164908) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9224480056519836713138) (lf 950357387037261832) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 155659) (lf 8121147447) (lf 134154579509260) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1080971122617221136) (lf 7010510423617259749390) (lf 88255274414891845003001860)) (node (lf 12416630936) (lf 1080943083728535568) (lf 8781695118660283990078) (lf 12416630936)) (node (lf 1630359) (lf 837764097012875308) (lf 1630359) (lf 1630359))) (node (node (lf 84122371432581) (lf 8523849841) (lf 855758700151930888) (lf 84122371432581)) (node (lf 59926672416811) (lf 918841538044854318) (lf 1098968479770247204) (lf 59926672416811)) (node (lf 140200551866551) (lf 927825091357048856) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925315) (lf 9372026949020989390894) (lf 1925315) (lf 1925315))) (node (node (lf 10035389090457605734408) (lf 3195179) (lf 6789203534629336137736) (lf 10035389090457605734408)) (node (lf 131404458746023) (lf 113260637421646) (lf 1071946878650122276) (lf 131404458746023)) (node (lf 114912455614661) (lf 837756396404949022) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742763) (lf 9150512902146787754038) (lf 7315742763) (lf 7315742763))) (node (node (lf 119309428007061) (lf 3424599) (lf 936838887815544844) (lf 119309428007061)) (node (lf 29140480991253) (lf 7527046280379342618640) (lf 1098975073886765104) (lf 29140480991253)) (node (lf 44535523156041) (lf 900819985864507432) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211053) (lf 8855365006862502707272) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 1597587) (lf 66528306077753) (lf 950357389318963242) (lf 1597587)) (node (lf 127005875298439) (lf 89620398735384) (lf 882783596854083598) (lf 127005875298439)) (node (lf 105015911211163) (lf 774702701744554008) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777817) (lf 9371864818334892130348) (lf 1777817) (lf 1777817))) (node (node (lf 11476885643) (lf 3293443) (lf 8707502788712033533960) (lf 11476885643)) (node (lf 59927477723149) (lf 900827140072210486) (lf 1098979474886524984) (lf 59927477723149)) (node (lf 4362592313) (lf 9150512885654113337368) (lf 4362592313) (lf 4362592313)) (node (lf 6778560549) (lf 1116994970222805044) (lf 6778560549) (lf 6778560549))) (node (node (lf 1812111379) (lf 3408183) (lf 1062924286098374664) (lf 1812111379)) (node (lf 26941055115281) (lf 1144050655733727352) (lf 792724797909237798) (lf 26941055115281)) (node (lf 8560262142083443753096) (lf 9150485867354883948574) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 9371846811632964010042) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671579275) (lf 3178861) (lf 828759092217905164) (lf 10671579275)) (node (lf 34638441930803) (lf 79169132593168) (lf 882803388063383602) (lf 34638441930803)) (node (lf 114912858284177) (lf 136347495432232) (lf 114912858284177) (lf 114912858284177)) (node (lf 7584161841) (lf 954875279510765644) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 13221666949) (lf 8523849851) (lf 1062965522482430002) (lf 13221666949)) (node (lf 31339370061861) (lf 878304192522305566) (lf 828750302298963988) (lf 31339370061861)) (node (lf 35738221977645) (lf 8855211858086892765208) (lf 35738221977645) (lf 35738221977645)) (node (lf 137453047988378) (lf 900815587817979950) (lf 137453047988378) (lf 137453047988378))) (node (node (lf 43432789811215) (lf 3293455) (lf 6789140484234552836104) (lf 43432789811215)) (node (lf 34637904994343) (lf 1144016570873266234) (lf 6494019616045590200356) (lf 34637904994343)) (node (lf 97926681079912863791333380) (lf 927828389891735582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 1117004865827602484) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235077) (lf 3375425) (lf 8781713103371979554824) (lf 117108257235077)) (node (lf 132503030833297) (lf 8855121781696298680336) (lf 7674638261661448142890) (lf 132503030833297)) (node (lf 59928551661581) (lf 9372026940224896368670) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 954873077803057216) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88521357582479) (lf 3449251) (lf 1062950674377408524) (lf 88521357582479)) (node (lf 105015642841239) (lf 9150422809263519252496) (lf 8560145035292481929272) (lf 105015642841239)) (node (lf 1728707) (lf 1144027563506122792) (lf 1728707) (lf 1728707)) (node (lf 1085498367919390896) (lf 1080980467123880020) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 7305658333200028598407) (lf 68727329366077) (lf 1044951125180874820) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 10939170856) (lf 7010564470111323176980) (lf 102816082665643)) (node (lf 35738356146207) (lf 1116976278525083672) (lf 35738356146207) (lf 35738356146207)) (node (lf 827427) (lf 900815587818078254) (lf 827427) (lf 827427))) (node (node (lf 7600842271574581174406) (lf 3473695) (lf 8707610875103090622472) (lf 7600842271574581174406)) (node (lf 105015240155307) (lf 918844288233209928) (lf 7010564478907416199204) (lf 105015240155307)) (node (lf 15503794375) (lf 783713200876404766) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820840) (lf 8855274924974350483510) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 6715326495144419672198) (lf 3391821) (lf 1044916484389896204) (lf 6715326495144419672198)) (node (lf 102816619585683) (lf 783705503087001616) (lf 8707908131370195288106) (lf 102816619585683)) (node (lf 100949364644900102929465358) (lf 95661001654312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735727) (lf 1080980466318344256) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805780625) (lf 79169333821456) (lf 1062957271447273484) (lf 10805780625)) (node (lf 66524816023607) (lf 7600977371862391160848) (lf 936856480001851452) (lf 66524816023607)) (node (lf 729159) (lf 9150368781461153497132) (lf 729159) (lf 729159)) (node (lf 66528305913909) (lf 74772361216008) (lf 66528305913909) (lf 66528305913909))))) (node (node (node (node (lf 1138821) (lf 16712130791) (lf 950352989795991572) (lf 1138821)) (node (lf 1026915284114751620) (lf 89619862355984) (lf 6789194530728616263694) (lf 1026915284114751620)) (node (lf 16644513944) (lf 1143993478646038544) (lf 16644513944) (lf 16644513944)) (node (lf 5973385289) (lf 954857684640202796) (lf 5973385289) (lf 5973385289))) (node (node (lf 900803497552822404) (lf 8523751489) (lf 1062924286097981448) (lf 900803497552822404)) (node (lf 33538124898317) (lf 1144021519413788718) (lf 1044928582776586282) (lf 33538124898317)) (node (lf 140200551833775) (lf 83571205734424) (lf 140200551833775) (lf 140200551833775)) (node (lf 1597603) (lf 100059853537332) (lf 1597603) (lf 1597603))) (node (node (lf 114909770817679) (lf 3326251) (lf 9002812823478508863496) (lf 114909770817679)) (node (lf 8781505959783715651750) (lf 1080980471888609364) (lf 8707718976887310499876) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 837756400431480862) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 1116992771468492854) (lf 15906726091) (lf 15906726091))) (node (node (lf 119309428007049) (lf 3391835) (lf 1098968476816801804) (lf 119309428007049)) (node (lf 33538930286613) (lf 774698309066784784) (lf 8560172052492199690288) (lf 33538930286613)) (node (lf 44535523123217) (lf 100063880069160) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856913489) (lf 9150666034429723279432) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 2483101701) (lf 136905775554745) (lf 950367284923760682) (lf 2483101701)) (node (lf 1035927981061849222) (lf 927848735823216664) (lf 1071934784022216718) (lf 1035927981061849222)) (node (lf 855786745484361882) (lf 837753097467265048) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761883) (lf 9371873825534146887724) (lf 761883) (lf 761883))) (node (node (lf 9887652990688889487364) (lf 3547567) (lf 666607515668217864) (lf 9887652990688889487364)) (node (lf 130304007577765) (lf 1144014371850010678) (lf 129753110380604) (lf 130304007577765)) (node (lf 4362575921) (lf 9150666008041444212760) (lf 4362575921) (lf 4362575921)) (node (lf 15638241445) (lf 113254932676660) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 3211577) (lf 8560145008904202862600) (lf 12013723795)) (node (lf 62125695672337) (lf 5829855753602429288464) (lf 8560118003799113007142) (lf 62125695672337)) (node (lf 15772262603) (lf 8855355976573503766558) (lf 15772262603) (lf 15772262603)) (node (lf 110016824868412175078228012) (lf 9150512904345811009594) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10738679956) (lf 3342701) (lf 936845484885409804) (lf 10738679956)) (node (lf 93696104730989123407855638) (lf 79173159125008) (lf 9002866889763781591090) (lf 93696104730989123407855638)) (node (lf 132505178579145) (lf 927851479636181032) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 9372026965513663807564) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1006706695) (lf 17114816747) (lf 1062965522885083192) (lf 1006706695)) (node (lf 57728185999397) (lf 918841536971112478) (lf 6789140490831622602772) (lf 57728185999397)) (node (lf 11658630518499585720364) (lf 783709901536215064) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 778319) (lf 1116988373152989230) (lf 778319) (lf 778319))) (node (node (lf 43433863667727) (lf 3522833) (lf 7674584199774221926408) (lf 43433863667727)) (node (lf 61027123601455) (lf 112163272884288) (lf 8560054952304818077732) (lf 61027123601455)) (node (lf 112713432342661) (lf 1144001175226744862) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 1117005965339246644) (lf 16040911047) (lf 16040911047))) (node (node (lf 2080579607) (lf 3547567) (lf 765690004797243404) (lf 2080579607)) (node (lf 131953275027600) (lf 711647908646338576) (lf 828755793951522858) (lf 131953275027600)) (node (lf 100344827939109294114947084) (lf 783720896249823272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574767) (lf 1144024264971190336) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 855771900802187414) (lf 3219847) (lf 107756703416332) (lf 855771900802187414)) (node (lf 7010591510958326464662) (lf 918813493921579024) (lf 8560172056890246201400) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 136347764326440) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255348851) (lf 1144030862041382996) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 40133315338247) (lf 8523800687) (lf 1062977069569114216) (lf 40133315338247)) (node (lf 129205167038635) (lf 13087244328) (lf 9002839851673342902292) (lf 129205167038635)) (node (lf 34638576148511) (lf 8855256894083166552088) (lf 34638576148511) (lf 34638576148511)) (node (lf 876611) (lf 1116988373153087534) (lf 876611) (lf 876611))) (node (node (lf 26939175854093) (lf 3195173) (lf 765686707470549000) (lf 26939175854093)) (node (lf 97318524477583) (lf 109962102538312) (lf 7010591500505180471332) (lf 97318524477583)) (node (lf 15503777927) (lf 837756396002246686) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803301) (lf 900819985864589366) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10330573011789929414664) (lf 3408207) (lf 96767761055756) (lf 10330573011789929414664)) (node (lf 837769598262853778) (lf 79169132494864) (lf 828759092486406192) (lf 837769598262853778)) (node (lf 114912858300559) (lf 918829986595848232) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452495) (lf 1117024657037197376) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 417827) (lf 878304191582781456) (lf 1071984262045827084) (lf 417827)) (node (lf 35737953542169) (lf 918813497142902800) (lf 1044949469739221052) (lf 35737953542169)) (node (lf 974919) (lf 94562295382060) (lf 974919) (lf 974919)) (node (lf 112434676543674628493180980) (lf 936823495659749384) (lf 112434676543674628493180980) (lf 112434676543674628493180980))))) (node (node (node (node (lf 1138823) (lf 17114783975) (lf 116009483075620) (lf 1138823)) (node (lf 30239724216359) (lf 1144021517400522768) (lf 8781442890692871716878) (lf 30239724216359)) (node (lf 67624193466427) (lf 6862900447727854010392) (lf 67624193466427) (lf 67624193466427)) (node (lf 5973286937) (lf 1144008871808335916) (lf 5973286937) (lf 5973286937))) (node (node (lf 1006739467) (lf 8121098305) (lf 6272532570977943535624) (lf 1006739467)) (node (lf 26941055082509) (lf 112163272884276) (lf 855780696961564720) (lf 26941055082509)) (node (lf 1144019321196298414) (lf 900803496679899160) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 7852597349) (lf 1116992771199516724) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559497) (lf 3309873) (lf 7674674271766769500168) (lf 114910844559497)) (node (lf 8781505959233624260750) (lf 1144030866671910996) (lf 8707908128071660404772) (lf 8781505959233624260750)) (node (lf 128106595131529) (lf 927828389891932190) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 927843783054721082) (lf 16040943787) (lf 16040943787))) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 1062940778772611084) (lf 7969822190145161560200)) (node (lf 64325255864341) (lf 783705504295010320) (lf 8707908134668730171440) (lf 64325255864341)) (node (lf 62127843418129) (lf 927843783054671912) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 9372062992111659581512) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 4630618117) (lf 136904835801273) (lf 1071972721200316458) (lf 4630618117)) (node (lf 22542605918217) (lf 89620399226904) (lf 7674728318260832927758) (lf 22542605918217)) (node (lf 1126002723126591642) (lf 1116976278524985368) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007643) (lf 9150666019036560490540) (lf 1007643) (lf 1007643))) (node (node (lf 9887797121270128132100) (lf 3293449) (lf 828750301493657608) (lf 9887797121270128132100)) (node (lf 129754184655018) (lf 900827140340645946) (lf 6494001601647080685604) (lf 129754184655018)) (node (lf 1614019) (lf 9372062965723380514840) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 8322023476) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801122323) (lf 3522875) (lf 8560172030501967134728) (lf 46732801122323)) (node (lf 62126769446929) (lf 684626311687372816) (lf 1044926379994873894) (lf 62126769446929)) (node (lf 8634004080183119200394) (lf 9150512888952648220702) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057823949) (lf 9150666026733141884986) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1302559) (lf 3285391) (lf 1098975073886666764) (lf 1302559)) (node (lf 101717107957911) (lf 7822239221555506102288) (lf 882806686598266936) (lf 101717107957911)) (node (lf 16174948553) (lf 109959484866600) (lf 16174948553) (lf 16174948553)) (node (lf 132507191877809) (lf 954876379022393422) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 10134560903) (lf 1144052310303654074) (lf 129756532932668) (lf 10134560903)) (node (lf 57727649128457) (lf 1116982328389730334) (lf 765693304540315668) (lf 57727649128457)) (node (lf 1564735) (lf 8855220865286147522584) (lf 1564735) (lf 1564735)) (node (lf 1769680) (lf 819750793988456494) (lf 1769680) (lf 1769680))) (node (node (lf 113811198713999) (lf 3375385) (lf 9002749773083725561864) (lf 113811198713999)) (node (lf 61026049810471) (lf 131952334995520) (lf 7231916400593078714404) (lf 61026049810471)) (node (lf 117111747289221) (lf 7600833264370896437278) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 1117009263874179124) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671562903) (lf 3293509) (lf 855761998686830604) (lf 10671562903)) (node (lf 63225610018867) (lf 6862900443329807499280) (lf 936842186350624810) (lf 63225610018867)) (node (lf 114362968260804) (lf 900814488306286632) (lf 114362968260804) (lf 114362968260804)) (node (lf 110620845065368920025317422) (lf 1117004865827602496) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805829785) (lf 3506557) (lf 130849266171916) (lf 10805829785)) (node (lf 9076653869361651826838) (lf 1116971880478670864) (lf 8707800052675719594040) (lf 9076653869361651826838)) (node (lf 119311307415701) (lf 6715398563727063498796) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846332147) (lf 1144050653250683000) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 40133852274697) (lf 140204578824383) (lf 639585914816921608) (lf 40133852274697)) (node (lf 8633913991695816810658) (lf 1080958479508570156) (lf 1062930883168141332) (lf 8633913991695816810658)) (node (lf 69823216705567) (lf 7379535382582227583000) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 900815591307804718) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398543) (lf 3326245) (lf 6789194527430081380360) (lf 44533509398543)) (node (lf 131403519221903) (lf 954875282128011340) (lf 8707691955289546227748) (lf 131403519221903)) (node (lf 57729796874309) (lf 1116979577059967006) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117024664621465828) (lf 100063880151094) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10330573028832560971784) (lf 3211601) (lf 129753110380556) (lf 10330573028832560971784)) (node (lf 8929061901273685835922) (lf 1080943082922639376) (lf 8707691961886615994416) (lf 8929061901273685835922)) (node (lf 131405532717199) (lf 102258474123304) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017742) (lf 1144050653250650176) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1466531) (lf 900799095143686160) (lf 792721504877281294) (lf 1466531)) (node (lf 66524279119897) (lf 9150512881256066826256) (lf 1071984262045827132) (lf 66524279119897)) (node (lf 1777875) (lf 9150404810258172526636) (lf 1777875) (lf 1777875)) (node (lf 1117027414004498644) (lf 116009885581324) (lf 1117027414004498644) (lf 1117027414004498644)))))) (node (node (node (node (node (lf 548869) (lf 136355885383892) (lf 116011630624780) (lf 548869)) (node (lf 88253503491431971867082756) (lf 954852740864573456) (lf 8707601871202370748430) (lf 88253503491431971867082756)) (node (lf 94300641436780481776877608) (lf 954842294161932304) (lf 8560172060188781084734) (lf 94300641436780481776877608)) (node (lf 2023635) (lf 7600896322462261133356) (lf 2023635) (lf 2023635))) (node (node (lf 79791760605869319544422404) (lf 140204243271870) (lf 792708304429219848) (lf 79791760605869319544422404)) (node (lf 26941055131685) (lf 837765192699297838) (lf 828752502127525924) (lf 26941055131685)) (node (lf 96114251527134608856891438) (lf 9371783742546483036184) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1892547) (lf 9371873826633658515502) (lf 1892547) (lf 1892547))) (node (node (lf 10035389073414974177288) (lf 3309863) (lf 8560081958509419560968) (lf 10035389073414974177288)) (node (lf 131404458746027) (lf 1144026468625399884) (lf 936838887815741476) (lf 131404458746027)) (node (lf 99135164195684672269221896) (lf 8855256897381701435422) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 8855355989767643299894) (lf 1925227) (lf 1925227))) (node (node (lf 88520954912905) (lf 3473749) (lf 90163980304396) (lf 88520954912905)) (node (lf 33538661834789) (lf 6862963493724590800912) (lf 1044931877553012784) (lf 33538661834789)) (node (lf 1071971074416623758) (lf 136347495333928) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9372022478413690945710) (lf 918844283468480584) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1335435) (lf 8121147497) (lf 1062965521677123622) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 89620398637080) (lf 8707691943194918322190) (lf 88859811120685952352403462)) (node (lf 94905178124558541550600218) (lf 9150296712871999160344) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 8855355984270085161004) (lf 14564368537) (lf 14564368537))) (node (node (lf 10403045515) (lf 3227907) (lf 7231763262812585050120) (lf 10403045515)) (node (lf 33538124849165) (lf 837769597188259894) (lf 855785095008075832) (lf 33538124849165)) (node (lf 35738356260913) (lf 918817895189413912) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 918836583665713204) (lf 7315693605) (lf 7315693605))) (node (node (lf 936845490254913672) (lf 3277107) (lf 882780298319200264) (lf 936845490254913672)) (node (lf 62126769446959) (lf 1144046259834699888) (lf 765703200144965670) (lf 62126769446959)) (node (lf 8560226109437932765320) (lf 1144001175226941470) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930637) (lf 1144016568389730362) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1269907) (lf 3211625) (lf 936842186350477324) (lf 1269907)) (node (lf 93091568025198314593337364) (lf 783705508321542160) (lf 8707691962986127622194) (lf 93091568025198314593337364)) (node (lf 132505178595533) (lf 112155286831144) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584194609) (lf 9371873843126332932172) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 11074084997) (lf 1121531562716496056) (lf 1062965522348212272) (lf 11074084997)) (node (lf 31338833174537) (lf 878297595452440606) (lf 8781713106670514438158) (lf 31338833174537)) (node (lf 33539064504365) (lf 774702703086764056) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056395) (lf 1144008871808827436) (lf 2056395) (lf 2056395))) (node (node (lf 17043571204103) (lf 3293453) (lf 6272631650169745866760) (lf 17043571204103)) (node (lf 34637904994347) (lf 1116999922454822970) (lf 8560036937906308562980) (lf 34637904994347)) (node (lf 55530505183301) (lf 837756396002148382) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274535) (lf 109959484866612) (lf 7047274535) (lf 7047274535))) (node (node (lf 14295408787) (lf 3211583) (lf 9002947931467330224136) (lf 14295408787)) (node (lf 97318524526737) (lf 7526956208386795044880) (lf 8781695105466144456742) (lf 97318524526737)) (node (lf 44535388872717) (lf 9371900839435329765406) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 1144016568390221882) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86441664369572064459407374) (lf 3277173) (lf 882806686598234124) (lf 86441664369572064459407374)) (node (lf 101717107859607) (lf 7600896307069098344464) (lf 1098979471933276216) (lf 101717107859607)) (node (lf 696403) (lf 1080977167783411752) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 9372062995410194464846) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 13355835527) (lf 8389501021) (lf 1062965523287736382) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 1144021518340046878) (lf 8707655917696434176020) (lf 90068884478223274941366282)) (node (lf 35738356211759) (lf 900803493190074392) (lf 35738356211759) (lf 35738356211759)) (node (lf 843877) (lf 9150422825756193669166) (lf 843877) (lf 843877))) (node (node (lf 7600770206283894702214) (lf 3359007) (lf 7010510420318724866056) (lf 7600770206283894702214)) (node (lf 61027123585063) (lf 13087244352) (lf 9002803831672416895012) (lf 61027123585063)) (node (lf 8412670172895966150788) (lf 783713200071098398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642281) (lf 1144050653250650164) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671546503) (lf 3457353) (lf 792714901499052044) (lf 10671546503)) (node (lf 92487031301390908245950482) (lf 711647914283483152) (lf 7674701312056231444522) (lf 92487031301390908245950482)) (node (lf 61028331806735) (lf 1116987273641295912) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058063) (lf 1117005965339246656) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805780625) (lf 734173610343907344) (lf 1071961172301299724) (lf 10805780625)) (node (lf 31339772813337) (lf 9150485859658302554128) (lf 9003074058645175894072) (lf 31339772813337)) (node (lf 1098997070630109332) (lf 7600842279266732589100) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007157) (lf 828737103797354504) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 548883) (lf 8523800631) (lf 950352989393338382) (lf 548883)) (node (lf 88255274414894044026257412) (lf 1116971880478695440) (lf 8560036925811680657422) (lf 88255274414894044026257412)) (node (lf 16644513974) (lf 9372026932528314974224) (lf 9003074065242245660740) (lf 16644513974)) (node (lf 2023575) (lf 900814488306450476) (lf 2023575) (lf 2023575))) (node (node (lf 684626317392527492) (lf 8523849793) (lf 882780298318807048) (lf 684626317392527492)) (node (lf 33538124898341) (lf 1080971124630487086) (lf 91270203015206) (lf 33538124898341)) (node (lf 140200551866543) (lf 954846689523925016) (lf 140200551866543) (lf 140200551866543)) (node (lf 1925283) (lf 1116988373421981742) (lf 1925283) (lf 1925283))) (node (node (lf 88520417992841) (lf 3244331) (lf 801715504489578504) (lf 88520417992841)) (node (lf 131403384938639) (lf 113262784905294) (lf 1098968476816998436) (lf 131403384938639)) (node (lf 128106595147973) (lf 7379535385880762466334) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 9150666024534118629430) (lf 7449960491) (lf 7449960491))) (node (node (lf 101715631349897) (lf 3473751) (lf 1044925280483049484) (lf 101715631349897)) (node (lf 64324987412517) (lf 7600833256674315042832) (lf 7231979457584931782704) (lf 64324987412517)) (node (lf 62127843434573) (lf 927841584031383592) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 9150512912042392404040) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 7158066364012550996100) (lf 8121032761) (lf 950360687853895722) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 107212584779800) (lf 936826793187835918) (lf 819750800901554310)) (node (lf 138001528610987) (lf 783709901133512728) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 8855364991469339918380) (lf 16711885001) (lf 16711885001))) (node (node (lf 13624500363) (lf 3318163) (lf 8781289765007005958152) (lf 13624500363)) (node (lf 97318390292645) (lf 918841538581725238) (lf 104464342564924) (lf 97318390292645)) (node (lf 4362592305) (lf 927825094444171288) (lf 4362592305) (lf 4362592305)) (node (lf 15906709733) (lf 102262903357492) (lf 15906709733) (lf 15906709733))) (node (node (lf 3422724115) (lf 3424567) (lf 1098953083654209544) (lf 3422724115)) (node (lf 62125695672361) (lf 1144050657881211000) (lf 8560081975002093977638) (lf 62125695672361)) (node (lf 1663051) (lf 900806795214782494) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 9150503897146556252218) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12550660251) (lf 3244397) (lf 96761050169356) (lf 12550660251)) (node (lf 31339772796967) (lf 918813493921480720) (lf 1062947375842558002) (lf 31339772796967)) (node (lf 16174948559) (lf 8322023464) (lf 16174948559) (lf 16174948559)) (node (lf 62129454063665) (lf 9371900864724097204300) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 13221798021) (lf 8389615675) (lf 1098994319501459506) (lf 13221798021)) (node (lf 26940786647049) (lf 89620801388574) (lf 87970862825492) (lf 26940786647049)) (node (lf 68723839311925) (lf 9150359763266782461976) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241820749) (lf 918829986595897390) (lf 6241820749) (lf 6241820749))) (node (node (lf 43433863553039) (lf 3375377) (lf 738665109706276872) (lf 43433863553039)) (node (lf 26941189316623) (lf 1144021520219095098) (lf 6789167521225479897124) (lf 26941189316623)) (node (lf 97926681115941660810297348) (lf 1080950779504033822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 112158508154932) (lf 15638257863) (lf 15638257863))) (node (node (lf 14295408773) (lf 3408193) (lf 9003074032256896827400) (lf 14295408773)) (node (lf 97318457409680) (lf 9150269686876188377104) (lf 8560081977201117233194) (lf 97318457409680)) (node (lf 59929625468941) (lf 1116979577328959518) (lf 59929625468941) (lf 59929625468941)) (node (lf 1080994217999302828) (lf 1080973869248479296) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 105014166282391) (lf 3473785) (lf 1071957873766367244) (lf 105014166282391)) (node (lf 135802505322675) (lf 837748703850086416) (lf 8707718987882426777656) (lf 135802505322675)) (node (lf 1990867) (lf 1117024657037197352) (lf 1990867) (lf 1990867)) (node (lf 1085498367650955440) (lf 9372026969911710318676) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1122313) (lf 68726792364093) (lf 1062965523690389572) (lf 1122313)) (node (lf 96218878664843) (lf 107214866432040) (lf 9002812830075578630164) (lf 96218878664843)) (node (lf 69823350956079) (lf 83571205636120) (lf 69823350956079) (lf 69823350956079)) (node (lf 876647) (lf 918829986595995694) (lf 876647) (lf 876647))) (node (node (lf 7600842271574514024582) (lf 3490079) (lf 8781397851398063046664) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 927851487487967304) (lf 8707664933691781955620) (lf 97318524510351)) (node (lf 13490512007) (lf 9150368773764572102686) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 9150422830154240180278) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1253401) (lf 3457357) (lf 1062930883167813644) (lf 1253401)) (node (lf 133603213631667) (lf 79168327188496) (lf 6789203556619568693296) (lf 133603213631667)) (node (lf 100949364644900102929432590) (lf 837765192095219752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191861423) (lf 1117009263874179136) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 303139) (lf 878297594512916496) (lf 1044949469739221004) (lf 303139)) (node (lf 31339772715033) (lf 7822338300747308433424) (lf 1044942872669356092) (lf 31339772715033)) (node (lf 729111) (lf 783720901484331052) (lf 729111) (lf 729111)) (node (lf 68727329169461) (lf 116007604027400) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 1204357) (lf 16712130743) (lf 116009886548010) (lf 1204357)) (node (lf 125355399856260) (lf 79173159247888) (lf 792711603769704462) (lf 125355399856260)) (node (lf 1531963) (lf 711652306692849688) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1080958476085624876) (lf 8120901717) (lf 8120901717))) (node (node (lf 900803498022609030) (lf 8389599345) (lf 720654014831771656) (lf 900803498022609030)) (node (lf 59927477723179) (lf 102265520603188) (lf 1062942981286101034) (lf 59927477723179)) (node (lf 140200551833759) (lf 1143997876692058136) (lf 140200551833759) (lf 140200551833759)) (node (lf 8929278100447367282850) (lf 918834384642424884) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114910844559503) (lf 3178801) (lf 828737102253850632) (lf 114910844559503)) (node (lf 8781442908838841073806) (lf 1117009268907638868) (lf 9002866882067200196644) (lf 8781442908838841073806)) (node (lf 114912455598217) (lf 9371783745845017919518) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 1144014369366966326) (lf 15906726059) (lf 15906726059))) (node (node (lf 6789122479188201341064) (lf 3440987) (lf 828753594659684364) (lf 6789122479188201341064)) (node (lf 64325524332597) (lf 9371720687753653223440) (lf 8707746005082144538672) (lf 64325524332597)) (node (lf 62127843434513) (lf 102258876825640) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913457) (lf 1080973870054113352) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 4630585349) (lf 136905775456441) (lf 950373881993625642) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1080953530968047640) (lf 7674701296663068655630) (lf 8486322024707295297670)) (node (lf 1126004372998078634) (lf 83567179005976) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 680011) (lf 8855392013067104190508) (lf 680011) (lf 680011))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 7010429355525432049672) (lf 9887797105876965343236)) (node (lf 96768634470564) (lf 1144021519950659638) (lf 134151156957244) (lf 96768634470564)) (node (lf 4362543153) (lf 1080947481775046680) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 116553870213172) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013756563) (lf 3277113) (lf 8707718961494147710984) (lf 12013756563)) (node (lf 35737416572945) (lf 684626310882066448) (lf 8707691956389057855526) (lf 35737416572945)) (node (lf 13758980235) (lf 9150503881753393463326) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623227781164) (lf 927843786141843514) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1310874) (lf 3162479) (lf 1044931877552914444) (lf 1310874)) (node (lf 93696104730989123407757334) (lf 1143993478645448720) (lf 8781695112063214223410) (lf 93696104730989123407757334)) (node (lf 114912724066449) (lf 954873077803057192) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107185) (lf 1117004866096398412) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2617319431) (lf 17114816699) (lf 116011630624828) (lf 2617319431)) (node (lf 57727112224777) (lf 927848736225869854) (lf 738671706776043540) (lf 57727112224777)) (node (lf 95509714830349899919687724) (lf 783709902341521432) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1040479) (lf 95665833541678) (lf 1040479) (lf 1040479))) (node (node (lf 81604190059559036492267526) (lf 3227925) (lf 8560027915313891016712) (lf 81604190059559036492267526)) (node (lf 61026184060943) (lf 113260637044800) (lf 8707628904894762926116) (lf 61026184060943)) (node (lf 125908377215173) (lf 6420241643651337650206) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 113258019799092) (lf 16040911015) (lf 16040911015))) (node (node (lf 3691192343) (lf 3178821) (lf 792711602964119564) (lf 3691192343)) (node (lf 131953275011216) (lf 6346391609265000529936) (lf 8560118005998136262698) (lf 131953275011216)) (node (lf 130306155323595) (lf 94561490010152) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856700463) (lf 927853678659469376) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 855771900802187406) (lf 3391869) (lf 114354578489356) (lf 855771900802187406)) (node (lf 9076653869361651925158) (lf 927820693310537744) (lf 8707746009480191049784) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 1144050653250650152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 1117024657305698416) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 40133315338245) (lf 8523735103) (lf 1071984268823871592) (lf 40133315338245)) (node (lf 102816082649227) (lf 139651063988264) (lf 855765297222090772) (lf 102816082649227)) (node (lf 69823216705591) (lf 9150404799263056248856) (lf 69823216705591) (lf 69823216705591)) (node (lf 106994141370981130044981282) (lf 95665833639982) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44531361898509) (lf 3227941) (lf 7231889363602151653384) (lf 44531361898509)) (node (lf 131403519221927) (lf 109964250021960) (lf 7231952429390097743908) (lf 131403519221927)) (node (lf 8486430125394151096454) (lf 86865713987614) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 927841584031465526) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10330573028832560988180) (lf 3440975) (lf 101165807632396) (lf 10330573028832560988180)) (node (lf 1089973376620322978) (lf 900799095143464976) (lf 7231952435987167510576) (lf 1089973376620322978)) (node (lf 131405666967751) (lf 1080959575597105192) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452463) (lf 131949717749824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1351843) (lf 89619861864464) (lf 1099005860212703244) (lf 1351843)) (node (lf 66524816023605) (lf 9371864802941729341456) (lf 1062963868517138492) (lf 66524816023605)) (node (lf 581655) (lf 918828887084269612) (lf 581655) (lf 581655)) (node (lf 112434676557187076642734132) (lf 1098994316682887176) (lf 112434676557187076642734132) (lf 112434676557187076642734132))))) (node (node (node (node (lf 1204359) (lf 17114783927) (lf 1062965521542905892) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 878288798956634136) (lf 8560090969007209201678) (lf 88858040197222780681601030)) (node (lf 33539064487979) (lf 711652308303462424) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 8855337969871575646252) (lf 8120901657) (lf 8120901657))) (node (node (lf 1812045835) (lf 3162371) (lf 6493893499862860808200) (lf 1812045835)) (node (lf 59926672416805) (lf 131952334995508) (lf 828760198708920370) (lf 59926672416805)) (node (lf 1144019321196298398) (lf 9371846792941266337816) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7047258181) (lf 100063880069172) (lf 7047258181) (lf 7047258181))) (node (node (lf 114910844690577) (lf 3326257) (lf 8560117987306438590472) (lf 114910844690577)) (node (lf 1450033) (lf 1117024662070427760) (lf 8781695104366632828964) (lf 1450033)) (node (lf 119311039013001) (lf 954849988058808350) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846250155) (lf 954865381221597242) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269787) (lf 3162467) (lf 792726996127137804) (lf 1269787)) (node (lf 33538661720085) (lf 7379481334988652527632) (lf 8781695110963702595632) (lf 33538661720085)) (node (lf 62127843385361) (lf 1080966172666970152) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194665) (lf 1144024264971616328) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 2483200005) (lf 1121531563521933528) (lf 1098994318964588586) (lf 2483200005)) (node (lf 57727112241189) (lf 107212585271320) (lf 8560226076996030562318) (lf 57727112241189)) (node (lf 9224227823600260169882) (lf 83571205537816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608356753915930) (lf 1080958476891324460) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9887797121270329483268) (lf 3326217) (lf 87970057519112) (lf 9887797121270329483268)) (node (lf 129753983303844) (lf 918841538850160698) (lf 6789149506826970382372) (lf 129753983303844)) (node (lf 1630403) (lf 1143997876692549656) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 139646432968756) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801155093) (lf 3178813) (lf 8707745983091911983112) (lf 46732801155093)) (node (lf 91880723694654925561987088) (lf 6715299469142098378768) (lf 1062940778772791334) (lf 91880723694654925561987088)) (node (lf 1679437) (lf 927828392979054622) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 1080966173472718906) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10551960965571011592206) (lf 3342703) (lf 97860561813516) (lf 10551960965571011592206)) (node (lf 135802102669491) (lf 8855256889685120040976) (lf 936849882932019256) (lf 135802102669491)) (node (lf 14027399313) (lf 1144024264971190312) (lf 14027399313) (lf 14027399313)) (node (lf 132507057856721) (lf 9150666037728258162766) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 11208302727) (lf 8389615725) (lf 130856044576828) (lf 11208302727)) (node (lf 57728185999369) (lf 1116999920575774750) (lf 6567833605142233874452) (lf 57728185999369)) (node (lf 35738356244535) (lf 9150368770466037219352) (lf 35738356244535) (lf 35738356244535)) (node (lf 14497218720) (lf 8855256906177794457646) (lf 14497218720) (lf 14497218720))) (node (node (lf 113811198697611) (lf 3408153) (lf 6272640657369000624136) (lf 113811198697611)) (node (lf 34637770743823) (lf 131954482479168) (lf 7674638258362913259556) (lf 34637770743823)) (node (lf 8412670172896167502018) (lf 8855211861385427648542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 1117024657037197364) (lf 1908841) (lf 1908841))) (node (node (lf 10268893319) (lf 3342661) (lf 936826793187459084) (lf 10268893319)) (node (lf 32439150206995) (lf 711647910256951312) (lf 1044928579018129450) (lf 32439150206995)) (node (lf 129756332400842) (lf 918828887084204072) (lf 129756332400842) (lf 129756332400842)) (node (lf 140203907735787) (lf 112158508154944) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805829777) (lf 3383707) (lf 134148203708428) (lf 10805829777)) (node (lf 9076653868811560468630) (lf 79173159223312) (lf 9002947957855609290808) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 6862972516317008347180) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 950352988990685192) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 40134926016521) (lf 140204310388927) (lf 87970057125896) (lf 40134926016521)) (node (lf 8633859947400709554314) (lf 1080971124496269356) (lf 1098959680723976212) (lf 8633859947400709554314)) (node (lf 34638307647519) (lf 7600896311467144855576) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876163) (lf 9371846805035894243374) (lf 1876163) (lf 1876163))) (node (node (lf 26939175837705) (lf 3162407) (lf 792708305234821128) (lf 26939175837705)) (node (lf 105015105904807) (lf 954875284275494988) (lf 8781478931584518651940) (lf 105015105904807)) (node (lf 44535120437257) (lf 86869740519454) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 1144014369366474806) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 101715094462613) (lf 3244369) (lf 747687700647411724) (lf 101715094462613)) (node (lf 33538930286643) (lf 1116971880478474256) (lf 8781478938181588418608) (lf 33538930286643)) (node (lf 131405532684431) (lf 4295393320) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017710) (lf 139646433460288) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1351717) (lf 918813493921603600) (lf 828750301896310798) (lf 1351717)) (node (lf 35737953443865) (lf 927820696397660176) (lf 1099005860212703292) (lf 35737953443865)) (node (lf 1777863) (lf 819749698503360556) (lf 1777863) (lf 1777863)) (node (lf 136355885498596) (lf 116010288283660) (lf 136355885498596) (lf 136355885498596)))))))
set_option maxRecDepth 524288 in
private def p37155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188c2f354a584d2527ea4f890aa9472314a50c9cb12b529ee848803d056a450c2a686a5097644a415790f9293a028438681f3050a07dc10b867d0d7e451c4368735135a26bc45088a91216256c13484d1082e107c2ea911114f642e2a4fc8a129095276050870d03e60a140fb80170062013c025913b217212ec352854d017a230446288a11152242c4ad826909a2105c20f85d52222451ca4cc7df06f5267e0fb94952276525c109804b217242440188017002a12ec0fb867b0cfa1a6435a86bb0d7e45048a191470a9a1754268895712b6228445488ff133e2314a4c90f92937028414c80bca93309fc16182f105de0bac8a290a921d21c24362805903e219dc11387d707560de4888549783ee0842a4ac1f7009e1b0410a5493935e52464e588f6a91f0194119547b8d4e00fc10754638e4202bc1404a7b82660dea53cd46321d21b7c18f82451bee1b1c1618a7914f6005c01890911166523c87c830928f5523e0509485114223fc485822104c60eac1ad841706ea4442a42c8c1017951ee8a287970f9e389aa31d0e914f60c7c6f29455059e0b44a30d0a9228a02a438e827e971b1cc448589d3135922ce848831f2152049407a8b8c8e9f188432f474b8e9619ec3a740ed8cba18a431580ed28c65214076865d0c5618a40f581e103d2518432e86210c5618a42ff87ad0f3e44148a188b328f6523c44a889b1fba215c43e8f431a9e118c899548f8c8e2b8c5ee8d232922523c17e83530aba1d0c32581b9009a1392a48cf6f15c63d74262913b0d72137aa44c1f300b20b6c11148b38f5a441432e862b0c02522444a889b1fba220c22e82fb16523a3c6088cbb1a9e032c0aa88b2a9131eb4882865d0c56348c649815529123df44468f7aa91f42a4a2580cd1ecd522632e862b1a462f7457086011106117417d8e75019622ce85488b301d55216076865d0c5618a444e88970e0645043728f52a8c745143c994618e064502a2cc6830e8926e646788b793be239a211c897112222747bf40ed8cba18ac31485ff03d607840f480ed084603042c388b7137251647bc8d2117b61dec0658e72a8b32264a2c877b1fb551666068e8b0196352a4dccd4918163f64065877b1d1122de439948f2919108e32e86210c56184c0f081e91fea108c4dc948f19223db40aa9459038a239c45b88dd02ea04fc75c545988ba52424dccd2111263522211c1e10cba18aca4481e903c207ac32e86290c5603b430085ff08462b747bc8bdb1922516c0aa877b1ce622cc22e84791106215c79048b38ef61dc4854865d1fea44cc0e2887d28b2239ca3181ab116e518414188cf00ca515418f810a884742a40f481e103d61974314862b01da18042ff8ff5116644cc4dc945b06221dc443e945928c6067c0d594610386126c89494770042239c25a83b9050622dc88890f9119e107c0858bca81db1804a4290a9291203ac07691332922108c459c4a92251108e89990a91fea3de47a78c911eca221c441815509d21d4418488570ade43e47908979084622cc47681bea92344cc4398471291b3dd4a3a8f7681db184ca4290a901d652247fa8ff108ba03b41889145137221d4a47948d1e9d523e449888f1fad52366488f6502aa13a40e2948b8bf623ac4e6898c93733de465c942b1fb103b6075830b21d207c417c9105060a43e41618873291621f48a284950d921c3c3ad89b913762294454890d120603b4073805304460904209911c81db026c133828b212103ae075801d01d9522e300948b1101522669094891a91522ea31831101d55216a4194851a42522644c8d4aa90b52145ed948791323032a42c0cd1eca22647e054839a92302c0668fbea8ff1f7c401547ba8f651fca40cf4f112e3d4aa3fc89d28fb22647cb547b9ea23e5444d8f9aa8f34354894839f217151de89484b3223951d644b888b11323de2a39c1fd034e06ac1bd5471976630143f78c10a8df2ecc636807d1d8951b602b86c7044551ae7a88c9b07ea3b12a34c5fd0352519e057864ca8cb20bc4149124a8c717f405380ab0c99518607280ef28bf07ac2d88662a8bb02a438b8282a8b7196c44086470b0151662bd857d10fa19742fe864c939f273ca2bc9c112cd51568749105058a43e2382c6290b7e197a381c7050cf21c0aa29c33d064a3172a28c5cb0c421842a27c2450472435aa26c62b0cc1512e2d285330b05074e0d281d2a8930c0ca2254478a32143c30854458e3a1e02821d0430c21510e38c877ca88310f4a1fc85b10b21a5a296c6c70449149e29685ff0a4d308e25e85e10d7a139a38dc2c30196308a38cc71b0e321932611cc19019e308aa1ec1a7035200baa1dc9d91305154e2988552a87318a42d4865ca86f13ac2c3543589d616a42c1543390ae2212a18c5b30cb950be40f885711120c2421d542da1c243f412491068f0b1c7414147838f0a1a0c3c1542b8cb2187c0aa8403038a50a60bd897d91ce277c46e419d84f609fc0d5871f0e4219320cbc19d0c06065a21bc95913aa25f221ac4370c9610d2a13c70d0e5d50961878236a84706bc0ea542186b60ed2a0fc7950f1e4feaa0ec1a503a93a76a0e8e9d1df60f9c75d541d992631dc1f18c6c9d3b0fd41f58e9ca83745148a18791220950660f982e108360992a0bc13306f150560f7820aa827504c01d8035211d504e8c5803321a5) (ReplayFast.packedGroup 6 0x228c0084baf8fbe451a4e4c6bb0e8d235e46b9146933f450c46bc86d08b11fd60f882c30442088c1d9805922660c1485447d58d920c1c8a2466d858607c41d88221043e1b2402c9145061242a22a5c6c50f2e1bb22a0c71f0c99084e25d86a90baa1342108c5590c9904aea679129175e451c109866d002e00c4848804f2276012c85c8865025504b64e9892082571754354911d0422267c88281f71fea3fc4095845b08b2129c20b9133025a2724097911107720dd2096c1f70fa61f5c88883b906f104ae2ea86a90976250445488d712b627140a18145099e13443fa812b025a18742a585410faa18fc4cc88e582f622d645a88e493931fd40a188af1391328e0fb86bb042d24fe3fa853f29e119b64cf81f7042e1ad435d91410fa219b2450c30d22651fdea6e84148cdb2ebc8a39129228621b44cf91050f4608447704213a2522ebc8a3899f220a12c48488ca30fee19a433686a92276525415990f904260284133890b114224fc89491470422219422d47f7a2522ebc8a388650fed53c62e985d509ce44eaa77c0670c211fde65186bb03ee1fdc10b54ed897a139a3fbc99f220a44a42588baf228e0844027804b227642e42ea845b128222a44e2882b0fed539e0358610994729e44cf9105225212c45d791472286328c848821103ee44eca7390b90096085aa75c6cb0dfd53a64de89c6a9cf153401e84bb10da1a8c2ea845b09a252844a04d839152250422d4ca3a28608444cf91050d6a45043d1825b0fa236125c6c70d03e602842a68b8c975f44a465194250566360c5d794e704da42448a1821114f244ec2b1854d1d4d2ebe651942521220acc8a186bf0422267c88281f7082e53a453c82172276158c00b854d2932444420c9133060a42a409280f5175d53a66c18ca3284a0acca73d0912286084453c913b0ac6153472754e59186538e4ea8918a98b4514854948581521e126c1cca3284a1afc15981f71b06085aa3fc6d12281360e84891430422267c882804f2276158c2a68d8306423acaa12c6bf297d2e365c68266994743e435f81f72252328c20b841f2222526400b8216842743e44cf910528aa0b2410980652151328e848912921f207cc35f8211133e44140fb82170026084c25a94c4842743e44cf910503ee0b0ca2a82cb04661b5c8a2421183ee5214a12841704220a141098217002e51fc8a38ca329320acc88890f9293f107c894547f83ee084c10b804b21720e8c8944d75a93e099a109c211050a5214a1281f70d761afc6ba914721f244a420f83972222538c88e4211933e44140fb82130d76450ca3f8210a9c7105c20d913307720ddc1ba87df0266451c1d190b8a99704cca4c48b1916226d2a52c9d311fd52160f990f903ee533c6ba86bb0566084a6bacca3042235d48a35425933e44140fb9425050a084c35d914328ff0a94848542594f244ec4cf910503ee509435d8213042e0acc00b801b0062012c894909121f242e405083a3072a0e248a3911d22221f7c1bc83ab29a60eeca6590e91216243445088a5120252143ff824510724502a12ca79227607dc8a18ca3228e51fc1088d7521f2509410b8031212202842a694a4a95f52d413454259946451c1088d7521f2450c351899f220a07dc33e86b522821e8c894838b074621b488890b9284e505c4d694d31142242ca654a7983ee013ca5748b38d4612ec01e854d09a21fbc39a42119946451c8a1899f220a07dca4a8213042244ec33c86b50026012c8a090910ac642e43d1854d1c4e22cc1c8839d14f21f2c888911d07765092a3fcca3228e450c4cf910503ee1c1c384870d228a43e46ba9495042244ec00a827f2122158c184854d116535d68a1899f220a07dc8949091072e0e2c1d1911d222242e40258133042e19f435a86c1282e0dec8a0913b0ac60eec1dc826d0a9a43a46ba91329947450c4cf910503ee1afc1098217002e006c018804f0096424489d856321721534a3f8ca30e0e1c24386914521f244a41ca8389223a44443ef949906f21a5c215826d07761b2c89990e9228235d612282cd1ae951fea7191429947450c352854d09761afc4cf81f70e6226bc454895b09a2174c09f9129072a0e2488e91110fbe51fc1bc883908161f4465154e38f4e4412a70c22300b242a2a6fc8a91205269633b88b1134953760c490c2a9b712fc033857f0daa13daa6cc70d04c9535e3a294d58e261c5432654cb933e532c88254d3a1f24414a2a82c7079644caa68c8ff13a6245a116c697005e08b4a684a8da122450c25e913b0ac6153454654d18d2e00bc410816b07b9533e848899f220a0a8489454cd896a0d02a65d09101420a2c131548584421b0c36494850d2e45142a687112285532648094b193aa243210ac1f705d6532410a86790cf652c2a64c013002a08cc341827ea8c30b64a3090f8843307dc00a8218a98f06ac21c546185860b9c1729460a98b028414a845504c6530ea5a893ea98307dc10c54bf83ee084aa5ed4b5118152ee25e804f0d82138aa5cc4bd009e1b0427248af915e236aa5bc1f70d6a084aa5ac9d3121529ee38b8748933f29ec4cf54b39202275449154b18466007413f549d8c060f7253dc1f7056a0abc8a19129212243e4a4e8a7b227652be3608216a95b007c27781510c6214aaa55d43d037152a639a80bd1366231e4cd88c6a94f)) (q (ReplayFast.packedGroup 6 0x1e6c4525537877607f4a9b953b045d54f60fe812b21aa07bc14382cb0e1e099448789cb11ee082c01f9417217154ee1dd953983fa007c1bc5537877607f43428230aa5b04ac86a81ef05920a1c0528263121e272c47b952c893b21cc24e553583fa1a0c3458237003e0df2287c8a9077607f4a9b850f2a6954de45483bb03fa1a141bb48a1814a2282a9ac8a9077607f411a5533a28a44cca0cc70f2831229645284a72a6323d4a718340914304ac86a829b03de099c6be870f083622848a2551f83fa0b0ca8f952f803a009411b868506f9547e16181fd2a5e08dc00f806506fa42a434582c92a3d54be16186830dae0a0c8a282cb21f122a688281fd21d222a416182cf28aa0b4416690a9228a44cc054871d08560a0a454d1051152274c479952d914a44a2a8cc12b21aa1aac8a387df0256435434c86a12a324502452c12b21aa07bc14d88b3228e22948a186a72a52082a452c1fd0fbe229409590d503de3fcc35b952b040e082ca3c86ad0d42505c89d9141077e12f402685e1288e1392a95c12b21aa54a601d9090916707bc35583a1041122a68749105115222caa92c7090e5d22a64a2890b11fe07f409590d503de0eac45483b9043e1b0c333866f0d9244cc000800900b2451485494cf0416099c47a90f913aa1c7418480a912320a0c20b9129094e0d04243878910e61dfaa67c12b2a4e4352459d0e9220a07f409590d511660dd41bc87df228e549c09590d50d56105c0f7893f21f210ac8999129094e0e8410488f713962504a67493f921623fc13282630cde002411148b3921644140fe812b21aa07bc0128017005a04a409b8133217200fc459952506ee19f434587d30fc61f7c8a386ab074a083447b88f9139626f44d788d9138e54a4894812b21aa0e94355952b228621b449f8734aa5704ac86a83a5007e3fcc0a185d30baa44ec10884e6aa5304ac86a8285050e0a0487c552582564354a929527853644a2a92c4170256435485c803f03de099487c842b226644a4a3c84a72a2a081a459c12b21aa04cc85c803f121623fc874910503de19a433782210446002402c90a91166105c6be90f9085644cc89494790536129c106951591ee272c4a084549afb07bc1438262916719a4383812b21aa04cc85c803f004a44140fe81ef06ee19f43ef9147074a083447a88f713aa272c48c88c51166450c6b68d7d2a2a43e43879145062244cc22f8d7e91671c1c38688b32a3f0a0c87c55158256435401f8305050244cc14290912252129c05e83410a7e542e3c4874491671c3438490f906124512454c12b21aa07bc1d583bb21d208e4110417f814204ac86a913303de05fc1318519883644a2287c01f06e905fe479812b21aa00ec89981ef1fe6243c45489252a1643a40bf820f040e19ac34c86a70d561a8435682390476450c8a391412276441488e88390f821c0c37e91290a1e146434286890d9a106c30888a522220ecc1b248a5877a04d41bc417f921e22a4492950b21d224344528901135a255c479812b21aa00ec8998ff32a2a450c38686a7282a08ec11f911d2282547c8a3838f074a22cc88890b9227612f4359804d031a20dc43187350a7e138ca2383bd02fe10320c6c6b3081e10541de83bf031a5486a2386110d9e1c02a8fd0e902564354479803b0d4e505411f91410476447441c86b1081e10540b0952122220f7c1c68821103642e4a8f88030bc244eaa90c6b12a41545609590d503de54348a386b72a2a505433386a1044245041d983b122224474a90c7df2a3320e43ff55158d6e04ac86a8ff3047208ec11f9105223a45043e08839225251e437e8703070e1a1434486cf0d9a4444a0b8803077a544e3118610aa1b04aca8c90d4aa17255c479812b21aa00ec8998ff303f2542c8a086d12a1a4444a889515282a544c89d951f228654848a3839b074a447485c83bb046a505c034806b0fc2184441e840eaa431abc89d812b21aa1f7ca9087c1220a1ffc126952390724472a90c6af09761bfc27c84cf0ba62012a8fc4bb0256435401d89ad12ae1c345c6854d11661e24266914709f2547635886feaa2704ac86a95132a37451ca8cc3a12251545e3d986feaa271acc095951321a9545609590d50d321aac35691472276544e3ef87ff100a20e42f0911d073242e2a88c6d103f204ac86a81ef1fe6083c34c86a70d561ab48a1914722761f7c25e86970e721bf437f8833288e0f440348234aa1b542c8a086d103f223cc09590d5007607bc210950d041e19ac34c86a70d561ab41b283692286451c89d83ab075a04bc11a911d2172004c41c8c230e821bf2a86d50b22821b444ab812b21aa0e041c6838f223a42e48a388390d621c0427c950d2276543e2f08806aa1b04ac86a803b09761ab426785d3100d542e479812b21aa00ec0f786a1282a083c12a8849223954260358234aa0f1b6c3085505809a308a424c1f9025643548949479070e0e84888914707761f7ca0b48419082180442455038e221d1aa80c7ad0dd953fe0f988ff1216088ca7ec00904cd230e4ea88c2a9f721b472b54f98f4e450aa7bc3411122101aa7ac86d0e6953ce8a28311215153c648794df291153763879144913f227c00854cf90ca115a7fac7170e8d2a768489143097a44ec2b1854d15393fc60f883af06c91f56161866d00b244cc3ea82229147) (q (ReplayFast.packedGroup 6 0x139c89d85630a9a37947088df705e2113c8a287090e69139ea30812b21aa424401d912922860aa41d584bd009a139ca94815104ee02a40c48123069d139e894812b21aa450c15485e1228e0e84aaa42e5825643540fe837106e60ef41dc836d077643a48a1895b11e6274c47f9091007607bc1d591290552242c899953d21f223ec4cd895d0d4e0efc7f98273151a0b9485484e70ba62ebc89d84bd009a1774a77802e89cf04ac86a81ef06e60eac89482a912b623cc4e9890b077643a41dc913311fe54f487c837104da09cc0fe850f06da424447b89cb118a26bc4db95190a7e153489d84bd009a139c270802f0d6652b2a8cc12b21aa00ec0f780bd017e00240789557044a08fc1aa95192281555e09590d50d4e19bc39894fb8f120d52546c12b21aa07bc1b983ab2252450c154895b11e6274c48583bb21d20ee489988ff2a7a43e41b8826d04e607f41de836d212200ec47d899b12ba23dc4e588c5135e1a9c1df8a8d29f654a489d85630a9a39bc72780bd089e002439a954f8cde089aa94c12b21aa07bc026802f00a6553c11386b30d8e4502a7dc12b21aa00ec8a186a72252174c5d7913b0bc2451c1d094fa92b704ac86a952912b6272c4dd91290256435415486a706e60eec87483b922660dc41b7850f03de3fcc1079521074245048a388390d620634a8c954b90061bf438185df290b1b3c292495ba25204ac86a82a90d4e0dcc1b8836f03de3fcc4ad90910076083ca9083a12282451c41c86b1031a200c89d85d3175f12ec2a684d091531ac4a42437382564354454914306e60aa48944373a25204ac86a9091007622a48a18373295e451c3558371082e07bc5d7886d2a9555564368dfa938b52d447948a986e227140d588a8a95f07f43ef8378938b0dcc4dac1fd0fc60de2454c3730a1e07f409590d51fe622a429f8211227642443568043136a52bc4e2555393362572a57c12b21aa0a9c89449c5825643540f780bd118a272c47b820f175e44a24dac09b0142027487c90a905621c5c46bc2ef04fd22a61b98371082e143c09590d503de235c14282b1225243e4848803b014252bc45482690e0e26d48a0952111ee272c4a089c508b22ebe0fe812b21aa0e845d78378938b1d1435b8865228d26d63578744915304ac86a803b121e24544e5894b11ee27144da95212282430c287912906e607f40958379081a1f7c0c4914728f222a2a57c2b121f24244050812b21aa00ec14281ef0f821edc8a091452a421c3ca5788f2aaa35294479554da28a44cc09590d50f824504a19823f095221dc6d855218256435435081ef2a41552e10788f71396250422c5521841e082c424951a91af0dcc0fe837908af19f4345874c86e7551c095813321720dc41b9812928f2115c8a188d7228e1adc46dc12b21aa00fc0f787ff100a20e42e9914102861a8446d820f133623ea46bc12b21aa00fc0f786ab2a95115e099812b28f244a485c8371082e43540f7947b11ee272c4a088d7026604aca3c90d503de42e4a3d88f7139625044d791290252115ca90816f0821548609590d503de51ec47c89bd11b200fc0a04457825643543538371082e20e48a0879f10d2115ca1384a921f210ac899551b847e43a2a86d4b504cd521641c950c938f062420a452d8d621ffa1b8d54703fa04ac86a81ef2a9a0eac1dc83bb226643a41b8852d138e450435086c7047e082c47989d311fe0894110805905860b6417390a921f252148a249c7aa9a0efc1de81fd1fe6271c8a387df293220e435881332a1b200c20a86272a4217924e3d50d06e114b60fe812b21aa00fc85c81332932546a1b8d54d077643a41dc91330756551c28781fd025643540f7837106f652648a386ab0a5a54a4107452d8d1604ac86a81ef11e6274c47f89c722821b1c11f852d0442016416182d9215243e40548282938f23e44de89c711ee272c4d788a9225154663c487bb0f8245148a186c90e120b9ca70c8770eb50dc6aa683bb21d20ee489983bf077a0eacaa3850f025643540f78017005a04a40998371217200fcaa8914729c220142e9814311b226f447c9519041d538609590d503de19ec34c86b1041e450447986c7047e274c47f94e0aaa304ac86a803f03de1aac10788f311ee23e44e989cb137a23fc46288d90286174c2ea913b2a9e19ec35991410d8e08fca70d4e104420b6487c554f825643540f78ff309ce139429f9447228208fc2968009017a4242aa6d54703fa04ac86a81ef06ee0dd43ef81290266451c85c86ab007e0e94aa5c20f11f226f446c814102de1032aa4c28f2251551e894954582564354aa1c2a721215506177914521521b24a9fc059044d54f616c841b04ca098c3378009044d54ee3868734a9c307f409590d503de5384141802501520df485483ab00b20892a70c12b21aa07bc16182ef29c154963c59524aa5b028405e48a98fa61a1433e812b21aa1aac45486fd104a21943f848a98256435435587890f761f048a2914310da5492452c4bb0baa133a287d10502564354287823921d20eec0fe825122821b4411a806900d6007c7f983790cfa1f84308883d082218c4380450fa20a07f445483bb0a1e105c45290f92a5a08d409590d50d0a1b5c368914522821a84a9e552d882e0194a9690a8914b44144549537058604ac86a830305fe451489991290536) (ReplayFast.packedGroup 6 0xb1c54688f513aa24641a0851928ef1e6c8a2451980a2447409590d501da441412682d321f20b1c2558287127e267c54688f513aa24641a094f90dae03b488282d321f20b1c028911d095604ac86a8287049a24fc4cf8a8d11ea275448c83410f1223cc4e989450e221dfc4398519090d0b4e028911d01da4414255893f133e04ac86a824d05a651dc854909128f30a7407a8a8d12860cfaa3bc93f133e014488e812b21aa03b4882824d03fa02a4a2e827b0f0a0a14a0d95311519250ea7188f485a724fc076910503fa0b5416994c4927f014488e812b21aa03b48828417127e44cc255912907260a6ca8a894284230ec43648210951b014488e812b21aa03b4882824d06d9250e028911d025643540769105049a0e4c1b6493f882e014488e812b21aa03b4882824d03de10ac87c9129050e0e4c1b688f313a6242c49f914505961c3c132493f80a2447409590d501da44141269129072643e4143836d11e6274c0f7894305860c3449f90e89287014488e812b21aa44a41c980ed220a43e4143824d06da23d44ea89a711e6274c4858a8d0cd219bc386914328ee0adc4a1547780a2447409590d501da441412687890f664504a30c82f0dd92a3607691050256435487c828703fa07bc1348265014a5154a698a8c9287014488e812b21aa03b4882824d0e0e19a4337870d22861d1c35b86af228e4504416950081db44a4aa2894300a251dc0768d5aa8b71e4c3765419815a19326fbc2fb29ba37da861c1fd2a5d37de09590d503de0b0c17c8267014a42a24a1c94300a2447409590d504760954874895d2281250eaa389429b070b0c17584e721f12a763178610928744cc0768051223a250c2568df49287014488e812b12864352546c6d72152019411b49c78f821abc36886fc933f014488e812b21aa0e641cd90b906ea451a4aec1fd07961b44179823086eb07f4a6543738e1e0dca1b8d14521520b6638782e3014a099a0bfc1fd06e903b614282d921f203b4874817f00ca0bd4894837100a2447409590d507260db447989d3121607f4119822f0dae0f2ca99450f85ea1b44a47437180a244740fe812b21aa0954a3f823282ff03b487482d921f242a40bf82df05c60dc4899417f85b243e405280ed21d20a14028911d025643540f791290726143c0bf836d11e6274c48582670e1e0dc68a286d706e10db609590d503de0db20bfc285025643540f7817e8a1f014488e812b21aa44a407690e905b243e414281ef04aa4504368837102ff44cc20d82631216274c0bf909081db0b6487c828500a2447409590d50476143c07690a91286256e02c82db03de256c11186670cde08244e2845a92b707bc47f890113a62754479890d041219a422d450f8256435411d828503de44cc1d89129072625744e988f306db54ac10340ed80a2447409590d5047603b416c90f912b645141428051223a04ac86a912928ee0e4c28791410f761b2c1b644079b0623da1b6c12b21aa014488e828522520e4c287914105b2424415f803b0d5e0db447a89d5126a101c41286fc92b7014488e812b21aa08ec14281ef0e1e0b7436483730442274c48088f313aa2434133800306da250e1c991289283018c30840ed87560be4861811303a2128c07580ed0cba1dac46dc5ff0c02516a46bc9bd128522a6365877e8a1f07bc350882f0412101c47a89d51269116e05282db04cd0dce16e86c929fd0dc60fe82f3079608c21b6c28500a2447409590d503de083c10386a104764504a8890e885b3424489482850562450c43482d885cb01ac11942d9825643540f786a70076014488e91290726083c47b89cb128251dc22d421183de08ec1738220831b04ac86a82eb05da43a4899823b0cd9048e05488d680a30dcc1dd90e9077244cc1b8836d06de0efc1de83ab0a1e07f40919547042243e409594792252105c86a81ef031a23cc47b89d3139623fc4a08051228e0b64a308ddb05e2550216cc2b1133d014685c812b21aa07bc7f988a9228208fc3638221044a5184029800b056209cc54e802f00a21af446d418d8256435485c803f28f207bc7f9818c842304ac86a90b9007e51e489481ef1fe60a3c4ae89d311e6063610795210d5645044549146824744a41b983bb21d20ee489983ab0a1e04ac86a81ef05ca048c14282b121f2424416c895d13a605fa091c2e522520dc409590d51fe6048c89d821121f20a3c7f9837105ca048c89d821121f20dcc1dd90e9077244cc89483ab025643540f7895d13a623cca95895b2a421aac0c642118d7210c4219871704221d324add129025643540f78ff3041e54841d0818da282451c41c818c82470b948948373077643a41dc913306e20dbc1d5850f025643540f784c30d5a010c09190f9051e256c47989d312bb23fc485953c92b744a409590d503de083ca9083a12282451c41c87c10d5e552a273c12b21aa0a3c0f7941904c6451405282fd2151048e0fe8373077643a41dc82e506e20eac28795472266518489481231bb637842278dee824704ac86a80430d5a44a40f782f105de4514aa690a90d92016411388ff13a623cc1079521074245048a383571072271c09142e5a2520dcc1dd90e9077244cc1b8836d077e0ef41d5850f03fa04ac86a81ef22861a9c154895b11e623dc4e989cb11fe242c4d788c52a7a424487c82e528c2)))) (q (q (ReplayFast.packedGroup 6 0x45048a286d710720b1e35886fc840b1acca238700831b001c89980510a324442007c00722660b0c0289111025643540f7818d228e0e3c35587d7001e108487c82ef05d60bc485490e9228a01641d986c9044e23fc48089d313aa23cc4918367000a551c107400f80a244440c691470fae04ac86a86ab071e001c89982c303de3fcc16390f9040a43a40fc82f705ea0b4c8a290a9014a09ac48789cb11ee24944d0836506d20eac1d68005001e4474107867705261b0c3629143046a45044e3806b00d220dc41e8610840b0b1c87c8051222206348a387d7025643541c7800722660b0c0f783b306ca249c4de890512220dac85482fd228a1c3c364820486d7029402c954f04d50b1e0289111031a451c3eb812b21aa0e3c0039133058607bc17782eb05e242a487491450766016436483652966089a0c6c12b21aa0dac16386990d4e1a848a191410f8206341588ff4831b0dac163800722660b0c02891110256435487c8421031a42a417a90e9093a0ecc48789cb04051276003913300a2444421082c309ce44a2101c66b0cce07bc48189250442080c1b2418d800e44cc028911121f2108424e9145025643541b582c70d4245043539143058607bc06080a5063a09ac4e3890f121a20e44e589d5223a240c4a38877031912761b582c70cce001c89982c300a2444409590d503de0bc417b82fd21f243a48548421076601640528227299209aa1b5c00722660b0c0289111025643540f787070cde0b4c87483b306d6451417882fd093a43e485491430842016405286b70f6e089c48089d5121a098c336c2850e8d0dae0289111000e44cc1b58519883244a21b5c2c3025643540f782d321d219bc0289111000e44cc1d9870f21f20bbc8548059044e24044ea89230ce603b41b242d385d60bdca6e90f8858f001c899805122220b1c1b583ab07660eb4874911d05ee451436282d322810dae361800722660b0c0289111025643540f7836b228a0bc417b82fd21f243a485484210d8e0164052914104d61ac43dd890f1396240c10f823b2a461bf21b5c671000e44cc1618051222204ac86a81ef0d921b14874914105d60bd487c90a908420294135890f139624941b58365025e0e0485c911d10721fda24ec00722660b0c0289111025643540f782f105ee0bf487c90e9215212741d98059121e537c11343719206272c4dd8370893b07bc210829329b1063600391330586014488883ad031a12b487c8421090d0dc643b878d0eb50c3643b87930eb50b1ea95812b21aa44a4aa18051222204ac86a8387000e44cc20c82c303de083c47989d311fe242c1328d8321f243a417783b32a7e42a2102c227001209aa003c12b21aa081487c9549000d0816163812b21aa0bb417f9105047243a2003c2c7025643540f780071396243c6fb9105047243a4186830b06e1001e16382c300a2444409590d503de23dc48189a1040a127417982f905f643a48549145047608fc02c870f0d9244748a082270756001c1699146800f07bc1c787d7000e083a24ec205124a23dc163812b21aa4414126823904a24474874914100a2444409590d503de14648a3838f0fae083c002849c8a330f041694205924a0b1c0289111025643540f7866b0406081485c812f093b527c1b442d39072103a102c12b21aa1aac8a386ad22760b1c1028669058607bc0268c230a7e42440508d74858f0144888812b21aa07bc16990e905e60bfc186830b220a43e48a290a9050e0b6448789cb11ee0b1a169c2d322510dce0f788f71206082c000821e85a70b4c87c8051222204ac86a8387051e0b4c87c812b21aa0db44ad88f32152274c18883732289001e003867685a70144888812b21aa0bb41839105228a1b243fa88ff13a623cca938051222204ac86a82c786da03b61c3912880a304ac86a81ef00a244740769105049a24fc4cf8519151a23cc4e988ff058e43a4169849d226619b487c83050faa42a2336c49d22660b4c16390e9127e267c28c8a8d11e6274c028911d025643540769105049a0dcc4ad94f2893b0b4c16182c721d224fc4cf8519151a23cc4e9890b11fe014488e812b21aa03b4882824d03de0ec43368221043e43e433794fc85a7014488e812b21aa03b4882824d058e0b4ca2a893f133e35b2169c8a121520b1c874893f133e146454688f313a626dc47f8051223a04ac86a80ed220a09340fe81ef05a602a4a2e913305061e14a0d8707228a0b4436482210eb60eac24e48a1858e43a4028911d01da44141679091096e2282163c93f133e146454688f313a6242c0fe812b21aa07bc1639133079651e4a9a90c328ee0a0c85490f905b2451436b8230a8f30b1c899893f133e146454688f313a6242c09590d503de0bfc186830b06e243e2163c93f133e146454688f513aa246447989d31216014488e812b21aa03b4882824d03fa07bc25582c70756547c19f909101ea42a4a3b830f0602451487c870f0142099aa3bc065045d146607694cf22090b1e028911d01da441425582c70586146487c830121524244450c93f133e014488e812b21aa03b4882824d28f1146616382c300a244740769105095624fc4cf812b21aa09341438a8d11e623d44e989d5121624641a08519061e42a445091288a3351dc88242c780a244740769105095624fc4cf812b21aa093416990f9050e) (ReplayFast.packedGroup 6 0x193249ac489087210ec1b789349ab31b4437f4d578b7219726aac07d02e923c64aa88f099834a9495b839b251124be47583b5139a24ba616c9cd11c1249e40a88110d2d139e6ad84e7124e35aa5b5c5fb11ba277c4c544e789ce356a546c85510a61a5a534c5cf10a61f924c1c857092222222f3c5cb0bcd12c695384b12539240e2e585e289cf260c40989030c5620fc534888109ce1ee4535c1eb0cc929a640989030c5620fc5348a6b10a6358c4c149d783d619824ddc97d02ed26860aa88fe89cf26ec6608b6b1026240c5348a6b09ce277c4b989830fae35544d0888110a635d24d0c81312061d443b58d610caa033c315883f0df235742ca84e90add1f5e24c80998eda221a04bc09700260262273c81316d626ec66089d7120629a4535894d0c5620fc42183e10fae1174441888710aa214c3658d690d2e1bd427347d78972260c4098a6914d61bd43eb8853110612444d08d6893af0c945468d550932221a4ddcb6b1026240c5348a6b13ae30b40aa89bb10ae214c6ac8d69088a118c47f88e713be25346ab833d1aca35d6315883f1ac71bd43eb49bb96d6275c6168d6902aa204c48188831102117454689bb11ce277c4a68d57088a3564247834f113621944348d652746357e31587b50cb9355e48184b907c2308e315884295371b2c357951693af275c6b44a8d867a0c946b2876d1aa926ee32c88ff038a26ec6ac49d78c6606f45b58813120629a4535889b107e359437a87d71aae214c22788810eda1dac3dd8d5501d6032c19292169377032c0668d551ac2123c3bd88889207240c4ad8c2c936f1b7c4c2c3e1108d260e2738d6892c71dcc3bb86969207356c4c28d6b14d229ac0b7862b1ad2240c6b187f90ff61974273862b10261d943eb85b90b86221c440884710aa10343a68495069e1f22481c903136e18646b486510b8e18ac3f385db130627644b1865d0b1616e42de85c30b5e357c6ae8b6b1ac21314274807d0a0d26de6b484e71ab526862228d58933f0d6c9d547658ebe1d9434b4985924e356a4adc1e9289925261fa8948906f18642e3883692a726744a949498b8e18640aa813f02ee237446f89df13b2239c4c181c10c6a176a4a3c62f0df2211a4a2c71704fd250e0a581b4927f05ec1ca8174926b09e434b448b891605a4a114927911e35a2491c40d108d081624682049243068c427865902b20d6c23a84251276276447481c0921b13ac295490b93b2275a481c13f1aad23fe32c84630346070247bc50b1143260c424c9d912c520f64e68984906f176c0bb87f79306276446f47f58d9622023ebc8130de21a5c42a875f11011f56066810a8db32674477451991ce277c4a644e79136359224ec15d2845121e3128842835b06b40ea420b8086082a1d6c6230bc90dce26985e486db100c30f817a86cb14eca1a4345810a23fc4e988b885cb1b6c36c861085a71c743bf420590ae080e40f8882831b1a7441486ec81db07e436d9508801f07e400783c90c221b6c172400f83f208c420788152a0d001e345868f026e0dea002c12b21aa003c8829527031a003c88282c300a2444409590d503de0014076834521d2080c8a0825106da23cc4e9890b1242001c1b4800d1afa0812003c0ed001e441409590d504064504128836d11ea275448c88f313a6242c1a290e9031a001c89982c303de19cc13290f9060645143cb8341094e44a2102d0f9060242a407a9090840703b40c6800f220a001c89982c300a2444409590d5040644741d6824d09560db447988f513a627544a28935123253dc243420385a6451c076834521d21b440fc8005031a003c8828007226601447f98203106e12bc7518df5153635fc19d8ebd1d72218c37a9143287e1ce43f286968407014488882d3228e1f5c09590d50d5603b41a290e9031a103c3688051222204ac86a81ef1fe60eac1e383c906ca0814493913b137a010c10142d381da0d1487486d1031a003c88282c300a2444409590d503de3fcc41c86b10dfa103c1d583c70792081489d86ad0086083c16988f3001a04bc4e990b912160dcc6be87cd060643e2076c051222204ac07690d486e71adca95818d001e44140039133058604ac86a86d110721bf4380849d100e1ecc27c913b0ba612bc8a284bb0d5a21dc267848712be252c4a44005801e44140039133095e00121a2c00f220a04ac86a823900a2444400391330766063416181ef06da23cc4e988ff1242087c0058362867f04b447942d38da20144888812b21aa07bc7f983ab078e0f241b18205124e44ec4de86ad040723e41074005831a003c882800722660b0c0289111025643540f780052152080c874830f0602451487c870f04ca24344ea89190f360d12101c3b304720cfc48d89cb04060dca002c00f220a001c89982c300a2444409590d503de001487483b30472016419f94d1043d001616980052239127635e950e86d71abc37e42d3801e44141618051222204ac86a8381049a0cfc4a1836c800b21240c6800f220a001c89982c300a2444409590d503de0dac8a2830321f202946be890f121a272c4ea88f7124a246416991470d561f5c107800506d10dae0f7879b10ee0d1448d89171396274c47b8925136e0dac107800506d219cc338875a86d7199c334875a85a7003c88282c30256435419f8345047209443c4879b21d2)) (q (ReplayFast.packedGroup 6 0x1602403c7570add2006403867d100152663158664a91f14c42b5547b8c7615aaa36c6a1282919de4568676a8c71acc271545d8fee05d2a27c6210cb915a62988568a893182c4235431809a138aa17c7f70bb1505e2ab864ca22318ac32e50d58d66137a70ec4eb0a45386e04a8e19808a01242f24baf82d62e36030861093bf136c48149d982ca00ba4eac5510ad2529c4b549d38caa54fa4e6c59529fd272e0f8953c833b07ec0ce49498cb22522186c6c50619270614c8b8c937f1224a1749bd8746549a195c32b293d082e356820a93571a6ca92445b83e2116a4d1c6a5175d266e121944e9333092ca36499783e653624aac1ef28f5070e32c81c2843f07c410f436783ea0d9a1b4c1f506d10d8e0fa8362844707c4111422783e2089a110c1f10441099e0f9826684c707cc131426983e609a2132c1f304c909ae0f9826a899b12ec26644cf8976133a268c4bb09a108260f78208841f07bc107456b8caa15aa2edc5c70bb5175e2e385d6838f19640e341bf8cb206fa0e2c659038921e632b88788ae319542b8456f8caa15ba2b4c6550ad115b632a856c841b07bc106420783de081a49ec9551279229e4e588a691472754451495993aa256247ac9d511e925be4e0896e91a7270446948ab939a22aa4c7c9d9131d24a64ec89289323277c4c8493993be24e24a5c94b137d26564a589aa92bf252c4af48cd9336233245ec99b117924de4de893691b326f446c489f93a6227a33bc9a30ced18fe4cc863e9327265c31f4991932618fa4c7c9950c7d17ee4c785fa931b26442fd48ab931a17ea008c8ab0021229e45380109c2f0a5c38681f310d2509ca8689ac9c2b1b1c112c1f10449384e0ac81c18cb20702708c02506f5383e3ef8135077a0de20eec1dd02ba0752700c6332a290eb62e583ac8427010410942d983e60b62091c1fb024537d60fc948e9bc307eca2e4cdb83fa5262623c6d728911e160fd8784842f07dc10b44df897a137a272c4bd09c91f962e787e4846b07e411a423783f208da13dc1fb04f508ce0fc8232846307e4118422f83f208ba2f4c5cb0bd117962e585e48a7b130429e44e1897a1382271c4bd09c513de25f84f6850707ec141427d83f609f2140c1fb050109fe0fd827e971704ac86a4b8980a244421bdc1fd06f50df60fe837c86f307f41bc437783fa0dda534c1fd282d25ce40c8a688a1f07e4287496783f6518a10ac2af0429239e31494308bc7139c62385e31c322e2c6b48e0f1aca2e2447386610cc6180c2c594f70b5e16e4a5689611c26384466d89df0caa13a429881d312e603042b548e79aca2e246b48e0f0102187c20281e12a86336c46e88e302aa52b44ef89c10cba239c4b385ff0c42515470a8e131bc238442cd950e9bc31964a258533018216040e2876b0ede378470e4d6583d635925c5c5e31c32385c44b8e1a8bc7311c273862b13ae198432e8b8903c2162c03d8cdb0cb2178c6b48d570b5e383c7088e130c3a13a429880cd0ad625cc4ef8961119e2374284810b04b6550a2f1cc4709ce37d42f148e1a2161e3488445e389ce18ac4eb8b891c2e0cec623807b06ae197433081e119b6055470080971fc6383c37491070c3a162caa18b8b11c2238c41c89cd138223444b3810b0a1603342618e130bc61694a694e018cb2162ca1885a91c22384c29880cd0216233c4ef88e712e606fc0e2856d034611743a888771c0250cc70e554383c2550c0bd4df587f237d2aa1c15519b555062768610aa7f06fc31d856aaa6b007c0a855338a66157aa98c11b012d54be35887fd0d0a1bf21dbc157076d1fd640e87f4aa0304fca80552b8d9a1c02a94c4eb0c21549e1ce83a525e5277649d88e8931326244ee496d89d2154c2838849909225b2a91c6b50dfd54864508504893b078c24e551f8cb205540e05519985a05ea4b2c9cd12c9254e30e817a91df23bc4a984b8aa2f253425c492593962492a8ac8170816211aa88c1e51ac953fe03f94feaa1f1bac03f84c50a15542624b8202aa0f529c4b045d98b8e1762a80c7ed106d53fea2a810b12ca273446854fd89d21422a7cd4a7119d52b62c586591ad216bc2dc94f71c1e384c7088961019a13a429889df295953de6b485af1c1e515470954f3902e102c42154e3908e1b3c30854dd9026210a6f0c4851bc1534e70884c51c2922b6008899b1159533e0aa8176933b515c4714989933a262246ac95511a9532e61688d0a98b019c07454b3a296436c11f90eea95b25cc2b554a793be25caa4fc339066e2e425c5c4e7012e43f459cc07b00fe31224a2cb8b01022ce20bec1fb128905ce0be85ef02e551fe0f18df6a8f320fc5348d62a8ef30b44a843738b960dcaa2ac6eb0c3601fc27485950a1150b6301860f1085508e40a86f1107d5086308883f0df213daa0dc23d21f94a764098882a28f4cbc12f942ca28b16aca1b45118a6619321ebc5110c210f561ea860f07ad43a62bd80ea81130234044802ea187172ca5350b9876a24b6212892d1277276449d4ff58b8e13142eb492b93be24aa6fbc62d0cc11dce3b98d7c9b0713a44c5c9df131617ea6bec819103a1a5a6b4c5bd1acf18a432e4d5b870e4a1a4f0c9e112f327044bc44e789ce359c6b48d5a9aeb01f40bd4d69913235a26b5c80d07d250826b2c5c30cc535862489422926b50fc49a4d5d8b9e) (q (ReplayFast.packedGroup 6 0xf426694a3016d5a0e01a9414ad031c5c1588122acff1b14350962b2cfb00eca0a567b8a2e52eaa68c05929a159e6184827ea9cb0d0ca7280b8a9a31b1c167834329a2088a4afc95f117d49a6b3c9269073e4ba2b3cc389070e495209ac135079a0de2b3bc7110e8959d63b384f10b01147628e86b300921392b39c1e929a559c635786b7107d0536313808d029a066296dd1af25b60aac9c4566f858209f2b36c2b32c9959ae178827eacd3052c2f25667acce4bec963824721ad599eb33823b04a643aab33d11f047a4cd2b27c4f90df536066c286e51b0143868708251048a097486250e1ac9e095c11f90e0ac9f593c8645665a5ce0a9c8de5663acc64c248ec829d270d598eb3191b70536463ab31c2a705424b82b30d1c114d245b2b2fd65f260e0a448eb565f852a0a3c8c652d3a6ba469c15392d2a5a3597c96891a30526461a968c29925a1597e8ed930b05224d82b2ed65d052a0a9c96b565da3560a3c8c8565b85324fda0e4c7b306d5029e0e480a701c9596635d94c08f571eac3775657905e470ab2ac5a50cb9594e98391d7053a4e12968c2ab25a1594638e827cac9f092c95e564d8d7652fab25c885110e20745465649809617a2b23c04b009e1792b22c67b0f01590e0d581b8828723640a1463791da25e447586590c6d590630f86e500fa05ec4ce850a8c6f033427488ab0c6e15aaa19c77b286558fe30f8176ac7b06ac0db563b8fbe58e635b87feac6f1ffc35e85e48c4714ec01743738c460dcab1ac7d306d158ce0a781baac6306940db47e388761f8c21a562f9afa221ab16ca8d0ee7220c3b9888486ef19f41bb562b8dde58a64ca88fc83af06bc0eb5627802e0de26b5c68b100524862248920926356cc266492d83461124427892c8db311d40ac8d6b034624c436c81c6ac4b06940da56238dde02144d4c8bd13515886298856cac3f35acb099580906f04fc41b561d84da10d20b3c6471109058e0b38162925b0d6c23a892d1ad549b61c3926cac370b046f082b69b0719546c156198eda1f22282c965105214122fdc65509d217eab0bc5bb0cc535ae0ac8d6a927f04fc49f5615834e14f432656138db224c2aefd5df038d35ae23a8d6a906f194441b49bb82b226ec70955fb89d257eab08d49111895836b0696132c224d24153919eac270a1c14e829b234558461478291235d5836b0692db23060a54966560dac1a460415092d0ac1f0a3c1499388ac1b0a2c1449186826304c40b65535802654d2b05c04b2c131afca605607802a00940a855fd82aa26eca8f5515809a53b2a86c64f0a6254343cf9514abf701f4ab946cd8d9e1b343084209880e0822afbd5fd2bee0e2cafd560582ae05daafed2b72bfa4a8a2ecc4c50bb1580e3f68bb48fc31f8453456018fbe29a2affc01504fd24fe328893eabfb0e1c94655fb87424a12afbd5f7254157e62d78662abef0e3c94455f584da10ea9d6c2750d2d47f62dc8662a2a349ac2ea93aca12f454484b80ff23f956de0d595b6875b13640a783acabb7576c29155f3a96a099aaf8c7510f9157be03d8172abdb18bc37c8522927f055c3f7893eabd70dbc40255e980f6042aaf3c0a9005d5796194810a93931c5c4e455e38f861972af0c5af0ede1f3aaefd5570add24fe1f38836884b05d449f817b07061092aeec3e702ed576e02494ecabb3130432655d78eda50caaeac07f0215574e24295c2aba313a4067856eab9f17fc2c055cd8652032c08555cb8d962a32ae4c883110e5374423885510a6571e36586b10d2d571623f95c381960712ae0ca8d110156fe0d195bd88f2070aaddc6b70e221a5aadcc015295556de42b8438aaff0334abf856c84f309e421d55b5819a06faabac1a32ae956ce4af88fc8bc7178c316866103d2178a3b8c7750ee21a5aad8c6b909c556a644088830ea21174ad4856eab5f13dc30855ad819a54faad5c84f132156a64bd88f10385560eac181beab4f22dc0e155a58d0a1ffaad1c6bd09bd568629b856093a323c44e8559f90ae2222acec60b0a55566e2758580ab33057c0cc559786125112acac5311321564e324855eab231af4272558f89d215a2ac6c4e50d72157a4e9c4e913a5562e4098846ab13204c440558786de1f92ac2c6c129d9560e2fb856aab0311d40d18e12aaff18ec0df557d8e221d22abdc6210cc155e6305858883ab125c0ea5577a8ae23b247bc4c50c9e23dc2ec557588fa547a3f1c7e314d155ce0aa80cd02ea55c66169548a9a716f4a69556f89d20334aa489650a11517609f945d2ad555b63148660aad7194409f87ef0bb555a6a8c9548aacf130c09c85e4aacb17dc0bd55638c8e1582ab0c0490121135e31187fb09ae240aaafc05b0121274e06689d2aabb1244aadc8571105543e0d588572a1d5566441888108ba1d440e2856d2aaf25e44765555827e20daaa7c7f702e517ee2fd94570a111d8634b85398a721d842c0554d88661932aa5c0450121228628588a10bad5526475897713a5551e38c857d0a79551629b855caa87055c1f8817aaa7f13a42b5553d80921382a93c6b70e8d549629a864c93b305ac4ec55218bfe1972a8ac4c50bb215444b78986aa1f22042b9864caa1b193c26295210bb1212628288490aa153fe31589d682c7058c01754f78c06074aa6cc0b1005d534e3148664a95b1af4271549f8a66) (ReplayFast.packedGroup 6 0x1cac2aa48db8ed616bcafc88db0cb95e8632c97a0af47207c44057a18a6203342c8973b037e17c4bcfc98f11d15e762d8874ea8cf519c0ce46fb8d5e1beabcdc99900ae0d12bccd5572c415e5e32481b893770d3415e492f82aa26ec7098389125d5e563c2977503521932bc9c979130d5e4632581b8ab4b19e4ad2577393b25dcabc7d3c7073e4c02934d26925e64e941c69270a8b319e4a2c48f780fe166c37588f69873016c0724b4b987201fc5a55585809e5612bc6c71705055e2e3da8880af13532c08557878096085abc2c5210e055e0e1828de0af03012cb2c577f82660deabbec22f046201a4172577b8c42179ca569722aef3145c70c84e2aeef1cac19a80b323715dd60578282aee713bca8957718e2e0a02bb7c1f703f60ada9b7d37507124dbabb6c7890dce3602a31c51528c55dae0d5885708755da638b8744aecf012c0a857658fba2172bb1c67b0d161ffabb0c05b011d5d7e9f092fd04ae44820b2c3d507ba05941bd575d84520f721e7c1552b690f361e783cd0c215d6e40f8886aeb319f43458744aeaf14c4aac55ab8cb256aabaac71704f9264e41e8992a1871afc10b45e9a18617a2ba9c6b70ff95d461368318ae9f09b418a5637ac6e179aba6c0cd2ab10386070802eae9711e4b7a549d8e721a5a0a1c601293900460a18010ab871cb4059855495670554ae14ab195622acc01757498d725452ba3c05f01255d1642b9467087536e65be807d1b7117a6a5d85e8ae870fc41fe8e9aad7f0ce419e8b8098cf0fdc2018c669de711a42318ef29a175afc6858d16ae831d5cb10573f80260054072490d8c5216a44864b3786720cf459b573d86560cc4273573b8a6203340df95570ad55ce619c833309cd583e1bd83deaa03193ca8055f5828e053c01752a7888211142218dfa86db118c0aa96f512fa0db2948d2a7254a106c94853b399ca38d40668b96a6d34b8cb0793508fdb123c42b93528fd71fb43f587e91d6d1fb675e87ed1ee14d4e0d595f4884306a40db441988324da49d9841f27d11066210936108324d4a210c42108364ebab9bc4bf0b9a1842b0ac0250ba258521b5c36b0d5e5baab9ac2f705e622228dec2ed05d60f728b3d1bd0baa459ab99c1a90a7602c2b98c1fd03f20f6ab97d383271a17549314d0b88c6342ab96c5c70c9e263aad5c1a32b550536b34972d029a52b20ccca6114c600ba045c15f01160662b96c14b0bcd35ae33d8d6aae5717fc32f572982d2124ca0e45d98c9e1762685c45f08ca342ab93c1e71285534612294d0906f1fbc41b545d8c32517247bc61511ed20c630f8830ae2f1c5cb8b56e9823a5ba2b5cc46b2d715a2e12a968aad1b0e74b46560f850e583aae2c1592b89550e30f9542ae1f1af4b8741c98d960722b35c71d2cd55c960239496a9bb18aca6e41d582d20752ab5c6192ad5082e0f7820a934700f44d157238c421792b90c1e91bed188e2c3858509e6188aaf2c81d10322a343b28884aa27172ca894991916e196442788ff034617cc4c855478156551a997c1eb0e09275629889d4906320341f888308d2301f4af244b1897a1a4433f932e894f12c425284a72531597e9e191c30a9a4ef2992d3252cbe0e5c1d092fcacbf4f0ca01839b26154c969f393250726500aa59c62112054b1e260868d097e1a1c2d892c70b054d1e25e84bf0d0e19fc31485bf0dfa148a870d0e12966092c12b92caa65f1ffc481531f8c2a186c58b52c781ba1dfc2c050e1a2964d1c11e931e93374384997899b258e093c87552d3acbe4b4ab8fc1ff25a20aa4b2e442d885a1932b8ed66f057159a63139668a65f438488392e1047a4cbaaf6c4bd097e57b2b8dc6250bc95c6631985cd097e205c0b08610ae2f0ac43a4571595aa131456d5713960e2bec2628b1cae23100cb1f4e1dacee1d1438988808b5716ac70e570f8bc21392b3cc48f2ab5572631588132b912e3eb3c8de701962e3ab3cc0d5019a2e123b4c0a90e3a59e23b1c7690ec61a5ab86c5671ded5c2e36886b52982004c11957098eb23d9ab7fc27b04fa0054b7f5707819e34fab82c1fd03f610f23f2c7e50d2d1c8e3918696933307c44cc433f867e0da2b81c05f011d5c06b1486ecadff19eca6056fd82260be407556fb87825be63688230adef00ecb7156f58346547ab79c6b52de3011ca6056ef91f622f404156ed917a23eab75c6830e915ba63e28356adcf159c5eb56e58a42024ab71d6bd041d5b865b4846317a15ad6b5a8d26adbf11f477549c18d4a2702b6ec70d04cd5b6e47e88b10e5d5b6613494c3a9861162b6bc7531d095b5642186fcabe71c3c16e95f2ada7019411756d1890a3c9ab67ce71019a2e72b66c7090e615b2e02f8232ad93017c11756c78da208cab62c0f301695b0e079805501055b06aa896a4ad7f11c423584651a055af647d88c701695aee23e8db099ab119466a56b9890611dc68656b780ae5a7ab5ac4751e4d5ace36b8232ad630ec411056af85be029413356ad80ae0892b55c70f04cd5aa63cb86c50ddd5a9e215849ead4b0164174969ead471c243c688690e5d5a862388da2ad3f1b24111569d8e761a5ab4dc0a90f095a665c18b7511262dfab4bc6ef2d2b265448456938dae37d2b48c03b040d5a3e3198846ad1b0e541cc930ead17094412b90fcad1318bc3198094ad0f02a4180827ead0b))))) (q (q (q (ReplayFast.packedGroup 6 0x5bb4042588d814a0b6406c88cd1225622e350820cb11308ec10658878446002413358858c96076ab02c3eb2c09553e06a8159038935d630e8d748c4f06940ed414daa9e1762045c13f2a9e55aa044c6270116079c044814c828304bc0a04ba397460cdc19d8e7297472e8c19c8b9cb10700540549834addb5bb4105588194f2085c35a852892bf257c266587f99460af4a4b576d815209ea6c0d76d1b021bac76145a78a66169cbef587d83d655ea044c1e7011161ee02a803301e60212c3cc69f13322566266895912015f3e0c7808ea5c74b8c1609783056d4b8e0258ca3042e0af433d80a9060a0a0a96dd2db25c517de42b97ce8bdf17bc2fb8508b0ef0904b5858758e3e0a029d4d87525e24ec41c993a8b0eb61d49878381278d61d61bf8387260113ce2c0858509e60392c39c8052e361ffac38c04730df1ad410b586d84a259f2c35c09d01715d9e02c82cf04454b6ebb392db05360a748ed52dbaece46e415392daaecf0aa4155829f235d4b8e971976723060ab496d576785465d9a971d2e323220a8498555af85ca56bac34c71f04f9619ea5388b72b0561962e585cf10091a462cf869093c3207c4444879840a207c141871f110118f635787008bf318e40e341d9838a070c2fb85f90c7618f42b889e110f105760ae81e303b150760f0941cb0c7215c44058618e1e0b84132585f802e004c1bc868504696176345837a84c70294131585b852e265ac2cc42b0f0949d61599658a4ab49c493a83a124a9615e2e19498b0ab223c2f147218e4209fac29c8971bd561460d1846303855cc60b088172e61613e40f877b092a221ac26c3e309715cc62059730b0971bdc3798a8cb08f611cc24c47d08c63daac23cf1d08e23ce2c22cf270ea63c82c21ce0110861ac4c1e580fa94e22dcc075775866e5752abfc0cd116e529ca3d845d110e1d44abf57418042009c07249df8ff618944ef4ef38b1e5d02685cef31a15551e3249546ab0f206cac345d98c2a1762a11c7212ee95086a119420ac83167cb20550d8b26543231bc5950c6d274e2ca89d291431854450496d8b1a25b2bf8d7f10ab96106abc8886b07f213c43845f58bea21e2c1ec7df1009031e03d8d988187030c06354498bfe5122c1dc0cd01963a0a730c46908da39820dfc0cd037e15b2c1cc8572b111de63bc8588ab3f123cacf58378d7e2012c1ac2bd19460adabb3c2a5230d36de099976687b357ac1ec4b7b96f601f46db58338de6211ac18c6b7100960be1fc8daeb05b2dfc03e8dbab05717442e78378b0470354c11582989e2160ac13c023005212fc0728582a8f7529c45b80cd038a070c2fb947ab04b05540e2582388da0712c10d7912f15607e23c8eeab03b2ee4ac08bc2abb31734aec581b86620422c0cc4471e495c460aa9710b02f0cc419b84e6b02b03545ff40e181be0382c09c6490ac16046305806cb01f0334abfd57f0bee15baadec1a32b79584eb3a8d5d8d2e50fc6ae43b5876a584c0e25583819a560aadec0cb2b795406bcb855ca6870ff4a805319a2824c6411e9342b01b13c4308580b890657f2af2d5e5110553b635c94ecb01306acb825807b00e30dc1fd8c64b00f0ff42028d7eae1f0134b874e5b88d2396a4d8c8d7136160164a58908ad43118cb50575189125d42c01c04b292d10061fb8401080630c2c00c15908d20712bffc1fd03f20f7a779c4711de55ff612196b6a5371294255929aa55f129c95757fb83fa07ec21a57f987760c6abfbc4e90b1a141abfac6b90d6e240abf9c179133a53f20dfc97b11e206faaefc59309d20354aef57f18d721d1abf7c4791cf15fb63418746afd719240db55df88f21d5caef480789d2201a4a0c155285206fa033c067128127764ee8426afd305540ac8c78afcf00d410657ad9e565eb479857e5980e2fa42628bf49b2b10041f68d94ab1b56342ae57739372042ab9ece85019a2e9ab9cc32502155c9e40f84951105396e2368e5aab331a84107558f86565cf4b9c8b7c8cd70da4335820e9f071ab41074db380ca039230bc4c50c2e13762c6958e829754d4aa54089ae4e189c0a596690352069c26e802f011256621b9c4d306e65514bb946e78dce3e0c3758dc08dcf1b9c3728db2afc7100cafe572b8b4a5caca4f57e1864e0c945d85773875a5dccafa4e6388da11a473157df8e82157aad3d5a712995f760aa8836af5f130cbd757db84da0aeabecc3550fda0d5abc9c4e92f895b7e24196de8c2f5e4c30b57d7898a185abeac5312f815f4e2ea93d2afa319242c046178c2e193c2eb57cfae8a1932be2c0cd0a625f12be6c81f091a567abe5c6b909bd022e31881e702960eb40459669097a5f2a9a9c48926a55f2ea1e972698b7032c0668c5aaf9314c406697c0af8f16bca274971a9be23122aac59d016625c42aa57c5838a555cbe0574590ae5d1421d853d8e4214f244fc5910aa5031e063889eaf87033429886530cb2068c231884f03865e8447485f3131d5e760f5979caf8316442b555ad8b3614c4ad657bf8c0e2202bded60703715eee0f5963caf730ef430855d7891e575abdbc6210bcd5ed631484eb0b521492bd9c59b021925c608488d512e15ec6467810aaf5f04e4b9155db8b5213ac31495db12195eb62628f3aaf5707ac0dd57a9903e125444457a7903e125404c57a5909622122aac59d0166) (ReplayFast.packedGroup 6 0x6140474dbb9b7e224c6dd5297907210528b9d29722f245cc14b917cabf31b1cafc58b5ae421052c59c18b082962c63c4818ca527182c41f4be38a8e04045f15283b1624a0c1539292b1630a541489288b15f1a2c40258ad850a5932c43c6bf30a70a14a5f5295a52a0a549595843809661061429496a52f610494b829525696106156829925254ae6440876d069d4aae95592ad105e4ae2955c82b10524aaabf6c4f901215f9e44c8fbaaf1f01f4b9c5477a8ee12e2b7ec2f51b6559260f48664ab6756cc105554d809e5922083c07d0b2a041a0b1c1630c2154762cf95cd0196233c46888b712ca17bc0e25479902e18cc700951d10853c4e27485950add3c4640994789e1f204c6b1883e9adb0c9419b8d6c9e1711a423a8f209e0f1174780c8132ab510c6218954c82cf059cc204ef9866e042a776c1ed0cc93a6e36686fe9cbf1fe43fd89629b2312e428c89a09a0f01f46ba84b7021531d62068842977f3c446c88c751e162efa63ace9b1dda3be444788991e0e3c4c78781e103d2444440996791a0e31d42c5955b1cbe055403d845d019607144dc97389d373c0474d56e382aa0ffc6044f0b83d63c1e77c8899289a3c3a780cef911323c3cb9091110c5631d450489d707ea341c5df81a308c60554a8f88eb185a35d478088e70b523c1cbe18f0aad5b5fac2b056958d7e5e1c21a87df14f261cab28c6bf2f0d0f560fe81f907a9580e0d78857092210eaa44c6c90e1e0b74c43466fa94a52d4a44866f08b54b16b0192c504964c62b01c1ff04ae4c62afcc2232d2a1bb2ae1c47102aa5f12aa8d23f247b42a4280923ca9a700dca095471902e102c3199842a7f3259c38b941905014b3622e80992ab633a28bad0bb19fe111467a50bb8882113c68a4e5dac2202f272dc70d014202f4a5e82669be3173c1bd41d5834a07526f6cb2311322c7a197d58f0bc60cbc6d5833516e90cbe196832f17b537a68ba80f32175340e32995c299d337a46f68d0308c233a26f6c45f08ce33aa6f5d4a30179057e0af8b8c9bd3118c72d4de785561a9cb714de585324b326f1c6792fd9310ea388c4303591fae3f58f7b1ede1fbc75d4ddf8d565f9a6eec1f903f60c5a6edc2dd2421335e7328ced08ea3972621c7e92c0514be2978c4303d237925c2c1ab085e519a297cde527f237b42f1911103d607842c58cd702aa2e146ee8def1bb6223c49f89211be237a46ef881310ae172c0d5864d2a1e14bc6f38b8f2ab12e166f785e31bb60fd46f281e119ae05540f58b8527f237b488898551be208146ef88ff113623ac6f58c2d0b7a35d46f153f98bc622646f74de5aaa247f49fc957b1bd23794aa894d31bc637bc3f497d7130e515cabd8de91bca5544a698de3098a37dc62186190cc657e42e18de7170a01f4bfb55519bde5134c298deca7f351346f652e9840a61a4b288880953b1bfc37e88171539495692a941f27ea1e2c9fb5255a7f24ff43d09400981301ec30c94292de92fbe4178bee980f094c12392c0937b49544de978e980b0e849744c0387164ea25fccbf9070a0e6c9754bf9a5e60e3c9d24bef90564ffa450c59b098a22825ecc57f01d52f260f1866497431ee46b14b6183a25bf20c9c193030618424c6c18b1319281e01a96ad2aa250524c6c04502225d82007d77d078e003a2fdc6a7055659f22f8c4e90c3e17ec4c6882f116a35d22bcc72d0e4e38da2b8c5af0f9906b65ec857916c219640d681a3180e213c4478899113630246028c030c56281c6ab87510eda1dac5f78ba117f2194c06a853130a223a4476898f12f217c42b841ad980e06b4c564bbd8b5e44420d6cbc9180e06b442b8c070af22d84315881330c659e41028ba1177a056444d8c031aae1dac5f78bf901aa14c4aac94c58b1644422fcc65912ee25ec45588f10bf115e6c5398af180906b644c8c0482bb078c3168169103e125c0ea815d035a191432f86110af25312c57c899180d62b64478c08b15701ac11958a9892e5072c53c62b141307843304a079026282450398631ac632646038bc908ba1114c53862b289a236c88885b92b162fe45f783e10a62194c25c894d132207845b058a7940e28246b1831f0f92204cac488530c5620fcb3888049ac7358c4299588b14b1a14402541d82d25072c51c15707e205da709c1a31c2562864568912a9e313a430e81550cb2237445a88b7294e547c26e863910ea2632957c62b102620fa709c3e311de384a94dc6af1081129e95784a725364a92928d4f108b532664098886867f19a4339833f041d2f9618086d11be91c8e2e685cf0c82190c3914b7b96f6493c95b839d25492dee5bd924d072e49425bdc39507464ab25a5cb4b16f6020403d8be496972d2c64c589f8d661392b57c70d2d5d62762a284ff0999626e28a84de8ccb18b43325899807e0e7ca4958978d5e19b23a4c2850e9162563c785670b4103b630183c701d919ae4879491124a19aac49c6830dfd25561548954a9271a9ca4956c18e1a09a2076c0ed046a01a4308549385525a8ca49820e841b5b0410653b18b121712978c01d002a024a937d2f12762624c1d0838724dd4bc6c4a92f1261e0e4497552f187120e8c9785895a4a6495c1c5925ab1274ec4935838f24fd4ec61d2839f071a4ec2c48c56717d9623e00e8015011d5976968965d055a0a5c8c056ed806e)) (q (ReplayFast.packedGroup 6 0x35a466f86630cba18043168c4f1bf62e4c6728e210b2a01f40f08ce1019a37e4abf84b72f6137ee43989451c7a178a672c873128a178c71a8d691132388c66f865d0c5a313c201866311b638c46fc81e119c5337e43989450bc638d46b488db1c62162c2e185b9172637ec672865b19be22647119721189e100c6fc98c29bef125cbad4cdf90e6251466f8873128a178c71a88db1c6235a471084e90c3a01f46fb84c3098a38e42f281392ae628246704df780fa187443989450bc638d446d8e3109d2141c4b094a72b5a07846704ce590e625142f18e3511b638c42dc8dfb0a62170c5c9858b1ad255ec6fb86610c02180c3099863189e31447218e391c42382c26284e900fa5f0c2838ce112c2074ca5380c12f813146abd8dfb0bc6057444c840319c9313e2f18873128a313c44c8c5099cb339471d84c51c4537ee2f18873128a38a444c8e2a9727178c4398945172622645ca4df9819a165427481552ae235d26f9c1551bbb56044be8d7499cb4aa4ad184df0d664aaa348c15501961a440e34cdfae42313a629c5952add2e5e2d88eec9507591cb044a818c3a01f4ab74a7f901a60040ac863694fb033cbc44945972e178c3158a09128a29f4671889b19bd29f60de815d29ba18ac40988470d621b7c2f197212222275c4a28a7d14fe16a4540889b150631445ca8e2312a60cf403e845d2a3a14bcb3c84951bf638347098dfe9503178c3159655259a44442d489d72e420574a6e8813108e1b7c3f38e3f1722313470f807d114238dc2e5950f1be637e41fa92e894ff06f44a28a7d2e4218ac4eb91110b16204c0ae8a8114fe2e446268e2f02aa0334abf88cf11ba341c70f88e7171e5d5c7134a81ae4218ac4eb91110b16204c44d8c51172a38cc19e80cd2afe233c701810a94fb2a0444d8a7c928b18ac4eb91112e42057440988470b5e1ee43e289452f4e38145d08021004e039c6ee4b978bc618ac888972113ae28246298ce502aa391c44d8e411aae16f42d78e2d095a2e5aa12c1d101d54ba61ab958f26e94b36713889b1c554a9ea7395ae9e23513cbdb94b30d660134a3185150b721bfa2edc6510bb5382640a86f1108d24be1f3892e847343f487182392199356e94f8d5b25491a464dc86909bdf1d443b5876d1c6657446f74e078d62254a282c50512ed3816011802d02da5cda701c07b09cd337603e84e9019e165408594f90add33661f58c45a8ee35d25c7c8130c5e612c42345db8c2a176a5c3cc0721c92d5e23f954e92a7204c64c95cb11050cae4098d632d1d0796040895282bb0574a78881303ca59e41f0862b2b4e5c844eb85e316ae226c1958c4519b238245c381552f4e355c9668d6911b6381470197931c0d0cae1f088132cf25c8431589d70bc62d5c22285e309ce1034c6597a706ae0cac66f846327012d5e6288e0d172a338c4d08463302e22dc4a692a709712516273852f064216bc0758945171e2d5c0678cdc83cb0794511d72108192886996921705b64d220f2c52f02ba18aca7884e7081608142f1832103ca31445118a21188a226c6f98461189a63341dc83c11e2220e4a12944d222235a4a9885c3069e266a0f2c15d0bc653c4102852f0c56204c1f098c5113637cc0f2845d08da118464c88831c123364321864b02d235a43088bd9a9b6076a0f2c4e70a5e178c190881325d20794c6683c30782633c297862b265a4d2482082db05ba184490b938b13ae2f62c67c3511aca0d3ac66cc9927020d443de911083cb125c9c0944d03ca0d3ac62c4e70a5e178c190820510e637ec706944d0882118425c894d116e5d2c67198c503ca0d3c9c0496d898a25b2c65c495081955360228150a9e3178cb90954d112a223c0ae862b07c238fc6288d572222282471585af19c638cc238815529e163260ab8d74b18f04fc0a6554daa9a057431583e11c8e226c72098a719ca5c845cb554daa9a178aad3d8a702b95536aa6888f112a35a471f554d9ad2390444d8e469c271104709551187561032497c483101e055c428835b125d05760ae840ea7671ac43fe92b98d0a1c02904c1e90825228632788a09c8b569c25c47f7819a603cbd8415d82ba178a0bcc7f702f1376e03d81a312812ce6a12954d292d0576712881f1c6a5e9c97484e70a5e0c840ae83c1092e338471e8b39069e236c0758b8f2412376c90e4b399c4a057424b8ce11c7a139c71a97a70a5e0c8440f887d0ed638c406a92b901d65c844a2c4e71ad2025c84f8b39128938f66b28e3482bb139c71a8e252f4e14bc190975b0ed60574670846d1aca38f2718ce33113238c271ec0eb069e2e3c90c415daf4e54440ae84149c4b38f444788931c852e5e62981550bc638940de8d570cba275c2c585af172e38b49d984af2f1138f672288991c8d3386670889919c538d671a8e3f113a390a71ac899113638f24cfc45f133d37ce22792a71be538b65cb8e251c5a5e4c71a492f834624ba2f8c6550b2a01f42f8578980fa5e246ba58c59c8e125c67150b980fa0532497c92f2171630e5048ce2a9e3225471f85c30b7a2e5471194f11ae9630635787b30e8d62fe27980eab17b0bdcb5958bb8fbe61caa5bc285296d26661258998ad2f2094400517387560de24ccc6c70a0200dc352987913321cacb4b48a58e4a45ca020c041114962e61429494b16f0a14b92418580ba) (q (ReplayFast.packedGroup 6 0x4e429297230b1616cc58a8b010b8e193c298863f109655622b7ca01080a074c0f1856f14212916500840503c628ec44e8bbf2c3e2a8251dca0103a628ec7118a5a9477078c44e8404942322749a38a0c9403074cb39932f097a006c25f80230c5216f46ed44058ade078c0e984051ad22c7a2b5c3eb1ae9074e0f181d30ade12c66f684059136227459541d383c615bc5028029004610146b281d31476039cb908b0f09624c7c00d80232e42024425e8a011422297c2b5859500fa055406685b9247a55ba500c4031132280251dc0290046078450486010c061f5c5224a018036008cb908091097a286458c8aed1bf2298c0f091fd2182131458241d3897a13040e985b90ab9074e2b781d32e42341c51d41d38ade28140e9856b080628042c68a46940328046fc8a54948f29c42748aef1126299a2b5c4e91606284452f858d15dd074e30e856f140a07845238a090cc655ec301858b03a603042b58b03142229cc58b456b89d238942b5853115e538962018977185a224c50e98c9156d341e4498a42961f28ec44c8a3e9617224c44c8b3295e7224c5834a7191262872202c56f15e6078c44c8af683c715bc50284bd00361a1c33f802315c629c458589fb1a0e389456980930e021654375807f28aa450489e8969116a2c3c25e85b92e2a55ecb9181e3027228bc2028172961f15bc5874e259a0e388e3148a089bb7023c2924d0794a215bc5718a71161627ec50280cd1612187c2028dda961715bc5718d6516162b7a602d7232c1652ca589c1a32bbd2c3e56f8b0b15c512c631084b09617225c5734b09ae4228ba577c1a302aa5cea576ca3f00fa2bda1e7c1a3079d28ce0ae8a1fae3e59722f5d3a90bd630145fc45eba7520e5c5fc456fae4217ac2b798a714a115be2f58a05143e15ba512c58d15d9287e57381a3145e213c32989e329fe27ea4f1c1552f4115be0d185eb140a278c0668ad5158228bc56f81550b2e56d4476897911a6239c2b749e395aa18ac51889fa8adf2b4c274807d0ade1e6c08545f591e2278c47689790ea611f42fa856e8bd717ac50f9721147d287e31598a7143e17ac5029721144a3814409888f148528960d18463144928c62dd865c944b28d40a9889b111e28e45218ac113d65e9c5198a31144a14c4274858d01aa15acaab81c695db194c2e384c50c2a56ac56cc96b1302154453ec8630bad29d644d8a3e94a7225444d8b32943f17acb908a1e8bd7629c2f54a4782d200a40119729148b03a40e949f1a8ae5fda4f5c5bd2bd917ae5028aef14ea226c2f58a6714b6204c0b7862b1c0a5e9c5238a4506420ffc70981532222275c6b4858b13d629f452945eb94ea28144d088ed11a623ac61688e90346213c44d86550c5644444eb858b13e214c4b9685ea93e327c456c8b09160235a45764b099582239c57849f194022b0450645eb934223a40d18463109e195425e85310ca65f0c4c781ad0bd65c8c4f8813907ea57f253aca63134223b446988eb185a2814315911113ae162c50c80cd15b22bdc6b48b2314ea5afcaf44aef911e298c4d088eb11da30b4469888f112a18ac88889d70b162c8c4478d6915ee286456cc155019a341a560c62b1aad29ce03e8bae94af06acaec4a35902e384a502cad9140a2c4c4478b0e940b2b645028b0b11322c3a502d721146a2b6431588132e6e388450489d702a62b0452b8a05134223ac6168b0f11362c246b48aef14e60ffc6ba4e21840a55747024e1f8356127a709c62b2e6d383632186109c171c5cb434e03819a3a1a6ffc793248537f66078d4d019a3f0a6fdcf6b0eae39e26f7c4631e812a060aa8a809bbf474441791f69ae71cfca4e4ce585ea37d2671c39b1bbd337e35f983c98b307441828c38989b4a548bd4c4b834a14420bcc61502f21762624c0f520fd30be861883e975f13a426285312fee541c2b54b95972a30bc03e8d72972b01ec03f8c58934b07c436489a486ef0ddc10b4493892650725c8cbaf1c32023a4a2c07d19c9037e0d581b92bea09dc06f97328bc718942f3452f80fa186c0aa956f105e37e20aec15d314e14ba0aec52f02ba2514c2a8ce282bb25143158b9502ba355c2f1888f1c5505764a28b9519be5c844a286570c5605746268e2702aa239cb2a865d1c3e38bc2c585bb0c3a13a45c8807d019a55bcaa486df108e2024455c637115618e4ada4b95989631244a285e3111e35945ca4d558c7222aa625c9450bc6223c44a8e3e989331244a291110bc6223c44a8c4b1c6616bc71f4ce587ea631a625c9450bc622544478b93189533861fa813f299d312e71f8d691c4531264a28c491ad2178c44a97211899312662597211891312e670894522225c8462585e30b5e22546264ce18b3656b44bd88d50bc60334bba84e699bf22542f14c518c3a3552627c61d2bf514be2978e250bc52e4e27495c28a5f21cc4a285e31c6a14bc6b28b928a5f14bc43989450bc638d46b48ce519c25c840f08c4f23fa3142297c873128a178c71a8d6919be1db429788db1c62033c3a88e2109d216542b7897b11aa5c84bc78c4e99cb178c43989451c6a35a42f18873128a38d466f876d0a5e236c71880cf0ea2339444c8e230b2a37bc4bd88f1300256f46ff82051c1933960678e2109d216542b7897b11e26004ade8dfd040a382a66fc873128a178c71a88db1c62) (ReplayFast.packedGroup 6 0x44c17c835505f207440898b61166613cc43f853b01ca00844de8be3103220745268bf889e7074408982f9137a2ccc5f18a4d16c2220432388530b0213cc278802706aa2fe63e38d73069d2f8e5998b6105f2044c3b5835490ff182c43f858096670be408981d1094207a4a2781ab05f22c14b9f815103712c065808f9c965f13fc5f14b2bafce3ee258fc0a901c92c668888414962f166c89d4b15962a3b9c4478ee4962b224c44c8ee8961f223c7d64b099ede3dc44458f72960322647cf4afb9822223c60949bd85f2044c0e88b6116021eec3e2865d0bfe160429d8c390c061804b9f87c12a66513ca1c84e111b6128c88881e9137a143c582845d01822c240a8986f082a0f6c5878afb1d663b444498ecc961f31a476e8cf91d6e2d2ca154afb882a2bec58784c51d923b144498eb0961f49e4939928109661faa57dc41515f62c3c58a840128d6166c5d94b15a7b24bdc9eb989927792c3e2ea84c50a8a3b147588c6727cd2bee20a805128de1004be993de937b2c043e2911103a2044c17c8b6116021f143dd87c1289e2c241a7973f30de2c144de8151057e062405485eb09e610aca1149bda4de0e6c1dc840e873726f457d968d24ae0e6c93f4b0b9ea613147b84b09961220022f5c5eb17f24ea2584cb010f8a4442583c8991e612c0e5818edf1dca226c75d4b05803e00940724b0396063af444b8eb89607227444c8ee096030be408983548bd7300c2f54afb937a5a341c9839724b52bde24d97a309412bce334826884cb1c3c16e826495b710b43434acf843e53244cb442f8e1e0b74b5b94c904cd10b6217842c952b2ac427f94a112fe6252548d16723652a3e547939f0f3e4e82547c78d0f264e72545d73d019660524f7ca8b13de025454888db111e2a523f4c7e92fad27be5478a9111362a2a193c32715be2a2c19489fa864f0c9c547832514190c9e193833d13dd101e203820e81db183c0764acb85c66232563cce919ad2b1601d8de6957f00dcc3c4a5789d2295a498c04312612af601996c29577187cc514ab781523162077c61d01dd2ac6352989c955f0464be74aad853a61b252ac02914a9134635684d093930acc4e44aa984a6338a550c7113181255603794d28d530e7c4aa40418d520102544c30730b129362608a4c94ef4b1c04a4a738c82551a29ec047218502be057853c8e4302bc3904a71812a5082116c3d5045929be30e97f294cf1c74bca4a638c3e5f8a2aac3350aa9297e2c8973a94af1854a864a55804e56e2526d827012910062009806948f11c4b6f44d180861342521c22b07b9216642c9586947f4b6c51ac2c102b928ae0508dea92631ab4498820a9453017cc5e430f861e5a4a50ec9ad135e52d4a4896dd0006083a508d2fb10524c02502d2fb04964afa4fad3a707664f3a120c24113ea451c12d825921d527d612090e32656097499a4241848227d41218245223d27d612090fd04964dea120c2410492091c88349f38cf662ba4f5d4bf292e19ec00a828093074af497282e924011a1e184969a8ccb349468f87e91a4512066b0860f130507b624c877b01c6059a0e9c1ed0cc9070e06a846d038503be2ca95fa812b03bc04a81d315ce120452b41d381de025452b8857161503be04a81d301de2aea245c1e1091515be44b8ade8903215c10ec88b15d503be44c8aca812b29540e98095149a297c5338a51111e298a04ac09501de087452f8aea843b15bc31589d7012a15bc315865d0b1612045738a05012a27ec0668adb0ade087456089eb15aa2b4c30a8baf00fa2c22240c0950ade18ac50284bd2e462b9c09c972113ae28bc4fd821d13d6313c569421d911a2b7a077c09503a62aea04ac56f03a628140778a352e32054c10e809514562b3c2408ac5158227acbd38abf157a2a2453784e90b1a187406a83ff010255a2240d719145618ac24089d713e9120640b80cd0b2e0cf4abf88cf021601ec5374095843a15bc0778a05012a1e242408a52812b5c6425e801b004608145218b27158227ac5838afb14ee02542c683ff010237e450e85c3289e5c4c89d421d8ade03bc5028895111e2c8cb8c862b13ae27ac5608a19147e2c145c98af681df15bc0e98a05003600b4014802301de2aa410e8ab10902225455b44818ade1a34343823790262844c31421d843a297c55b421d95822abc4f58aad046e08744f942378c56170c535421d89d2570cb908a2881df29542b781d301de0874565888f159d087631588132e423812077c0ef0ade27442b78a05043a2cccb90862b147e08dc4eb8a18846f0fac44a8df9164627ac57b421d8ade18ac502888f2e42290c10e89d7143908761f58df915f627ac52340ef81de087454a888f152108760e98a5f151103be0118687046e00a452a80ef08d2074c50280d50902126c906821d14dd120650280d508d2120452fc85714ad12060118687046e00a452a80ef140a1a343c384a30902483410e8a7694ab629c2b74a4794a62c9a522c25b04aa432251dc3492ea12846b3c878094031ba4a7e49d1902659e2332c5c30cc915be0e98ac714ae215c5978b2b111e2b8a292c07b1df112063ac8481247510160aa8c0883c7274441841d3940210140e981e3140a29142b78a3b019a614447888930346118c32a84bd097e18a4ab681e9113a2c9c51c881f0c3e0db40aa97e300de)))) (q (q (ReplayFast.packedGroup 6 0x84c80780592ece088c81582c331620d52109c2250092002c109902e89cf0894024800b205e017c273808e887f1a8411f86c70ddd05167188285007e02e481c86a1074a083c47d955311f2236411285d5028902e61128e31050a002c81785cb0a3a40d402186ad017210fc80a87ab207e17541d2820f11f6554c4578145808213e404b816f028910fe11285cb001638d4817421389ce5d8205cc2250b96147481a901703fe002c8178e31044a38dc80a8ffd01e2010c142811b0232043c81b82bb201e151c671809d207e02e4a51821286c7046480b42b989f2025a11ac7c10f761c8a112cfdf06c6200c1129039046a38c40ff89ab057508d61b18fdf006a40ac1278e3b11f622f44638e31050a3ff407f8085001202d2112d02b100600d41278e3b11f622f447994a5001640bc3228643123208948078e3f207a385481086d100ca08d411983c107765ea4819843f057216fc7fe80ff16ea2e0c2328b72857340ac01a824f1c7623cca528e1520421b4415c4e3f849e00d471d88fb117a0894807830f2042015c71f80849c830c3c81e491989f240ac48c8e3f81fe3ff248cd02b1006246481e86cb057338f471881ff0571246601a824f1c7623d448c88f3294a38c41428e1520421b4471e903b0f220d0c16182d71bea403a71ec6af0f7e1bfa70ac2d12ff9200e2fe865c86c73f7c40183629357172c27c8501206a156cbe54803806a385481c82571c7623f445889951c2a40e4401903b0d4e1e2471882850b9617f432e87bd207a26ac36288630dda5a5c81f4e158bfa1f1432e43639fbe38541b14e3b9c620a14005902f282a1aac350903f0f5640e21b1c3551c7638f47fe86430c0e0d8c07990331106403c17e903d10ee36c425490309c7b2dd45be889b170138ee321860704ae08f481c90210a1e5cd417b82f3201e40f4819887720623ff425480f317c138562fe8e149c7317342e881f900be00bc3228641011e04440584e378b9638d62e88e3383165532557caaf202d2afe2808abe9c6340c40ae82a71ff93856330811f0cb9200e2fe95e28f57173c2e586b11072200a273c18f202d0d9e15b815c8017002c815824d20620a6c0ff8366801740c4259800b2042139c81e8a291fbe1b5c0fc83e10b9e173430286070bfa1eac38886970d5e1adc35c9039207e211481a8529105a14047a847ab80164084273903d14523f7c129903b206221a46d746718f6e199e388878089cf139c3a88667001640841f086430c0e17f444086712d961b4481c884704aa20bc6eb4671a06212cc3a886430c0e22047ef82531b61139e33886672062002c81084b309ce1eac36896cb1fbe094c6b887591b511eae1f086070bfa40e4423882f2e1239d2273c7510c82181427385888ce321dc8194667a062002c81082f32066129432286430876182417a81db201e181432082f70b1240f430397350cce19c443b8d268ce3611c23e90170ace033481b811f17c1199e78e8d0d308a03341a58bc2844b015407c808484370aec0ae400b80160e4c818400b801608ec2e5821b11f622f411286ad0d561a8481a903f207214747fe8fdf0076015c1b18085010613e40b8970f2029139e2799016844b3ff411286450b9617440dc81b7008a061c0a842258436089481a804311f622f4463800b04763f7c02b8363010a405c7ef84ff206e0d8c02181ff0b9640c41538367023e13cc0d6900f098a61aa1b3c2b709cd089647e899511f622f4463800b047607fc2e58ffd00760d9c81882a7044a3f7c02b8363010a13e4270853f017d08962e5851d20721b1c3339037044a13e43d542258c82172c11246678b96145c270855b057e05721b1c0f306c50d9e005823b009201347ef901500ae05c42d08abd06c703fc807901709e640aa112d58d09c1086e11286990d56619481f400b8476086c1f086070c120f7481983b106c6002c48088f506ce1ab435386a1206a40ec81c8ffd2d220a1414e902b0f822efc3a58aa10ab640f43cc903686cf002c48088f50c0e0f84304821b07ba0d8c112d88900763ff2005c60707c2182410d83dd06c640cc1d8823b0b96002c09688f306ce385411290390cce62240218035206a14747ef43678476172c00080573112622c7ef86ad2072147481a4363870260ac816400b86c640cc1d8860707c2182410d83dd047619c4718902d06ce3fc4005821f08c23a52718c60707c2182410d83dd30550d8e81983b10c0e0f84304821b07ba08ec2e785d104420894005836306f240b21b1d0330762181c1f0860904360f74321836308f611844418efe9c5f23f44ca94609c5b0c14a1245a1847a00d41cc81712dde622221bc4cd086e168254ac0fb0a8a2a52715c6c92d4a1d76c02875c9c53159c712d6a5120e233406c4e238512476a6f6cded1c46467c14b91ae9c470ab414c93489bdb46e49a8829527110a1e143829d054a0a2c96b42879bda464414391aa9bdb0a3414f91809bcf52ecb2889029bb71b1401a82570a063586b1594149a0f2cac7b04cf98a9a41aa671c6b730c9335e1ff8d8698d319e433d877e98cf15248374c5993725732627c5cb0c99304e011802901c9302630a8ff498072fe47ec889b1fb92fe644788951fad2d861e183c51c1913ce17c84f316c2044c5f1c5af06a92cce7a693431d6126f6a2e8ebe90ff349c4458d2489e7) (q (ReplayFast.packedGroup 6 0x4494125933aa49349241fa83e3186549266c583e7186d490e20083f507e630f291ec4011d39335e2008c6d19ae3aea8cad195247a0a6c14e91dea47b59949c65195a61e4b9c1509194a41f19f495c520d80ae1b1cb1152018bfe180436e51fda69e46dc14a9386a3a34e0c8d982952695247614582a126bd2336466891ca35712fc260858101290a36146815ca33f467c2c051a38bfe4a4a8cfc7690ede1c842c15183a3a646c414d91889813193c60450838d5a08323b1c76f012a1d8a122d083048a090c8495083a10609748cd4e239c46483c12e909a9c47091412190aa9bdb388c6f692609c474dbc6f6cded072a0e0c9b84deda4c60dfc92f428d9bda0a348c1828b1c45460e1469361054246aa146c2a3054a0a348d142cf859e4c9a674c6851042583a143c28719d12a0e54189029bcb15ec81548a98e221ecc4544ce999d2460c1558de4a307460c149919ea3731b343804e118cf619f4708828093bb068c4ee958084db09b40ae51818eee2074acf516780fa332a55ec8bd1579451e42987db1111356e17296ca998355ecb90815096f7356c5bd8cc106ea451a5bdcb7b1ab7356c8c092a122ce0e4c1cb92852ca24a8a8c0c381070a0dfc1c192b7251259449274d5ba54a4a7c6ad838907164934b2892aca2cf4a7c9508395249526d621a89b50875451e8a392a525120e649275147a28e4a1c1cf924ca28f0e4c1ca9248998333048a383a1072e4a1a8a3d2ad07264a325bdcdb916f6336c00b90c29b73012cbbf867d042d065e6dc8c3a811b02340cb513d8c8e21f42c450eba1d6094c12c92e0a1d74dec12792faa18318acb2a4ce9850e4da2563c8991a7909f619c8337181506c613f872104fa06c4326447399d22b1c860847308fe3432860d81f1a0941fe3038719124d41e6a5994312f6d41ce30e8965185a5594283506b8f165b3281fc6a5007a133281ec0a901d140ee3dd87bd0a5540e65f58f93019a34c281bc6a104ae505281ac70f05ba099a819c6792dd540c6019979a8fcb07ec54487e4a05f0f0c30846fd8d6a1bf2816d02d113a225c73b502d9cea226c747502b812a1e04b16877ca043191cae7865ea033214c42a89632c5d405e1cd977f0bd54056897886322591d9642988550eca58ba31bc6372b693a56b288e949c6338c48724ff59fea17aa807cf5d112e3d6a7fec6251fbe1fec41f4ff5831249ba671c3e719c53fc69e7878b27a13f7e35986b112053f761fe963e9fb3005c049434d869a05727dcc8991d593be6236846119e93bb6bf08b99067a394a773c8130c56537435888469c6b5cc4b8c8e349c6338c499e41658d2e08ac0b24edd8c4258da768c7fb2f6d3a5653c8e478d7e61ca721c04b30dd390623684611a2938fe15b8e3bac1a057271cc325179d38debf8874a9c6b190c0b0840b0c6638045c7832b0d9a51e2718c257258137c62e88df09b9b1254ae44cf98c6653ca671c35b2749139e2738cf920e5319e180976c97f3063c04b4aaf8d66626a4d5cdd1111e374a48cc5172a7922be07a82d70685200e4498bf88f57363c6e6848319991c8e159815c8cd721b483c42cd859a61da2d5c5cf0b9a571a273c54718cd10fe3da9676874b1aac107436387820c2cb69433f8b9e1734add42bb8e1e07e43cb86c5122a252c3ad42518c865efa11ac33f0cd609a2112c247085d084e4368fee83f30b2cb55411b808e085a05cc0472f9d002e05c800b203205140259835300502e632286430b9e174405c811b06f60de41dc843a8237002c80c811b206240b40fc86430c8a10f415a903b1ffa190453c90350ac215347538eb30c8229e42b084451d9d07e6005901907120e2c80a9651207d02e6005901902360ad481d9031205e07e481f839710da3624005901903f240bc05c8fdf03ee181c2fe824704be408481c86d10d6a08d4b6a41f9801640640edc6452ca206e208dc1450016600c80c40b980164064b92800b20320514b28903f017240bc32085cb056a40c481d839710da046c81d8ffd0c8240d42b0854d1d9d02e600590190172051632281b882375614a5c85170abd02e602385cb0ba2062c0a8400b8b961744005902f044a02e471990148173405c0fc900f007e02e481c86a1044a002c817818f0236046404b84f9028a408411f86c700b238ec47988fd294a265411186ef058653ea0a2c2250232002c817818f012e02e481c86410c0a17f471c8a29009240f42c485230b7a403c32286430c0e18241aa82f32e6a40cc0ed879310ee37f208dc11b207e38c40ff814483f3046c81f8e3103fe084c80b8145001640bc112818f03fe38c40fc805b017240e414285fd311e025c27c8ffd04a20bf417a903d204208fc3c9967e84a303a42d583548427002c8178225023640fc02d803f0b960124ac884f9155e02e481c86a12056094471d88fd087e265481096a91c8107e6088814599c60aea08dc225028a046c0879016823705147188285007e02e481c86a1074a083c47d9553044a084c0fc9035008213f481b811b202d07e611286450c8217342e88049087e40840fc805f29b1084e0a28363044905167188285007e02e481c86a1074a083c47e899511e652940a2903509ce084c810443f817240e4112804911fa265471881ff0b9640ac39184e509f2145c21f87af206d1c8e35c82ba842702e481c86c7047e) (ReplayFast.packedGroup 6 0x56ee24a975aa91b1b74ae04803a91a200c60188991fb536ce0548db2ab73561428a944ea373104c1e191b8ab6b12dc5ba55b3ab66422c07a90a2851b0af414655b381f203fc8ad55b1834e05420afc093012e18cc0af55af8e1238aa633d4df18cd56ae03180e68fb71f6c44055a980fa36f2a44d4b52911569e17f96faab4713e42e2410f821e4ad2633c2d12d3d24c6b9080968a83140449841af98ce5a1c6d981af0a81138e27c84e29b670c046d9559f81e203923aec6c90eba5adaacbc0f9068554b6148952c98d31c443db82b105e25d540d8885718d21d1aacac7bd023a0bf41aa4971806603cc4b849598d5a010c11e805709fe2564b4f559180aa03ec06c558faa5a5844b3e552d807654b2ac6c6d105d65b2a4b8d6a512e202daabcc5212af1561e01a96bd156d560ea5a81f8aafb1454a5d55798f725592ab9c7b52af955c61e48610935361ec4d486eeaadf1aec15a96f09bd700f46f584ccaad304042a39684aacb1b2ca91555d812e063c0c581baa5ef0274b62432186422e8a40dc81b25ed50c635994310371553ea1d8c08aa9b15ecacb5471a8e24ae2143c4990eda0a1aaa3c5d516950d5e1428356aa7f2f140408b72a2cf2d0c644807f186d30868b38c2100fe305a5cfcb9f01022db2a9ecb3b01aa2d228b3c07b22cd54cea9996cf019603545eb553396be34740678cecaa4b1c5ca1194190505001e003864c96bb11945ae4defaa6654946f78f78aa6734846a684651a215496238847d1e41543623e84711e4954260d1979eaa0f508c2a054fb8e3e21724c7c659131e23a44ba9582914b229495a52d7a3864bcc1489354a5134ad496b9288a9f3470ca79d2f305564f0a53dc28514f5290e4108a42a9e34c2c1c093aea9b7536ca73c7290e563d7aa6dcf770e5a3d6a8dfd187071e46fa53dd2db2c1a5fd453d4e038196380a5ecc75317b15366a6c8b7501022f4aa6cc07d00f63692a69c07d22811d56a6987550ea639c2a69cf650eb239caa64d8451e39528e067936ea93b1c9c7ae548f9a12119c6785479a1fe03cc90b475b844660143ad54778c962202a12d5b105812af655e88fa8c2f0054a1245058c2e141426e546b88de11946754d77864a35daa30c89d1819509629b958ca843595472841c3838603549ecd3d911d94b1603e807f188141ae03e807f186928761498a1c940f08f4503503f8c924b12311d1ab0c452bf640b8afca06f1a6c8354a95806e2a52076c60901d92ade01a90369563153481f410f821e2ada556c037156129563508aac90a3007452a45f590a217d2962c6412e892bbe2c88aeea12f01bc9624de988c65b8a540c5951501312684b8de901f2312240dc3f70806306a3b0c8210c16206c3b053df86925d3a715c56705d238aa9ecc97926dd4f46067953ea79f12643b94cefb07633bc0678d3ca7730d24bed53a9911e32ea2f9c8b725ce17cc47f53a5904260329b7c53126dd4e863a887cca03332ec1f58f148ee740643b9539f8f72562a74dc3c31d354e36a8f83f511dd4dc631287fb0dea20fa9b7c58d2a7d4da66a69351911e352a9a7c88f1a613c5e2348f168af315e40ae4b918b962e429a5c89b19714d2603d83ff02f54d1e40a8927287e54929a1c88f1f994cee2e597f529ad4cd62c1809493eb27d499b531fa9aa1d1a987c56326031d040ae4baf8c2a16345d752f799fa0fd461352e98ede4b1a973c6552b294b963df87c5147d4b8640a88111ae5308e40b8c229af70cdc1928d7aa5af0aac8bc4a93952627bc01752b9a5720f6a966c6d528853d064478f40a58f1694a4f52bd866e361295cc61105ca62aa95bc8951e7d4ab63578d5887b3205c2448e0102c233e420586b107b14aae274858d294e523a6e7cdcf1e854aa644d8c0aa54f226c60852a58e865a726e7c89b1e7909f619e827d1b9d201e2c98806a5471694a994219843209fa143c887110a183cc42421b850e086a94cc6852531258e3bd809512c538d671a9588a5432a34ac4529f8fea190c3664e079c025cc4b8c84951c0e33e294cc68b0f0149862c99260a52b16e4bef4df780fa16540854bd98b1e58820eac1d5092e05a440f85b30cb654246fb864b17b23832949d261010223964728968a51b171432e45798af21cac7e652878d121a3c3c052858b3600128dec8132ce238727d7c3f92bdd3eb6323864908713eae420881110093e862cf861d00fa03347d08a809f53033427485952b513e863c985098b3e13a4789897712f6259446a85090f5a042a7c0c6cb108d3d663ca93868ecb1d94af24d338c8e157258ec01505052c6e58e8b1b005d328607f9298900f03544034b0f8a661decabc959e930b26147ac4aff83c2198a297c5950a5d26164c28d3303c251347c04afd82c2102c8de498595fe2bf47d68fa9250a3eac3158fa1161e3ebc4098d65222206b45d0898519413e86942895b1f553e069428faa9943328446d8fa11bf23e042de91109f5b226c7d6528591323eb2940d281250a4c24156918ea50b0aa415591d8a50347cc98e82a727f549fe11f90e2a4f30b0415b97f52ed149ce057842ca4c70f241e392a6a4c318740408a00a4bf497c7e487571d25497e3aa96d69bcf4c8ca008387277117a6b238de7218617a292ed5b309a1496e0fe81f724dd493e11f9332a49b45a493e829924b9490e9218cd6a497))) (q (ReplayFast.packedGroup 6 0x2752495c48f28650ede067859107e2550c46e88e31256529c46983b72c420b4408557339f6e5ccc7af576d97e622645fa573791323292b99c89d1f6557a644c8d38a5574aac4b5556b9d7a223475c498b87de2ee22a8c53109d216344c5896b0aa123961ff808111c925b630a896ca6970334a3d88cf0166606a65fd5d1192e4d2c65f542f819a51ecb994c0f981e5cdcaf448e58c3a2394bfb413f8c3a04fa670c07d09d203345778baf1e3d262643889892ad5275627489d4827f193c09f84c5285e3382512c5311449267603e97b2898752ccbdb84c302722674bfb575b9eaa22347a945198a326132babc65902b22034a459580915713a430d865902b22034455954894ff186c0668a7eaea33254ba7c88b192d5d1646e94ceae873b1c2978ed6ae7b225c5ed573b96a2226c5a65737981e225444d8c14ab7f226c44e8c10900f201caab95beae67233cbba8c3eae5b226c65f53a9993a226464d4c27984e22646144cbda75232f444c8cbea753224c9d45475892a1dca448c789112251d44468f7c912322447bf49b79bf226dc5404cd982aa11a466c4ac7958e34fa685c0cd2e4a5cb2523cd0b148d5cb64678df6ae533dec7b4852f1a495c96c07887728f55c7e69f888d1a811d5e194875719b926764ce8172988b574464b445f87d6055c22f8c44ae33225c7905715992255866498897192922467bd88911eed3866ab0855c93730184a254091879e26e43ea405d8c42386402e8090ae275c0c65b4d358e521cb469a43738b660dca5f8c33317e151ae238946a80bb01740309450ae1316ec2b147d58b2e1f52b77c6530346278ab5dcc971d7e0f9c77f51ff83463c621fec3fd192137eeba18c9087fb3dd41fe8eb888f711f423d8cec8eab1d546fd4179810205e28bbccc92d76365a650cca105f242f48bb80f323fd328685e8ca122ed5ad65af81ad16862eb4bee8bde948f291cb5a8efe9f133e247bf45f5aa1a2f82241cd2509063bf20e3c1a30bea071aa86d6ef16bd3e26a868d24948f291c7c456b9992e31ec23e8c1e83af1da40eb4f89ad7234121dbc80d076d2d762388b5c9c4f223c7c44bf197e20cc47135703913232d2b80c6830d0a2172817c46b08e234221e2c3c5205d5bf629b9294adf7040c87e496d8c9e25b2b77c47d17855bae1728ce4a9ef0784a7b865ea85711b4a1556e397ba3d442cd8f5cadbf5b7c03d807f19355b7e5f38081169d55c6c168c3ca7db4b146df514596ee45145bc40ab85ea03acb7e80ab0b01495e92b93eca66b19e499a443b835610ea1e3c3c72ae14cd6341874c85671c5c1599334adbb484c1489204ad9b5b3484556d7a19e42d41c6910eadab4a6c95056cf8b9e214caef8882ac1f1dec04a81fb2c1d577e43e95dea7eb1aec3a253eda7ea44a428093ecad9b43d414890cead8b46648ec908b157e4752984d35f05224c22b61c0610a455aae14591d6a66b09fc00a96589c3f18943fc883e8983069470f44bf897e130499a5275802a49d2b4fc71703f635f4b2598632f0505fe00b817e8aeb15d4057569da03a410414e9004a2d345a48ea85d523bd5a6e8d78101270952366be948cad2f00640158150a5371adc94d5693a6124764148935ead231484a98568f8d6a01a603496f8ad1b1b5c18182d28e6f033490b406b8a42011cba340698da25b1c03580688a83095c2a047338e6619a439b5479ab6651e2307c60f3021596e9ae965b23ad5a269f495ff89e64ad25c6c6cb0af65112510c05d17190b161628a20a97f21dc173875aa92f2f7c03f8f52953b52fca4b867b2bfd21ee409958905f6220a38cc7190da621ec3be406980d22a72b43d0f5225a0a64845562da04641441d79048a7fb4fec3c693fcac571e4c3cf9400980f5c6c4024293a6aa4f0c14992f2970f301c5c39332980f58ac11e8c0725e558ae867823b222d4bae0dc88510c8a0672935c06520792e7eb15962d278208ec9844b95972a2e7c59d5257a4ae4fbc2819126a4af13f427f912a87070e04975838324ad0e061c0839924d558b6b16962aacff59fc98490cf04be4bcab3fd67f04a6095489556858802490c1fc8c92acff4f0412b9116ace70804867562d849208fc97949eb869227aab14c6c70d421bb4b14967c9c6358b47185665a466456c1559204acbb0aac8e9562dac5a08fc12590ceac7f2a2c678562f8d42095cb808ab6ac5b4c24895933d847a4cf2b15d33d258209549994a33abae61d444242bf857e28ca983d3f7260e0aac8eb562380b2628422d560f860e1dcab04c88f1f655746ae8888d112a32522bcc579130957ee41488631f35576631085e895f7576457d8899112630526f5c54d1bd551e6a3c91aeabdf04bc4534b1da1862c7415e4d778322060430844878ff2121a5d1cbdd112e2f7a190cd7706422e8c1918bda9aef2df46bb8daaabdb39cc44c8e8aabd32f844468bdeabcb008c04755e3860e577e2168a66a1d30c2487455c797be2eb45dc893f16850b3ec238d1c8593571c42042c58592484c162920a85930b241674105820a03fc8eb55d997c22f7c4458bdcaba332444478cb6ab57011cb8152c793b20f6a4b8c09d12e11d6e364875a817f4b1c2ff9654817702ec00180bea9df039cad594eeab9f3db46488f77127e3ae2ae5c1eb2c2d303e5ed8c0f111e3032ae3c83f102e1032ae0d5352d11) (q (ReplayFast.packedGroup 6 0x191c59882f9089e5eec50d84b9129a22dc0e2846b148207a44a1867f2bed11ae66c80cd15f250d4588402795d22a94116868d063e00ac00c802700421194532846b159a5fec2448b311526113c44c8b2d2e6229041fa8155106e12e458d894d116e608cc128b1101965e7450d446b95d20c7c22081a3271a5c845204465805600642b7422d83f607f422e8435045a2a945748acd10b6118c55a941d14c908b600d81fb03fa117421a86930d1e00ac00c80270d02119455c847708fa2aac527822d02d25ffc40b947f082911960fd81fd08ba10d4237847108d611945428a4b09262a9a2e6c5cd15490e0e0fb81fd07030e041c1468d83f607dcbb78e3a8cff1a4c34088048b9b223c551456f8962078466044bf92ce61a4521827a836b3b8475c814b111e3b8a0a5cb03029653fc5d8414b8c565c848888a09289a31ac75c858b19f6052c0aa845d036a3b0c30e807d097a032c729848f092a3aac5df89a107d650a225ec155304a5dcc47584b72a3106d63158a0919f65c8463581551d7244442c588132872239c7698ecb019a14c4aac88571d565f0c770414b83d231ac77081b502962efc1f584bd1d56111420693ba897b3c04581414b836a3b840f58bb102960814755414b8036052c54f844511323b7cae483e1257a12e20dac46d08c6394c75589d11605052e0a5845d1d7206d477184bd03c207ac67d8bb108da11a42318e53177e3aac3f697cd03565dac0ae8ee10ef626fc13b966b08a20cc439b8ed2897b3ae4a268ee111323b7a0dac46f08d611c47298bbf092633ea0a5c14b12a230b44a688b7096233ecb908c6b2a3e60940aa819f036a07ac75c8bb1019a3b4ca1c8ec30c3a4d246c244b183c258920a5ceb902965c84635414b82722544616894f2876253445b84b11762052c0f08cfb02aa609462880cd2c8d052e5d8816f027255b4abd8ec3029601f485f84b302e512c60f587052c2e61f47618ecb0bb23b6a193c6792c8908763f6815c8407006c0fd95e683db59341464199a1de4ce412992ca812b0a9c96a402d803606dc0dd81492879006e00d802d012a12c2016c02d15cd025604a945f012a16bc8d5876f15fe2932016c095005a236c00d821d15c500b600d856f15c500a60d281e1036d008e22e820308e5006e04a862b2caa008c00d80950d1a19fc2d8862b14ee12fc8d5874510262e5ca4c8e2102261a1c1464023977a025200dc095177a006cb908a2f14ea28e200dc695289a078404a80232e4200b44098e1302da613c609832713de44442c585cd2a1e18acb2a81ed097a3994bda91bd003627ec5698a5115ce2b5403e80cb0e4e42b200dc01b005a00a40118a0d11362bb472081991433032cbb94a0d9136286234ac1ed0d2a2bac4468ae68d2b294c0f6ca0d097a025473297b515e201f456f972103da27bc193944d03c2444452d858b019611b4bb941ed812a18ac34a867f16462c9c40981ed28ea3812591c88f16454eb627e91349ccb5c8400d95e499d73c7c78c84c51e352e165c28ceb1cd611c47324b85970a11b4b684b859a2e11bc686446188c611846794a43989e581a49ac857035656dc21e848f170912462448a431269075e0f0849103ad1dae9d68e8b0ed658fa9d6d3ad16ce352c06795dea75b032c545876b18194d160fd93aca6331e343c9940aa5174d1411e9148a40f481c07a80fd2391481e911810322b145f63cd87a72821425e84b93192a362e2a8b1d16322a60ab4903516385520a9c8b15171a2e20aa4153917ca2e345c4156928a950752545415253a7da2e0a7c0c7f910b10e069348381072a0dfc9294815902a3e02a32d465223d37ae3528deaaef344341c390ccac8f3b4ca1c8ec28583591c1605773aee660921eac31f1c7d05961ea816498b33164ae2559392fa31425ecc0cd17b11d060dc87412b25541ea838282aa131964a8496f49f573eac423571d8b7a025a58ecb1d2e3958a640a862f306557562cf95d486ef05542c8947b2f8a23742f6817a82ff05fc1bb514f90d2453aa9cc55b058122ae06688aa845f08c411786852a7156a6ad48b80856f590cc1a804b056d0e36981838d2755580e1bc85ea9b0336046c38edf0dd23b120cdc37519b6066c7ecc01f1fb1577e3b58d3eabab0cecaea554186760ca46b84a0180fe2802971d2e30241543640a9540a84b180440c9636890352eca1241d78902075cb0145058b1a1412084c58f02114d2e2c8934a96bb2d74a864bf1850a2fc23aac7890ea956e611f9628aad30c1caef54e389fe55a248cd779123127562c689d4971b0c245c6438187260e0297bc03325ed49aeadc94ba943b1a9c50e4879ab7621e270fc30124d520464088e1e890f204424353478c0e4d1a3f2c71d0fc917ce0d185f2a5271874949520d84964832818c81529c528ae14c8a2a84fb03c413e499f849640c215dc2cb0575216e220899e8b43015c2d0427990b609e2bc1d60d2ee24b6a403c0d5100d56063ac8cdca9f753ec3264f4591323d129d1c6d70f9d11ee232847aa4cf499c9cb85d52745277623a89dca8eb51d4c27809490e3194c43845f182ae20342f846359e3a1556ac08ef682130cd405980cd0a6204242aa88cf0c6a619ab94c89b14b150cea198f528bf311fc2fc45198a3257126c8c4631b2150ce5ef972919291416262861509d214124eac4c50c9e) (ReplayFast.packedGroup 6 0x18cc205832b2f4e562c3af8cf9128e16ac0cd92b899031c741404c5d8d7619b25a6c5bb169930ee35d8d5c984b1a94a9d4b4d8ac6157435d85350cd92946c568562946f1a7c280920c945f06ac51744678c4a4cea0a5ccb71922052c61281e1289a5c0a0a5cc9102962d340f5944d2e25052e0da814b18ba032c648846d28a6574465c8cb7089e119c5df82051902068c72283f31875052e64895d1197232dc51b8899196a274464081a308c611140a58921177e613c5288cab07c2033461d83371c89358e1fc8daa86d70c6c18e8b2105610a16142836a8d270a14349415da6a605722bcc2850af112fe14284be9abb0a14a814457850a115a2e6c2850b9907b614281ec926b0a1449a4747850a1d1a69ac2852f050b06160815c963b2c740ae4a93952605720ebc28503ad2a0e1428a8299f758740ae47418e82057266cd61b02b90ade15b815c98d754e40ae4c51a5c60572240c48102b9304e1429334980f4ee40ae4c05850a378a5d8d6fd02b92a761428a9c94670a145194ba1850a4baa0d7c285035d2e5e142957296730a1459c4a3b947605725c7d3df02b9297652e815c94b7296c0ae4b6b850a4c7a0bec28502f90866142821896634a540ae42bd857a0572596c285233d2ca61428e10964f0a148194b23850a30120d8c28503612c8614293f896370a1471b432f850a0cba588c2852ee1293e527815c961b0a147054aa1850a2a8257cc2852de12bd6142987495e30a14c3445a78b4e0572576d88302b91c86142872095d70a14a9349bb93760572574c28528cd2b9e142965895cb0a14bc04ae3850a5d5256fc2852e152b7614296f295af0a14b744ad5850a5bfa569c2852cd51da61428768959b0a14b054123850a048a4b3c28512cd1cee39d815c856b0ad40ae42af855e0572158c2b102b909c6138815c84eb09d40ae426f84de0572564c28529810d3e142834e84f70a1413d4353850a0d4a39cc73902b90d261a4815c868f0d1c0ae474b850a1d2a3a6c2850e990a06142828084ff0a1413f47438e86057239fc73f02b90676142819c84e709cc0ae4ac38cae203c0ab8b6b18a129ee53d927902b92ae660794ff1005146665b807d1f2d0d46142835088cf119c28c48ef88c623bc47f4ab589125d72555c92710892a9e2588a4695472a8c150828921092a965a08c3500fe31f2551caa3210d0dae38188e706d52a8e14a90f0953f5b7cab84a97a78620b49fd4a91952e2a4415082a323da47ec2ea916e9523499c1568a9095335294a444a97ae5e45a4152927d27e21754a0144918e3a1a5a00dc01b09212a4e00d934482cb006c0b240e1803603821b9c01b06e52a3600d96d4950b006cb4f4a778036523253ac01b2c9529b600d92c682c7006c0b14a6580364a823b0c01b0ec1298600d93ce94bb006c9704a5b80364a9252cc01b268d249e00d892694a7006c83f47e580361f923b2c01b0ec91dce00d877294a3006c6e64a4f803635ca526c01b171d037e00d80de92a7006c4a9432b80360caa525c01b1cbd292600d8f0e9487006c6b14a4180362e82044c01b011128f600d984a9473006c6ae4a2f8036584a516c01b2be9276600d89d8944f006cae4477180361dc250ac01b1af9283600d8a8c93f7006ca5549ef803650f24dfc01b287d256600d94408d2f006c34b402f803600ba4a1c2a91286448411d90ec9287094c11e933690b7216c12a924e90b74b0412492f28adf4c1c2b782a9055a46323f6d39d270e0ab48db4747a66a18f239bd3bf278a4ef4979911712b24cca1fdd20324520e8491043e587ca0fec77d46938d26057234ac2a9055a4612349c2bf2cd64b6a347d24907ca0fcc1fc8c728d1313e437f447b88f65fbc693468188a611346d7467f8d6e60f2200c401248636b2003cdf1000d173600d8de30e8e1a3c38892a08aef02b40db456fa6360a9c8f84493a2e24a22116cd35045911de280899e88cb1a2c603976287070c04090422d9a961cac69c402b83563cf2013d331272e2afc9ce4021804e00acb90822d0042289c551846514922a5c222868d063e36441ff8a6c8057215cc044021804e008442b972108ee513c3108a09045a07ec0fb868d057e0c7c3e1802b0706226c561846b146d0e0e51e846b159100aeb948a6080435c8423b86211412513cabd81fb03ee00840d9868d189e0afc2ab87c32675008623b944f0d2600ac0108edd2e46204c94e9589092651441c183c302d90e0e0fb81fd0705124e34480210aee143427b422d845a27dc0139721145a15bc2498813222219fc340862b1ad216bc2e646818d1e07ec0fb86810e8a0afa33fc62b0b6616942e6cad1136e2b5a249d72115c22a640fd81f715ca11dca27868d112e124a2b7c02b003215bc527422d953200ac00c81eb30fa19fc660925a804f1a34013822d2e422a640fd81f715ca11dc446944f092711bc56e4383870649a223bc6930d022014b4b925a845b1a340138465045a11dc44a8a5888ef11dc4498a5c88ef07ec0fb911108df1f0c15f422d8b9a009c116846f111e5c8451e446f87ea224c4478d651ad228545948af5177a37e4586422d845a009a235c3f508823642116c88f112a2c82013c22d0d1a00ac00c80270ade2ad45748aa503fa11ac566849f10b511ae55a8a6502b22a9457483e3063e07ec0fb802b03fa06ac4da98090946)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44442c58bbd1372287c0aa8471111e28d4528861d00fa12f40658e851dae0fd40bd88dd185a22dc4a889a11e6e29fc1a48a8984da0ada53fc331089a12e2528cbbd1ad23e4251ad1110b1626e450f815508e22e4cae1947b0bda23749a4888f1ad236f250fc9b908e2223c6b48d652e4221cc00d8cbd16a2329c64e8bbd0b3650bc65749b9911e00a4b908c29143e26e430e8893111e35a46b280292e42006c5b38d391a9e351403e8bbd1a7e33fc1fa84c3146a02cc22691c3211620d402e4a35911e35940148b67146a0cdc6694a35911e359401488931a9e2ef469f89b916ce5c842748d692b0233c41a4809700fa18747f090ff095245d48809643091204e45618d08943f26e44478d650052006c5b38d39128a33fa4dcc88f1ad200a469749b5975e03d44b648f78182032c47b495999de2ff45b280d5174910c6057843085835c8cbbd94bb25b60b0247bc5af177a236c2c3876f11ed220e44c8bfe8fc701f489d47d791163d423a0c23f21cd1cf609596fb21111cde8e193bf0202445a38dc533137116e607885b92c7d185e22884531d75180e1468ae52c1916e654597068b4f22645a742a38e36316c60c401b9aae18b400d406d80da00ba00dc5b91aae18a4310801b29722944987401b958210542d385b915821f5c57f8617003609dc0d587411aae17fc97495cb0c52025c31088830546039c1fdd53503710a8e0b08801162a11341fd93c7222e4efc07d8c42803716e456085a70fae2bfc30b81ab0e82355c31495cb0c42180c30085ff0a7e105401081b92c1a0afc39e87c10f6e006c3f182a305e604cc36e895885471054161809702c226d40a882f3009a1cdc441844d08a20a8a441c1611002025c3f58e072249185e56095cb0b4e1f5c6ab86290bfe4ba47028741012e18842dc86171a6a220c58887c125a65b347038a1f1b765a64281810123b1287e57d807b1979220e2af8967143d1f5e980834914691d066ab85ff0b4e4ba431495cb0c421804560876d2bae5e9c04c88810fae104c22e88531002405c44187410ae1220e5da8bad0f0f22645d947418826025c4008161202e29fc3a087871d6e31942028cf68f0f111444c946f222d1d067dc8ea28b4f355c31495cb012e18843008ac10b7238642d38b3126022ec43a086470a6a158c026970f2972627c27282bf0f8e19e41418787040a220c2098231151217ac0b085712cce425c925975f2bf6218c62185951dad3866ae58d570c4218a42fe85b9069e185c528819d2c19385636893a29c2736646de84451b4938466d28cc901de36a2705cc3f19a614bc6e54a51b1722942703d4d922cd0a4e1498e07259e0aa49ac4e07851e0a5c97e42a385463af253fced71d7a33fc7638ee514fe3a7a702ce052866110c68a8bcf1e86321479b852f1e553816228844b1e3a3c8c6868bc31e3214bc63d4e01812e4ef488b93c72a8e49c2151cee511263ba214fc29f2036407c151901c853f0a7c14d82a9208d0a7e82e829f20813616813902910da408a335c6430c823614335905a9bcb4054432914e9baf3d842cd8f549b0f26142cd8f4c99af3d7c2cd8f529923481c8d6921501ee4de258bcf531ebe2c2c5ef8daf292e2c5a42dd4371fb2188a071c0bf1922508c2d780e30152590c42d97bb01ca592466b4c918b5e02fc07180a92c92216c648868703565eec0dc80e519af513ca9a4c918b0262fc2ff8a6a965b1c840ce8605165905e6a90858281c7038c2d781790cb923de47b889311323a4a47bce8f111e3a420bcc5af11b644443168cbd11b616bc42d944b0b064444314862128be192457d81b9027232440bc8b2b19ae22646ec8f9f11ee3f5266bcf9d21723f4a0bcc893111e353c7cd8fb71fa237540aa81789923100c1ff89439baa223c6eb485b8b5e2bfa3e6c07f250902fe2d7876f017e161a3b0d54b037115c66c38d89113235fa207d66710b6103c4a1824b04be4afa207c9432cce433412490c482c3100466b4143a19a0a6c87e40bf85de02fcaf040dd9b4a166c6d340bf8ede0bbc06e85af0f9a1c5c35780bf0e9903765de80dc81c717fc2d7865c81bb09b41778301060a1dbc2d781fb01ba15c4071865d082a050a071c5af0e7e1d84316816107be32446f88a4f2a52483caf040dd84da236c0718a4705de0c1406e876f0ae24c04a1c873f0b5e513c20784df0cba18b491e8097238a44649e58b2f2791161ea9085869bc704441aa4dcd80ae0d1470a4d85a0ea19326becfe30c9933e6822864c89231b2c2484401ad0a1002399c73319f226ca4dcce1900b626e24e9c7d5119e22dca5389d29ae734141028d0c9ac71e1443c422f879608ba21bc4fd007a1a7c2a384369abb06b45e984c517a9269e50a98628ddb140427e911c8417209435087890ff2293c361950d09ea1bb470d89a711ea082ca099414849b09348834633803e004c2ef88010c66054267cc8c7017532e623d8b84996f5af4a0a4cb59ac6052a524d0eb1492095c96c4cab87720f0c4b9929f14b532469d285d119d10c661888de4862f103418b8318862b1b2c36883149493097487549d5ab7610322d5c0ff22d50c5e1e0831688171034ac5419b8eda2922044c8130c6600847038e3502c2102c7008cf903361d7c04485ab28e125d601a9082928f13744ea897510c6553a195d8b90ac1066e40f81610042) (ReplayFast.packedGroup 6 0x38244368e1b1bd6400470c8ffa9c37412c8128e19883e0ebc7784e09a0e237ac8064e05a00637ac82948458c0e18241ed85fd108a41c4829904b204a41b443683af105a3c526e1c6070bfa211482b906120a2416c80290230a9a20b41248dc29c070a5c14a900a9bd700f42a68a2b1561377e6b6854d1b7741c443690569adb4014436900c9aaf19140dc86050bfa012cc4085d10b96012c0a88645030e06da6aac0a11bd530660058c19200a0a247ff4c19852a0a2c8204b4f969e0a5460c4a1194225a725c7d1d105160a849ad4b59a3a20a248d24b15a3522e3c8ec4a119ffe0a6c7fc42d385e20b4a415cb1516b20a9c508882b105e4c82685d385054e4b7a1cdc39b026634062f58278986b0a6c8c54c33a6ba5aac9c24c17a4de09e223acc35186611d460b4a018d0619e45004a4584be29121cdc39b04f133fe04a967f19fe09541478c1899ff33fc14a8b4f04be420267fcc1904be431a5a7cb4f238533f698a91e5054e4fa267ac5b915162d9a673c7a10f2a2eda669c50309fe47aa65ed3c30532470a376c5030dda4f4a09bc13706f9102e8e5878b239d0cae390840b065528063128a0084f706dcb1e81a904f531c662d8ac898db28840474c63a786092499f4c5b809606ea57acaf50c9901b630486050ba201b262ad3fb225a097c9e14c53a3e20a549b54bb1adba2ec2621cc4323520ab49b64c43852e0a548f94c1ba6ae4f0414a91ca9757221c30086608d2b1a54a7c4095ad26025414a8baa98334b3c8d082a726a92fbe8c8823b23392ede8fc9401054e4c8a5d9ce031a82033c6794bb1a2aa454c147915a97570a3c8c74b6f8e4210b45784b5996b247dc41591ca96b320a46ef484996de2d62413c849104e15425ccc4572ea511be2378e3e97271c5c35d874c971f0a248db4b8da39a473c8ac91c721122a548e44b6fa50220bc34ac695239a0a9c97e4b59a502595c41794f2969f46841479184962b2fbc9e08829278d2bc63908af1283209ea37dcc050df5297e7588cf718ca2eb45408eb4812b02548d44659a2c65992205d27502f909e6044801b1d66102c3158279162a03c40148bbd2222256c67b95331ad23ad42c58c650cb23ac40aa84e90c3a26dcaa48a5f10123552205cb1501123aec2058eb5005233dcb908d6918ca14bc758440b8112236c75f8ebb11163af213ccb1501e20224010801b00525c847598cf71ad23194758815500fa166c30e840b1d6a0334629852f1bf213a40778baf11261b7c75d83e114be2bbc09c8eb708ba20443158e09033e3a8c76882790d2d102e6b497210b5e1dbc32e80050b0e17fcbe8840a962b35940448bac95db02a40be4a3b8692122451d8b8f04522bb407347879dae1114754408981122c546b28029011212dc6808bb712b618ac5de911118e23b642de8ec91bf226dc1f588171d4107961ff81e48817016c3b0408981125c846b288db005235a42058787113231b23c3c0892e42359446d80291ad2102c3c3889919f91e1e04497211aca236c0148d690816006c3c38b4f1daa3b3476297c31bf23ab4102923c969f02246b2972111b600a46b48899081731bc5da8cff2e863b92044c02101125c846b288db005235a41628c6f176a3b5c67f8ec707c237e2044c08900420f84162c8130c56444452088468113102c04497a7040a2bfc6b29111005235a42c582c518c633d45d58ea502aa35b40659788858b102c04482052f4e2bfc315802122222904ac592af14860f046b280291df235a4a26953111b603ac222884f058a56244298e95169e0c7c3e184b9129a254449c8c2d057e09842139791034604e45ac8c1b184205ca5a7c99b28f22dba162c75f0f6a1ef45288b1d15aa0b12521c8130eca326433d96710d7e1ef4528440bae4200845a78aff0eda290c315840a969f00a44098b4f30c61034315939f22212d3e1618021093610345134b3188a2110c75741df83be58c257fce4b15fe2e645a78b311ca92d3e44e8d6503692cc657f8b9903d6615c5984aff95fe00a46734aff9c965c8462a8b4f1c9e2bfc0da84b71ad2396472688db1cae3944be180cd0a5e39244498f071ca92bfe57f8e4a969f392c0148ce701e2006c77681b52e42239c62a8e4d02aa227403e8e5513a618aca104b31836a2bfe44d8e56897f09ec0d4801d004200b425f81b895570a44ac74089840a0222500c0211555119633d84648b27164c5004ac390265092455c59511552b0662d953c956b61fc71f4a51acde086a51bc037146d28d60b58ab4805b07a40164a3380863e0a248c1fb092127c63dc8b8c8fc30efc3f0443989125fec4df843904f20dbc34b465583fa1f7c34b44c38c3a130a2a8c6550aa111f6ae59732835f02a40d741c788fa071a4dac8192d9d261e3b68a3292df164c94945538b2213144da80ff01f24aac2a9489f930e27c44c3896f1302529c262864f113e03cc9b749b981aa224a47bc6bb0d6a1f1a449d3d9304912de25b89b9143e11c4449888f1ad2359400d8c111f363edc30e807d0b362e4c25e88f71f8912de4478d65096e2ed450f8d691aca12dc4478be90c3a2ef45ff801b17ea26e40aa847107ea28d45e781ab037204e4a6795fd11ba18e4a538d8310ea137251ac1552aea23ac61681e5170112de888858b177a287c4dc888f1ad2006c51a8f871f4a342c25b8df8946b)) (q (ReplayFast.packedGroup 6 0x82e03d809083b711146c8419ba222006c46d881300422904957819b10ae3c040d5820530725e2c3af87bd2c2a52bc21e927303b628fa0cdc021058a5c84409819b319602620cdc021058a18ac8888a41255e2824521849b0782066c25f83d504c2275c6b49721012e117446d80eb0fce0f8413c858b00361e24412820b063e1ef4ac4887910962d84bc8801d027213dc36184270b4e1744703844f08823cac8358bce8ba341f484c909b2b7242aa2d3ccf5089e54ca213c097084e154425c894f12520ea42d390e5047e44aa2d3d62f2679154604b80eb2a66381c8514427884e253425c9533199230dc6d48da711263692213c8b71272529c2a884271b32366c6ce94a31add109e213863b0346330c66593d1199915461128b552dea2dca105c021058a18ac8888a41255e2824521849b07820ee40cd84bf07aa275c6b49721012e0f0c46d80eb04f2006c3c48813147e266c39c96712f161ed4c328a7710a65e44c189505041651e45c08b7516aa02245b9420b812e266c0758551070e082c9db911326e6487c16b8b948aa3025c07585512132432425a95328aa32e547038983089e110471c43d58e460abc74a868b1639066e888881303362ad41468e3f009660820cdd1110042290495787bd0f8656244298e95057d022611289a111d630b444c81550112302c6b48be703ca2dfa044c621088a213c23181a3044a2684474893b084e09844098ffd289e02240cd801b1ad209e4aec83d508d5066e0da832108d5022601089a111d2242c222884f28ea0224490846b177e0c7c3b6801b1482066c3e48bbb0fce1c944384089811206d2273c4991136279c5b198cb0589132e1098c1487cf2d9c1edc89916c908965a18b510b4e2d0c1098b53044a2d444e8862b1682282459a8b3d12422cfcbd383e6844b08940e1c02916862cd459d84cb0036236c6b48b4716922b045a2936f038625ec0d188f116822d5c1ed44cbae762d0a1f3c89b02950f6e1028b3e87b3006c0a5422596a6084e4398c0f042612dc00d8bd517be0894a2785af0b7a2f5c5e985312e4200a45a18b5f04f20f6c1ec8b9d2a66121444943db896e2f4c5a1861d16be006c5ea8653109a18ac4398bc30bea24bc22495091772205c5c894d91fd90f6625b8225289e16f45e9972116861874109827900522d7c5ef89f7035606e409c83d90c720f6c5dc83e730150f6e13c944f0b7a16bc315881717223e049b894d90ec63fb42298a3a87b30894a2785bd003612dc0d581b902725c845a1802916be0554109827917a616bc5eb8bdf13ee0f649b8805d20f21fe43b183db177228ec5ba95d929b2114cb3943db82aa187440783e71b065d121ecc61d1012205c6c18bb911ba5772112c213222206b425b8bdf00362f5410985af0b7a2f5c5e98d5d128e21d43ac8b9d070a08940148b5e875f194c56c4225835a2f7c512822517850e1630a85c70ca6360c2a8898114f908960ac815517720f645a1421390e62bea070ca1701c2282c44d89f881c3038450789f90976006c4ad8bbd1ad200a44ff89e5140627f44f4815511ca27b2070c9f91132285a058c6450372172c6ab94b904260e143208561130a0ebc2fe80b1023a025c0c386608163012c2e58d5729723814109838507b619042b08985075e07dc2e88225023e171405880e106a902c632083850b96355ca5c8561042626141d78e0507b617140fb86050b120f7405882af05e20d4a1eec2f706a90f6e2e586410ac226141d786430c0e17f43de87c51102211c2e58b09096e3f5444c8fd2875f139c803900b0a8a40221c2c2b515ca0512109c14504262b9415a40b18c8a190405842139c0a07dc2e785cb0ba2181c3048213028a012c0a8977f06f208940c38385042a10ac1ee43858c8a190c320843b079613cc058c0b100d9089632281b68427084c3228225001606e4c2182ae844b41748268e0520aa172c6ab94b920de19042b086450c86098420f843d096633aa109c6410b96355ca5c85611c0a19143218213042a002c21e8e03028a594411280a1070a1c3482b904b20a636ec20f837f2db10e16b2882150016381401e854d119241448249061070a3b3c4319060844b172c6ab94b90449084e26586410b96355ca5c85610c8a190c1d782af001610f40ed8213044b401c80290011ada107cbd642138c861914157843d0016181c3048e0507b619042e58d5729721584109822520ae386c82942258c0e18241ed803d0a9a2324b168f088427190c32282af087a172c6ab94b91c0a002c6aa80a11bbe361410980331b762324335822520a119ae0198645055e002c6ab850109fe2324335905920be1f14ab243af828a181c3048e0507b619042e58d57297215847048e191c422b341d78845055a415c830854d070a3a5a422c5cb1aae52e48038d6d1e12131478244cb828a19042e58d5729721584c218e05108a59442e58d572972191432182af001610f46aa84cb098a309446490011ada107c7984c25aca2172c6ab94b930e2370a464c0a12936230446494b511625b04612841f10da413a422d6510b96355ca5c905730e22112710d003055a414270cd049055a4002704d023055a3fea702c6450b9617440a2804b02a206240db4e039c06417414c90049bd73bf41f88c948427084c7fb4d559bd6415c6aa90049bd7181c30483db1c0a) (q (ReplayFast.packedGroup 6 0x18ac0cd96552379003eb90862b03360084031833f06ca064c1b391bd11ce04c441c865d102659c4a7f8239012e0bfc007840d1336065c10281d52a4a3784bc8842702720c420cbc097064206d46e88197089e43fa188c31116ee2d545b98b79100e2db2188d4791136384c8ba80ef1b950bfe31588132ce20084c6587728473025c0e7899b24c65df417f8772839f204c6d58c371b4a2dd46d48757136e35c45308cc882630d940c9836704c20cfc315865d0b165134409967129fe018c3f380210336211c513845d1c5a0c442e2853f18d6155cab4842d2b122a3432586d10d9a054c0e797210372025c09c8375047251d40988e072a6642bc84f879b064104c604b8405067204c45bb8b5516e62de45b6880716f90ce604b842707ea0f5419c442782960fbe44d8c3e86730ce422092f324ba4ef211cd4ff012e0084513845d0c56204c42386df0cba162c0cd849b047210141f7868f06721104485947919c62dc2202cb87096a12cc96c941b26550fbeac48021144e53fc0988b7309ce2e02098d4790b4e12cc96c921502624cac87e897526ed08e604b8e07047230dc6d28b7519922a046d442398472101421383ef177e3bdc77a8d050676274a213c14b0676109a202c98b04490c460108a270c56204c42388e7147a02bcaf195888327018c0c996512f21064e0108193144e11743158813108e0cfca26865d2ce253fc03187e7033656243fa87112af21e0432a89d114961264a3a8311237a239ca0b81b30b9a06d420288708b9b5134010862b1026211c3fa80632b121c440cd878113a2292c51384990cba0cfcb3891bd282e06cc473819f062251d432a845d0dbe53fc3f38845080a1d7cb908a5e880b51e431581cb2e4210142e6839506fe01f485848458c56066c8de88e70042289c22e881329fe018c3f3884510e35c840d68405044a0fd4ae3419380c6064c3fc8e94908b2ed444d8bac901f31bc44d8c648b9b173424ac44f092913de0aa95933049072e0e58f5308923c620e5c44f08823caa0c9d44d0c561974031853d067e0d9440996710042066c8de983111ce1cec2ab868510a6193453287812056067c0e5831128ea11740c984f70026328a202c4050cd651e440785cd02aa055c682480f889e5fa485d466b844a05540ab8b5a832727441f094ff00c61f9c0cd88130c5618440c98153080a06d4335875f0ec7226c5da475fa8f2226c3c391751f523b1a335d6b519ee319475889b71d69101620296b528f217343358d251ed226dc7a9466b906e112478f45cd992a307c639892118f5101620283d5044a052ca3c889b092b11046424405835a51e422784411e750f5641b894916ce45d4a3c433f80c6172c2e7983704a218ac0318021067e20542e788132ce2258c388836506ce19142e59721081a0814bde828286cb18ac4099671033617320c1ca112d3a0a84153901a818f031c5284131a6fe12d49e24063a9fe018a063c71d0e22086a031d72103060d9495788130c56018c202820518e9018e0c18365255e066c438862b0cba513442a88570c96190c0c1836529ba4abc010819b10fa018c06388751191031e8de86af16d638f465586cd039e126a031d4dd10fa1174315865d0b16215c325864307aa060c1b283e1255e1b7c0cd8499092a031c8de8e3d2caa06e436681390262054c03183391e3a31ec5e1866b1e310ce604b85d10b4e2f2c19c8b728b4f12d4ad940c7812e203c2d380c71bca3cfcb5f88e08b4f025c42243d583060d949578417080a5c841ea440583364a74ac494eb1536559433d821b060e29421eac62b0cba162ca26864b0c86105c0c1836529ba0f8495786df0042066c409887108ba23fc8de86af16d6156c71e9655195652cc3668153039e126c0dc81390262018c3af8e0707aa169c2028225067630da202c4051b522dd43358da48ebf1174315865d0b160d9404b818329ba0f8495786df0336204c485876328f212d43af490b82962cdc31d48ff8336008495783650306105c3218855289a18ac438887d29ba21d4c6588c889cf1254425819b088a139c44d89dd177d2326528849b0d6a3a6a43ac499039e294436686b514c921c664c8a9b2aca28fa422c80f29b2379479240c7aa7e41ac063480f990a2a946f247e58c7232720c1c62b03364abc162865d06ca191c1aa81830d661ad440996710ac217143bd888705da0afa3b1d4dd07c21d8a0c1d4dd255e0d94010819b102618ac4a986ff06aa1fd43678e0d289a060cc654763835a18640bb88dd116e23fc2738b668ebf1b0c3af8d7511ba30b445b895111fe12e42228d3e8ebf36d46948de91f151b0e33586c302e62374abf8d2b113634ba361cc2100f6076c6de466b80fa29ba31dc225029619ac44d8c9d0c7632ba335c89b185118ee4e9889b0c7301fc61f45d18ba208940a58c7d183a31fc55289d28ba317445e58bc516e625bc5e345d18c7217446878cc712de344231ccf3711363cca2e8c0ef28f603346cc88cf0a49169e2d38d0d1e3a2f0c63d89b71e31169e70383d50b4e2d0c2028b748b4f109c2028e10884f322460f89d3191910160b988dd116e5bd468c896f1a390f565ed8d21029636ac2028f6c86cb4abc010819b147a0b14409819b255e1bdc3798021147a254c53283650c56239c8de828c86cb0c1ca2287e501520d92162c87b06a9) (ReplayFast.packedGroup 6 0x25c06e840f0f9a16547ab440f9e9216447a5433f8696006c1a482bf0f821f0c88897211ad24b4c04b833f0906037219fc349057e1f0c8889721067e5e9c207834b1ad2025c96987c1003612dc2138483882a33fa19fc413247a0cfa213cdc50b3636fa207c3492e420d2c6b48097057e1f0c96987c1012a444400d8225081e109c19f8cff08062dfa213d7211631103e06e96e30dd62f4a1f4d095055242021ead18723a646648eb91dd0f861f1443b9281047e36c21cdc62b108d059e3e1816706910806014820086cb011c04b808f0b7a18a4b614339af22531a149c4831efd08e61cd960304f108061ea82930692080415f8339067d08061ea82930472006c1b282010d320d2c1a4878905e20bbc17580bf07d21f0494d86b7067220ac20784a50b9a109c97c82a7239117367e284511ecd12965ee84511821109e00d85911a0e12dc7ae440f85d64efc5cf842687d31a542b783e50cb2103c25285cd2332461c11d83e88b9b03dc155854931224c32252cbb7267e4c2c2b3823b0f55103e252840f055a03dcb738bb6881f129420782a9176e2fbc2b387aa881f45fc8c983b12e190fdea0193f323be27049b243d58692080435a86bf0d760a4c11c88f710820bc434d42938472592432e862b082508e651185af0b7a1f143e1820106960d2411c86bf05260bbc17583d504f21f0c1fb869487ab21241ea89431262103a1eacf671a462f740668658847316f43e287c3040219f433c834b06921e241ea88230c760b0c11c82ef05d61a54c5c80b10b9a011c04980970c5a28821b2c2010692117417682fb14460d942e8829307aa1a6e11c863bae4248f2149c6bf05265c8434782788ba308041a487c70dea1ad4149964924790d9610083490d760ce41b24201ae4208022d3c24b25750e0622681528403080491e84130ba21f0c2d3834b069218ec34d871707011a6e19f8c1b31722be429386810dda381c2288dbd193a01ec5f44681a1120a54879463b8036513c3a68b990e2e0cfcc5c8af915ca149c70045d18b4e0d24161878904720bbc175869531722be42e6c5d10b9a4ccc9e0965f222e2afc9de45d1a39a4cdc91393e122424f5c0798a368b9b0ab48449197239626648e345a786960d243e087bb0f8a08e40fd82ed05de1d9434a98b915f22e342d382ad0e6e2bea2d3d3dd2242040457d45738ae64ca411e90fa8ae7095c11f90de89cf139c9a0823d2269139e12b8740893343b411f9148880b1014989445f85de0afa100c20112b61032202d2c304964342100c405298a0802213c2c30f120bc417782eb278a488499980591c5657e438493c10f824f0a100c34904f2614c10087c30d2908069df92f904021a02202c27907ef256c34743e9a3324774ad791da87cb33f41f282ad055246221f2d65d26050f8e4b394fa87ab1f14420438180361d3219cc7c322220ce206ec0dd16e90ce619c827886cb0cfc17693bb238a0a9c97a433f969e4b5a19cc33907e60fdc1f18d9286730f946d683e91b150a1e04b8e070009097e1098be08493092412f90c482cf1f141a597a70eda0afc17682ef05d6261c0b38c990cb20a1c2de8bab25e24824424840f19a237240668b7e858b4b2498e824b21b108e611c82c505320ab49aa42c5a3420a5c65e4239a6b2473414a93c2846f1a7c34e869b281d066e33e9636826b2264b8c41319982069c0db4063a2ae456c1449154801f003c03180210336204c3159111289a04d4b2a8131287208dc7738847144e619427982390eea15ccab49523057d08de0079721033653fc19c8134811720dc045815500fa346209ac135001e53fc031819b058a214c74a9831046e003ca7f819b06430d54188c2f1057d08de09a972100c6562442988051dce0cfc40998cb110d073e3cf87931bcd054e2299818826b08dc888858b0c562824b90800f063e53fc03180210336204c2e58ffd0ff20c4444398632b1229941b2845d0c9629344239031037201743688e9506aa054c09a81392b761a3c19081cf1c0e5de45c343218ba2110431d8ce311de2e1c6624311801e53fc03180210336292c1aa4237801e53fc010819b102608dc7fe8311141a0b12188c237289a003c4098321062213c4443958909e644f2190c19b00c608dc0da87f90b965134888858b0c562824b90800f063e53fc010881306ca211c5139629102a40c436f87f50da2117474a83552fb25a440a98a5f2b765e441908139101e17443b186c31d821e1c22f8e9886cb066ca7f800f2e420d5420687772b750c86190836502960fbc2598b8686cb0ffc1f58cc51b1e26dc6c64321844a0ffc1f58b70846f018c4f98063046e19e4c52423786425c841b28237081a18ac504800f00423b9c5138a0d10f6126a11bc19b046d0d96315800f00c60084409833f2b7651d417896710d7e0afa19fc00f29fe066c1aa4321a89a44443159721001e53fc0cd88132caa0c8444384f304720ce6206984f06a90c8600794ff03361dec1aa431180c600844098ffd0ff21dc20eac38124d1003e00781d5147d0bfe54787ad22f908e6ac4864729fe00840cd88130c563b9c4238a4d14ca1b3c9d841d580c60754ac488531d290756031862b0d7e1974007802103aa1dc43bd8573136a0a320eac0630d7e003c0cd828d2c1e4a6474a4197a43621a490b419390d2445a007c00f0263)))) (q (q (ReplayFast.packedGroup 6 0x151ca1b8bec84a74fdc82e86b31216094c11e93c3267e0bac36896f92d8e03b41e48013289e511cc4f490ba466159c3a8889120ba238499f82eb228a01a247fc6a10d8a1e5412b8503135123de27f854712be61ea477c05905d23892470c05905d238a21a5c34b27e123263588654912307ac95a488782960fd40da434ba97656141a5951286870b44a7283430012319c48d487da89e435243dc24304ba4cfc5f293fa8103025c040912c90e32e4c00d89c885370a6cb294845a1920a9c84348038466200a1fbcacd1c7e1c5c35b874d00362baa14dc3f705360a848c643dd8f7a0f72415d533102733d444c895888230dbc20847ef8c8a06ac5784761ab5230fa1ebc04507ad092612487608d87292436147ed813258623b0d6670ec249fc866476184ae28122fad121223615348444579aa0e1e1412844bf807632da249d3851eb24e2a22bc447001e0f8a223c27916050f8e0da889511363ba21a5c6012b39009e01381eb0376610c249422d947e2ce40f5882a804f0f8ca5b834f07c62ce41a581ed001e5c840148027157206d40a58457088e536c116857906620fd40aa8837235e02cc7d94447a3b64e240598bf11eb5009e1f18b392e420d3c00784470fda1e7c8238027058612fc0ce96072c85009e1a7800f088e0f8cc5c81ed316e303c54791092eee5a34013445788a611347bb434b88ae0d2c1f144578bea0a0422b95a08beb14d42b08457b1720f8e1a78a3e83db35941a781d383a609e400d862b001e07b42e98845030628fc22b871730621d3440991952ce21fbc40b88711aca1f84b90944d005206cca9a96071ad20f8c3b084a50bea132c0598bbd030649cc073947923061134149487183a628fc00d88450e2e1d340f684570ba660c44388c1690eb5c841ea484583a638fa0f6c1d3003600840f684571826211435c86970e2e38fa422c1d3108a38fa424c7bf2221211600d81ed03a609e431587170e9a204c35b9671296621148ca88490fc221c6b218b289093006c4c282791aca06b405991be83db28fc0e9c2790c562ce4c5c98b7296e610cc569887108220fc40b840d03a60d3c3e481ed15221da4424485d991e3d8c7a68df91a3d21260d69479108b11342298f7090575c8462d88149047108451681ba902b06ecad881b69027006c94d874c901f3c5c6a9480780fa02423fcc8010c563eaa3e6c7170cd91eae3e1944e8ef7596c62982ad052e469a3bbc67d0d0a1bfa1ebc6252b810d361a687d082bf0f5c0af45aba16e16ac93241c383860c94630415382a63a8c2258ebc8ee31dc43bb913282571dc40958777a80a1404a0447718ee244c428194068ee313fc9d64763885a2bd214fc29f03390a569c493fb0f2e5002031c06324220a5490b475fa69a0a548da4741962a24748fe45e38ff2178a39bc04715cd1c1687b8299211d0926b33825504911bb67f893cc8d87447cb4590cc87070bac1c142c799aa331a0f3c7bb1bc5052604c82c6811b079c0a4808c8d7f08f4891469d803a007cc2e82808d3700f4352854d295106d613c81b48c770ee4b53460da6ee4dec28090fc8bf3590c0dc81a51bdd17d62fa85f900fa084c5fb45f99916287c65445f59f0e389c7a445d190421b743068ce88b9b594415f45718f1a1e4c98e43df93b20f7a1a7c34f01320d5a211c71310b908ce3c4842318062242098c1eb2c7a06dc322864b04660d9c62d813088e711744f0847286cf0d9ca928a3e846704c40f581b72fd61084b1e97ab0e0a5c8400980312c66316c022804d29fe0d3420a870304662dec6c0423382c2105432591cb27aa17349ab82830d06001c6b582330bd6599c2b845cda5f61ab488f80f1014202d4a7188c511824f6ca4894b5022e59f4912966705b25acc9f1413183d604c4bd544e789ce4c5c1c592ec89cf0e841c393b4894b129486790dd0716432a252c4a5222a0e8488744a5870e0e3c8974483a0ca41a43c59066888f0cd4199825e884f07dc0fd821a880b139c20243f79a1646d21f4cbdf177200a412f9721044a055c0078bdd0c3e20345af892d1786225c1f48bdb17a6236c00d95d717ae54cc5ea8b9d09d217e49b743e9801e2f746b4973c872355ac75f4349999230dc6d28da719c236a2100cb8f16b102661a48099315a0d2404c82010697610cb214201840227ac04c42878cf60a02100c28706920264c5c81f706960b0c3c4827930a6621cc5b984130862ce433e82012d0e0fdc0098017249a0dec01683911ad245445a543d59c0e12dc19fd25301022fac03d8c9e850f0d2413c8453088e1134792820181320d24143820130861224bc8843a850f123cbb5416796ba5b842fa40dd83aa09e2040d253258a02041124099867e0bb406e80990c02059c32e40ddae420cfc05f82eb05de0bb41a5802900360d2406e9111289a35a42c587c30f8a54c41f2865907aa0a1c70384270166420484582a921290a1eb908029003612dc25482871c6202cc6e243d58426097c5c184a91c6103761a58afb067e02fc17782ed069600a400d834901ba12dc59580b3050e166c2c88d691f250a1e2418d692072025c962908b0952423206ec33f017e0bac17782ed05e20d2c014801b069203746b48287012e381c3e18659084e02cc1f483d4890719643e1915e81bb0cfc05f834b003635a406e44279eae033468d40dd8b16) (q (ReplayFast.packedGroup 6 0x13cca6f80b927d208841d893c2810700d444881e92b5501ce95a8891069e476c82e805301e64cfc91982f52dd606540e680ea80a7000421780a123b5000600092b4805b02d405d803d0a7e59ec9f8400180e648cc4488083069e00d48ed82af26c2000401693f680030b6448988c7013a159c07b80b500022b2a016c8910106035c1a78073246600d4157936105b2243ca6f82e3008e07dc016805300be4cfc364822707565c84b4893fb081a318a016c02d011d035e041803501b2035c157936081af020c039923301b244b48ed82d91226231c97b4083a71200d4041912d01ae4f0c12d987127f5035e01a8083225a046c01a807324664e248ed80f5010644b4c5b875111221ad49fd829529a24cfc02f808581724ad2041c07324664e248ed80f5051a0b5c01a805504b20974121803327864fec99f86b50da2569cbc3985324fa4fa407680732466476c04e803503ee1d44448808304da09c434b8085077605fa042d3e9112203849d781f5025e228c46580d7037a059c8a38972810754dc19c97910c4e11cc0b34073810644b4039938910f60a32039c035010644b48ed8891010e01cc287933f048e4f0c1a78085055e4d8438780a105ba099c48789152942252c07483552bfe1e24a7093e881d31ad4bc3927d0132052437f940309f201049f888e724d502164488035069e44b4287933f00ae021c8ed8685010a0b0c17782f926c24fa438780a104ce243ca6f822707560ecc9d7962730dd021634180350d6a44b4287933f00ae476c01980e926c21c3c05082dd2bfe0212074c219055d021634286b52f0e49f4287933f03e22244042986f002e5cfc1aa837b0de2127420a4085a6c24ebc21a8419025e09ac54398a080e7020c896803523b600cc44893fb18aa092c99f82f5042a33941b1953726c219e49f493af086a10640f9870f01425e1c1708b9b04d62a1c93e80732bde243a041c0351122011cb909760807f0c046ad403591224c2c0428035007e020c896805b147e0afc05482ef032a03a2041c257049e08f4103403f947e4ad401f912d010a00d404182bf010e0634108933f00ae048c383889109e64fa417382231212252c1a992e5061a4fea108c721112241740d740878d921b14043418d810600d4448818d27f61f141aa418d807e44b49858ab711fa26543508085057e02a40418035112208443c485af003616f437780e90a02063400993f1295a500a108c08311220d520cac89117c5020e22f8084807f021401f93c3010606d4042878908be378a01fc085112200fc3c4845f06a900fe9858085131a49f401f8891069e00d40ca84f90a424fec35086c51ac100d60428035225a28fc15f805b112202a4177903d187250e45e48096840f4e24043d3fb0a1e4cfa041c05b261653c41cc927d008a04cc10182be806b0214985806f006a09549c4837d010e143c041933f27862e1c36484330d321ab435593f12806084410394f107321f7c93e837514d21784af54211a616021447994a504225a22219ca0707625a22043d3f70ea24fec92a86a11bb5020e1be825527124fdc042930b0ea22244287933f047a020c9b082ef010e476c1aa810100362dd407180ae810708f401a8a99010623cc0b796830d564a5ca014087912202a41778029317d020e16e96b7120e22f43878057010e020c2ca859f0eb90df612a80d92711095618f8a3e841b1d8c18d41499072052206cc891069d02de20b8cda810b48cc98591db147e0afc05b80d9041a44b43e2889106aa0154079803b013a2244175933f047a23bcb528565120e22f404284f90b8a14fc4b8420d947e03643e282bf26162244290958d012e3f64bc28777267e05bc4128ad706aa016417486c904da0bb457e93e906fa4ebc1d98227120a24dc0ca93c329e208ec20441959122557206cc2bf147e4c2c448905d27f6036412a8257047e4f0c896933f05d65b2cb6483550db60f1c2de819481b303649f893fb0d8a4c2c35091db057e28fc448820d225a03cc02a850130f65bb445c88bf294a2654b5286ef267e1e241758352841b4fec362930b23b600ec15f8a3f1122417410682eb2d920d5421993c30b7a16bc9318195832a025a219c6a111220d3c1aa946d0f1238ba106d30b27f6476c01d8a3f11224cfcb52890111ea0d3ca3640d9a7f6224406c820d225a145c5fc92b4841b22448ed80f32616027451f834f2b0d036698593fb0d42476c01d82bf147e4f0c12a80d9225a03cc02a820d267e0bac28e927d0866021427c851b2e1e500a219d30b278609548ed803b057e417445d88f531162adc99294f106ea10cc0d58ae88a3b095401d839902e22af4c45451ba7f64f0c12a86c50d422a5c55488fd132a516a106c0f326164f0c12a86a100760ba42d0820d133e49f4992825389f25c3a06cd3c32616224402485172e8e4cfc1068399264a5c3c93e40b783f648cc8ed875111224fdc07b856704a644b405b93fb24aa10dc9f8804901b24f0c12a83c990b62de206cc049112241740c2885b16f22fec11f8099267e356c28d9746816f094c896923323b64fdc07b856700760274ac6933f00b20ba406c88cb11860f249f88547016d0f26a27851c84a748cc9fb856723b603dc04e875111fe4fec1e486b304a613e443e801b1ab24cfc11e88e0879348cc8ed93f701ee22449f88563165e) (ReplayFast.packedGroup 6 0x56b44bb896528aa30da043c8db00525c846b480530002003ca198863010e34742a887ed2f4e575c36f8ef703c618d2053c0990aa1021e000802911b65c846b4800f00a650cc00d80730e5a218c433885f0b22021c68c807d0aa2187c3f697a70dbe3414a7e89cf1061021e00d800f11b600a4b908d6900e614bc4f181a31e3208742a840739eae2f547ae8d1b1e9214bc64540539ad25c8401488db003601cc44c80530132025c0758cf50072428c3f2808580fa01ec6de405380e622640298d692e4200a446d801b010a03ac67a8097242e00e48518325038601f473e40858f925c8400795bb010a19f435a86b1082608e2042d5bb0f92109c6b49721001e0214a958880810b003c506809708263654368911726ea4ccc12187608107003c29687dd0fb501ce029800f11b600a4b908d6900e656ec91e95bb1ad25c840078083012e104c88b40839ad25c840078a9e80e703ac4ac8097153e428a01ac9590069014e6b497210052236c007801b0ea21db4075805312b201cc0418035844a2f9c5f98b6517fa00d45d240838ea200040418c5f195a326c1928595032e1ef49174083810634b473d8f851f1e055429885910ada555cc1140838c3a01f40418fa31d0634f42cd846d0979020e03e861d0b2a13a4789897712f6259446a8507020e5ce42a68e8080e730447478fc519763e6c1928cdc80a7236c3b680eb00361e2444c876b0072014c6578c9d0386273470540539132100c30f80531a723e946fc8f8680a71d440298e7d1a5e3e44192846d0b22603ca8b40538b3601f491787bd242e12bc19284bd19e100e61128ba717ea2d9c5ff8be9006b11b4449400191220004a0080730052014c016800f11b61db40758038805b00b401a807280a700b4448825f112201cc01480012802236c3b6805280e7020c0428899010a01cc016889125510216039802d11223044016889128c1020e448802d00e602065d18bda80e72244007802d181d014e0759533246500e64099232806b224412f84b72e4235a40408bea806700eca36402d805a4e24019923301ea476a019c03303c24ad2019c03300025004016889121d20a32019c02d006a4e22016c001280200e49198033225a014c01693fa80670004a00803924660bf48ed889102024fdc3de8354805b00e491980012802565401c923300b600b499f86c700660004a0082fd01b2476c44892b509e6029c039930b057e00ec350946d163e23f44ca889106aa1e2437784f903ba025a039c891008e023c0c8865c80670004a00803924660bf48ed802d267e2244019835526161ef43dd801b27ee4feca27810118c6561489692b5031e0d9201cc0d923b600b499f80012802224407b805901e64fdc95a912d0f7a01cc157957926c20d549fd82db05f61b1c01c8c63031e2fe429e80b909f2145c11b801f27e200f40418957294a544411340838a7a500c02084cf24fa174c7194039a7d20004a00957927f61b1c9b082db008e027402c81f1112241743379251044624cc4e186690cea19cc48089072962098c20b84191b72430c93e9403007222b404193c3030a063c5fc84150a3e103440b815e81070ec4416839d0fe604ec2044073800250043de8891064101aeb90814a80a70bf40f3403380025004448823f06aa1eec9fd402d805a0004a00889107b900b60009401145244b436b93f701f633949194001912200cc000834f00a500060198891069e00b40009388805b00b49d04001805a4fdc3ce800111222df2029d389005a00d69fb810323b500ce01693f7000200d4448905d23b601ac019810302024e2489692b5055e021c023805b017213cc9b0976101264f0c9f4870f014218c40c082e104ce5bac487933f29be5ac2019c035006644b4023806b005a2244b2497608067476c01693f7000200d4037803300e64cfc02993890f3a37341a184f909fe14fca5d93f080a700d4157805326c101ce03591db005a000401a8751112201cc9c482af0a1e0bd4672936116da5b4c36d82e101564fa40b48083092e1d645c14083805a4fdca0f93fb000200d43a8889116f210dca4f834a80e701ac0008891063e0a346d9830116da0b549f481d1256901ae8ed802d27ee000401a8751112248cc04e856701ee01ac896805515964d8415793890f3a0b5cacb88cd2b2101ae0fb8047079100fe33c8216805b00b48968073271200fc07f91da807f01cc9c48001112200fcada93c2807f4ad40399389000200d43a8889120ba2dd432d81e90f36084c2578b7d17064fa43e485bd001e1ad48dc402d80e60a340399389000200d404191db007e4cfc36480d700d648ccbb380f5013a2404461802c80d7224402d8084807f00d48ed804700e64e2400087511122417402f95ab2e8e01ac31884f90a2e4fec14a93f10d3e5aa44ca891f115e48cc101815b007d035e04191db00e64e2406b8901118603a491980f5013a00b2074c073006a020c06b94a5122e4e2416893c3008e00043a8889100b6043c9f484ab06825b9414a40d7a7121b249e18001059a5a949f4810f2465020e039889127120cbc01a8add2be101ce01a807301b20aba039c07326c100b6016803480e74ad400088910cb6020c896807316ea084c5c1800f16fe22645c04083806a4ad4448834f23b60284387800101064cfc36482dd24a240d4919890f00b6))) (q (ReplayFast.packedGroup 6 0x3d4c0cb8181005234640d68bd3019a0654207972119123d247a8853102aa2b44329888b112e3d547a781bd2ab2206440e81c330ce278c4b588611a06293c02941c3ae4232247a881951e9200a468c888b1eaa05540cb81810a6206b45e980cd081e194c0de9559103e3bd41f888090c0e067c0d1864d1e3240fc057843d08ba0d641da41bd832e06040ca8f4900523464b908c891096215c8ff89e2835b5c8464481951e9200a468c8f5102aa61f45994197835a3d547a987d7035a2ef40cb41ad801e236ca408f50832b006c7a78f53032a006c0cbd75b1e9d065644b800f1ea106461f58c9a831f2264696800f269d0636396800083033d2c7c8818111323e3a0c0cf4b001e3e4c25b88951f1905a613682be82b7055c2b54149a4de2c0a09fc54d0a02476209bd1270a9a422a045c1ab026d021e0f68d69010e357c0b4809900420604043930114ba022c09f873f02925c844088e3f04da09bcc32827929fe18ac5048bbd00221fe40c69479081a498c4cd815b069105a604c8021010e2974045813f0e7e61940a497211022328cb36801529fe1fe40c6831682935c8413c8021027e021c39f88050c4a4c042f4809914ba022c527884702d25c3c2408017151206e40d28e3f0302103411586dd13361744278830529fe0044a3c81cb0292056c0c2cda9199203bc61b416980425c6cb34840d04561b7427a8a2d04de38fa09fc021010e2974045862b107d022e42480878302008404c8279222206143f382bd04e209b413780870dbe1be437a86f1106620e4464869730ca121cb90808b027e390c0168ded29fe00440c69479039612d40b48e0711423d7c2248f1a827f026451f408ba1aa29e463540878132061415e826d222206043e4876f06120c1c18187c90ea2003c13c9721003653fc3158a090b7a004451f95d914f2021c51f94792ca2072c2d5813f0292091407a8e22810f021ca3c81cb095221741678f890116251c6454185830a5c8431582c8830b444401080990dea1bc43dc82bd04e209bc49386970b9e53fc0c2818d8c5628245de94ee830b173c37886f90132003cb90862b14122ef47888843081a0614931831b078629c4009953530de305a0c2c63b2ff10606b9094ff2e3a44420b4cf1f08923dc20b3d72107b2329a0afc1551ae9056e2278441001e3d1c25b92b6829304e40a48441089e590c6d04149827236bc22496431b2d04fe9c891010a024e3a09dc1552aa9046e128888129aa2852087c021003a0054b0389fa820f192c0db40eda88a0afa074d7f50f990346b1e80d081c343643c690da81b319ecc4940d7815262fa069d62b27f903462bb8b10817331744e487130e2a306432640898a6660a2043c08307e60fe4b5c4083a2ee5a84163407980f20e3493b407980f249641c492ec80f30e7c936403993621162016d81303710046b9082250052006c6b4801104be12dc5f58bf716d22bec5de8c01005a2ea401ac46d137100b6008825f096e2bec01691110f6a1efc3e1862b2e42286c01a803903a629744914039977a00a40f68a3a806b004400d825f096e2fdc0148afb177a30042989721044a2da40aa8c150ca635a45f58bd1132223740f28b82802300b43928d692e420894014801b11b6003c0418011035a186401a97a72bae19ac043803917ea2fa40558c10807306b40078d690052006c44c8b6517e62f9c5128bcc806b003c46d8d690052006c01a889919ea00e2008c083001e236c0168d692e4200a400d85cb0f561884a2797f50d1a1ed483c8765010e1174008807915ee214c3ff4079835653544d340118ba6003c6b482250052006c07097a72bae02245fa8be914262d9c6088bc1179e187427488930806068cbab961f06da034406995fd0b9201e40084089801e00a43c483db001e022444c8bcc8107003c46d802d0e4a35a4b9082250052006c4fb8bd517ba2f5c5af8bd30c3e055405581ad0c425fd43b2845d112602e4415402d9ad25c841128029003600b446d800f01062f545eb8b5f17a6035c4158b9d112611e423f8bc3040a2ee206bc02d010602e6bd383e904f1020e0168053001e236c6b49721044a00a400d80d70c4202e45fa8be917fe2d9c254889310561fb43b68fdf010641e205cc00f11b600a400d80b881af00b4007801b2eda00b4007802907ce00b4029800f11b635a4b908029003602e45ff9721044a35a400d8029005a236c007805301722fa4bf2815511ca2e0205cc451088a226401a821d179900b66b49721044a00a400d825f096e2fac5fb8b690172006c014825f096e2becb90822516d205546b48beb0c3a2fdc60a944f0b5e30040f68279089e0fd406b8139299e237446f88b71252608c5d4844f005a194c42f88630be62f441d481ff180d035e310825f2e420894b2182c10372059c18f819f271902e60d6813f04f102ae2c6853109d2171c32784c5104d021e5fe888317ad01ce38482d10eb5014e6b497210052236c007801b0002014ca19885f10ce01cc0438bdd1926348c7b38f5101de278c09c80a7833e06e2043c8db00525c846b480530002003ca19801b00e6029c4318087044a2d7c5eb8bd302aa163427480ab11d625dc2b4936f0ea254ccadd95d7303902ae00d8c2d107a30240d68621058204e47ee8278810f236c01497211ad2014c007801b00e6021c60f8c8d1912) (q (ReplayFast.packedGroup 6 0x5da471f40118022003c0984011812e02040918179012e225c0088bda82f3003c12f41318022303a091c4cb001e048a095c4eb0109020641280808247004460695bf17bd02060089487012e227404041138c520212040c01101010396b0f81b481af359c04240978022025c9538bdc80730e2c351886d00721cba05fc30905fa38fa04bcab9001e302a012c0d70022009404b82bf017e04aa06bc0d701c735a404240d781e213e4498802511b616bc00d80e501c602fcbe380d702265c845de812b002200a409181312ea2021437186eb0c3601f40bc8d870b36375c27d85c71a3639bc32b880b02aa522cae941799716450c8948b8905520e1c434820882630214b718c931cea3df4691807d019612147f990a9226629cc56d412381ca02fc0958011177a5c8408980852f8e038c2d7801b02463d74b718c931ede01f4262914121aa44ea091c0e5017e04ac0918010825704c40f5827a8247048cb908113010a039407188db0b5e006c0958cd729a63252095c0852e9e01f48a0888b1bad048e5de972102260214be380e501c6009446d85af003643546b2801102465d3c03e88011bc9048e0428f5f19ae325458587e28227035c04b802509d618a481d8a3e81af039405f85af01ae04c40f58a6b165a4084a3440d7977a5c84be380e5017e038c01288db0b5e006c01480d70c9250e43e3943107aa4ecc6f28b1681cb025c01282be812f044c0149721012e03942d788db0036513c0d894392b0a2c14b9f80852abe07a40a896428227044c07285af004a0d32089c1e7012e039401285af0256044408998b9121a197c04285ff02f214e409141e7812e039401285af069e04aa0bcd2570ef6310c27e85030e0a44fa095c7cb0ed20a3204bc0e50b5e00943e880970b5e006c6b4812b03ce0abcaec9721035605e4b2141e78b5e025c04c812b003635a4a5d80b116465c840d5964315d205e66db843c8257191c0bc4097825616bc04b866303d60d3a04bcd6902560abc04c80e5003652ec04b412b81ca16bc01287d0812f021401288db0b5e5c844dd94f7012e07a2072cd690d6a16bc888870101ca59d2012c1e70256009405f87c11c7d079e2d7812b0f6619742ff858101cb192472181b8804b16bc09587b30cc6039446d858703a212845de944f10020094a1c87c100361d1c15b402584f200843d9802508561c8c2f58ff50829039609587b30b5e19742ff85810a761924316944f0b0e359401481e707f603920f3c5af02564444a1c87c1017e0c5431e412b825606c604c95e0825704ac32486470b5e19742ff85390bfa359400891112e4200a400d81e7121a513cbe5808511b607a4b8281ed08763eb40d882b10f9e1d9c2be8a4f06de104491e8c9083db006c2d788db03ce2434042944f2f9600a488881e9094607b4400885883db04ac3238649003616bc46d81e7121a0214a2797cb1aca00a40f497050cba17fc29c85fd03da06c452782b10ece385490041ed89465c1421e83cb04f207c404297cb24ae293c22681ec83e31d9c90041ed810a5f2c92b8a4f08a62c5a0f4d257094207b43b8412b8b5e19742ff85391aca00a400d81e7121a513cbe5808511b616042c187b70ede5d040f48e3f0d7628bc92b84a1025607b62548cb883d31da4343873f145d035e06b858483b7076c86b41e78b5e006ca2f81e70e7e513caed80970b5e59220f3c1e7003607a4388874c83d316bca2f81e883cf517c2d781e703d30d3c3e741e78d6e1aec2d7801b0f6e38fc14d9663232a4444071882928725b8a012c71704fe2bb400a80250c45078e0d58b2083bb40647bd41dba2260e1c89541d7869e0aba0e6c5270109070e4738084832f14ccacd8084832b5ebc28541918b4a1c6c894418f8b1a14c42e38615098a4b9c1d74181851a4fd471f4085805202146978085031e0652042c1911aca065c0078085032a060479488991e550606008819711b60604007801b032a070cbe188991f09070e0ca819711b60604066985111da25e40d18463001e006c7c38f9b2e421644b108c9d0ea2298c09c9791032e003c7cd81c32f463c1436c81b4832f065c0eb81cd1d91075e0cb80291a6107360cb8f9f032a5c8464f83f5010a3cb40e18f9903b622647ce8d65010e35ec5f5418d8e9611440c64191838606440ca4085832a02140e18191832e0642042c08503da065c0e68b010329073600d8085032a236c0078d652bae08140eb8181002207340c78d2e839b06540e688991f0a39849a541cd832a3e1c731934a810b070c0cb8195010a06467cc800f28fa3e52042c029039a5eec0cb80850322003c8888bbd0b1607740438e7e83bb065c00790391a6200440b7819508da0c9419f9772810b5eec0088029039a065c0ca81dd1f3e34bc46d821d151639f4042942a83bb22640ca4191af76004400d8029039a05bc0cb81951f3a34b47c288db043a08140aa81811cc23c0cbe2859128f606442f688dd299e074e09c9642839b065c0ca9721193e003c9d44191832a0fb40c841cb88da2aca0e1c1950386065c44d8f9e8387065444d8195001e22747cd4197832e065425b888f1f2d06b625b806a832f22540cac1ad0c5606544eb8bd2832b06b40078f55032a3d240cb81812e4232240148d1902aa103c0de8e6d010e065c0ca80f1035a18ac94641bd819a574c3ac9798835b) (ReplayFast.packedGroup 6 0x46bc9c580b30e121e34b9081af033a3ecc0a581890586223c03d80710eb5014e0088153031604142de805310e9054e0f6801128f238fc054871705022bb40c5874b2bae054a0f6c0110e962e4c0f641f3a08203fc80241f1812601f419a814a83db062c08287bf0e8216f404294bb0126140407f91d4831743fc845818b053a0a2c00090cf10e243d20f4d45d0369079e2da808483af50e404241b1a17e4acc28092b0812743fc0499386831743fc152908a8313439499680ff233104160c481052d35062687f91290206422a0bfcd69003605fc046944f09c105fe0468099002a0134027817f057e1f1cb21878482ff02346b3801b0f565f2a0bcd2310a0248b20b8c7c11aca014c0a9cd6910e9054688091b101e6486209ed651025328fc35b8080824304840a84111822206dc0dd8045034e3302088c1b70c8a04440d5864b02320d9c71f81a9005206ec0948153027a05c409395cb0b8602020b8ce3f002231240738687004a5cac040415398a20c140a8413d823228fc35781b7035606ec33e977f0d6e5c84a26813c82a33124008413d882a05842f584a70d8635fa094c1b7034e004c66081ba823306ecb28978718b65c8436094b3102904460d581a9037634d462d8ae515920a1c14640b1a4f64fbc2ea93fe812714049c1408d8a4e495c042405782a60e0459840478b82021201ccc95089631ea01bc3a107490026004834f006e424c08c917a806f00dc8d48009069e62e4088916123d600e48f98a9d05e247d454a808c8083047c0dd4039806e46a400486bb056602643e64037a3b20024c5c8261188655bc849803723de149c0b840378012015c1a74009856a0abc8d491f30e1a29e48f5800922c200e41a380372126011c08e821723de19e42a296cb233605e422d4037855e46a40049161014a29e48f584bb03e60ad48f991d900aa00dc02091c1083e5b044878911114e235c097916d2ca247dc436838b08b10106004916100720abc8d48a7923d60ad48f9870d06b201040f6919b08b6243ca508aad011b47bc02bc11f22f5010601c83470012458415791a9011a2bfc8cd82df045e478a01cc2af235200248b080a5056a47cc53c91eb0d4a12ec38681f323b2004401c919b011a0b6c02c845b121e537ca508041212604a401b80170096229c8b6813d07460e2426791f7238201fca5783ab043d010601c919b011a476405880470a7a47dc1c58397074647048e5916d0fc2062cc5983d718d9002653c82b523e60abc8d481110072466c00483550362015c849804102f1015e0498a79022200241aa82fd23ea0abc8d482b523e61c3401c919b23d612ec35281b1122a26943e986c9121e537c161808d0252015c00b822706f60d748e0409394f20444004835505fa47d415791a9056a47cc3868039233647ac25d86a5036224544d287d30d9222c448794df05f20b0c21a80930e6a0104849812900ae005c8b982268127476443681f0801329e4088803923360ad48f991eb0d4a476415791a90f1209e404991ef0f7a47d4b5186c905ba26b470b94a5296a0024113826507560d6c20b817f2381024e53c81110072466c15a91f323d61a9415791a90e1a151439889ad135e52d4a508aad2126011c02d815101265b0427c80030999044608b811123de149c849817199a602120a8c2af23520ad48f9870d23b2430c8fb886d0d46509c4d694b508b6079c8b0408d856a47cc8ec82af235229e413c815106aa06c44878911124a05c446b845910da47dcb28808d22da470409796351d2905c615791a9056a47cc0d8890f29be0b0c8ec84170836107c8f191c102fe0eac17c82fb22c247d402c86c9044d05468f5834715fe0b6c8b08117022247bc293909309fe0212046c279055e594486187df0a7a45b400b837b21260de4b4a848907720d548e5824702e202346184039869e47640eb91a9056a47cc01c91e30836054448888d703d207b422c886d031207c6b4a91f683db47048ec81ed23ee0e5c1d191cb22da0eecbc3867d2cc107b68ec9651218645b4c2f83950776472a0f4d1f3235247648f1841b02a2244446b8359086a06241c5838923ee59448b6418994f247648f981b508b21c9c4368ea723ee59440164039869e075c8d482b523e61c348ec82f306aa1e240c491c1083e00e48fb965122da0e240da418985e608ba0a8d8612d5e47d4187916082530d3c8ec81d723520ad48f98217218619f434c91f710da04a41aa878904f2509c1cb83a3071626b48e5966123825294a5a83bb07560ee48cd89cb23c504a61a78a7923d600dc25d82170cfa075c8d481f3056a47cc38691d900220b0c0a884170836107c8f191c105f20bcc1bd9161233604a4052962282a329e48f5803723b2430c8fb886d042e1a6433e91a930b6243c48894a111ae11641cb83a30716472c8b691c12cc20eec6dc81330756466c02b8acf00fe133c2e98151031258f2020c91111ae2454458890f29420d3c8ec81d723520ad48f9804700b65d8404984f903ce14f453c81e923ee47ac3c4872700820d5422c916d05fa0e5c0c5840a83d3011c8ec853d042e47dc34c886d284d079e8ec841b23c613cc8bd41b18e1a4764161899708b6106c8b082f923c505e638691d9008e2454458853d042e47dc34c94f482631404042412384da173204bc00b20c6106c82c4081947e))))) (q (q (q (ReplayFast.packedGroup 6 0x52445194211810a16fc00841998332084486d824725fd084611d86be840f16f404240ed8cce03b2101c5b3010903ee07d908d01ee429207dc0fb020245720a8d23723c203cc89940ff88ae35fa07cc151040603e407f915c8407423407a90a483e7221c1fe41f1877e5ee20f6cc330ebe0a8414491a683bf2efc0a583eb07e23dd2029c527010a077c0f68053220907b627e85032205077e29381df0109049e0f68127186a46ca0f6d1d5260a0a749c141dfa732441c27f9394836306a41b5860f14da13020d7c55b29d9067622180268317339c9404131a3d242448f78527026106262d4808482ff139c9f59303071e4eaa0bcc0f1063e0264a99810a82e330b4839956702e5054e06695ad1bf2224c4bd84ab11aa37da09fd5e91a6d04de2398070824f0a8415392dc824b12641624107835626fc62795ea81a3222c79340ad9b8e36ac6e88dc11b3e5f0c66740958d862914875824d21ad02360d5843c80e708c41e083cb1a0101c665c946b08c22e1202ac5010e81014e9c98501273101069ba91c301fe445a013c095026e01040398027015a0234038920501e6004409f8071008201540568137011a48140798011020e014a02ac0ad026e02340208071240a03cc008805300aa009a038c053069e009c038805300ab015408f80d080e302b4046802700e6010409b8053176203cc008812504ae08f4984817f255a01c44e34125815a04dc0468041176203cc0088291012a4d6c356895500a623dc9698107823e4a0a046c053011a045c1a7408d8082009c0299681015a01cc09b8095011a4b4c08081ae815b014c05680b181e20d3a056c053002204940088055812a009c039813e804f01cc09b8095008225540298001057e054c013856f09fe02b409381070cb201540588350815b000415f80ad0cb2049e1778350815b040455694a112fe13fc2a29895015a0bc41a840b1a30e0afc00082c305d60bc48cc80ad047a0d14b5b40278162010403981890b7e0afc013870281630254020800102a60afc039813700a64a0428080850162461c12b85bf024e0d4a092c11f22f102c60209281026e025400081530a02021415f807300a616fc1a982eb016101ce0208137012a0494000807325ca4a042de80850a02054e8ea82ab260901ce0298137012a05c40464041812a014c02080730f861f040464073808202540c48073027f06740464073808204fc09b809523aa01cc8ec85010b7e021209fc13702a6010409f94b702f101c6317807082f30254029808d0316062408b817883171aec042834f01e2045c2db922d2462482cb8b8b9708ee484c16e9234827f04dc02086bb02a6025402980f30022062c0d8808d023e04fc04285b7172e4a3c0ef82e905b64d8a0efc0f3133e313209fc0530022025409f808c80e71aec2df85bb00e506c6020813701e606be008819d850a18ac038418b93920102058c35305de0b0c00881af01e626649054041812a062c0468053008202142df834e808306740c5804100a604dc04a80b123aa06c4008835301e60bbc91641b1812a0234029813f823e06c2058c09503162c8c0ce8041000204dc0298501027e47640d79709130a610cc4380b0835f00441a980f305de48c20cec0950316023402985c3069d062e029818b1aca0d3a0c5c053069e0254a7f87030dfa16fc31494848083014c020834f0d6a062c08f8c708317014c1a78095026e00040c5877b09fe4cbc0424041812a014c020808c8317475414c935a80830d3cc21804082a7014c10a834f315a054c08f88a482a7014c1a78095011a1ad456f8099265e356209bc189026e5b3404a8053296e054a0c4c34f00a504de02981370e2e06243e098968313014c04a81890119054e0a9808c83130d3c0a9c11f217d04de029908b00020aac8678095026e449c59181530d6a0d3c56497090096261485a85d5225e3594a7f952e82a70254000813700a60234895879f069e5c242df811f0b861b9ca268fb0812b014c04a834e824f0b0c17582ed05e20bbc8cc91d323ba456c38486c906e25a92083c0fb0202456a06cd129024e48ba056d1dd05564c3204ac095009a5eaa04ac095265e572c2704095812a014c0f580d9022e077c083963d036e0084c5c92d1015a1fbc4f783830d3a2b4c176860f07ca22241ef8a4681b307ac3a74095824a1d2c2ad944f024a1ae40a994b909be156c2ac87cd010a4b4cb6685031636036404a417fa64e0a448cc4153824a359c2ad874a824f03ec07991d6824b014c3e187c102fd01d6294808480e328c43a5405380e208b4029407180e238fcc5c807100ea006c0298b4d1c7d01d60298d650e9501ce59386fe80e301c40398075011a1ae43e6410590ae06aca0b407580e6014c2dd874a80e701c402985c3024a1da43e7407180a601c40f5812680e3014c35787170f7e16ec3a4405380220414a3c818b00a614fc038855b003616cc04280730e2e2c3457682c3312e024c07f96c480e700440c5810500a601c42ad85b3010a01f400d972103e2052c71f86bb0d1a30ec60295d10df62994b968c4480e30044a3c828d0ed20004029818b03e604142d992a3010a387c03f8075031201c41828b6e80e301c419a80ff23ba474c43b807280e34e2c9c087090f1a52fa029c011031607cca3c810502a6000414680a90ed215d402994db0662) (ReplayFast.packedGroup 6 0x48202bc057004d02b6108865e80d704ac042405d82262822015c029015a01ac0f98bbf00ba003c01580df1fae039479f402b815a01ac01581f3177e056402e800f2e42037c0a581df03a63ecc14f88eb185a35d40e1429f83e62efc056806b08d200ac02e9825039603040668e8b161e3f020e9c05d001e01ac06f8fd72e42052c01580ad0a7e0a9474581cb11d630b40e9971080d702b47bb806b056607acb1e8f2080d70a7c739806b00ba003c7ba81f3177e02b415b97211bf6052c152865d1e4237cc08942b7853e39cc0358f5b1eee01740078f7503e62efc05697211bf6052c1528f211e165bd415588eb1eca30b40af8188854b123c0d596791256181c2fb429f80d63d6c0f98bbf00ba003c7ba8f77015a5c846fd814b2b8a23ac616815f1576044c09c865d03123d9415596431e4101ae0f98bbf00ba003c7ba80ad01d201ac739847f2e4237ec0a582a52b8a3c844758c2d03a62aea074c28b03d6198a035c1f3177e02b414f80e91e423c2c03582a5adea23ac616815f038503a614f805d091e5c84bb5821d03e62efc02e800f0826573c3108a8301d21a5214fc05d001e3dd40f997211bf507ce02e9721053e003c0f9429f853e3ddc02e800f015a081479082b3054a5c84b8a42b383d61984331957b02260a1c1458f6d1eca28947ad42a5853e01741028f211eee003c7ba80ad054a3d94297811305563d6c101865c8557213cb7742a5815a0174007829f1eea187c1028f210346613caf680cb128201f40eb429f80ba207c00780ad0056037c7eb97210296187c0aa8403040a3cfc0d1836d08c657f403e8139022619742c5818904063f047d980cd0a625e44aac40f181e25fb214ec0f12b45023e078808e81cf03c4073429981e20ae214ac0f106a90886078835281d703c4075401184420042023c04700210a461a38010851716ec00842878b62004208ac1150021047e08f8010822f045c00842858b86004208ec11d002107ae0f5801081b7036c00842819aca00420dec5910379063e328818e81571854055427f82fa0a7a13ec4c5070909de30a889e84d755440e64265aef2445a0a4cc170291097e4078f7e84bb0a6472d425b8d02009a0a1c143004d09663c38eb484ab08146b1424f84f20e42126c64f0aa5092e55180268047008c0384247867a5502122c4f909bd090e27c84e4847f13e4270423d89f21c0a042c52b010908ee2918084846f136404242318b460212117c515010908b628b8084844b134c042422389aa0212110c5ad0109087e286808484331bcc04242178dee02120f4c513010906462778084831b13b404241778c5e02120b4c0210d2d037e02e80df040a22645df80df00ba003c056802b01e205a4ae298011d1224aca41416981be5c840a5805d001e00ac07888eb11da30b44bc815b010a239ca1c8fb129063efcbea85ed03a6581206fc05d015a5c840a5800f0056226479e81b504fa11aa015c011015a01744eb945f30fa003c99781eb0c0202140158fd708fa3f047e68505036e1d44a3b402b80224cbc04281eb2b9661f4a2f88991f7e3f2c7d881b7144a00aa056cd211a96017444c800f1a910176056816926a205a406f80ad2e42052c02e861908e25c840a58ab91006223c86088e722223f0428c858b019a12f20b4c0df015a5c840a5805d0c322ae40788d4d1006430447391111bfa3f0c042858b00fa053e6fc84ad0979037e06f89ab0159037e05680df2c123ed206fc0ad26d202b455c9721029601ec1ff805d0c3205549a488dd116e053c7ed847106ee3f04a1c80df0109053e0568ab92e42052c02e861902aa4d2446e88b711c6234c03d83ff01e2037c0428629287219742c5888f1bfa149206fc155029a04e42fc81b9033e0702056d7210296017455c8d211eee05546d5807b03d1017655c805d1a423de47b68803036a513c2c586211eee2134b90814b1b5632d403d80ad075a135c4739439042e3d6c7b28653019a5c944f188cf033e042c99d8254815b5c840a58dab00f6513c2c5862102aa03c40428df902e23d9447596552ba655d42f48e731e4229ec0d58357267605a202ed36900ba4d0c7e7405d836a0174b90814b02aa2ae41fa80df134211ac4758337185a513c6ba8085287216cc05640df9e823cfa02ec6212e42052c55c805d01be06d41fa88e72caa02146fc817681bf06d431081ab26760174b908ab901be052c0aa83f5029e02146ba88dd185a22dc4a881cb14fe223c745826d0bd20afa0a7c05d2c122ae406f943902ee1644a3d88dd2e42052c02e960907ea2ae40a78177911e3f020a7c1552b8617b40e9817680bb5c8406f81ab02963f6c40181b5089e0fd402e8fb508ce06340a7819103a65c840a58ab91f5e374a0c8d721157203c40a588dd116e6094a1c8dfc829f5c840a58155157202146ba88dd185a22dc4a881cb09723a3418f826d0519017659281ab2e42052c0aa8ab901e2277c4738a59010a017403e8df91aea3f0c46e8191116e422c07b982481bf200c238846d1d1a11a45df8fdb08ba5fec0d586212e42052c55c8817036a113c1fa96430272053c10c8a35145a037c13b8fc31bf202141b984d708ce10e42e686f3140108660a581b507ea205c0d585cb01e2374c6368faf004e237c67d892906b20ef41d387e71ffa0b243668438842b13c43bc4213921e)) (q (ReplayFast.packedGroup 6 0x37e46924037a23e43f40189117219a050c04a86a1006e44843d1802b096a21a410380252e4200a4104839f030901a63d6802a806f4334350814321fa00c488b90891c7e03d452a90a111fa265401b802b0f6a1cfc8918a850a9612d46d8888b1b5d00de018908901ea42841238797017e448a018c03121e600dc84482810056029487e806922421c8c86680b5223e02543d786a1022212fc88e8115013a428205ac0a521fa0a0401581d10f36448a034c0a521fa0a04034802a814b029488e811f2179029601890f3006e0ac489082af050200ac3c787a1224603dc88f40698f221e8c89181d1223d011e519911a806f422401890f3222e0a9c15690cd22420a044e4403184c2096c01881eb022100c60188281005600dc8908047223e1b2c03486b10d121e94108911c80d3011c88f803722420a040188261057e445c892886d0d961c3435a90890d12028434d911b045e0b6a023c03722420a040a54037852200c488b8711056a422486680a1007602d44629491006e449435b8047223e51b4acc82490dae05a2023c1c9001e22a2018d123008e4474018828100561e3c3ca9121223e0ad40344031a246098487e9089014207e448988c7016a00c455a4047a246029487e8261211238fc14680a10d7607e448988c7016a02ec018803d0a7e446cabe84e3223e011c16640a5a24609841408117005642840549089014a244c46380b5017600ec01e853f219a446c15a957d22421e2c88f40698552445c866828f04c23fa416082810522422415f80a10d5e02d403488c12be6438a160c2611c7d0aa616f90cc8023445c86690f3051e1b2c0e882a91192449416082e10022428416182fb2232106c131890f292200dc16fc03b21110b0616d81d0855343cc0e887bb0056445c886841f006a10d417d8011223a167c06b40f7a19a44840e887bb00561b2c38e82f1288a0b7c07b90a10af61e9488e40f783a2422401d91210d4e445c154820f11f6231c3dd86cb0182027456280f7058202f429f85f528c608bc3598aaf009a593c2f1849085bf433488b83a104ca2324892401183a21eec36582df057e1abc14a8689002105a68669117074209940b487df22490b7e0e886cb05bd0b860e886cb05fa15ec4f882df8ce20afa150c41f2219074687e911721120a840e89121147e0b7c88e873d0f521524434873285bf1ee43d3802a83a3074416f90a083a3074487e908901ea0a2c35787b32ced0b7e35787b303a21c4434686cb0af60c643c041d18f6600ac0e890fc85b71eec015911d224a0b6c3d2912085b71eec01591171fd231a455090f3056a422486680a100761aac1d080372dee23ec2ce88c72a5907463d8911c8153428487982d9224501961858065022204540e8959f002a02a455a42d788760642047c05f011d0b5635c866c85a331942228c6e859b1e5c01542c7858e177432e42c7a966177c32e42c58226188412142c1a23a03cc91142bd80020af4977837f25f90af60008393070e4e9a15cc20500690ade012802a856709b401a41518f7e1b4434440fd805605443cc80f701fa0a548dd415182a245940818295243905463cc802a81b300d406c8b891fe6107c326942321f103ee07d815083bb37ac0ee429f848609f60c6808483e707cc22884531d6907ce7b4844d1dad015e20b805683bf00d424a84491929074e17f80d0835b1b2c3444191883600d20abc191144202120a9c6a710da5b6c01b414b8f3e00aa09ac79b005504ae22084491b5d0396be6803481bf006c01540d18f9200aa01ac03501a2037a056c1eb0159034601a80e5025601ec09a80d0825703440958035026b003c0908da28257034419b8035001e629c888858b024204d4043802b11363d1a068c035222200d40078f2701a20094095802a81a3162c01a800f01ca365c03d8f1d01a2081c01594c906761fdcc538d0c81a33c7401a862b01a23bac40b80e5005226dc6864063a0222bc40314121896e048209ace6b01ca345c0388a1881a300a401a800f026a34341d58a47026a034401a80e50036009406f80e31e363c740668892826b034401a80e507d612dc0078029004a037c0718d171bf23ce2068c035001e00ac09a80d1112a3d1a09ac035001e3c9c095c88d1e4900d60958035029604d444e889900560a04071802511563cda01ac135006a04ac44c8ef0829700a468a812b113204d609a80291a2504d60958dcf0256039401a8eef07d6009479a80e31bf20a02068c89b005500d601a81351cce00d406897a7029504d601a8135029700ac0ab8f42826b04d401a8d13025611b407281531e5e009407189b91e6900d6068814b0056054c09a812b004a038cbd380350256226468a403581ca2c1c44c8f37006a39a20a9c01b0056055c0a98f4282af226c0954153803600ac0a5c89d025504d6c5480d082570344791812b3152343479281350502039401280e30a5e3c72095ceeb02563c8c09a8f2482573c8c40680e502ae3c940718029003600946868f1b1e3a14bc13e8285289e3c7a068c0d11e4a0394119802b0052006c01284b71a2e341c79c80e302a60a02068c0d1046600ac25b8f4481a3034479140ad822602b2072d72101c9048644a802a81cb039463d81ad190e003c64188991909039663d80e5112a321a072cc7b001e227464140df83d6513206dc29101b6) (q (ReplayFast.packedGroup 6 0xb22032ca790c42179c02684e30cfa0164012972100ca111c20a901680cb0afc31085e7028e5c841368273088e00ac03285eb04660954209406586f2081440140258c42179c02685cb2e4229e400d802504f21f1427182c90cfa10542f59017086211ba02cca79147d013e05781ab085a17da00fc01f028e27ea023c03503be0b42019c07b0676348c0488f6680130a6400d802b0a7e0c7c15a82af052a4a8c1618037005200243728dc9187a201c668400985320024019912b00024d7c03b825c80670a64019807d187e111461b40338066444a01bc6e900fe444c8958033883e43ea018c2c50cb900362468034800700cc01b800321120ad489082af21e61c340069125222e21b4050869b14f2446a001c033001a449401b9117219a0e84018804721e6000c890873f0f82422488f803b00d25662001c04721e600dc019803101321e2488b800d224a43341d086ab10da1c34a138153135a26bc50e8003296a5244b6088b30836446402790e304920b743dd9122809f34041e580730d0a08e2023c0310f12445c0069125219a0e843558033006e0ac4890908910da00ec0a9820f0ce61c2447c912329d21eeca3287f08063445c0069125219a0e8435580330056011c890886d0062448c384878b0f1e447c88e90890076083c47e88b10e6a14fc2fa8aaf28c60134bdb4031806e00c4027911905f60a52027c00d224a445c0239121219a0e8401b8031052a0034892911710da00cc01b82f105fa43cc850841b29865aba023d117001a449486683a10d5600cc01b82b121e6422401d820f11e652d402390a10152013c16182fb04c6106c88c404f806e0a540184047806200cc01b82b121e643340069125222e0e8435590890076083c47994b501420a54019803705860bf4133870f224500ce01b80b10061003601b803101620032008c099005500360068011014e0162008c04f0022448401990f3006e064c15790cd222e011c47e88b10d4e00c4385841d0e5e44643c482ed05290166006803321e600dc0089121211201640c982af219a445c859839f00761a9c203854f0a86013c20b804711f223647f38feb0c7e23c449e806508520504b7a802922e90196006803321e600dc00891212112064c15790cd222e42cc1cf803b0d4e12a42034059809e105c01990f3006e0abc8669117001a42cc1cf804711f6231c844803b0022448405e809d00ca4282027c03321e600dc15790cd222e0034859839f008e23e446b80112242064c22c400d808e23ec46388f3025a00cc8798037055e4334844803b03f600c47f4804f0d7a01342f082532a0a60f429f910d04ca02f404d800d013a428402c841704ea0da43e987fd152605dc493818d043209f403381630462039a02cc03321e600dc84482af219a00ec02388fb118e013ca82853f017a027485085e10d7a60f413280112242019488b404f8272011c47d9553118e23e446b88f3025a00cc8798037055e4334844803b002244843f391171fce3fac88d85f51562268c05e85d3001a028c04f809d2142013cc1e910d04ca016420b80658d0e524c891405986d211643ec886f1326176a027c03321e600dc84482af219a00ec02388fb118e00442fa80bd013a428447e88b1224219e4358911f00ca40dc89187bd2a99011e01990f3006e0abc86690890076004489086a70062445c35485fb041e42cc132837504da0a543c4804722461c24027911b0bea1cc44d789b32942231c4d180bd0ba60274c1e90a10cf21ac46fa8248809f1af42f0983c808f580401990f3002200dc7f480f70f7a092403298bd07a6094c31981568067004413082bf0022011c88d85f50065011e02790c2806700448909117052e4224050803d1456526c4d188c10ba652d466f82a12d81004601b8011056a59b412d4011806e445c866801121e60ac415390888023433435b9117051e422401d80a100224434132841f046a04bc8598033008e54b429f87452a0a1c1c88d821304d1011e46288c1292252d4579820e806700dc3e087c3260254140324011806e445c866828f2112028435b8033223e1f0400886830e761c443898715224601644ae90e3206a2714023405984c2445c16b9118808f00ac3ef80a1222e0a3c01886c905ba40d4487891329be231ca96859d223a0164b00808b2166313c1cf8aaf008d01660fe80370062445c1d58107044e00d402c841b052a428417c9118802300dc3e09117219a0a3c84480a104c21adc01880110caa1d1489186d10a7e438ca9694bd206900ce3ef90cd222e0a3c844803b0d6e3fa436f86a100d200cc1078249073e58ec33f947321661894b0094d507a20b9432a4069a19a422447d88c72a5a14fc01b803100d21f0c071859b223901a601596770f26448a01bc031222e43f401b81d1224601a488e80a522421e440158207096a21a40128094814b01a488e803703a2448c87e87bf026901a687e8069006100de87e8031006e4474034c1032111019688e911f223613f40e64037a23e43f401b80a500ca01a488b87890f6a448cb3690f305120b2ca669089122e0284ac14065814a00dc88f90fd00620cec196824100561c8c84487b521e603d489180a121420aec43b80652231029687e9117096a43f4890911f0f4600ac10390fd223e44843d1802b004a00c488b8869012b3da4b908029192a) (ReplayFast.packedGroup 6 0x2e471f812703060204b31850101ba06dc0dc94170cb600744228026803b01140788023003a017c02d87190419037632581e281735c84014802b066a02e40d587370071031e00d85a50efa074a01cc027006a06742258d250072201c7b440bb8056226c44b97151a46201c7b34099816203a2031cf691a4a3e8464a405581d2015400d822080ab015471f8a3f0ab605f45d083f72e4252cc087405586560264013828d0ab6092c10080630f7e01540f34063851a026412580b901d200ac19a82030b4a01f401481ab2e4203ac1518062816b2b740e9409981d202d405d81ab037201140c380991c7e09fc00e80f10405026605d81ab003602e404c40bb81760a3439b8e3e81772b545718a3e816b06ec13d8602814f181430485fd208635f467c854120350296b7a957724c10266195828c812b625c16a81cc81170a6c4e481ec810719042ae40818d5e006c3e68e3e80e7157c2b1853731721a4c0c5856e80d3105c8ba8cf708923492033c2230399008e51080f080333ef4659820b1a89005eb218034802b00540119721000e081c0158211031208bc10f822d03d229e400b801900ce01a403682f305d601ca03bc293205e097a039c0d300e601dc3cf914d04ae4c8a03bd411281a452c43484a900f63252039c7930f1a4c648a4936d095221dc20d807b006a087464b406da1c21e4c3c6928b0ae101a603382f705f60bc41248e31080a025420d8035043a10d420a80a5107e1b4c0d5944280cf00ac17f821b188e266a00cc01514f228fc003820700560054117801901a6019c02c803480cf008c00382070056080c152801f803e36bc4468db0803f048444d8dd88033008c00a8a790621005e00c800703d2005453c8a09147e00540118007040e00ac11780170c86181cb9a82f305d60bdc241843b0105006600a8643000e008c103802b042208bc1168a790676020400c82f305d60bdc241843b001606440694019800e29e41168211040e00ac117833b0102005e00a8023000e08b453c8145057e01340fd826f05de01b200ac6b900465c840038203043e07a453c80770052007cba481af0372004c00c8017002a003ca3a816d0c22206404597530291005600f81af002a00a400382110312004c07382032e920064b21979100ee1ae40119721040e00ac117821f03d208cc033840d078a0f1c04c836a80cf210442389f3124d007e00382030d72008c103801f04e21d1200fca79000e07a4116821f045e080c1039721004608dc3308e3f003e1ae4015802100ce0bec1798233004229dc42a811b110206cc56140678d7201a200fce3f005201dc00782c90042541400f89fb2f2206e4b21809919b6019c1798229154e01ca033c02100ce0be424f83c50361019e1b5806500ce20d40ea40a3882a0584650929080ef1ae403b4023800e080c051809901461ae40038189042207a450480eb040e00ac101822d0e8a02a43898717014e027c809802308760282053c6b90e8a1c4c12880231109028603884a10141028e00381e91412081c0158211031208bc05180d301d6029c0548dff248d02a62dc8897111a33bc0078bb2814f03ac3c6879f10d216e492240a583e2383c30888350825028e003822f0406081c0c480a3042229e43c180a510ae0a5406340a5857e013c53340a38056028c19380768147094404f907b0f3e41da011c6b90132008ca6b409b835617da04cc6b9087d02562b990c70b4e4b52040d0452036095c7f14059825601646bf40778b9654540a24059888a3622011c64b0356069457b400794f2001c35c855b09c609140148015002e013431085e72c865e4402c978d08de008cb3b8af71109008ebc880230942025202cc0070d72156c271804d048a29e402c80870c42179cb9095a50e72195420a80dc80b3001c35c855b048a138c310963303d6013421f96430bce00a414e8059005600d435c84e3009a012400b801914f20204a2c82b109e61a2453a8cdb00ca00dc041807880b300ac35c84e3009a590c01a81b90c920914310963303d6179c02480172e4229e410a85890c16020470e82b10d12336c01b80ff00b204acb6b405980fa00969628c3f111e30da003d72114f2016418f8025000e1af412984b1057e06e40fd96430c9201dc04c82eb05da0bbc178829914ea200c04d80a10106066441c90e081370a6401580350f1a00040518083095221dc03f8c451a4e04940488689042a0b3a03bc025000e094c0dc81a9034e5e440a28a79057e12c4533813700ee2bdc04d40a3a3ca48e40799136814344e48f380f32475027e92f889b0ea9026e129809599b601ce03c8064804b016453c81eb05160a4415f84212c7a06ec141804d0cf6138a003c0592e4229e40128029057e01cc08780072c86013411f801b0529001ea11828300ee1c7c00384a100e205fc032407783f61e1412a8283093619ec53a407394f20afc02c8099005601cc007821d047a0bac17682f104de003cb908299057e00a40b0841500060924376807d10f211d2039d72100b202640128a79057e09b4401862b05921acc34482430d0a005c026837b24de01961f1824e804b0164b908a790b9618842f38021004a019426d82bf00e60a54138826f047a1a244938a2d0d9a05ac63a4073857e00843109721052a0bb416480698ee6200a032c6210bce0134a3180652e42)))) (q (q (ReplayFast.packedGroup 6 0x743ba8663005e14cc2ae8a7901d201ac2cf80e30dae425c04492a3017e010c08684f3004e025c6258070803b03a401792a30e760074092806080d7038c004811300d5009e00485330aba29e407180e901f6009c2bf81130109009e071800901d214fc2cf940923c24d9c013931080c300bc00485330aba29e495187430d1a296c50685cf0a2203dc009404781c60024074859f0dca48fa017c0e90162037c074833501c60024039808b005e38fc3a080dd0d761e548dd8af90202442a017c0e9001201cc045859f0b2e02ec071809302061c5c0c186b9012a0274aa29501008a14cc023802f00c2049a017c68d01d20cd40718009005e04cc0f980c1004a124a039c0e3001201ca096c3ff00f6000a095c44908823da2071c1c301be002488880e282530b1c1214127822608ea076c789197d010620b87890081026e3c480ec812b1e2404a408b8f12022a01ac09b0069013e027803481b3105c06c4123824600d207ec78901f9038e3c4823c8057038c01541258f120a5208fc28500550236046803482371e2409e41198f1204a208bc4b7005501c620b8070822b05e4015410f8f120602086c4172e01041e3c4900e810f021c015410588de00aa081c7890f9903fe3c482d281ef105c1b340f18f120c9a073c789250d038621c803481bb1e2461d40cf8f12199a063c7890e95030e3c49298818324d401a40bf882e336205ec92b006902ee3c48c048173105c7c440b5891600d2053c7892d1d028e2fb803481431e2499d409fac7a00d204ec7891635026620b868681271e244e44081af4e00aa036c02b2bae00d2031c4172ec9017e3c4975880b7087401a40598f12387202ad55b0069012e20b8374808f105c4b34043882e378201ec7890f0500ee42b8034805b105c14140258f121df200ec7890efd006e21e8034802706ac01a400b882e1282004c20301d25c8414c801b00565c8401485a50406162c0748009001603ac00e801300fa0fbc61b4013817e006c01597210026007a00ec02901d602fc060802b2e4201fc37480132baa23444b28c2d0bde32fc0f2926100c622347b54013801e56ec4ea923d0005002e004801b0056080c00e801501d214fc005802d001e08f401c807f0dd20cec00990ab2126435c14a82c3004900e601c889b113a375201ccdaf112e36b2016c01b0056007c0058009003600ac101801d002a03a429f807f0676004c01682948027427c86491030026421a016c2c30406006c01586e901d201fc0058009003a005429f802d0072434c84090d7007a027405e88c1296a00ec15882f101c100ee15f90c70e860b640d690da807303a400d802b0676080c374807f001600a42d2801d002a162c29f81ef004a423c08684bb008628cc46788d111e623e447d88b712ca235caa985ef09a218542c9971f018606840e09847082e422c2548454804b0274012402d808e0ac417890ad0f1a42ba012c03b017a23144609491296a28cc10786690d4e099c89f82b121ed004e01d8a33013a3972005c009003600acb908203003a0054074800b005a1584ab182bf147e14d414a826d05d60bb41788885003e004c401807f00da205c01286890cfa1ac4bbf84a4804b19e434281652efe4a5c252400b8096196c01080090b4a080c00d801d01d2155c3a1873b001600d40d58a39004a003c8c082950071009601597210052004c0128295048e1e0c054809f2439009641081ab04da0574244822b0c8633ec18e81ad259a07c4423880280271034347800300fa01fc012400b803a1d0c025865b0012006c01597210052169410180e9082e004c158829500aa06b4344823d02a21a14367800f063a108c24f801f00fe01640058df11fca107c7f74059879a0f14a0b81b303a9015600d80e9003a0ac418f84170e761d0c32d802b2e4216941018055001e0b24c329765282e069c66d8037003d015620a8401000602ec03e863880975c8400d801d002a03a4b56963d289a044401a82b101460a52023d09d214e426483e952d2c2228ca020c02b2e4200d4020800f205a02ec031889d1f8a1d5c65d404180561e0c04f80a0807f033c0658d1c8073007439d87430aae06ac015801501d214fc401902d020a215c3fa8a150652029a009c03528f201a40238fa104b211242208062801300740049643006a005401682b52e42080c074801302c21054020800300fe0162009c01d002a002401682b50e461d0c0a2964310a2046432d972100521694101801b01d2003c01f868902a200e434286cf1d2a50b455a840d00260f14073831300e203e201fc01d002a0024016873b0e8607dc4939643006a0ad439188510232196c00d802b0052169410180e9185e20fc00998bb01ce00dc02c94788013046432d97211c860024b2882c88013046432d803f003a005415a95631c8606cc00e82af2e42080c00a80e92ca2240c6db843d001200d201fce43003a005402a85610a6a0a34ad09563023206cc0258139003600acb9080290b4a080c07482ff188e016c02f800f007e031a02fc41310060814b93857880b709040c2833d012612cc30640558096328a01cc6cd0d11009e3708aaa803b026400e8a3f051a03a400d82030b4a00a4b90802b066a009c0d481ab190202d401c40278132007451f98430371007604c805501d2156c2ab801b00560cd410185a52e42) (q (ReplayFast.packedGroup 6 0x34652b8006819f03fc00340cb839e001a064d561000d031e00480c7000d03165ec80068187316400340918122001a060cfa1000d02fe08480068177071c00340afaeee001a053c7d5000d028e053800681430024051409d800e0024a73409b801252740034097800e00240504095a4be001a049d02d000d022e589800681131a440034087aa3a001a042d5cd000d017e004805f000d020e779800680b3001c004805881035904003407f8676001a039c33d000d01c6199800680db1e4c003406b8ea6001a033c72b000d018e3c6800680c31ca400340538e4e001a028c0092a16001a026c0091ec101260048f5c808f163c00340438b32001a020c59d000d00960128006807f1b94003403d911a001a018c897000d00be44d8006805700247af40278652001a011c0091f750076119800680372274003401180123eda005c0070b3e162c06b400780120adc00d80292e4200ac00e80230016045c003800f2222354c69d8c2b0ca601f430e80271a8e0934262896d175e09dc2eb80b3176617643f38865002a004409c972e804f00ac00d802900465c840058117000e003c615807d0c5600742ca82b7036a021c1fa8bb319e605c44689738800f002c01197210052309c015801d09d2187400d859500fa002c013944f000e04e401197210052206c0b988e328ae141c25d94fd11be24a4310817112ee55ec0d985cb022e0adc01884c326de137406280c9098e1324362802f007a354444c8d52807b0024027803b05725804046402f80125d8c3f381b500520adc03483a7075207d41b0835f03fe19dc0828709015e0004627963910a6018a003c0090c42005c2f2819b000e24640ce40278016008c00e802b0052006c0138139002e06e40cf802e804f00c403e803d004e350a01ec899080605346a2402f8056006c03e800b022e008c00e8029056e00c40178d4f1a8a354c2e38baf0be216e40408d088063002409f402f9132213c0c78d428017008c0149721183e0074015800b005e021c676402f801e349c00d958106463322005c0090052008c0058d2500565c8460f861d003601f468d801d056e348c017888b0b96349c01a8d7300da11741db8cec801700240159721004600a460f861d003601f468d801d0b2a0adc0058d23005e188401894fd0dbe20bc414817112ee23444ed84dd022a1d4406887251a4a01a4329983e80630024014802b003a008cb908c1f1a46006c03e8d1b12c225a4a5388b52946550c6768d05010221fa017c0091a36006c68f864f098a09dc33285d6804f131413b85d88017003c0118029056e006c043806901d611ec676800b007e48aa011c00900560074274801b0046009c30e815501de37e4540852f02720f8436f801703462bbc31b8f5d10120e6a013c0232e42325400497210046009c64b801b003a00ac64595ad12f623c4066888b1926021c62b8759090a0762013c0090036007401580232e42322cad6897b11e2003c64988ab18e6020415c95bd18ad008e004801d0036033401597210046009c0078031005e0ae4c2888ed12f24dbcb9b81668063002427488ab08d20564be28ca4805f31e444c8c76804f002400d802b003a008c08b80cd0b2a5c8465495ad12f62354bba8c40804703342ca807d0c3a053a00ec009003a00acb9082b70036008c7b48c8d1eae01f430e81550b36009c0078f67005e00c447488eb2876259461687e902be05d47b1882f032900c615b974b0aaa0204738402f804e0adcb908023191a0074015801b002e01b415c81391ce23bdc065847f09ed009e00e82b72e42008c64681550056187400d807d1ed23dac4458f67004e005c09c817511ba22dcae980871ce1009e15b80231ed23dac426802b00360074b908c8d02aa187403e81a3309255d447488eb127630b421281b48047002400e802b2e4200a415b801b022e008c7e48fa7196222642cd807d0c3a3f1c0139849097a021c5d94027803a045cb9082b719620554015861d003601f400b813902ea237445b81cb010e3a1a011c01d00565c8401482b70036008c44c8caf00fa0db400b806d057204e42dc8e6309ed008e007801d00565c8401482b7003632b4011801700da0ae409c8cef1cc213da011c0090c3a006c03e82b7001e3e8c2cd89a108c623ac25e8c2d3076056c0408f0c803b00a415b8d1d022e35040078ac6803707ac08f866280135c8406f801b001203a40e191110b3e0a64002807f0071006e06f800901d2006c011859f01fa065c00e402381d2049400480e3048e4e6400d87932735007601380e880370024074801d01e20184011802f007a167c018801a807b00bc01180e3001207341128042805f008c071800900ce008c03080e90b3e006c02680e9048e03a40308023003a00a40208016803700bc071800901d2158c699855d04d604c432480f501e6036402980510562006a011c00900460124022950080470024a27802901d20024071806b003a158c06786d5024e167c01e80e701e200bc39d8a150aba192404180c3001e1ff403780610ea206dc6bb80230152184c023922f248214244328fc480d70074078800900610186074801d004d010e00e80f114f2026c0718009058a0a7a013c02901d5007600485330aba00bc9518743003a0124018401d80d6007401780090a6615749518743002e0134094401d8012) (ReplayFast.packedGroup 6 0x1661ff800280af01cc00140558886000a029c071000501462318002809f12cc001404b80ce0042021c043002101260598010808f00247e2404580123f22020c0091fa900fe0048d78807b002465d403b8012318201bc3f5000500ce236800280630484001402f80123a12015c0091d25009e0048d4e8047002469f4021801233c200dc0091aa5004e00d8002801300bc001c011002600240019111289a003c3158f7f00a6008c7b980211d7e005422480250001008e0018009001e3dfca2681eb2e42325c88880231ed6062403e98a71a4e05544de40238022002400780032e42325cc538d27002651340f582ab1efd004e0108013289a0022010c0090006003c75f804b1efd004e00880130012000c010972105723afc7bf8c97016a18ac0f5804900a6349c0aa802301d6444400a802b106e3dccb8d81231cf2009c071937c8057000c15c8ebf07f2007a011cc2300110086b908009001e004401080130012000c75f8f7f192e5aec77f862b03c207ac024893f00a601047b985cb012e00049ee8865002a4f9cb8d960102460af425180a313e90086008802100260024001802b2e42008c75f8f7f192e5aec77f862b009224fc0298f73012e00049f0886500da4f9c9f288470ff6294a015c009102e000c0118f7f0c5601244234023801e002601180090076075c01f802b003a02f415c97210062032477e80331cee07ac23f807d010d00ae00481d700565c8401d80230062077477e97e9019200cc6ee81ea80670044011803b001200c406497e903ba198cabd82871ee21314040402bae42008c01d8009003a00c406481d7309e00ac73b40238046000c7be803b00120ae4c27972103ae39d4649802b80b20032011c0110012075c0219721192600ec77d80031efa003403e80c31cea02f47bd89211d7500360f5802a801300ec0088023006e00cc006801d2e4200c4064866102aa07ac0048f710b8e193c01e819f0346013c050403d802214c402381bf131e1d44bd240098022197433081eb017e00540aa85cb0bca002409c8045079e25f47ee4023801a00a400e97211a463dec7b38ae11926055401e805503d602b4011865f1ede01442e5800900ae022c41180db1ce9015600882ab0012013e3038054807b0044b908c931ece3dec0148d23001a00742fe862100123dbc1558022801b00a4b90800d0c42044c01b8d231ece324c7b780c1004500de0148037002200cc08986212e4200c40648f7102aa141403180aa806700c47b4400d801a0074b9086070c860324330865d03d6162c01d80331ed200c47b3403b8052348c01bc0311a4900ce008853102aa5d32011c011006e02b409c80d0801b00340149721019219840f5803901d200cc03d80311ed20244692400d803a5c84006803b009e023400b960100460afc53c94b31b6d008e00e803b002e013c046805f14d1000e00188732e42001a001c023007a4444001818900d1000e001816f00c20a640f540698022000c037806103d601040f08d251b5e3da403f806b0fed000e439800300390096b8d81b3012d000e03081eb00d201f401e80030022031c04e80b32129000e315865d002a0114c17801100fa631c0018f71004a52ca034c01100d2055403081eb008207844398113007a007432e81891ed214c403580c5019a06f405f81bf12f602ec73b8015033e23c403a81c50432085c070807680eb01d48d1802d289101a603081e1007a3492030c873009b513400e402b850e198a011c87300390046008804d00550046090801b009a008c0078010809b00bc026405183d60474088404d80a200f40264059834611e40444051801e035a025c0c700c2114c0004049805a00c40179721009601140288069000201e400e84130092324c15c881f0ca6213c02c86b929661fac4c48f6e80f35c84017803d005a0f8488898a7001e0054a598d27000e5f747b94069805e00f401880530136003c0264051805e01140259721007a21ac432844900a2007415c841280a35c8401683e12222629c00780152966349c003813b1ee501160228446809700bc01880c700c200042298617008b003c127403783d606ea016d8b5004b009406f883b289a00940d980eb2ca2513401281eb001e20d441c82bf006e00b402580b10566038a016c2bf00ca5c8401080cb250200b40ed8045011e038c20682ed04de0f7a01bd44d03d60bc4071402dae42039a012c099289a07ac88880b1002a119401286b700a10096888944d03d6026400b80b1002a11940dc81a7016e06a4007831f314e0194b9080a9107200947239873057e19e401640258d161a1400b81b9034e02dc0d4800f01320c7cc5380652e4202a4003944d03d6444441c8079057e14f400f807b006e062401280d300d2024409540798d161a14157802d819e00b406982ed089202e403c4099801e0194a2681eb314e20e40a280172f2e5e4406e853d14f2391c232805f01b2074c04c95e328f203e42248441017103ae04b805f306103a603f803881cf001c03d801e813f07ac04f40a9824200bc003846b1aa5001e0768006807300e400340a5814a001a00cc019000d007e00f8006806b02a40034009801200d2027c009009d00ce0198006806f00dc00340e3824a001a06fc0070012046a06ec0070012046206cc009021e001a069c0d3000d035e0048107000d))) (q (ReplayFast.packedGroup 4 0x5c840048291007600bc010803f00a20292004c0292e42000c004800d004e004c019800b001e011c01e80d500e9002e0f5804c8013000c021800500fa002404280268013233c45b8079004d000e0eb80ad0016015c001806f0022002402e8035000a042c46788b7294e01e402f802280230174013800503ae005c0088031008900460028155015a000c03780570062029c03588cf294e004403b85ed006e05ea00bc013000601bc05680570032075c007805b0122011a004c00300de02b402b800b2e42075c01d802f005200d401087f72ee602443a8806901ca0182001c003015a044c0eb80130062282401a8005004e001c03c88ed12f2017c022800f008d001e0188093001e00aa001c0050006007c0078038800b5c840098007001e00f2001c0ad000600b400c800b00f6001400a94b300b2017402b972103ae00c4013815500d605cc03981390c32002400b406b815a015c00c81d711ba238c45b88d300c6029c02d8044804f00c40098027001e006a030c06100fd006605680b1018e01aa004c0090031000e096800280ff0024a47800280235f2400840798396000a03bc457000501d6449801080e74d24001407188d6000a036c99d002101ae057801080d3002404a40678006251400840639342000a030c0030012398a02fc0830021) (q (ReplayFast.packedGroup 2 0x1240af94cb00d9001eb9080090006002c02b8013000e001403e800d003a00a402d802700c602444758047185a613c74e815e801b000c00580050062003c006804100ce0192006d111002a00c4c53800f0036513431580050012001c00580572e46240c012806500e2048a005c1eb0222000c006809f0052) (ReplayFast.packedGroup 0 0x1400380c70096000402a80530006013c0148027013e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37155 : (runProg 6 (evenMask 217) (s37155,get4 s37155 0) p37155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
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
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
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
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h84 h90 h94 h96 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37155 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z2995 u90 90) u126 126),(R Z6058 u70 70),(R u1 Z3 1)⟩,⟨Z894,Z4020,Z7070,Z894⟩,⟨Z1431,Z4888,(R Z7791 u94 94),Z1431⟩,⟨(R u107 Z2229 107),(R Z5454 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z161,(R (R Z3258 u111 111) u128 128),(R Z6716 u70 70),Z161⟩,⟨Z1093,(R Z4362 u126 126),Z7276,Z1093⟩,⟨Z1590,Z5008,Z1590,Z1590⟩,⟨(R u113 Z2510 113),Z5563,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z366,Z3500,Z6821,Z366⟩,⟨Z1186,Z4636,Z7451,Z1186⟩,⟨Z1853,(R Z5246 u90 90),Z1853,Z1853⟩,⟨(R Z2678 u84 84),Z5676,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z596,Z3707,(R Z6933 u70 70),Z596⟩,⟨Z1309,(R (R Z4797 u84 84) u126 126),(R Z7652 u94 94),Z1309⟩,⟨(R Z2043 u111 111),(R (R Z5343 u84 84) u90 90),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2836,Z5790,Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u107 Z3045 107),Z6350,(R u65 Z26 65)⟩,⟨Z958,Z4062,(R Z7128 u94 94),Z958⟩,⟨Z1477,Z4928,Z1477,Z1477⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5478,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨(R u1 Z200 1),Z3318,Z6738,(R u1 Z200 1)⟩,⟨Z1109,(R Z4456 u90 90),(R (R Z7344 u16 16) u94 94),Z1109⟩,⟨(R Z1622 u96 96),Z5030,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2526 49),(R Z5597 u90 90),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z400 u70 70),Z3553,Z6844,(R Z400 u70 70)⟩,⟨Z1206,(R Z4714 u126 126),Z7481,Z1206⟩,⟨Z1882,(R Z5273 u96 96),Z1882,Z1882⟩,⟨(R u113 Z2726 113),(R Z5713 u96 96),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 Z631 45),Z3769,(R Z6961 u70 70),(R u45 Z631 45)⟩,⟨Z1325,Z4820,Z7682,Z1325⟩,⟨Z2072,(R (R Z5371 u84 84) u126 126),Z2072,Z2072⟩,⟨Z2852,Z5817,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3100 u128 128),(R Z6458 u94 94),(R u1 Z44 1)⟩,⟨Z994,Z4118,Z7161,Z994⟩,⟨Z1520,(R Z4951 u84 84),Z1520,Z1520⟩,⟨(R u109 Z2322 109),Z5505,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z300,Z3372,(R Z6772 u16 16),Z300⟩,⟨(R (R Z1147 u70 70) u94 94),Z4528,(R Z7402 u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5193 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),(R Z5618 u90 90),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3601,Z6869,(R Z480 u14 14)⟩,⟨Z1223,Z4740,Z7541,Z1223⟩,⟨Z1950,Z5297,Z1950,Z1950⟩,⟨Z2776,Z5749,Z2776,Z2776⟩⟩,⟨⟨(R Z747 u16 16),Z3830,(R Z6987 u70 70),(R Z747 u16 16)⟩,⟨Z1391,(R Z4847 u126 126),(R Z7736 u94 94),Z1391⟩,⟨Z2094,(R Z5393 u84 84),Z2094,Z2094⟩,⟨Z2879,(R Z5848 u126 126),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3162 64),(R Z6594 u94 94),(R u65 Z118 65)⟩,⟨Z1042,(R Z4246 u126 126),Z7228,Z1042⟩,⟨Z1574,(R Z4977 u126 126),Z1574,Z1574⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),Z5529,(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨Z345,Z3434,Z6794,Z345⟩,⟨Z1163,(R Z4578 u96 96),Z7429,Z1163⟩,⟨Z1779,Z5219,Z1779,Z1779⟩,⟨Z2640,(R (R Z5648 u90 90) u126 126),Z2640,Z2640⟩⟩,⟨⟨(R u107 Z548 107),Z3652,(R Z6896 u70 70),(R u107 Z548 107)⟩,⟨Z1261,Z4778,(R Z7601 u94 94),Z1261⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z5320 u84 84),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2816,(R Z5767 u96 96),Z2816,Z2816⟩⟩,⟨⟨(R u112 (R u78 Z807 78) 112),Z3884,(R Z7010 u70 70),(R u112 (R u78 Z807 78) 112)⟩,⟨Z1413,(R Z4867 u96 96),Z7759,Z1413⟩,⟨Z2201,(R Z5421 u96 96),Z2201,Z2201⟩,⟨(R u113 Z2934 113),Z5981,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2999,(R Z6078 u70 70),(R u1 Z8 1)⟩,⟨Z905,Z4028,Z7083,Z905⟩,⟨Z1437,Z4893,Z7803,Z1437⟩,⟨(R u107 Z2234 107),Z5460,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z172,(R Z3263 u111 111),(R Z6721 u70 70),Z172⟩,⟨Z1097,Z4380,(R (R Z7298 u16 16) u94 94),Z1097⟩,⟨Z1609,(R Z5012 u96 96),Z1609,Z1609⟩,⟨(R u113 Z2514 113),Z5581,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3506,Z6825,(R Z377 u16 16)⟩,⟨Z1190,Z4660,(R Z7456 u94 94),Z1190⟩,⟨Z1862,(R Z5256 u126 126),Z1862,Z1862⟩,⟨(R u49 Z2682 49),(R Z5685 u126 126),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z603,Z3713,(R Z6938 u70 70),Z603⟩,⟨Z1313,(R Z4803 u96 96),(R Z7656 u94 94),Z1313⟩,⟨(R Z2048 u111 111),(R (R (R Z5350 u84 84) u90 90) u126 126),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2840,Z5795,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3063 64),Z6394,(R u65 Z30 65)⟩,⟨Z979,Z4076,Z7135,Z979⟩,⟨Z1492,(R Z4935 u126 126),Z1492,Z1492⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5485,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨(R u65 Z232 65),Z3322,Z6742,(R u65 Z232 65)⟩,⟨Z1113,Z4472,(R Z7355 u16 16),Z1113⟩,⟨(R u64 Z1629 64),Z5035,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2530 49),(R Z5601 u90 90),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3564,(R Z6850 u94 94),Z406⟩,⟨Z1211,(R Z4722 u126 126),Z7496,Z1211⟩,⟨Z1887,Z5278,Z1887,Z1887⟩,⟨Z2749,Z5722,Z2749,Z2749⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3799,(R Z6966 u70 70),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1333,Z4825,Z7695,Z1333⟩,⟨(R u112 Z2080 112),(R (R Z5375 u84 84) u96 96),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2856,Z5824,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3104 u128 128),(R Z6498 u94 94),(R u65 Z65 65)⟩,⟨Z998,(R Z4202 u90 90),(R Z7173 u16 16),Z998⟩,⟨Z1526,Z4957,Z1526,Z1526⟩,⟨(R u109 Z2326 109),(R Z5510 u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z307,Z3380,Z6781,Z307⟩,⟨Z1151,(R Z4546 u126 126),Z7407,Z1151⟩,⟨Z1744,(R (R Z5198 u84 84) u96 96),Z1744,Z1744⟩,⟨(R u49 Z2588 49),(R Z5624 u90 90),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3612,Z6874,(R u78 Z496 78)⟩,⟨Z1231,Z4744,(R Z7569 u94 94),Z1231⟩,⟨Z1959,Z5307,Z1959,Z1959⟩,⟨Z2783,(R Z5753 u96 96),Z2783,Z2783⟩⟩,⟨⟨Z752,Z3848,(R Z6995 u70 70),Z752⟩,⟨Z1395,Z4853,Z7741,Z1395⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5400 u84 84),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2888 u128 128),(R Z5852 u126 126),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3173 64),Z6618,(R u65 Z128 65)⟩,⟨Z1067,(R Z4254 u84 84),Z7238,Z1067⟩,⟨Z1578,(R Z4985 u90 90),Z1578,Z1578⟩,⟨(R u49 Z2491 49),(R Z5540 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z349,Z3462,Z6800,Z349⟩,⟨Z1167,(R Z4586 u96 96),Z7434,Z1167⟩,⟨(R u43 Z1789 43),Z5223,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2647,(R (R Z5652 u90 90) u126 126),Z2647,Z2647⟩⟩,⟨⟨(R u107 Z557 107),Z3660,(R (R Z6908 u70 70) u94 94),(R u107 Z557 107)⟩,⟨Z1279,Z4783,Z7608,Z1279⟩,⟨Z2017,(R (R Z5325 u84 84) u126 126),Z2017,Z2017⟩,⟨Z2820,(R (R Z5772 u96 96) u126 126),Z2820,Z2820⟩⟩,⟨⟨(R u112 (R u78 Z816 78) 112),Z3983,(R Z7016 u70 70),(R u112 (R u78 Z816 78) 112)⟩,⟨Z1417,(R Z4874 u126 126),(R Z7772 u94 94),Z1417⟩,⟨(R Z2206 u110 110),Z5425,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2958,Z5990,Z2958,Z2958⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z3028 107),Z6122,(R u1 Z18 1)⟩,⟨(R (R Z930 u84 84) u90 90),Z4040,Z7095,(R (R Z930 u84 84) u90 90)⟩,⟨(R (R Z1463 u84 84) u90 90),(R Z4901 u126 126),Z7843,(R (R Z1463 u84 84) u90 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5465 u96 96),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z189,(R u64 Z3269 64),(R Z6725 u70 70),Z189⟩,⟨Z1101,(R Z4416 u126 126),(R Z7322 u16 16),Z1101⟩,⟨Z1614,(R Z5017 u96 96),Z1614,Z1614⟩,⟨(R u113 Z2518 113),Z5585,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z385,Z3522,Z6833,Z385⟩,⟨Z1194,Z4670,Z7462,Z1194⟩,⟨Z1870,Z5264,Z1870,Z1870⟩,⟨(R u113 Z2708 113),(R Z5703 u126 126),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z609,Z3724,(R Z6942 u70 70),Z609⟩,⟨Z1317,Z4809,Z7662,Z1317⟩,⟨Z2053,(R Z5359 u84 84),Z2053,Z2053⟩,⟨Z2844,(R Z5800 u126 126),Z2844,Z2844⟩⟩⟩,⟨⟨⟨Z35,Z3076,(R Z6414 u94 94),Z35⟩,⟨(R Z984 u84 84),Z4088,(R Z7140 u94 94),(R Z984 u84 84)⟩,⟨Z1509,(R (R Z4939 u84 84) u90 90),Z1509,Z1509⟩,⟨(R u107 Z2277 107),Z5491,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z244 u70 70),Z3328,Z6753,(R Z244 u70 70)⟩,⟨Z1125,Z4498,(R (R Z7363 u16 16) u94 94),Z1125⟩,⟨Z1636,Z5041,Z1636,Z1636⟩,⟨(R u113 Z2550 113),(R (R Z5608 u90 90) u96 96),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3578,Z6856,(R u65 Z434 65)⟩,⟨Z1215,(R Z4730 u126 126),Z7508,Z1215⟩,⟨(R u45 Z1892 45),Z5284,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2757,(R Z5730 u126 126),Z2757,Z2757⟩⟩,⟨⟨(R u109 Z664 109),Z3814,(R Z6974 u70 70),(R u109 Z664 109)⟩,⟨Z1365,(R Z4834 u90 90),(R Z7703 u94 94),Z1365⟩,⟨(R u112 Z2084 112),(R (R Z5381 u84 84) u96 96),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u64 Z2860 64),Z5832,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R u45 Z3121 45),(R Z6534 u94 94),(R Z87 u70 70)⟩,⟨Z1002,(R Z4216 u96 96),(R Z7186 u16 16),Z1002⟩,⟨Z1534,(R Z4964 u126 126),Z1534,Z1534⟩,⟨(R u45 Z2335 45),(R Z5514 u90 90),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z315,Z3394,Z6785,Z315⟩,⟨Z1155,(R Z4554 u96 96),(R Z7414 u94 94),Z1155⟩,⟨Z1756,(R Z5205 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2605 113),(R Z5631 u90 90),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3616,(R (R Z6885 u16 16) u70 70),(R Z509 u90 90)⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z4749 u126 126),Z7574,(R (R Z1249 u84 84) u96 96)⟩,⟨Z1964,Z5311,Z1964,Z1964⟩,⟨Z2787,(R Z5758 u96 96),Z2787,Z2787⟩⟩,⟨⟨Z758,Z3864,(R Z6999 u70 70),Z758⟩,⟨Z1400,Z4858,Z7745,Z1400⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5413 u84 84) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2892 u128 128),(R Z5860 u126 126),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3183,Z6646,Z146⟩,⟨Z1072,(R (R Z4276 u84 84) u96 96),(R Z7248 u94 94),Z1072⟩,⟨Z1582,(R Z4990 u90 90),Z1582,Z1582⟩,⟨(R u49 Z2496 49),(R Z5544 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z353,Z3467,Z6806,Z353⟩,⟨Z1178,Z4608,Z7442,Z1178⟩,⟨(R u107 Z1827 107),(R Z5233 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2659,(R Z5661 u126 126),Z2659,Z2659⟩⟩,⟨⟨Z579,Z3679,(R (R Z6917 u16 16) u70 70),Z579⟩,⟨Z1296,(R Z4787 u84 84),(R Z7634 u94 94),Z1296⟩,⟨Z2022,(R (R Z5330 u84 84) u96 96),Z2022,Z2022⟩,⟨Z2827,(R (R Z5777 u96 96) u126 126),Z2827,Z2827⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4000 u90 90),(R Z7023 u70 70),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1423,Z4879,(R Z7778 u94 94),Z1423⟩,⟨(R u43 Z2216 43),Z5430,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2968,Z6005,Z2968,Z2968⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u107 Z3037 107),Z6298,(R u65 Z22 65)⟩,⟨(R Z934 u90 90),(R Z4044 u126 126),Z7110,(R Z934 u90 90)⟩,⟨Z1467,Z4923,Z1467,Z1467⟩,⟨(R u43 Z2246 43),(R Z5470 u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z193 u84 84),(R u64 Z3277 64),Z6733,(R Z193 u84 84)⟩,⟨Z1105,(R (R Z4430 u90 90) u96 96),(R Z7333 u16 16),Z1105⟩,⟨Z1618,Z5023,Z1618,Z1618⟩,⟨Z2522,(R Z5591 u90 90),Z2522,Z2522⟩⟩,⟨⟨Z396,Z3546,Z6840,Z396⟩,⟨Z1198,(R Z4688 u126 126),Z7474,Z1198⟩,⟨Z1877,(R Z5268 u96 96),Z1877,Z1877⟩,⟨(R u113 Z2718 113),(R Z5708 u96 96),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z613,Z3741,(R (R Z6950 u70 70) u94 94),Z613⟩,⟨Z1321,(R Z4813 u90 90),Z7673,Z1321⟩,⟨Z2061,(R Z5364 u84 84),Z2061,Z2061⟩,⟨(R u64 Z2848 64),Z5813,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3093,Z6430,(R u1 Z40 1)⟩,⟨Z990,Z4108,Z7148,Z990⟩,⟨(R Z1515 u94 94),(R Z4946 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2308 45),Z5496,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z270,Z3351,Z6758,Z270⟩,⟨(R Z1143 u94 94),(R Z4514 u96 96),(R Z7390 u16 16),(R Z1143 u94 94)⟩,⟨(R Z1646 u16 16),Z5053,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2554 113),(R (R Z5613 u90 90) u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z459,Z3589,Z6860,Z459⟩,⟨Z1219,Z4736,Z7528,Z1219⟩,⟨(R u109 Z1930 109),(R Z5290 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2764,Z5737,Z2764,Z2764⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z3820,(R Z6978 u70 70),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1387,(R Z4839 u96 96),Z7727,Z1387⟩,⟨(R u112 Z2089 112),(R Z5386 u84 84),(R u112 Z2089 112),(R u112 Z2089 112)⟩,⟨Z2872,Z5836,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 Z3150 109),(R Z6578 u94 94),(R u1 Z100 1)⟩,⟨Z1006,Z4238,Z7194,Z1006⟩,⟨(R Z1544 u14 14),Z4970,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5520 u90 90),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z323,Z3417,Z6789,Z323⟩,⟨Z1159,(R Z4564 u96 96),Z7424,Z1159⟩,⟨Z1772,Z5211,Z1772,Z1772⟩,⟨(R u113 Z2616 113),(R Z5637 u90 90),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3633,(R Z6891 u70 70),(R u43 Z531 43)⟩,⟨Z1254,(R Z4771 u90 90),Z7593,Z1254⟩,⟨Z1975,(R Z5316 u84 84),Z1975,Z1975⟩,⟨Z2807,(R Z5762 u96 96),Z2807,Z2807⟩⟩,⟨⟨(R Z775 u111 111),Z3875,(R (R Z7004 u70 70) u94 94),(R Z775 u111 111)⟩,⟨Z1409,(R Z4862 u96 96),Z7751,Z1409⟩,⟨Z2177,(R (R Z5417 u84 84) u126 126),Z2177,Z2177⟩,⟨(R u49 Z2911 49),Z5870,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨Z156,Z3237,Z6682,Z156⟩,⟨Z1083,Z4337,(R Z7258 u94 94),Z1083⟩,⟨Z1586,(R Z5000 u126 126),Z1586,Z1586⟩,⟨(R u113 Z2506 113),(R Z5550 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z359,Z3493,Z6812,Z359⟩,⟨Z1182,Z4618,Z7447,Z1182⟩,⟨Z1837,(R Z5241 u90 90),Z1837,Z1837⟩,⟨Z2671,(R Z5668 u96 96),Z2671,Z2671⟩⟩,⟨⟨Z589,Z3684,(R (R (R Z6923 u16 16) u70 70) u94 94),Z589⟩,⟨(R Z1304 u90 90),(R Z4792 u84 84),Z7646,(R Z1304 u90 90)⟩,⟨Z2029,(R (R Z5338 u84 84) u126 126),Z2029,Z2029⟩,⟨Z2832,(R Z5785 u96 96),Z2832,Z2832⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4011 u96 96),(R Z7031 u70 70),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1427,Z4883,(R Z7784 u94 94),Z1427⟩,⟨(R u43 Z2224 43),(R Z5439 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2975,(R Z6042 u70 70),Z2975,Z2975⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2996 u90 90),(R Z6062 u70 70),(R u1 Z4 1)⟩,⟨Z898,Z4023,Z7072,Z898⟩,⟨Z1432,Z4890,(R Z7792 u94 94),Z1432⟩,⟨(R u107 Z2230 107),Z5455,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z162,(R (R Z3260 u111 111) u128 128),(R Z6717 u70 70),Z162⟩,⟨Z1094,(R Z4364 u126 126),(R Z7294 u16 16),Z1094⟩,⟨Z1591,Z5009,Z1591,Z1591⟩,⟨(R u113 Z2511 113),Z5569,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z369,Z3501,Z6822,Z369⟩,⟨Z1187,Z4640,(R Z7453 u94 94),Z1187⟩,⟨Z1856,Z5247,Z1856,Z1856⟩,⟨(R Z2679 u84 84),Z5677,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z597,Z3708,(R Z6934 u70 70),Z597⟩,⟨Z1310,(R Z4798 u84 84),(R Z7653 u94 94),Z1310⟩,⟨(R Z2044 u111 111),(R (R Z5344 u84 84) u90 90),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2837,Z5792,Z2837,Z2837⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3047,(R Z6366 u94 94),(R u65 Z27 65)⟩,⟨Z959,Z4064,Z7131,Z959⟩,⟨Z1480,Z4930,Z1480,Z1480⟩,⟨(R u107 Z2270 107),(R Z5479 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u1 Z201 1),Z3319,(R Z6739 u94 94),(R u1 Z201 1)⟩,⟨Z1110,(R (R Z4462 u90 90) u126 126),(R Z7351 u16 16),Z1110⟩,⟨(R Z1623 u96 96),Z5032,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2527 49),(R (R Z5598 u90 90) u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z401 u70 70),Z3555,Z6845,(R Z401 u70 70)⟩,⟨Z1207,(R Z4716 u126 126),Z7483,Z1207⟩,⟨Z1884,(R Z5274 u96 96),Z1884,Z1884⟩,⟨Z2731,(R Z5714 u96 96),Z2731,Z2731⟩⟩,⟨⟨(R u45 Z634 45),Z3773,(R (R Z6962 u70 70) u94 94),(R u45 Z634 45)⟩,⟨Z1326,Z4822,Z7683,Z1326⟩,⟨Z2076,(R Z5372 u84 84),Z2076,Z2076⟩,⟨Z2853,Z5820,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3101 u128 128),Z6466,(R u1 Z45 1)⟩,⟨Z995,Z4120,Z7163,Z995⟩,⟨Z1521,Z4952,Z1521,Z1521⟩,⟨(R u109 Z2323 109),(R Z5506 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z302,Z3373,(R Z6773 u16 16),Z302⟩,⟨Z1148,Z4538,Z7403,Z1148⟩,⟨Z1731,(R Z5194 u84 84),Z1731,Z1731⟩,⟨Z2575,(R Z5621 u90 90),Z2575,Z2575⟩⟩,⟨⟨(R Z484 u14 14),Z3602,Z6870,(R Z484 u14 14)⟩,⟨Z1224,(R Z4741 u96 96),Z7552,Z1224⟩,⟨Z1953,Z5300,Z1953,Z1953⟩,⟨Z2779,(R Z5750 u126 126),Z2779,Z2779⟩⟩,⟨⟨(R Z748 u16 16),Z3842,(R (R Z6992 u70 70) u94 94),(R Z748 u16 16)⟩,⟨Z1392,(R Z4849 u96 96),(R Z7737 u94 94),Z1392⟩,⟨(R u112 Z2095 112),(R Z5394 u84 84),(R u112 Z2095 112),(R u112 Z2095 112)⟩,⟨Z2882,Z5849,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3169 64),Z6606,(R u65 Z125 65)⟩,⟨Z1063,(R Z4248 u126 126),(R Z7229 u94 94),Z1063⟩,⟨Z1575,(R Z4980 u90 90),Z1575,Z1575⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R Z5530 u126 126),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨Z346,Z3436,Z6796,Z346⟩,⟨Z1164,(R Z4580 u96 96),Z7430,Z1164⟩,⟨Z1780,(R Z5220 u126 126),Z1780,Z1780⟩,⟨Z2642,(R Z5649 u90 90),Z2642,Z2642⟩⟩,⟨⟨(R u107 Z551 107),Z3653,(R Z6897 u70 70),(R u107 Z551 107)⟩,⟨Z1275,Z4780,(R Z7602 u94 94),Z1275⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z5321 u84 84),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2817,(R Z5768 u96 96),Z2817,Z2817⟩⟩,⟨⟨(R u112 Z810 112),Z3886,(R Z7011 u70 70),(R u112 Z810 112)⟩,⟨Z1414,Z4868,Z7760,Z1414⟩,⟨(R Z2202 u110 110),Z5422,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2937 113),Z5982,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u43 Z3005 43),(R Z6086 u70 70),(R u1 Z9 1)⟩,⟨Z906,Z4035,(R Z7086 u94 94),Z906⟩,⟨Z1449,Z4898,Z7808,Z1449⟩,⟨(R u107 Z2238 107),Z5461,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z176,(R u64 Z3265 64),(R (R Z6722 u70 70) u94 94),Z176⟩,⟨Z1098,(R Z4384 u96 96),(R Z7303 u16 16),Z1098⟩,⟨Z1610,(R Z5013 u96 96),Z1610,Z1610⟩,⟨(R u113 Z2515 113),(R Z5582 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3517,Z6826,(R Z378 u16 16)⟩,⟨Z1191,Z4664,(R Z7457 u94 94),Z1191⟩,⟨Z1863,Z5257,Z1863,Z1863⟩,⟨(R u49 Z2686 49),Z5689,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z605,Z3716,(R Z6939 u70 70),Z605⟩,⟨Z1314,Z4804,(R Z7657 u94 94),Z1314⟩,⟨Z2049,(R (R Z5353 u84 84) u96 96),Z2049,Z2049⟩,⟨Z2841,Z5796,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3065 64),Z6402,(R u65 Z31 65)⟩,⟨Z980,Z4080,(R Z7137 u94 94),Z980⟩,⟨Z1503,Z4936,Z1503,Z1503⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z5486 u126 126),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3323,Z6743,(R u65 Z233 65)⟩,⟨Z1114,(R Z4474 u96 96),(R Z7357 u16 16),Z1114⟩,⟨Z1630,Z5038,Z1630,Z1630⟩,⟨(R u49 Z2531 49),(R Z5604 u90 90),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3572,(R Z6851 u94 94),(R u1 Z408 1)⟩,⟨Z1212,(R Z4724 u126 126),Z7502,Z1212⟩,⟨Z1888,Z5281,Z1888,Z1888⟩,⟨Z2750,(R Z5723 u126 126),Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3800,(R Z6967 u70 70),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1360,(R Z4827 u90 90),(R Z7697 u94 94),Z1360⟩,⟨Z2081,(R (R Z5378 u84 84) u96 96),Z2081,Z2081⟩,⟨(R u64 Z2857 64),Z5825,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3105,Z6506,(R u65 Z69 65)⟩,⟨Z999,Z4210,(R Z7177 u16 16),Z999⟩,⟨Z1528,Z4959,Z1528,Z1528⟩,⟨(R u109 Z2327 109),(R (R Z5511 u90 90) u96 96),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z308,Z3384,Z6782,Z308⟩,⟨Z1152,(R Z4548 u126 126),Z7408,Z1152⟩,⟨Z1746,(R Z5199 u84 84),Z1746,Z1746⟩,⟨(R u113 Z2602 113),(R Z5628 u90 90),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3613,Z6875,(R u78 Z498 78)⟩,⟨Z1237,Z4745,Z7571,Z1237⟩,⟨Z1961,(R Z5308 u126 126),Z1961,Z1961⟩,⟨(R Z2784 u126 126),(R Z5754 u96 96),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z753,Z3854,(R Z6996 u70 70),Z753⟩,⟨Z1397,Z4855,Z7742,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5401 u84 84) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2889,Z5857,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3174 64),Z6630,(R u65 Z130 65)⟩,⟨Z1068,(R Z4256 u84 84),(R Z7239 u94 94),Z1068⟩,⟨Z1579,(R Z4987 u90 90),Z1579,Z1579⟩,⟨(R u49 Z2492 49),Z5541,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z350,Z3463,Z6801,Z350⟩,⟨Z1175,(R Z4588 u96 96),(R Z7435 u94 94),Z1175⟩,⟨(R u107 Z1815 107),Z5224,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,(R Z5653 u96 96),Z2648,Z2648⟩⟩,⟨⟨(R u107 Z558 107),Z3671,(R Z6909 u70 70),(R u107 Z558 107)⟩,⟨Z1280,(R Z4784 u84 84),Z7619,Z1280⟩,⟨Z2018,(R Z5326 u84 84),Z2018,Z2018⟩,⟨Z2821,(R Z5773 u96 96),Z2821,Z2821⟩⟩,⟨⟨(R u112 (R u78 Z818 78) 112),Z3984,(R Z7017 u70 70),(R u112 (R u78 Z818 78) 112)⟩,⟨Z1419,Z4875,(R Z7774 u94 94),Z1419⟩,⟨(R u43 Z2210 43),Z5427,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2959,Z5991,Z2959,Z2959⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z3031 107),Z6158,(R u65 Z19 65)⟩,⟨(R (R Z931 u84 84) u90 90),(R Z4041 u126 126),(R Z7098 u94 94),(R (R Z931 u84 84) u90 90)⟩,⟨(R (R Z1464 u84 84) u96 96),Z4902,(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨Z2242,(R Z5466 u96 96),Z2242,Z2242⟩⟩,⟨⟨(R Z190 u84 84),(R u64 Z3271 64),(R Z6726 u70 70),(R Z190 u84 84)⟩,⟨Z1102,Z4418,(R (R Z7323 u16 16) u94 94),Z1102⟩,⟨Z1615,(R Z5018 u96 96),Z1615,Z1615⟩,⟨(R u113 Z2519 113),(R Z5586 u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z387,Z3524,Z6834,Z387⟩,⟨Z1195,Z4672,Z7463,Z1195⟩,⟨Z1874,Z5265,Z1874,Z1874⟩,⟨(R u113 Z2712 113),Z5704,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z610,Z3733,(R Z6943 u70 70),Z610⟩,⟨Z1318,Z4810,Z7667,Z1318⟩,⟨Z2055,(R Z5360 u84 84),Z2055,Z2055⟩,⟨(R u64 Z2845 64),Z5801,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3080,Z6418,(R u1 Z36 1)⟩,⟨(R Z985 u84 84),Z4092,(R Z7141 u94 94),(R Z985 u84 84)⟩,⟨Z1510,(R Z4940 u84 84),Z1510,Z1510⟩,⟨(R u107 Z2278 107),(R Z5492 u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z263,Z3335,Z6754,Z263⟩,⟨Z1128,Z4500,(R (R Z7365 u16 16) u94 94),Z1128⟩,⟨(R u64 Z1638 64),(R Z5045 u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2551 113),(R (R Z5609 u90 90) u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3581,Z6857,(R u65 Z440 65)⟩,⟨Z1216,(R Z4732 u126 126),(R Z7522 u94 94),Z1216⟩,⟨(R u109 Z1918 109),Z5286,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2758,Z5734,Z2758,Z2758⟩⟩,⟨⟨(R u78 Z698 78),Z3816,(R Z6975 u70 70),(R u78 Z698 78)⟩,⟨Z1371,(R Z4835 u90 90),Z7708,Z1371⟩,⟨(R u112 Z2086 112),(R Z5382 u84 84),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2867,(R Z5833 u126 126),Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z88,(R u109 Z3143 109),Z6542,Z88⟩,⟨Z1003,Z4220,Z7191,Z1003⟩,⟨Z1537,Z4965,Z1537,Z1537⟩,⟨(R u45 Z2337 45),(R Z5517 u90 90),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z318,Z3395,Z6786,Z318⟩,⟨Z1156,(R Z4556 u96 96),Z7417,Z1156⟩,⟨Z1768,(R (R Z5206 u84 84) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2612 113),(R Z5634 u90 90),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z512,Z3618,(R Z6886 u70 70),Z512⟩,⟨(R Z1251 u96 96),Z4750,Z7584,(R Z1251 u96 96)⟩,⟨Z1965,(R Z5312 u126 126),Z1965,Z1965⟩,⟨Z2795,(R (R Z5759 u96 96) u126 126),Z2795,Z2795⟩⟩,⟨⟨(R Z772 u111 111),Z3866,(R (R Z7001 u70 70) u94 94),(R Z772 u111 111)⟩,⟨Z1401,(R Z4859 u96 96),Z7748,Z1401⟩,⟨Z2155,(R Z5414 u84 84),Z2155,Z2155⟩,⟨Z2893,Z5861,Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z147,Z3211,Z6658,Z147⟩,⟨Z1076,(R Z4288 u84 84),Z7250,Z1076⟩,⟨Z1583,(R Z4992 u96 96),Z1583,Z1583⟩,⟨(R u49 Z2499 49),(R Z5547 u96 96),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z354,Z3488,Z6808,Z354⟩,⟨Z1179,Z4612,(R Z7444 u94 94),Z1179⟩,⟨(R u107 Z1828 107),Z5234,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2662,Z5662,Z2662,Z2662⟩⟩,⟨⟨(R Z586 u16 16),Z3680,(R (R Z6919 u16 16) u70 70),(R Z586 u16 16)⟩,⟨Z1299,(R Z4788 u84 84),Z7638,Z1299⟩,⟨Z2025,(R Z5331 u84 84),Z2025,Z2025⟩,⟨Z2828,(R Z5778 u96 96),Z2828,Z2828⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4004,(R Z7027 u70 70),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1424,Z4880,(R Z7780 u94 94),Z1424⟩,⟨(R u43 Z2218 43),(R Z5432 u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2970,Z6006,Z2970,Z2970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u107 Z3041 107),Z6302,(R u65 Z23 65)⟩,⟨Z936,Z4046,Z7114,Z936⟩,⟨Z1468,(R Z4924 u90 90),Z1468,Z1468⟩,⟨(R u43 Z2250 43),(R (R Z5471 u96 96) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z194,(R u64 Z3279 64),Z6734,Z194⟩,⟨Z1106,(R (R Z4432 u90 90) u96 96),(R (R Z7334 u16 16) u94 94),Z1106⟩,⟨(R Z1619 u96 96),Z5026,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2523 49),(R Z5594 u90 90),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z397,Z3547,Z6841,Z397⟩,⟨Z1199,Z4690,Z7475,Z1199⟩,⟨Z1878,(R Z5269 u96 96),Z1878,Z1878⟩,⟨(R u113 Z2719 113),(R Z5709 u96 96),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z615,Z3756,(R Z6954 u70 70),Z615⟩,⟨Z1322,Z4815,Z7675,Z1322⟩,⟨Z2062,(R Z5365 u84 84),Z2062,Z2062⟩,⟨(R u64 Z2849 64),(R Z5814 u126 126),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3094,Z6434,(R u1 Z41 1)⟩,⟨Z991,Z4112,Z7149,Z991⟩,⟨(R Z1516 u94 94),(R Z4948 u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2310 45),(R Z5497 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z271 u14 14),Z3352,(R Z6767 u16 16),(R Z271 u14 14)⟩,⟨(R Z1144 u70 70),(R Z4516 u96 96),Z7398,(R Z1144 u70 70)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5054 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z5614 u90 90) u96 96),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z463,Z3591,Z6863,Z463⟩,⟨Z1220,Z4737,Z7529,Z1220⟩,⟨(R u109 Z1931 109),Z5291,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2770,(R Z5741 u126 126),Z2770,Z2770⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z3821,(R Z6979 u70 70),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1388,Z4841,(R Z7733 u94 94),Z1388⟩,⟨(R u112 Z2090 112),(R Z5387 u84 84),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z2873,(R Z5837 u126 126),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z3151 109),(R Z6582 u94 94),(R u65 Z115 65)⟩,⟨Z1007,Z4240,Z7200,Z1007⟩,⟨(R Z1545 u14 14),Z4972,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u112 Z2479 112),Z5521,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z332,Z3418,Z6790,Z332⟩,⟨Z1160,(R Z4568 u96 96),(R Z7425 u94 94),Z1160⟩,⟨Z1774,(R Z5212 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2617 113),(R Z5639 u90 90),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3635,(R (R Z6892 u70 70) u94 94),(R u107 Z542 107)⟩,⟨Z1255,Z4772,(R Z7598 u94 94),Z1255⟩,⟨Z1981,(R (R Z5317 u84 84) u96 96),Z1981,Z1981⟩,⟨Z2809,(R Z5764 u96 96),Z2809,Z2809⟩⟩,⟨⟨(R Z776 u111 111),Z3876,(R (R Z7005 u70 70) u94 94),(R Z776 u111 111)⟩,⟨Z1410,(R Z4864 u96 96),Z7754,Z1410⟩,⟨Z2178,(R Z5418 u90 90),Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R Z5871 u126 126),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z158,Z3248,Z6690,Z158⟩,⟨Z1089,Z4338,(R Z7260 u94 94),Z1089⟩,⟨Z1587,(R Z5002 u96 96),Z1587,Z1587⟩,⟨(R u113 Z2507 113),Z5556,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z360,Z3495,Z6813,Z360⟩,⟨Z1183,Z4620,Z7448,Z1183⟩,⟨Z1843,(R Z5243 u90 90),Z1843,Z1843⟩,⟨Z2675,(R Z5669 u96 96),Z2675,Z2675⟩⟩,⟨⟨(R Z590 u16 16),Z3688,(R (R Z6927 u16 16) u70 70),(R Z590 u16 16)⟩,⟨(R Z1305 u90 90),(R Z4793 u84 84),Z7647,(R Z1305 u90 90)⟩,⟨Z2032,(R Z5339 u84 84),Z2032,Z2032⟩,⟨Z2833,(R (R Z5786 u96 96) u126 126),Z2833,Z2833⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4012 u96 96),(R Z7032 u70 70),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1428,Z4885,(R Z7787 u94 94),Z1428⟩,⟨(R u43 Z2225 43),(R (R Z5441 u90 90) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2986,(R Z6046 u70 70),Z2986,Z2986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2997 u90 90) u126 126),(R (R Z6066 u70 70) u94 94),(R u1 Z5 1)⟩,⟨Z899,Z4024,(R Z7073 u94 94),Z899⟩,⟨Z1433,Z4891,Z7797,Z1433⟩,⟨(R u107 Z2232 107),Z5456,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z164,(R (R Z3261 u111 111) u128 128),(R Z6718 u70 70),Z164⟩,⟨Z1095,Z4378,(R Z7296 u16 16),Z1095⟩,⟨Z1592,(R Z5010 u126 126),Z1592,Z1592⟩,⟨(R u113 Z2512 113),(R Z5570 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z372,Z3503,Z6823,Z372⟩,⟨Z1188,(R Z4644 u126 126),(R Z7454 u94 94),Z1188⟩,⟨Z1858,(R Z5248 u96 96),Z1858,Z1858⟩,⟨(R Z2680 u84 84),(R Z5678 u126 126),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z599,Z3710,(R Z6936 u70 70),Z599⟩,⟨Z1311,Z4799,(R Z7654 u94 94),Z1311⟩,⟨(R Z2046 u111 111),(R (R Z5348 u84 84) u90 90),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2838,Z5793,Z2838,Z2838⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3052,Z6374,(R u65 Z28 65)⟩,⟨Z960,Z4068,Z7132,Z960⟩,⟨Z1489,Z4933,Z1489,Z1489⟩,⟨(R u107 Z2271 107),Z5480,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3320,Z6740,(R u1 Z206 1)⟩,⟨Z1111,(R Z4466 u90 90),(R (R Z7353 u16 16) u94 94),Z1111⟩,⟨Z1626,Z5033,Z1626,Z1626⟩,⟨(R u49 Z2528 49),(R Z5599 u90 90),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3557,Z6846,(R Z402 u70 70)⟩,⟨Z1209,Z4718,Z7484,Z1209⟩,⟨Z1885,(R (R Z5275 u96 96) u126 126),Z1885,Z1885⟩,⟨Z2734,(R (R Z5715 u96 96) u126 126),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3774,(R Z6964 u70 70),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1327,Z4823,(R Z7688 u94 94),Z1327⟩,⟨(R u112 Z2077 112),(R (R Z5373 u84 84) u96 96),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R u64 Z2854 64),(R Z5821 u126 126),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3102,Z6474,(R u65 Z63 65)⟩,⟨Z996,(R Z4192 u84 84),Z7164,Z996⟩,⟨Z1523,Z4955,Z1523,Z1523⟩,⟨(R u109 Z2324 109),Z5507,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z304,Z3375,Z6779,Z304⟩,⟨Z1149,Z4540,Z7405,Z1149⟩,⟨Z1742,(R Z5196 u84 84),Z1742,Z1742⟩,⟨(R u49 Z2576 49),(R Z5622 u90 90),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z485 u14 14),Z3606,Z6871,(R Z485 u14 14)⟩,⟨Z1225,Z4742,Z7557,Z1225⟩,⟨Z1955,(R Z5301 u126 126),Z1955,Z1955⟩,⟨(R Z2781 u126 126),Z5751,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z749 u16 16),Z3845,(R Z6993 u70 70),(R Z749 u16 16)⟩,⟨Z1393,Z4850,(R Z7738 u94 94),Z1393⟩,⟨Z2098,(R Z5396 u84 84),Z2098,Z2098⟩,⟨Z2885,(R Z5850 u126 126),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3171 64),Z6610,(R u65 Z126 65)⟩,⟨Z1064,Z4250,Z7230,Z1064⟩,⟨Z1576,(R (R Z4981 u90 90) u96 96),Z1576,Z1576⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z5532 u96 96),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩⟩,⟨⟨Z347,Z3439,(R Z6797 u94 94),Z347⟩,⟨Z1165,(R (R Z4582 u96 96) u126 126),Z7431,Z1165⟩,⟨Z1781,Z5221,Z1781,Z1781⟩,⟨Z2645,(R (R Z5650 u90 90) u126 126),Z2645,Z2645⟩⟩,⟨⟨(R u107 Z554 107),Z3654,(R Z6898 u70 70),(R u107 Z554 107)⟩,⟨Z1276,Z4781,(R Z7603 u94 94),Z1276⟩,⟨Z1996,(R Z5323 u84 84),Z1996,Z1996⟩,⟨Z2818,(R Z5770 u96 96),Z2818,Z2818⟩⟩,⟨⟨(R u112 Z812 112),Z3975,(R Z7012 u70 70),(R u112 Z812 112)⟩,⟨Z1415,Z4870,Z7763,Z1415⟩,⟨(R Z2203 u110 110),Z5423,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2942,Z5986,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u43 Z3009 43),(R Z6094 u70 70),(R u1 Z12 1)⟩,⟨Z907,Z4036,Z7087,Z907⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R Z4899 u126 126),Z7809,(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2239 107),(R Z5462 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z178,(R u64 Z3266 64),(R Z6723 u70 70),Z178⟩,⟨Z1099,Z4392,(R Z7305 u16 16),Z1099⟩,⟨Z1611,(R Z5014 u96 96),Z1611,Z1611⟩,⟨(R u113 Z2516 113),Z5583,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3519,Z6829,(R Z379 u16 16)⟩,⟨Z1192,(R Z4666 u126 126),(R Z7458 u94 94),Z1192⟩,⟨Z1864,(R Z5258 u96 96),Z1864,Z1864⟩,⟨(R u49 Z2688 49),Z5690,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z607,Z3719,(R Z6940 u70 70),Z607⟩,⟨Z1315,Z4805,(R Z7658 u94 94),Z1315⟩,⟨Z2050,(R Z5354 u84 84),Z2050,Z2050⟩,⟨(R u64 Z2842 64),Z5798,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3067,Z6406,(R u65 Z32 65)⟩,⟨Z982,(R Z4082 u96 96),(R Z7138 u94 94),Z982⟩,⟨Z1506,(R Z4937 u84 84),Z1506,Z1506⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5487,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨(R u65 Z237 65),Z3325,Z6744,(R u65 Z237 65)⟩,⟨Z1115,Z4480,(R Z7360 u16 16),Z1115⟩,⟨(R u64 Z1632 64),Z5039,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2532 49),(R Z5605 u90 90),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3574,(R Z6852 u94 94),(R u1 Z411 1)⟩,⟨Z1213,Z4726,(R Z7503 u94 94),Z1213⟩,⟨Z1889,Z5282,Z1889,Z1889⟩,⟨Z2754,Z5724,Z2754,Z2754⟩⟩,⟨⟨(R u109 Z659 109),Z3810,(R Z6972 u70 70),(R u109 Z659 109)⟩,⟨Z1361,(R (R Z4828 u90 90) u96 96),(R Z7698 u94 94),Z1361⟩,⟨Z2082,(R (R Z5379 u84 84) u96 96),Z2082,Z2082⟩,⟨(R u64 Z2858 64),(R Z5826 u126 126),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u45 Z3108 45),Z6518,(R u65 Z70 65)⟩,⟨Z1000,Z4212,(R Z7178 u16 16),Z1000⟩,⟨Z1530,Z4962,Z1530,Z1530⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z5512 u90 90),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨Z309,Z3388,Z6783,Z309⟩,⟨Z1153,Z4550,Z7411,Z1153⟩,⟨Z1754,(R Z5201 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2603 113),(R Z5629 u90 90),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z500,Z3614,Z6878,Z500⟩,⟨Z1243,Z4747,Z7572,Z1243⟩,⟨Z1962,Z5309,Z1962,Z1962⟩,⟨(R Z2785 u126 126),(R Z5755 u96 96),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z755,Z3861,(R Z6997 u70 70),Z755⟩,⟨Z1398,Z4856,Z7743,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5402 u84 84),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2890 u128 128),(R Z5858 u126 126),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3176,Z6634,Z139⟩,⟨Z1070,(R (R Z4262 u84 84) u90 90),Z7240,Z1070⟩,⟨Z1580,(R Z4988 u90 90),Z1580,Z1580⟩,⟨(R u49 Z2494 49),(R Z5542 u96 96),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z351,Z3464,Z6802,Z351⟩,⟨Z1176,Z4592,Z7436,Z1176⟩,⟨(R u107 Z1818 107),(R Z5225 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2650,Z5659,Z2650,Z2650⟩⟩,⟨⟨Z559,Z3672,(R Z6912 u70 70),Z559⟩,⟨Z1292,(R Z4785 u84 84),Z7623,Z1292⟩,⟨Z2020,(R (R Z5327 u84 84) u90 90),Z2020,Z2020⟩,⟨Z2822,(R Z5775 u96 96),Z2822,Z2822⟩⟩,⟨⟨(R u112 Z821 112),(R Z3987 u84 84),(R Z7018 u70 70),(R u112 Z821 112)⟩,⟨Z1420,Z4876,(R Z7776 u94 94),Z1420⟩,⟨(R u43 Z2212 43),Z5428,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2962,(R Z5993 u94 94),Z2962,Z2962⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z3033 107),Z6182,(R u65 Z20 65)⟩,⟨(R Z932 u84 84),(R Z4042 u126 126),Z7108,(R Z932 u84 84)⟩,⟨(R (R (R Z1465 u84 84) u90 90) u96 96),(R Z4903 u126 126),(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R (R Z1465 u84 84) u90 90) u96 96)⟩,⟨(R u43 Z2244 43),(R Z5467 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z191 u84 84),(R u64 Z3273 64),(R Z6727 u70 70),(R Z191 u84 84)⟩,⟨Z1103,Z4420,(R Z7327 u16 16),Z1103⟩,⟨Z1616,(R (R Z5019 u96 96) u126 126),Z1616,Z1616⟩,⟨(R u113 Z2520 113),(R (R Z5588 u90 90) u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z388,Z3525,Z6837,Z388⟩,⟨Z1196,Z4680,Z7464,Z1196⟩,⟨Z1875,(R Z5266 u126 126),Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R Z5705 u126 126),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z611,Z3735,(R Z6944 u70 70),Z611⟩,⟨Z1319,(R Z4811 u126 126),Z7668,Z1319⟩,⟨Z2056,(R (R Z5361 u84 84) u126 126),Z2056,Z2056⟩,⟨Z2846,Z5811,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3082,Z6422,(R u1 Z38 1)⟩,⟨(R Z986 u84 84),Z4096,(R Z7142 u94 94),(R Z986 u84 84)⟩,⟨(R Z1513 u94 94),(R Z4941 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2301 45),Z5493,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3339,(R Z6755 u94 94),(R Z268 u14 14)⟩,⟨Z1134,Z4510,(R (R Z7366 u16 16) u94 94),Z1134⟩,⟨(R u64 Z1640 64),Z5051,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2552 113),(R (R Z5610 u90 90) u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3582,Z6858,(R u65 Z446 65)⟩,⟨Z1217,Z4734,Z7526,Z1217⟩,⟨(R u109 Z1924 109),Z5288,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2759,Z5735,Z2759,Z2759⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z3817,(R Z6976 u70 70),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1383,(R (R Z4836 u90 90) u126 126),Z7710,Z1383⟩,⟨Z2087,(R Z5383 u84 84),Z2087,Z2087⟩,⟨Z2869,Z5834,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 Z3145 109),Z6554,(R u1 Z89 1)⟩,⟨Z1004,Z4224,Z7192,Z1004⟩,⟨(R Z1540 u14 14),(R Z4966 u90 90),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5518 u90 90),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z320,Z3399,Z6787,Z320⟩,⟨Z1157,(R Z4560 u96 96),Z7418,Z1157⟩,⟨Z1770,(R Z5207 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2613 113),(R Z5635 u90 90),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3620,(R Z6888 u70 70),(R u43 Z519 43)⟩,⟨(R (R Z1252 u84 84) u96 96),(R Z4768 u84 84),(R Z7588 u94 94),(R (R Z1252 u84 84) u96 96)⟩,⟨Z1967,(R Z5313 u84 84),Z1967,Z1967⟩,⟨Z2796,(R Z5760 u96 96),Z2796,Z2796⟩⟩,⟨⟨(R Z773 u111 111),Z3868,(R (R Z7002 u70 70) u94 94),(R Z773 u111 111)⟩,⟨Z1407,(R Z4860 u96 96),Z7749,Z1407⟩,⟨Z2175,(R (R Z5415 u84 84) u126 126),Z2175,Z2175⟩,⟨(R u49 Z2898 49),(R Z5862 u126 126),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨Z148,(R u64 Z3216 64),Z6674,Z148⟩,⟨Z1077,(R (R Z4308 u84 84) u126 126),Z7255,Z1077⟩,⟨Z1584,Z4998,Z1584,Z1584⟩,⟨(R u49 Z2500 49),(R Z5548 u96 96),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z356,Z3489,(R Z6809 u94 94),Z356⟩,⟨Z1180,(R Z4614 u126 126),Z7445,Z1180⟩,⟨(R u107 Z1830 107),(R Z5236 u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2665,(R Z5663 u96 96),Z2665,Z2665⟩⟩,⟨⟨(R Z587 u16 16),Z3682,(R (R Z6920 u16 16) u70 70),(R Z587 u16 16)⟩,⟨(R Z1301 u90 90),(R (R Z4789 u84 84) u96 96),(R Z7643 u94 94),(R Z1301 u90 90)⟩,⟨Z2026,(R Z5332 u84 84),Z2026,Z2026⟩,⟨Z2830,(R Z5783 u96 96),Z2830,Z2830⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4008,(R Z7028 u70 70),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1425,(R Z4881 u126 126),(R Z7782 u94 94),Z1425⟩,⟨(R u43 Z2222 43),(R (R Z5433 u90 90) u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2971,Z6007,Z2971,Z2971⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u107 Z3042 107),(R Z6314 u94 94),(R u65 Z24 65)⟩,⟨Z941,Z4048,Z7115,Z941⟩,⟨Z1470,Z4926,Z1470,Z1470⟩,⟨(R u43 Z2251 43),(R Z5472 u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u1 Z195 1),(R u64 Z3282 64),Z6735,(R u1 Z195 1)⟩,⟨Z1107,(R Z4440 u90 90),(R Z7335 u16 16),Z1107⟩,⟨(R Z1620 u96 96),(R Z5027 u126 126),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u49 Z2524 49),(R Z5595 u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z398,Z3550,Z6842,Z398⟩,⟨Z1200,Z4692,Z7479,Z1200⟩,⟨Z1879,(R Z5270 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2720 113),(R Z5710 u96 96),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z617,Z3763,(R Z6955 u70 70),Z617⟩,⟨Z1323,(R Z4816 u96 96),Z7678,Z1323⟩,⟨Z2065,(R Z5366 u84 84),Z2065,Z2065⟩,⟨Z2850,Z5815,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3098,Z6438,(R u1 Z42 1)⟩,⟨Z992,(R Z4114 u126 126),Z7152,Z992⟩,⟨(R Z1517 u94 94),(R Z4949 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2311 45),Z5503,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3357,(R Z6769 u16 16),(R Z272 u14 14)⟩,⟨(R (R Z1145 u70 70) u94 94),Z4520,Z7399,(R (R Z1145 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5055,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z469,Z3596,Z6864,Z469⟩,⟨Z1221,(R Z4738 u90 90),(R Z7534 u94 94),Z1221⟩,⟨Z1939,Z5295,Z1939,Z1939⟩,⟨Z2772,Z5747,Z2772,Z2772⟩⟩,⟨⟨Z724,Z3823,(R Z6980 u70 70),Z724⟩,⟨Z1389,Z4843,(R Z7734 u94 94),Z1389⟩,⟨(R u112 Z2092 112),(R (R Z5388 u84 84) u126 126),(R u112 Z2092 112),(R u112 Z2092 112)⟩,⟨Z2876,(R Z5841 u126 126),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3153 u126 126),(R Z6586 u94 94),(R u65 Z116 65)⟩,⟨Z1008,Z4242,(R Z7218 u94 94),Z1008⟩,⟨Z1572,Z4975,Z1572,Z1572⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R Z5522 u96 96),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨Z336,Z3432,Z6791,Z336⟩,⟨Z1161,(R Z4574 u96 96),Z7427,Z1161⟩,⟨Z1775,Z5215,Z1775,Z1775⟩,⟨Z2626,(R Z5640 u90 90),Z2626,Z2626⟩⟩,⟨⟨(R u107 Z545 107),Z3639,(R Z6893 u70 70),(R u107 Z545 107)⟩,⟨Z1258,Z4773,(R Z7599 u94 94),Z1258⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z5318 u84 84),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2810,(R Z5765 u96 96),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z804 78),Z3878,(R (R Z7006 u70 70) u94 94),(R u78 Z804 78)⟩,⟨Z1411,(R Z4865 u96 96),Z7755,Z1411⟩,⟨Z2196,Z5419,Z2196,Z2196⟩,⟨(R u113 Z2924 113),(R Z5872 u126 126),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z159,Z3252,(R Z6713 u70 70),Z159⟩,⟨Z1090,Z4354,(R Z7261 u94 94),Z1090⟩,⟨Z1588,Z5003,Z1588,Z1588⟩,⟨(R u113 Z2508 113),(R Z5557 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z363,Z3496,Z6819,Z363⟩,⟨Z1184,Z4626,Z7449,Z1184⟩,⟨Z1849,(R Z5244 u90 90),Z1849,Z1849⟩,⟨(R Z2676 u84 84),(R (R Z5670 u96 96) u126 126),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z591 u16 16),Z3690,(R (R Z6928 u16 16) u70 70),(R Z591 u16 16)⟩,⟨Z1306,(R Z4795 u84 84),Z7648,Z1306⟩,⟨Z2038,(R (R Z5341 u84 84) u90 90),Z2038,Z2038⟩,⟨Z2834,(R Z5787 u96 96),Z2834,Z2834⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4015,(R Z7056 u16 16),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1429,Z4886,(R Z7788 u94 94),Z1429⟩,⟨(R u107 Z2226 107),Z5451,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2993 u126 126),(R Z6050 u70 70),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2998 u90 90) u126 126),(R Z6074 u70 70),(R u1 Z7 1)⟩,⟨Z904,Z4026,Z7078,Z904⟩,⟨Z1435,(R Z4892 u126 126),Z7798,Z1435⟩,⟨(R u107 Z2233 107),Z5457,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z165,(R (R Z3262 u111 111) u128 128),(R Z6719 u70 70),Z165⟩,⟨Z1096,Z4379,(R Z7297 u16 16),Z1096⟩,⟨Z1594,Z5011,Z1594,Z1594⟩,⟨(R u113 Z2513 113),Z5571,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3505,Z6824,(R Z375 u16 16)⟩,⟨Z1189,Z4648,(R Z7455 u94 94),Z1189⟩,⟨Z1859,Z5254,Z1859,Z1859⟩,⟨Z2681,Z5683,Z2681,Z2681⟩⟩,⟨⟨Z602,Z3712,(R (R Z6937 u70 70) u94 94),Z602⟩,⟨Z1312,Z4802,(R Z7655 u94 94),Z1312⟩,⟨(R Z2047 u111 111),(R (R Z5349 u84 84) u90 90),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2839,(R Z5794 u126 126),Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3057 64),Z6386,(R u65 Z29 65)⟩,⟨Z962,(R Z4070 u90 90),Z7133,Z962⟩,⟨Z1490,Z4934,Z1490,Z1490⟩,⟨(R u107 Z2272 107),Z5484,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3321,Z6741,(R u65 Z231 65)⟩,⟨Z1112,Z4470,(R Z7354 u16 16),Z1112⟩,⟨Z1627,(R Z5034 u126 126),Z1627,Z1627⟩,⟨(R u49 Z2529 49),(R Z5600 u90 90),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z405 u70 70),Z3559,(R Z6849 u94 94),(R Z405 u70 70)⟩,⟨Z1210,Z4720,(R Z7492 u94 94),Z1210⟩,⟨Z1886,(R Z5276 u96 96),Z1886,Z1886⟩,⟨Z2748,(R Z5716 u96 96),Z2748,Z2748⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3794,(R Z6965 u70 70),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1330,(R Z4824 u126 126),Z7693,Z1330⟩,⟨Z2078,(R (R Z5374 u84 84) u96 96),Z2078,Z2078⟩,⟨(R u64 Z2855 64),Z5822,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3103 u128 128),Z6478,(R u65 Z64 65)⟩,⟨Z997,Z4200,Z7167,Z997⟩,⟨Z1524,(R Z4956 u96 96),Z1524,Z1524⟩,⟨(R u109 Z2325 109),(R Z5508 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z305,Z3378,Z6780,Z305⟩,⟨Z1150,Z4544,Z7406,Z1150⟩,⟨Z1743,(R Z5197 u84 84),Z1743,Z1743⟩,⟨(R u49 Z2579 49),(R (R Z5623 u90 90) u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3608,Z6872,(R u78 Z492 78)⟩,⟨Z1230,Z4743,Z7558,Z1230⟩,⟨Z1956,Z5302,Z1956,Z1956⟩,⟨(R Z2782 u126 126),(R Z5752 u126 126),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z750,Z3847,(R Z6994 u70 70),Z750⟩,⟨Z1394,Z4852,(R Z7739 u94 94),Z1394⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5399 u84 84),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2887 u128 128),Z5851,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3172 64),Z6614,(R u65 Z127 65)⟩,⟨Z1065,Z4252,Z7234,Z1065⟩,⟨Z1577,(R Z4982 u90 90),Z1577,Z1577⟩,⟨(R u49 Z2490 49),Z5539,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z348,Z3460,Z6798,Z348⟩,⟨Z1166,(R (R Z4584 u96 96) u126 126),Z7432,Z1166⟩,⟨Z1782,(R Z5222 u90 90),Z1782,Z1782⟩,⟨Z2646,(R Z5651 u90 90),Z2646,Z2646⟩⟩,⟨⟨(R u107 Z556 107),Z3656,(R Z6905 u70 70),(R u107 Z556 107)⟩,⟨Z1278,(R Z4782 u126 126),Z7606,Z1278⟩,⟨Z2006,(R Z5324 u84 84),Z2006,Z2006⟩,⟨Z2819,(R Z5771 u96 96),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z814 78),Z3982,(R Z7013 u70 70),(R u78 Z814 78)⟩,⟨Z1416,Z4873,Z7764,Z1416⟩,⟨(R Z2204 u110 110),Z5424,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2946,Z5989,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u43 Z3018 43),Z6118,(R u1 Z16 1)⟩,⟨Z908,Z4039,Z7090,Z908⟩,⟨(R (R (R Z1461 u84 84) u90 90) u96 96),Z4900,Z7828,(R (R (R Z1461 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2240 107),(R Z5464 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z188 u84 84),(R u64 Z3268 64),(R Z6724 u70 70),(R Z188 u84 84)⟩,⟨Z1100,Z4408,(R (R Z7311 u16 16) u94 94),Z1100⟩,⟨Z1613,(R Z5015 u96 96),Z1613,Z1613⟩,⟨(R u113 Z2517 113),(R Z5584 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z384,Z3521,(R Z6830 u94 94),Z384⟩,⟨Z1193,(R Z4668 u126 126),(R Z7459 u94 94),Z1193⟩,⟨Z1866,Z5259,Z1866,Z1866⟩,⟨(R u49 Z2694 49),Z5702,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z608,Z3721,(R Z6941 u70 70),Z608⟩,⟨Z1316,Z4806,Z7660,Z1316⟩,⟨Z2052,(R Z5356 u84 84),Z2052,Z2052⟩,⟨Z2843,Z5799,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3070 64),Z6410,(R u65 Z34 65)⟩,⟨(R Z983 u84 84),(R Z4084 u96 96),(R Z7139 u94 94),(R Z983 u84 84)⟩,⟨Z1507,(R Z4938 u84 84),Z1507,Z1507⟩,⟨(R u107 Z2276 107),Z5490,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3326,Z6745,(R u65 Z239 65)⟩,⟨Z1122,Z4484,(R (R Z7362 u16 16) u94 94),Z1122⟩,⟨(R u64 Z1634 64),(R Z5040 u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2549 113),(R (R Z5606 u90 90) u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3575,(R Z6854 u94 94),(R u1 Z414 1)⟩,⟨Z1214,Z4728,Z7507,Z1214⟩,⟨Z1890,(R Z5283 u126 126),Z1890,Z1890⟩,⟨Z2756,Z5729,Z2756,Z2756⟩⟩,⟨⟨(R u109 Z660 109),Z3813,(R (R Z6973 u70 70) u94 94),(R u109 Z660 109)⟩,⟨Z1362,(R Z4830 u90 90),(R Z7701 u94 94),Z1362⟩,⟨(R u112 Z2083 112),(R (R (R Z5380 u84 84) u96 96) u126 126),(R u112 Z2083 112),(R u112 Z2083 112)⟩,⟨Z2859,Z5827,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u45 Z3115 45),Z6526,(R u65 Z71 65)⟩,⟨Z1001,(R Z4214 u96 96),(R (R Z7179 u16 16) u94 94),Z1001⟩,⟨Z1532,Z4963,Z1532,Z1532⟩,⟨(R u45 Z2334 45),(R Z5513 u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z310,Z3392,(R Z6784 u94 94),Z310⟩,⟨Z1154,Z4552,Z7413,Z1154⟩,⟨Z1755,(R Z5204 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2604 113),(R (R Z5630 u90 90) u126 126),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3615,Z6879,(R u78 Z503 78)⟩,⟨(R (R Z1248 u84 84) u96 96),Z4748,Z7573,(R (R Z1248 u84 84) u96 96)⟩,⟨Z1963,(R Z5310 u126 126),Z1963,Z1963⟩,⟨(R Z2786 u126 126),(R Z5757 u96 96),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z756,Z3862,(R Z6998 u70 70),Z756⟩,⟨Z1399,(R Z4857 u126 126),Z7744,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5412 u84 84),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2891 u128 128),Z5859,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3178,Z6638,Z141⟩,⟨Z1071,(R Z4272 u84 84),Z7246,Z1071⟩,⟨Z1581,(R (R Z4989 u90 90) u126 126),Z1581,Z1581⟩,⟨(R u49 Z2495 49),(R Z5543 u96 96),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z352,Z3465,Z6803,Z352⟩,⟨Z1177,Z4596,Z7440,Z1177⟩,⟨(R u107 Z1819 107),Z5232,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,Z5660,Z2651,Z2651⟩⟩,⟨⟨Z565,Z3675,(R Z6913 u70 70),Z565⟩,⟨Z1293,(R (R Z4786 u84 84) u90 90),Z7633,Z1293⟩,⟨Z2021,(R Z5329 u84 84),Z2021,Z2021⟩,⟨Z2823,(R Z5776 u96 96),Z2823,Z2823⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3996,(R Z7022 u70 70),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1421,Z4877,(R Z7777 u94 94),Z1421⟩,⟨(R u43 Z2214 43),(R Z5429 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2965,(R Z5994 u94 94),Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z3035 107),(R Z6242 u16 16),(R u65 Z21 65)⟩,⟨(R (R Z933 u84 84) u90 90),(R Z4043 u126 126),(R Z7109 u94 94),(R (R Z933 u84 84) u90 90)⟩,⟨Z1466,(R Z4921 u84 84),Z1466,Z1466⟩,⟨(R u43 Z2245 43),(R Z5469 u96 96),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R Z192 u84 84),(R u64 Z3275 64),(R Z6732 u16 16),(R Z192 u84 84)⟩,⟨Z1104,(R Z4426 u90 90),(R Z7328 u16 16),Z1104⟩,⟨Z1617,(R Z5020 u96 96),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R Z5590 u90 90),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z389,Z3545,(R Z6839 u94 94),Z389⟩,⟨Z1197,Z4684,Z7466,Z1197⟩,⟨Z1876,Z5267,Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R Z5707 u126 126),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z612,Z3737,(R Z6949 u70 70),Z612⟩,⟨Z1320,Z4812,Z7669,Z1320⟩,⟨Z2059,(R (R Z5363 u84 84) u96 96),Z2059,Z2059⟩,⟨Z2847,(R Z5812 u126 126),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3087,Z6426,(R u1 Z39 1)⟩,⟨Z988,Z4106,Z7146,Z988⟩,⟨(R Z1514 u94 94),(R (R Z4942 u84 84) u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2306 45),Z5495,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3341,Z6756,(R Z269 u14 14)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4512,(R (R Z7368 u16 16) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u64 Z1643 64),(R Z5052 u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2553 113),(R (R Z5611 u90 90) u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3585,Z6859,(R u65 Z449 65)⟩,⟨Z1218,(R Z4735 u84 84),Z7527,Z1218⟩,⟨(R u109 Z1925 109),Z5289,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2760,(R Z5736 u126 126),Z2760,Z2760⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z3818,(R Z6977 u70 70),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1385,(R Z4837 u90 90),Z7724,Z1385⟩,⟨Z2088,(R Z5384 u84 84),Z2088,Z2088⟩,⟨Z2870,(R Z5835 u126 126),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u109 Z3147 109),(R Z6574 u94 94),(R u1 Z91 1)⟩,⟨Z1005,Z4228,(R Z7193 u94 94),Z1005⟩,⟨Z1541,(R Z4969 u96 96),Z1541,Z1541⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5519 u90 90) u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z321,Z3415,Z6788,Z321⟩,⟨Z1158,(R Z4562 u96 96),Z7419,Z1158⟩,⟨Z1771,Z5208,Z1771,Z1771⟩,⟨(R u113 Z2614 113),(R (R Z5636 u90 90) u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3632,(R Z6889 u70 70),(R u43 Z522 43)⟩,⟨(R (R Z1253 u84 84) u96 96),Z4769,Z7592,(R (R Z1253 u84 84) u96 96)⟩,⟨Z1972,(R (R Z5314 u84 84) u90 90),Z1972,Z1972⟩,⟨Z2797,(R Z5761 u96 96),Z2797,Z2797⟩⟩,⟨⟨(R Z774 u111 111),Z3874,(R (R Z7003 u70 70) u94 94),(R Z774 u111 111)⟩,⟨Z1408,(R Z4861 u96 96),Z7750,Z1408⟩,⟨Z2176,(R Z5416 u84 84),Z2176,Z2176⟩,⟨(R u49 Z2902 49),(R Z5869 u126 126),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z154,(R u64 Z3220 64),Z6678,Z154⟩,⟨Z1082,(R Z4312 u84 84),(R Z7257 u94 94),Z1082⟩,⟨Z1585,Z4999,Z1585,Z1585⟩,⟨(R u49 Z2505 49),(R (R Z5549 u96 96) u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z357,Z3491,Z6811,Z357⟩,⟨Z1181,(R Z4616 u126 126),Z7446,Z1181⟩,⟨Z1833,(R (R Z5237 u90 90) u96 96),Z1833,Z1833⟩,⟨Z2668,(R Z5665 u96 96),Z2668,Z2668⟩⟩,⟨⟨(R Z588 u16 16),Z3683,(R (R Z6922 u16 16) u70 70),(R Z588 u16 16)⟩,⟨(R Z1302 u90 90),(R Z4790 u84 84),Z7645,(R Z1302 u90 90)⟩,⟨Z2028,(R Z5336 u84 84),Z2028,Z2028⟩,⟨Z2831,(R (R Z5784 u96 96) u126 126),Z2831,Z2831⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4010 u96 96),(R Z7029 u70 70),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1426,Z4882,(R Z7783 u94 94),Z1426⟩,⟨(R u43 Z2223 43),(R Z5435 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2972,Z6022,Z2972,Z2972⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u107 Z3044 107),Z6334,(R u65 Z25 65)⟩,⟨Z957,Z4056,Z7123,Z957⟩,⟨Z1471,(R Z4927 u96 96),Z1471,Z1471⟩,⟨(R u43 Z2252 43),Z5477,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u1 Z199 1),Z3317,Z6736,(R u1 Z199 1)⟩,⟨Z1108,(R Z4454 u90 90),(R Z7343 u16 16),Z1108⟩,⟨(R Z1621 u96 96),Z5028,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2525 49),(R (R Z5596 u90 90) u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z399,Z3551,Z6843,Z399⟩,⟨Z1201,Z4712,Z7480,Z1201⟩,⟨Z1881,(R Z5271 u96 96),Z1881,Z1881⟩,⟨(R u113 Z2725 113),(R Z5711 u96 96),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z618,Z3765,(R Z6959 u70 70),Z618⟩,⟨Z1324,Z4817,Z7679,Z1324⟩,⟨Z2068,(R Z5369 u84 84),Z2068,Z2068⟩,⟨(R u64 Z2851 64),(R Z5816 u126 126),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3099 u128 128),Z6442,(R u1 Z43 1)⟩,⟨Z993,(R Z4116 u126 126),Z7158,Z993⟩,⟨Z1518,(R (R Z4950 u84 84) u126 126),Z1518,Z1518⟩,⟨(R u45 Z2312 45),(R Z5504 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3359,(R (R Z6770 u16 16) u94 94),(R Z273 u14 14)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4524,Z7401,(R (R Z1146 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5056 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z5616 u90 90) u96 96),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z475,Z3598,Z6865,Z475⟩,⟨Z1222,Z4739,(R Z7535 u94 94),Z1222⟩,⟨Z1943,(R Z5296 u126 126),Z1943,Z1943⟩,⟨Z2773,(R Z5748 u126 126),Z2773,Z2773⟩⟩,⟨⟨(R Z746 u16 16),Z3825,(R (R Z6983 u70 70) u94 94),(R Z746 u16 16)⟩,⟨Z1390,Z4845,(R Z7735 u94 94),Z1390⟩,⟨(R u112 Z2093 112),(R Z5389 u84 84),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z2878,Z5847,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3160 64),(R Z6590 u94 94),(R u65 Z117 65)⟩,⟨Z1009,Z4244,Z7227,Z1009⟩,⟨Z1573,Z4976,Z1573,Z1573⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),Z5528,(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩⟩,⟨⟨Z342,Z3433,Z6793,Z342⟩,⟨Z1162,(R Z4576 u96 96),Z7428,Z1162⟩,⟨Z1778,Z5218,Z1778,Z1778⟩,⟨Z2628,(R Z5647 u90 90),Z2628,Z2628⟩⟩,⟨⟨(R u107 Z547 107),Z3641,(R Z6895 u70 70),(R u107 Z547 107)⟩,⟨Z1260,(R Z4774 u96 96),(R Z7600 u94 94),Z1260⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z5319 u84 84),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2815,(R (R Z5766 u96 96) u126 126),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z805 78),Z3881,(R (R Z7007 u70 70) u94 94),(R u78 Z805 78)⟩,⟨Z1412,(R (R Z4866 u96 96) u126 126),Z7757,Z1412⟩,⟨Z2197,Z5420,Z2197,Z2197⟩,⟨(R u113 Z2928 113),Z5978,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z160,Z3255,(R (R Z6715 u16 16) u70 70),Z160⟩,⟨Z1091,Z4356,(R Z7263 u94 94),Z1091⟩,⟨Z1589,Z5005,Z1589,Z1589⟩,⟨(R u113 Z2509 113),Z5558,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z365,Z3498,(R Z6820 u94 94),Z365⟩,⟨Z1185,Z4628,Z7450,Z1185⟩,⟨Z1850,(R (R Z5245 u90 90) u126 126),Z1850,Z1850⟩,⟨(R Z2677 u84 84),(R Z5671 u96 96),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z594,Z3691,(R Z6932 u70 70),Z594⟩,⟨Z1308,(R Z4796 u84 84),Z7649,Z1308⟩,⟨Z2041,(R (R (R Z5342 u84 84) u90 90) u96 96),Z2041,Z2041⟩,⟨Z2835,(R (R Z5788 u96 96) u126 126),Z2835,Z2835⟩⟩,⟨⟨Z883,Z4019,(R Z7058 u16 16),Z883⟩,⟨Z1430,(R Z4887 u126 126),(R Z7789 u94 94),Z1430⟩,⟨(R u107 Z2228 107),(R Z5452 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z6054 u70 70),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37155 ok37155)
