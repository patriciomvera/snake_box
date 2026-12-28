import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s27659 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13769707917376) (lf 3589) (lf 3589)) (node (lf 14911036943) (lf 32241644574) (lf 14911036943) (lf 14911036943)) (node (lf 21274189) (lf 18269345800) (lf 21274189) (lf 21274189)) (node (lf 199555) (lf 13080607619122) (lf 199555) (lf 199555))) (node (node (lf 11278859) (lf 8737288508952592) (lf 11278859) (lf 11278859)) (node (lf 5586648824694721558) (lf 8457466018824232) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 65385173) (lf 13078728558604) (lf 65385173) (lf 65385173)) (lf 214345)) (node (node (lf 78361) (lf 8951006083193872) (lf 78361) (lf 78361)) (node (lf 21723960603700) (lf 8458428628376620) (lf 21723960603700) (lf 21723960603700)) (node (lf 31333388969) (lf 6203878945082404) (lf 31333388969) (lf 31333388969)) (lf 26210232336)) (node (node (lf 7661177353) (lf 8950045084254232) (lf 7661177353) (lf 7661177353)) (node (lf 28642216581) (lf 8738942876680246) (lf 28642216581) (lf 28642216581)) (node (lf 32409244369) (lf 12666679619622) (lf 32409244369) (lf 32409244369)) (lf 17068646789160))) (node (node (node (lf 43324037) (lf 16519569137736) (lf 43324037) (lf 43324037)) (node (lf 8737021485) (lf 14595931543582) (lf 8737021485) (lf 8737021485)) (node (lf 21271057) (lf 6203875186985992) (lf 21271057) (lf 21271057)) (node (lf 218393) (lf 8176268065409080) (lf 218393) (lf 218393))) (node (node (lf 27821153927) (lf 19342580752) (lf 27821153927) (lf 27821153927)) (node (lf 8668436978551958) (lf 23100677164) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 66137) (lf 16378081334284) (lf 66137) (lf 66137)) (lf 218455)) (node (node (lf 33311) (lf 14176633764888) (lf 33311) (lf 33311)) (node (lf 8471207455) (lf 13218583964718) (lf 8471207455) (lf 8471207455)) (node (lf 62772907) (lf 11704356328484) (lf 62772907) (lf 62772907)) (lf 11841667356696)) (node (node (lf 31321313959) (lf 13216704909342) (lf 31321313959) (lf 31321313959)) (node (lf 14114132549) (lf 16519547359290) (lf 14114132549) (lf 14114132549)) (node (lf 31780407) (lf 6274935689863210) (lf 31780407) (lf 31780407)) (lf 16518892019756))) (node (node (node (lf 52252295) (lf 10464703033360) (lf 52252295) (lf 52252295)) (node (lf 5480321169996402704) (lf 7048716735240232) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 16520779501712) (lf 7330462296989704) (lf 16520779501712) (lf 16520779501712)) (node (lf 208167) (lf 16386402865212) (lf 208167) (lf 208167))) (node (node (lf 10884489743) (lf 17474107500560) (lf 10884489743) (lf 10884489743)) (node (lf 16255314473) (lf 17477865596972) (lf 16255314473) (lf 16255314473)) (node (lf 124579) (lf 5851894829828110) (lf 124579) (lf 124579)) (lf 205711)) (node (node (lf 5263726380768838660) (lf 6767239608948760) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17071677) (lf 13218583964724) (lf 17071677) (lf 17071677)) (node (lf 6597710727469374510) (lf 12666429009956) (lf 6597710727469374510) (lf 6597710727469374510)) (lf 51141662)) (node (node (lf 8175442375036040) (lf 16515789248542) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 8177645701663940) (lf 8458293873776704) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 13238136269746232) (lf 14316489177130) (lf 13238136269746232) (lf 13238136269746232)) (lf 33328787502))) (node (node (node (lf 27022135943) (lf 14175560023056) (lf 27022135943) (lf 27022135943)) (node (lf 16518490708112) (lf 17065010292776) (lf 16518490708112) (lf 16518490708112)) (node (lf 111255) (lf 7331424369671176) (lf 111255) (lf 111255)) (lf 213303)) (node (node (lf 27955371144) (lf 8457462797598736) (lf 27955371144) (lf 27955371144)) (node (lf 17068248624296) (lf 7190829151060012) (lf 17068248624296) (lf 17068248624296)) (node (lf 64868007) (lf 12113702576142) (lf 64868007) (lf 64868007)) (lf 213919)) (node (node (lf 8104935117636742) (lf 16513104898072) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5769115597764849712) (lf 16520084232244) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 15195755057) (lf 6274522836128806) (lf 15195755057) (lf 15195755057)) (lf 32263430174)) (node (node (lf 6588484109) (lf 27669325854) (lf 6588484109) (lf 6588484109)) (node (lf 10892381711) (lf 8458432386473032) (lf 10892381711) (lf 10892381711)) (node (lf 13449243307596862) (lf 6697698719199280) (lf 13449243307596862) (lf 13449243307596862)) (lf 14592999467062)))) (node (node (node (node (lf 99973) (lf 14182435036224) (lf 99973) (lf 99973)) (node (lf 8468059663) (lf 14044563013662) (lf 8468059663) (lf 8468059663)) (node (lf 15187877449) (lf 6202225919532040) (lf 15187877449) (lf 15187877449)) (node (lf 200969) (lf 7331430006815794) (lf 200969) (lf 200969))) (node (node (lf 9434636550935556) (lf 6415394811697168) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 24878343847) (lf 8458015774642216) (lf 24878343847) (lf 24878343847)) (node (lf 65385113) (lf 22045280268) (lf 65385113) (lf 65385113)) (lf 210255)) (node (node (lf 48575127) (lf 8742236311314448) (lf 48575127) (lf 48575127)) (node (lf 8740697647) (lf 8740315924047916) (lf 8740697647) (lf 8740697647)) (node (lf 33481396905) (lf 6696460157996068) (lf 33481396905) (lf 33481396905)) (lf 26210235408)) (node (node (lf 14107828777) (lf 8458425944022040) (lf 14107828777) (lf 14107828777)) (node (lf 14595424355460) (lf 8458292531599414) (lf 14595424355460) (lf 14595424355460)) (node (lf 63296177) (lf 13078997006374) (lf 63296177) (lf 63296177)) (lf 26217572396))) (node (node (node (lf 51726981) (lf 16520106008652) (lf 51726981) (lf 51726981)) (node (lf 6589010449) (lf 16520352668702) (lf 6589010449) (lf 6589010449)) (node (lf 32401366733) (lf 6696456399899656) (lf 32401366733) (lf 32401366733)) (node (lf 217375) (lf 13494536666172) (lf 217375) (lf 217375))) (node (node (lf 54075535) (lf 14587878464528) (lf 54075535) (lf 54075535)) (node (lf 7664855593) (lf 14179318127660) (lf 7664855593) (lf 7664855593)) (node (lf 54885) (lf 15966568210444) (lf 54885) (lf 54885)) (lf 213345)) (node (node (lf 18979) (lf 17475181231128) (lf 18979) (lf 18979)) (node (lf 17062194735) (lf 14044563013678) (lf 17062194735) (lf 17062194735)) (node (lf 123597) (lf 7330466055086116) (lf 123597) (lf 123597)) (lf 13424765463576)) (node (node (lf 31319216805) (lf 16515252375582) (lf 31319216805) (lf 31319216805)) (node (lf 5912387943877872648) (lf 16521157978170) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 66974455) (lf 7330466860392490) (lf 66974455) (lf 66974455)) (lf 17480964701228))) (node (node (node (lf 9804456457) (lf 8454714018508816) (lf 9804456457) (lf 9804456457)) (node (lf 23801975441) (lf 8948672842192936) (lf 23801975441) (lf 23801975441)) (node (lf 11969020535546948) (lf 7330599735944200) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 203051) (lf 8177093504442430) (lf 203051) (lf 203051))) (node (node (lf 12853773) (lf 8456775602826256) (lf 12853773) (lf 12853773)) (node (lf 16255308313) (lf 7190141956287532) (lf 16255308313) (lf 16255308313)) (node (lf 27576869) (lf 7329638468569102) (lf 27576869) (lf 27576869)) (lf 216433)) (node (node (lf 11842341913732) (lf 7470927055968280) (lf 11842341913732) (lf 11842341913732)) (node (lf 17071665) (lf 32241644596) (lf 17071665) (lf 17071665)) (node (lf 34288819919) (lf 15964957603876) (lf 34288819919) (lf 34288819919)) (lf 26220194846)) (node (node (lf 5372023466279846922) (lf 24441805854) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8177645701663880) (lf 8458431312731200) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65400505) (lf 7331428933073962) (lf 65400505) (lf 65400505)) (lf 42759220))) (node (node (node (lf 27022135941) (lf 17474107489296) (lf 27022135941) (lf 27022135941)) (node (lf 15450533427) (lf 7049403930012712) (lf 15450533427) (lf 15450533427)) (node (lf 33074285718) (lf 8388192490790920) (lf 33074285718) (lf 33074285718)) (lf 212283)) (node (node (lf 27963499144) (lf 7261743893483536) (lf 27963499144) (lf 27963499144)) (node (lf 8471737907) (lf 8738941534502956) (lf 8471737907) (lf 8471737907)) (node (lf 16270021193) (lf 7331012858114062) (lf 16270021193) (lf 16270021193)) (lf 215423)) (node (node (lf 7661178405) (lf 8738251655375896) (lf 7661178405) (lf 7661178405)) (node (lf 50691248) (lf 17486992433204) (lf 50691248) (lf 50691248)) (node (lf 17343763025) (lf 11704624763942) (lf 17343763025) (lf 17343763025)) (lf 34142485534)) (node (node (lf 45438629) (lf 34124359710) (lf 45438629) (lf 45438629)) (node (lf 11759150178276366) (lf 8458432923343948) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 66972862) (lf 13492657616944) (lf 66972862) (lf 66972862)) (lf 17066900647990)))) (node (node (node (node (lf 68101) (lf 16518897262656) (lf 68101) (lf 68101)) (node (lf 14914706983) (lf 17068231524382) (lf 14914706983) (lf 14914706983)) (node (lf 15187877393) (lf 5992631513925640) (lf 15187877393) (lf 15187877393)) (node (lf 198925) (lf 14317575512114) (lf 198925) (lf 198925))) (node (node (lf 9434640309819908) (lf 7189451003418640) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 24878337687) (lf 8458840408369192) (lf 24878337687) (lf 24878337687)) (node (lf 42571) (lf 12117457523724) (lf 42571) (lf 42571)) (lf 211285)) (node (node (lf 56980121) (lf 11840162642968) (lf 56980121) (lf 56980121)) (node (lf 8740695583) (lf 8953896059334700) (lf 8740695583) (lf 8740695583)) (node (lf 17073763356840) (lf 6204153822991396) (lf 17073763356840) (lf 17073763356840)) (lf 14590444349456)) (node (node (lf 23800925861) (lf 8742237385056280) (lf 23800925861) (lf 23800925861)) (node (lf 54366919) (lf 8953897401511990) (lf 54366919) (lf 54366919)) (node (lf 126707) (lf 16377544472614) (lf 126707) (lf 126707)) (lf 26217575468))) (node (node (node (lf 10231303) (lf 17487010528368) (lf 10231303) (lf 10231303)) (node (lf 8737020457) (lf 17074673999902) (lf 8737020457) (lf 8737020457)) (node (lf 32401366673) (lf 6204150064894984) (lf 32401366673) (lf 32401366673)) (node (lf 202021) (lf 25534954556) (lf 202021) (lf 202021))) (node (node (lf 4464141) (lf 12526286301200) (lf 4464141) (lf 4464141)) (node (lf 16257413687) (lf 17477865593900) (lf 16257413687) (lf 16257413687)) (node (lf 120551) (lf 25517651980) (lf 120551) (lf 120551)) (lf 220075)) (node (node (lf 84643) (lf 6415121007530008) (lf 84643) (lf 84643)) (node (lf 34276212407) (lf 17068231524398) (lf 34276212407) (lf 34276212407)) (node (lf 32273701036) (lf 6697284791723044) (lf 32273701036) (lf 32273701036)) (lf 13770107686936)) (node (node (lf 24876765833) (lf 23099103262) (lf 24876765833) (lf 24876765833)) (node (lf 31325523593) (lf 7191381591232576) (lf 31325523593) (lf 31325523593)) (node (lf 64874167) (lf 6697285597029418) (lf 64874167) (lf 64874167)) (lf 42759214))) (node (node (node (lf 4758337232222555140) (lf 11839088901136) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 32392960657) (lf 13766462823464) (lf 32392960657) (lf 32392960657)) (node (lf 109253) (lf 8175436989231112) (lf 109253) (lf 109253)) (node (lf 219439) (lf 14319991431236) (lf 219439) (lf 219439))) (node (node (lf 21242377) (lf 14587878470672) (lf 21242377) (lf 21242377)) (node (lf 24878338713) (lf 8738254339730476) (lf 24878338713) (lf 24878338713)) (node (lf 29150759) (lf 11426507803662) (lf 29150759) (lf 29150759)) (lf 211321)) (node (node (lf 7394316839) (lf 20414749720) (lf 7394316839) (lf 7394316839)) (node (lf 17331157561) (lf 14182002491444) (lf 17331157561) (lf 17331157561)) (node (lf 17487022118118) (lf 8175853064191012) (lf 17487022118118) (lf 17487022118118)) (lf 26222821406)) (node (node (lf 88621) (lf 32241638430) (lf 88621) (lf 88621)) (node (lf 10891856397) (lf 8740318608402496) (lf 10891856397) (lf 10891856397)) (node (lf 65385145) (lf 8177090820087850) (lf 65385145) (lf 65385145)) (lf 32255041588))) (node (node (node (lf 27022144137) (lf 6415119933788176) (lf 27022144137) (lf 27022144137)) (node (lf 63530658) (lf 13766462829608) (lf 63530658) (lf 63530658)) (node (lf 31765077) (lf 12113699413004) (lf 31765077) (lf 31765077)) (lf 201023)) (node (node (lf 55652484) (lf 8950593766330384) (lf 55652484) (lf 55652484)) (node (lf 11052161512006698) (lf 7472853885685804) (lf 11052161512006698) (lf 11052161512006698)) (node (lf 6489413298765219912) (lf 14312731080718) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 11221713563664)) (node (node (lf 6587436553) (lf 17062862812184) (lf 6587436553) (lf 6587436553)) (node (lf 102083) (lf 16517131433014) (lf 102083) (lf 102083)) (node (lf 12956660217204784) (lf 7330466323521574) (lf 12956660217204784) (lf 12956660217204784)) (lf 22591334440)) (node (node (lf 8468586027) (lf 14043220831262) (lf 8468586027) (lf 8468586027)) (node (lf 32132402831) (lf 8742244364378188) (lf 32132402831) (lf 32132402831)) (node (lf 33881721) (lf 23655905328) (lf 33881721) (lf 33881721)) (lf 27423184954)))) (node (node (node (node (lf 9705989) (lf 17480969944128) (lf 9705989) (lf 9705989)) (node (lf 5444222897855681550) (lf 14595394670622) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 29663821) (lf 6696318960945160) (lf 29663821) (lf 29663821)) (node (lf 208141) (lf 15967641958456) (lf 208141) (lf 208141))) (node (node (lf 10615537167) (lf 8737563386861584) (lf 10615537167) (lf 10615537167)) (node (lf 6697699689188502) (lf 8953345766645800) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 47701) (lf 13079533868044) (lf 47701) (lf 47701)) (lf 221525)) (node (node (lf 8139281) (lf 20416314392) (lf 8139281) (lf 8139281)) (node (lf 17062723103) (lf 27669325870) (lf 17062723103) (lf 17062723103)) (node (lf 32298539) (lf 6696735035905060) (lf 32298539) (lf 32298539)) (lf 17064345530384)) (node (node (lf 24876765863) (lf 22560657438) (lf 24876765863) (lf 24876765863)) (node (lf 54365831) (lf 14594320924730) (lf 54365831) (lf 54365831)) (node (lf 127701) (lf 13079014308902) (lf 127701) (lf 127701)) (lf 14179340426284))) (node (node (node (lf 52236935) (lf 6062176698642448) (lf 52236935) (lf 52236935)) (node (lf 15183667753) (lf 11842312230952) (lf 15183667753) (lf 15183667753)) (node (lf 16520780028104) (lf 8385581150655496) (lf 16520780028104) (lf 16520780028104)) (node (lf 197927) (lf 26340263996) (lf 197927) (lf 197927))) (node (node (lf 6581132809) (lf 14175560034320) (lf 6581132809) (lf 6581132809)) (node (lf 8739121705) (lf 13766999697452) (lf 8739121705) (lf 8739121705)) (node (lf 124651) (lf 31972685836) (lf 124651) (lf 124651)) (lf 201065)) (node (node (lf 84517) (lf 11840163174424) (lf 84517) (lf 84517)) (node (lf 34141732534) (lf 17074673999918) (lf 34141732534) (lf 34141732534)) (node (lf 15195741743) (lf 6697697108586532) (lf 15195741743) (lf 15195741743)) (lf 17068642594840)) (node (node (lf 6486041818646664) (lf 13766999693342) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 31325522569) (lf 8739493974675520) (lf 31325522569) (lf 31325522569)) (node (lf 127609) (lf 12667216490538) (lf 127609) (lf 127609)) (lf 27431573550))) (node (node (node (lf 22720877191) (lf 19342572560) (lf 22720877191) (lf 22720877191)) (node (lf 32397157009) (lf 17477328722984) (lf 32397157009) (lf 32397157009)) (node (lf 60951) (lf 14311925774344) (lf 60951) (lf 60951)) (lf 203057)) (node (node (lf 28089589385) (lf 7050087903559696) (lf 28089589385) (lf 28089589385)) (node (lf 33470902953) (lf 14591636567084) (lf 33470902953) (lf 33470902953)) (node (lf 61197991) (lf 11701385712654) (lf 61197991) (lf 61197991)) (lf 217465)) (node (node (lf 31052354215) (lf 17062862806040) (lf 31052354215) (lf 31052354215)) (node (lf 17068593) (lf 17480549957684) (lf 17068593) (lf 17068593)) (node (lf 17486886587598) (lf 14315696463908) (lf 17486886587598) (lf 17486886587598)) (lf 27700010014)) (node (node (lf 8199099941) (lf 15231006) (lf 8199099941) (lf 8199099941)) (node (lf 11687544482990092) (lf 8953898743689280) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 17347436095) (lf 6697286402335792) (lf 17347436095) (lf 17347436095)) (lf 34134096948))) (node (node (node (lf 7048439726935172) (lf 7189176125509648) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8202250789) (lf 7050091124785192) (lf 8202250789) (lf 8202250789)) (node (lf 45593) (lf 12116652214284) (lf 45593) (lf 45593)) (lf 222127)) (node (node (lf 40185479) (lf 8739762410133520) (lf 40185479) (lf 40185479)) (node (lf 8740173357) (lf 7473128763594796) (lf 8740173357) (lf 8740173357)) (node (lf 6489413298764681256) (lf 8175850111400974) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 11841665259536)) (node (node (lf 14103629321) (lf 7261195211407384) (lf 14103629321) (lf 14103629321)) (node (lf 11427678725) (lf 7190830493237302) (lf 11427678725) (lf 11427678725)) (node (lf 12956660215619632) (lf 6697285060158502) (lf 12956660215619632) (lf 12956660215619632)) (lf 13426111840296)) (node (node (lf 6589009423) (lf 17479207775262) (lf 6589009423) (lf 6589009423)) (node (lf 16383207115918) (lf 33596988) (lf 16383207115918) (lf 16383207115918)) (node (lf 33878641) (lf 6697698987634738) (lf 33878641) (lf 33878641)) (lf 32263430202))))) (node (node (node (node (node (lf 5639) (lf 13770118172736) (lf 5639) (lf 5639)) (node (lf 8468059687) (lf 33317483550) (lf 8468059687) (lf 8468059687)) (node (lf 15187877453) (lf 14311925749768) (lf 15187877453) (lf 15187877453)) (node (lf 201607) (lf 15966836652082) (lf 201607) (lf 201607))) (node (node (lf 11279883) (lf 8948394743058448) (lf 11279883) (lf 11279883)) (node (lf 5588619561984091174) (lf 8738940997632040) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 56994457) (lf 14315683858444) (lf 56994457) (lf 56994457)) (lf 211277)) (node (node (lf 14955017) (lf 8458837187143696) (lf 14955017) (lf 14955017)) (node (lf 21723960603692) (lf 8739903607184428) (lf 21723960603692) (lf 21723960603692)) (node (lf 33483510473) (lf 6274247689784356) (lf 33483510473) (lf 33483510473)) (lf 12528860032016)) (node (node (lf 14107824677) (lf 8458013627158552) (lf 14107824677) (lf 14107824677)) (node (lf 14595962014402) (lf 8950049110786102) (lf 14595962014402) (lf 14595962014402)) (node (lf 32409244337) (lf 7331016079339558) (lf 32409244337) (lf 32409244337)) (lf 23128202284))) (node (node (node (lf 51712645) (lf 14183643782220) (lf 51712645) (lf 51712645)) (node (lf 6589012497) (lf 16520084232222) (lf 6589012497) (lf 6589012497)) (node (lf 15187874321) (lf 6274243931687944) (lf 15187874321) (lf 15187874321)) (node (lf 210207) (lf 8177092699136056) (lf 210207) (lf 210207))) (node (node (lf 37822086) (lf 13213483686928) (lf 37822086) (lf 37822086)) (node (lf 8668436843023510) (lf 13217241783340) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 66129) (lf 22850589708) (lf 66129) (lf 66129)) (lf 210267)) (node (node (lf 12817) (lf 14588952198168) (lf 12817) (lf 12817)) (node (lf 17062196783) (lf 25786610734) (lf 17062196783) (lf 17062196783)) (node (lf 123627) (lf 6486041118662692) (lf 123627) (lf 123627)) (lf 13423423281176)) (node (node (lf 31317118601) (lf 13766462820382) (lf 31317118601) (lf 31317118601)) (node (lf 10890807817) (lf 17069305270330) (lf 10890807817) (lf 10890807817)) (node (lf 33353331) (lf 6486041923969066) (lf 33353331) (lf 33353331)) (lf 17065558470700))) (node (node (node (lf 6977933276680327) (lf 6765864145661968) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5480322201191731216) (lf 7470929203451944) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 43603) (lf 8174887233413128) (lf 43603) (lf 43603)) (node (lf 216361) (lf 31172120636) (lf 216361) (lf 216361))) (node (node (lf 4463113) (lf 12526287350800) (lf 4463113) (lf 4463113)) (node (lf 16255314457) (lf 12530045447212) (lf 16255314457) (lf 16255314457)) (node (lf 100003) (lf 5992632319232014) (lf 100003) (lf 100003)) (lf 209263)) (node (node (lf 23264053893) (lf 7048714587756568) (lf 23264053893) (lf 23264053893)) (node (lf 17331158589) (lf 16517131430964) (lf 17331158589) (lf 17331158589)) (node (lf 34288819947) (lf 13078728570916) (lf 34288819947) (lf 34288819947)) (lf 42756126)) (node (node (lf 8175442375035016) (lf 17065547159582) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 7614145052117128) (lf 8739768852584512) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 13237654827085880) (lf 15965762910250) (lf 13237654827085880) (lf 13237654827085880)) (lf 34134096942))) (node (node (node (lf 20573393541) (lf 14587878456336) (lf 20573393541) (lf 20573393541)) (node (lf 16518490706064) (lf 17477328726056) (lf 16518490706064) (lf 16518490706064)) (node (lf 126663) (lf 8175849306094600) (lf 126663) (lf 126663)) (lf 214327)) (node (node (lf 14317311564936) (lf 8738937776406544) (lf 14317311564936) (lf 14317311564936)) (node (lf 17068248624280) (lf 7261197895761964) (lf 17068248624280) (lf 17068248624280)) (node (lf 60657319) (lf 6486175604827150) (lf 60657319) (lf 60657319)) (lf 210303)) (node (node (lf 15829951136902) (lf 17062862809112) (lf 15829951136902) (lf 15829951136902)) (node (lf 25954185905) (lf 16520352668724) (lf 25954185905) (lf 25954185905)) (node (lf 17343766097) (lf 6485629070234662) (lf 17343766097) (lf 17343766097)) (lf 33328787486)) (node (node (lf 8200149517) (lf 28476205086) (lf 8200149517) (lf 8200149517)) (node (lf 14919441935) (lf 8458844703336520) (lf 14919441935) (lf 14919441935)) (node (lf 13449173917031486) (lf 7331017421516848) (lf 13449173917031486) (lf 13449173917031486)) (lf 14594749278262)))) (node (node (node (node (lf 83591) (lf 14594341644352) (lf 83591) (lf 83591)) (node (lf 14914706987) (lf 14182002491422) (lf 14914706987) (lf 14914706987)) (node (lf 10892382737) (lf 9776435043336) (lf 10892382737) (lf 10892382737)) (node (lf 201993) (lf 8175854943239218) (lf 201993) (lf 201993))) (node (node (lf 4830535838627795972) (lf 11839092578320) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 25684176551) (lf 8739490753450024) (lf 25684176551) (lf 25684176551)) (node (lf 47699) (lf 11704602217484) (lf 47699) (lf 47699)) (lf 213327)) (node (node (lf 24870465161) (lf 8953342545420304) (lf 24870465161) (lf 24870465161)) (node (lf 8740697631) (lf 8951422158153772) (lf 8740697631) (lf 8740697631)) (node (lf 17074703682760) (lf 7329778860313636) (lf 17074703682760) (lf 17074703682760)) (lf 13216054804496)) (node (node (lf 14105727497) (lf 8951007156935704) (lf 14105727497) (lf 14105727497)) (node (lf 14595961226372) (lf 8458842287417398) (lf 14595961226372) (lf 14595961226372)) (node (lf 63283889) (lf 13491315439654) (lf 63283889) (lf 63283889)) (lf 12530072972332))) (node (node (node (lf 69127) (lf 16521171361876) (lf 69127) (lf 69127)) (node (lf 15179472425) (lf 16521157978142) (lf 15179472425) (lf 15179472425)) (node (lf 28105874065) (lf 7329775102217224) (lf 28105874065) (lf 28105874065)) (node (lf 218399) (lf 14319173532732) (lf 218399) (lf 218399))) (node (node (lf 54075014) (lf 16512031153168) (lf 54075014) (lf 54075014)) (node (lf 7664855577) (lf 14591636560940) (lf 7664855577) (lf 7664855577)) (node (lf 54887) (lf 23655899148) (lf 54887) (lf 54887)) (lf 215393)) (node (node (lf 20003) (lf 6063277284020248) (lf 20003) (lf 20003)) (node (lf 17062194719) (lf 14182002491438) (lf 17062194719) (lf 17062194719)) (node (lf 123565) (lf 8174890991509540) (lf 123565) (lf 123565)) (lf 26212332568)) (node (node (lf 24874666633) (lf 17065010286622) (lf 24874666633) (lf 24874666633)) (node (lf 31325523653) (lf 17074673999930) (lf 31325523653) (lf 31325523653)) (node (lf 65400551) (lf 12117478498346) (lf 65400551) (lf 65400551)) (lf 42756142))) (node (node (node (lf 9808650761) (lf 8736188997316624) (lf 9808650761) (lf 9808650761)) (node (lf 32392960681) (lf 22562233384) (lf 32392960681) (lf 32392960681)) (node (lf 23376993233490) (lf 8175024672367624) (lf 23376993233490) (lf 23376993233490)) (node (lf 207147) (lf 14319186124862) (lf 207147) (lf 207147))) (node (node (lf 21242381) (lf 8738250581634064) (lf 21242381) (lf 21242381)) (node (lf 25952612009) (lf 7260510700989484) (lf 25952612009) (lf 25952612009)) (node (lf 26511909) (lf 11289086674958) (lf 26511909) (lf 26511909)) (lf 218023)) (node (node (lf 22591915140) (lf 8456089481795608) (lf 22591915140) (lf 22591915140)) (node (lf 17331158577) (lf 34124362804) (lf 17331158577) (lf 17331158577)) (node (lf 34288293583) (lf 16377276037156) (lf 34288293583) (lf 34288293583)) (lf 42759198)) (node (node (lf 5372024290913567754) (lf 15227934) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8177645701662856) (lf 8739906291539008) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33485083321) (lf 8386960103603242) (lf 33485083321) (lf 33485083321)) (lf 25812566068))) (node (node (node (lf 22722978441) (lf 6063276210278416) (lf 22722978441) (lf 22722978441)) (node (lf 5516420955310679586) (lf 7471616398224424) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 111193) (lf 14311938367496) (lf 111193) (lf 111193)) (lf 220475)) (node (node (lf 78469) (lf 7472850127589392) (lf 78469) (lf 78469)) (node (lf 8471737899) (lf 8950047768608812) (lf 8471737899) (lf 8471737899)) (node (lf 16270021161) (lf 12663476219918) (lf 16270021161) (lf 16270021161)) (lf 217471)) (node (node (lf 5513169417) (lf 8949357889481752) (lf 5513169417) (lf 5513169417)) (node (lf 50688176) (lf 17488066179124) (lf 50688176) (lf 50688176)) (node (lf 17343762993) (lf 6274935152992294) (lf 17343762993) (lf 17343762993)) (lf 11842341328936)) (node (node (lf 46488229) (lf 24442858526) (lf 46488229) (lf 46488229)) (node (lf 11759150178274318) (lf 8458845240207436) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 66968766) (lf 14317294483504) (lf 66968766) (lf 66968766)) (lf 17068650459190)))) (node (node (node (node (lf 3412485) (lf 17068242825280) (lf 3412485) (lf 3412485)) (node (lf 14910508559) (lf 17480549957662) (lf 14910508559) (lf 14910508559)) (node (lf 21273161) (lf 6203737748031496) (lf 21273161) (lf 21273161)) (node (lf 199949) (lf 16379159829554) (lf 199949) (lf 199949))) (node (node (lf 73231) (lf 7259819748120592) (lf 73231) (lf 73231)) (node (lf 33200369319) (lf 8740315387177000) (lf 33200369319) (lf 33200369319)) (node (lf 63059) (lf 12254897001484) (lf 63059) (lf 63059)) (lf 212309)) (node (node (lf 14868143221896) (lf 20413168664) (lf 14868143221896) (lf 14868143221896)) (node (lf 17062723127) (lf 24441808942) (lf 17062723127) (lf 17062723127)) (node (lf 17074703667368) (lf 6274522567693348) (lf 17074703667368) (lf 17074703667368)) (lf 14594739316752)) (node (node (lf 24874667685) (lf 8953343619162136) (lf 24874667685) (lf 24874667685)) (node (lf 60658375) (lf 13769684058170) (lf 60658375) (lf 60658375)) (node (lf 124595) (lf 22313728038) (lf 124595) (lf 124595)) (lf 13217267744812))) (node (node (node (lf 37556871) (lf 17488084270200) (lf 37556871) (lf 37556871)) (node (lf 6588486161) (lf 17486992433182) (lf 6588486161) (lf 6588486161)) (node (lf 28105347729) (lf 11700580406280) (lf 28105347729) (lf 28105347729)) (node (lf 204069) (lf 14319978842172) (lf 204069) (lf 204069))) (node (node (lf 6581132813) (lf 19342583824) (lf 6581132813) (lf 6581132813)) (node (lf 7664849433) (lf 12530044397612) (lf 7664849433) (lf 7664849433)) (node (lf 124647) (lf 26324531212) (lf 124647) (lf 124647)) (lf 221537)) (node (node (lf 85667) (lf 6766964731039768) (lf 85667) (lf 85667)) (node (lf 50429622) (lf 17480549957678) (lf 50429622) (lf 50429622)) (node (lf 122479) (lf 8386134664569892) (lf 122479) (lf 122479)) (lf 14044985595928)) (node (node (lf 31321318057) (lf 12530044393502) (lf 31321318057) (lf 31321318057)) (node (lf 31327621829) (lf 7261750335934528) (lf 31327621829) (lf 31327621829)) (node (lf 66973415) (lf 8175029235770410) (lf 66973415) (lf 66973415)) (lf 25812566062))) (node (node (node (lf 4758337233298133510) (lf 19339426832) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 25950507665) (lf 14591099690024) (lf 25950507665) (lf 25950507665)) (node (lf 45639) (lf 12662670913544) (lf 45639) (lf 45639)) (node (lf 220463) (lf 8389851421921360) (lf 220463) (lf 220463))) (node (node (lf 10884489737) (lf 16512031159312) (lf 10884489737) (lf 10884489737)) (node (lf 33468804777) (lf 8949360573836332) (lf 33468804777) (lf 33468804777)) (node (lf 62771943) (lf 11426525629454) (lf 62771943) (lf 62771943)) (lf 213369)) (node (node (lf 5299825134215644166) (lf 13214557428760) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17070641) (lf 14594320924724) (lf 17070641) (lf 17070641)) (node (lf 16524813913294) (lf 8386959298296868) (lf 16524813913294) (lf 16524813913294)) (lf 26894700574)) (node (node (lf 6588487205) (lf 33317477406) (lf 6588487205) (lf 6588487205)) (node (lf 11687544482993220) (lf 8951424842508352) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 17144228196536) (lf 14316501770282) (lf 17144228196536) (lf 17144228196536)) (lf 32263430196))) (node (node (node (lf 5921439234722948) (lf 11564214669328) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8202250803) (lf 14591099696168) (lf 8202250803) (lf 8202250803)) (node (lf 23374361) (lf 19074653196) (lf 23374361) (lf 23374361)) (lf 209815)) (node (node (lf 77335) (lf 7262018771392528) (lf 77335) (lf 77335)) (node (lf 11056284949313074) (lf 8458016311513132) (lf 11056284949313074) (lf 11056284949313074)) (node (lf 6489413298765219880) (lf 15962004813838) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 13420736819216)) (node (node (lf 14105727527) (lf 17475181245464) (lf 14105727527) (lf 14105727527)) (node (lf 100933) (lf 17066889344054) (lf 100933) (lf 100933)) (node (lf 12955629020815408) (lf 8174891259944998) (lf 12955629020815408) (lf 12955629020815408)) (lf 12529536101416)) (node (node (lf 6589011471) (lf 14592978742302) (lf 6589011471) (lf 6589011471)) (node (lf 31998451398) (lf 8953350598484044) (lf 31998451398) (lf 31998451398)) (node (lf 17347441217) (lf 7331429738380336) (lf 17347441217) (lf 17347441217)) (lf 28496930874)))) (node (node (node (node (lf 18094597) (lf 14045667956808) (lf 18094597) (lf 18094597)) (node (lf 5444222897855679502) (lf 16519547359262) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 21273105) (lf 7329637663262728) (lf 21273105) (lf 21273105)) (node (lf 197903) (lf 16379960391736) (lf 197903) (lf 197903))) (node (node (lf 4865508142411944966) (lf 8948669620967440) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8668436978558118) (lf 8953895522463784) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 47693) (lf 13491852301324) (lf 47693) (lf 47693)) (lf 210263)) (node (node (lf 17055257) (lf 13214557420568) (lf 17055257) (lf 17055257)) (node (lf 8471211567) (lf 28476205102) (lf 8471211567) (lf 8471211567)) (node (lf 28087851) (lf 7330053738222628) (lf 28087851) (lf 28087851)) (lf 17476662393872)) (node (node (lf 23800925833) (lf 22562230302) (lf 23800925833) (lf 23800925833)) (node (lf 60657287) (lf 16518473613370) (lf 60657287) (lf 60657287)) (node (lf 65135828) (lf 8177090283216934) (lf 65135828) (lf 65135828)) (lf 14591657289772))) (node (node (node (lf 39657095) (lf 10464699887632) (lf 39657095) (lf 39657095)) (node (lf 15179469329) (lf 6415398032922664) (lf 15179469329) (lf 15179469329)) (node (lf 14390073069712) (lf 6486037360566280) (lf 14390073069712) (lf 14390073069712)) (node (lf 200999) (lf 15970863194172) (lf 200999) (lf 200999))) (node (node (lf 10876100105) (lf 14587878467600) (lf 10876100105) (lf 10876100105)) (node (lf 8739121689) (lf 14591636564012) (lf 8739121689) (lf 8739121689)) (node (lf 120515) (lf 33585164) (lf 120515) (lf 120515)) (lf 202089)) (node (node (lf 7125357093) (lf 11840164747288) (lf 7125357093) (lf 7125357093)) (node (lf 66682550) (lf 17486992433198) (lf 66682550) (lf 66682550)) (node (lf 17074789935) (lf 7331015810904100) (lf 17074789935) (lf 17074789935)) (lf 26216517662)) (node (node (lf 8175442375036068) (lf 14041878648862) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 31329723081) (lf 8950600208781376) (lf 31329723081) (lf 31329723081)) (node (lf 17345860153) (lf 12667234316330) (lf 17345860153) (lf 17345860153)) (lf 28505319470))) (node (node (node (lf 27015844487) (lf 13213483678736) (lf 27015844487) (lf 27015844487)) (node (lf 13217941246096) (lf 13216704915496) (lf 13217941246096) (lf 13217941246096)) (node (lf 12041175985327126) (lf 15961199507464) (lf 12041175985327126) (lf 12041175985327126)) (lf 207153)) (node (node (lf 28097979023) (lf 7190825392963600) (lf 28097979023) (lf 28097979023)) (node (lf 33470902937) (lf 16515789255724) (lf 33470902937) (lf 33470902937)) (node (lf 64872167) (lf 6696732083115022) (lf 64872167) (lf 64872167)) (lf 219513)) (node (node (lf 12529537205382) (lf 12527360043032) (lf 12529537205382) (lf 12529537205382)) (node (lf 17331155505) (lf 16519547359284) (lf 17331155505) (lf 17331155505)) (node (lf 123505) (lf 15964963917860) (lf 123505) (lf 123505)) (lf 28496930846)) (node (node (lf 6051088909) (lf 25786607646) (lf 6051088909) (lf 6051088909)) (node (lf 54893253) (lf 7262026287585352) (lf 54893253) (lf 54893253)) (node (lf 13449243308649582) (lf 8175030041076784) (lf 13449243308649582) (lf 13449243308649582)) (lf 24470385718))) (node (node (node (lf 7048439728771718) (lf 7259544870211600) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 93751) (lf 7190828614189096) (lf 93751) (lf 93751)) (node (lf 31765065) (lf 12254091692044) (lf 31765065) (lf 31765065)) (lf 200005)) (node (node (lf 48050839) (lf 8950868644239376) (lf 48050839) (lf 48050839)) (node (lf 8202775085) (lf 8458291189422124) (lf 8202775085) (lf 8202775085)) (node (lf 33483510503) (lf 8177087061991438) (lf 33483510503) (lf 33483510503)) (lf 13423421184016)) (node (node (lf 7663276581) (lf 7472301445513240) (lf 7663276581) (lf 7663276581)) (node (lf 5840188786643076100) (lf 7261199237939254) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 63299305) (lf 7330603762476070) (lf 63299305) (lf 63299305)) (lf 16515265781800)) (node (node (lf 14911036967) (lf 25786610718) (lf 14911036967) (lf 14911036967)) (node (lf 31998184590) (lf 9776422983688) (lf 31998184590) (lf 31998184590)) (node (lf 17345864257) (lf 7331017689952306) (lf 17345864257) (lf 17345864257)) (lf 33328787514))))) (node (node (node (node (node (lf 69253) (lf 14044585826368) (lf 69253) (lf 69253)) (node (lf 6319525391) (lf 34124362782) (lf 6319525391) (lf 6319525391)) (node (lf 10892384785) (lf 18287171592) (lf 10892384785) (lf 10892384785)) (node (lf 203659) (lf 16379155085362) (lf 203659) (lf 203659))) (node (node (lf 10346570253) (lf 11839089432592) (lf 10346570253) (lf 10346570253)) (node (lf 5588619561984091158) (lf 8950047231737896) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 65385161) (lf 15964957591564) (lf 65385161) (lf 65385161)) (lf 212301)) (node (node (lf 9857679021583368) (lf 8740312165951504) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 97855) (lf 8951009841290284) (lf 97855) (lf 97855)) (node (lf 33483510441) (lf 6485353923890212) (lf 33483510441) (lf 33483510441)) (lf 13424763366416)) (node (node (lf 14103628297) (lf 7473126079240216) (lf 14103628297) (lf 14103628297)) (node (lf 7473132551373956) (lf 8458017653690422) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 32409232049) (lf 8175441015762982) (lf 32409232049) (lf 32409232049)) (lf 26217569324))) (node (node (node (lf 84613) (lf 14595952257100) (lf 84613) (lf 84613)) (node (lf 15179472429) (lf 17069842143262) (lf 15179472429) (lf 15179472429)) (node (lf 29663761) (lf 6485350165793800) (lf 29663761) (lf 29663761)) (node (lf 213279) (lf 14318380818488) (lf 213279) (lf 213279))) (node (node (lf 27686674054) (lf 13763241597968) (lf 27686674054) (lf 27686674054)) (node (lf 94777) (lf 13766999694380) (lf 94777) (lf 94777)) (node (lf 24206459842640) (lf 23638073356) (lf 24206459842640) (lf 24206459842640)) (lf 207763)) (node (node (lf 33305) (lf 16513104886808) (lf 33305) (lf 33305)) (node (lf 17062196767) (lf 34124362798) (lf 17062196767) (lf 17062196767)) (node (lf 120525) (lf 12116655366180) (lf 120525) (lf 120525)) (lf 21917362200)) (node (node (lf 24876765861) (lf 14041341775902) (lf 24876765861) (lf 24876765861)) (node (lf 14112033289) (lf 14595931543610) (lf 14112033289) (lf 14112033289)) (node (lf 33353271) (lf 12117460672554) (lf 33353271) (lf 33353271)) (lf 17068647837740))) (node (node (node (lf 70153) (lf 7188076613873680) (lf 70153) (lf 70153)) (node (lf 5480322201191206928) (lf 8456091629279272) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 109141) (lf 8385993467518984) (lf 109141) (lf 109141)) (node (lf 197931) (lf 31977430076) (lf 197931) (lf 197931))) (node (node (lf 6581131785) (lf 6767925729979408) (lf 6581131785) (lf 6581131785)) (node (lf 16257413673) (lf 6767929488075820) (lf 16257413673) (lf 16257413673)) (node (lf 16661580711074) (lf 11289068849166) (lf 16661580711074) (lf 16661580711074)) (lf 211313)) (node (node (lf 11842341913732) (lf 7189452077160472) (lf 11842341913732) (lf 11842341913732)) (node (lf 17071673) (lf 17479207775284) (lf 17071673) (lf 17071673)) (node (lf 32409245391) (lf 13491047004196) (lf 32409245391) (lf 32409245391)) (lf 51144734)) (node (node (lf 7931189803) (lf 17477865592862) (lf 7931189803) (lf 7931189803)) (node (lf 8177095005538440) (lf 8950875086690368) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6777925770114281528) (lf 16378081343530) (lf 6777925770114281528) (lf 6777925770114281528)) (lf 24470383668))) (node (node (node (lf 22720877189) (lf 16512031144976) (lf 22720877189) (lf 22720877189)) (node (lf 8457467242565776) (lf 12529508576296) (lf 8457467242565776) (lf 8457467242565776)) (node (lf 102039) (lf 8386955540200456) (lf 102039) (lf 102039)) (lf 219447)) (node (node (lf 27963499150) (lf 8950044010512400) (lf 27963499150) (lf 27963499150)) (node (lf 17067308306584) (lf 7472304129867820) (lf 17067308306584) (lf 17067308306584)) (node (lf 8671741968485542) (lf 12251159356430) (lf 8671741968485542) (lf 8671741968485542)) (lf 211867)) (node (node (lf 86569) (lf 6767926803721240) (lf 86569) (lf 86569)) (node (lf 25953923248) (lf 16521157978164) (lf 25953923248) (lf 25953923248)) (node (lf 17343766065) (lf 11704606938150) (lf 17343766065) (lf 17343766065)) (lf 33337176094)) (node (node (lf 8199096845) (lf 32241641502) (lf 8199096845) (lf 8199096845)) (node (lf 11759150178276422) (lf 8742243827507272) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 34290392767) (lf 8175442357940272) (lf 34290392767) (lf 34290392767)) (lf 16517144830006)))) (node (node (node (node (lf 99975) (lf 14594751899712) (lf 99975) (lf 99975)) (node (lf 14910510607) (lf 14594320924702) (lf 14910510607) (lf 14910510607)) (node (lf 29663823) (lf 7328125834763272) (lf 29663823) (lf 29663823)) (node (lf 206089) (lf 13080624921650) (lf 206089) (lf 206089))) (node (node (lf 9434640309819914) (lf 6767238535206928) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 25684176535) (lf 8950596987555880) (lf 25684176535) (lf 25684176535)) (node (lf 47691) (lf 12666678561804) (lf 47691) (lf 47691)) (lf 216399)) (node (node (lf 48575113) (lf 8953892301238288) (lf 48575113) (lf 48575113)) (node (lf 17062723131) (lf 8742240069410860) (lf 17062723131) (lf 17062723131)) (node (lf 17074703682728) (lf 8174203796737060) (lf 17074703682728) (lf 17074703682728)) (lf 13426105548816)) (node (node (lf 14107824649) (lf 8458838260885528) (lf 14107824649) (lf 14107824649)) (node (lf 101959) (lf 8742241411588150) (lf 101959) (lf 101959)) (node (lf 32407659185) (lf 14315952306214) (lf 32407659185) (lf 32407659185)) (lf 13424770706476))) (node (node (node (lf 3936775) (lf 16521179750484) (lf 3936775) (lf 3936775)) (node (lf 8737021457) (lf 17070915889182) (lf 8737021457) (lf 8737021457)) (node (lf 32401366729) (lf 8174200038640648) (lf 32401366729) (lf 32401366729)) (node (lf 198949) (lf 15968447265852) (lf 198949) (lf 198949))) (node (node (lf 74257) (lf 17061789064208) (lf 74257) (lf 74257)) (node (lf 16255315509) (lf 16515789249580) (lf 16255315509) (lf 16255315509)) (node (lf 58987) (lf 23906509836) (lf 58987) (lf 58987)) (lf 217441)) (node (node (lf 22051) (lf 11565285265432) (lf 22051) (lf 22051)) (node (lf 17062190623) (lf 14594320924718) (lf 17062190623) (lf 17062190623)) (node (lf 63281837) (lf 12116673191972) (lf 63281837) (lf 63281837)) (lf 13216056901656)) (node (node (lf 31321313957) (lf 17477328719902) (lf 31321313957) (lf 31321313957)) (node (lf 31327621831) (lf 17486992433210) (lf 31327621831) (lf 31327621831)) (node (lf 65400503) (lf 6486179362923562) (lf 65400503) (lf 65400503)) (lf 51144750))) (node (node (node (lf 9808654857) (lf 8947295231422480) (lf 9808654857) (lf 9808654857)) (node (lf 25950509713) (lf 12529507523624) (lf 25950509713) (lf 25950509713)) (node (lf 56994501) (lf 12662653087752) (lf 56994501) (lf 56994501)) (node (lf 208171) (lf 16380770442302) (lf 208171) (lf 208171))) (node (node (lf 10884489741) (lf 8949356815739920) (lf 10884489741) (lf 10884489741)) (node (lf 25952611993) (lf 7471616935095340) (lf 25952611993) (lf 25952611993)) (node (lf 29151847) (lf 5992769758186510) (lf 29151847) (lf 29151847)) (lf 219505)) (node (node (lf 23128786052) (lf 8737564460603416) (lf 23128786052) (lf 23128786052)) (node (lf 8740172337) (lf 13769684058164) (lf 8740172337) (lf 8740172337)) (node (lf 34288291535) (lf 22045292580) (lf 34288291535) (lf 34288291535)) (lf 51147806)) (node (node (lf 31452124834) (lf 25786604574) (lf 31452124834) (lf 31452124834)) (node (lf 20748875) (lf 8951012525644864) (lf 20748875) (lf 20748875)) (node (lf 65393369) (lf 13079551179818) (lf 65393369) (lf 65393369)) (lf 26222821428))) (node (node (node (lf 27017945737) (lf 11564211523600) (lf 27017945737) (lf 27017945737)) (node (lf 47802018) (lf 8738253802859560) (lf 47802018) (lf 47802018)) (node (lf 45653) (lf 15961205821448) (lf 45653) (lf 45653)) (lf 198973)) (node (node (lf 109209) (lf 8458012553416720) (lf 109209) (lf 109209)) (node (lf 8202774059) (lf 7191378906877996) (lf 8202774059) (lf 8202774059)) (node (lf 15194165801) (lf 13075775780878) (lf 15194165801) (lf 15194165801)) (lf 219519)) (node (node (lf 14103629349) (lf 13214557434904) (lf 14103629349) (lf 14103629349)) (node (lf 35395) (lf 13218583966774) (lf 35395) (lf 35395)) (node (lf 15194169905) (lf 6486041387098150) (lf 15194169905) (lf 15194169905)) (lf 13423427475496)) (node (node (lf 23667758244) (lf 13218583964702) (lf 23667758244) (lf 23667758244)) (node (lf 32132931271) (lf 8740320219015244) (lf 32132931271) (lf 32132931271)) (node (lf 34290130110) (lf 15966568216624) (lf 34290130110) (lf 34290130110)) (lf 25812566074)))) (node (node (node (node (lf 9703941) (lf 17068653080640) (lf 9703941) (lf 9703941)) (node (lf 14914706959) (lf 14045636759582) (lf 14914706959) (lf 14914706959)) (node (lf 15187876425) (lf 6485212726839304) (lf 15187876425) (lf 15187876425)) (node (lf 203021) (lf 13081412925496) (lf 203021) (lf 203021))) (node (node (lf 6316368399) (lf 7470925982226448) (lf 6316368399) (lf 6316368399)) (node (lf 25683650215) (lf 8951421621282856) (lf 25683650215) (lf 25683650215)) (node (lf 63051) (lf 12667215434764) (lf 63051) (lf 63051)) (lf 217429)) (node (node (lf 16530959) (lf 20414741528) (lf 16530959) (lf 16530959)) (node (lf 8740691487) (lf 25786607662) (lf 8740691487) (lf 8740691487)) (node (lf 120427) (lf 6485628801799204) (lf 120427) (lf 120427)) (lf 16514589712400)) (node (node (lf 22726658697) (lf 8953893374980120) (lf 22726658697) (lf 22726658697)) (node (lf 52792967) (lf 14044563013690) (lf 52792967) (lf 52792967)) (node (lf 127731) (lf 7331428396203046) (lf 127731) (lf 127731)) (lf 13426112888876))) (node (node (node (lf 39654023) (lf 10464695693328) (lf 39654023) (lf 39654023)) (node (lf 15183667757) (lf 17488066179102) (lf 15183667757) (lf 15183667757)) (node (lf 32401365649) (lf 6696731277808648) (lf 32401365649) (lf 32401365649)) (node (lf 207141) (lf 15969252575292) (lf 207141) (lf 207141))) (node (node (lf 10876100109) (lf 13213483690000) (lf 10876100109) (lf 10876100109)) (node (lf 16255315497) (lf 23100680236) (lf 16255315497) (lf 16255315497)) (node (lf 118467) (lf 27938289676) (lf 118467) (lf 118467)) (lf 197987)) (node (node (lf 87715) (lf 8455814603886616) (lf 87715) (lf 87715)) (node (lf 34141732534) (lf 16519547359278) (lf 34141732534) (lf 34141732534)) (node (lf 17075330639) (lf 12254112146468) (lf 17075330639) (lf 17075330639)) (lf 16514591809560)) (node (node (lf 31319216777) (lf 23100676126) (lf 31319216777) (lf 31319216777)) (node (lf 28104297097) (lf 7472856570040384) (lf 28104297097) (lf 28104297097)) (node (lf 66973367) (lf 8386135469876266) (lf 66973367) (lf 66973367)) (lf 26222821422))) (node (node (node (lf 4758337233298133508) (lf 19340999696) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 32397157033) (lf 16515252378664) (lf 32397157033) (lf 32397157033)) (node (lf 61017) (lf 13074970474504) (lf 61017) (lf 61017)) (lf 198961)) (node (node (lf 21258769) (lf 17061789070352) (lf 21258769) (lf 21258769)) (node (lf 33468804761) (lf 13217241789484) (lf 33468804761) (lf 33468804761)) (node (lf 64869095) (lf 6204150870201358) (lf 64869095) (lf 64869095)) (lf 214393)) (node (node (lf 5299825683971458054) (lf 13764315339800) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17331157553) (lf 16518473613364) (lf 17331157553) (lf 17331157553)) (node (lf 17487022118094) (lf 8176265381054500) (lf 17487022118094) (lf 17487022118094)) (lf 27423184926)) (node (node (lf 8200149547) (lf 34124356638) (lf 8200149547) (lf 8200149547)) (node (lf 5984022775292528652) (lf 8742242753765440) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 33355323) (lf 15965769224234) (lf 33355323) (lf 33355323)) (lf 33328787508))) (node (node (node (lf 7047339141565572) (lf 6766963657297936) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 7664330277) (lf 16515252384808) (lf 7664330277) (lf 7664330277)) (node (lf 45641) (lf 11429454825484) (lf 45641) (lf 45641)) (lf 211265)) (node (node (lf 14430743) (lf 7473125005498384) (lf 14430743) (lf 14430743)) (node (lf 11056284949313066) (lf 8739491290320940) (lf 11056284949313066) (lf 11056284949313066)) (node (lf 6489131342348980264) (lf 16374323247118) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 26210221072)) (node (node (lf 7661178377) (lf 7050088977301528) (lf 7661178377) (lf 7661178377)) (node (lf 11428729413) (lf 17479207777334) (lf 11428729413) (lf 11428729413)) (node (lf 12956660217192496) (lf 8385997494050854) (lf 12956660217192496) (lf 12956660217192496)) (lf 22591337512)) (node (node (lf 14911036971) (lf 16517131430942) (lf 14911036971) (lf 14911036971)) (node (lf 27971652750) (lf 8953351672225876) (lf 27971652750) (lf 27971652750)) (node (lf 33881713) (lf 8177091625394224) (lf 33881713) (lf 33881713)) (lf 28505319482)))) (node (node (node (node (lf 18106885) (lf 14183106911304) (lf 18106885) (lf 18106885)) (node (lf 90673) (lf 17069305270302) (lf 90673) (lf 90673)) (node (lf 15187876369) (lf 8174062599686152) (lf 15187876369) (lf 15187876369)) (node (lf 200975) (lf 24729647160) (lf 200975) (lf 200975))) (node (node (lf 4866635141830415366) (lf 19341007888) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8668436978558102) (lf 23099104300) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 24422989) (lf 14316489167884) (lf 24422989) (lf 24422989)) (lf 214359)) (node (node (lf 15897) (lf 13764315331608) (lf 15897) (lf 15897)) (node (lf 8471211551) (lf 32241641518) (lf 8471211551) (lf 8471211551)) (node (lf 122603) (lf 8174478674646052) (lf 122603) (lf 122603)) (lf 21917350936)) (node (node (lf 31319216807) (lf 12529507520542) (lf 31319216807) (lf 31319216807)) (node (lf 102985) (lf 17068231524410) (lf 102985) (lf 102985)) (node (lf 126583) (lf 15965232353318) (lf 126583) (lf 126583)) (lf 14594746656812))) (node (node (node (lf 43851399) (lf 10464701460496) (lf 43851399) (lf 43851399)) (node (lf 5478632320136138768) (lf 11842313803816) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 16520780028048) (lf 12112897269768) (lf 16520780028048) (lf 16520780028048)) (node (lf 202023) (lf 16383181627452) (lf 202023) (lf 202023))) (node (node (lf 12853775) (lf 16512031156240) (lf 12853775) (lf 12853775)) (node (lf 16257413685) (lf 16515789252652) (lf 16257413685) (lf 16257413685)) (node (lf 120483) (lf 27950882828) (lf 120483) (lf 120483)) (lf 207209)) (node (node (lf 5262036981152760836) (lf 6415395885439000) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 98881) (lf 17488066179118) (lf 98881) (lf 98881)) (node (lf 6597710796861000750) (lf 8175440747327524) (lf 6597710796861000750) (lf 6597710796861000750)) (lf 23128201246)) (node (node (lf 8174891678910600) (lf 14179318126622) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 29180138121) (lf 7262025213843520) (lf 29180138121) (lf 29180138121)) (node (lf 13238136269754456) (lf 13079533877290) (lf 13238136269754456) (lf 13238136269754456)) (lf 32255041582))) (node (node (node (lf 22722974343) (lf 13763241589776) (lf 22722974343) (lf 22722974343)) (node (lf 16518490708136) (lf 13766462826536) (lf 16518490708136) (lf 16518490708136)) (node (lf 111303) (lf 16373517940744) (lf 111303) (lf 111303)) (lf 197939)) (node (node (lf 28097979017) (lf 7261194137665552) (lf 28097979017) (lf 28097979017)) (node (lf 33468797593) (lf 17065547166764) (lf 33468797593) (lf 33468797593)) (node (lf 62770887) (lf 7330050785432590) (lf 62770887) (lf 62770887)) (lf 199555)) (node (node (lf 15829951401634) (lf 13214557431832) (lf 15829951401634) (lf 15829951401634)) (node (lf 33849913) (lf 17069305270324) (lf 33849913) (lf 33849913)) (node (lf 17343766121) (lf 16377280781348) (lf 17343766121) (lf 17343766121)) (lf 28505319454)) (node (node (lf 8199099917) (lf 26862446622) (lf 8199099917) (lf 8199099917)) (node (lf 54631108) (lf 7473132521691208) (lf 54631108) (lf 54631108)) (node (lf 13449243308649534) (lf 12255722759216) (lf 13449243308649534) (lf 13449243308649534)) (lf 13218609922102))) (node (node (node (lf 7048439728771716) (lf 7470651104317456) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 7664854567) (lf 7261197358891048) (lf 7664854567) (lf 7664854567)) (node (lf 31765017) (lf 12666410125324) (lf 31765017) (lf 31765017)) (lf 202053)) (node (node (lf 48049799) (lf 7473262444452880) (lf 48049799) (lf 48049799)) (node (lf 8740170285) (lf 8739766168229932) (lf 8740170285) (lf 8740170285)) (node (lf 33481412297) (lf 14312743673870) (lf 33481412297) (lf 33481412297)) (lf 21915261968)) (node (node (lf 6587435529) (lf 8457463871340568) (lf 6587435529) (lf 6587435529)) (node (lf 5840189336398889988) (lf 7472305472045110) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 63299281) (lf 8175028698899494) (lf 63299281) (lf 63299281)) (lf 16518890971176)) (node (node (lf 8468585999) (lf 26862449694) (lf 8468585999) (lf 8468585999)) (node (lf 107089) (lf 11700575672328) (lf 107089) (lf 107089)) (node (lf 33878593) (lf 8386548860481586) (lf 33878593) (lf 33878593)) (lf 33337176122))))) (node (node (node (node (node (lf 83589) (lf 14044996081728) (lf 83589) (lf 83589)) (node (lf 14910510631) (lf 13769684058142) (lf 14910510631) (lf 14910510631)) (node (lf 21274185) (lf 5991119685426184) (lf 21274185) (lf 21274185)) (node (lf 220075) (lf 23924340786) (lf 220075) (lf 220075))) (node (node (lf 9432437527680004) (lf 11839091005456) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 5588619561984085014) (lf 7472853348814888) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 56988313) (lf 16377276024844) (lf 56988313) (lf 56988313)) (lf 216397)) (node (node (lf 40185481) (lf 8951418400057360) (lf 40185481) (lf 40185481)) (node (lf 8740697655) (lf 8458840945240108) (lf 8740697655) (lf 8740697655)) (node (lf 32407655081) (lf 11429460593700) (lf 32407655081) (lf 32407655081)) (lf 21915268112)) (node (node (lf 7663276553) (lf 8458288505067544) (lf 7663276553) (lf 7663276553)) (node (lf 14045668541572) (lf 7473130105772086) (lf 14045668541572) (lf 14045668541572)) (node (lf 63296209) (lf 12666697445414) (lf 63296209) (lf 63296209)) (lf 23128205356))) (node (node (node (lf 100997) (lf 14595960645708) (lf 100997) (lf 100997)) (node (lf 8737021481) (lf 17482160576542) (lf 8737021481) (lf 8737021481)) (node (lf 28105874121) (lf 11425702497288) (lf 28105874121) (lf 28105874121)) (node (lf 215327) (lf 15967648272440) (lf 215327) (lf 215327))) (node (node (lf 27686674054) (lf 14038120553488) (lf 27686674054) (lf 27686674054)) (node (lf 8739122741) (lf 14041878649900) (lf 8739122741) (lf 8739122741)) (node (lf 52837) (lf 13080339177484) (lf 52837) (lf 52837)) (lf 211297)) (node (node (lf 33297) (lf 17062862797848) (lf 33297) (lf 33297)) (node (lf 8470158879) (lf 13769684058158) (lf 8470158879) (lf 8470158879)) (node (lf 120493) (lf 6697147352768548) (lf 120493) (lf 120493)) (lf 26212329496)) (node (node (lf 23800924809) (lf 14591099686942) (lf 23800924809) (lf 23800924809)) (node (lf 14114132489) (lf 16520084232250) (lf 14114132489) (lf 14114132489)) (node (lf 65400563) (lf 6697148158074922) (lf 65400563) (lf 65400563)) (lf 17477875334188))) (node (node (node (lf 5509489161) (lf 7469551592681488) (lf 5509489161) (lf 5509489161)) (node (lf 25950509737) (lf 8737566608087080) (lf 25950509737) (lf 25950509737)) (node (lf 11969020535546948) (lf 12250336224264) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 199979) (lf 7331843934292030) (lf 199979) (lf 199979))) (node (node (lf 10876099081) (lf 7471613176998928) (lf 10876099081) (lf 10876099081)) (node (lf 16257413657) (lf 7049404466883628) (lf 16257413657) (lf 16257413657)) (node (lf 27576901) (lf 6696319766251534) (lf 27576901) (lf 27576901)) (lf 213361)) (node (node (lf 23129574050) (lf 7259820821862424) (lf 23129574050) (lf 23129574050)) (node (lf 17331158585) (lf 25786610740) (lf 17331158585) (lf 17331158585)) (node (lf 34288819943) (lf 14315683870756) (lf 34288819943) (lf 34288819943)) (lf 24470383646)) (node (node (lf 5370334616419582986) (lf 13655070) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8177644761352328) (lf 7473268886903872) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 13238136266076216) (lf 22850598954) (lf 13238136266076216) (lf 13238136266076216)) (lf 26220194868))) (node (node (node (lf 27015844485) (lf 17061789056016) (lf 27015844485) (lf 27015844485)) (node (lf 7933291059) (lf 6767928951204904) (lf 7933291059) (lf 7933291059)) (node (lf 126615) (lf 8177086256685064) (lf 126615) (lf 126615)) (lf 220471)) (node (node (lf 14317311564936) (lf 7191375148781584) (lf 14317311564936) (lf 14317311564936)) (node (lf 17068248617112) (lf 8457466555695148) (lf 17068248617112) (lf 17068248617112)) (node (lf 119401) (lf 12663458394126) (lf 119401) (lf 119401)) (lf 213375)) (node (node (lf 6587436581) (lf 8456776676568088) (lf 6587436581) (lf 6587436581)) (node (lf 50691256) (lf 17074673999924) (lf 50691256) (lf 50691256)) (node (lf 15195742769) (lf 7330054006658086) (lf 15195742769) (lf 15195742769)) (lf 34134096926)) (node (node (lf 46488235) (lf 33317480478) (lf 46488235) (lf 46488235)) (node (lf 11757088458443790) (lf 8953350061613128) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 66972910) (lf 13080339183664) (lf 66972910) (lf 66972910)) (lf 16518894641206)))) (node (node (node (node (lf 26080775300) (lf 16518487007296) (lf 26080775300) (lf 26080775300)) (node (lf 8468057615) (lf 16518473613342) (lf 8468057615) (lf 8468057615)) (node (lf 21274129) (lf 5851894024521736) (lf 21274129) (lf 21274129)) (node (lf 208137) (lf 8177091893829682) (lf 208137) (lf 208137))) (node (node (lf 9434640309031940) (lf 7048713514014736) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 33201943223) (lf 8458290652551208) (lf 33201943223) (lf 33201943223)) (node (lf 63069) (lf 22295890956) (lf 63069) (lf 63069)) (lf 218447)) (node (node (lf 56963721) (lf 11565283687448) (lf 56963721) (lf 56963721)) (node (lf 8740695599) (lf 8953346303516716) (lf 8740695599) (lf 8740695599)) (node (lf 16524007542952) (lf 11429478419492) (lf 16524007542952) (lf 16524007542952)) (lf 14044983498768)) (node (node (lf 5335924988247821320) (lf 8740313239693336) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 20746823) (lf 8953347645694006) (lf 20746823) (lf 20746823)) (node (lf 16593398636720) (lf 15965226039334) (lf 16593398636720) (lf 16593398636720)) (lf 23128208428))) (node (node (node (lf 10228231) (lf 17074693664880) (lf 10228231) (lf 10228231)) (node (lf 15179472401) (lf 17483234322462) (lf 15179472401) (lf 15179472401)) (node (lf 28105872017) (lf 11425720323080) (lf 28105872017) (lf 28105872017)) (node (lf 199973) (lf 16380765699132) (lf 199973) (lf 199973))) (node (node (lf 2285640201) (lf 17474107497488) (lf 2285640201) (lf 2285640201)) (node (lf 8739122729) (lf 17065547160620) (lf 8739122729) (lf 8739122729)) (node (lf 6381115388755739682) (lf 24711819276) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 218465)) (node (node (lf 26147) (lf 11565286838296) (lf 26147) (lf 26147)) (node (lf 5733016363415923758) (lf 16518473613358) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 105133) (lf 12254094320676) (lf 105133) (lf 105133)) (lf 13426107645976)) (node (node (lf 31317117577) (lf 23097530398) (lf 31317117577) (lf 31317117577)) (node (lf 28104298121) (lf 17488066179130) (lf 28104298121) (lf 28104298121)) (node (lf 66973427) (lf 12254899627050) (lf 66973427) (lf 66973427)) (lf 24470383662))) (node (node (node (lf 4757210232804084740) (lf 11564209945616) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 32397157037) (lf 13216704912424) (lf 32397157037) (lf 32397157037)) (node (lf 111317) (lf 7331012052807688) (lf 111317) (lf 111317)) (node (lf 216367) (lf 8177094309748804) (lf 216367) (lf 216367))) (node (node (lf 12853769) (lf 13213483693072) (lf 12853769) (lf 12853769)) (node (lf 33470902967) (lf 8456779360922668) (lf 33470902967) (lf 33470902967)) (node (lf 27577895) (lf 6203875992292366) (lf 27577895) (lf 27577895)) (lf 203659)) (node (node (lf 85543) (lf 8948670694709272) (lf 85543) (lf 85543)) (node (lf 17070649) (lf 14044563013684) (lf 17070649) (lf 17070649)) (node (lf 8953355324476622) (lf 7331428127767588) (lf 8953355324476622) (lf 8953355324476622)) (lf 25812566046)) (node (node (lf 61429410) (lf 26862443550) (lf 61429410) (lf 61429410)) (node (lf 105037) (lf 8458843629594688) (lf 105037) (lf 105037)) (node (lf 65393337) (lf 8176266186360874) (lf 65393337) (lf 65393337)) (lf 28505319476))) (node (node (node (lf 27022140041) (lf 11564213096464) (lf 27022140041) (lf 27022140041)) (node (lf 32528492194) (lf 8949360036965416) (lf 32528492194) (lf 32528492194)) (node (lf 23374409) (lf 11701380979724) (lf 23374409) (lf 23374409)) (lf 205117)) (node (node (lf 109189) (lf 8739487532224528) (lf 109189) (lf 109189)) (node (lf 8471209515) (lf 7261747651579948) (lf 8471209515) (lf 8471209515)) (node (lf 16267907625) (lf 13488094214158) (lf 16267907625) (lf 16267907625)) (lf 221567)) (node (node (lf 7663276583) (lf 16513104901144) (lf 7663276583) (lf 7663276583)) (node (lf 101059) (lf 14592978744374) (lf 101059) (lf 101059)) (node (lf 17343750705) (lf 12116923801638) (lf 17343750705) (lf 17343750705)) (lf 22591331368)) (node (node (lf 6589011495) (lf 13768341875742) (lf 6589011495) (lf 6589011495)) (node (lf 32132931215) (lf 8951426453121100) (lf 32132931215) (lf 32132931215)) (node (lf 17347441265) (lf 16378886649904) (lf 17347441265) (lf 17347441265)) (lf 26222821434)))) (node (node (node (node (lf 18092549) (lf 17480559688768) (lf 18092549) (lf 18092549)) (node (lf 5444222897855681574) (lf 14183076237342) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 10891858449) (lf 11288263542792) (lf 10891858449) (lf 10891858449)) (node (lf 206093) (lf 14318368225336) (lf 206093) (lf 206093))) (node (node (lf 10615529999) (lf 8456088408053776) (lf 10615529999) (lf 10615529999)) (node (lf 25683644055) (lf 8742239532539944) (lf 25683644055) (lf 25683644055)) (node (lf 23793337672778) (lf 22832763916) (lf 23793337672778) (lf 23793337672778)) (lf 218453)) (node (node (lf 19662099983374) (lf 12527360031768) (lf 19662099983374) (lf 19662099983374)) (node (lf 17062723119) (lf 26862446638) (lf 17062723119) (lf 17062723119)) (node (lf 29152811) (lf 11704338502692) (lf 29152811) (lf 29152811)) (lf 16518884679696)) (node (node (lf 31317118629) (lf 11842310131742) (lf 31317118629) (lf 31317118629)) (node (lf 60661447) (lf 14182002491450) (lf 60661447) (lf 60661447)) (node (lf 124629) (lf 8175853332626470) (lf 124629) (lf 124629)) (lf 13767023562796))) (node (node (node (lf 43848327) (lf 5921439209238544) (lf 43848327) (lf 43848327)) (node (lf 8737018385) (lf 11842310658088) (lf 8737018385) (lf 8737018385)) (node (lf 32401363601) (lf 7330049980126216) (lf 32401363601) (lf 32401363601)) (node (lf 208165) (lf 16381571008572) (lf 208165) (lf 208165))) (node (node (lf 4464137) (lf 14038120556560) (lf 4464137) (lf 4464137)) (node (lf 16255315481) (lf 13217241786412) (lf 16255315481) (lf 16255315481)) (node (lf 118435) (lf 31165806604) (lf 118435) (lf 118435)) (lf 202083)) (node (node (lf 91811) (lf 8737289582694424) (lf 91811) (lf 91811)) (node (lf 66683071) (lf 16520084232238) (lf 66683071) (lf 66683071)) (node (lf 17075330607) (lf 12666411184164) (lf 17075330607) (lf 17075330607)) (lf 16518886776856)) (node (node (lf 31321313929) (lf 13217241782302) (lf 31321313929) (lf 31321313929)) (node (lf 31329718981) (lf 8458018995867712) (lf 31329718981) (lf 31329718981)) (node (lf 64868023) (lf 12254917452842) (lf 64868023) (lf 64868023)) (lf 26894700590))) (node (node (node (lf 20573393543) (lf 12526286289936) (lf 20573393543) (lf 20573393543)) (node (lf 32392958609) (lf 17065010289704) (lf 32392958609) (lf 32392958609)) (node (lf 60999) (lf 13487288907784) (lf 60999) (lf 60999)) (lf 201009)) (node (node (lf 23794622089) (lf 17474107503632) (lf 23794622089) (lf 23794622089)) (node (lf 25952604825) (lf 13766999700524) (lf 25952604825) (lf 25952604825)) (node (lf 61198023) (lf 6485625849009166) (lf 61198023) (lf 61198023)) (lf 215971)) (node (node (lf 24606232199) (lf 16513104895000) (lf 24606232199) (lf 24606232199)) (node (lf 33849917) (lf 17068231524404) (lf 33849917) (lf 33849917)) (node (lf 17487022116046) (lf 8177090014781476) (lf 17487022116046) (lf 17487022116046)) (lf 27431573534)) (node (node (lf 6588487181) (lf 24441808926) (lf 6588487181) (lf 6588487181)) (node (lf 11687544482993164) (lf 8953348987871296) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 130687) (lf 6486180168229936) (lf 130687) (lf 130687)) (lf 33337176116))) (node (node (node (lf 7048438653193348) (lf 7048438636105744) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 8201201189) (lf 17065010295848) (lf 8201201189) (lf 8201201189)) (node (lf 62041) (lf 11704333781004) (lf 62041) (lf 62041)) (lf 220481)) (node (node (lf 14433815) (lf 8458287431325712) (lf 14433815) (lf 14433815)) (node (lf 8740173365) (lf 8950597524426796) (lf 8740173365) (lf 8740173365)) (node (lf 6489413298765205544) (lf 19092502542) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 11566787350544)) (node (node (lf 14107824679) (lf 7190826466705432) (lf 14107824679) (lf 14107824679)) (node (lf 13578310213) (lf 7050093003833398) (lf 13578310213) (lf 13578310213)) (node (lf 6633810031208865840) (lf 6486178826052646) (lf 6633810031208865840) (lf 6633810031208865840)) (lf 13216730873896)) (node (node (lf 8468586023) (lf 17066889341982) (lf 8468586023) (lf 8468586023)) (node (lf 31998451342) (lf 8953905186140272) (lf 31998451342) (lf 31998451342)) (node (lf 33881665) (lf 14317307076656) (lf 33881665) (lf 33881665)) (lf 32255041594)))) (node (node (node (node (lf 70277) (lf 14595423774792) (lf 70277) (lf 70277)) (node (lf 6589012521) (lf 17481623703582) (lf 6589012521) (lf 6589012521)) (node (lf 29663817) (lf 11288281368584) (lf 29663817) (lf 29663817)) (node (lf 214297) (lf 7331430812122168) (lf 214297) (lf 214297))) (node (node (lf 4866635143709728266) (lf 12526286298128) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 8668024526163094) (lf 12530044394540) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 66141) (lf 15965762901004) (lf 66141) (lf 66141)) (lf 217431)) (node (node (lf 15889) (lf 14039194287128) (lf 15889) (lf 15889)) (node (lf 17062196791) (lf 24442858542) (lf 17062196791) (lf 17062196791)) (node (lf 120491) (lf 8385584908751908) (lf 120491) (lf 120491)) (lf 26212318232)) (node (node (lf 24874667657) (lf 22563803166) (lf 24874667657) (lf 24874667657)) (node (lf 14112034313) (lf 17480549957690) (lf 14112034313) (lf 14112034313)) (node (lf 33354359) (lf 16377549216806) (lf 33354359) (lf 33354359)) (lf 16515802652716))) (node (node (node (lf 43855495) (lf 6414020422152208) (lf 43855495) (lf 43855495)) (node (lf 5480322201191733288) (lf 6767241756432424) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 16520780026000) (lf 6697143594672136) (lf 16520780026000) (lf 16520780026000)) (node (lf 207143) (lf 27950882876) (lf 207143) (lf 207143))) (node (node (lf 21242383) (lf 17061789067280) (lf 21242383) (lf 21242383)) (node (lf 7664325145) (lf 17065547163692) (lf 7664325145) (lf 7664325145)) (node (lf 124611) (lf 31172120588) (lf 124611) (lf 124611)) (lf 209257)) (node (node (lf 5263725831013024772) (lf 11840166320152) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740698681) (lf 24442858548) (lf 8740698681) (lf 8740698681)) (node (lf 6597218146260130862) (lf 8386546981433380) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 26217568286)) (node (node (lf 8175441434724488) (lf 14591636559902) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 31327621769) (lf 7473131447949376) (lf 31327621769) (lf 31327621769)) (node (lf 13238136269754424) (lf 13491852310570) (lf 13238136269754424) (lf 13238136269754424)) (lf 32263430190))) (node (node (node (lf 27017941639) (lf 14038120545296) (lf 27017941639) (lf 27017941639)) (node (lf 16516476129424) (lf 16515252381736) (lf 16516476129424) (lf 16516476129424)) (node (lf 126681) (lf 18287196168) (lf 126681) (lf 126681)) (lf 210231)) (node (node (lf 23660403848) (lf 7472300371771408) (lf 23660403848) (lf 23660403848)) (node (lf 13219017609368) (lf 7050091661656108) (lf 13219017609368) (lf 13219017609368)) (node (lf 62770855) (lf 8174475721856014) (lf 62770855) (lf 62770855)) (lf 201607)) (node (node (lf 15828072088710) (lf 14039194298392) (lf 15828072088710) (lf 15828072088710)) (node (lf 33849905) (lf 14595931543604) (lf 33849905) (lf 33849905)) (node (lf 15195755089) (lf 6204154091426854) (lf 15195755089) (lf 15195755089)) (lf 32255041566)) (node (node (lf 8200149541) (lf 27400366110) (lf 8200149541) (lf 8200149541)) (node (lf 106063) (lf 8458294947518536) (lf 106063) (lf 106063)) (node (lf 13449243308645438) (lf 12668021796912) (lf 13449243308645438) (lf 13449243308645438)) (lf 13426115510326))) (node (node (node (lf 3938827) (lf 8455813530144784) (lf 3938827) (lf 3938827)) (node (lf 8470160935) (lf 7472303592996904) (lf 8470160935) (lf 8470160935)) (node (lf 56994505) (lf 22027454476) (lf 56994505) (lf 56994505)) (lf 209221)) (node (node (lf 24467549830) (lf 8458424870280208) (lf 24467549830) (lf 24467549830)) (node (lf 11122667829094444) (lf 7473266202549292) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 33481412265) (lf 5992772710976548) (lf 33481412265) (lf 33481412265)) (lf 21915265040)) (node (node (lf 14105727525) (lf 8738938850148376) (lf 14105727525) (lf 14105727525)) (node (lf 28642218693) (lf 8457467897872438) (lf 28642218693) (lf 28642218693)) (node (lf 63299249) (lf 12254380581926) (lf 63299249) (lf 63299249)) (lf 17065021599784)) (node (node (lf 14914708015) (lf 28476208158) (lf 14914708015) (lf 14914708015)) (node (lf 10892384841) (lf 12112894105608) (lf 10892384841) (lf 10892384841)) (node (lf 33874497) (lf 12668308058162) (lf 33874497) (lf 33874497)) (lf 34134096954))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2625db728e8a6176cddb251b948e2fc893e522932e08f823a435925612c86d251e9472182947607b946e5239cbe32f8dca3489d8d33bccf233b5db351f82424cb5daf3758d1b3658d1972fcb421569cbd76ac8ea20f8949769c9b22875da300f80ae0075d9f1428cc736b8cc530fcdae30f4b4f2d58b4e2624ceb33a8dc5766c41a6f75d9721587b9357cd623575d9328e8af629840fb1ca88d103dc0f600280f914ac9a614a5d8f076948622188da2255d8b1339c0d760cb522ca9d8151bd46e4cb5c031339c0151bd46e524824251f8b523b58eda2f3823a495891216d8ba6761c9a628e9d11760cbce75fca862a3898951bd32e090947a4cb864a2cc948624c88862ea947e236823a49585b61b5946e3708d26225546f51f8dce51b823e435546f12c948a51b8bea75eca6e2ef5d771558509333ccf23335d732428a062e95d3b74e8d2575bcd4e75acdca3715d672d286262ee5d5f075801d755c7221e45d4313385e574ecdc23735d1b2698bcd744cb2a2624c573588c55743cd5e3588db533acdca33a427f00e827d323c9c627088d1136c26627184d9135c266135852623489c632344d709982ba1708b561355d0325e896201b82bd310cd623105cef7408c5d739c9b275058d701e8145634c9be2a858c324288d1620cb1226c833a286410728b841a0418391601c9b20ce9d31360c01a0514ce305180762344cdf3608cdd336c9a62a84cbb041840a0e44c8f02082bd322c2da61544e309b84e1301c9aa2624c031b184c5256c72a007469b040811d137c26e137465f03f8166043460709b9d0d17fc8fe234452b2bd8a1d136c0820b044d727188d10e5c04e739402309891e662080220b29d12752986e0969cee0c9832e62798ce0e598b21a684d663085d63388c8a3238c023018caa11f847a2b098d226f9806059981a01e82c613d865d135d1e6620802273b832662798b21a683960cb98ce74482ca1358c8a3008caa635847d135c39673b8262755989214a84d90e5dd4a61b91e67579d1a6249d3a75991e67529d5e746989261b84f60969d12181839625684d632e8c0217f98b10e5dd66752986e0969d1218198b260181023368395759d1e6620802273b83261ac989d758ccb235dcd9e35d5d5f73b9d4a61b91e662082620fa83e6634981a26f9d4301e82c573bd80675291e673b86067509881309cdbe3095d5b3728da1755dd4a61b825a74e8ce1754c9722a85d4f05984790ffc3fe11f5d4b0f48262751ca3e0e65d43074819244e5d2f7458485008c26274b80210a5c2620a54cdb3228c0217fccda17f47171b7871574fc9a62875d372698a1974cc07a0af5d1f3099d0336f8cad008c28e61b826262c80221769d31008d86e18182620a5800a74080225255d0361b91e6620826273b83ea0af89be634402360198b20088102096860647998823389d02322846e3008c22043460747486067479891181dd360f4860661b9d3b17698b131ccdba31c5d37098825e74cc4e2624428f09883d20a35d2f0e8828d181c606749c262012829531ec2620148295181d1d20f49d2661b8ce23228c0274a91e6620860662c41170648115302cc0a31e5d2b0e891d1749dd1e62491e674a9d2673b5d2b47998820989d22627832661583f62ab98d1749c3266279d2313998b1743cb2613758d72b598d5338d1e67439881197ccae338847e1978ab62b08bae6348a3a2a85d1b61b9d1a6205d1f09884e1746dcee0f8852a6305d1731c8dba32a5d1360191e662083c662c460733686061aa98d5743d8060e3c1020eb838d742cc76741cdbe3235d0304083ba17f838e6328cd973fd8ca3085cfb1b780521c35caf1b780521c458cb36e8c89479c3d6474c26272b4d6f1ca81e2243879130bcd4a30b4cfb30a8c633678cf9311c2620a3428b09882890a4c2620148291290cd9e31844e32c984e1211cc0a35b895d20aca420e64823096806210282a5202cdca31146a322d8c4e36b8d391a3c68e21191e620a87fe47f468f1a391e64768806474468f1a397be20297c11a3c83a20897b519fc67e70f9c2e1a19c4919fc68e71f867e725468f1a386a2715588b09b84e1211c84620b88165f451e747991ee20491cd61fc05e26782a561cd48e27695e95f2cad21d397c961ad86a61c987e105988961cc3ea0f898c961ad86261c83fe61a5cf7285838173cca3e0e75cef61598820f7986d73ad3ba4f389d24f2476f0b982ce60e47571db875623447972908aa51e2c79622e8789739c6de22887150a6c2620a65243489812e4904d1f243822527ccd5227bcdc2349494f27c894e27b47ab1e687a9303cc0e3475ce31c8884e1fa5cdf1c887f1736c5b616b9355735d84261d82ee6214aaf290839d2aacaae2588aa9734c5aa733c9120895ccb3158d623765cc72928989730ca4e2625cbf13385093e3cf8e3e2898972ec8fa15b8b8172ddcb6090824e4335cb7508823e4715cb372c942208e92fd72cc24a090924d72bc04a0a65cab094827d) (ReplayFast.packedGroup 6 0x24485ba57088ce089956f02e9d5d4dbd58a5728932236889627b8da63488d1255b95be349936e5748be227785825758b865518b3a2f3536f4db8d25571cb5623455ab1e6892d562d5be7ab92814dbd5ca24c88da2258d227a08f263ca928276095d632f956e4db9da2734958a1548b4a19581ee14284ce56a55472998a9257195461c79e7e1f55ebf1c78dbd570c91228285ba2e9511b36a95be572893223692827ae95c222589ee354894a210880e4469eaa5715ebb24c88da7adc8261ba9e257acc1420075eaf210880e209911a57195c27aac1d67a9c7127655ea301e82c57a7c9de7765e4b2d48ba5786c742273874a79255cf36a95be57295ce20f9e1a7a09e9e36a95ca5738bea57594824a095be20f89322369ea20359cd21995ea32d48bce29995ce56f8d2627688965518d2a1158d922b95e9f36a95be5739e824db95ca236893276a8d5227b88921ba95c21b98d4e344883e76595c61c79e9e1f581325515e9f2998a6a5759e9b2d48bcd7a2c0d60895e87013871536acdaa4a09e860369e817a1de8a7a15e9723382257a1d2827a18a0e29481d61c587897a4cd1a3565e874a08d2629481d655b9e867a2c86e7a05e87570928224395ca24c88da7a295d2160889634889ee3448da67a189ce2e187162ce88ae2cf878657587222f395c62999e8f2008dbd7a2ca067a1c3961e24dab5728daa7a0d36e08f911979ec1f20075cdf1c8887936ad5ce7378daa786d5d22fc9cd536ad5ce737928203689322368daa5709e1a2fa95d62d48bce29995460e588963488d1279e885e571879a1f49e7f04c936d79ec90e1e1878a2328b9e3475e1b5739cde735c93223689f136ad5ce73792822438932236886636a9e1a27b85ba2848d527358949737d2823c98f2a2069cde5719e770509d5d36ac0da2198daa7865e732598b3514dc5362255e6f37389ee2255e6b01980e9314cd1a31440fb01d80f9799c8f278a5e631e39e5f2318ba5796c92a2ed4a8b2628a8a1f95e5700f80e9794cbaa2cf8be22ee5dd715b9dd5793c7221fa5cd72fa9cd62e95e4b008838536acdaa791c6e6224470b0118709790c1fa0075e3f12b81d278ec0b2032801d78dc0de0745e33037890a2849e1176bddae1f25e2f1ba88921e98d0f3438d2978ac93227c5e2722489ee3548949788cc0e3665d23748989177fc1260705d7f29c87d5751dcaa73b848927cc94a27c889561fc4ae0744f8f26f82c5313cbaa2ee4c4b3128c4e27b8d3a224871a77f4dcb0148299370dd7e2f34dbf1e687c936ec04e1c34daf29b86522f04dab2848789367cc6a30b8121365c7221e04d8b07e8d8701c88d135fcd123414d6f2f78d8935ac00a35b4d632cb8f8d09fc99609f4d4b0999d4532ec25632e482b09a88291dbc2e21db4cf30bc987d0e3c25a0e342a709582a50e4c25a0e446f71b686f51bec6da1be489722188950a0c2520a0427b0948279335ccf23354d433588d41305cd9e3054cf736f8cf5317cdbe3174d0f3658d0d321cd963214d3b36b8d39351cdae36a4d0b3708d0924bcdca24b4ce73398d8534fcce635f4cff3398cfd306cd4a306495f36e895d30dcdba30d495f35a895d24bcd4624b48b734f88b534ecd3a22d4d4335088b50aac2560aa5cbb2d09cb9779c9127795ce70999ce5041c25a0415d330999d3173cc26a73c5e1f26f87952abc26a2ab47071b787051c4c6de1c442c309982c10b1c2660b142bf09982bd0aec2660ae42b709982b51c2c6de1c2470f1b7870d0e7c26a0e7439b09a839960dc02260d58931389891734c1f673458070999805786c0da12e81d1785c7262345e131c8885e1e45e0f00f81e1782c9662865d1b2d99d1975fcb2e75f52834a0823a4db5e072919db9780c7222345dff1b9878577ec4762bb5df733a86c1340cdae3405df3291898977bcb8a3688dc73728dc62ee5deb2ea863e2d28bb9779cb5a16a8ba5778ca92777cbce2f58b6a1995ddb15a9dd72d08b89224c8862245dd328e9db9773c9d627795e51d4c71e1d45dcb2cc9575763cf3a3cd9d81737c83220f881a57095be73895c5735cb525755493036886e073548f0c6983d34bcd6234b4d133728d11362cb3e362548b09a9d45362ca6e2bb8bc275a8d89205c9de23d80961c788161d44d933658d91521c9d62e254832d48bd151fccbe35354736b9831a7354ca733c8ca5143c2a2143546f2169cdd4cbcdd6327cd9632745373b58b8114cc5322338535495c7de05450d70368d1d349d32e349823a4954ed727b8da5349ced6241948624c890e520932e090947e51b9472166823e4358eda5229daa3548dc234989327634edb12c86d53b5d32e090947e51c859a08f90d607d8ed63b69da2089546f51c946e5238be25249dc72da86622f45db315e8b8151ec50a51dc5e63308cd33708cd1223c8861ba888d32fcdca32f547351d932e07b9db251b948e2d088ee51e863a51c855a72f9dc32e09d5b7568cbd76fdd6a3684d373728d3622d5dbb2d78b66)) (q (ReplayFast.packedGroup 6 0x1338f197b7cf161338f1d3f5cfd673ac49a1b44fd72f48bd628e94827d38b663f54d0b2f48b662f594820e89f4e28e8d0a3f5c6d22bf8a622a9885622887b9342cbd22f59fd20e88d0a7f29fde7f09fe26e39b7a2948fd67719ede56282666b284fe73a5edf2f48bd67f483a23429fca7f79fc27f89b8e2948fd67719dd61339ede3d65fe320a8bd57f7c3a217485da7f783ca20a99317f7c3a220a9a317f6d9760ed9b8d7f5cfee3fc95897f4d4827d381da7e7df9e091823a42c5fcb28e83a22988afe20a98f17f0c3a217799620ed8d0a6a15edf18d838a6de4fd75209dc67b78fd23f595897b7d4827b784ce3fd8ffa5625fa37b685c97b7d4823ea8fae5625ea308285c978fd57e13395b922dc63a22d4d0b28e8d0a0a65dd72fc8fcd73acbf23f2530f0e2930d688dede2e256e30bc9a014c3c43e68852bf2fc96e1310df5e18e8c410f8d2be0f884066b552bf6ec83de6bc52b72fc9c1934dc23e5014d0b003801276e4c433308cd21784c3f26f9ea1248df5672a489b2268836212930d226d09220c908921ac7820db8785082c5ae08292b648a420b4ad9eda16c820a4f38e8a3a18bf22f893ca37093d11cfc4aa1b4420b4ad85964eb8c421b788f24ad9eda16c81ea4f38e8609190aa2268d563519dd608286fe73a886a78f420b4ad85b24f388f231081ea7b6824642a889a3558d4677589ce3548d0a1b993be24d820a4ee9fca0379e124f09fa21e687a5082d2b64ef85b24f388f231081ea152859609190aa2268d563519dd630f8d4e34484a67f0873a2099cea082808a1cf8d3624881d206f886204987ce4f048b718d938d226c4a616585b24ad9fc23a186de7b681de22692be1bf93ba00780b222d52bf4ef8936252882620c9fa24ee92be4f25ed32839ed1310c2463104c4f2cf8c4d310d2b631090a97f3c9362524c431659eda4ad93ae07a84a607788f216c854a4f38b4272e8db63578c42082808a3a28e8600788b64ee9fba7d493be4f2891724d883225248b706f81d204981421fe93c2252871e245891a22d5fcb23f93b97f1c26609883797f0d3ce2d093ad7efc96a25d8aa57c0c0ca07452b74ad85ae1659f1619d9f854afca0e0379ed14add2be08e85ae7b68e4a39389367ef92b62d088ee1528dc24b09f0220c9ee14afc5ae08e92be7c584a62978a4a0e691d263c92754adc5ae16592b57efc5b216b823a4b1492b24a87c976fcb8276f8bb576bca761c7879a76b8bc5370de0637048b71f38d1a22d5fbb21981d17edc85a2a48b1d7ecc9ea7ebcd3e31b47ab1ba87a97eacbaa3715fa71cc81421fa5fa34ef88024f05f9f48c823e4205f9b25c8b357e5c5f67035f530379f517c7cb3e7c75f9307b9d9f77a8cce7675f8f21b81d17e2c63a07b9f5e3328c5608b5f8712986d17e0c9927515f7f3068d797dec7de21e5f771e687d17dcc4466525477133863a51d9f5d7dbdcf20f65f6b2998bcd7d7c1ee7d75f672cd9f6325c8a6175ec13275e822d1ecc93a1ba87b14adc23a4ad5f5f18e9cbd7d6c38a6e65f572908c297d4ca0e648c86e1e258f363c9f567d49b4a0f299217d5c3a60f083be64b5f530ec83b665258f37d49a4a63c83ba6885f537d498ee0f19a2d7d4c3ae0ea98fd7d2c00a0785f137c4865a19193d57c4d392192963d7c3df0e18f86564e55f0f193863619494097b6df1216c9f4a12384a612a9f4e7c3804e2cd897229887ba1fe85b216b85961529ed97d3cbd22c88b357d2df121b45f4708e94097d0cb0e0745f3f76f8b892e1cda22e15f3b2f09d6e252477724e88951d6c7761d688d17cdc9ae26a88d17ccc932225531f23c931d7cbced62255f2b4c9823a5195f274e19f2308e92995b4d6d25b58bea5b35edb7b588ee7b6823e08e909a4b5908e7c7cbe27bd5edb7b68be27c6cbf25195edb23b9eda78a90c57c5c23e08e90797c4c6c616c85967c3800a00f804e01286762cd896625c8b220b1839e2f3837a0f68af62988aa6285884e1ee5f0f16b81e17c2c3b20ef9b557c1cb4a371cdc625256d32fc8be25b45f032fc9eff4f2823a4b05efb2cf8b424665ef724c85357bcc1ea72f5edb091823e491924a2129e297b5deda7b55eef2389eeb24e85357b9c93a2d085357b8cb827b7dd0e25252d72cf8b424b55edb091823e4935ed7425823a4334ccf3338ddd767c63e72f5d077678dd132bdd0632b5ed31c8885a1e45ecf03885a207d8d1d7b2c59e2d69d71371cdc63535ec72428a061e05ec326c82c578bc8de78b5eaf29b8bc1774c45e29b8aed75ecc521f555d72ea86462ee55d31b987b9573ca921f955cb1ba9c6556fc64675e4a032808989562cbd27748bd5551ccfa1bd536f2848ba54a0ca123494d7f2a68a962624d0f2d0855a2e147b32248d0e1ec47ab24e87aa34388911ebcd7e1eb511b1568b8136ad2820768da93cac7221f94f2727585822e34dab44695ce36a95be572893223692823c98f2a2258d22344958a4db9e7e5748be257595467a0de062f35e7f) (ReplayFast.packedGroup 6 0x840c23e38b60ff12a8a0a0e0482f12686d51ecc82e1ec60fb12a86d583dc49e1b560f316c86d583bc6e23facb6a3fa60eb6f499de0f99b7d411c7fa7b18a5240ed046200882640e5047411880e40d60e71b786e2036890e1e160e3218a0dd419e0e22fe8bee41960e340a8be240c55cb1ff95c9837c6e257360db5b8988669582d66b95ec71b786e27b160d376586d61268a613e7cbea2ff898a2fca0d22628bea0048f9e4198b3207885b683686cd7fec5b62d681f67799cd2138853e0d19ff9836c676835c9121b88b5a3fac1f62344f9f77184de0e78f9e3b28b360768fc708e8e713e7ddc60048b522cc9e9a0788a6616d85061b589ce82e843a250894624f8ae636389ee2258f9e3fa8eba3f1823e1338e2663d849a3ce60d340a9032825a0cf2d486e224488d2832c1f6831c66652060c308e8ea182fc3ce2985a7f07d8665699da6682f9a7e13b9c3582fc4ea1399a95702c0126fecb320785a676999bfa13c9c0982ec29a123829582dd00e1ba901982cc8da2524d972168d95228c8a21c460af27f898982ac23a829c23e41c60a309190a1827c6561929585826c23e42160978108ea1824c23a4bc608f82090d1822c23e08e9099821c23a4b651af46b863a4666083091925181fc246492607b08f911581dc00a055603780d8be22fa967181cd6662f89661698d34208e926533cc06269842570958cf181bc9620e6606b09a839a25d801d819c24a488606326c82b91eac8f61ea605f0d7a05b0108289815cc1a31a60532588a616b0c3ae6b0604f26f82c1812df56197604708e8ec1810c23a397603f434861646b5fef7fb942580ec9be0ae603759ea0332fc967580bc07a0ad602b196973d809c6321959641808c9b27fe601f01b82bd806c06e0ad601701ba01326c82bd803e00e4d6864e537600f19686524ce600b1ce8871801c8ea5da600318c862618693d57ffdf560435ffb0af801a2625ff730b810d7fcc65618f93f57f4c05e7f45fef18e973d7fac9be0af42ab01782a976fddbe4275fe728b839127acac226689e97f8c06e0075fdf2008dc5697c0066975fd7081809d7f4c9a20a95fcb19b85397ecc2a627a9f4f34f8c81773ddbe48782464275dbf08e823e41b4caf32b8479745c9be74c45072448ba5140c50622c850173ac90a24480f1083c20e07f5c1700d86f633e8111701c02a72a5bb3020807a1fa5b6728f83ce0e65b632669b616b0c1026b05b632649fb26be5b4328e89be2be87de2a95afb00c9ca96b0ca2e0fa848232bccae0e45a630fc8482697dd160a95a270288cfe3075a0704083de0e447cf1c7880e1f3584708e82424bd4bdf2cf8bde2ed57d32338bce2f489be14b82c55f0d7c25ef880e5f4584320c881a20f97b55f0c80220997c1607c1b222055bf01a820e64947b323787b1562c8ea20389494adcbaa56f48a72068a6a2298bb622a88ae2529e921f248a73758dda3468d5e1f288a62524f4301187721c34f2328f83d22984eeb41f823e48b4d0b2cf9dbd0fbc9d615a82a26c243e30f8958a25d8bd60fb86d22bf8a621239dc61b394827d381da17243ef2f58a5e20a8a5e0f8958a004829a2978a523429dc60fb860663d4ee73648d590fbc3e25629dc63d086060f8958a5208f4a3428f222fc9b6e70385d670643e33428bd609b826209a83ee63d8eea2bf83e23c143ef1b49cea0e88bd22d99482123849e2868ee50f8c26a099826e0f89b626b083ee6d04eeb09b8d0a5208f463cf92b63c79dc63c586363c14ee7342981e09a82623b9843a3ba98270f68d253bac262099826e0bf82e66814ee7342826a09b82620998ee66099a266979a6268184067b78f613b9ddc63b98eea34998425208efe09b8d0a6ec9c1a1278bf23bd584318d8edd609d81e003826609b80160b698460c180e60869aed607c26a09b82666be9c067059b6617584063d847ab20987a952ed4be27494b95b8d6e20bf82e60c5981d5b8d6e20c282da61056e35b89825656da5a0f29955654d9526a4996e0f09bd9654d95a65483be642595b0f283c669558970b49ab561ccd2677398725865847625830a0b69845625dafa0b59895649c03e03c58f763d995a6d783ca649595b0ec83b665658f76899a5e0ee98f5641d9066a383b665a59070ee83b26415fc36e0993a0f29a357b7da621759a25381c8ee20c8e056d3c4b21b45a4f6ea83b26ad59f30b682e669256e72bd8a194afd2be5b94fd749a823a4d44fd36d39a4e0ec9bcd3edcf5e410883240d4f5f20f88264144e072fc9ee1358dede3c34d0b2f58a3a5209f4e3428bd22d99dc67f0958a3818d623c38f923a18a5618e86d23e88faa099848e3d58a1a3b882a27f24e0777194822f48d0a7d39fc256280163f58b667b78a567f48fd23ed8e063f28e8e1b4848e0518f5e2868ee604a864227599f17f4ddc634294822f49f4e7f0958a7b78a562d984ce7f58e961b48ff6099848e3d88a1a3ba82a21939fcb2759b2d7f0c1da1b386d2172820a1238f22))) (q (q (ReplayFast.packedGroup 6 0x7cfc9d67cf61bb1cc88d186dc2b60ae807e32361b300f870d86bc5da6dd61ab1ca85fd869c6761b461a3098826a0f6619f75aa139866c8be230853d865c9d654361932ad89d652e618f12386d546bc8be2308539461d1ae1928656461618b01980e5537cb422cf94dd861d88a14c61831b19c3985fc24642b61572009fcd851cd22202822d850c6766d35f931fe81d17d9c2b20e05ee76e39b560ef9a417adc72217f5e3719886d1770c8ee24d9eb5737c38a6e35cbf09190a95faddc648357cf1918dc55f1d22609190a55d4c64a313570b0499e4d5b2d66a42b968708e907d59ac23e091922d51fca927a0531b3f28fce0074e6b39a931a51f88ee24d976e7ad81da5e7547f4c681da39a941e4c6979e243879e08f91c203681d678a87fa200a15e1c89791514c78e73787894c6ce6a507823a4be511b2d091194c4de4278050571fb87f61c8888139ace6a415859a07d81da4c4945678a882620d943643590c94c4c59a0769dc607d893623b823e4c690d651497ea5d493125f1545323b89367ae88965d097ce59a8d222cf9d6a575531b4699216481864a2cf8baa79b8bb94c4c64a2cf8baa2098dc5415c79e41593ea23b93ca15693127f387fa20988362009436432945224380da1c881da075a15d4c4cb423558d462e050573818b7223b823e41583e24c4931a1b181da08882120868b3625989722d78bce2348aa61f881bd4c6c79e20b81da7d9531345e919246993071569dc1415c8ee4c1905615281da075822208693124c6971e7b997e94c6c8ee24d879e2cf931a7ba97167e497514c6cfa25a49686007863a2ea872a37187fa85750571e781da075931224390d603688ca07ca15e00787fa78a90554c4d3125f39eba5fa53134c49eba5c597527e496c94c4d70a5d09f925ad530745e91924699f92485526b20991d939ad30639a924a3af8ec223e893609190ca49a9dc65198b3e4f28586851945607788fe007872a02d93a25008baa57586463748dc635187fa2e289ce1e4526b39a924a4fa81ea50093ca7679f2a0f8860a72e9d5a72f4e6b39a823a4b388ee2d0a1424b7926a2e08da232f9f5e4b0526b152856a51f86d539ac23a77193064c992de24d88ee8508b3e1928baa2ee8dc637487fa2008d464c487224b08e6a160926a1299e3517ac5f60e285e939ace6e39a8b8a85589ce4c681de23f801e02d879151fc4a649a53074c1924a50d88fa24d88262528d56351947e72e93e951fd30649288fa24d9436209894a3539d6a77194662cf940257593a14c1e17e08e93064b092de4b3893623b88267d7947e252617f7719f2a08e8b3e4c192de24d88ee209a17b1929fa9850c23a08f90915bac62218596e9800e002850940985dca727dd617300281457dacb3a7da616f077801d85acb422cf9705859c6e22345bc38148a191acc24239e46a71cc88711a7c2423ae469307c80851a2c26e099853d1a0c6821a7868a1ac9bcd1a0c6826f086a670a46831a486826ef616318c861a4ec612b036a12a8426143185a141857c7161e15c236e99c221769c7d856c24e09090c5855c8e22e04b8f09380ab09090a9029cdce33485e5000c0a600080a92dfcb7e22a8b8d854cda275aa0b1770cb427709f5d853c1f6035a14b16882253a3ce8e3a4801d793c85e793614723e9ee9223c93a2236143183861a4fc613f090824e41a60ff0379f8d808c2668085f1f23b9f1d310c4ce3105e2b23b9e2982fc5b283f602728fa0bd7fcc6267fc5f13196a025681c3ae68157c361097c136bcb4a36b531f23b931d7c3df122eb9f0d82ccbe684f57d324ca0b15b9c9a65b9427f01f97d1083c06a0834253094827d352c3ce352613f2ea861a84e492b29a892a2ef613b2cf8bb92bcddaa20f8d5a3648af11f2c80e1c787c91f3c79a1f361371b889122d488d1229cbaa22960d31b7801225f988a3b6897625a882e834829a2a98e063a28ec23ac8e8229c9a6584cc0de21c612f391823a39f5ffb1fd8871387ceda1b781da25d897e261896a2cd86ce7fe8e1d84ac96a28896e228661273818e7d848c5b62d48505847c86683961172cf9fa9844c8661ee4e132a887f5381ce12381a06b0768e4d399c34e0a24e4f25f8b35381ce0684686de84587ba2198a5e384823a004829a25a8a16006a06a39c8e6e3958e4e391a1122fc85f67f69ab5381e1168468e1200489761b88a62126882e1b4854a078889e08e8e7239b8e6624d8e062ce8b42234851a3946117845a11b08e823e3796117004801a295a06a12c80120a6823a63c8e45844ce722748e61843c93638160db1128d6d5b8c86e839476f5b8a0da1db9a1a0be9859842c6de1b8890e1e35fc36419fc1384cb320048e121b585b607861072e488d1840c6761b34e13004a0ba1b78b3225d81e216da0d61b38e1212c8e1f83486767ef9e99384c23e25f988a2cc8976261896a3898e023848e0a2368932133889627b8d528418a5e2958e1e84088323e7a0b1841c012006a06a63d8df5) (ReplayFast.packedGroup 6 0x24d8b721c093125d8804e090a16a23ba2a220c95d27b8855a7a555d35bb96b1013c0da21b95d224385c208988ca857804e1e157634c4870223b824207d90d615297625e2977e2cf9ef55d8d31224d8702036890e07d90d615288ee09081d689197622cf9eee5e388025e6e17a5cc57635e99dfe5e656ef85e968d53cc2425a6977653c96ee07b9d9e5c954f3090976224d87024c4976a61f9dda53c587f09087027c7a25278a964f1fe95d153ec70209094fa03180ae0369002401801d53ec8ee1c0824253e97625a7964e61f9dda5bc8b4215681da7bd977d61fc24259397821c0969e53d8f26076977d3c9c8ee24c8f25593d87e1c08b7288182425a794f616088ee2da93122f49de2594977e182977a24c81327bd889622ca14553ec70209094fa5939dda4c4893623b82428a888322528d4e3548cbe27b9e961dd96a67d797317a5de2a5be5ddb7b3a14e5db89068ad9e2a5da564f53e8936090931253c82428a888ee24d88322528d4e3449e2a1c0890e09081d6891978e886965953cc8ee5a694f25dba2b688c54fb23b870209094fa593987e40190025a696ee1568b423709eea5da564f2da9ece2f39de2299964d53ec8ee1c082422dc94fa13d85c23598bce2998a92593890e21b90d623296e61e454fb23b87020908b724c49dee53ea2065bb54fb23b82422da8bce2f49de2299860a5939dfe53e9dd977fc80278a5ddb21b88ee7bb88b21dd9dfe348564f24d964e776976577bc9365be8b6a2f39de25968a665e39ddb04c88027dd9e92252531307687014bacbaa77b4d6722f9e95329c9d677647031c08d660908ca608e93024b6864a2978daa19b92a65229f59329c24208e93024bb8b3e24d883223b8ca5359c2428ac870289a82428a884ae08e93024bb8d6683f92e9359c9362cf824223b8826329e17a4b6470389aa28a09093122978daa08e8e5e39692ba4b688ee8ae92ea21980de7ee81c24a9843a04986420e29f8a4b28b6a1c092f632892f22068a725f484323298d65328c9321c887e634b8a6632884311c0c86623f80fa1c062bb090883e8af89d20908a5e36aa2ba21592f211292a58aece5a397870202c81c207492a6050843a78892f1112c44a788531309088ee08e92ee20c9fce3538cbe344a2ba4ba93128afde2a4bd53134ae92da7d792ca2da81de23f92ee3968e5e4a9a21a4c492f18aec24208e92ee20c88ee7f38d4e3448cbe4ae8e5a3979dc24bd92da7d792ca8ae92f2077a2158aee21a4a962b720f88325d8628b89a82428a2a2b308e8a524be62af29490218aac80e5e4628b090a2a208e92ba4bba2aa8a292e98aac8ee2099fce3538cbe3449de24b692f27d79ebe4b28a6688962a708e92e98a8ce6a5e0626b89a82428aa8a5e36aa2a22dc85ce08ea2a670e62ab09088ee08e92664ae92ee24d883288cc94a3558d4688c62a38a8926616092b98a8c58616494b589ac24289aa2a20908a5636a823a8a9d2ba17d92d98a8ce6a5aa97825cd85f62978da989ac23a2dc85ce49992ba1609c39228c04e22840870ab8085188c62289a629f3398c8177bcb3e77b619f368891e86753072389305898dd5a446620721ba24a233a206898629b7eea29729784b95bac6325ba62933b98aed8a3c2e27f4628b037987f21b987d8a1c5162f4450f07b864e1435e231c7813229c9e218a0ca667af620723188be283a20589fc8561fa627b190966589dc80204c9f7589cc9d2277950189bc23a4bb55d3035987d34bcd5e34b894a22487fa5746267160a26575fc71e75f470300787021ee5e9f24388661e448f723d9e9d7b0c7121ee43730e1837207c9ec189ac62a58f5f2f1ba9f2e7afc7fe7af62672778b7d1bfdf4a79540b71bf88fe88b80b61e1436f0db81d17b8c8ee7b85e232bb9e221f5626317090d5897c8f6896c9d284e6233160a231865c9d286554fb53e85825a862575aa858254062535a6858253c620327589d253c5f2f8809f2d5d0d4e22759741893cd2e3285f2f238893a2245ed30389ed1785cb6e7854f277cb8f25892c6662f45df71289f8d162c58a17c846277d62471c8885e857624388b878d88fdd1a262623b7468a1584ecb3e1928baa84e8dd23518b7988dcc0a30a62332758b7d88bc6e225660db196a0d988acc2630462272da8bcd888c3a66a6621f5a3864258a45632d085622e0621b201813285d62170079e420ab80b205087320215dff2029dfe08b62133518b7d314c80604c822e314a175883cb2e730620b12483d9881c0de1e462033468d2987fc35687ec1d21f781bd87dcc8e0b061f325a8a15739c372739838587bc1f61a2a1663629d5d384c96a1b8897638461eb807822514dc8e214d5d0707b9d05879c06605161e315085322d898897e3c0da7e361df12986d5863deda86347671da87660e1a1db0148715875cafa2f361d37468a19873e1ce293839d873dd260f661cb1df8a25871c0de0e061c352298f16ddda826dd83b270e5f3f2cf9f3e84e61bf25e8a61)) (q (ReplayFast.packedGroup 6 0x35797d28af94da07b8b4a5308f02152850a13394ed3c0c1da54989320758f023bf8eda54b9daa545a2c379e90d58afc1f616690d63b6951620f952d24ac65a52b47d72ef8baa53b422b75a8d1229a87d608a89298aed10208f935584fcb8e4ed823e45a54538a69452220609b84fa09a48d62b362f874a71c62a31c9878d8a6c90a220446f8a6846e11d965d8a6d15611c91455fbc74e476532b4ca8bfe2fb97ed890cbfa2f897ad3cfcf3e03681da7b68d1e8a69eda07ca0d27574f3f0758f3d7a1c9366884f3f036890e076849a7ee9e8689087263cf878d890c0da1269fba24381da7a1a29a77d8a1a890629b126a1a1815e0560945a2323b9a2189ac3860dd806e0b1568b2cf8b425a25d0f23b89d276a9d0e2de6193089806600f801d83ec0420a55ac76c09ac60ee99195adc20a83e54bb86494ba27796b53dfc1ee18e822d3afc05a009815e0284cf726382561bd8cf631d4eb7019814d303d55e303935d363c5b61b58d8e8948b128484d8f16d86d61b38d8e28e9e9a89a4d8f2ca8ebe2448d8e3df8f9d363cebe16d86d6076896e098826a8a69dc68489e9a2998aa63ad8d8e2988f0e3f088563f9c9467f04fc33a1823e37f4eb71b58d8e273843a3ad9b5634a8d922518ae53adc26a098826e3cd8fc23f984ce63d4d8f273896e005843a126848e0518a1e1c887ea1fe8ae636389ee6d58eb608f8e216d7c5f60e29b5d3afc4e23af8a3a8a862ab08981d679e62a37a6a2998a2c23e44b4ebf2448ebe3dfcb565528f3f25b896a75781f27cd4ebf16d86d68a69dc66d9a2a274480160038ebe3df8f3e126a2898a8c5b68348e2e08f8ec1732c262732a0b98a6c5b68a5c6ce89a86d58a2c23e38a531b15482a21339aed3dfd31a3df8ff23fb9d113dfcf7e7448f7a8a08fa13dfcf7e3e9cfa68a0c38a17d84ce6d7626b5508675894c5b61b586ce2c49de619d47d73449d6a1f544370a8843588cca927a6621f6fb9c4a0bd9ab1881c7e61fb873205161770bf9af985ac0620fc82a5691da4669e82e668255ab24d95a97a8c67a2f9804d570cb4215a850d171dea217147d71f587d222b9e59249c59a43546a324986a208b554f145954d558c74a1bd55530f48299553c3260ad554b16d8505550c5b607d9cd22d69de6138836a805853d54fcb525704c0f303949308e9271303cf0a85a953e07b8c0e0f895622f8953a76795413c2c24236a4c0f550935e85a867654ea16a54f8b4223b8f0a3c19f5e1569f8a3328cbe08f81263038da24428b822fc955a781947e12c8a525248bce554954e8a0954985addc655881f6166935e07695562f889325509752376823e357910a3b690d65569daa55261475c18bea5bf60ff07d8b5a16a8689800c0160515fa37e885c55bac80685d48df5baa001223c8de2235daf1ff9dad7bdc8e27bd48a72fa88a5797c8ba7975f774718bfe4845f5b7d68bee2ff92157d6d1ca2fa91c17ccc33a1315eef748989d7bac2960f65e972d58ba5788c0120785ccb00489892f0c9fa2e9492b2f088ae24a57b32e588d14cad7b22fa97a94c8d32a2fa93215bbd6ee732976d5bbc83e5bb5dff82b84920e15ddb21581c56d5c8da7cc4bdb2998bd9633c01a1b881461fa587f23b9f315e6c6425b655d30ee9b55573d5ce46c884a5db55cf210883e470531333d8d712f6c84e3ca47032da86622f6444b21895cd013d3121c0844a312804e0908a52035979a1ce80ae0319ea673298ce757444b4c4987e5748c4a1ce804e1c0824229781d67768daa7a98449776c7fa20f81c20499dd961fd87e1c095d2312873a8538906013824229781d636a9ea6732844b11289d278a979d112dcca78a979e5e3844a5965ccb20fa2a961fc702076824261f87fa7329e2a53f5ccb013987e21587fa0908c4a574a27278a979e5969cca5e35def58a96a2732c45678858cf78a901961fd5d2013a29607457636339aae0b59b35112c8121124ca32748af1312c8ee61f804e5d888661c0890e03695d24c482427ee8a5e10e81c236a812673289327768c4a78a881a22589ee369911a5b696425bd86420e28ca1312c8865a0a21e07b8b42312822d776d6fe5aa9f8a5cd5ccb5a996fa7e2973161fc7025d8804e57480da7b3a2995e6d0163e58eee3c9901d5d8c242574976e4c4976a1c0804e0759e2a7a996ef2069765574ca520134d6f1158d6d53ec72e234404f09088ee4c495d253e804e5bc977e2d0855a7bd404f53e95d24c4804e090882624d9dc25be855a2d09ee153ed312013824253e55d34c4804e1c0824253e95d2403900a5df96ee5e2976253d81d678a880e88597795d8c5827c756ef78a883e20397827789779574c8ee24d804e20982424c49dc257497a62cf9799574c8ee24d804e209894a3538d124c482421c094fa770901640684f677b979e57494fe075965a886a2165e355d323b8936209894a3558d4689954fb5a79eba5a954f3732822d013d4fa09094f24c49762013978a5a796f25df855a7c7404f) (ReplayFast.packedGroup 6 0x6bc62978b88e423918dc28aa62078a5859a771a2068aa823a8b4cbe24e262978818bfa36a6207881a29636a62071669f25700c60e700473f8b4a206520873e36aa2d72fea2958b4c73e36aa24216e824a8b5473f88185b20f8873e58862ab4a68be24a755a75688be256962078b4a20616b85967b6a2aa8ba86758bbcbe23d362eb84b8dc28b9ce4208e8e79588e2e65888bea58662e72fc8be258762ab8aaa2e34a68bf24a562ab8aaa2df2fca2db08e9381881cdaa8b486661688bfa88192998b4c5b216ea2d28b5ce463908daa2ff8bee4a59d824a762d316c824a36a5d8f2cc9d8d8b3c24a4a762cb4a7a2bb08e93898aac23a4e162970909385890cbee2fe9621572c73a1c195c9881c2364e15f7f016874a0289f7e253615b28e8afe2985fb38818151085d65e2fe8bee59c9e9a59d406b01a821603940630b6899e0189fb1843c33a769583b2679839173c36208685cd399c0423995f6b00987a25585f4f46c8bee4785f071e891cd4c4d3122535e63090944d796c90a7985dfb2428b5a169936d4fad3ea2235daf2879de575ec82a7775cff2d49e9a2ca8ba628ea0ad5c6c9125c65b3312980d606f571f2ea9f055c6c5ba08957135628a763538d1275a9e5a1f256ff7a39f6a34e53eb3488d127af52cf28499c93f2d3ea73f8fca4b3823a4fa559f2428ba5464c90a7804fcb3f2919208f93e93f2cfca4fa4fcf79e82253f2cfca3f39da256785b6244a2a9567c23a4b3824208f919207581da56796fe5c6971239a8be25c78b362c89f622f3849a86397172ab9ee9567cfca3f3801e0769da25c59b327a99ec21fe959e22f89125c69e2a2f88a4a5c78b36743cbce2598aa5567cfca3f39da24faa2aa567971a16d9cff09096fd567cfca3f39da2007a2aa15281da6cc9ec21fe97167c79e2a5c78bfa2978a4a5bf959e0a6839a0f886c663c5b3307c8866243a22e8af9fba1e488d27cd83662e58a19672c90a1e459bf1f78aa9666d0fe2fa9105558c98e558580f0b282d20c1830266699be805980d4d5c1860434cbb2688a2e1039355208cc7263288222558cb9232c8ba2329f360da876228758e30d98a1d630db866c7840a679427309c9a160bc976109cc2720c2976160ec2a67d389e5604dc8a6e3840e6c957ff15e8b3e2f985355fac0e2347564384d903158fc9d677e53932f883e24e2520f73f8391482d77227697a9188c62248293d61849391482c60e187939533eccfa047520705b81625ff4d8707c8d85188c61618851fb604818663851eb591939a18e964113fc5de10184fe58f51d72878a1a2d698c146fdc3a6a682d26c94b072c19e99468c3020ba9a0d463c9a628e8f9d45ddb1a0b49a8d454c35231150fb1f88151431cb027a6508f086803e0d881ae86244d786d85221354a7f0fd8a7d2edcd1275a8dbe22b8bb5389cbea2cf9d0d388c27660e450f154850d2e0c71e75e45eb17a99ca8ae45eb2e0920a17aa15a46f8be25fa45eb4318b82468823a4238e22483864a17a4e238569dc646f4b83431a2ba4639176468863a43e920a7d79f8a2d0855a23b8cbe3688b823898e222fc8be2481920e51f91fa04c915143ee15a46f8d8e17ac5ea45440a713380a677a45eb672920a46890c617aa15a46f88ee3898e227b6859a43e917646395c27e281ee32f81327678da247e920e329947e48145eb85691be47591ea672920a3898e221b585ea4839dc64638b4244a9206843855a45d512b7818afe2f345eb85691be47591ea24d91a243199ca48288ee2ea8b3e5d48dc637388323349206127912a17a9175672e15a46f85b6672a295377e1b66cc45e33738dd23778cd23318cee178a24214046a31c781321a89dad890c3de1b0619f02082bd672d9ca771918d672c4f643191a23898e222d48bce2ca917635f915213784ce47e815204c8d8e672605773485aa07d8b527a69de62ca84e2269898a14f834674054778af9d5d475e242815920e4688baa29492068ae8bea297912a45d91d213890c617d864a8b1920a23ba13a51da19e275918e4759ece43e62c77039a9a13a85b670e62bf07c80be347619f23b8b3e2fa89d2743a19e2de62bb423823a4314ceb33a9de9815e056890e15a46f4bf72fd9be1815d1528159dc643191a24638a5e44a882a0e2a2424829176310c5f6310624346391a22ca84de8a09175815ce223899b5f2929dba2f352eb19192e95b5c9b274c55270e88a610b0c8c214882c14cad32a2fca2410b0c4da0b0807e23455175b58bfa5ac54ef2c48a1933cc9a20b38cf1536c3d2817547b00ba05602853570a980060e4492b243a22e00780be1e140b721981de02da16d1f5c7d649b823a4d547d74d5a2ba090950607681d61f5953677194da53b94c252b84ce2cd8b222c98bce2ab9b5e349849a7ba47d724a87d62fa952e3b68a56152859a34994c253694ee3c0cb4a07b85f62ea84ce51e47d724a8f021f595163b6952e29b94ad545c59a5369dea53b4f0324a81da5498dd23768cc6)))) (q (q (q (ReplayFast.packedGroup 6 0x5628d4e75b9eba4035d6f8ab8ea208a9047590a0ca40c50133aca1ea0908b328818eba40490468339d6e5f450132cc8eba8818912004897e1b8801a20697d23539d6a4048ed23fa84de3a38e8a17b9d89404c61a40460cf19e8012006a0ce3b49dea8358e8d881c91219e86e22fb8ed22d48fea89250473ac87fa203881e41190428398e2d87ac24a0908e3d850cb324165ec721b9ec5404cbaa29a8bbd3ace14240482423ac61c70d7a0f9850ce063ac612f16d8e1d40ec7fa839903982ac41659259d31859759664cbf254c581b67499920c0981980cc3560a560171339fb7154850979cc3d64545e3f61e94a305e98154aad2aa496809252852ab02380964aa5dcb69a84f26ff5d8f2f8a03175ddeda1b55c1f60b82e26835bf72368dc56ebc2a26bf9ad21769b252edca6a2ed5af718f8b4a6bd9de96d6c2d26f25af733381eb07a84ce75d56232d0855a7bd527779c8aa53d4d3824e189d24dc4b8328e8aa51cfc26609883751aec6ba6ef46b32e0873e1ac8d8e3d44ccb2d688d11cfc6b28908daa588873e3328eda49d4ccb6bd8be23325af71ac823e4e25af32919d116bbc53e671c346805561b07d9607138853d57fc1f687a555b07c822527dcb5627d8ba5555d5566f19b060b39a75555d55669482de68555570b482f66b84b832e08daa1ac8bee8b34cc361c8cc1524c0fe4d5527744d8be244c4b832e086b21cf938a4888bea4e08eda8284f4b2598b6e62285393cec23a4a44b831ac8b8208e929e2fa92952e0c73e3b6a0a91acc6b22e08f3a36a873e3b68f4782aa0a24884b833ce86b236a9dc61cf8b823c58f1a6bc4b831ac8daa2e08f3a3638c0e363888a3938f4a1cf8f4649d8eda4a0c23e4434f471cf8f466bc52771cf92763b6a07949dc73e7e2823e04c8eda4498df251f4f4b2228e4e1cf8e7a6bc4f3b1ac8daa49d8d8e1cf8b821ac8daa3ce8bf249d9282771888a3d18f4a1b5823e2cd913225989722d781d61298bce768801e80e8aa67ac87321a452832fc8d8e4e152773ce8bf21ac8daa771873e49d93864d793624d9936a4889e9a133855620a894609186061b59bf642881b66bb99c549dc6b236a928249d94914a0ddc634352771ac8f3a36a8bf2771873e1b5823a08f929a49f90727a684a61819276349a03a4c64f3b1ac8f3a5868daa56d93825569dc63f2873e55e86065229f8a15684ce08f9aee44b4f3b36a8d8e4e08f3708e92951accbfe1ac82424e046b38b58f361ac9d813cdc24239f4b831cf8b824a096123ce8f362fe8bf236a9af258352834a09556076a2de8a555574e1823a07692994a0d2821cf8eda5558dc239e823e37c5557076a12d4a0cdaa2fe8f4a2ff961a3d18dc12e0de9a29994821828b521cf9d8e2ca8b32772960e3ce8f362ff8d7e36a955657f9dc6206959a181937e56c81ee3148b8208f95f257885ea24288662e996064a05aef6d683e61029bae6bb84a66ed556300b95616bcd12a1b55aeb129a1c56b5c01a07fa165667db0a0bf9ad9660d1a2613587327b9b55581c4ce1549bf557edade670840a6d255935649275569c2a26bc4b870a8a2a9256c2a26af9ade1769ad51cfc95a2e1873e16a85b6831473f2568b9e1cf8b8625694827a695a25698d2631195df1db8b3278355a77a694821b18afe12e55a3145a039564c23a4d8555f00381e14e4c51a2344b872e18f5336a8bee09093893cbc21a0e5878d343c23a49e4b87256859e16d8b86343929e41c8bea8509295343e2ba2e1895a1678bea08ea2da85090a12e1c24625685b608f9221256cb862569132332c23e4e1495b256a206588a1423434b872f8895a881962234386768b4823e6d39135256cd0e8498d0e2e189ce881873e3498f522fc83e26ed86c64e4895a61ca2de08fa2e244b80da311876d256d3928818c0e2e18f521cf8d26277895a5638f2e56b95c23328c563df813251f95dd256d39234383e21b1a206303873e6ed8b862738d267ed895a00582623c58f3205582a204c999e0bf99814e4cd0e1cf8d268818e7a256c95a0f84f53881873e3d495a23499bb655782a229495fa3d18dc251f8b3678f9e065818b2687588026bd4f5388195a23438b861cf8d265868ad62ae83e26ed955e1b195ba0a89aea6b7882a6af85da1389ad5343e2061cf85c12e1e2061cf85c22e18d0e3d48be23d24d0f2e1873e349a206343a2ea25686d256985ca0888c0e4e482a21938b1286d9b2d256c6c61728c460758222076821a084895a1db9e720ae495b2cd89662c88a2225688d12e1cd0e881873e2948b863c68f165648dc251f8c462cd956678195962c98bce87588025b99c766ab84ee7074b878818c0e1cf9bb63438d26152a1268bc8e7a3d188ee2d095c232f8b858bccd260a89e062f3a1d65b989466cd62ef08f91316edc2ba80e8b662f34d0f588873e0f8a1d28818c0e1b18d266ed8bf223b8fca4e0957a5709d5a3435bb7568961a78f84561819bb54e4d3924e162eb8bb8f458aac4ce6bcc636) (ReplayFast.packedGroup 6 0x58dc51680b4c9b28b961a2b0899a3268ce629e535730b935558bdff6325561b0fa9fe5045c3ea28b83923258c2e04555ff08681e156ac99e85a5557011871551ccb0e287536f0fda28d33dc74a33d51eb2bf8b8105cc05a05c80a1431c2424d8503b309811140cde625e2502b210884a5ef501320c884a4734feb199a22619b4fb728b840e7f49d0a0e44f77009818e0284f730cd8d19301cb623014f6b16984dd3d6cd7e7a64e833d68f6a0908e813d6ce063a04f272c29f790b0c8ce0b04f0318891e933dc02e33d4ee718e8f013aecbf23c94e030f0a17502dce0202d4e13384812d3acc04280c4e77837812d388e0e204b4e1f81b9d3134bc8da34b4ca32fc8ca11d9c7661c1493b24e9e2d37ac8e24464de7633812d2c1d17a08f93c9203cb5284885b624483e21988de637a963a28289f675c90c67a68b062a482ba525962e58c880e5559ae26f1a1c60ba802137acb522f38d8e2998de63d58f5a84889ce2ca8b3235f963658c881a2bbcaee3b997d1379c43a16d86d536fc34680746972d589b214143ff1a583fd346c06e7fa4d0309d982a69e82f26824c4b3128d0269482e66ab4d030b682ce6fa4c4b6cd9ae20bf9a150b7c2de31294720c4830e6164c4b0b7984a6b683166c242df0b78c4a0b882e66284c4b0b798760bc9bc90b7c2de0bb82ea6214bdf3128bde69182de0bb9a55312cc4a66782f60c19ae5312da0a68083126864bdf0b382da6d648af1c7952d04bc12e2f78fde09088ad2f7ce0622b4b8b1b786e21e081b21e34af33dc8ea1246c5ae7a248af04b8e9922ac80224d88aa22b894a7a48dbd079cd4e5f4414b242878d04bc1e604b814a3b2446b2cf8469205cbaa15bc63e371446b23b8baa2f897cd052ce0611a412f11a8e0604b81e681a412f15b846a3ac897600688162468dea0528a522958eae0e78e8239f810a04b838a637491b12c897625f896a0069dc6295a0d22bc84de0b1839e3a08e7e0e2891a39da282082491b0a8843e6af481738f88fa15b846a3ac8ed22ea8b3e1f38a526d38eae18289362f89fdd1f3ce3e0918de91d4db826d483be68d456f11a81e63ac801225a801a3b088ee2fc856e2868e76275875238f87ce85582463ab8dea3808ea603c8a5e749809a3a28e2239f47cf16489d62fc88ee004801a3558d463298b8a3a38b3e7718ed11d4c81a2fc88ee00486e200681da3ae97d23558d5a3518d023648ca63a3859a3878dea58f881629a8ea61f38ed115bc75215b8e3d1d4ceb23b0881a2fc88ee11a81e600681da16b8eba38797d237a814a3558d46340891a3a9a1f221f89d21d4816e67d491b004801a7b38e8e4468e8915bceb23b0881a2fc88ee15b8ed22ea8a6a2f78dd63768d1a357a15625282463ab891a37a8e021f28ea515bc46a7718eb23b08bf211a801225d897e25a801a1378e8e15b8c4a08284ce2a98e8229c9c25312c97670e9bfe0e7a1ad1c7cbe2664446b1c7846a4044af3004801a3a347ab0928af111ac7aa1c78bfa11a873a3128de63dcc24a38f4de738088ee2fe81da036903a84289ce3a2857a3798f6f8848d55379dfce5f4904d2bcc24e37947cf2438fe91eac1e61f3871d11ac46a076a1ea1c7469f25d897e261896a3e78bfa417446b1c7902a2fe87aa11a871e40a869e410905a77090511a7c7aa11a8fb621c871e40a81e687c8eb21a78a723bc86de2749c9e3dc86ea3dd469f0798fb621ca1f21a789d27ef9ca51a7cfb640f90365f48d4e3448eb23dba21a3a9446b1c7869e1c78ef224c871e1ea902a2fe82423b089d22978af211a8e7d40ac1e61f347ab1c787aa3bcc2423a947ab3bc87aa1c781e61f3824a0908e3e77081da1a74ef33bc871d404c2420938de93bcca52386c2423ab47ab1c781e61ea87cf0908ec91eacbfa1c7cea21c7823e386471f079871e3ac902a1ea901240847ab40a896a1f39006288a0963bc89de1b7801225d8a524038a560768daa0e6828a406a0b66aa87aa0ed9b9d1f3cea284aa0411c7c1e640a8eb21b79032386a0c2397936e7d4900656a9066294900e1c78d2222395fd1c7ca5240386de7d490061c784ae3449e8e1f38a66889897625a801a3da839e0b18426100841a6af55ff07690194dbc1e640c8e1a4db902156ac04e3a8536f40a901325d897e261896a3a88f9e01347d304b87d1382c90a16c936d380c6de84441e770290120798e0a16d897e13d84de25d896a1b58d8e7328e021339dca8b14e03380823e3a250130799012386903308f8ea1382c1e683580120068e0a08f8e8d079d0123aca12e0794f9b60399ad341c5b62448b5a57f96191e9cd5e7f341e725d897e261896a2cc901a22188da24c87a6401a0e6036a11e5b887fa842900e4088a121e68f9e3bc88a65f4964240c8d4e35581e607d948232f8d125bf8fbe1828f9a22ba0151e9c80e2cc901a24c897625f898625a9d6e3e7a2ae403a0b61e695aa34187a556acb3240688863449ebe2999e9a40c8baa56a5d6f2038b324068932)) (q (ReplayFast.packedGroup 6 0x2318b622a254fb2fb975d44acb6e53e4e7744a8b1639d504f1b8904d673dc366dc841a6734f4b3d2a01d754e0fe244a0ee7604b0b04b88621d845472c29c7d14ecb5a240853a15185a61355d1f1fa812d15dd3ce15d924d742dbce1ad9c29736c90e7b4592328180da6485ccb04987ed729dc766a382da6c64d97281890a3655c9f07c80ae08957df2348c8e867530b5f78bd5204c8124c25c273629be16f2cbce2939db96d3d9c27669b496bbcd261ac95155f7ca9204b57d725997d55f6cd7e05457d725c8aa51f2ca721f257bb24380da8914d6f2758d6d5dfcd5e6ab46a319686a15d2d05621e570f17a823e4ff4bc72ea864a2f156bf2698ba557cc1f61669cd22d6954a1389aed510d48a6e34d077798a0a16d891227d8d054c2c13275f504f1fd812d3b6c5b63b6504b03d98a5029db4e5109b5a4c280a65c3974a5df97de413904a03c89265f597ba2fa88ea7689cd289697d9029db5a07b930a5d2977e5f7864a2ea80f25f596be2fa9d9e02997da17d85b620b95f16d6c23e17a530b08e93095dfd74a51082425df9dc65c3823a08f930a17a80f25f596be6d697da23b9f5e2fca2616d6c0f27a685b620b9db56d3d77e0909441695c00e005891224280e9609d8f2609567b0b69b01545d8be6a6830a72154cf6dc840a67347531f58bfa1d452675458bee2f896ad498d26615d854e498526753385564994ab32fe8bee59e47535418be254245cb5cf8be25ce43a71d485ca0ec83a503cc4b22ac80f23b6859a8694ab303c8eda16d8ab22f38b22618c1da2cd4ab308684b22be81d1172cab26a340f329580f1146e02e80681bd0dbd87a0ec986103cc51a12c91d263c836e03c8eda1728b3216c8ba27d281e234981fe00fa1f61db45cb6d6823a03c8eda7e88b2e1728a466d3851a12c91d263c836e3908e466955b5b03c8eda7e88b2e1728a466d3851a12c91d263c836e39e8e7e695de3a69583796c2db8a10099b1695da5626289c226f8bce19d5a5b00b9f7d695c01a25a82c5694dd62121595b6199b8a653d36e6b2529f60099724db991d362cd8a6e383c66514d8b0eb83aa65d436f2c380f212c8eda0db81d207280666498a06172436f3b684b22c3836d2acc7520ea9a510e9db820e99bd521bdee621ba2226f8486f7c283aa69647631b887e604b451f0d586d5146ca5629183990f0d96265383be64041cf073995a0ef83c664441cf65d9a9a0f09be103cc4b26c29b4e77186d6152851a147851616785966f29b5a2958d264a781de22788d285981ce36280f21d8a16e21b9e027858b1e25e8ab1073c1ce1db886e6955b5b12c86d62959b596f2c4b21b583a25229b5a63c5b9f0fc9ac96c2db0a0e89b9e52284b263c5bc7497823a4cd5b9f12c8c466e588627c082996e5e0760a65b0b2959b0a3b69b5b1658c456c2db4e12c8a563b6851a14785161658d266c29f421db529f6d6823a4a7929a7c792916d6d38a4e19f1e4df5b0b019803e64981567ad81e14b9df464b95ae724489f67445adb29b9b95203c80e4a85aaf2fa89156aac8ee2525a7b010829969ad5b2192937d336ca3a2bd8cd9695df362885a470cb8c4524ec79a24e579b24786c94ccc9b28079331567cb52567409302493454ccc1f67348d1e28950e708f9351437c71e1f5491f123849a69190e6427849e43f933224790de77381da17a9a565e684ce69e87d61818d8e7039bfe13c9d2669a5a7b2fc9305695c49a12381da17a88da24c90e6436849e43f8662666910679b92b5691c23e123849a1279dce4d4884a69181da4d35a47123849e4d4849a7739a466958a5e4d25a472fc9a45695c8da7f3987361c8d51437d0de08f9335691cd8e1f55a372599d515f3c8ee446579b08f90e14ccc6ce247c48e126891e1669dcd247c6c6152849a127848e5f393524cc909e5e6921e16d9cda54d884a0f8935a29b891d54dda3654b8bea0f895355f3c6c6126849e1239dce16d87d65f39a370f8871d5f3c23e123849a77385b61f586c643790e207b83e24419d9e439579b0809dcd53ce00e5f39499335ccd634c4d0b2178aa52f1c7e61fa8a6604994f22f1491f2cf88ee7b8891e3424f03826824668d46231888f025e6863619393f55e6d79a4f65a37826824a686c23a42d503b01987de06c814d304d03a3045a17264830a72a4fb704082d60ed8fb5555ca5e5555a0b1f781b60545a0324088d167dc9a628e8aa22f299921d588d2285890285c871166bc246489599f0d48a1d664c07605158df637965e2fe9671637cbf22ff9661633c90a1e156270cb9d154c7c8da4c748b722d96264eb58a371898a2703562718e864258958a31779b8d603d80e61345430ac8541621c6e204b8e223608a921fd55c375695c1249c1f624958770f698f21ac580f6039b1d616cc3e6c9584b102841a6c8582b61e82f26f6580f0c29a0d5f3d4b21959331189c61e18996755bfdd1e12056e330b819204855ab0b995a909ee04a09e56430c995a158fc2e688d95a9) (ReplayFast.packedGroup 6 0x62f813e6f882c20019c263c88ab6317870a1e2400765d80ee1ce813e6f898be06282c200d875a1be9c860c5898e24b8c2a043800604080a26e38c1e0f4882a34f89ea722492f0c58d7630589ea0288172722805e67b9b426c946fb65d80ee04f9be21ce98be0b0875a1fe818a00d97f22c38f226e381020438c2a3088c62632834e2548a3228d86f61be89365f4892e353475b1ce98be06280361b99c7e1e287a20488c2a3088c6263286f6254834e6e38f221c2ca0e0a3434f0409a060e49b260f989b20cb9d3267b42c365d9be206280366a681ce0be825251e8c6a0019ff504fd1e662f997600d80ee1ce9a9a265999e04e9c7e5ef999e04f9c86380935631a413f2c5999e8099b8e04f810e30a8a4270182ca0b583026c99c3a62089b20b08b961d6413f056815e21e99ee1f798063ed413b06387a270540ef65d834e6f8813a03b9c7273e870a0118f426a681ce0769c8600c8a8e31a8c2e1978d7267b9c7e06c9e6903bc13a0d39be265d813e288804203b921f0e8829903bc0422ad926a71f8b0e2be9c8672294423088c2e6328cb6064981e67b806648781b203b521f0b2832a4878481607c1061009b8e12083d25edc2ca0a25443266804200d865e67b806606c80ee0b2832a6c983f6064810e697848149ac0367988d7230a8c2231898ca49a9c8626387421bd526b2bd94da72291cf6e381025864a2304f8ab665d803604e834e6f89a9a07382f631a8c2e35c9c7e2c38afa7219c8a0bf8192232dac277842f76a682522a382ca0bd82ce7219c3a6c989b22e78a2104fd97600d813a0d39be22328f226e38d8a04091ce71f888221c815a06c87be04399ee3088c2e0f98c3632d813e0909d260b29d4d473c10200d819a35c91ce3089c86632835e5869c89232d97600d9be26a681ce2328c6a30b865e67b8d726079c7d35cc19a7988121232c2522a382ca0b39c867699b250d7c9a60d78a1d04edeb62329c7e62f834e6f8997604e8ab6317cb0e2be9c863179c8904ed9760d39be262f88ca71f802606288721ef8d723c89b8e36281020438c226328c365869c8a1f799ee01683e604e4d7365d98be0099be20629a9a07382fa2659caa31a8c2e0438102778492365d80266f8818a6a681ce0be89962488121232c8ca0d39f91232c34e6f8997662f88ca71f88822c38afa2ad9c867229eb6317c3160629ac26e38a3e1d2898e27a8d723178a8e6a683d20e648cb6f8997606288ca7ad4abf79b883249a48cb1d19f050d3d9762af88ca2c48b166679c8671fa1b271c91ce0568abe65d88ca2c59c7e7988b12721999e2bf80364738742263881e1bd97b633f9b660d38c326e39a9a0ed811d0d3c34e01080ee01c80661fd51cf1d091cd232cabe65d8c3a71f97c2798902a79b999e06b91e600f9a9a1c39c722659c161d09c860da852a23287f130ec1ba2204abf65d98be2af8b122c5999e7219c7e1d3818e30e84a212b91ce71c9cfa6a694426bb51cf1e8898e7054c3b62f8b1671f818e2c49c861d38afe7228ab647387a271c9cfa6a695165ef9b612afd8be65d8c3a7218abe71f888206d815a67b805a7ad91e662f874a62f99766a69d6e51e97bf0e894430ed94412afd9766678c3a72198be2af87a276b9e8e71c4abf1d3818e00997be0448abe30a9c8a2908c627da9c7273e9a9a76d83a2380599f04091db6d99b8d30ed8be009a0268439b8e6c9810201791da71f888221c81b605687be67b840a04e8c3a30994920e883b6814999e6a651db8099b8e62f818e7a2883220987a24769c7273e9a9a75b83b654484925795e8b62f818e8439b26017a0266e38102009811230a8c167a29eb736e9c717a3c1de1c35e8b62f874602891e675b5e6f47b883e4735e631e8a1b271c4fb77228fb66c95d6f62f9a9a54582d68439b25113c67a113846d15ddd6e15d5daf1e89dad1e5c7de1e5521f0fd9b25452d9ee0589975023c08e48e809648750db452809a436409304a92a9023c08e0245243490906949dca3a49d5e2f42e90ce27490c9785c3b665d585b0f783e60fa9859778dcf26e35dcb5209a7e199a13675f5daf1c19c71767c61a42c59d376b9d9e67497ad76bd41e519861a5005d9f18c864a5cd5d9b01392355e4d95e69b83b66dc56c71a59dad0dcc0d6129837224656575a786ea5a6563b5db86ea5e04ccf6a599720ed9b89143cb4a36b8cce143563301391c129ad63229b8a6a59556335e48a765974b6f2db963a29a96312dbca6e29d96c510dc45610d4a8b2168a8a7ad45432db8541616dc8a61699ed29eca2e01789a210382a68a78a791a9e1aa1a988d1762c62e1869395280ca4e7308a028a8445b11694a975fe0fe8154a7f2688a7d685c21a75f4f2706d8f25553c0f27784e0300a9a152a4c07a5534a8f2648e012a1ca8e2a18a9204b8989760de9a2a18a8e88c812e74455cb1e795c9178c6361784d2f24c8d2d3cbc2223cb5d7f087a1ed018c9920184273022827175bc57a1639229758e22e1e44a8b))) (q (q (ReplayFast.packedGroup 6 0x65d83b6016810e30a9c8630589a63dd873a04598e270e409f6a680061e787b671c9976265811a6e383b60169f5670140576a6808a041800226f91ea0159bb20af833a7218d4a6e39e160434057000810626f91ea2bf80066d0884e65d99ee843809d00bc08a26f832274582be0a499ee0159c728ac956200b8cfe30780a2056817615184bd045c05e0689fd5041c002001879e72281061be98be0459c860479b260bc997666780266d9981233d9fd271c8c761ed8c2671f818e044411f0459c8600081061be98be0f580061e783220a4997671ca2b2667898e705813a0569c7e2c584bd045c00279c81076a681067f69a9a0459489027dc86001879e62f9516057809e1d3a2b21ed9c7d041da9a001879e0479c86264811a6e381066c982da65d805a7d59af9041c10e62f9c8a28b811600080061e78336349830670e9976667805a30898ca041839267b84161d6a02d043c0061e78e020438c69047da9a7228002001879e0469b8e28b811e6049976667920e016411f0009c8a001879e60199ee0418c96043cc2e043411b6d98001045dc8a00080061e783a20f38a5a65d9b8e6678a2e0168c2a3088a426328392041981210599ee718980672189923809afa62f82ca0c181ae3009c39043d976016c0321a640036f8805a6f8810e71f81227218ada047811600080061e7997606681366e38172040811a3088c2e6328cb60e384820b282e60c49b2670e806e813964214498a1048c756047c1ce6a69be20479c860439c7e001879e0d3411f6a681ce6f8800600081160479b260b3810e71f879e04f9b8e65d8032066812230a8c2229098ca72a8952681413f2ab8115047c9a636f411700081160e89a7a07341170439c7e6f89c8a001879e0459b8e65d819a040811e586411704580020109551047c8ca32541170439c7e6f880061e79a9a11e9a9a0439c7e6f89c8a2b3811667b81820a98cf26c941170439c7e6f89c8a2b380061e781166c982ce0fd997600c819a5bf8121045c922000410f00082f6010921e0bd800200199761ed9c7200d9be21e781167228afa1639c86263813e6e38102047810e30a873a302892e6c995aa67b81b21f7887d04fc0020bd8116722858e721804200199761ed9c7200d9be20f4903a0a299ee0ca865e58f9b25045c2f600199761ed9c7200d9be21e7813e04081150bdc0060739a9a65d87b671c80366f8879e0bd9c862558a8d0bdc00607399761ed9c7200d80026f8879e1df82f6255d6e231a49230d196d5232cc2e04647578718001163c77e0d7447b721834f65d819a00c8d9e2a342a7671800103bc21a649409f00980fe3048ebd000dbe2000805b0e8948a36240031d598be6f880061e7805a71f81a665d80260488c2a3088c2e35d8c166328cb602782a672183161d38ada253848a3dd80ee000858e01799ee70e9b260c99d150a9c0061d59be262f805a65d80261e79c7e069812230a8c0a30898ca027847a6e3834e25588ca6c9805e0b883de0a948cb2bd89a628e96260cb852a1e5dce22a9447b00187566f898be0169976009879e71f81a60488c22632809e04dc3d220a409f65d9be27229d4a473405b001879e1ed9c7265d802e062812230a8c2230b8c0a3188c166328cb65589c860279b2601782e24db9c8a0169b8e0d383de25582a5027d9761ed9c721e789b20cb94721ce86f6254834e0a39b8d016cc3606280262c089a61e599ee01680fe2329b260b883f2027847a08d8135232c9a6787832e7388a1d1d5d8be6f880061e79a9a00a82fa65d81ce248818a71c81221b787b630a8c2271f8a426328a8e7019c862548a5e2329c8a28e8af6269882a6e3810268183926c9985a0998cda3019d1209f875628548cb0628ace232484700a9ffe380435f2c0835d1d6c516718452714988d11c2cb1a1df8c3914bcabe0b0c83640a425b4dba29e29f41730f983de67b9b260ca9d1504fdd4a6e34007001839671c40ef009949288a8171001c00604f804248780ee001873a04f870a65d9be20b0877e721898e1fe86da1d69b8e0968102043893628399ee06c852e7228ac20fa8a2e266961a3268c9235d884627a89e22d183127b84a0f04080361978c2a3088c0a63295aa5869b26722892f0ca8d191d6c0420988f220f4885a0a2812e030801d0b0dbe265d9c7e0b083a2709a05e3c8882a2c742c31e8819a00d82c204889522638c2272198ca536834e6e3470b04f80061bec3d6399413f001997600d80ee1ce9a9a265813e6f881ce0b09c7e1df9c862a382fe31a8c6e30b8d3e19789ea67b9c8a06c852f2be9f790b0c03606687a2551812104fd9766a6813e0ed91d904fd97603b80066679a9a26580361ce810e1e89c7e1df877a7219b666e3813e72282c267b914a58b81050b0c0660b082ca0c182da70e9b2674c82b61488c8d0b0ca2e0948c5a31c98ca32e83926c984160cd9d3280b9c6214b8c8d04fcf263dc99ee6c982da2088c5a094410f00d8cfa1bd40071b980ee1ce9976) (ReplayFast.packedGroup 3 0x182ca0bc828a6c9800a7fa4007000810600a83d64549c861be98be001879e65d999e009802e6c9805e01587b671f818e1d3811288a80a1015c0061e7800200a83d61be98be4549c8665d999e71ca2b22638186705402b0418002001879e6a6802a0b2805662f8f726c982da721852a1ce877271c811a00e89961bd9b8e33f8c3265d83b601640576a68a3a2bf808a0b5951675b9b2626998061e5402b6a6810600080061e7802a62f811a6e3997600c83b60168c2a2909caa094899271c9c860da877214a402b6a681060008afe001879e00a80566c9805e0279c7e0469b8e)) (ReplayFast.packedGroup 0 0x3000810600a86fa0f598be4549c86))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,65596),(8,14315832778760),(19,13213634720287),(24,2021311946117892623),(26,6520674013221508),(33,3573301278731210887),(35,7048439698825737),(36,3608801125932998153),(41,28507678796),(42,19344418832),(45,14664815953041),(59,13768769737350),(60,63275665),(61,13766483845257),(62,16934035070599),(75,105667),(77,62740133),(82,8776878598490248),(121,55331301968),(122,5588619562386745881),(130,25952604724),(131,47787657),(133,8460630340460590),(138,7444458926604590623),(148,20075359784997),(149,20217631100425),(150,2021525393110224393),(156,4186670233060135433),(158,480499602309533932036),(159,66932375),(160,10280715587439108),(162,23129574020),(163,44912805),(164,26486067365),(165,44124804),(166,45173380),(170,10351222039006729),(173,24471752326),(174,30917873831),(175,30914203270),(176,16520107303441),(177,30917873286),(183,8175442374234153),(215,8425104671328905),(219,3176524833227033096),(220,1995731625327096574609),(229,104645),(230,61429931),(231,119979),(233,7330466882428973),(240,6697147352766988),(248,66945726),(251,2143142810812057148969),(255,2806232904897579472936),(269,2787497856710645404174),(274,17555867405457),(275,16512018833961),(278,4329374322105012241),(282,4476742680999471),(283,8457462781074473),(309,14869225361575),(310,26757124263),(311,63532211),(312,179),(319,12515413874215),(320,10911423485731878),(321,17144228180121),(323,1182883428948858655263),(326,12530611211921),(327,13286525717129),(329,7613455705919126),(330,32139219112),(331,16520107335761),(332,13081444705446),(333,4511930545908280),(334,4493092719804900502),(336,8140671397221014),(344,13238136261870135),(347,605636479970703231186487),(349,17062848393758),(354,3534861594908718553641),(369,17067308298292),(370,8953898744447034),(371,17068248621705),(376,1809848127610818949571631),(378,28491950096),(383,16933632445590),(385,93363),(392,50424895),(393,8953338234437175),(407,9432784883685892),(415,14319200804929),(416,25549692993),(418,16929735394966),(419,8458432946446417),(420,6977933679333511),(421,17142202322585),(423,17074693669441),(424,600830489276729245056534),(425,2273280591198275316871),(428,45154860),(430,6486036423407664),(446,46484105),(447,14595412533385),(448,34288009911),(449,28507738309),(450,16039743152777),(451,27432946308),(452,28506688132),(453,28507736708),(455,8953345767436840),(463,15967660888739),(468,8953898754703912),(472,62496963),(473,3826420063039217833),(475,8174891275718697),(477,45657139789),(482,15970888681608),(489,29497858498637),(490,26212376641),(491,11793097599259660),(492,5851509432844),(498,11759356201177647),(499,26212376606),(500,6020684891277516305),(501,33330098216),(514,211743),(515,8989151950035992),(516,11759356200902175),(517,1182883607418046019127),(520,13689750181400079),(522,62740651),(523,25952344721),(529,1893062500639052809),(538,3898442266683994793),(539,12117487976493),(547,45656349257),(548,23376993233476),(549,45658189909),(550,8458288513458712),(552,102597),(553,4476192924931131),(554,8812093808205),(555,4584399460943323176),(557,24444171828),(567,34139046463),(573,13238136257932841),(581,24206465347661),(582,7613109953178769),(583,25950509608),(585,13838566896273),(586,3754080443860333188),(590,5851913689673),(595,12674635349135400),(598,842207615721697510972969),(599,7011619336587609122),(635,213845),(636,8808464165456),(637,17143556845752),(640,1144808565018006951117960),(666,8458431316680256),(670,2273762495512464905),(673,17556010557090),(674,1140215542303947338106006),(676,13150294198927),(682,34154340046),(683,122539),(684,17488066937390),(699,2309826416383139888),(700,26222866462),(705,32250060852),(706,32408962705),(723,17144362927266),(731,16520356617780),(735,25855734894648),(736,32275025102),(737,1755653094604706962985),(738,8177644760539791),(739,37782068),(749,3811562971044455161421),(752,8777844702417592),(753,1922197339406156447254),(758,27836912239),(759,8175442374248489),(765,6200779727992880),(770,203559),(771,33331108908),(774,207625),(779,207629),(782,8458639104893577),(783,32125832847),(784,2181821884297139231),(785,45174949),(786,4186670920545378345),(787,13449243308358715),(788,2038411896700026390),(789,219935),(796,199463),(798,51728549),(801,217897),(802,1921456566119264700936),(807,217903),(808,8330247442992),(809,6777925769438981673),(811,501162027321578617839626),(814,5378642594998538279),(815,211767),(816,159317),(817,215863),(818,17140192734870),(819,8385584908761133),(820,213819),(821,174907),(822,66707177),(823,204605),(824,16934034284687),(825,208751),(826,22076165223991),(827,222017),(832,1097289120650281943849513),(833,17143546867353),(834,4331880818487431825),(835,6415395885439007),(836,211791),(839,13837351070856),(841,23129511976),(843,57633210453),(845,33317483537),(846,14820741380344854),(848,15102216357055510),(849,215929),(850,46487207),(855,220001),(856,12530072970796),(857,33200091784),(858,8177370823725191),(859,2292093695781527081),(863,8988677128422562),(864,51191951),(865,16934022484615),(866,22850593325),(867,33470886529),(868,217969),(869,17143550546628),(874,25814925356),(875,13449243306257967),(878,53579973),(880,17555868976290),(881,1182883749942779748414),(882,51730597),(887,3897807638271917094),(889,54625936),(890,13238136261078581),(897,51216927),(898,17144220058281),(900,34154317454),(902,27431573569),(903,11842745355919),(904,34288797329),(905,8743643560009),(915,65120451),(921,23801711241),(922,8453061664086592),(925,34288788130),(928,99886),(931,12524964572190),(940,48581257),(941,27686674057),(942,8330245597737),(943,9293627406424585),(949,193365),(950,17143546851985),(953,2289908344344042015),(954,12527383637016),(956,26894700609),(960,50409616),(962,25814915103),(968,32265819813),(969,16452060013199),(970,31998451401),(971,8176820127625881),(973,8456089481795615),(974,7470927055968287),(975,8739562842305169),(977,23125368876),(978,3429222239522598025),(980,4476028846661195806),(982,8989158567412898),(983,16520105992777),(986,17143678985897),(987,24275186929720),(988,32124522121),(991,19661703626254),(995,32125832838),(998,3320640432813394446),(999,8530729315664497),(1001,1135169725987883990146605),(1008,42803252),(1009,17068642594847),(1010,32260022326),(1011,3897948512400511108),(1012,3428939870628241453),(1013,16515262898216),(1017,14316511232557),(1018,62488767),(1028,7191375158485576),(1036,17482177903692),(1041,8774334758059072),(1042,1847994978135932170248),(1043,62490254),(1045,8460632373403790),(1049,17488084304001),(1059,24876752521),(1073,23102515244),(1077,13837351070865),(1078,3608800578192547849),(1079,8953905197154856),(1081,16515252375569),(1086,32130277519),(1094,13238136261865013),(1098,15903244512918),(1108,31319218341),(1117,3752846776486359593),(1121,8949356799213072),(1123,8531073315701361),(1124,17144221635222),(1128,5851883828957705),(1131,14937676148402),(1135,6485353942775849),(1140,88229),(1141,4331669433075191958),(1145,90789),(1146,32138435761),(1150,6202225919533582),(1153,12112894108175),(1154,2291726770866951061545),(1159,43321389),(1168,7258445345992719),(1173,32132898959),(1176,3465179634828864040),(1177,17488083485236),(1181,17074705246414),(1184,11839091005471),(1191,5304618468047348236),(1194,7048439703020041),(1197,13449243306260015),(1199,8742241413919798),(1203,8775229331034760),(1205,8949357888204312),(1209,34131213370),(1210,1182883713795790499887),(1217,2310106167325256223),(1218,34288797374),(1219,1626381700530844226084),(1220,11443182326026280),(1222,1700312862383578308137),(1223,33341648985),(1224,4584399458795843608),(1226,17488096100481),(1227,196399),(1228,4331666269962063513),(1243,20218437193225),(1252,8670225566102199),(1274,7570571696713),(1300,2300951269983241969800),(1307,16593392079502),(1308,16042563047592),(1309,13838701380761),(1311,17555867403426),(1312,66974398),(1313,3470297994299720101929),(1314,88235),(1315,2959155240359973412),(1320,5005534751367688),(1326,8458015777018420),(1331,3320640435233250855),(1335,8949360035687976),(1339,17073763345064),(1340,17479218789928),(1342,8953890286371386),(1353,32273700909),(1357,4476028368057336360),(1359,17556950045337),(1360,17137101791897),(1362,17144228184729),(1363,34288803473),(1364,44911236),(1365,28505889417),(1366,14868143214727),(1367,55658136),(1368,22279223282185),(1371,13354303828617),(1378,24206459838025),(1380,23125321772),(1383,17556947702456),(1384,16449639108775),(1385,1755653094604706176553),(1391,26887663241),(1392,13272830728491551),(1393,17142210727062),(1394,3826376685183603260),(1395,8458019004260928),(1396,3176524285216840205),(1397,13449243307570735),(1399,4493760120136740905),(1404,33470901913),(1406,3176526907431739439),(1407,28502725252),(1409,16929735396502),(1416,8812355677749),(1420,2217072565288699969040),(1421,13150294462095),(1422,2217291276224692521536),(1427,16584116871761),(1429,3681987375918252084),(1434,24467500049),(1438,3320497155124253221),(1441,6414020422155792),(1442,17479206497844),(1453,32397152820),(1455,8777845780099256),(1457,2300950142362522308249),(1458,24467546166),(1460,17488096068148),(1465,33348768424),(1466,11759356201950734),(1467,8458432407446080),(1474,27835834895),(1475,28491950138),(1476,2310319545736008239),(1477,16447622697092),(1478,17133872688264),(1479,1182882692348415342135),(1488,4330504077833441338),(1490,8460632641839246),(1492,13449243308357151),(1496,2143575159334322085929),(1503,29497730838605),(1508,6485628802854957),(1510,13288408701480),(1516,8776949331227286),(1517,23128770601),(1518,3826349694823768708),(1520,16520376848465),(1521,20438866974),(1522,2291726766537624035849),(1523,25855734869557),(1524,47278238288),(1525,32677945038),(1526,4602202687999123599),(1527,16934026432150),(1530,13837355266710),(1531,2217217242807318880265),(1535,4476742682313269),(1537,31319215759),(1539,4185192348230111782),(1542,1921781813005000921614),(1545,12117489043496),(1546,4185542257601958439),(1549,14311925762056),(1550,1108825958292836601350),(1552,14183645110865),(1553,14594338760735),(1554,8385296055686671),(1560,65135769),(1562,4294123993434185224),(1564,180821),(1565,23666968705),(1567,89190997),(1568,33347166887),(1569,66970307),(1570,124083),(1572,14311925769224),(1573,4185119501289017895),(1576,6697285614336059),(1584,4185333223974271023),(1586,199467),(1587,8775229331048584),(1588,17487022118055),(1589,43851919),(1591,17074692882990),(1596,23666968621),(1597,12254926890029),(1601,14315683863083),(1608,8777497073234577),(1609,13766483841670),(1619,2714739674823610618889),(1620,15966583967789),(1622,2715964798449518404138),(1632,2996169743513440806),(1636,39657615),(1638,4584113034943025168),(1643,20413168657),(1647,17487022105231),(1649,61165193),(1650,8776879538801800),(1651,4293912471106777135),(1652,17487009734719),(1660,6203733590430247),(1661,2217922941680556515471),(1664,17144223206550),(1666,32132915855),(1669,33065611913),(1670,13213483676176),(1672,2310108441117499448),(1673,5857215541300956164),(1677,34155127023),(1681,31317905061),(1683,4185333084656269869),(1684,6507142916232204304),(1685,17140317757577),(1686,1108825956161721212425),(1688,13216727990312),(1689,8386548874665013),(1690,7470923700534828),(1694,45173385),(1695,25819951767),(1706,24206467446864),(1707,24206331129933),(1712,2021521471400058893),(1713,6485629070236198),(1717,16934033517720),(1718,2198591270574049746474),(1721,4494080768978535577),(1722,4186425800589134993),(1724,17143556572322),(1725,4512334934207001),(1726,10280714513697293),(1730,4293417954743442986),(1740,13285581988494),(1744,32132910735),(1747,4293630996130062383),(1749,174165),(1750,28491950111),(1751,17555464225954),(1753,90795),(1757,6485628820680749),(1765,27694025359),(1767,3068292482136298511),(1771,1644828519716555087401),(1773,34273317031),(1776,8742248278743208),(1777,22588450856),(1778,17555461331618),(1789,1182883749942778961982),(1790,65351812),(1792,3429003009867935285),(1794,65373848),(1799,2996169743511343652),(1800,7330604311945275),(1801,12117478504493),(1831,14868143219335),(1833,4186670233060145193),(1835,28506688165),(1836,33336406136),(1837,33336402040),(1838,25855734869529),(1839,19340999705),(1840,16661034392226),(1841,16661037286562),(1842,31998451215),(1843,17135885954184),(1844,33468265096),(1845,33598032),(1846,16589229740697),(1847,5990147416677933),(1848,27836912270),(1849,3321064998818619016),(1850,8775843361131652),(1851,156453),(1852,171),(1853,1173364647401716808240264),(1854,27432946341),(1855,4602447398061560482),(1856,31585291913),(1857,6903670653176275999),(1858,3429221753224985660),(1859,8988952551871694),(1860,17142617048226),(1861,32122162831),(1862,66966247),(1863,27969291918),(1864,7327705995700744),(1865,86181),(1866,84525),(1867,5318192614606393360),(1868,30914203279),(1869,17074705257128),(1870,196437),(1871,16524813635752),(1872,5660817894048296501),(1873,529828537933653616107524),(1874,87717),(1875,2805059747909703048717),(1876,17556950052505),(1877,8177645703238280),(1878,193335),(1879,26080785030),(1880,4186954599242469508),(1881,13449243308622391),(1882,211839),(1884,17144230548152),(1885,28504842409),(1886,34275940523),(1887,17556937731737),(1888,34290918050),(1889,17143288923298),(1890,17062723102),(1891,17486993224238),(1892,32139221164),(1893,27836909713),(1894,3464122519913791512),(1895,5075285695020048),(1896,13353361941129),(1897,16523999662247),(1898,24206465349705),(1900,6777925770110075445),(1901,32275011756),(1902,17556679787682),(1903,11565310955536),(1904,8812355689033),(1905,66945719),(1906,34290892953),(1907,22588497960),(1908,3396511228766306983441),(1909,8457674060788278),(1910,7297276175522952),(1911,66968768),(1913,33481125529),(1914,26268053304887),(1915,255480481114547518931362402847),(1916,16662520235170),(1917,16588417086097),(1918,33472999081),(1919,308833296705165083475008103048),(1920,16934036673174),(1921,17556681622690),(1922,17075108172456),(1923,55652489),(1924,8177645567419016),(1925,8804157904421),(1926,1921782237072898429509),(1928,55674520),(1929,4509933652713540),(1930,17211632208),(1931,4476028842903092240),(1932,17138985554577),(1933,34276208304),(1934,13354303824521),(1935,6202225922679304),(1936,13356182875780),(1937,23391087145045),(1938,17556947710136),(1939,27835835022),(1940,26267917515835),(1941,13764334260870),(1942,8776878597959816),(1943,33481133752),(1945,17202192409),(1946,7047339143139972),(1949,7296518384329359),(1950,13353361944196),(1951,8777496126637209),(1952,17555875529890),(1953,2310108441114352184),(1956,181071),(1957,17142348886200),(1958,66974446),(1959,4186567089708147336),(1960,9981401530911),(1961,7473339381654148),(1962,7473339381658257),(1963,6886012573490379823),(1964,7296518382231172),(1966,17202190921),(1968,14596500197508),(1969,17143548970641),(1970,17143548969655),(1971,27025822361),(1973,33325916280),(1974,28504847017),(1975,1755653242558547256356),(1978,12117892223108),(1979,7331012052806152),(1980,5588725115503012377),(1981,8812364343864),(1982,8949356814462480),(1983,32252158004),(1987,47775295),(1988,13218600484383),(1989,20438870047),(1990,8953340532159006),(1991,17077414456),(1992,8737564460603423),(1993,17065555587116),(1994,17486999256176),(1995,4264879594445385),(1996,8460286755688080),(1997,31333396630),(1998,1182883608655535579198),(1999,605636480077699451744297),(2002,55652487),(2003,4582707309326929936),(2006,8953348992598544),(2007,10915478337514015),(2008,32677927084),(2009,4187480713144128136),(2011,46226084),(2012,6196578976277004),(2013,4476028293153615888),(2014,8460701361315983),(2016,529874654793837889986564),(2017,25953915537),(2018,4261370867760654),(2019,16588417872529),(2021,6271622257599533),(2022,65132244),(2023,39919674),(2025,27971625607),(2026,1182883607418046020667),(2027,185125),(2028,31998419087),(2029,2861373215666866770454),(2030,14114516705928),(2032,14316511207469),(2033,15966585308808),(2034,4584325795825935510),(2035,24206458789965),(2036,10351839440555529),(2040,13354035384964),(2043,8950041578339895),(2044,25803128375),(2046,4331843912636402830),(2048,42803343),(2049,7472856571357248),(2050,16520780027977),(2052,31316856454),(2054,24471752329),(2055,30914203273),(2056,16661581484199),(2057,32265822891),(2058,4582417027366936095),(2059,24471752335),(2061,17488096068142),(2062,32125833383),(2063,8946743043718672),(2065,32263430169),(2067,16448426692230),(2068,32272914604),(2070,23129574025),(2072,31320527015),(2073,11840168155166),(2075,60643499),(2076,8953898744447022),(2077,54075013),(2078,11839092578335),(2079,16513104886801),(2080,17475181231121),(2081,13214557434911),(2082,17475185998879),(2083,17475185998878),(2084,7261195211407391),(2085,26222866496),(2087,6415392532355103),(2088,11839088901145),(2089,6062176698646040),(2090,8945504079344683),(2091,4494115958587740834),(2092,26267917517371),(2093,3826243522003241536),(2094,25950505604),(2095,8777495992421512),(2096,26222821401),(2097,34290892982),(2101,33471426201),(2102,1173551973891825228319),(2106,3537026258733922351),(2108,33470898345),(2109,32397160621),(2110,44124809),(2111,33468270233),(2112,34141991094),(2113,17140192735894),(2117,1182883712971162287163),(2118,26212376607),(2120,17556947698329),(2121,26223138860),(2124,4330823359679242889),(2126,2310319753507403295),(2127,50405428),(2128,17143413137492),(2129,4584114689310752822),(2130,7612422758411400),(2131,14868013200017),(2132,25924320133691),(2133,24206458789453),(2134,32131605164),(2135,1996074744839839223940),(2136,17062723124),(2139,28639315078),(2140,37822085),(2142,1182883607418046019103),(2143,12526286289945),(2144,6803733023324216),(2145,16655663066790),(2146,5921439236297348),(2147,28504840873),(2148,3897948512400518287),(2149,3826100919570059860),(2150,14936870577318),(2152,46226083),(2156,27432946313),(2157,29038825639),(2158,16934036647047),(2159,32265820323),(2160,23667492909),(2162,8742248280051849),(2163,46226088),(2164,17556815598248),(2165,34290131665),(2166,28507736741),(2167,25952342673),(2168,13081444699286),(2169,37822089),(2174,16451784221320),(2175,4312737145558485649),(2176,3609646662479565376),(2178,11911330875537),(2179,15834118970018),(2181,3735818858037584516),(2182,11759356201950751),(2183,3753480931109806121),(2185,66968759),(2187,27030013060),(2188,34290918095),(2190,17556815598280),(2191,8988676464149666),(2193,1996074709655453241476),(2194,34290106550),(2195,174895),(2196,17488230580889),(2197,4330222602858561593),(2199,2310319754711430687),(2201,13238136257931817),(2202,4187445528637821604),(2203,7190826466705439),(2204,4330222602856731200),(2205,11759150043520543),(2206,4582421288110028319),(2207,14252498297486),(2209,17556532719271),(2210,8456088408053791),(2212,6363594053566636080),(2214,8777430504675472),(2216,8178677567555720),(2217,7050088977301535),(2221,7191381600936512),(2223,27026076295),(2224,3627732534758285956),(2226,17477872450604),(2233,23128256556),(2235,8737563386861599)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27659,get4 s27659 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27659 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2484c33047810a33e4c2b1ac8cce127877280d85b247f877280d86b2333849e2ca8a4a30a915e30c4c2b1dca0364138c2a323a0ad47fc6b25d29fc22b1802d476c4c2085932a2978422304888277e8671475cad22b19c81473d1c22fe9211468cb167ec449712784961ac8edf2c58fe533fc45a3b78e7529fc5a6199449f61d8cfe29f849e12c849a1ac8d1a1dc917706d8fe5346d4aa2fc8bea52b9e9a52c449f29f8cfe1278d19457caba440da9265b83b66e1502b6a19b7a0ed99613bfcd8e773449f29f8b16127903933fd87629f8cfe12686b245288ca33f8a7e3bf902a4578b9e440515f12686b2300914b06e8fe5440e1d280d502b1dc842206b86c63004cff29f902a33f908f23288ba16d8b32028c03e0284cff40a8b9e3bf8cfe309c9463094cff33f8a5e12f502b3bf8a7e40a88ba1b184222f5a03540acefe29fa1d240aa1ca304a03540acc021b1842280d4fb74c88bf22f893253d9c11e2fa8bf24864eff3ed987529fca7e61d4edf3d98bfa3e0475b6b79b4a1039bdd0b3c2ce6b799f26f6405b1d6805a6b74a7f3b78a7e131821606d8c132518c1129fd08e40a8a7e7a68e762fe8efd29fca7e436c66e108502b2c4902a3b7508f2c58b122518c12729949d40ecfe61ac502b232908e22e4edf1dc8ede085c2166379e9a32ecbfe32e4edf3ed8a7e3b78e752b6cada6684fb72c48b162519ca531dcc762ff8bfa54b4c6f31b8bfe2fb953133dcc6a818445326c8a19043c10e6d3413f04f88ae04784526d341170459bda6ef831a61e409f04f88ae04784520279a49022c08a692987a0c29bd92d1d87a6709bbe6f49bda2dd9a59057c15e2d14c6b26ca0120208c6910ac42a33d4f872da9bb53dddde61a582c52afc9462af4f4345591fe29d92153bed15a2f8915d044c11278f430f0c39d2e600936e65c4d7735d9879044c11205b99c139bc74a4c49561380c94671d4dbf36f840664b818e6e04dbf715818e6584823102992d05dc822316415f05d996a05799e105dc18e05d98e5367d9e21029b810fac3ea57e4d77061994935cdd466a342e760a82e60b898b51d6c05a1d69a49009c05e0094a2328898e605b980134fcf9e3be4d1b24784bd33fcc021c288b92b3cace6474cfb5f88be25f94cf72ec9675068c1a26004cf3240890a72b4cbb2fa966532ad7e62fb9781326d91e613818e6c64c975e28be25e14c934718be24724c8f2fa8f8531dd5022fc950531bd5022fa950931ac07e4754c631a58ba624280f5317c3965144c37424823e4924c3338487723de813930ace121dc8f7a82b49cb27286c6290402f00b966d309d17670b44ff619984e62a84fe6234c232fc9159305c6c63054c1f1b188ba2474c17300891d304db1a6e0840e71e4c071419e6a0df4c0330099826c04c0330082d64689a6d300d82e0b4989928cde5e4b34923619892262e48bb22e8a3270c82d26a44b4762c980205a9815272c9ca72099e610a9c592c6d2aa43690752accb767b547471d19c6a1d398ad104c4122ac47471d0874662d4b035339b012b6d9e60b699892b3d8fe0b6996d2b0d8e666899e626499892afdc766a3830a62c441f0868505104c412668840666c441310784126b24ab36769b121029b792a3da2e683840a6624a3328c88b9290ca426a4982e0c69a6d290ca420c0830662d4a7f5278bee52c4a4370c830a6264a377209b8610699e528cc2ee0b69a6d288c1620619815283d97264b841a63949eb0ad800a0a249e365c991e103992d272c99e0c298ba605842a62a499f6a5998a10a9a85264c99e26489e67eb9af9232c8ca60348771679eca79787f621d495781b82b9232c8ca0b682f260b49532d38ba524bd86662e841a6054923103984d232da9262d82d66c7442323284226c884066e248cb6de9c5e1039b1122edb1e68383066c0442310884166b2414b1fd814a21d4797647816a66847731dc9b226b2841a66847731dc984a10399e91dcdb8a10999b11d6c2d661e4757652816267041cf06981cd1bdd02208dce6e08d8ec11a6cf9e0e3458f1b593290b3c58e0b382e66a4458f68382fe6c7446f0388f01116cab281c444f116844e11b8452470445b43f845a540454708e9091120db820f79b1911fc3a20e6447b71d9b1a719898e60e43ff2099c650fac3ea66c83de66843f305983f264743eb0f99b9d069c1a606299690e4c37626fa2690e3d0222fb90610d3de4214f43130d686d5028df4a039402700980a10c3d9720fd991d0bec3261b5406b01a86d50bdd1022f891050a9e1d24ca41cf600819a008417306298b904fdd8e59c413b7448b4e2e988ba27241230c582e26c7411f4848be2485411b61998ba61383de11f8cb232a8c0a6328cb9045c11662d830e70c41170c58312626411306794a1043db0a0fa83e667a41076e183ea720409f6f683066ef408b022982e0c59a91022c2fe0be98b5016dc1e0be82ce61340570cf86d500bc836455402b27082c5001d9de67099ea676825273b83fd) (ReplayFast.packedGroup 6 0x66f84120a484c612f892255280f6232891d03dc0f6862890a0118781094c3f60098a3a094871e1268aaa2a8872e1d6e27e814471f0a4841209489224238efd132d8660ed982d094c4120fd8026248825231b8a3a23281ba2aa8aa21cb87e9094cc6e1329f5a0f58251104ccda009429300996e60fd90de1ae90de4ca96e628e84121268aaa2a8872e81488561fa81ae76582922324413437932a5b98f6612f83ce0f58c1e2b3a0361049a0a0659ca5094cada0588acd063c6d60d581d1060da920949c6905ac182063816903bc0ee65246bb0b3a0fa048469f6e183ae65b458f6599b166a2899271a451f0429f71125dc5665887a271443f730a83f5121c90a1bf44231b89d1d0fdca560098afe0c4d48a61d418306098e505ad9c205a9bd5096ca3e09a85ba85b9e56555890a21a8726744416705980ed060d94a0609969095c6fa28841a73258bee40c413b35d813a32340ef0b39ade69289926f6407303b95be7d28072680419b43a8bee44140d33248bfa034418f066816667841731af86b9053ca3e09a8a622ca869a731402773c8025046c11a0539bd606998b1053c18e066987904ec19235d411b65281a660040d32fb9219009c0d200986fa0968139014c25604640270099e9a05c813a00980d20988c0a16c8312797838282e8b2a129800a00480524579e5a29288821f9868e0539c7671e815e2ae8f410c4c02604e8c0a16c80d20d486d50c3d452073999905cc0d204e802682f8ac504ec02603482627a6830e05c80420b9a0fa0d58b2a0a68a4e04e896a1a642e7295829905cc0260c39e9a05c89e20488c6e0e085a60b99e9a19a42e71088215048c2e60489add0c3c0267a6830e43682150c3c0260348a0a2b1417347980d1009c0d21dc802605c825b1478c0905cc172034802601089e20a68bce2d98b5e0988a4e6f2818b3e7869e40841730348026278877232c9329047c83665a411b6f78aba6f640271dc80260478bae05c8122095811a056825a19e8486062425b046815a00987720478bae05c825627880d209882160fd86b2062869e6f2411b1dc811e034826204691d23a09bc905cdade6d29bde61e9bda0b98aba29e411f00989e21dc932a19e811e0568172048848606282572b28ad6720418b04882560c341230b9812105cc75a80d411f27887720348f661c782ca0738d7605c8aca096810329791d1009c9e21dc80d204780260c4a1d1009c0d21dc89e2040811e0628026056826231d835a7469cf6125885e04b86be6f286b2121c4862b29b8a0eb9971062c2ca8744027047810205689e21dc9ade6f7875a61e994a87482ca7f48c7e30680261ce8a1626a8bcd047c9e21dc80d24ca811e0c490dd047c0d20b29d25040c10203488ae0d687721b5411b0fa83f63609bca1ac41031638bae03488ae0d682ca27887720988bce7468b5e047811a2b28f9e6c89b8a65c9c3605c8a2a0f781020eb86b632b411b4738cfe062986662683ae1ad8119125cbce23188be09887621e19bca372411f6b79b4a6f7875a61e84962689fd228b811e3e78c826f58a4a339887a1ef8a8105cc17265c425b4ca867a3d9887a1ef825a0628c32046458f034877227888ae0d6858d22bc9e21dc80d2874871f3d981ce3ac871e22b94ae11787593accf6635d846611d86b2297887a1ef81920964cb33ac86d5302dd260344123048984d122d8867a04257122811a32c8c0a3de9b226e29c820f782553dedac265344870fd848632c8c0a4a783ae656425b65c991e64b980228b8259073c1ce61e994a0639bd533fd972647992e29e9801125c4966b749e330a80d10fdc75a27883ae0fd430f652830e6474cfb019801d323c19e6004c2b29591d12b1ca56311477303483d61dc8ac6308c4a63114ac71dc80d22b18c1377793292b1c3d612b8c451dcc0d20f5877285c82991dcc0d22b186fa098904e1dc849e80d815e2f3974a2929db92b1cac612a8cfe46887712b1c0d2248c3d631140d303498750fddaca0fd9b89127cc2245544976d29bde29e9879047cac62b79bdd034c49e03484ae12982163fa8421034c922127811e12386b233380d21c084962f59e9a2f38d8280086c62338b5e2d984de73198f63048c2a2b19fc222097ea2fc9ed530acfca7ec88825fa9f9e0e29aca13e9b71304c6c612386b22519fc222097ea7b58bf245582464ab4923127811e12380d2125877241386b27a68bce2d78b662519fc25d29cc63e08bf23de411f12584c208587722788c12034849e2f38a5e2938b5e2d98882047a0023e7411f7a691ce061846e24840d3125849e476848e1ac8cce30a811e0348c8e8008b2a292915e25a8f9d323c49e12591da12386b23338c2a04780d232389e22ca8a4a33e8e2e38a915d323ce822ca8a4a4578c8e3de515f16ca0ae04e40d31278496476848e1ac8cce30a811e16ca1be29889767ec8882284837e01980d2007411f80d89e20478aba3d98186248836a6c7840e6e1411f80d89e20478cfb061a1e6)) (q (ReplayFast.packedGroup 6 0xdd805a12386b200b83e26d986c60098bca77180fa3828b2a2cc83820daa1221bf43835e4837e2e6838243e8ce10e0c9a647a84de63d8a220e08a8e13a8fc246391790e0ce8237e8f590ddc05a12391d1095cd9e6c640fb016802628e849a0e6825603e9039095c05a06e81b6009802e03e849a1ac84a628e83e20e686c65e48c0209596e61f584122dd98c1095c0fa06e83e21b18c0228e849a0e6979277181b61298b2a76d886614a84de84898f609580f62a384ca13a82064974257526925a155949503ec49a308406328e89a614a8aa61f898cd016c062016802628e8a5e0dd86b203e89460e940fb0168062009806b2978821018c05a018802609596e623180fa01a805a03e80620958f22053a1720a542570fd802e009805a03e8de601882623c8814e0548d7e063cb2e75d414f0fa816a12740fb018805a00b802603e96e62319d260b3953654b86624d494ea3f281ca0499f8a52f40fb016818e0fd406b0b390e643f406300b805a009a0f21dc8f2276d806a23186ba7ba806252aa0760fa406b28e89a60188aa5016c02601680fa053806a0e08a3a49582560b38376609425729783760a283ea0108122104406b05380fa009805a0e09f7a13f802e009806a2f283e101ac02603e887a1f69f7a220814e0168f220fa849e044804201a877a234414f03e80260168a3a05386d6095825b0dd9875095c3562ab9256095414f03e80260169f7a1b587720d5825903ec026016838203e814e74980fb03e88561b59cf261d835606fa076297829903ec02600b805a0e08a3a0fc9db62a988723cf89ba26d80fa053802e009805a0e083f221c9db63cf8a3a2a989ba26d9d2603eddc60379aea7b688fe17f81be03e81fd0fcc02600b805a0e087de0fc847a13fc2ce0a4841111ec02600b805a0e083f21f78f220fa86ba104d4ae2fc94a90fcc7de2a683f20fddcf261d43f30988f2276d83ea3a09cc22cba18d0e0ca3a2698a162a9877e1f7885e044849e73c83e9096cf22095c3ea044849d016e0f20168026749814f0b38aae609407328e872d018ca9a28e8071016c02628e89a62a987de018a0f251c877e01c805a1b585b60449dbd01cc2620a5801274440630098a3a2698aa6217885614a9d9216c882d00bc02601c802e018814e09581d20d58771095c25601c814e16e806209680ca6fe43772978399096c25601c814e104802e0de9fc60fd802628e825a1f78a9e25981020d7c12e76d88722e88b328768a01096c02e06f8061053c3f60538412018802e09580720098a3a0e0873e2ca869a25a9e39053c02e095a0f201c406300b825601c83f60098a3a3368aa226d806209685b20538381096c02e0098cda0fd806266f8a3a2a889b625a825601c9f5a0468066053835661d825a20a414f0dd8ba614180422429e69018c026336802e01c825601885b20e0837601083f628e8aa226d8e0a69e955229783ea220816a2319155018c0260fd8a3a2a889b6336802e09580727d6811205a814e0d5987601881672979489018c02e01c83f67d6811200982563368a3a2a889b605a814e0d58b720b29db622083a21ce806232e845e1d540632b080ee05983f264798fe018996d053cba60538a5e8a6418332e96762fb965d053c14e69e8375053c9a6284835e053987505ddb1e6799b8605d818100bc25601c83f60098a3a1d69b663368aaa2a899be26d802e12481ae1aca052765847a121c34a3f9447b2e98cf20df402f00983f628e875a2a889b666f8cda095807200b85b21238e0a8148b321ee88227b080460df402f009875a0fd8aaa1f899be68d8cda6d982562dc80720b284c229784860d885a6672866e7d68c9a1378dba13f8dbe0178cba00b8479121c3f600984c20f58a3a2a889b6336825601c8ba61418b32121837d1d6c0721d682560fd802628e848e2a88b3216c89b63828cda55291d21298cda1bf837d058c16203d475b00983f628e8aa226d89ba2aa8cda09580721d684927d687a21418f011d6c75a13047a30d88a211a6c69a744425701c83f6009932a0958aaa1e886d687f8771208cdca1ee9db51e8c3f609587a200999be3d9a1e604647a309583f6009a0360a4caae0fa42570fd932a01c802612384a61aca0363d9825666f82921be89460c3d96a06198b10a4c02601c83f64ca848e1aca0361298f6609599be6d98fe5095c25603d848e28e839a058ca8e0ed816266c40f764798e66d9882101cc7a283e80260fd829203d80721e88cda0488c4631e8a5e0c399be074458f547952254487061ba858d21aca3a67289ba1cb40730fd886a31b829222b80f60098a3a24886d616d8aaa2a89e4e26d8071248c8ae03d81bd231c8c62b78ad26f648c76f58ad671d48af03d83f61e8886a666a0fa044486b10480f61ae47a303d878300987732ab98751cbcb2a34f9d111c7ca3a094c39a61d40f70fd802610482526d999be03d81ae1c7892212690391c7cc6e12e83d623240f700983f628e82522a889b62aa872e) (ReplayFast.packedGroup 6 0x28e89be68d898901ac2fa00940637969e5e7fe405b0cf81bd00bc32a06f4027009802e2bf806261d8a3a0168399018cc2a00b405f4518bfa7449159016ca5600bc05e016806a131805a017806a018802e0a98c7623285ce22e40630f584b900bc06a00b805e01684ba0f5807206b806223280ee81d8b3277281e103bc05a01780f600b802628e8a9a1cb406306b81b6017805a12e8a5e0098a3a269852a0188aa624280ee0038b3289140ef1b79d86009407301a805e01684ba0f580ee01c800e03d88ca22e8b3257f407303b8072108815a03f8b327689e0d03fc02600b8a3a01a805e01684ba0d78a9a29783d60f383a22dc88ca21a8b321c1858e05d984265a99e262c9a8e03f884503bc05e0098a3a269852a7938aa501cc06a017805a12e83d600981ba03b88ca01c80f73bb8bfe3bd407301a805e016802e12e81ba00980ee29780722a6887224283968a8407301a805e01684ba0f581ba00980ee232807103bca3a2698d0a14a406b017805a040806a017805a00b802603d811e7de9db62dc83a205888c611380ee83e811a04890fd058cb5228e89a614a8aa62429992780411f009805e03d806a76da1a2047816205a88c61ae90fd058c02e017802628e887a2a686ba1cb411f009805e03d9db686889a628e8292058406b017805a040805e00980f676d806a009805a01780f604788c62dc83a207fa0fa0b380ee1af950107fc06a074411f14a9d9207480ce5c5406b017805a01a81030a986ba31d406b017802628e80f601a87de06c8aa621c89a6242a2a22cca0761c540f728e8a5e311825901ac05e06f81fe83e9875017c06a016802e009810201780f613083d62978f260478362095894671d837670b42572d49e4a5679a562ca8c063ad80123d6411f04781a303e81970c38196068411f0de837d03dc06a0179b6612481b61ac848601a849201781ae0408369017c10201a82ca016802e01784c20e883ce0f58a5e03d83a60d883ea63780fa2c098c20958a8e2dd87962b4899204797e10facb52792959e14189021bf43a703d806a016805e13083d6040802e0df815e03e837b29f948103dc06a016805e1308a5e0f583ce0e8810200b82ca22080f60d8876a56781766378b020ddcb7672d40f701a805a01784c2040814e2978c5d017c06a0098a3a12486b201780f61be81370e68fe503dc1c2017c06a1248102016802628e81ba76d879e1ed813663780f60e684921ac815a0b298c20da834a2a384ca00c83b66b29b7e017874a68995610dad1d20df413700b802628e81362a989b62f4806a12481ba040805a4748a7e0df413701a84920098856856410301a805a00989a647a81361f7836a1308a5e0408a160e58de685ca00224a8f01040c06a0da802626991ea04d87e2040802d0dac06a00989a647a81361f79b660d4849240e413701a802626991ea0da805a04d84c22978376016802628e815e10880fa7448e162ff8e290ddc882284814f28880f904dc9a628e84927649ce22158a161088b32744800e7b041032d48b9a338406b1e0837a04d802628e806a2a989a623181023c8815205a83ea455406b0de802601a802600b8a9a098837a04d805a28e8f2276d82860dd80fa05383fe046897e33e4377009802e2a682620de8a3a0d787e20e98376567835667243770de802628e826276d82861c383750e9c02628e81360de82620d7802e5208a1267d83750dec3f604d802e016802628e82620de9db61ed83a62a9887e2698aae10498de05483e9104d59e24283568a843a700b80260168a3a1f7839a0fa98de3a08b2a3d6437b0988136016802e0098a3a29783d221e9f7a2a683ea05898dd072c39e61d413700987720de805a07298de0098a3a04d8aa626989ba4748a5e0f483a65f080de1e2879223fa1d90e9c4826f541370de802601a802600b805a07298de2a68136050826228e9db60a183fe25f801d04dc1360fa437b0098a3a0e98aa62698412096a1320de441300983a601681ca6378aae0fa9b960098a3a0e98aa601681ca63789b62ab83ea26e896629788722cd85fe01d81550e9c1ca00987de0e943ff0629cc10fcc97e06243a7009805a0a498dd072c1ca1e041ff2ab8025072c1fe0e981ca07480b205543a709881fe00b802628e8a9a0e09d961b79d110e0de322a6826228e9cfa0dddd1225f8f9e414a14241086ea0ff435f1089d1107fc0261dc802e0098a3a07f8aa625989a6040826221c80de0d7959d07fc26200b802628e8a9a21587de3c883ea058ce8274440fb4738bf27dd405b03e805a00b83e21b1816212f83d63078a5e2478c161c28c25058c376016848e00b83e21b180fa00983820e9837e879805a12383761ac9b663f9805a00b83e21b1837600980fa1239b660e083a60df8bca77181621de80e2030875e07f88d1058c6c612386b20e9837e5e483f205898c278b8b763819ed638c956d0fcc43a127823e24f93a64e88ca24e743a72699d9247a8a162139ce21c899f61ee4383))) (q (q (ReplayFast.packedGroup 6 0x1880060098266044849e3d98122413810e6f29489048c026018800604480fa2ab82fa61d41030409bd9018c1220188a561ac80260998b322918a52001814a2c48afe12d8b1639d8c46057819a1b18d4a167902a0da94f1066c5ea4138a42797831a43c90ee1fc95ca43d414b048806229480060098112052a0120af82b626f819a21d8b1d052ca5600282e60c4412300980620488a0a29586b20998b322918a52001814a2bf83220cc8b1639d904e0c6815e1c1948a7f087467d3414b0188a0a009826605284222c789be6bc414b0188a0a29580260998b3229480062be8292271814a0c98311052c766052412328282ca29586b20998b322918ab612a9eda0e182e63728112004948a74489be0484063001802601881fe13181c609982a628e89be2a982be2ca801a3d641ff0188006009826607f815e7d69e9a28e89be0d741ff01881fe001802609982fe13083322978a4e514a29a1b789510bfc062001802609981127d69e9a28e89be2a98b2a3d68f9e38b41ff001802609989b27cc832e28481fe61d8a3a0dd40730998a3a26f91ea35f8aa1018c006009837a0bf807201884be0f58abe247406305788c645590fe02281160a38c46018810d01cc026001837a0bf826601c84be2978a4e514887a1b79d1226f905501cc026001837a0bf83a62428072167a1b50e9c88203f8a5e1678c4625598750bfc9b2804a062287800a00680827718b3224282fe3368a4a5d2a15d0dec00600985b20dea0f212383221ac80720578a3252291027f081622b497ed01cc0fe5679e5a38487b601c974903fde5e099888221f8a4a1fd89be2a89d12520866203f437b09989b20ce832e284987628f83770d7816705988810dac15e4409fc2058902a333830a1d38bb266291e21f1946e480436314885250d0d04e7a0431b2d39d710c3c2667448b4e318419b413800600982662959e820668c4602242934139af1095de8203441ff00983460ce80067a681c70449f5904dc0f21d4405b1488ba25f740070168a4600181c61288c461ac8b1604d41c700181c63118311071ca56016c1c600180260a98292071904e001802607f830e4ca8c6e12e82160f383d62978a4e0958a360b3830a24b81ba806805a14585121488caa14e955667484950c3c1fe0a481c6001802612686c61ac830e437a036311899e09d96d10c3c6b216d859e311a0622558cce40a91022ae8bb27ca41ff0a481c6413800600981fe4ca8c6e12e82160f383d629399ce0bf8a360c182cf0b39a950bfc26626c9d1107fc2920718006009849a1ac81fe62090de80d8d4a28d99ce0c6830624b8e6633382cf662841a68b41ff0a4849a522802600182921268c4607186b207f8cce31a9de64408aba4528a423f541ff0a4849a1ac81c600180260aea06280689ea270a0522908ba6346890a07f4293071800600982920a9cf862f3429300181c60a48216043828e28f80264ca8c6e0a980ee2caa0210a9c2920018c6e4ca81c6413802609982a6045806e83e987628f8b4e2e9803e73a42a7413826626c9d122938a3e69198750a4c1c600180260a4870214642931b581c600180260a490de80d810e0a3845203bc052022a01a145899e03b99c20bf99e50a4c59e146425709989b27448a19071c00600989be0958afe2bea01e071425700989be28e80060958aa20a482a680e8b6a5688bd10a9c02612e83d626f82be0068a3a80e8f720998c6a7448a4231d429326f8a3a2a89dc680e4257009800628e825626f8aa68079dd9095caae76d89be0af800a7ba40631679eea002a04d016d1d62ae9c79001c00612486b212984ae00983360cc833a0c882ca099805a4138216018948a07f886628c9b5e4ca41ff1e7892e5e48cce4408b762ae8e6e22899de1069b7d018c00612b84a6016821612486b200983360cc833a0c882ca352892e5e48cce4408a0e2dd8aba018873a2538d7a3068ebe66c83b6662406300980063528dba001849212b84a601686b200983360cc833a0c88c1279787f601881775f09fc1016c00612486b212b80260cd83320ce832228e89be2a9882a5e491022dd805a2159ce27f087ea79797ca058c4ca600405b00184928564007001805a009400705d8026001832a0c4400700181760718b0e4748385048cb46043869e04881622dd86b6694898e25389e61d2899a62e4123048996500bd9666a29c6a00b9bd105dca56001416370d995e6b09b71048dc6e6b09b7d040d9e60f99b8500bc0327e04007001802e41380260999e9a6f28102047d8de046d48a0434103009800600b8bce099904e6f288be09f891a522810e1b5834201493a208e92ad03fc01a3e3402f2ab802600b987503dd63a5e740070098e1201c80f6060810e28f839a009805a0098e1201c80f6060810e0f48a5e0e88a3e4ca82ca09980fe267810225989b277f8052037a1b203b8005040c26674440ff0998a3e74482b219c40f7009805a1b540ef03b9bde10a9bcd03bc4020fe9c5d01cc266) (ReplayFast.packedGroup 6 0x4338bf2432429f275856a713429374e92b50a3ca6e7ce418f0638dad09fc872074425b2fa96b1095c7322348bca1fd425372585d66e94217880a2725db41ff76a883e276a29107ecfca2fa8bf25c841cf5a58bea5a441970658bea2fc975d072d1822f8917d071d17a2fa918106cc83e2749a21069cbea4c041a30689219064c45e06441a346a9dea465402f2018bb500ac02e00a413704d90dd021c1fa021419f4cca061066c5ee70041975d68be25d5419311d9259063d32e10d417b2fa942505cc82646c416b4078bf240940fb11880f9055c2420554167092823a509407b1868079058c23e58c415f1649485055c24a48c414f81e9369052c8da801413f20a9e9904ec2a20e29ad1048c81a29c8aed047c23a3a7409715a88f6277809636c8c860c7411b0e2843e4c39b460b49abd045c38a31041130b6985d027c8de027410f275a139041c68a7f8834d03fc63276240fb15786c103bd42216193b503add9a4bf40e7039920647e40e7067817a06497f5027c0627fb9705022c02a472407b19286464e6402b00a90b501cd41a1929731018df12018406f4b6864a48d406b2ea863e7cf40637fc93d9015c6121b0402f18c9d9d00ac64a467402707da149000c002001c026001802a00b81ae635402f015802a2c58a5600b9b6640e4057015802e009800600a98060189d1613182a606d8abe31b4063015802e001802a6d98026018806a4caa2266d0903a12481a101ac02601882b200a8332015802e0019b66601807a0998f762ca806e7a6869a293806901bc26628e80723e786f5018c02600a8332015802e0019b66601807a30f82c62708bce4ca8ba6018806b1ac917613040634ca84922979f5a8a68195015c02600a80060159d322719d1601e98d606d87e6055405700a802600184a6635402f009802a0f58322311402b00a802e83e83f500bc02600a800674582a601ea012015802e61d808a5228a5631b402f009802a0019d160a9807a804805675280622a48c462958c6e085986a00b9b4a6f384166f74063015802a0458ac631b4057009800600a86d658d86d100bc316041402b009800600b802a0ca80fe0cf86d64ca98d6099805606c948a2ab87626f240532daa28500ac3f630a805200b8026001807a01a932a03e81ce6d08029014c02e009800601e806a4ca805200acbce8898029014c02e01a8026001826628e89be6d08aa630f83f22088286885402f009802e014832a03f405300b8026014832603f405300b8a0a30a838500bc02601b834600b806201480060ca833e1b59e9a0e3807a3dd826661d8a3e2d38ba62429e5500bc02601b833e0d1832a0b28006099815a01581b203780ca28f948a1b588c605c83a2408976e2d38e022e989021c4979e00b86f21bb874235c9bd501bc02601b83260fd406f0fd80260cb806e1b58006009813a05c9f5a4709e9a6d088c501bc3f6009832e01b8b522e98cf200980067a68a3a26f9b422a99d960e0406f009800601e832e3dd86d6060805e014806e02782b23f280e61899d09039d7ae4be96aa194855670a409f0cb8b2a0b18b5a2e9988a46b406f1b5866d017ca3a63440570ca9875001c02601780561be80062958b163529039001c02601780560cd8f720a9904e01ba0128069d021be800613184be0f3809e437a0360b38a360c199ce166803e039409f167830d015c026017806e00180ea015a01e80489be0a9809e295a05a7408251027c052437813e80d828e03b809d015c0ea0018026099810e2948a561ac81124139e820158256069851e11641130438a5601780260ca871d043c0ea0098266043904e015932a6f2811d015c05e0158025043c05e00980ea00183460ca833e0e48a3a26f8aa277180fa096816a11b888103ac02601780ea740a0fa07240eb009805e0ca80ea03fca560c440eb009805e0d180060189e9a413833e09980ea03f82160438a3e2d3816a2e9890a05940ff01780260cf834600180627a680ea413832a099987605a8a3e03f8b4e38240eb00186d67d6406301b83460cf8f760ca826628e89be0e49d1277e801203a405f0488026099811239d8b16001805e29584b62bf8b12018815e0bd8efa31189c9044c05e0488a561ac8a460188006009811204682a63be839a043411b20a810331198f1017c122018800600982660178b1639d84aa05780d1017c12201880060098266044811a0348342044800604682ca0488a561ac8a462ad802609989be2bd8afa20a842263c805e0c98dca040878a2d1a0ea1109e1a46c411b044812229580620018026099814a122811a3be414b048802609989be2be84220639df1048c06200180260488a2203e8f667719bb5048c062001814e00981220cc83220ce848e288814a01880061278f662f3948a6738a363598ab1052c6b210e806200180260a78a6628e89be2a89dc60f8827e0e68f8e1828bca5e4910205880822888b76234849e7b591aa2358906347893e0e285ea477842e1d2a24e2244123)) (q (ReplayFast.packedGroup 6 0x4fb86d60dd83d66f282a2123a03a74d9a1e6ce83066c340970a781aa01aa0f60d1884a0259dc60caa0827718ece01a81da5178a5e5f4944e35489ee22383910d1c67a0cdca5e0d140970a781aa01aa0f6025833619d86d60dd83d612389d66eda1d26ce989671343370f8a081025c29e06a806a83d809619d86d60dd848e275a1d20cd9c4d025c1aa01aa0f60f886ca0de832a3b393aa4fc843a0a880960e4d47650f431b7ea93950a7c29e06a806a83d90ce43290a623b90b24ad8dda3579aae29790bd0a7c29e06a90d10a7c1aa01a9dc6433837642b831a42941ab08f829e06a806a1b386d62cca0f617a8a5e19d95420e48546236823a41d823a7e7908a0fa92b50e4c1aa01a86d61b3829e19d954282241ab08f81a907ecd922ba41ab06a806a0a7a0f6456921a48491aa4ad8dda357806a83d921208e909607685ea29788da6ab91f106ac23e01a829e83d81aa08e907629781f906ac3b60e4806a83d829e0ca867a07685ea0fd8a5e06a43f724c8b3e23b83f6450a17a20c8a5e45343f724c8b3e23b865a29b9eae7ce8dd220f8d460fd83fa29790110fedece8af8dee75743f723b89d62de43b70a7806a83d92160ca823a82281da17a89320ed91e276a8d5227b888e29791f50e4c29e0e3c6760e4432317a88da6ab429f08f806a83d8a5e1b583761239dc6181829e7a68a662cc8e06293843a17a823a6d58d2a27b8d9235497d2226a1220e389ce2b88e290a7ddc66eda1d208f9dc619e81aa0c8913e0a791590c8ddc60c841ab06a92110c8c32246591aa4c6917d0c8c31a275832245843f38008d825f643ef5f492450fad77e376438730d823a0e143d307d890e68582250edd09a38d94750e4c06a1b3428f212828d0e3cb4e01a81d62449d5e3618fcd0dec06a5e6409b0b2856602690490ddc06a24786d50dac2a220385526a084ee6ff435f6c3985e0c09a1d0d6db0671182f262743370cd858215493ed0cdd3ae15a93cd0bec9fe7a540bb02e955906cc1b243342df0b7a0fa2f742c72d5890a2f042a70b4983d077dab67138302636418f1948a6e06341b343290ae0fb90a501dd9d666982d2665406b01a849a01d85b2873407701a82a61659f8619d806a29382a67b6889e2cb8a5e07785ae0828596126a1a203c854a73c83da0d6835606f81d2049807625a9ad62e28b3a0b181b23e7a04506cc23a3a98ec23ab8eca24d81b10b1ce3e3948e727e28e5501dc01e76e80761a942a701a849a87341fb226909a42290820e49095064cb22234406b2958069043c93624c80a501ac06a04381921678a5e07e8b320a9a08e0be824642b90aa0b19af50a9c2a642c42fb48c923e226924a4918eea24d8bea2368b4a20541fb0648a5e167810e01a8b3208f85ea46188da24c9f9e08e909a22690923ba8bea5c74193043806a06485960828a5e07e833651a940649393ee0be9af50cdc3367e783128208baa091923e24d83b50cdd0b2434906a3d99af642b41fb7b5823e3d991867be9f9e23b823a426889a0f49089064c54a0438a5e06481fa01a9dce0c4854a19e9ed60cd834739a94450cdc84a275824648f925224d8b3e68841fb434909e43390ca42f82c62cf89d620c9e85064c23e043806a7e78f667b5819277341ab39a91ed064c8ee822823a84e89d6424410f01a9dc60f886c6293839e04385b21819bb606a81fa0a9966a7738246489924a06489590a9c24648c41fb42b90b242790ca07e90a506ac10e771806a16c8606293839e0f886c608f9bb606a968608e906e424907607ec45625641ab08e9081043c3e21b1860a2979dc601a85c61819f9e5b29ed6133810e08f81aa091830d06ac8ee4469bba0918db606a87a648f410f23b810e32f8da24468bf215182a5043def27d7906901aca560fa859a16b85b6152867a297835e04396d20d1806a4eb823e45841a308f917d01ad68a23b81fa06893d201a9335068c63a08f81a107ece6a5b041a345e916e46088320f4410f19e85b616b859a0d7854a07681a23f281fa0cd88ee043884a78a823e4f9410f42b919a04390e1068c4ce0da81a20de823e51a944a518945a2ea8b4a18f883224d9bf50dac36a0dd837b08f83110ddcb425888376515934e029884a2759e850dacf6658885e9068cf6648681a24338b4a18f9d050d7c37a06581da0da838e0d794ca3ae96dd0fac1d616b83e21b18a4e0e79ee90f4c9367ea43b723b925248f922e4b5883615b43a713385010e4c93611a438f39a974d0e1c246432438381f90c90d1c34645f437b459823e4ec43774c19b590dacd3646a42ff20d82fd0d7d6225c3431f0b2831d0d1c23e4f343437828b350cfd34638993590cec23a85f43374fb823e4654333494823e426432f5708ca50cacd82384432752e94c25b389da5ae43231609c4d0c7c9de5d0431b0b2856a0a89bb66c343130be9f1a51a430f4928bf249342ff21294450becbe22fa94610bdc21a07442e77ac82cf73897b90b1d0ca2fa90d10afccd66d542a7) (ReplayFast.packedGroup 6 0x56b42c30a3829203c95e605380d63498eba57c95e90a4c2b605386b20a49ece2498d260b09eca0c6823e44c8b3e1609ef50c6c14e0a489264a082b50b0c14e0a489260ada28a0a4814e57c9ece34989260ad92823aea2ed0a4c14e0b08b5a1679d720c492961ac927e49c82926d542c30ad823a0b082b61ac927e0b3d7520b38dcd0c4c23a0ad42c37c882b723689321ac82b642882c24e0884a27c42c3053828e4dc9eca4e182b60b08d520b3c9ee61f42c34288e7a39f86b25f4824620d881e48893764de859a07d890e8649ce10adc2b63738dda27b8d5e1ac97d2236893203c9382245881a4dd82c24de42b71ac80f24e0936a4ad935d053c2ce05382b603c8fc90adc8da24c88861ac8b4a0ad80f256d9dea18f8dda7ea830e4e042b70a388da24c86b20c4894a3539d6a77a95b612c82b50c4c28e1fe80f257995b658087224e082ff2d283110add5ae4da823a7e3927d053c14e24c88da0ad8b4a1ac863e7ea82ce0bf881e2219dea37690a20c3cc5607b822e1f08d410bfc30e44b82fe449431307b8bc50bfc28e44786b277a8dd2331863e44282fe7368d2644385520a883a50c3c9322368b4a1ac863e7ea883608f937629493810b3c2ce0ad82ce0a3958e4d9958623689321ac8d0e827830e252a17a35388b2202822a08b970a565430f0368f1a3c587fa20681c279d95950b3c2ce2eb86b24da823a49f956a58895ba16da1010b3cb4a0a388da24c86b277a863e3738dda7ea89ee31587fa2128832206830e0b3812e3cc937a08e8f7e4a3812676881c10b3c8da24c888a0b095da4dd823a3df928a04981d60b3430f1ac9dea3768c5644891264479ce20498f7e42842ff41c9af644342c37919d950add11208f93650a3c9321ac828e61c9da90a3c28e03c82ba0ada0a648842bb08ea0a10adc28e03c82b608f8bae0b082ba44986b224c8b3e5c491090aecbae0ae82c389491310aec73a22286b2770912221481d67b042b70ad80f242842b72eb82b689493850adc9321ac88da210894a0ad93663558d4637a93610adc932210936a34193860a7c46a4d7428f4e08f361ac9eba57d873a24c888a6d589ee08f8d5244b958a7aa960109cdbfe26f9eda6eb8d25087d37e1ac8272585821e56681ee08e86562d292920908daa56c9dea08f8dd237685ea3318c563df812655d9b321339fb6349421f3ce821e58495f23c242730908daa09c9dc656642733ce821e584824236a95b255d84ce13d86b216d89121819bfe08f855217a8d264748371087db5a08786b2013421f1ac95b208e929255d821e5859a6a3138dd233180f27d7960e566a25e24995e1087d5b255d86b2771959a071df5e75697cd06cc0820d8416f63682d66ce40a309c97623229835026d80a644830a65f40970aca199023c1f63d2808d024c52e7f0408f07da1e1017c05e126809501dcb5a07d96c6581406b1b79d9604b405f01aa0f601d809a0018d8e01a821e2cc9dc60ca805e06c81c67d28146025848e0f580a22ca9cc225882c60e78a5e14b88820738376606808e61b85da624408f024808d017c09a0879dc60ca8b3201d8d8e01a809612383d62ca9f4a55780a2138814673089620b1839e297888214b9eee2c6828e80889c601787f2699837605b98190a3c09a2d6806a14f88c20dd815e6069a66109841a6b3416f05b841a3d08aba6e8423327f9f65087c076025848e0f5809a2ca8d8e01a8b320289e227d282b65579cc20b18a5e220838e01a809a0b18f5a746868e0dd976209c835a0bb985506ccfb206acbea3e8415f2d596bd026c06a83d8076026815e3ed8f6608c8311057c07601a86d61238a5e1b38376075809a80d8f660ca831219d812a07683d61388b3625989822d8834e0f49a1674c88820b09819026c1aa7719bb6874809a01a8376091823a06c409b01d809a05792c62fc92c1057c15e06ac2ca0dd415f01d809a0c39dc6181806a6ed815e4b892b249b931a4b4415f01d823e2fc9091026ddc6297807601a81d61b5837682e848e8749bb60768e4e2cd89662608b226f29d5e47a81f28af873222088d208789460d6827274883265d8409701a86d501dc15e06a97c6025806a83d81aa05780767718b322979f9e82383824ad8dda357809a0bf82460fb409b0c890bd01dc15e01a80961b5848e1b3837606a86766ed9e9a2ca8b320fc83d601d9e22078800e3d69cc249082c6091833a02690b9083c6960ae415f02581aa01a86d61239d2657c86061b381d624482020dda0f619d9bb67a68b5284891be7469d3e47aa2be1c888d23a3820e0da835d043c8fa05740970a781aa01aa0f6025810e4e994620a38d4e75a92b6501428f21282465f4924e0769459043c06a83d867a0cd810e0a3837a182824629783450a3d9ae2128d6e091864648c410f2128b3e23b81da297810e0e4837a182828e0c6439321288ee2528d5a3648b3e2759a2277485824e343472cf88ee489923e24d828d025c1aa01aa0f602593a651a8ec63b29dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x53c13a075814e076820e1b584a6017948a07e420f004a2c107ec012017829a03c8056289832607e96d27e6871276e8b362989d9674341fb6939c85053c13a03c8faa3e88bf203c8fa23ea826a25b805e01586d612994ee3e48ee23d5838a2759ba904ec012017805608085b657c8d8e1b386d6129820e19d948a053880e3e48f8a04e8ee1062c5b60b040fb17c80f904bc00671840fb33a80f901ac3ca68e401b0179b760154013004801a004805e25d812e01a8a6104bc2b608d40130048236076a095004c67a08d81da00482ba1ea4013004812e3fe8fae062805e01585f6001418b04b801225a898625f89763e7905e07e8a863fa930904bc01225d897e261896a3e7812e062805e0158be24189dc60e68e823fc9dd61378fa504bc23604b86e200681fa11282b707682b50b9c93232842bb0ae804e2bc42bb0048fc63b2429f0a79c2508dc01239341fb0049065006c0f204b86e20ae401325d897e261896a0b983120ca80123e78bee4189482199a0d608d40132cc801207e801a01a82e6029905a40f88ea0ce41fb0c8801a04b86de1b8885e79381ae633401322280120cd8a66006832210e806a0b989320cb90364148f5e07e9da90cbc8da22280120b9833a7ae9041004c322006806a04b80120cb433b0cd8a660c8843a245883207ec1fa35643370c8801a1d881b6413432f2429e4e06ba2450c8c32a00682e601a89762988b320c4839e0f6832e19b83221a0432f0c49482199a0d6702432b00682e601a89762cc831225f898625a90224038ea23f7901a3e788325f48d4e75a8e8208e92b64118e5d0c8dd2616e9e210c4c2e6006806a25d805e29842e70c482e683080f200643130c482e604b801a3a08e2221886de01a832283581da3b686723ef900e82d8826723864e3a8432300682e603c8e5d0c4c2e60069ec64018ea63b6823a39842e70069ec63bc801a38882e60908ed10b9c01a0b9806a38642e7092801a3a0862e2fb88ea2c28a6624d88260909f3a38f8b4a8358e910aecde63608afa1fd42b784687cd006c01a702429f36295d2655401b004897625fa0d6006805e01584de0a6839a63d8e063a48e8a1338e990a4c6aa001401b04ba0d625d86e225a801a0518de619987f65208afa2a842731ab8005087dc121399c3d062c97625f898625a8189071c1c64e5964a18c9645071c1c618aa029071d40a18b93f502dc61618493a9015c05609c823e4458056087827208f913202d91360908daa0a486b277181c6444427308780563d1829202d86b2428938a4e1824e36a82724d9855a4da84ce52286063039bfe16b8d266ed9bad09cc056428824e36a80b67719389087c0563d180b608790a239f8e7a4e2824e0538da9087c05602d824208f8daa44d8df237d814d015c2921ac80568b9829e0ad9f267a68a6609c8e46488824236a80f27718b321818b2a4a58aae49f927a28e9272087898a35f9db613389be4a38d2e6db9afe2068d9a0f78ae909cc0560a782b67c99e9a8b982921ac823a0928e7e36a9dc62cc86062ca8aae4da936628e935e26284ce15582710adc0560a782921ac82b60f8860a77182ba08e93664da9cba7569ef10aec0560a782b677182921ac927a48881c649f42b701586b236a804e81940570ad8daa0908e7e02d938a015938675fa0c5015c2b636a82420ae80564da42bb076821e0a4987e27b8da60ad8daa09086b203680d64dca26634940570ad8daa0a485ee076821e61f8d3233b86b278a87fa15e8242074843a015935d0adc0f202da1260ad961e3d381da087893207586b26d589ee35497d276a881a57b82e658242b7771860652281da0879b56348880a0ad86b227b8d525f487fa07580f20539da27e68b3676e89662f38aa67ac81c10adc6b20998f1e3588e7a3c58f066bf9b6e1028f7d0a7c0b68b24293564829e443829255f88ee4318daa3c48f0e02d95821ac936277180f207581da0a6956654e957a0cb8d267689eda1299ce66cc429f08f93610a4d59202d95824318daa3c48f0e053e1227a68b2a28ea23d02dc2b60a4823a4da83224e1831236a80f24e080b64dd893620c829d02dc29208e936a0c89386053821e4d885860c48daa03c8e7a23c86b202d8f524ba935d0adc2ba0a4c2b60a4929a0c8c14e2cc821d0a4c2b60c48daa0a4823e41c83224a2927e053821e39080b64a186b203ca25e4a543230ad927e0ad829208f90720c48daa03c929620c814e08789361ac864a0c68b324a6431b23ba1150c4c24a09082910adc14e076821d0a4c14e08781da488414f0538daa0c482b60a488da1ac938682c8dd2351828e4d843130a493690adc2924da814e36a824a0a492220538daa09382922448e7e39e936242882b64d985aa0b0c1d6727801d0adc14e36a85ee2ea82921ac9d6615384ce178935d0a4c14e3c2428f2cf9db1053c28e0a495720a482b60a3814e08f911d053c2920a3814e0c49285053c292053828e0c695ea0b09cd10c6c2920ad828e1ac82ce) (ReplayFast.packedGroup 6 0xe8a1c1004c012015442b7db8055017c05e01544270e89d7904fc3a204f434f0d380550d1c34601544232968055105c3a281444130e89db5102c3a2856440777d8055100c3a27d843ff0e8a1bd0fec3a220a43f729380550f5c3d601542870a180550f3c3ce01543f30e884b50fbc3a212e43eb0e884bd0f7c3a252243db0e884c10f4c4a201543b70f680550ebc492015413b04e80550e9c5f608d438f01780560e382350e6c0066e343930eb99610e3c5f6000438317b823501dc91207d85aa85390d601d437b0e8948a6d2437729780550dcc3a2311436b0178399004c012883435f0049475041c012041435b0048a890d3c01228043470049bc90d0c0126b9433f0048b4d0cec01277c43370048dc10cbc01273f432b0048fcd0c7c01275f42eb0049e390b9c012885428b004947d09dc01279e421b0049e41083c01285b41fb0049e7d067c012781418b0049d1105dc01276e413b0049cc104dc012262401f004801d005c11e005412b27b888d026c09a16ba1dd045c012757409b004800e0268912062409b045809a1f5411704e8012045800e0768b7203c809a075812a0368926083801e5358fca1528bf224c9e2a14d87fa537a1d235a412b01781d60a2811607680f2026812a77181fa5358fca534843a0b9412b04a81da03c809a017805604d9522543a19654a94a620fa0d904dc09a2dc813604a80f205d95320b394e905dc09a2dc813604a817654682ce53841770268b7204d883e78a412b04581da03c809a4d393524ce89322499dc60cf411707680f2026805e0158116548935204a800617d94e904ad30653a41172fc96220178056076809a539934e04594a5040d82267f82ea68a409b017817602685b60b28c4603c8d8e067409b04e821a026817604080f2017805600085f604a9dc6065412b017805600085f6065805e015800217d82ca0f8a1d26ed92be1b18129086c1d601797b5026c00209d8176040805e015821a02642a70c797462769755086c2ca0178c45026c09a04783ca0864277040805e0159152047813a09d821b6d99a41077c2ee63a41b30c182da64641af06b830659e41af68382ee69b417704081ba06b80da03c805e0158e6606ca15a80987ee05d41b304081ba03688a21ee419f0b282a606781de06c83060c298a506cd48e6a041031b585b603c82ca01781b20b2805e0ca81021b582ca017821a1db8e1e06f41030b2805e04080550cac1d60a24327498855215c857e4b2432301ea27a50942c326f91e90a9c35e0b082ea0a942c362982d66a042bf7e785f67c59cbe48a426764583ca67f401b017801a01541ab68f83ca650401b006811f04783b2785411f6a683ba644401b0178056005d94669083ca6e3400f006800e3a7800e006826600590263e5811e40581da06a411f3f6811e3ee84ce0b0a0c640b8baa0af85e50b0cfba07b8fda04784ce09a826209ba0c640b866a2d29ede13c8cc21424267003801a3a7800e0068016409a0fe06ac23a396411f182864a520902d005c00e00680160478e59005cb722609861003c24a06a8266006800e09b801609082c238ea0fe3a58e8e18384ce1999c190c4ca5601542c309089826188e390aeca5617c80550adc38a17c9b8d099cbee09982423b342672fe801a090824a3b18e3a2d4a0fe89241ab0908e85051c26a098a1a263c805504ac552340401b04a801a017805609986c6051826a098826e63d826a09881a9099c05e015826a09898f106ac4e613b9a2a0ee98f9051c05e015826a098826e0019a9a703886e13aa18104ac01a051805e015826a09b81aa17d812906ac26609a800606a9b8d099c26a09b80f2383805e015826206a8a523f898f604284ee63b41ab03c8e0e01780560988a523f8a1c220d8b1664141470f8801a017805609881463ff8fee06a82660ee83b22fa9911099cfee3ff897a09a826225b826e2a88f6229b9a3e13b9b6906ac26a3fb83e23ff897a25b8aa23d881aa29b9b8906acfee3ff897a099896e2a88f6229b9c5e1019b21051c01a017805617d826a09b812b00198a1006c05e015812a0068f920f88fb208d897a09a896e3d58aa20e286466b6401b017805609a826263c801a3ec9dc63e28f563f0813a392805e015826a09984a61b18ee20a885666b1401b04a81aa2eb8fc204a8236017805625e826a098826625b886e12986c63d58aa23b8801a29b9aba0b49b3d04acf923d580f237f805e015826a09880160e284463a1814604a864266d99aa66184aa1b18f9a3b8423708d96aa09093c908ddefe04e8b05048cbfa08d81224f241b328980da7ee9bc1048c2364cd84723a182b604881d6076820e4f182e64ee412308d933611c89d60ad8b7219e85c20048e8607693c6088821a75781b205393c2048938d0adc2360a6c24a48a423719e8bfa013414f1cc81421a4413b017805605381d616b828a04e80f252281fa1b183e25b481da088821a7e680020d09a4e2988b360c988662609d6107ec05e8708055)) (q (ReplayFast.packedGroup 6 0x2688882105867a1df803a0f28186608812e1b3836604f412f017811e10283fe02486c603e835e0fa8206284812e425403b09798ee64d97fa13b86da00e89960b582823168c6631c895e33782aa1348601061c3ca0619821047c05e2c59fc22518015024c05e0478ede06a86c6017811e138840a63d81b20729e9a1c08bce4af80920009f9e0ec83ba129808e6ed84fa63a41cb06a805e13898f606c86c604780020ee808e13981cd06cc5da00041ab01781aa06bd02a0ee819506ac05e04781aa10083e2622841263d817e2ec85de82a41ab0178ede047419740a99320ec990105fc17e333409323383b6017809a35983ea5fa8c3a024417f06a83ba0ec990d054c19617d96d104fcb9e53b412f2f88bf20cc848a10b40bb045891202e408f023995d046c1ae04683ca0ee80fa0bb99fd046c08e06c81dd03cc03e007406b440806a0ee80f103eda2a64a83ca6dc40f30ec9909023d92a0ec98f901ac06a64f401b00680fa19d808e03c800e39d83b5023c08e74a805d03ec08e0179d2a03e811a04b40fb00680f9046c0f2023805e0548fd212a808e03c805e0548fd20ea8afe006813e0f28119054c3920ef9a3104fc0f2006808e01783aa0f08b162bf811a0ec9b9a2519b91046da326a9841a103998e80b9a1103ec3aa22d93b2193967d03cc08e033c3de017401b033823e00640cf02380f216680cd03cc0ce023805e03e83aa04693b20e286624f4860a00680f24cd846607695424f193ce24c9e520c68dd605f884220d881e32793ba4ef93c22f68431033c0ce48a411b1b3808d03ec08e006805e03c9336119933601793b20dc83aa0e283de6d1930e04683020c1836e671995103cd6b602340cf0918019011cd96281885a2429d560118b322948715023c01a056a13d006c0fa03c93b602380f200680fa00380ce4998a520cd969e04f96a5033c0fa03c801a00381525a8886288c96b22cc8a5203396a65a7969a1c1965620983aa1969c8e19c829a112415303c80fa054969a294969e0038b325a988da76096b208e92ba0a696822d281ee1a883a9054c0fa03c801a294969e0038b325a989322369d825ac83aa29da276345823a27b92ba7919921033ca062428b322949e1236580ce1c5408f03e80f25a383aa4ed8642006804e5ab808e5ac823a4ae8912754953e5a0866652d82a2377408f03c80fa05496a6236808d054c0fa03c81da111408f03c80fa5a38bae19b93b6006804e5ab888624c823a4ae82fe02396a25a0813318e8b4a77aa17a0c38dd903cc0f2006d0aa03e916a017800e0068a520ea916645b838a0a283de12291720548afa200813266e401b03e916a017823a41ea25210d81ca0f780190a6c5aa08240fb03e8b8d082c9120d089f625c833903ec20a03e84ae0a682ba0e082424f34383082829a03e838285881da0f19ea24f1893259383190e0c2424f442bb19e85ba19b868103ec24209283c60ae820a4f4933648aa16207693c603e842210193be7ae93b903ec00e03e93ae10993ce16a8381109c58a79442bb0ae80050f1c2424ec437b11085f20e283790adc00e760420b09c820904fc2b604f829b0908299082c00e0c483de39d829d04fc2b604f800603c83aa003831255383de5a396a239d819e875838a2009b520f1993904fc3aa003813e0c4954e0f7968e5a8819e875838a2009ba504fc05e12c86d678d820a171837204f886d0adc2b6120809a0039dca55396ae77796a239d8a667e39f2e5a642b7120824209c809a0ea831210982b64ec448302688da08d9dca1208bfe2458d5235589ee35184864f381221239ece15893ad123c88e4ee4487090848302693b65ab8bf201343ab0ea962a090938d0ead38e08f823a44e809a4a8435b23f912a0d643930ea83910b3cbe20b3431b2f8831903ec60e03e428f2f9828d11ec2960ed445b187845911dc7fe24e44730369e9d053c0ae05343b763c83b5031c0c602b801d09bc26e2c9813511ac6ea11a42db0b6985111bdd2a63c446b1ff9ca1118caae889445b18d86525cf44570c881c505cc83605c445320d8832470438f08e838d0bfc23a4ae891223688865ac864a003886258a866e02396822d2822a575894607ea1b652d82a26ca422b2d281ee0bf8dd1023c91216a9cd2853808d079cbea206822a079444f2078a761f4444b08e92b9111d2ba08e93b50e3c2420e392f910bc38e4be8242492438f0e392dd058c16210b805e0f7801a10dc05e075921d0e0c9127278115058c00210d842e0588446090838250044475e08e6a5ea416308d837617e97aa058941d10fc5fa17d973510dc23610b81063f2843e5cd84ce10d86067e5443f10f8242500443f08d842e0418fca13399d219a8606706442f10f842e5eb8242519443f0178d8e001823617d8195041cb5a16a81f673481d6138810510bc42e2fb97364ca800610d85f65aa4437244901e0458b2a04e81f21cd95c50bfcd3a1c682fd10bcbe20018d8e017823617d9755015e20a01543a3) (ReplayFast.packedGroup 6 0x19b818604c4023008888221c8a1e74f89ae02881b61fd40a374980fa10a4023749803a4ca80fa0358c6e016818a0088a1e0038b9e2e680a27cd803a56f9eee07783266c182d669d41df0758275028c03a097402300883d6028800e0fd833e2cc81771079e0d008c176312a0fa008418b00e805a31b80fa4ca852e5f0818a07782de0bd9d2657741df00e800e0f5866e06181320319fa6649418b2879d3e26b87e505dc1760b883166cd41776fa82f26b8405b00e80d600380fa4ca800676984e2016803a2ca813a2d586962e988c205d832619a809e6fc84ee7499a71016c03a4ca805a16f84da2448212841405b00e932a2d6805905dc03a7f2413f70484ee6a740fb00e800603e85fa03540fb00e80ef035803a001843e17d8bea5cf40eb0039e9a2a58a9a06240cf00e8f01026c03a003800602680ce0fd81762f48052017941e16a838d014c0ce00e800e0fd81762f4941e017805208f91c208e842e076811605382a1033c03a10f409b00e80062fc809a17d84127a69739026c03a2fc822201ac00e0fd81762f483462e8819626e93920fd800e05d8bd2017c66600ec05e74a805e00e83de01a408f02680ea033806a023800e0dd800617e85f6294932a03e891204580ee72740fb82181dd03bc5aa04f40eb0dd8a5201a83da0ed40cf01a808e0dd80ea09093d285880cd03ac06a02383765ac93b65a3864a033c66e03340d706b8bfe096409b005837501ac08e0dd8a52035809a01a80160ed80021b180fa13880ce16798f67c385d24b940d7294808e0dd83b6000801601a80fa0a382bd023c08e0f88a520ed86c601a408f0ed808e0dd866618880cd023ca520dd83ee02385a60359cb2294837606a8bf2005408f0358a520dd82960a0808e06a9cb22fc804e15d80ee03a428329483760fb8296003832e2928b9a06282b20a0837d035ca520dd83ee00385a203589120cb40d729483760fb80d60ab800e04540d729483760fb85a22da829607d853e035896662240d70fb85a2035837e7b38a150a5ca520f68375095dd2a0e841870618455088dcb207697a200180820c482a60064083222932a24f894225190265ea800672d9cb25ab8b362598b222f48bce2258d2a36480820a98375020c0c6075827629981164ca86662e082e605082565eea1fa31d8296088843a0208ae50a9c5f65ce42a349da2250a7e2a6503428f16d85ba0fc428300382e909fc3de03342671698235097c66e14c8b26861860508dc2fa062422b8249415081ddaa2459429077c1564fd41cf17b9d41072e1fa09f41b32df8ed661f41af006823506ac42e0e3824a50741a389b941105fc91216e82f905cdf9a54940832898a420a985ee085920901fc08201f8cca86d413f19a809e033c0ce40a413305f813d034c23e4fd408b3c0808a0348a5204c408b05c808a17a41730768f0104cc1da17a817204c40d33c091ca47180d238581da17a9e2a7c795ce152835d05cd1b605c91ba20081a105cd1c63c088ee46d893642d81f64728b3e0348e16467a17a05c835a0b385e9068d1c623b91ca2cf893603490b685e919d065ca3a062413302291c646280d2472919e77a8dd23518dea45a408b46788da24c8886022918a42d91ca2ea80d218f8b4a37187fa77a813208a91b9022c106686811d00ac02a80f8089061c68600140d303491c905fc17e6cb82d6631417f0c282d904fc13e6a84153090909d04fda120bc9831023c08e5e441376ad9a1e0bc983d04bc23e50940930d28091047d07a04d908604785fa04b909a04f90963789076110815239d837a420415310b83da2fd413f04d908604b909a0478de241e85fa76080060f783da0a7413704b909a0479076420838a04d90967a683fa0e685f641e4137047812e426908241d838a41a9dc641f8c4241e412f42080d2047907a17d90760f79cdd047c05e3c0411b854828d034cbee2eb811a7d680d2385811e0a6811a4628bae034811e244916a3859f5a07e90ea467866a1338606082914613595a5047cf02046c006017803a294811e17d8119047cbea08d411b2fa91a5040c5f600640930d48ba501ac05e00e8a4a024836a0ed800202384e263d84e6005800e08d81762f3810204d918e26f806a2dd811a0478d8e0af84a66f1411f0178b361f581da12982bd040c2360058b2a5f589462fc9fc24f38856068409300e8a4a01780922ca847e00580fb0548001024c03a292805e003813611f8016000988a63d808e13982365b4809236382c60af88a276583aa2aa817e29c8b6e08e9315023c08e0ee80f9033c1ae68c83ca06540932fa93d100ec0ce00e846e017403b0179d2a017811e102817e13898f61058092000801600e809a129812e01a813e2868cf603e8b327a6826613983aa078823629b803e53182d2040412f2ae838e0e9940100ec05e005811e102817e0ff89467f0888221e872200e806a2ae83863cb835d00ec05e047840a05f809200080160e584e263d952628a89467f0974a6358266))) (q (q (ReplayFast.packedGroup 6 0x26e8b5252080ce24482de23440570c8829900ac08a0c8802a02280f601580a900ac02a04680a2169800e02e80cd046c11a0c88089046c11a0c1402b02283220c1802a028811b02282fe17a88e2046830d02ac2f6022402b00a80f6022824242c90ae015c2da181819900ac08a0c5811e16a80aa022802a05480560c8c24242c405706280550c5c202033430f2e380890c1d0d20908089030c0c201643031c880590bfc1da03342f709090ad0a8d192016422b0bd829621282a100ec03a08a42fb00e9a6104bc03a04b41ab00e81a9034c03a03441a300e81a100ac03a00a408b00e80890bdc03a11442f300e83210bbc03a77241c700e81c5059c03a059406300e8061027c03a027406f00e806d01ec03a01e407300e80710bac03a29a42e700e85c90b8c03a18842df00e9a7d0b6c03a84f404f00e804d0b5c03a3a742d300e97050b1c03a5e242bf00e94f50aec03a5de42b300e969d0abc03a50442ab00e97850a9c03a5bc42a300e97810a7c03a402429b00e919d0a5c03a46d429300e97950a3c03a5e3428700e96a10a0c03a4bc426b00e972d099c03a505426300e91b9097c03a5e9425b00e973108dc03a4bd422300e96f9087c03a5e8421700e9341084c03a53f420b00e9509081c03a4bb41fb00e92fd07cc03a4b241e700e9301078c03a5ce41df00e9729072c03a4b641a700e8fd9067c03a5a9419300e902d062c03a19b418700e9cb1060c03a591417f00e965105ec03a596417700e92a505cc03a598416b00e9421057c03a507414f00e93d9052c03a506413f00e93f504cc03a4e6412300e9425041c03a4ed40fb00e923503dc03a19a40ef00e96b1038c03a5c040db00e97a9035c03a5cf40c7036805901ac0d601a82424ef80024ec85f20dd406b01a80d62e3801a0088242092879e03193c648a93c207580ed01ac0d6006802206b880601a86e6090824a24d80764f180c7076922901dc8da789406b24d80d609282421e68b8e01a801a06b922a01d93b222980924f4406b1ef879e006800e48a93ce4ec81da07580c601a93c6000827603885f2243a22e064834d035c03a03593b5038c02201688721c18469035c03a84f801a008823a4ae81da07596a6035969e03896a203bd7ba7ae8059038c03a08e92ba07696a6236801a00881ae035969e2458d4e344a21a0ea40d700ea13e08e92ba075801a008804e5ab8912003801e07c9c9e035a22e2348b9611c40d700e823a4ae800e84f80c6006802201396ae075801e07c971a52d81da06b805a7a9883e2769ded028c03a72d409b0388059020cf2a016c03a0268082028805a4fe8312777939e2bf8379026c0820269435028c0a2020943d026c05a092805a09c824e09090ba48e80d607581da24c88da61c97d2081881a7a98099035c1da50c40a3016824a02093ba020923a01680a250e803a4fe8bae0168106181866a06693dd020c242016c03a0169772503823e46c804e00180220c4972617d9699016c03a03590027609776503808208f81fa082829a46c805a152969a0c48ee65c940d702081da0358d5227b803a076976a24c814a22540d700e976e008976a5f496ee5739eaa8ad40a309088ee4fe811a4ee409b50b803a0909765020c03a0a7406b0068121016c24200e96da00e8082026804e01a803a01682423ee405b090803a0168b325be405b00e808219a809e016809a0288fca08e81e64b296f6244811601f814d028dc620258019026c03a0018022035809717d8311020c03a024808200180220c4a24a17c8fba067409300ea0c5020c03a013806b0909701016c03a0909705015c5ee15c9c29014c26209a808d008c0220dd80220f79d2a023402309c803a0088056016816a01a8bf200181ae014803a0d781a901ac03a088805b01580227a68b2a104800e04e806a0b1405700e80ee003805a00e80224ca805606981a9016c03a080823a05e81a9015cb2a04e89fa0b187263cb402300e805a015827200880825e8402300e8022015a23a016870609c816a2fc80f606a941e08f811605c81ae47080ae0d1809a07283ae085a256710405b0248bf2016409300e82720158221016c03a07681a9015c03a09c8022024805a5a7809a01581a1024c03a00882725a6809a015829d016c03a0088b3209c805a5a9809a0159846506405b00e802203a82727a68a664fa96a2026822a015c00e7a689120578195008c03a00880d600380fa4ca80062ca813a258805614b8882025805a08d867e2308542181821e00e8182116a145016c03a4ca8b2a0088f6a1698ba20258056220852e03e800e04e8b5603580060168092027813d016c03a4ca8b32015802203e800e2ca813a1698096220852e27f809e016409700e932a00880fa0038b2a04e803a2588b2a003866a62282661698095015c0fa0158021016c03a1c19c926f99c8e2b5829203d405700e932a2cc800e2ca813a05f89620e780560a181e1008c03a00380fa4ca8c6e0169d260088b2a2cc813a2d58176) (ReplayFast.packedGroup 6 0x3e8936081831a07e803e0a08b3208d97d27ae8d4e054804500fc02a24d879a0ac403700a800605e807678a9eba1b9817203980be014402f00a8bae00b80960818202010931e7f38d5227b823a1dd814900bc02a01080060068baa0208036018864a01c8b5a23982067f380767ae8d4e1b9811a00b82660a8821a00f8246016403700a80420068baa001820623c9fce08e8d4e0529d6a00b9eba2ef8266299824600d408308e82d5019c23a05340430918bae003820e006818a0288b3201087fa00a8bae028820224d831a03340432eb8096044815603c9c9900ac02a02080660a68006010826208b81da00680a609a81d604582ce09d80ae094971a0409cd20a582e608c4067020804202e80ca07181da02687fa0bc8065032c08208e826102ec1ce00a809b020800607680a678a82ee09440430108083092808202981da09081c1020c08209389320268242070829e09f825604581ba02b97fe7348259026c2420208272070827e0c7825a06e857a06c82c60748026072408302084f609c824200a81da02480a6096962206e40830068272090829e2ea9dea3738cd205881b9019c1b60a2404308f826100dc152020403300d801600c83ce00684e27084033015801600d816e00c835673c83b500dc18205180b20154033051803267e806601580ca00740337129c7e65e9bee00580366aca21e00c84f209e403765e9bee00580d275280427289ba600d83e630b8cb675382ca11e405303680520478b2a02e4027039809a009413f04f81a9035c1aa0358199027c09e06a41a303581a100ac0d600a42f320681a9063c18e06a415b05681a9043c10e06a41ff07f81a90bac7ca06a402f00b81a90b9c50e06a415705581a90b7c81206a42db32881a90b1ceba06a42bf31481a90aee21a06a42b75ba81a90acc8a606a42af4ad81a90aaddaa06a40f303c81a90a9c9d606a429f035944d0a6c0d60b1429703582bd0a2c0d60ae427f03593e109ac0d60ac40a703580a5098c0d60ab425b0359449095c0d63aa425303582a908cc0d60a9422f035829d08ac80606a420720c81a9078c83a06a41df2ba81a9074c9d206a41cf20f81a9072c0d64d241c70358205070c0d648f41bf29c81a906ec0d64ef417f11781a904ecbf206a4103035817d036cb2a04e80d9030c11a03080d2040400b002805506dc0d60c080e603181d606841a708f824603e41030408136014413f2ad813d066cab6802409f2ad809d063cab62e0415b2ad97d5055cab60ba40f32ad8aa902cc0b203c413f2698b81044c73205087e903fc0060948001004c0122a68111037caae118805e2f540d3035839502ec00e036403700d865d027c0d6056400b0378009016c3020548059013c5a608c401b006824a013801b027801a09380d102ac0de022409f072824e0068155013c23a04f401b00181da02793b204f93fe00693d602e8016734940678a87fa00280aa05b804e3ae933d02ec00e069409f09081d600381da001825a06980d60779eba09d8116039813603f81a21fe9e2a01d81e21b997b2014401b05581da006824200193b24ff9622501401b09381d600381da13d800609093fe00680922368932013809e502801e02e8b4a02b933e4e5818e29b81267ce87fa06641af10e805506ac01a01341a702b8115068c716016415b0568879002c1d2002419b0708009054c15200240df0378009031c0c6002419706d8009060c1ba00240cb032800905bc3ae00240b302c8009050c14200240af02b800902ac0aa00240bb16e80b9058c60e073407724c8075004c016004415f00583f5016c78601641532178059037c0de016413b27e805902fc0be01641371ca8059047c726016411b242805903fc00e0ca40db0058139013c11a01381620e3404f06a80fe047811a0bb80da001804d03fc11a05680fd047c242046d40205781ae17b8001044c0160d1410b04d816e0c28111040ca1201640d70058375013c04e00240472029d6a2ef8bba29988b2732822d008c91209da1ba007401b0c480170019d2a0f78015001c02205480220c48022294801a00185f60408b3209c82b6002825a06080d6077893204288361ec805a011826a1e687ae1134103001802204681020088096046811e39d8255054c0aa0958119047c1a62fe8ff5025c11a001802202581020b94097046800617c8095046c31200840ff08f8009039c90e01640cf05a823a07e40b708e828102ac0aa02883d206284ae0dc827d028c0a20bc81c502ac00e39d40a303f80b607140531e3805900ac05200a40972fe94f9023c17608e8131015dd260158429022c1be0398009015c3720e8405309281a100ad23e0908205002c2da0038056014800a0018096008400b02280a20c5811e07685ea6d589ee354800a0a588e200a9e2a855822a0a28261014c00e01585ee001808a028831604781da17a800a00a824278a90be20c8802432828a430400b0c5811e01481160dd800a0f7921e023408b00a9e9a0038196)) (q (ReplayFast.packedGroup 5 0x68022007807e02b9cd202480f61818b860b44027001802a006800a0099e9a03a815a622820600e809e2ab9c2100ec02a015800a00980ea7a6818e081948200c804e017402700a8022015802600e81e60769eba097403b008823a0484027008819200280c2009820e097402700a82067354013008812d002c01a00a8026005803a004800a00f89360b6843a051823e02c808a050801e012842900fc02600e802a24d81ae0b64027009802200f804305981e500fc02a00e813a08188ee7f38d5a3648012009800a057803e88980de2998a9a08e81de09b817605f8152708403f00a8206004800a08f815273c805e03f402700f8012009800900fc02a081800600e89366aa8d520088042076803e097404300a8206001803a24d9aaa354803e01081da00a8012081800600e89366aa8d4e32f82227d7819d010c02a00e8012001820624d9aaa354803e0028b6a00381da08f811668581421cc808602287f6084843a29981fd00fc12a00a403b00a8006033803a0769eba087403b00280120338027039830208f81da05480c607581a1004c16a00a800600280220b58122081802603e9e660048149009c0260768149009c02a001820678a400b002801a0b8802600e80ce00f806607c403f00a820600189366aa8d4e3448cbe2d0803e0ae808d00fc0fa07a8105009c02a002801a0b8820624d800608081da075800e007803600f9aaa0098d4e32f8d120109e2a052404300a9f5e0ae828500fc02a002816a038829207b82bd009c02a08181f20769e2a088400b00a803e009800a081893600181860239aaa7a482b900fc02602d800b099802a009800608a80fa05a89366aa80163538d563448d46069800a03581320ad81be04988aa043821605b80a9002c01603e813200a822a00189366aa8d563518d4e344879a06f82ea22a800a043802f05b82f9009c02a00b826600f822a0768026052800605a821604197d20a985823db403f00b8266076814a11d802900bc02a0018936076802e0aa8d4e344803e0b79eba05e403f00a828e770829100bc23e07d81d603980c6089802600381da007805604d836206881961a4402300b803e008823e03e403f076802a006800600881e200f97d23539d6a0ab823e04c403f08f8149008c02a006804207681d6003827600780ae01e804624d82060c6803e087828e7338b920084047010800e075801e076800600a800e00682065f480363539d6a0ab404300a80060068baa00b806e) (ReplayFast.packedGroup 2 0x6800201a85ee002803e0048005002c1a6001c0260088006002801605b803e082400b0018026005802d001c02a0018206003801600780260029e9a03a82c20f5813e00c8109007c022010400f00a81d600381da0818022007803e00d803a03b403f0bb800900ec2ca075800a244800e))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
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
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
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
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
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
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2451:=zu 47 0 [45,63,15] (by decide)
  have Z2454:=zu 47 0 [43,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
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
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3337:=m.conC 10 (by decide)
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
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3543:=zb 22 5 (by decide)
  intro h16 h48 h70 h78 h79 h87 h90 h94 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u112 := (R u48 (m.sepC 47 (by decide)) 48)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u77 := (R (R (R (R u78 (R (zl 13 1 [12,15,5,29,45] (by decide)) u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R (zl 13 1 [15,9,5,29,45] (by decide)) u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 (zu 44 1 [46,12] (by decide)) 77) 109)
  have u105 := (R u109 (R u77 (zu 44 1 [40,12] (by decide)) 77) 109)
  have u101 := (R u109 (R u77 (zu 44 1 [36,12] (by decide)) 77) 109)
  have u125 := (R u109 (R u77 (zu 44 1 [60,12] (by decide)) 77) 109)
  have u122 := (R (R u126 (R (R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110) u125 125) 126) u128 128)
  have u73 := (R u77 (R u74 (R u65 (zu 8 1 [9,12,0] (by decide)) 65) 74) 77)
  have u10 := (R u74 (m.sepC 9 (by decide)) 74)
  have u13 := (R u77 (m.sepC 12 (by decide)) 77)
  have u69 := (R u109 (R u78 (R u77 (zu 12 1 [13,4,44] (by decide)) 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 (zu 12 1 [13,28,44] (by decide)) 77) 78) 109)
  have u114 := (R u122 (R u118 (R u113 (zu 49 1 [48,53,57] (by decide)) 113) 118) 122)
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u58 := (R u122 (m.sepC 57 (by decide)) 122)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27659 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [31,35] [16] 1 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1158,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u79 79) u93 93),Z1158,Z1158⟩,⟨(R u48 Z2051 48),(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z3318,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,19,59] [] 0 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1381,(zp true [19,31,55] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 35 2 (by decide))⟩,⟨⟨Z565,(zp true [7,38,62] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R (R Z1542 u14 14) u62 62),(zp true [21,38,55] [] 0 0 (by decide)),(R (R Z1542 u14 14) u62 62),(R (R Z1542 u14 14) u62 62)⟩,⟨Z2664,(zp false [17,18,23] [] 0 0 (by decide)),Z2664,Z2664⟩,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90)⟩,⟨⟨Z1003,(zp true [11,31,62] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1775,(zp true [26,31,59] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨Z2872,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z2872,Z2872⟩,(zp true [19,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [35,55] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1203,(R (zp true [14,37,41] [] 0 0 (by decide)) u79 79),Z1203,Z1203⟩,⟨(R u48 Z2067 48),(zp false [3,18,23] [] 0 0 (by decide)),(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z3437,(zp false [27,33,51] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z333,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z333,Z333⟩,⟨Z1411,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1411,Z1411⟩,⟨(R u48 (R u16 Z2454 16) 48),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R u48 (R u16 Z2454 16) 48),(R u48 (R u16 Z2454 16) 48)⟩,(zb 42 4 (by decide))⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R (zp true [11,14,38] [] 0 0 (by decide)) u79 79),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1586,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1586,Z1586⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [17,20,63] [] 0 0 (by decide)) u128 128),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zp true [11,21] [16] 1 0 (by decide))⟩,⟨⟨Z1024,(R (zp true [14,19,31] [] 0 0 (by decide)) u79 79),Z1024,Z1024⟩,⟨Z1849,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z1849,Z1849⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,23,24] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩,(zp true [21,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1224,(zp true [19,21,35] [] 0 0 (by decide)),Z1224,Z1224⟩,⟨(R Z2101 u112 112),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z3506,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z363,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z363,Z363⟩,⟨Z1428,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1428,Z1428⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨Z907,(zp true [11,21,31] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R u16 Z1628 16),(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2813,(R (zp false [17,27,63] [] 0 0 (by decide)) u128 128),Z2813,Z2813⟩,(R (R (zp true [14,22] [32] 0 1 (by decide)) u79 79) u87 87)⟩,⟨⟨Z1040,(R (zp true [14,21,55] [] 0 0 (by decide)) u79 79),Z1040,Z1040⟩,⟨Z1884,(zp true [31,37,55] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R Z3075 u58 58),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z3075 u58 58),(R Z3075 u58 58)⟩,(R (zp true [22,59] [16] 1 0 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z177,(R (zp true [7,14,38] [] 0 0 (by decide)) u79 79),Z177,Z177⟩,⟨(R Z1251 u87 87),(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 26 1 (by decide))⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [7,31,55] [] 0 0 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1461 u90 90),(zp true [21,31,37] [] 0 0 (by decide)),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(m.conC 7 (by decide))⟩,⟨⟨Z986,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z986,Z986⟩,⟨Z1647,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),Z1647,Z1647⟩,⟨Z2847,(zp false [18,20,24] [] 0 0 (by decide)),Z2847,Z2847⟩,(R (zp true [14,55] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1107,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u79 79) u90 90),Z1107,Z1107⟩,⟨Z2003,(zp true [35,38,55] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨(R Z3236 u47 47),(zp false [23,27,30] [] 0 0 (by decide)),(R Z3236 u47 47),(R Z3236 u47 47)⟩,(zp true [26,41] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [31,38] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1162,(R (zp true [14,31,37] [] 0 0 (by decide)) u79 79),Z1162,Z1162⟩,⟨Z2055,(zp false [3,6,23] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z3352,(zp false [24,30,39] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R Z269 u14 14),(zp true [7,21,26] [] 0 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1388,(zp true [19,35,55] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u70 70) u128 128),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 38 0 (by decide))⟩,⟨⟨(R u74 Z594 74),(zp true [7,55,59] [] 0 0 (by decide)),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1574,(zp true [21,41,59] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨Z2674,(zp false [17,18,30] [] 0 0 (by decide)),Z2674,Z2674⟩,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨Z1007,(zp true [11,38,55] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨(R Z1781 u114 114),(zp true [26,37,55] [] 0 0 (by decide)),(R Z1781 u114 114),(R Z1781 u114 114)⟩,⟨(R u118 Z2879 118),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u118 Z2879 118),(R u118 Z2879 118)⟩,(R (zp true [21,25] [32] 0 1 (by decide)) u90 90)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [37,55] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1207,(R (zp true [14,38,55] [] 0 0 (by decide)) u79 79),Z1207,Z1207⟩,⟨Z2078,(zp false [3,18,30] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z3464,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨Z1415,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1415,Z1415⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 47 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,14,62] [] 0 0 (by decide)) u79 79),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1590,(R (zp true [22,31,37] [] 0 0 (by decide)) u87 87),Z1590,Z1590⟩,⟨(R u126 (R u118 Z2774 118) 126),(zp false [17,23,39] [] 0 0 (by decide)),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩,(zp true [11,26] [32] 0 1 (by decide))⟩,⟨⟨Z1028,(R (zp true [14,19,55] [] 0 0 (by decide)) u79 79),Z1028,Z1028⟩,⟨Z1862,(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),Z1862,Z1862⟩,⟨bk107.2.2.2.2.1.2,(zp false [20,23,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩,(zp true [21,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [7,11,55] [] 0 0 (by decide)),Z159,Z159⟩,⟨Z1239,(zp true [19,21,62] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨(R Z2177 u10 10),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z3521,(zp false [30,39,51] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨(R u16 Z367 16),(zp true [7,26,55] [] 0 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1433,(zp true [21,26,37] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk49.1.2.1.2.1,(zp false [6,17,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 55 3 (by decide))⟩,⟨⟨(R Z932 u114 114),(zp true [11,21,41] [] 0 0 (by decide)),(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u16 Z1633 16),(R (R (zp true [25,28,55] [] 0 0 (by decide)) u90 90) u93 93),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2821,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2821,Z2821⟩,(R (zp true [14,26] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1065,(R (R (zp true [14,22,26] [] 0 0 (by decide)) u79 79) u87 87),Z1065,Z1065⟩,⟨Z1888,(zp true [31,38,55] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u122 Z3082 122),(zp false [20,30,39] [] 0 0 (by decide)),(R u122 Z3082 122),(R u122 Z3082 122)⟩,(R (R (zp true [25,28] [16] 1 0 (by decide)) u90 90) u93 93)⟩⟩,⟨⟨⟨Z183,(R (zp true [7,14,62] [] 0 0 (by decide)) u79 79),Z183,Z183⟩,⟨Z1267,(zp true [19,26,35] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(zp false [3,39,54] [] 0 0 (by decide)),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(zb 28 1 (by decide))⟩,⟨⟨(R (R Z405 u70 70) u80 80),(zp true [7,35,38] [] 0 0 (by decide)),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1467,(zp true [21,31,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨Z2645,(zp false [6,27,39] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 62 2 (by decide))⟩,⟨⟨Z991,(zp true [11,26,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨Z2857,(R (zp false [18,20,63] [] 0 0 (by decide)) u128 128),Z2857,Z2857⟩,(R (zp true [14,62] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨(R u118 Z1128 118),(R (R (zp true [14,25,62] [] 0 0 (by decide)) u79 79) u90 90),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z2020 u47 47),(zp true [37,38,55] [] 0 0 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,(zp true [26,59] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zp true [31,55] [32] 0 1 (by decide)),Z35,Z35⟩,⟨Z1166,(R (zp true [14,31,59] [] 0 0 (by decide)) u79 79),Z1166,Z1166⟩,⟨Z2059,(zp false [3,17,20] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z3372,(R (zp false [24,39,63] [] 0 0 (by decide)) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R Z273 u14 14),(zp true [7,21,37] [] 0 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1394,(zp true [19,41,55] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 41 0 (by decide))⟩,⟨⟨(R u74 Z607 74),(R (zp true [11,14,21] [] 0 0 (by decide)) u79 79),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1578,(zp true [21,59,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R Z2678 u114 114),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2678 u114 114),(R Z2678 u114 114)⟩,(zp true [7,41] [16] 1 0 (by decide))⟩,⟨⟨Z1016,(zp true [11,55,59] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,59,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u122 bk113.2.2.2.1.2.2 122),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u122 bk113.2.2.2.1.2.2 122),(R u122 bk113.2.2.2.1.2.2 122)⟩,(R (zp true [21,28] [32] 0 1 (by decide)) u93 93)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [55,62] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1212,(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),Z1212,Z1212⟩,⟨Z2085,(zp false [3,20,23] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨Z3491,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1420,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1420,Z1420⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,19,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1605,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1605,Z1605⟩,⟨(R u118 (R Z2783 u114 114) 118),(zp false [17,24,30] [] 0 0 (by decide)),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,(zp true [11,35] [32] 0 1 (by decide))⟩,⟨⟨Z1032,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u79 79) u90 90),Z1032,Z1032⟩,⟨Z1873,(zp true [31,35,37] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,24,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩,(R (R (zp true [22,28] [16] 1 0 (by decide)) u87 87) u93 93)⟩⟩,⟨⟨⟨Z164,(R (zp true [7,14,21] [] 0 0 (by decide)) u79 79),Z164,Z164⟩,⟨Z1243,(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),Z1243,Z1243⟩,⟨(R u122 (R u74 Z2201 74) 122),(zp false [3,27,51] [] 0 0 (by decide)),(R u122 (R u74 Z2201 74) 122),(R u122 (R u74 Z2201 74) 122)⟩,⟨Z3542,(R (zp false [33,39,63] [] 0 0 (by decide)) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1447,(zp true [21,26,59] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 59 0 (by decide))⟩,⟨⟨Z941,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z941,Z941⟩,⟨Z1638,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z1638,Z1638⟩,⟨(R Z2835 u87 87),(zp false [17,30,51] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R (zp true [14,31] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1095,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u79 79) u87 87),Z1095,Z1095⟩,⟨Z1956,(zp true [31,41,59] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u122 Z3094 122),(zp false [20,39,51] [] 0 0 (by decide)),(R u122 Z3094 122),(R u122 Z3094 122)⟩,(R (zp true [25,55] [16] 1 0 (by decide)) u90 90)⟩⟩,⟨⟨⟨Z187,(zp true [7,19,26] [] 0 0 (by decide)),Z187,Z187⟩,⟨(R (R (R Z1305 u73 73) u90 90) u93 93),(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 30 1 (by decide))⟩,⟨⟨(R (R u74 (R Z509 u73 73) 74) u90 90),(zp true [7,35,62] [] 0 0 (by decide)),(R (R u74 (R Z509 u73 73) 74) u90 90),(R (R u74 (R Z509 u73 73) 74) u90 90)⟩,⟨(R Z1487 u13 13),(zp true [21,35,41] [] 0 0 (by decide)),(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨Z2649,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2649,Z2649⟩,(zp true [7,11] [16] 1 0 (by decide))⟩,⟨⟨Z995,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z995,Z995⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2862 u54 54),(zp false [18,23,39] [] 0 0 (by decide)),(R Z2862 u54 54),(R Z2862 u54 54)⟩,(R (zp true [19,25] [16] 1 0 (by decide)) u90 90)⟩,⟨⟨Z1150,(R (zp true [14,26,37] [] 0 0 (by decide)) u79 79),Z1150,Z1150⟩,⟨Z2041,(zp true [37,55,59] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u48 Z3270 48),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u48 Z3270 48),(R u48 Z3270 48)⟩,(R (zp true [28,37] [16] 1 0 (by decide)) u93 93)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [31,62] [32] 0 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1172,(R (zp true [14,35,41] [] 0 0 (by decide)) u79 79),Z1172,Z1172⟩,⟨(R u48 Z2063 48),(zp false [3,17,30] [] 0 0 (by decide)),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z3380,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z320,(zp true [7,21,59] [] 0 0 (by decide)),Z320,Z320⟩,⟨Z1407,(zp true [19,55,62] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u48 bk45.2.2.1.1.2.1 48),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R u48 bk45.2.2.1.1.2.1 48),(R u48 bk45.2.2.1.1.2.1 48)⟩,(zb 41 5 (by decide))⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [11,14,28] [] 0 0 (by decide)) u79 79) u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1582,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u87 87) u90 90),Z1582,Z1582⟩,⟨bk49.2.1.2.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩,(zp true [7,59] [16] 1 0 (by decide))⟩,⟨⟨Z1020,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u79 79) u87 87),Z1020,Z1020⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u126 (R u122 Z2984 122) 126),(R (zp false [18,30,63] [] 0 0 (by decide)) u128 128),(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩,(zp true [21,38] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [7,11,21] [] 0 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1219,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1219,Z1219⟩,⟨(R Z2096 u112 112),(zp false [3,20,54] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z3498,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u94 94) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z359,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z359,Z359⟩,⟨Z1424,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1424,Z1424⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 51 1 (by decide))⟩,⟨⟨Z883,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z883,Z883⟩,⟨(R (R Z1623 u79 79) u87 87),(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨Z2797,(zp false [17,27,30] [] 0 0 (by decide)),Z2797,Z2797⟩,(zp true [11,59] [32] 0 1 (by decide))⟩,⟨⟨Z1036,(R (zp true [14,21,35] [] 0 0 (by decide)) u79 79),Z1036,Z1036⟩,⟨Z1879,(zp true [31,35,59] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z3052,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z173,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u79 79) u93 93),Z173,Z173⟩,⟨Z1247,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1247,Z1247⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 23 2 (by decide))⟩,⟨⟨Z386,(zp true [7,31,35] [] 0 0 (by decide)),Z386,Z386⟩,⟨Z1457,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),Z1457,Z1457⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 59 3 (by decide))⟩,⟨⟨Z971,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z971,Z971⟩,⟨(R u16 Z1642 16),(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2839 u87 87),(R (zp false [17,39,63] [] 0 0 (by decide)) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (zp true [14,38] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1100,(R (R (R (zp true [14,25,28] [] 0 0 (by decide)) u79 79) u90 90) u93 93),Z1100,Z1100⟩,⟨(R Z1969 u54 54),(zp true [31,59,62] [] 0 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z3220,(zp false [23,24,30] [] 0 0 (by decide)),Z3220,Z3220⟩,(R (zp true [25,62] [16] 1 0 (by decide)) u90 90)⟩⟩,⟨⟨⟨Z191,(zp true [7,19,37] [] 0 0 (by decide)),Z191,Z191⟩,⟨Z1318,(zp true [19,31,35] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨(R u48 bk43.2.1.2.2.1.2 48),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R u48 bk43.2.1.2.2.1.2 48),(R u48 bk43.2.1.2.2.1.2 48)⟩,(m.conC 11 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,37,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1521,(zp true [21,37,41] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨Z2654,(zp false [6,30,51] [] 0 0 (by decide)),Z2654,Z2654⟩,(zp true [7,21] [16] 1 0 (by decide))⟩,⟨⟨Z999,(zp true [11,31,38] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1746,(zp true [26,31,37] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨(R Z2866 u54 54),(zp false [18,24,30] [] 0 0 (by decide)),(R Z2866 u54 54),(R Z2866 u54 54)⟩,(zp true [19,31] [32] 0 1 (by decide))⟩,⟨⟨Z1154,(R (zp true [14,26,62] [] 0 0 (by decide)) u79 79),Z1154,Z1154⟩,⟨(R Z2047 u111 111),(R (R (zp false [29,63] [40] 0 0 (by decide)) u94 94) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u48 Z3281 48),(zp false [24,27,30] [] 0 0 (by decide)),(R u48 Z3281 48),(R u48 Z3281 48)⟩,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [31,35] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1159,(R (R (zp true [14,28,59] [] 0 0 (by decide)) u79 79) u93 93),Z1159,Z1159⟩,⟨Z2052,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2052,Z2052⟩,⟨Z3320,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,19,62] [] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1382,(zp true [19,31,59] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 37 0 (by decide))⟩,⟨⟨(R u16 Z582 16),(zp true [7,41,55] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1543 u14 14) u62 62),(zp true [21,38,59] [] 0 0 (by decide)),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨Z2671,(zp false [17,18,24] [] 0 0 (by decide)),Z2671,Z2671⟩,(zp true [7,26] [16] 1 0 (by decide))⟩,⟨⟨Z1004,(zp true [11,35,55] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R Z1778 u114 114),(zp true [26,31,62] [] 0 0 (by decide)),(R Z1778 u114 114),(R Z1778 u114 114)⟩,⟨Z2873,(zp false [18,27,39] [] 0 0 (by decide)),Z2873,Z2873⟩,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [37,38] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1204,(R (zp true [14,37,55] [] 0 0 (by decide)) u79 79),Z1204,Z1204⟩,⟨Z2068,(zp false [3,18,24] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨Z3460,(zp false [27,39,51] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨Z1412,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1412,Z1412⟩,⟨(R u48 (R u16 Z2455 16) 48),(R (R (zp false [5,20,63] [] 0 0 (by decide)) u70 70) u128 128),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,(zb 44 0 (by decide))⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R (zp true [11,14,41] [] 0 0 (by decide)) u79 79),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1587,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93),Z1587,Z1587⟩,⟨(R u126 (R u118 Z2762 118) 126),(zp false [17,23,27] [] 0 0 (by decide)),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩,(zp true [11,21] [32] 0 1 (by decide))⟩,⟨⟨Z1025,(R (zp true [14,19,35] [] 0 0 (by decide)) u79 79),Z1025,Z1025⟩,⟨Z1850,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),Z1850,Z1850⟩,⟨bk43.2.2.2.1.1,(zp false [20,23,27] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩,(zp true [21,59] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [7,11,31] [] 0 0 (by decide)),Z139,Z139⟩,⟨Z1226,(zp true [19,21,41] [] 0 0 (by decide)),Z1226,Z1226⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,23,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3512,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u94 94) u128 128),Z3512,Z3512⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1429,(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),Z1429,Z1429⟩,⟨bk113.1.1.1.1.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 54 5 (by decide))⟩,⟨⟨Z921,(zp true [11,21,35] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1629,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z1629,Z1629⟩,⟨Z2815,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2815,Z2815⟩,(R (R (zp true [14,25] [16] 1 0 (by decide)) u79 79) u90 90)⟩,⟨⟨Z1041,(R (zp true [14,21,59] [] 0 0 (by decide)) u79 79),Z1041,Z1041⟩,⟨Z1885,(zp true [31,37,59] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R Z3076 u58 58),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z3076 u58 58),(R Z3076 u58 58)⟩,(R (zp true [22,62] [16] 1 0 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z178,(R (zp true [7,14,41] [] 0 0 (by decide)) u79 79),Z178,Z178⟩,⟨(R Z1252 u87 87),(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨(R Z402 u70 70),(zp true [7,31,59] [] 0 0 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R Z1462 u90 90),(zp true [21,31,38] [] 0 0 (by decide)),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,24,27] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 62 0 (by decide))⟩,⟨⟨(R Z988 u87 87),(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1656,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),Z1656,Z1656⟩,⟨Z2848,(zp false [18,20,27] [] 0 0 (by decide)),Z2848,Z2848⟩,(R (zp true [14,59] [16] 1 0 (by decide)) u79 79)⟩,⟨⟨Z1109,(R (R (zp true [14,25,41] [] 0 0 (by decide)) u79 79) u90 90),Z1109,Z1109⟩,⟨Z2006,(zp true [35,41,55] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z3237 u47 47),(zp false [23,27,39] [] 0 0 (by decide)),(R Z3237 u47 47),(R Z3237 u47 47)⟩,(zp true [26,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [31,41] [16] 1 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1163,(R (zp true [14,31,38] [] 0 0 (by decide)) u79 79),Z1163,Z1163⟩,⟨Z2056,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2056,Z2056⟩,⟨Z3353,(zp false [24,30,51] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z270,(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),Z270,Z270⟩,⟨Z1391,(zp true [19,35,59] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 38 1 (by decide))⟩,⟨⟨Z599,(zp true [7,55,62] [] 0 0 (by decide)),Z599,Z599⟩,⟨Z1575,(zp true [21,41,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R Z2675 u114 114),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2675 u114 114),(R Z2675 u114 114)⟩,(zp true [7,31] [16] 1 0 (by decide))⟩,⟨⟨Z1008,(zp true [11,38,62] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R Z1782 u114 114),(zp true [26,41,55] [] 0 0 (by decide)),(R Z1782 u114 114),(R Z1782 u114 114)⟩,⟨(R u118 Z2882 118),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u118 Z2882 118),(R u118 Z2882 118)⟩,(zp true [21,26] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [41,55] [16] 1 0 (by decide)),Z88,Z88⟩,⟨Z1208,(R (zp true [14,41,55] [] 0 0 (by decide)) u79 79),Z1208,Z1208⟩,⟨Z2079,(zp false [3,18,39] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z3465,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨Z1416,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1416,Z1416⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u128 128),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 47 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,19,21] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1591,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1591,Z1591⟩,⟨(R u126 (R u118 Z2775 118) 126),(zp false [17,23,51] [] 0 0 (by decide)),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93)⟩,⟨⟨Z1029,(R (zp true [14,19,59] [] 0 0 (by decide)) u79 79),Z1029,Z1029⟩,⟨Z1866,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),Z1866,Z1866⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [20,23,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩,(R (R (zp true [22,25] [16] 1 0 (by decide)) u87 87) u90 90)⟩⟩,⟨⟨⟨Z160,(zp true [7,11,59] [] 0 0 (by decide)),Z160,Z160⟩,⟨Z1240,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1240,Z1240⟩,⟨(R (R Z2178 u10 10) u58 58),(zp false [3,24,51] [] 0 0 (by decide)),(R (R Z2178 u10 10) u58 58),(R (R Z2178 u10 10) u58 58)⟩,⟨Z3524,(R (zp false [30,39,63] [] 0 0 (by decide)) u128 128),Z3524,Z3524⟩⟩,⟨⟨(R u16 Z368 16),(zp true [7,26,59] [] 0 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1444,(zp true [21,26,38] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [6,17,63] [] 0 0 (by decide)) u128 128),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(m.conC 9 (by decide))⟩,⟨⟨(R (R Z933 u90 90) u114 114),(zp true [11,21,55] [] 0 0 (by decide)),(R (R Z933 u90 90) u114 114),(R (R Z933 u90 90) u114 114)⟩,⟨Z1634,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u90 90) u93 93),Z1634,Z1634⟩,⟨Z2827,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2827,Z2827⟩,(R (R (zp true [14,28] [16] 1 0 (by decide)) u79 79) u93 93)⟩,⟨⟨Z1067,(R (R (R (zp true [14,22,28] [] 0 0 (by decide)) u79 79) u87 87) u93 93),Z1067,Z1067⟩,⟨Z1889,(zp true [31,38,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z3087,(zp false [20,30,54] [] 0 0 (by decide)),Z3087,Z3087⟩,(R (zp true [25,31] [16] 1 0 (by decide)) u90 90)⟩⟩,⟨⟨⟨Z184,(zp true [7,19,21] [] 0 0 (by decide)),Z184,Z184⟩,⟨Z1276,(zp true [19,26,41] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2242,(R (zp false [3,39,63] [] 0 0 (by decide)) u128 128),Z2242,Z2242⟩,(zb 28 5 (by decide))⟩,⟨⟨(R u78 (R u74 Z496 74) 78),(zp true [7,35,41] [] 0 0 (by decide)),(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨Z1468,(zp true [21,31,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨Z2646,(R (zp false [6,27,63] [] 0 0 (by decide)) u128 128),Z2646,Z2646⟩,(zb 62 3 (by decide))⟩,⟨⟨Z992,(zp true [11,26,62] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨Z2858,(zp false [18,23,24] [] 0 0 (by decide)),Z2858,Z2858⟩,(zp true [19,21] [16] 1 0 (by decide))⟩,⟨⟨(R u118 Z1134 118),(R (R (zp true [14,26,28] [] 0 0 (by decide)) u79 79) u93 93),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2021 u47 47),(zp true [37,41,55] [] 0 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,(zp true [26,59] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [31,59] [16] 1 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1167,(R (zp true [14,31,62] [] 0 0 (by decide)) u79 79),Z1167,Z1167⟩,⟨(R u48 Z2060 48),(zp false [3,17,23] [] 0 0 (by decide)),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z3373,(R (zp false [24,54,63] [] 0 0 (by decide)) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z300,(zp true [7,21,38] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1395,(zp true [19,41,59] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 41 1 (by decide))⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [11,14,22] [] 0 0 (by decide)) u79 79) u87 87),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1579,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),Z1579,Z1579⟩,⟨(R Z2680 u114 114),(zp false [17,20,24] [] 0 0 (by decide)),(R Z2680 u114 114),(R Z2680 u114 114)⟩,(zp true [7,41] [32] 0 1 (by decide))⟩,⟨⟨Z1017,(zp true [11,55,62] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u122 bk113.2.2.2.1.2.1 122),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u122 bk113.2.2.2.1.2.1 122),(R u122 bk113.2.2.2.1.2.1 122)⟩,(zp true [21,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [59,62] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1213,(R (zp true [14,55,62] [] 0 0 (by decide)) u79 79),Z1213,Z1213⟩,⟨Z2088,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2088,Z2088⟩,⟨Z3493,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩,⟨⟨Z356,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z356,Z356⟩,⟨Z1421,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1421,Z1421⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 47 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,19,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨Z2787,(zp false [17,24,54] [] 0 0 (by decide)),Z2787,Z2787⟩,(zp true [11,37] [32] 0 1 (by decide))⟩,⟨⟨Z1033,(R (zp true [14,21,26] [] 0 0 (by decide)) u79 79),Z1033,Z1033⟩,⟨Z1875,(zp true [31,35,38] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk107.2.2.2.2.2.2,(zp false [20,24,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z166,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u79 79) u87 87),Z166,Z166⟩,⟨Z1244,(R (zp true [19,22,41] [] 0 0 (by decide)) u87 87),Z1244,Z1244⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,27,63] [] 0 0 (by decide)) u128 128),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3543,(zp false [39,51,54] [] 0 0 (by decide)),Z3543,Z3543⟩⟩,⟨⟨Z372,(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),Z372,Z372⟩,⟨Z1448,(zp true [21,26,62] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,18,63] [] 0 0 (by decide)) u128 128),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 59 1 (by decide))⟩,⟨⟨Z959,(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),Z959,Z959⟩,⟨(R u16 Z1639 16),(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2836 u87 87),(zp false [17,30,54] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1096,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u79 79) u87 87),Z1096,Z1096⟩,⟨(R Z1964 u54 54),(zp true [31,41,62] [] 0 0 (by decide)),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R Z3103 u128 128),(R (zp false [20,39,63] [] 0 0 (by decide)) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90)⟩⟩,⟨⟨⟨Z188,(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),Z188,Z188⟩,⟨Z1308,(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),Z1308,Z1308⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z512,(zp true [7,37,38] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R Z1489 u13 13),(zp true [21,35,55] [] 0 0 (by decide)),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2650,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2650,Z2650⟩,(zp true [7,11] [32] 0 1 (by decide))⟩,⟨⟨Z996,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z996,Z996⟩,⟨Z1731,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1731,Z1731⟩,⟨(R Z2863 u54 54),(zp false [18,23,51] [] 0 0 (by decide)),(R Z2863 u54 54),(R Z2863 u54 54)⟩,(zp true [19,26] [16] 1 0 (by decide))⟩,⟨⟨Z1151,(R (zp true [14,26,41] [] 0 0 (by decide)) u79 79),Z1151,Z1151⟩,⟨(R (R Z2043 u101 101) u111 111),(zp true [37,55,62] [] 0 0 (by decide)),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z3271,(zp false [23,30,39] [] 0 0 (by decide)),Z3271,Z3271⟩,(R (zp true [28,41] [16] 1 0 (by decide)) u93 93)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.1,(zp true [35,37] [32] 0 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1173,(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),Z1173,Z1173⟩,⟨(R u48 Z2064 48),(zp false [3,17,39] [] 0 0 (by decide)),(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨Z3382,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3382,Z3382⟩⟩,⟨⟨Z321,(zp true [7,21,62] [] 0 0 (by decide)),Z321,Z321⟩,⟨Z1408,(zp true [19,59,62] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨(R u48 bk45.2.2.1.1.1 48),(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),(R u48 bk45.2.2.1.1.1 48),(R u48 bk45.2.2.1.1.1 48)⟩,(zb 42 0 (by decide))⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,14,31] [] 0 0 (by decide)) u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1583,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u87 87) u90 90),Z1583,Z1583⟩,⟨bk49.2.1.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zp true [7,62] [16] 1 0 (by decide))⟩,⟨⟨Z1021,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u79 79) u90 90),Z1021,Z1021⟩,⟨bk107.1.2.1.1.1,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u122 (R (R Z2996 u90 90) u114 114) 122),(zp false [18,39,51] [] 0 0 (by decide)),(R u122 (R (R Z2996 u90 90) u114 114) 122),(R u122 (R (R Z2996 u90 90) u114 114) 122)⟩,(zp true [21,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1220,(zp true [19,21,26] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨(R Z2097 u112 112),(zp false [3,23,27] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z3500,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩,⟨⟨Z360,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z360,Z360⟩,⟨Z1425,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1425,Z1425⟩,⟨bk113.1.1.2.2.2.2,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94) u128 128),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 51 2 (by decide))⟩,⟨⟨Z894,(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),Z894,Z894⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨Z2807,(zp false [17,27,39] [] 0 0 (by decide)),Z2807,Z2807⟩,(R (zp true [14,19] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1037,(R (zp true [14,21,37] [] 0 0 (by decide)) u79 79),Z1037,Z1037⟩,⟨Z1880,(zp true [31,35,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z3070,(R (zp false [20,27,63] [] 0 0 (by decide)) u128 128),Z3070,Z3070⟩,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z174,(R (zp true [7,14,31] [] 0 0 (by decide)) u79 79),Z174,Z174⟩,⟨(R Z1248 u87 87),(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(zb 23 4 (by decide))⟩,⟨⟨Z389,(zp true [7,31,37] [] 0 0 (by decide)),Z389,Z389⟩,⟨Z1458,(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93),Z1458,Z1458⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,20,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 59 4 (by decide))⟩,⟨⟨(R Z983 u87 87),(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1643,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z1643,Z1643⟩,⟨Z2840,(R (zp false [17,51,63] [] 0 0 (by decide)) u128 128),Z2840,Z2840⟩,(R (zp true [14,41] [16] 1 0 (by decide)) u79 79)⟩,⟨⟨Z1101,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u79 79) u90 90),Z1101,Z1101⟩,⟨(R u118 Z1981 118),(zp true [35,37,38] [] 0 0 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R Z3232 u47 47),(zp false [23,24,51] [] 0 0 (by decide)),(R Z3232 u47 47),(R Z3232 u47 47)⟩,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93)⟩⟩,⟨⟨⟨Z192,(zp true [7,19,38] [] 0 0 (by decide)),Z192,Z192⟩,⟨Z1360,(zp true [19,31,37] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,37,62] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1524,(zp true [21,37,55] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨Z2659,(zp false [6,39,51] [] 0 0 (by decide)),Z2659,Z2659⟩,(zp true [7,21] [32] 0 1 (by decide))⟩,⟨⟨Z1000,(zp true [11,31,41] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1754,(zp true [26,31,38] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R u118 Z2867 118),(zp false [18,24,39] [] 0 0 (by decide)),(R u118 Z2867 118),(R u118 Z2867 118)⟩,(zp true [19,55] [16] 1 0 (by decide))⟩,⟨⟨Z1155,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u79 79) u93 93),Z1155,Z1155⟩,⟨(R (R Z2048 u101 101) u111 111),(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z3282,(zp false [24,27,39] [] 0 0 (by decide)),Z3282,Z3282⟩,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [31,37] [16] 1 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1160,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u79 79) u93 93),Z1160,Z1160⟩,⟨Z2053,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u70 70) u128 128),Z2053,Z2053⟩,⟨Z3322,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z263,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z263,Z263⟩,⟨Z1383,(zp true [19,31,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 37 1 (by decide))⟩,⟨⟨(R Z589 u10 10),(zp true [7,41,59] [] 0 0 (by decide)),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1572,(zp true [21,38,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨Z2672,(zp false [17,18,27] [] 0 0 (by decide)),Z2672,Z2672⟩,(zp true [7,26] [32] 0 1 (by decide))⟩,⟨⟨Z1005,(zp true [11,37,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1779,(zp true [26,35,55] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2876,(zp false [18,27,51] [] 0 0 (by decide)),Z2876,Z2876⟩,(R (zp true [21,22] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨(R u74 bk65.1.2.2.1.2.2 74),(zp true [37,41] [16] 1 0 (by decide)),(R u74 bk65.1.2.2.1.2.2 74),(R u74 bk65.1.2.2.1.2.2 74)⟩,⟨Z1205,(R (zp true [14,37,59] [] 0 0 (by decide)) u79 79),Z1205,Z1205⟩,⟨(R u48 Z2069 48),(zp false [3,18,27] [] 0 0 (by decide)),(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨Z3462,(R (zp false [27,39,63] [] 0 0 (by decide)) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,⟨Z1413,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1413,Z1413⟩,⟨(R u48 (R Z2456 u47 47) 48),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R (zp true [11,14,55] [] 0 0 (by decide)) u79 79),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1588,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),Z1588,Z1588⟩,⟨(R u126 (R u118 Z2768 118) 126),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩,(R (zp true [11,25] [16] 1 0 (by decide)) u90 90)⟩,⟨⟨Z1026,(R (zp true [14,19,37] [] 0 0 (by decide)) u79 79),Z1026,Z1026⟩,⟨Z1853,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),Z1853,Z1853⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩,(zp true [21,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [7,11,37] [] 0 0 (by decide)),Z141,Z141⟩,⟨Z1227,(zp true [19,21,55] [] 0 0 (by decide)),Z1227,Z1227⟩,⟨Z2155,(zp false [3,23,54] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3517,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u94 94) u128 128),Z3517,Z3517⟩⟩,⟨⟨Z365,(zp true [7,26,31] [] 0 0 (by decide)),Z365,Z365⟩,⟨Z1431,(zp true [21,26,31] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨(R (R u113 Z2521 113) u114 114),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,(zb 55 0 (by decide))⟩,⟨⟨(R Z930 u90 90),(zp true [11,21,37] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u16 Z1631 16),(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2816,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2816,Z2816⟩,(R (R (zp true [14,25] [32] 0 1 (by decide)) u79 79) u90 90)⟩,⟨⟨Z1044,(R (zp true [14,21,62] [] 0 0 (by decide)) u79 79),Z1044,Z1044⟩,⟨Z1886,(zp true [31,37,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z3077,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90)⟩⟩,⟨⟨⟨Z179,(R (zp true [7,14,55] [] 0 0 (by decide)) u79 79),Z179,Z179⟩,⟨Z1253,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1253,Z1253⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 26 4 (by decide))⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zp true [7,31,62] [] 0 0 (by decide)),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R Z1463 u90 90),(zp true [21,31,41] [] 0 0 (by decide)),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨Z2626,(R (zp false [6,24,63] [] 0 0 (by decide)) u128 128),Z2626,Z2626⟩,(m.conC 6 (by decide))⟩,⟨⟨Z989,(zp true [11,26,31] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2849,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2849,Z2849⟩,(R (zp true [14,59] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1112,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u79 79) u90 90),Z1112,Z1112⟩,⟨(R Z2017 u47 47),(zp true [35,55,59] [] 0 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z3255,(zp false [23,27,51] [] 0 0 (by decide)),Z3255,Z3255⟩,(zp true [26,55] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [31,41] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1164,(R (zp true [14,31,41] [] 0 0 (by decide)) u79 79),Z1164,Z1164⟩,⟨(R u48 Z2057 48),(zp false [3,6,39] [] 0 0 (by decide)),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z3357,(R (zp false [24,30,63] [] 0 0 (by decide)) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z271 u14 14),(zp true [7,21,31] [] 0 0 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1392,(zp true [19,35,62] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 38 3 (by decide))⟩,⟨⟨(R u74 Z605 74),(zp true [7,59,62] [] 0 0 (by decide)),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1576,(zp true [21,55,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R Z2676 u114 114),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2676 u114 114),(R Z2676 u114 114)⟩,(zp true [7,31] [32] 0 1 (by decide))⟩,⟨⟨Z1009,(zp true [11,41,55] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1784,(zp true [26,55,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2885,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2885,Z2885⟩,(zp true [21,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [41,55] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1209,(R (zp true [14,41,59] [] 0 0 (by decide)) u79 79),Z1209,Z1209⟩,⟨Z2081,(zp false [3,18,51] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z3488,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z353,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z353,Z353⟩,⟨Z1417,(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),Z1417,Z1417⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 47 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1592,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1592,Z1592⟩,⟨(R u118 Z2776 118),(R (zp false [17,23,63] [] 0 0 (by decide)) u128 128),(R u118 Z2776 118),(R u118 Z2776 118)⟩,(zp true [11,31] [16] 1 0 (by decide))⟩,⟨⟨Z1030,(R (zp true [14,19,62] [] 0 0 (by decide)) u79 79),Z1030,Z1030⟩,⟨Z1869,(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),Z1869,Z1869⟩,⟨bk107.2.2.2.1.2.1,(zp false [20,24,27] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩,(R (R (zp true [22,25] [32] 0 1 (by decide)) u87 87) u90 90)⟩⟩,⟨⟨⟨Z161,(zp true [7,11,62] [] 0 0 (by decide)),Z161,Z161⟩,⟨Z1241,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),Z1241,Z1241⟩,⟨(R u74 Z2196 74),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u74 Z2196 74),(R u74 Z2196 74)⟩,⟨Z3525,(R (zp false [30,54,63] [] 0 0 (by decide)) u128 128),Z3525,Z3525⟩⟩,⟨⟨Z369,(zp true [7,26,62] [] 0 0 (by decide)),Z369,Z369⟩,⟨Z1445,(zp true [21,26,41] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk49.2.1.2.1.2.1,(zp false [6,18,20] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 55 4 (by decide))⟩,⟨⟨(R (R Z934 u90 90) u114 114),(zp true [11,21,59] [] 0 0 (by decide)),(R (R Z934 u90 90) u114 114),(R (R Z934 u90 90) u114 114)⟩,⟨Z1636,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z1636,Z1636⟩,⟨Z2830,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2830,Z2830⟩,(R (R (zp true [14,28] [32] 0 1 (by decide)) u79 79) u93 93)⟩,⟨⟨(R (R Z1091 u69 69) u87 87),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u79 79) u87 87),(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,⟨bk45.1.1.2.2.1,(zp true [31,38,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u122 Z3092 122),(R (zp false [20,30,63] [] 0 0 (by decide)) u128 128),(R u122 Z3092 122),(R u122 Z3092 122)⟩,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90)⟩⟩,⟨⟨⟨Z185,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z185,Z185⟩,⟨(R (R (R Z1301 u73 73) u90 90) u93 93),(zp true [19,26,59] [] 0 0 (by decide)),(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,⟨(R u48 bk43.2.1.2.1.2.2 48),(R (zp false [3,51,63] [] 0 0 (by decide)) u128 128),(R u48 bk43.2.1.2.1.2.2 48),(R u48 bk43.2.1.2.1.2.2 48)⟩,(zb 29 0 (by decide))⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(zp true [7,35,55] [] 0 0 (by decide)),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1471,(zp true [21,35,37] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨Z2647,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2647,Z2647⟩,(zb 62 4 (by decide))⟩,⟨⟨Z993,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z993,Z993⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2859,(zp false [18,23,27] [] 0 0 (by decide)),Z2859,Z2859⟩,(zp true [19,21] [32] 0 1 (by decide))⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R (zp true [14,26,31] [] 0 0 (by decide)) u79 79),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2028,(zp true [37,41,59] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R (R Z3262 u111 111) u128 128),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,(R (zp true [28,31] [16] 1 0 (by decide)) u93 93)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [31,59] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1168,(R (zp true [14,35,37] [] 0 0 (by decide)) u79 79),Z1168,Z1168⟩,⟨Z2061,(zp false [3,17,27] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z3375,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z308,(zp true [7,21,41] [] 0 0 (by decide)),Z308,Z308⟩,⟨Z1397,(zp true [19,41,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 41 3 (by decide))⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [11,14,25] [] 0 0 (by decide)) u79 79) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1580,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90),Z1580,Z1580⟩,⟨Z2681,(zp false [17,20,27] [] 0 0 (by decide)),Z2681,Z2681⟩,(zp true [7,55] [16] 1 0 (by decide))⟩,⟨⟨Z1018,(zp true [11,59,62] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u126 (R u122 Z2973 122) 126),(zp false [18,30,39] [] 0 0 (by decide)),(R u126 (R u122 Z2973 122) 126),(R u126 (R u122 Z2973 122) 126)⟩,(zp true [21,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [7,11,14] [] 0 0 (by decide)) u79 79),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1216,(R (zp true [14,59,62] [] 0 0 (by decide)) u79 79),Z1216,Z1216⟩,⟨Z2091,(zp false [3,20,30] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨Z3495,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z357,(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),Z357,Z357⟩,⟨Z1422,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1422,Z1422⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 48 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,19,55] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1621 u79 79) u93 93),(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨Z2795,(R (zp false [17,24,63] [] 0 0 (by decide)) u128 128),Z2795,Z2795⟩,(zp true [11,55] [16] 1 0 (by decide))⟩,⟨⟨Z1034,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u79 79) u93 93),Z1034,Z1034⟩,⟨Z1876,(zp true [31,35,41] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,24,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z167,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u79 79) u90 90),Z167,Z167⟩,⟨Z1245,(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),Z1245,Z1245⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zb 23 0 (by decide))⟩,⟨⟨(R u16 Z373 16),(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1449,(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),Z1449,Z1449⟩,⟨bk113.2.1.2.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 59 2 (by decide))⟩,⟨⟨Z960,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z960,Z960⟩,⟨Z1640,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),Z1640,Z1640⟩,⟨(R Z2837 u87 87),(zp false [17,33,51] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R (zp true [14,37] [16] 1 0 (by decide)) u79 79)⟩,⟨⟨Z1097,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u79 79) u87 87),Z1097,Z1097⟩,⟨Z1965,(zp true [31,55,59] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [20,51,63] [] 0 0 (by decide)) u128 128),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩,(R (zp true [25,59] [16] 1 0 (by decide)) u90 90)⟩⟩,⟨⟨⟨Z189,(zp true [7,19,31] [] 0 0 (by decide)),Z189,Z189⟩,⟨Z1309,(R (zp true [19,28,55] [] 0 0 (by decide)) u93 93),Z1309,Z1309⟩,⟨(R u48 bk43.2.1.2.2.2.1 48),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R u48 bk43.2.1.2.2.2.1 48),(R u48 bk43.2.1.2.2.2.1 48)⟩,(zb 31 0 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,37,41] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1490 u13 13),(zp true [21,35,59] [] 0 0 (by decide)),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2651,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2651,Z2651⟩,(R (zp true [7,14] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z997,(zp true [11,31,35] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1742,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1742,Z1742⟩,⟨(R Z2864 u54 54),(zp false [18,23,54] [] 0 0 (by decide)),(R Z2864 u54 54),(R Z2864 u54 54)⟩,(R (zp true [19,28] [16] 1 0 (by decide)) u93 93)⟩,⟨⟨Z1152,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z1152,Z1152⟩,⟨(R (R Z2044 u101 101) u111 111),(zp true [41,55,62] [] 0 0 (by decide)),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R u48 Z3272 48),(zp false [23,39,51] [] 0 0 (by decide)),(R u48 Z3272 48),(R u48 Z3272 48)⟩,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1201,(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),Z1201,Z1201⟩,⟨Z2065,(zp false [3,17,51] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨Z3384,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z323,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z323,Z323⟩,⟨Z1409,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1409,Z1409⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 42 2 (by decide))⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R (zp true [11,14,35] [] 0 0 (by decide)) u79 79),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1584,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),Z1584,Z1584⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [17,20,51] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩,(R (zp true [11,14] [16] 1 0 (by decide)) u79 79)⟩,⟨⟨Z1022,(R (zp true [14,19,26] [] 0 0 (by decide)) u79 79),Z1022,Z1022⟩,⟨Z1837,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z1837,Z1837⟩,⟨Z2999,(R (zp false [18,51,63] [] 0 0 (by decide)) u128 128),Z2999,Z2999⟩,(zp true [21,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1222,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Z1222,Z1222⟩,⟨(R Z2099 u112 112),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z3501,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1426,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1426,Z1426⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u70 70) u128 128),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 51 4 (by decide))⟩,⟨⟨Z904,(zp true [11,21,26] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1625,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z1625,Z1625⟩,⟨Z2809,(zp false [17,27,51] [] 0 0 (by decide)),Z2809,Z2809⟩,(R (zp true [14,21] [16] 1 0 (by decide)) u79 79)⟩,⟨⟨Z1038,(R (zp true [14,21,38] [] 0 0 (by decide)) u79 79),Z1038,Z1038⟩,⟨Z1881,(zp true [31,37,38] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R Z3073 u58 58),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R Z3073 u58 58),(R Z3073 u58 58)⟩,(R (zp true [22,55] [16] 1 0 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z175,(R (zp true [7,14,35] [] 0 0 (by decide)) u79 79),Z175,Z175⟩,⟨(R Z1249 u87 87),(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 24 0 (by decide))⟩,⟨⟨Z398,(zp true [7,31,38] [] 0 0 (by decide)),Z398,Z398⟩,⟨Z1459,(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),Z1459,Z1459⟩,⟨bk113.2.1.1.2.1,(zp false [6,20,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z984 u87 87),(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u16 Z1644 16),(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2845,(R (zp false [17,54,63] [] 0 0 (by decide)) u128 128),Z2845,Z2845⟩,(R (zp true [14,41] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1103,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u79 79) u90 90),Z1103,Z1103⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),(zp true [35,37,41] [] 0 0 (by decide)),(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,⟨(R Z3234 u47 47),(R (zp false [23,24,63] [] 0 0 (by decide)) u128 128),(R Z3234 u47 47),(R Z3234 u47 47)⟩,(zp true [26,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z193,(zp true [7,19,41] [] 0 0 (by decide)),Z193,Z193⟩,⟨Z1362,(zp true [19,31,38] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 33 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,38,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1530,(zp true [21,37,59] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨Z2662,(R (zp false [6,39,63] [] 0 0 (by decide)) u128 128),Z2662,Z2662⟩,(R (zp true [7,22] [16] 1 0 (by decide)) u87 87)⟩,⟨⟨Z1001,(zp true [11,31,55] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1755,(zp true [26,31,41] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u118 Z2869 118),(zp false [18,24,51] [] 0 0 (by decide)),(R u118 Z2869 118),(R u118 Z2869 118)⟩,(zp true [19,55] [32] 0 1 (by decide))⟩,⟨⟨Z1156,(R (R (zp true [14,28,35] [] 0 0 (by decide)) u79 79) u93 93),Z1156,Z1156⟩,⟨Z2049,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,⟨(R u48 Z3283 48),(zp false [24,27,54] [] 0 0 (by decide)),(R u48 Z3283 48),(R u48 Z3283 48)⟩,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [31,37] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1161,(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79),Z1161,Z1161⟩,⟨(R u48 Z2054 48),(zp false [3,6,20] [] 0 0 (by decide)),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z3337,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z268 u14 14),(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1385,(zp true [19,35,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 37 3 (by decide))⟩,⟨⟨(R u74 Z593 74),(zp true [7,41,62] [] 0 0 (by decide)),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1573,(zp true [21,41,55] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨Z2673,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2673,Z2673⟩,(R (zp true [7,28] [16] 1 0 (by decide)) u93 93)⟩,⟨⟨Z1006,(zp true [11,37,55] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨(R Z1780 u114 114),(zp true [26,37,41] [] 0 0 (by decide)),(R Z1780 u114 114),(R Z1780 u114 114)⟩,⟨(R u118 Z2878 118),(R (zp false [18,27,63] [] 0 0 (by decide)) u128 128),(R u118 Z2878 118),(R u118 Z2878 118)⟩,(R (zp true [21,25] [16] 1 0 (by decide)) u90 90)⟩⟩,⟨⟨⟨(R u74 bk65.1.2.2.2.1.1 74),(zp true [37,41] [32] 0 1 (by decide)),(R u74 bk65.1.2.2.2.1.1 74),(R u74 bk65.1.2.2.2.1.1 74)⟩,⟨Z1206,(R (zp true [14,37,62] [] 0 0 (by decide)) u79 79),Z1206,Z1206⟩,⟨Z2076,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2076,Z2076⟩,⟨Z3463,(R (zp false [27,51,63] [] 0 0 (by decide)) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R (R Z349 u69 69) u87 87),(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,⟨Z1414,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1414,Z1414⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 47 0 (by decide))⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R (zp true [11,14,59] [] 0 0 (by decide)) u79 79),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1589,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z1589,Z1589⟩,⟨(R u126 (R u118 Z2769 118) 126),(zp false [17,23,30] [] 0 0 (by decide)),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90)⟩,⟨⟨Z1027,(R (zp true [14,19,41] [] 0 0 (by decide)) u79 79),Z1027,Z1027⟩,⟨Z1856,(R (zp true [28,37,55] [] 0 0 (by decide)) u93 93),Z1856,Z1856⟩,⟨bk107.2.2.2.2.1.1,(zp false [20,23,30] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩,(zp true [21,62] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [7,11,41] [] 0 0 (by decide)),Z158,Z158⟩,⟨Z1238,(zp true [19,21,59] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R Z2176 u58 58),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3519,(zp false [30,33,39] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨Z366,(zp true [7,26,41] [] 0 0 (by decide)),Z366,Z366⟩,⟨Z1432,(zp true [21,26,35] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,17,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 55 1 (by decide))⟩,⟨⟨(R (R Z931 u90 90) u114 114),(zp true [11,21,38] [] 0 0 (by decide)),(R (R Z931 u90 90) u114 114),(R (R Z931 u90 90) u114 114)⟩,⟨Z1632,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u93 93),Z1632,Z1632⟩,⟨Z2818,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2818,Z2818⟩,(R (zp true [14,26] [16] 1 0 (by decide)) u79 79)⟩,⟨⟨Z1063,(R (R (R (zp true [14,22,25] [] 0 0 (by decide)) u79 79) u87 87) u90 90),Z1063,Z1063⟩,⟨Z1887,(zp true [31,38,41] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z3078 u58 58),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z3078 u58 58),(R Z3078 u58 58)⟩,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90)⟩⟩,⟨⟨⟨Z180,(R (zp true [7,14,59] [] 0 0 (by decide)) u79 79),Z180,Z180⟩,⟨Z1255,(zp true [19,26,31] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 26 5 (by decide))⟩,⟨⟨(R Z404 u80 80),(zp true [7,35,37] [] 0 0 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1465 u90 90),(zp true [21,31,55] [] 0 0 (by decide)),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨Z2628,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩,(zb 62 1 (by decide))⟩,⟨⟨Z990,(zp true [11,26,55] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨Z2850,(zp false [18,20,39] [] 0 0 (by decide)),Z2850,Z2850⟩,(R (zp true [14,62] [16] 1 0 (by decide)) u79 79)⟩,⟨⟨(R u118 Z1125 118),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u79 79) u90 90),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z2018 u47 47),(zp true [35,55,62] [] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,(zp true [26,55] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(zp true [31,55] [16] 1 0 (by decide)),(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1165,(R (zp true [14,31,55] [] 0 0 (by decide)) u79 79),Z1165,Z1165⟩,⟨(R u48 Z2058 48),(zp false [3,17,18] [] 0 0 (by decide)),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨Z3359,(zp false [24,39,51] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R Z272 u14 14),(zp true [7,21,35] [] 0 0 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1393,(zp true [19,37,55] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 38 4 (by decide))⟩,⟨⟨(R u74 Z606 74),(R (zp true [11,14,19] [] 0 0 (by decide)) u79 79),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1577,(zp true [21,55,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R Z2677 u114 114),(R (zp false [17,18,63] [] 0 0 (by decide)) u128 128),(R Z2677 u114 114),(R Z2677 u114 114)⟩,(zp true [7,37] [32] 0 1 (by decide))⟩,⟨⟨Z1014,(zp true [11,41,59] [] 0 0 (by decide)),Z1014,Z1014⟩,⟨bk43.1.1.2.1.2.2,(zp true [26,55,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2891 u128 128),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R (zp true [21,28] [16] 1 0 (by decide)) u93 93)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [55,59] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1211,(R (zp true [14,41,62] [] 0 0 (by decide)) u79 79),Z1211,Z1211⟩,⟨Z2082,(R (zp false [3,18,63] [] 0 0 (by decide)) u128 128),Z2082,Z2082⟩,⟨Z3489,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z354,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z354,Z354⟩,⟨Z1418,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1418,Z1418⟩,⟨(R u49 Z2505 49),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 47 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1594,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),Z1594,Z1594⟩,⟨(R u126 (R u118 Z2780 118) 126),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩,(zp true [11,31] [32] 0 1 (by decide))⟩,⟨⟨Z1031,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u79 79) u87 87),Z1031,Z1031⟩,⟨Z1870,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z1870,Z1870⟩,⟨bk107.2.2.2.1.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩,(R (zp true [22,26] [16] 1 0 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z162,(R (zp true [7,14,19] [] 0 0 (by decide)) u79 79),Z162,Z162⟩,⟨Z1242,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1242,Z1242⟩,⟨(R u122 (R u74 Z2197 74) 122),(zp false [3,27,39] [] 0 0 (by decide)),(R u122 (R u74 Z2197 74) 122),(R u122 (R u74 Z2197 74) 122)⟩,⟨Z3540,(zp false [33,39,51] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1446,(zp true [21,26,55] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,18,23] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨Z936,(zp true [11,21,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u16 Z1637 16),(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2834,(zp false [17,30,39] [] 0 0 (by decide)),Z2834,Z2834⟩,(R (zp true [14,31] [16] 1 0 (by decide)) u79 79)⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (zp true [14,22,35] [] 0 0 (by decide)) u79 79) u87 87),(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,⟨Z1943,(zp true [31,41,55] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u122 Z3093 122),(zp false [20,33,51] [] 0 0 (by decide)),(R u122 Z3093 122),(R u122 Z3093 122)⟩,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90)⟩⟩,⟨⟨⟨Z186,(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),Z186,Z186⟩,⟨(R (R Z1304 u73 73) u90 90),(zp true [19,26,62] [] 0 0 (by decide)),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 29 3 (by decide))⟩,⟨⟨(R u78 (R u74 Z503 74) 78),(zp true [7,35,59] [] 0 0 (by decide)),(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨Z1477,(zp true [21,35,38] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨Z2648,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩,(zb 62 5 (by decide))⟩,⟨⟨Z994,(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),Z994,Z994⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2860,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2860,Z2860⟩,(R (zp true [19,22] [16] 1 0 (by decide)) u87 87)⟩,⟨⟨Z1149,(R (zp true [14,26,35] [] 0 0 (by decide)) u79 79),Z1149,Z1149⟩,⟨Z2032,(zp true [37,41,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z3269,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3269,Z3269⟩,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [31,62] [16] 1 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1170,(R (zp true [14,35,38] [] 0 0 (by decide)) u79 79),Z1170,Z1170⟩,⟨Z2062,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2062,Z2062⟩,⟨Z3378,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z310,(zp true [7,21,55] [] 0 0 (by decide)),Z310,Z310⟩,⟨Z1403,(zp true [19,55,59] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,(zb 41 4 (by decide))⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (zp true [11,14,26] [] 0 0 (by decide)) u79 79),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1581,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u87 87) u90 90),Z1581,Z1581⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zp true [7,55] [32] 0 1 (by decide))⟩,⟨⟨Z1019,(R (zp true [14,19,21] [] 0 0 (by decide)) u79 79),Z1019,Z1019⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u126 (R u122 Z2978 122) 126),(zp false [18,30,51] [] 0 0 (by decide)),(R u126 (R u122 Z2978 122) 126),(R u126 (R u122 Z2978 122) 126)⟩,(zp true [21,35] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [7,11,19] [] 0 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1218,(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),Z1218,Z1218⟩,⟨Z2094,(zp false [3,20,39] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨Z3496,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1423,(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),Z1423,Z1423⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 48 2 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,19,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨Z2796,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2796,Z2796⟩,(zp true [11,55] [32] 0 1 (by decide))⟩,⟨⟨Z1035,(R (zp true [14,21,31] [] 0 0 (by decide)) u79 79),Z1035,Z1035⟩,⟨Z1877,(zp true [31,35,55] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [20,24,63] [] 0 0 (by decide)) u128 128),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z172,(R (zp true [7,14,26] [] 0 0 (by decide)) u79 79),Z172,Z172⟩,⟨Z1246,(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),Z1246,Z1246⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 23 1 (by decide))⟩,⟨⟨Z385,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z385,Z385⟩,⟨Z1456,(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),Z1456,Z1456⟩,⟨bk113.2.1.2.1.2.1,(zp false [6,20,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(m.conC 8 (by decide))⟩,⟨⟨Z970,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),Z970,Z970⟩,⟨(R u16 Z1641 16),(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2838 u87 87),(zp false [17,39,51] [] 0 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R (zp true [14,37] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1098,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u79 79) u90 90),Z1098,Z1098⟩,⟨(R Z1967 u54 54),(zp true [31,55,62] [] 0 0 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z3211,(zp false [23,24,27] [] 0 0 (by decide)),Z3211,Z3211⟩,(R (zp true [25,59] [32] 0 1 (by decide)) u90 90)⟩⟩,⟨⟨⟨Z190,(zp true [7,19,35] [] 0 0 (by decide)),Z190,Z190⟩,⟨Z1312,(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),Z1312,Z1312⟩,⟨(R u48 bk43.2.1.2.2.2.2 48),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R u48 bk43.2.1.2.2.2.2 48),(R u48 bk43.2.1.2.2.2.2 48)⟩,(zb 31 5 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,37,55] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1520,(zp true [21,35,62] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨Z2653,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2653,Z2653⟩,(zp true [7,19] [16] 1 0 (by decide))⟩,⟨⟨Z998,(zp true [11,31,37] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1745,(zp true [26,31,35] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨Z2865,(zp false [18,24,27] [] 0 0 (by decide)),Z2865,Z2865⟩,(zp true [19,31] [16] 1 0 (by decide))⟩,⟨⟨Z1153,(R (zp true [14,26,59] [] 0 0 (by decide)) u79 79),Z1153,Z1153⟩,⟨(R (R Z2046 u101 101) u111 111),(zp true [55,59,62] [] 0 0 (by decide)),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R u48 Z3274 48),(R (zp false [23,39,63] [] 0 0 (by decide)) u128 128),(R u48 Z3274 48),(R u48 Z3274 48)⟩,(R (zp true [28,55] [16] 1 0 (by decide)) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u74 bk65.1.2.1.2.2.1 74),(zp true [35,41] [32] 0 1 (by decide)),(R u74 bk65.1.2.1.2.2.1 74),(R u74 bk65.1.2.1.2.2.1 74)⟩,⟨Z1202,(R (zp true [14,35,62] [] 0 0 (by decide)) u79 79),Z1202,Z1202⟩,⟨(R u48 Z2066 48),(R (zp false [3,17,63] [] 0 0 (by decide)) u128 128),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z3434,(zp false [27,30,39] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z324,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z324,Z324⟩,⟨Z1410,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1410,Z1410⟩,⟨(R u48 (R u16 Z2451 16) 48),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R u48 (R u16 Z2451 16) 48),(R u48 (R u16 Z2451 16) 48)⟩,(zb 42 3 (by decide))⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R (zp true [11,14,37] [] 0 0 (by decide)) u79 79),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1585,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),Z1585,Z1585⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [17,20,54] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩,(R (zp true [11,14] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1023,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u79 79) u93 93),Z1023,Z1023⟩,⟨Z1847,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1847,Z1847⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [18,54,63] [] 0 0 (by decide)) u128 128),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩,(zp true [21,55] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [7,11,26] [] 0 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1223,(zp true [19,21,31] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨(R Z2100 u112 112),(zp false [3,23,30] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z3505,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u94 94) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1427,(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),Z1427,Z1427⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u70 70) u128 128),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 51 5 (by decide))⟩,⟨⟨Z906,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),Z906,Z906⟩,⟨Z1626,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u93 93),Z1626,Z1626⟩,⟨Z2810,(zp false [17,27,54] [] 0 0 (by decide)),Z2810,Z2810⟩,(R (zp true [14,21] [32] 0 1 (by decide)) u79 79)⟩,⟨⟨Z1039,(R (zp true [14,21,41] [] 0 0 (by decide)) u79 79),Z1039,Z1039⟩,⟨Z1882,(zp true [31,37,41] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R Z3074 u58 58),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z3074 u58 58),(R Z3074 u58 58)⟩,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87)⟩⟩,⟨⟨⟨Z176,(R (zp true [7,14,37] [] 0 0 (by decide)) u79 79),Z176,Z176⟩,⟨(R Z1250 u87 87),(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 26 0 (by decide))⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zp true [7,31,41] [] 0 0 (by decide)),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1460 u90 90),(zp true [21,31,35] [] 0 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,20,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(m.conC 1 (by decide))⟩,⟨⟨(R Z985 u87 87),(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u16 Z1645 16),(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2846,(zp false [18,20,23] [] 0 0 (by decide)),Z2846,Z2846⟩,(R (zp true [14,55] [16] 1 0 (by decide)) u79 79)⟩,⟨⟨Z1106,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u79 79) u90 90),Z1106,Z1106⟩,⟨Z1996,(zp true [35,37,55] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z3235 u47 47),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z3235 u47 47),(R Z3235 u47 47)⟩,(zp true [26,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(zp true [7,19,55] [] 0 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1371,(zp true [19,31,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨(R (R Z559 u73 73) u79 79),(zp true [7,38,55] [] 0 0 (by decide)),(R (R Z559 u73 73) u79 79),(R (R Z559 u73 73) u79 79)⟩,⟨(R Z1540 u14 14),(zp true [21,38,41] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨Z2663,(zp false [17,18,20] [] 0 0 (by decide)),Z2663,Z2663⟩,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90)⟩,⟨⟨Z1002,(zp true [11,31,59] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1768,(zp true [26,31,55] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R u118 Z2870 118),(R (zp false [18,24,63] [] 0 0 (by decide)) u128 128),(R u118 Z2870 118),(R u118 Z2870 118)⟩,(zp true [19,59] [16] 1 0 (by decide))⟩,⟨⟨Z1157,(R (R (zp true [14,28,41] [] 0 0 (by decide)) u79 79) u93 93),Z1157,Z1157⟩,⟨Z2050,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,⟨(R u48 Z3284 48),(R (zp false [24,27,63] [] 0 0 (by decide)) u128 128),(R u48 Z3284 48),(R u48 Z3284 48)⟩,(R (zp true [28,62] [16] 1 0 (by decide)) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
