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
private def s32564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564055535674) (lf 57349) (lf 57349)) (node (lf 61026184060971) (lf 7822347312344609701912) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695823) (lf 900825483422728244) (lf 1695823) (lf 1695823)) (node (lf 2089087) (lf 93462515236876) (lf 2089087) (lf 2089087))) (node (node (lf 7379454317793297612932) (lf 756683906128085008) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 133053122240674) (lf 105557411708958) (lf 133053122240674) (lf 133053122240674)) (node (lf 974871) (lf 123158187737146) (lf 974871) (lf 974871)) (node (lf 3178801) (lf 747687702123823140) (lf 3178801) (lf 3178801))) (node (node (lf 3691241495) (lf 9150449830861283524624) (lf 3691241495) (lf 3691241495)) (node (lf 1116998273120665752) (lf 1008906383363850280) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 16040927463) (lf 1080987069293920328) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 8560118003799113007142) (lf 3285391) (lf 3285391))) (node (node (lf 31338833174537) (lf 7600833261072361553944) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953567408) (lf 8855355984270085161004) (lf 12953567408) (lf 12953567408)) (node (lf 1144046262788341966) (lf 747672308961034248) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 107213926793246) (lf 828760191998033970) (lf 107213926793246) (lf 107213926793246)))) (node (node (node (lf 11074084997) (lf 123158725419080) (lf 11074084997) (lf 11074084997)) (node (lf 61027123585039) (lf 92362064068638) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523156041) (lf 123159127375924) (lf 44535523156041) (lf 44535523156041)) (node (lf 1729453183866961984) (lf 104457765879820) (lf 1729453183866961984) (lf 1729453183866961984))) (node (node (lf 43433863553039) (lf 7600833256674315042832) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015777091751) (lf 1144019866924613662) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 1080980466318344250) (lf 15101272277) (lf 15101272277)) (node (lf 3211583) (lf 7010555471708161441828) (lf 3211583) (lf 3211583))) (node (node (lf 2080563215) (lf 1008919575892967440) (lf 2080563215) (lf 2080563215)) (node (lf 1423172670715281452) (lf 9150485872852442087464) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 108807751488355205487820840) (lf 9150666036628746534988) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3187075) (lf 7010555475006696325162) (lf 3187075) (lf 3187075))) (node (node (lf 92919941079177) (lf 83566776451096) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 9372062976718496792620) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323012656) (lf 8560081958509419560968) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 136350381572126) (lf 855785088431390776) (lf 136350381572126) (lf 136350381572126)))) (node (node (node (lf 13355835527) (lf 684626311284719632) (lf 13355835527) (lf 13355835527)) (node (lf 35737416605713) (lf 954857684640038942) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353743) (lf 1116992771199549494) (lf 132506252353743) (lf 132506252353743)) (node (lf 3326221) (lf 747675607495917582) (lf 3326221) (lf 3326221))) (node (node (lf 26939175854089) (lf 819734300642934800) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772813337) (lf 1080980466318344222) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820749) (lf 7600977398250670227520) (lf 6241820749) (lf 6241820749)) (node (lf 3490121) (lf 882795691481989156) (lf 3490121) (lf 3490121))) (node (node (lf 29140078370853) (lf 83565970964504) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705583) (lf 94561892679724) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117024664621220008) (lf 9372026969911710318676) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 89619861766160) (lf 1071950177185005610) (lf 89619861766160) (lf 89619861766160))) (node (node (lf 128104984289417) (lf 9150404799263056248856) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729796874249) (lf 927847081589604398) (lf 57729796874249) (lf 57729796874249)) (node (lf 2040051) (lf 7231979435594699227144) (lf 2040051) (lf 2040051)) (node (lf 900814494413422636) (lf 1044939574134423612) (lf 900814494413422636) (lf 900814494413422636)))) (node (node (node (lf 110510650499207) (lf 79168327106576) (lf 110510650499207) (lf 110510650499207)) (node (lf 106114751733905) (lf 3892740126) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609906933904) (lf 9150512902146787754038) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195173) (lf 855761998687207438) (lf 3195173) (lf 3195173))) (node (node (lf 114908697059465) (lf 9150404794865009737744) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524816023577) (lf 92362466770984) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 1117015865776078912) (lf 1892547) (lf 1892547)) (node (lf 3408215) (lf 765703200144965670) (lf 3408215) (lf 3408215))) (node (node (lf 88859811120682653817520134) (lf 756688304174596120) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 70922862583869) (lf 7379562415175108132908) (lf 70922862583869) (lf 70922862583869)) (node (lf 69826572574767) (lf 639585917903945736) (lf 69826572574767) (lf 69826572574767)) (node (lf 107212584501272) (lf 7010591507102250238000) (lf 107212584501272) (lf 107212584501272))) (node (node (lf 33538393350187) (lf 8855301930079440338968) (lf 33538393350187) (lf 33538393350187)) (node (lf 7969930299079227113608) (lf 1144030862041055278) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781943) (lf 792723697592205324) (lf 16577781943) (lf 16577781943)) (node (lf 131954482479150) (lf 936853184688291902) (lf 131954482479150) (lf 131954482479150))))) (node (node (node (node (lf 1597573) (lf 131952334995514) (lf 1597573) (lf 1597573)) (node (lf 34637904994319) (lf 9371873814539030609944) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 123158187737140) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 115457138711704186097745982) (lf 1044928579017981964) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 2885787659) (lf 7600815242275805528080) (lf 2885787659) (lf 2885787659)) (node (lf 33538661834789) (lf 116553870163998) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777815) (lf 954873077803057210) (lf 1777815) (lf 1777815)) (node (lf 3162419) (lf 747687706687225892) (lf 3162419) (lf 3162419))) (node (node (lf 100065759912070) (lf 7822320286348798918672) (lf 100065759912070) (lf 100065759912070)) (node (lf 67624059232307) (lf 918826688061063208) (lf 67624059232307) (lf 67624059232307)) (node (lf 16577847527) (lf 9372026963314640552008) (lf 16577847527) (lf 16577847527)) (node (lf 3441009) (lf 936839987327369254) (lf 3441009) (lf 3441009))) (node (node (lf 26940786647049) (lf 9150359763266782461976) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 1008919577772015660) (lf 1630403) (lf 1630403)) (node (lf 62129856913489) (lf 747672313524437000) (lf 62129856913489) (lf 62129856913489)) (node (lf 100066497314846) (lf 828760196561436722) (lf 100066497314846) (lf 100066497314846)))) (node (node (node (lf 13221798021) (lf 123159128334414) (lf 13221798021) (lf 13221798021)) (node (lf 26941189365801) (lf 123156576927774) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523123217) (lf 1080980466318344244) (lf 44535523123217) (lf 44535523123217)) (node (lf 3482023) (lf 130849266171916) (lf 3482023) (lf 3482023))) (node (node (lf 113809185431687) (lf 9150359758868735950864) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802102669479) (lf 1117002666804314142) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 136354475212858) (lf 16711950553) (lf 16711950553)) (node (lf 3440961) (lf 801730897652367396) (lf 3440961) (lf 3440961))) (node (node (lf 4362330129) (lf 1008922874427899920) (lf 4362330129) (lf 4362330129)) (node (lf 35738356244511) (lf 9150503887250951602216) (lf 35738356244511) (lf 35738356244511)) (node (lf 136905372803303) (lf 8855392031758801862734) (lf 136905372803303) (lf 136905372803303)) (node (lf 3383707) (lf 6789203553321033809962) (lf 3383707) (lf 3383707))) (node (node (lf 128104984289447) (lf 927825091356950552) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512007) (lf 139646432870446) (lf 13490512007) (lf 13490512007)) (node (lf 16175194321) (lf 7674647250169005228040) (lf 16175194321) (lf 16175194321)) (node (lf 92369915904040) (lf 1071957873766400056) (lf 92369915904040) (lf 92369915904040)))) (node (node (node (lf 1122313) (lf 7084234350616960499728) (lf 1122313) (lf 1122313)) (node (lf 62125695639569) (lf 1144008871808172062) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912724066449) (lf 9371810780636921724982) (lf 114912724066449) (lf 114912724066449)) (node (lf 3375385) (lf 765690006005432334) (lf 3375385) (lf 3375385))) (node (node (lf 44533509398543) (lf 927820693310439440) (lf 44533509398543) (lf 44533509398543)) (node (lf 66524816023607) (lf 136354475212830) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101264080) (lf 9150503900445091135552) (lf 15101264080) (lf 15101264080)) (node (lf 3490125) (lf 90168543903780) (lf 3490125) (lf 3490125))) (node (node (lf 88255274378863047984037892) (lf 900803493189894168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672799) (lf 954857684640055340) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925291) (lf 1144050659827368056) (lf 1925291) (lf 1925291)) (node (lf 878307490117713936) (lf 855777396279197738) (lf 878307490117713936) (lf 878307490117713936))) (node (node (lf 8560118005452542083208) (lf 918817891968040984) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485861384) (lf 1144019866924613678) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543)) (node (lf 1080958479508570156) (lf 1044942872669356092) (lf 1080958479508570156) (lf 1080958479508570156)))) (node (node (node (lf 84122371432581) (lf 900799095143383056) (lf 84122371432581) (lf 84122371432581)) (node (lf 864788446778294416) (lf 113254932578334) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12544200349672429731908) (lf 9150539923744552026166) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3326245) (lf 1071934784022216718) (lf 3326245) (lf 3326245))) (node (node (lf 114358941237384) (lf 918813493921529872) (lf 114358941237384) (lf 114358941237384)) (node (lf 136902151184567) (lf 1080956277062221864) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925283) (lf 9372062987713613070400) (lf 1925283) (lf 1925283)) (node (lf 3539287) (lf 6567833615037838524454) (lf 3539287) (lf 3539287))) (node (node (lf 1035927981128999074) (lf 7600815246673852039192) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738222010417) (lf 1008911881190506540) (lf 35738222010417) (lf 35738222010417)) (node (lf 110620845065368920025317422) (lf 6272631650169745866760) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 89620398637080) (lf 855780690384879664) (lf 89620398637080) (lf 89620398637080))) (node (node (lf 33538124898317) (lf 7600959361861928157208) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443753096) (lf 1144046255204073518) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13872528070710259417144) (lf 855774093314916364) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 107214597963828) (lf 936856483223175236) (lf 107214597963828) (lf 107214597963828))))) (node (node (node (node (lf 1089541) (lf 918841539252813888) (lf 1089541) (lf 1089541)) (node (lf 25841409253391) (lf 9371900836136794882072) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 123158724673588) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114775790) (lf 96761050169356) (lf 17114775790) (lf 17114775790))) (node (node (lf 9887797105876965343236) (lf 9150341744470226436112) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1387141674337476644) (lf 139646432919582) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 135254427353238) (lf 1144024264971190330) (lf 135254427353238) (lf 135254427353238)) (node (lf 3408183) (lf 765702100633337892) (lf 3408183) (lf 3408183))) (node (node (lf 10330573028832560988168) (lf 9371846788543219826704) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11585104751533025091626) (lf 1008911880922071080) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 15503777959) (lf 8855365009061525962828) (lf 15503777959) (lf 15503777959)) (node (lf 3252619) (lf 7231979452087373643814) (lf 3252619) (lf 3252619))) (node (node (lf 57727112224777) (lf 900803493190025240) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 8855392013067104190508) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856716849) (lf 7010528434717234380808) (lf 62129856716849) (lf 62129856716849)) (node (lf 107215269134366) (lf 97865125298226) (lf 107215269134366) (lf 107215269134366)))) (node (node (node (lf 2617368583) (lf 131956429316208) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622121) (lf 94561087356958) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843418129) (lf 136354475212852) (lf 62127843418129) (lf 62127843418129)) (node (lf 3211529) (lf 127551939608588) (lf 3211529) (lf 3211529))) (node (node (lf 13825605775) (lf 864770297587679248) (lf 13825605775) (lf 13825605775)) (node (lf 9076653869361651925158) (lf 1080976068271767582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711884953) (lf 1144050653250650170) (lf 16711884953) (lf 16711884953)) (node (lf 3195205) (lf 801730902215770148) (lf 3195205) (lf 3195205))) (node (node (lf 319523) (lf 1080987065535823888) (lf 319523) (lf 319523)) (node (lf 69823350956087) (lf 8855392010868080934952) (lf 69823350956087) (lf 69823350956087)) (node (lf 136905372803273) (lf 1117015866715603022) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506559) (lf 828755793951522858) (lf 3506559) (lf 3506559))) (node (node (lf 101716705222821) (lf 1116976278525083672) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 123157516566574) (lf 1646665) (lf 1646665)) (node (lf 132507191877809) (lf 8560117987306438590472) (lf 132507191877809) (lf 132507191877809)) (node (lf 123158389915688) (lf 8560172056890246201400) (lf 123158389915688) (lf 123158389915688)))) (node (node (node (lf 40134926082057) (lf 7822104113566684741648) (lf 40134926082057) (lf 40134926082057)) (node (lf 91882494582086001678942224) (lf 105557411610654) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353737) (lf 9150485880549023481910) (lf 132506252353737) (lf 132506252353737)) (node (lf 3522841) (lf 792711603769704462) (lf 3522841) (lf 3522841))) (node (node (lf 3288473613) (lf 1116971880478572560) (lf 3288473613) (lf 3288473613)) (node (lf 35737953542185) (lf 1144050653250650142) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101264080) (lf 8855365002464456196160) (lf 15101264080) (lf 15101264080)) (node (lf 3457359) (lf 855774097744314404) (lf 3457359) (lf 3457359))) (node (node (lf 774711505958748292) (lf 123155503104024) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12886466742) (lf 1144008871808188460) (lf 12886466742) (lf 12886466742)) (node (lf 1925293) (lf 765686706262343688) (lf 1925293) (lf 1925293)) (node (lf 954870333050617872) (lf 936842189572014122) (lf 954870333050617872) (lf 954870333050617872))) (node (node (lf 58827831894059) (lf 1080947480969297944) (lf 58827831894059) (lf 58827831894059)) (node (lf 128107132035269) (lf 123158993141806) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712130803) (lf 936823497874341896) (lf 16712130803) (lf 16712130803)) (node (lf 100066497314862) (lf 1071971067906097212) (lf 100066497314862) (lf 100066497314862)))) (node (node (node (lf 110512261111941) (lf 123154966233104) (lf 110512261111941) (lf 110512261111941)) (node (lf 1080969475564830864) (lf 136347495333918) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1777877) (lf 1144037462869262390) (lf 1777877) (lf 1777877)) (node (lf 3309863) (lf 7674728318260832927758) (lf 3309863) (lf 3309863))) (node (node (lf 114361021636744) (lf 1116971880478621712) (lf 114361021636744) (lf 114361021636744)) (node (lf 106115288604825) (lf 900812289283096616) (lf 106115288604825) (lf 106115288604825)) (node (lf 1089999768120737954) (lf 8855355999663247949896) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3318163) (lf 7674638259462424887334) (lf 3318163) (lf 3318163))) (node (node (lf 1384489) (lf 9150341748868272947224) (lf 1384489) (lf 1384489)) (node (lf 8657575997) (lf 7822320301741961707564) (lf 8657575997) (lf 8657575997)) (node (lf 132507192058063) (lf 7010501413119470108680) (lf 132507192058063) (lf 132507192058063)) (node (lf 927848735823216664) (lf 1071953475719888944) (lf 927848735823216664) (lf 927848735823216664))) (node (node (lf 33538124849165) (lf 9150485864056349065240) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921925) (lf 954863182198259764) (lf 44535388921925) (lf 44535388921925)) (node (lf 13872528070709319761976) (lf 1071946878649925644) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 131952334995508)))) (node (node (node (node (lf 2483134469) (lf 123158390112320) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810447) (lf 9150666008041444212760) (lf 61026049810447) (lf 61026049810447)) (node (lf 130855844044942) (lf 927853678659469364) (lf 130855844044942) (lf 130855844044942)) (node (lf 70927023808625) (lf 97860561813516) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 9887797121270329483268) (lf 6715389541134645952528) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93696104730989123407855638) (lf 954868679756480542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 954876376337989690) (lf 5973385241) (lf 5973385241)) (node (lf 3359035) (lf 8781415881189735350308) (lf 3359035) (lf 3359035))) (node (node (lf 12416393353) (lf 8855355968876922372112) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504365) (lf 7600959370658021179432) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642281) (lf 9371900864724097204300) (lf 66528037642281) (lf 66528037642281)) (node (lf 3449251) (lf 1071947979370119206) (lf 3449251) (lf 3449251))) (node (node (lf 57728185999369) (lf 1080947480969199640) (lf 57728185999369) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 1117015864433901612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 70926083956785) (lf 6789194527430081380360) (lf 70926083956785) (lf 70926083956785)) (node (lf 116561319460894) (lf 855781794325708850) (lf 116561319460894) (lf 116561319460894)))) (node (node (node (lf 11208302727) (lf 139653010710654) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446959) (lf 864785690750451742) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912858316945) (lf 1144050653250650164) (lf 114912858316945) (lf 114912858316945)) (node (lf 3178765) (lf 7674584203072756809742) (lf 3178765) (lf 3178765))) (node (node (lf 1140973581) (lf 123154966364176) (lf 1140973581) (lf 1140973581)) (node (lf 9076653868811560468630) (lf 1080977167783411742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1008916280579260480) (lf 680011) (lf 680011)) (node (lf 3375433) (lf 8560118002699601379364) (lf 3375433) (lf 3375433))) (node (node (lf 1368227) (lf 9372026932528314974224) (lf 1368227) (lf 1368227)) (node (lf 34638576148527) (lf 1117015864165466152) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117024664621465800) (lf 1080987070099226708) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 878285499884830736) (lf 855777391849996330) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 128105521160357) (lf 7527091320773662916632) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 136347495383086) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789224625) (lf 936823494652952584) (lf 132506789224625) (lf 132506789224625)) (node (lf 819749701120606252) (lf 8781695115361749106744) (lf 819749701120606252) (lf 819749701120606252)))) (node (node (node (lf 79791760605869320014209030) (lf 9371630615761105649680) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390276241) (lf 131948911902750) (lf 97318390276241) (lf 97318390276241)) (node (lf 8855446076609906966728) (lf 9150503894947532996662) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3473695) (lf 828740400788733966) (lf 3473695) (lf 3473695))) (node (node (lf 5435957257) (lf 7527091316375616405520) (lf 5435957257) (lf 5435957257)) (node (lf 66524279119913) (lf 1008900885805629480) (lf 66524279119913) (lf 66524279119913)) (node (lf 942187) (lf 8855392024062220468288) (lf 942187) (lf 942187)) (node (lf 3391829) (lf 1071946879858491428) (lf 3391829) (lf 3391829))) (node (node (lf 94569074278532) (lf 6346436649659320827928) (lf 94569074278532) (lf 94569074278532)) (node (lf 139650863194294) (lf 1008906383632285740) (lf 139650863194294) (lf 139650863194294)) (node (lf 1679533) (lf 936823494652559368) (lf 1679533) (lf 1679533)) (node (lf 1080971122617221136) (lf 7010564485504485965872) (lf 1080971122617221136) (lf 1080971122617221136))) (node (node (lf 128654404575394) (lf 7527136356769936703512) (lf 128654404575394) (lf 128654404575394)) (node (lf 128107668971721) (lf 1117005965339246638) (lf 128107668971721) (lf 128107668971721)) (node (lf 17114783987) (lf 792711602964119564) (lf 17114783987) (lf 17114783987)) (node (lf 116561319460910) (lf 130850474541116) (lf 116561319460910) (lf 116561319460910)))) (node (node (node (lf 110512261243017) (lf 6346436645261274316816) (lf 110512261243017) (lf 110512261243017)) (node (lf 63225878454323) (lf 123157516566558) (lf 63225878454323) (lf 63225878454323)) (node (lf 974937) (lf 900825483422728250) (lf 974937) (lf 974937)) (node (lf 3195179) (lf 6272640672762163413028) (lf 3195179) (lf 3195179))) (node (node (lf 14228324484) (lf 7600923328666862616592) (lf 14228324484) (lf 14228324484)) (node (lf 864792845495894168) (lf 1116985074618105896) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1892455) (lf 9150512912042392404040) (lf 1892455) (lf 1892455)) (node (lf 3211625) (lf 8560090982201348735014) (lf 3211625) (lf 3211625))) (node (node (lf 57727112241189) (lf 774702702684110872) (lf 57727112241189) (lf 57727112241189)) (node (lf 8657575985) (lf 9371846803936382615596) (lf 8657575985) (lf 8657575985)) (node (lf 9372026984762366017742) (lf 738665114269679624) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 1116982327987077144) (lf 8781505959779352690736) (lf 1116982327987077144) (lf 1116982327987077144))) (node (node (lf 96768634470564) (lf 1008918476918194200) (lf 96768634470564) (lf 96768634470564)) (node (lf 12249052440094493458444) (lf 116553870164020) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16711884985) (lf 91263491948556) (lf 16711884985) (lf 16711884985)) (lf 123157517459510))))) (node (node (node (node (node (lf 90119) (lf 107215269134394) (lf 90119) (lf 90119)) (node (lf 34637904994343) (lf 1008919576429838360) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028331806735) (lf 918839882200645684) (lf 61028331806735) (lf 61028331806735)) (node (lf 70927023726655) (lf 855777391849848844) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 7379454317793767399558) (lf 7084306408210998558736) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16241811618) (lf 109955995090974) (lf 16241811618) (lf 16241811618)) (node (lf 103367511432038938879508502) (lf 1080969471201902650) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3211569) (lf 7010510435711887654948) (lf 3211569) (lf 3211569))) (node (node (lf 10268893319) (lf 9371810759746200797200) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399027) (lf 8855256902879259574312) (lf 34638710399027) (lf 34638710399027)) (node (lf 16577798375) (lf 1117015866312949832) (lf 16577798375) (lf 16577798375)) (node (lf 3342703) (lf 828753599491670054) (lf 3342703) (lf 3342703))) (node (node (lf 57728185999399) (lf 7822194189957278826520) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953518256) (lf 9150503889449974857772) (lf 12953518256) (lf 12953518256)) (node (lf 1144045712696983758) (lf 7010510420318724866056) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 13086605342) (lf 7010591508201761865778) (lf 13086605342) (lf 13086605342)))) (node (node (node (lf 13221568645) (lf 123158725681224) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169870) (lf 92362466721822) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 1080977167783411764) (lf 62127843434573) (lf 62127843434573)) (node (lf 3187075) (lf 107756703416332) (lf 3187075) (lf 3187075))) (node (node (lf 43433863667727) (lf 7822194185559232315408) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091735) (lf 954873077803057182) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368585) (lf 1117009263874179130) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 7674638258362913259556) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777367054) (lf 8855364976076177129488) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 9371846801737359360040) (lf 1564735) (lf 1564735)) (node (lf 108807456308923179341512744) (lf 9372026965513663807564) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3219847) (lf 7674638261661448142890) (lf 3219847) (lf 3219847))) (node (node (lf 128104447402149) (lf 864774695634239512) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302198343) (lf 100059182432302) (lf 5302198343) (lf 5302198343)) (node (lf 111225898279995991730552880) (lf 8781442887394336833544) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 136352529055774) (lf 882806686598266936) (lf 136352529055774) (lf 136352529055774)))) (node (node (node (lf 11208417415) (lf 684626311687372816) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446957) (lf 123156845395998) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573265) (lf 1144014369366425654) (lf 123709085573265) (lf 123709085573265)) (node (lf 3162383) (lf 747675612059320334) (lf 3162383) (lf 3162383))) (node (node (lf 44531361898505) (lf 864770297587728400) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524279136309) (lf 1117009263874179102) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 7822338327135587500096) (lf 778319) (lf 778319)) (node (lf 3375437) (lf 936838887815741476) (lf 3375437) (lf 3375437))) (node (node (lf 29139809902597) (lf 83566373617688) (lf 29139809902597) (lf 29139809902597)) (node (lf 69823216705567) (lf 900814488306303020) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925227) (lf 9372062998708729348180) (lf 1925227) (lf 1925227)) (node (lf 819744752043212816) (lf 93467078787114) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 128105521160329) (lf 9371765728147973521432) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 123158187737134) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990869) (lf 7674701293364533772296) (lf 1990869) (lf 1990869)) (node (lf 123156845396003) (lf 1071961172301299772) (lf 123156845396003) (lf 123156845396003)))) (node (node (node (lf 92919001325703) (lf 819734300642754576) (lf 92919001325703) (lf 92919001325703)) (node (lf 132504104607913) (lf 105557411659806) (lf 132504104607913) (lf 132504104607913)) (node (lf 8855446076609772716176) (lf 9371873831031705026614) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227941) (lf 882783596854083598) (lf 3227941) (lf 3227941))) (node (node (lf 114910844559503) (lf 9371765723749927010320) (lf 114910844559503) (lf 114910844559503)) (node (lf 66524279021593) (lf 819747494782418984) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892515) (lf 1144037463540351040) (lf 1892515) (lf 1892515)) (node (lf 3424599) (lf 7010528451209908797478) (lf 3424599) (lf 3424599))) (node (node (lf 100616656707719) (lf 7084306412609045069848) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592313) (lf 7527136367765052981292) (lf 4362592313) (lf 4362592313)) (node (lf 62129856700463) (lf 7674485120582419595272) (lf 62129856700463) (lf 62129856700463)) (node (lf 774708756306296856) (lf 7231952435987167510576) (lf 774708756306296856) (lf 774708756306296856))) (node (node (lf 26941055131661) (lf 9150449835259330035736) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560226109437932765320) (lf 131956428636206) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2039929) (lf 801730896981164044) (lf 2039929) (lf 2039929)) (node (lf 136352529055790) (lf 1044939575745380414) (lf 136352529055790) (lf 136352529055790))))) (node (node (node (node (lf 1335431) (lf 131954482479162) (lf 1335431) (lf 1335431)) (node (lf 61027123601455) (lf 1008922874964770840) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929432590) (lf 1080969471201902644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 115457138711701987074490430) (lf 1071950177184858124) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 2885804043) (lf 7822176171160722800656) (lf 2885804043) (lf 2885804043)) (node (lf 33538930286629) (lf 15032860702) (lf 33538930286629) (lf 33538930286629)) (node (lf 2023623) (lf 123158724673594) (lf 2023623) (lf 2023623)) (node (lf 3391797) (lf 6494019616045590200356) (lf 3391797) (lf 3391797))) (node (node (lf 1253401) (lf 1008916277358034960) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 123156577075240) (lf 34638576115755) (lf 34638576115755)) (node (lf 16040911047) (lf 9372062992111659581512) (lf 16040911047) (lf 16040911047)) (node (lf 3457393) (lf 1044926379994873894) (lf 3457393) (lf 3457393))) (node (node (lf 57727649128485) (lf 9371720692151699734552) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 9150512896649229615148) (lf 1613893) (lf 1613893)) (node (lf 62129856913457) (lf 6494019600652427411464) (lf 62129856913457) (lf 62129856913457)) (node (lf 107214597963806) (lf 855781789896507442) (lf 107214597963806) (lf 107214597963806)))) (node (node (node (lf 1105927) (lf 123159530725460) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 1080956277062172702) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434513) (lf 1117009263874179124) (lf 62127843434513) (lf 62127843434513)) (node (lf 3514795) (lf 8590426124) (lf 3514795) (lf 3514795))) (node (node (lf 9664848006) (lf 9371720687753653223440) (lf 9664848006) (lf 9664848006)) (node (lf 105015642841255) (lf 1144024264971190302) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272217) (lf 139653010145338) (lf 15101272217) (lf 15101272217)) (node (lf 3473729) (lf 7010564478907416199204) (lf 3473729) (lf 3473729))) (node (node (lf 4362280977) (lf 8855391997673941401616) (lf 4362280977) (lf 4362280977)) (node (lf 69823350956091) (lf 1008919577503580200) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904835915977) (lf 9150539936938691559502) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408255) (lf 801734196187250730) (lf 3408255) (lf 3408255))) (node (node (lf 101716168335497) (lf 954846689523826712) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503843527) (lf 100059450884142) (lf 15503843527) (lf 15503843527)) (node (lf 16175194289) (lf 8560090965708674318344) (lf 16175194289) (lf 16175194289)) (node (lf 819747502097350696) (lf 101163660181560) (lf 819747502097350696) (lf 819747502097350696)))) (node (node (node (lf 22541666230281) (lf 7379382255796850196496) (lf 22541666230281) (lf 22541666230281)) (node (lf 62126769446929) (lf 3490037790) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353741) (lf 7822320307239519846454) (lf 132506252353741) (lf 132506252353741)) (node (lf 3424537) (lf 7010528438015769264142) (lf 3424537) (lf 3424537))) (node (node (lf 1140957193) (lf 954842291477315600) (lf 1140957193) (lf 1140957193)) (node (lf 31339772715033) (lf 139653010145310) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101264080) (lf 9371864829330008408128) (lf 15101264080) (lf 15101264080)) (node (lf 3359055) (lf 7674701308757696561188) (lf 3359055) (lf 3359055))) (node (node (lf 88255274414891845003001860) (lf 918817891967811608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216607263) (lf 123156845412396) (lf 69823216607263) (lf 69823216607263)) (node (lf 16040943787) (lf 9372063014101892137072) (lf 16040943787) (lf 16040943787)) (node (lf 918823943845543952) (lf 8560172049193664806954) (lf 918823943845543952) (lf 918823943845543952))) (node (node (lf 8560118009301034123400) (lf 927825091356999704) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147973) (lf 123158724673582) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523817079) (lf 882780302345797640) (lf 8523817079) (lf 8523817079)) (node (lf 1116987276527599660) (lf 1071964470836232252) (lf 1116987276527599660) (lf 1116987276527599660)))) (node (node (node (lf 92918464454789) (lf 918813493921300496) (lf 92918464454789) (lf 92918464454789)) (node (lf 1080969475564863656) (lf 116553870114846) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12544200349672429731908) (lf 9371900852629469298742) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3162407) (lf 78073915998222) (lf 3162407) (lf 3162407))) (node (node (lf 936845489248256136) (lf 954842291477364752) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101717107875993) (lf 1116985074618056744) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990851) (lf 7600977402648716738632) (lf 1990851) (lf 1990851)) (node (lf 3359067) (lf 6789194543922755797030) (lf 3359067) (lf 3359067))) (node (node (lf 1035920284480454790) (lf 7822176175558769311768) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362575929) (lf 8855301941074556616748) (lf 4362575929) (lf 4362575929)) (node (lf 110621361574202983892762670) (lf 6493992579054663139336) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 107212584730648) (lf 882802288551755824) (lf 107212584730648) (lf 107212584730648))) (node (node (lf 33538393350181) (lf 7822320290746845429784) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 1144050653250650158) (lf 5302231115) (lf 5302231115)) (node (lf 13872528070710259286072) (lf 882795691481792524) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 10939220020) (lf 1044942874280263748) (lf 10939220020) (lf 10939220020))))) (node (node (node (node (lf 872488965) (lf 927848738507571264) (lf 872488965) (lf 872488965)) (node (lf 61026049810471) (lf 1080987066072694808) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 1080973869248479284) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114775742) (lf 855780690384781324) (lf 17114775742) (lf 17114775742))) (node (node (lf 81000834017446539126980612) (lf 9371702673355143708688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 900825483422728222) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 123158993141818) (lf 1777753) (lf 1777753)) (node (lf 3424567) (lf 7010528450110397169700) (lf 3424567) (lf 3424567))) (node (node (lf 10268893321) (lf 7600977371862391160848) (lf 10268893321) (lf 10268893321)) (node (lf 11585104751532957909034) (lf 8855301938875533361192) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076870068535266164902) (lf 1008922878454431820) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375481) (lf 8560145025396877279270) (lf 3375481) (lf 3375481))) (node (node (lf 31339370061833) (lf 918817891967942680) (lf 31339370061833) (lf 31339370061833)) (node (lf 112713432342661) (lf 9150539918246993887276) (lf 112713432342661) (lf 112713432342661)) (node (lf 70926084153425) (lf 7674611221371986198536) (lf 70926084153425) (lf 70926084153425)) (node (lf 109964249595934) (lf 7231979458684443410482) (lf 109964249595934) (lf 109964249595934)))) (node (node (node (lf 4764852231) (lf 136354475565176) (lf 4764852231) (lf 4764852231)) (node (lf 26941189333009) (lf 94561490010142) (lf 26941189333009) (lf 26941189333009)) (node (lf 62127843385361) (lf 139653010145332) (lf 62127843385361) (lf 62127843385361)) (node (lf 3227913) (lf 6272631653468280750094) (lf 3227913) (lf 3227913))) (node (node (lf 13825597574) (lf 900799095143514128) (lf 13825597574) (lf 13825597574)) (node (lf 9076653869361651925142) (lf 1117004865827602462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 7527172407557188288576) (lf 778333) (lf 778333)) (node (lf 3227973) (lf 828752495416639524) (lf 3227973) (lf 3227973))) (node (node (lf 352291) (lf 1117015862554853392) (lf 352291) (lf 352291)) (node (lf 35738356146207) (lf 9150539916047970631720) (lf 35738356146207) (lf 35738356146207)) (node (lf 136905372803241) (lf 1144037464479875150) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539327) (lf 7231952432688632627242) (lf 3539327) (lf 3539327))) (node (node (lf 97318121808009) (lf 1143997876691959832) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259987013) (lf 1116992771199516718) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145169) (lf 828737106817253384) (lf 16175145169) (lf 16175145169)) (node (lf 1080971124227833896) (lf 882806690624864312) (lf 1080971124227833896) (lf 1080971124227833896)))) (node (node (node (lf 79790579942186610048679940) (lf 1008889889078575120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 91882494649641645491159056) (lf 109955994992670) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709085524113) (lf 9371846809433940754486) (lf 123709085524113) (lf 123709085524113)) (node (lf 3359007) (lf 7010555459613533536270) (lf 3359007) (lf 3359007))) (node (node (lf 5435957261) (lf 1143993478645448720) (lf 5435957261) (lf 5435957261)) (node (lf 35737953542169) (lf 7379472340983537303592) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 9150512907644345892928) (lf 843877) (lf 843877)) (node (lf 3490127) (lf 8560226089090658467876) (lf 3490127) (lf 3490127))) (node (node (lf 94569275629730) (lf 1080947480969068568) (lf 94569275629730) (lf 94569275629730)) (node (lf 139650863194294) (lf 918828887084269612) (lf 139650863194294) (lf 139650863194294)) (node (lf 1974477) (lf 792708304429219848) (lf 1974477) (lf 1974477)) (node (lf 123156242235408) (lf 1044928580629102634) (lf 123156242235408) (lf 123156242235408))) (node (node (lf 90067113590792198824411146) (lf 1116976278525132824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 1117004865827602478) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114800375) (lf 1044909888931430408) (lf 17114800375) (lf 17114800375)) (node (lf 10939220014) (lf 114357799878716) (lf 10939220014) (lf 10939220014)))) (node (node (node (lf 92919001391241) (lf 1080943082922557456) (lf 92919001391241) (lf 92919001391241)) (node (lf 8855301943827363070096) (lf 139646432870430) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1745093) (lf 9150666024534118629430) (lf 1745093) (lf 1745093)) (node (lf 3326247) (lf 8560172033800502018062) (lf 3326247) (lf 3326247))) (node (node (lf 1253509) (lf 1143993478645497872) (lf 1253509) (lf 1253509)) (node (lf 136902151184553) (lf 918826688061014056) (lf 136902151184553) (lf 136902151184553)) (node (lf 7047258181) (lf 9150503904843137646664) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 8560081975002093977638) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663461) (lf 9371702677753190219800) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362543153) (lf 1008916279237083180) (lf 4362543153) (lf 4362543153)) (node (lf 140203907735759) (lf 7231862342004387381256) (lf 140203907735759) (lf 140203907735759)) (node (lf 123156242300952) (lf 96765613670448) (lf 123156242300952) (lf 123156242300952))) (node (node (lf 11879686315) (lf 9371846792941266337816) (lf 11879686315) (lf 11879686315)) (node (lf 44535388872717) (lf 123157516566580) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130745) (lf 90168543707148) (lf 16712130745) (lf 16712130745)) (lf 136350381572148)))) (node (node (node (node (lf 4630618117) (lf 1080971125838446656) (lf 4630618117) (lf 4630618117)) (node (lf 34637770711055) (lf 9372026936926361485336) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416623758) (lf 123158993141812) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 70927023808577) (lf 101159096745996) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1171471) (lf 7084324422609508073488) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 123158187737118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901705) (lf 1080977167783411770) (lf 8120901705) (lf 8120901705)) (node (lf 3391803) (lf 765702105196740644) (lf 3391803) (lf 3391803))) (node (node (lf 14563877001) (lf 9150503874056812068880) (lf 14563877001) (lf 14563877001)) (node (lf 35738221977645) (lf 7822320299542938452008) (lf 35738221977645) (lf 35738221977645)) (node (lf 62129453998121) (lf 1080987069562355788) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473785) (lf 6567833617236861780010) (lf 3473785) (lf 3473785))) (node (node (lf 89464347826477860678565896) (lf 1116976278525034520) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 918844288368394372) (lf 1144037462198173740) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13577380161132323209296) (lf 792708305234821128) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 15033720862) (lf 8560172053591711318066) (lf 15033720862) (lf 15033720862)))) (node (node (node (lf 13355786375) (lf 684626310210977808) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688721) (lf 900814488306286622) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085573321) (lf 864791188308705334) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195149) (lf 738668412804562958) (lf 3195149) (lf 3195149))) (node (node (lf 26939175854093) (lf 1080943082922688528) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515577) (lf 1117005965339246622) (lf 1515577) (lf 1515577)) (node (lf 1007699) (lf 8855337980866691924032) (lf 1007699) (lf 1007699)) (node (lf 3408201) (lf 8781478931584518651940) (lf 3408201) (lf 3408201))) (node (node (lf 1400995) (lf 9372062961325334003728) (lf 1400995) (lf 1400995)) (node (lf 34638576148511) (lf 1144037461929738280) (lf 34638576148511) (lf 34638576148511)) (node (lf 1117024664621465768) (lf 1117015867118256212) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 89619861585936) (lf 882798990016872490) (lf 89619861585936) (lf 89619861585936))) (node (node (lf 128104447385737) (lf 7822239225953552613400) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 139646432919598) (lf 57729796874309) (lf 57729796874309)) (node (lf 1085498367650955440) (lf 1044909887320457224) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 878301994438541356) (lf 1044936277210497080) (lf 878301994438541356) (lf 878301994438541356)))) (node (node (node (lf 79791760605869320014209028) (lf 756683904920043536) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 106114751766673) (lf 136347495284766) (lf 106114751766673) (lf 106114751766673)) (node (lf 8265082710607389065360) (lf 9371864823832450269238) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3490079) (lf 7674674275065304383502) (lf 3490079) (lf 3490079))) (node (node (lf 44533509398537) (lf 7822239221555506102288) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524279119897) (lf 8855211866882985787432) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 9150539929242110165056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473749) (lf 6494019617145101828134) (lf 3473749) (lf 3473749))) (node (node (lf 30239724216359) (lf 756688303369289752) (lf 30239724216359) (lf 30239724216359)) (node (lf 17047216310) (lf 9150404810258172526636) (lf 17047216310) (lf 17047216310)) (node (lf 131957100478636) (lf 74775380721672) (lf 131957100478636) (lf 131957100478636)) (node (lf 1116982327450206224) (lf 7674647272159237783600) (lf 1116982327450206224) (lf 1116982327450206224))) (node (node (lf 15704875170) (lf 7600923333064909127704) (lf 15704875170) (lf 15704875170)) (node (lf 119311039013001) (lf 123159530078254) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577880247) (lf 78069352218636) (lf 16577880247) (lf 16577880247)) (node (lf 15033720878) (lf 7674728344649111994430) (lf 15033720878) (lf 15033720878)))) (node (node (node (lf 6198790635083801870468) (lf 756683905322778640) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 63225878470707) (lf 1080963973643681822) (lf 63225878470707) (lf 63225878470707)) (node (lf 729111) (lf 918839882200645690) (lf 729111) (lf 729111)) (node (lf 3309867) (lf 6494001601647080685604) (lf 3309867) (lf 3309867))) (node (node (lf 1237015) (lf 7822284257551779889168) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780456) (lf 1144006672784982056) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7449944167) (lf 1008922878185996360) (lf 7449944167) (lf 7449944167)) (node (lf 3228009) (lf 801732001727397926) (lf 3228009) (lf 3228009))) (node (node (lf 31339370061863) (lf 7084324427007554584600) (lf 31339370061863) (lf 31339370061863)) (node (lf 96718788228421268288241712) (lf 7600977387255553949740) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1144046262788374758) (lf 6494001586253917896712) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 92369915805726) (lf 882802292578353200) (lf 92369915805726) (lf 92369915805726))) (node (node (lf 26941189349415) (lf 8855355973274968883224) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249052440094493409292) (lf 15032860724) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835801273) (lf 792726996127137804) (lf 136904835801273) (lf 136904835801273)) (lf 123158390030390))))) (node (node (node (node (node (lf 1106053) (lf 15033720890) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 8855364980474223640600) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 927847081589604404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 115457138711704186634747998) (lf 882798990016725004) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 7379454317793767399556) (lf 7379454313390888255504) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538930286643) (lf 112155286781982) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777863) (lf 1116998268757737530) (lf 1777863) (lf 1777863)) (node (lf 3244337) (lf 7674593222366639472676) (lf 3244337) (lf 3244337))) (node (node (lf 12282175639) (lf 7527172381168909221904) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399019) (lf 9371765736944066543656) (lf 34638710399019) (lf 34638710399019)) (node (lf 15638257863) (lf 1144037464077221960) (lf 15638257863) (lf 15638257863)) (node (lf 3375473) (lf 855775192826740774) (lf 3375473) (lf 3375473))) (node (node (lf 57727112241161) (lf 1008900884731887640) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 9371864818334892130348) (lf 565315) (lf 565315)) (node (lf 1974385) (lf 7674593206973476683784) (lf 1974385) (lf 1974385)) (node (lf 10939170846) (lf 8560118010396182773810) (lf 10939170846) (lf 10939170846)))) (node (node (node (lf 1351813) (lf 123158993854540) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122137102) (lf 819747494782369822) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523155985) (lf 1117005965339246644) (lf 44535523155985) (lf 44535523155985)) (node (lf 3219847) (lf 114354578489356) (lf 3219847) (lf 3219847))) (node (node (lf 81604190059559036492267526) (lf 1008900884195016720) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802505339063) (lf 123158724673566) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885013) (lf 1144030862041055290) (lf 16711885013) (lf 16711885013)) (node (lf 3375425) (lf 8560081973902582349860) (lf 3375425) (lf 3375425))) (node (node (lf 2080579601) (lf 9150512881256066826256) (lf 2080579601) (lf 2080579601)) (node (lf 35738356244535) (lf 1008918477991936040) (lf 35738356244535) (lf 35738356244535)) (node (lf 108807751488355205487591464) (lf 9372062994310682837068) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3416479) (lf 8560081977201117233194) (lf 3416479) (lf 3416479))) (node (node (lf 101716705222823) (lf 900803493190074392) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893181639) (lf 105557411659822) (lf 13893181639) (lf 13893181639)) (node (lf 13577380161131920359472) (lf 6789203534629336137736) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 139651063988254) (lf 936849882932019256) (lf 139651063988254) (lf 139651063988254)))) (node (node (node (lf 13356032135) (lf 6715299469142098378768) (lf 13356032135) (lf 13356032135)) (node (lf 35737416572945) (lf 1080958476085461022) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595473) (lf 1008911881861595190) (lf 132505178595473) (lf 132505178595473)) (node (lf 3293455) (lf 6494019603950962294798) (lf 3293455) (lf 3293455))) (node (node (lf 3288473615) (lf 900799095143563280) (lf 3288473615) (lf 3288473615)) (node (lf 35737953558569) (lf 1144030862041055262) (lf 35737953558569) (lf 35737953558569)) (node (lf 1040479) (lf 1008918479602548800) (lf 1040479) (lf 1040479)) (node (lf 3391821) (lf 1044925280483246116) (lf 3391821) (lf 3391821))) (node (node (lf 55528894308389) (lf 83566776270872) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638307647519) (lf 918828887084220460) (lf 34638307647519) (lf 34638307647519)) (node (lf 7449960491) (lf 1117024664016584816) (lf 7449960491) (lf 7449960491)) (node (lf 89619861815312) (lf 7674701312056231444522) (lf 89619861815312) (lf 89619861815312))) (node (node (lf 8560118009301034123428) (lf 864774695634288664) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135164195684672269221896) (lf 1080969471201902638) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2040021) (lf 8560145008904202862600) (lf 2040021) (lf 2040021)) (node (lf 123156846370860) (lf 104462195081276) (lf 123156846370860) (lf 123156846370860)))) (node (node (node (lf 110511187370119) (lf 79168729759760) (lf 110511187370119) (lf 110511187370119)) (node (lf 132503030800529) (lf 109955995041822) (lf 132503030800529) (lf 132503030800529)) (node (lf 696403) (lf 1008922876978036790) (lf 696403) (lf 696403)) (node (lf 3260709) (lf 936826793187835918) (lf 3260709) (lf 3260709))) (node (node (lf 114910844559497) (lf 864770297587777552) (lf 114910844559497) (lf 114910844559497)) (node (lf 106115288719529) (lf 900812289283047464) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990891) (lf 9150666030031676768320) (lf 1990891) (lf 1990891)) (node (lf 3473751) (lf 7674611237864660615206) (lf 3473751) (lf 3473751))) (node (node (lf 127005875314855) (lf 7379454317788934766616) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592305) (lf 7600923344060025405484) (lf 4362592305) (lf 4362592305)) (node (lf 69826438094895) (lf 8559928836122088685576) (lf 69826438094895) (lf 69826438094895)) (node (lf 878296495538143256) (lf 8560118009296671146032) (lf 878296495538143256) (lf 878296495538143256))) (node (node (lf 33538124898341) (lf 9371810764144247308312) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 136354475212846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 70926621024313) (lf 828752495148040204) (lf 70926621024313) (lf 70926621024313)) (node (lf 139651063988270) (lf 1071961173509652542) (lf 139651063988270) (lf 139651063988270))))) (node (node (node (node (lf 1597575) (lf 136350381572154) (lf 1597575) (lf 1597575)) (node (lf 61026184060943) (lf 8855392002071987912728) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644899552838074382) (lf 1116998268757737524) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 115457101795695841518534718) (lf 93467078639628) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 42334217707533) (lf 1008898685171728400) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363464596172608782372) (lf 131948912001054) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1630359) (lf 1080973869248479290) (lf 1630359) (lf 1630359)) (node (lf 3522869) (lf 6567806592340562624548) (lf 3522869) (lf 3522869))) (node (node (lf 3825410057) (lf 8855337954478412857360) (lf 3825410057) (lf 3825410057)) (node (lf 11584834534455804051498) (lf 1080956277062320168) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16040911015) (lf 7822347340931912024140) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 1071947978161750054) (lf 3482023) (lf 3482023))) (node (node (lf 31338833158153) (lf 83566373748760) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 9371873825534146887724) (lf 46734412161093) (lf 46734412161093)) (node (lf 70926084202577) (lf 6789167505832317108232) (lf 70926084202577) (lf 70926084202577)) (node (lf 10939219998) (lf 1044932977064640562) (lf 10939219998) (lf 10939219998)))) (node (node (node (lf 1006706695) (lf 123159530987604) (lf 1006706695) (lf 1006706695)) (node (lf 26941189365777) (lf 1116985074618007582) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843418185) (lf 1144030862041055284) (lf 62127843418185) (lf 62127843418185)) (node (lf 3547567) (lf 104462195081228) (lf 3547567) (lf 3547567))) (node (node (lf 113259362508934) (lf 79168327237648) (lf 113259362508934) (lf 113259362508934)) (node (lf 105015642742935) (lf 954875276826345502) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 1117024657037197370) (lf 16711885001) (lf 16711885001)) (node (lf 3522881) (lf 8560090981101837107236) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 9150539902853831098384) (lf 1335331) (lf 1335331)) (node (lf 35738356211759) (lf 9150512894450206359592) (lf 35738356211759) (lf 35738356211759)) (node (lf 136904835915945) (lf 9371900865823608832078) (lf 136904835915945) (lf 136904835915945)) (node (lf 3441023) (lf 7010564482205951082538) (lf 3441023) (lf 3441023))) (node (node (lf 128105521160359) (lf 123155503284248) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893165191) (lf 864791188308672558) (lf 13893165191) (lf 13893165191)) (node (lf 132507192074449) (lf 828737102253850632) (lf 132507192074449) (lf 132507192074449)) (node (lf 92369915953192) (lf 7674701319752812838968) (lf 92369915953192) (lf 92369915953192)))) (node (node (node (lf 40133852274697) (lf 7526956208386795044880) (lf 40133852274697) (lf 40133852274697)) (node (lf 91880723694654925561987088) (lf 100059182383134) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085556881) (lf 1008916279908171830) (lf 123709085556881) (lf 123709085556881)) (node (lf 3473689) (lf 8560054940210190172174) (lf 3473689) (lf 3473689))) (node (node (lf 26939175837705) (lf 123154966413328) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524279136297) (lf 1117024657037197342) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843416) (lf 7822347334334842257472) (lf 1843416) (lf 1843416)) (node (lf 3408207) (lf 8560145024297365651492) (lf 3408207) (lf 3408207))) (node (node (lf 88255274414894044026257412) (lf 927825091356770328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96114251527134608856891438) (lf 1080958476085477420) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1974507) (lf 127551939608659) (lf 1974507) (lf 1974507)) (node (lf 918841536031588368) (lf 882798994043469866) (lf 918841536031588368) (lf 918841536031588368))) (node (node (lf 8560118009301034107016) (lf 954846689523875864) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035271) (lf 1117002666804314158) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121147447) (lf 8560226073697495678984) (lf 8121147447) (lf 8121147447)) (node (lf 10939170862) (lf 107760730013756) (lf 10939170862) (lf 10939170862)))) (node (node (node (lf 110510650499205) (lf 927820693310259216) (lf 110510650499205) (lf 110510650499205)) (node (lf 1080961228892078224) (lf 15032811550) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1531274456747122770) (lf 1080987068085960758) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 3211559) (lf 8560145012202737745934) (lf 3211559) (lf 3211559))) (node (node (lf 114361021636750) (lf 123154966462480) (lf 114361021636750) (lf 114361021636750)) (node (lf 136901614297257) (lf 1144006672784932904) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990819) (lf 7822338331533634011208) (lf 1990819) (lf 1990819)) (node (lf 3391835) (lf 792724797909237798) (lf 3391835) (lf 3391835))) (node (node (lf 8486322021408760414342) (lf 1008898685708599320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362575921) (lf 9150449846254446313516) (lf 4362575921) (lf 4362575921)) (node (lf 140203907735787) (lf 6789140484234552836104) (lf 140203907735787) (lf 140203907735787)) (node (lf 878307490654584856) (lf 936845484885508144) (lf 878307490654584856) (lf 878307490654584856))) (node (node (lf 26941055082509) (lf 1008916277894905880) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181279307) (lf 100059450884148) (lf 7181279307) (lf 7181279307)) (node (lf 13872496543862660726840) (lf 936838887815544844) (lf 13872496543862660726840) (lf 13872496543862660726840)) (node (lf 15033720884) (lf 1044949471350030416) (lf 15033720884) (lf 15033720884))))) (node (node (node (node (lf 2483101701) (lf 954870336271843392) (lf 2483101701) (lf 2483101701)) (node (lf 34637770743823) (lf 1117015863091724312) (lf 34637770743823) (lf 34637770743823)) (node (lf 130855844044998) (lf 1117002666804314164) (lf 130855844044998) (lf 130855844044998)) (node (lf 17114710206) (lf 1044931877552914444) (lf 17114710206) (lf 17114710206))) (node (node (lf 9887797121270329483274) (lf 774698303832293392) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 31339772796967) (lf 918839882200645662) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 1117004865827602490) (lf 5973385289) (lf 5973385289)) (node (lf 3506487) (lf 7674611236765148987428) (lf 3506487) (lf 3506487))) (node (node (lf 12416393367) (lf 7822338300747308433424) (lf 12416393367) (lf 12416393367)) (node (lf 35738222026805) (lf 9150449844055423057960) (lf 35738222026805) (lf 35738222026805)) (node (lf 1908841) (lf 8855392030659290234956) (lf 1908841) (lf 1908841)) (node (lf 3408249) (lf 8560226090190170095654) (lf 3408249) (lf 3408249))) (node (node (lf 57728186064937) (lf 954846689523777560) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747289221) (lf 9371900847131911159852) (lf 117111747289221) (lf 117111747289221)) (node (lf 70926084153393) (lf 8781415865796572561416) (lf 70926084153393) (lf 70926084153393)) (node (lf 112163272884254) (lf 7674701316454277955634) (lf 112163272884254) (lf 112163272884254)))) (node (node (node (lf 9597689991) (lf 136354475827320) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688745) (lf 819749693805658142) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858317001) (lf 1117024657037197364) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293449) (lf 738668408241160206) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 918813493921431568) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 1144026463994478622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 7600959383852160712768) (lf 761931) (lf 761931)) (node (lf 3293509) (lf 7010591500505180471332) (lf 3293509) (lf 3293509))) (node (node (lf 417827) (lf 1144037460319125520) (lf 417827) (lf 417827)) (node (lf 69823350956079) (lf 9371900844932887904296) (lf 69823350956079) (lf 69823350956079)) (node (lf 132506789159081) (lf 9150666037728258162766) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244417) (lf 8560118005998136262698) (lf 3244417) (lf 3244417))) (node (node (lf 128104984289445) (lf 7084369463003828371480) (lf 128104984289445) (lf 128104984289445)) (node (lf 40136939708425) (lf 105557411708974) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145137) (lf 855758700152324104) (lf 16175145137) (lf 16175145137)) (node (lf 94568939110444) (lf 8560226100085774745656) (lf 94568939110444) (lf 94568939110444)))) (node (node (node (lf 79791760605864921497911300) (lf 8855121781696298680336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91882494649641645356941328) (lf 116553870065694) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132505178546321) (lf 1008918478931460150) (lf 132505178546321) (lf 132505178546321)) (node (lf 3408159) (lf 8560081961807954444302) (lf 3408159) (lf 3408159))) (node (node (lf 44533509398541) (lf 819734300911386640) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524816023605) (lf 7527046293573482151976) (lf 66524816023605) (lf 66524816023605)) (node (lf 876645) (lf 9371873836529263165504) (lf 876645) (lf 876645)) (node (lf 3539279) (lf 936838891037130788) (lf 3539279) (lf 3539279))) (node (node (lf 774711505958748292) (lf 1116976278524903448) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 139650863194294) (lf 123156845461548) (lf 139650863194294) (lf 139650863194294)) (node (lf 1974445) (lf 74770817318920) (lf 1974445) (lf 1974445)) (node (lf 123158389719056) (lf 6789203556619568693296) (lf 123158389719056) (lf 123158389719056))) (node (node (lf 90068884478223274941366282) (lf 1143997876692008984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906181) (lf 954876376337989678) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712130791) (lf 738668406630367244) (lf 16712130791) (lf 16712130791)) (node (lf 109964249595950) (lf 1071984262045827132) (lf 109964249595950) (lf 109964249595950)))) (node (node (node (lf 110511187435657) (lf 1116971880478392336) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466419) (lf 100059450884126) (lf 1466419) (lf 1466419)) (node (lf 778329) (lf 9372026953419035902006) (lf 778329) (lf 778329)) (node (lf 3457321) (lf 8560226076996030562318) (lf 3457321) (lf 3457321))) (node (node (lf 1745049) (lf 7379562399781945344016) (lf 1745049) (lf 1745049)) (node (lf 136902151184537) (lf 123156577026088) (lf 136902151184537) (lf 136902151184537)) (node (lf 7047258149) (lf 1008919579651063880) (lf 7047258149) (lf 7047258149)) (node (lf 3162467) (lf 6789203551122010554406) (lf 3162467) (lf 3162467))) (node (node (lf 31338833174565) (lf 774702701878804504) (lf 31338833174565) (lf 31338833174565)) (node (lf 70922862534705) (lf 8855337969871575646252) (lf 70922862534705) (lf 70922862534705)) (node (lf 140203773485263) (lf 7674584199774221926408) (lf 140203773485263) (lf 140203773485263)) (node (lf 123158389784600) (lf 7231979457584931782704) (lf 123158389784600) (lf 123158389784600))) (node (node (lf 11611234469) (lf 7600977376260437671960) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493458500) (lf 105557411708980) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16712016089) (lf 765703198936973324) (lf 16712016089) (lf 16712016089)) (lf 139648916504628)))) (node (node (node (node (lf 4630814725) (lf 1116999922857476160) (lf 4630814725) (lf 4630814725)) (node (lf 61027123585063) (lf 9372062965723380514840) (lf 61027123585063) (lf 61027123585063)) (node (lf 130855776862350) (lf 1080976068271767604) (lf 130855776862350) (lf 130855776862350)) (node (lf 70927023743041) (lf 1044936275599491084) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 25840603766799) (lf 7379472327789397770256) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015777091763) (lf 1080969471201902622) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973286937) (lf 1117005965339246650) (lf 5973286937) (lf 5973286937)) (node (lf 3178813) (lf 6789194542823244169252) (lf 3178813) (lf 3178813))) (node (node (lf 14564139161) (lf 9371864802941729341456) (lf 14564139161) (lf 14564139161)) (node (lf 11658630518499585720364) (lf 1008916278968647720) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 66527500509225) (lf 1117015866581385292) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506553) (lf 6789194546121779052586) (lf 3506553) (lf 3506553))) (node (node (lf 97318121824421) (lf 1143997876691910680) (lf 97318121824421) (lf 97318121824421)) (node (lf 954873085387358340) (lf 9150666019036560490540) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13577380161132323209264) (lf 7010555456314998652936) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 15033983006) (lf 936846587618525234) (lf 15033983006) (lf 15033983006)))) (node (node (node (lf 10134610055) (lf 6198790635077291409424) (lf 10134610055) (lf 10134610055)) (node (lf 35737416605737) (lf 918828887084204062) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595529) (lf 927841584031416374) (lf 132505178595529) (lf 132505178595529)) (node (lf 3244301) (lf 6272640660667535507470) (lf 3244301) (lf 3244301))) (node (node (lf 44531361898509) (lf 1116971880478523408) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558581) (lf 1144027563506122782) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007691) (lf 9150485886046581620800) (lf 1007691) (lf 1007691)) (node (lf 3424585) (lf 828752499980042276) (lf 3424585) (lf 3424585))) (node (node (lf 1466531) (lf 756688302966554648) (lf 1466531) (lf 1466531)) (node (lf 69823216705591) (lf 9150666016837537234984) (lf 69823216705591) (lf 69823216705591)) (node (lf 1080992019110232232) (lf 1144037464882528340) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 107212047630352) (lf 936842186350624810) (lf 107212047630352) (lf 107212047630352))) (node (node (lf 101716705222793) (lf 1008906382290108440) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 900825483422728238) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023667) (lf 1071931485487333384) (lf 2023667) (lf 2023667)) (node (lf 94568939208748) (lf 882809985133166652) (lf 94568939208748) (lf 94568939208748)))) (node (node (node (lf 84122371432583) (lf 774698303697960976) (lf 84122371432583) (lf 84122371432583)) (node (lf 132504104607917) (lf 139646432821278) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855378520966094717072) (lf 1008919578443104310) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3522847) (lf 8560117990604973473806) (lf 3522847) (lf 3522847))) (node (node (lf 82209907429028706310520840) (lf 1008906381753237520) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 35737953443865) (lf 9150359772062875484200) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 9371900858127027437632) (lf 1925351) (lf 1925351)) (node (lf 3539285) (lf 6567806593440074252326) (lf 3539285) (lf 3539285))) (node (node (lf 56628003282983) (lf 756688303771942936) (lf 56628003282983) (lf 56628003282983)) (node (lf 1581121) (lf 123156845510700) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 6272532570977943535624) (lf 1957999) (lf 1957999)) (node (lf 1116999919636250640) (lf 801737499285536816) (lf 1116999919636250640) (lf 1116999919636250640))) (node (node (lf 1417261) (lf 7822284261949826400280) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1080980466318344238) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114783975) (lf 747687700647411724) (lf 17114783975) (lf 17114783975)) (node (lf 15033983022) (lf 8560172060188781084734) (lf 15033983022) (lf 15033983022)))) (node (node (node (lf 7379382255801213173892) (lf 756683905725431824) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92487031319406406334308386) (lf 1116992771199516702) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 974919) (lf 927847081589604410) (lf 974919) (lf 974919)) (node (lf 3457327) (lf 6567788577942053109796) (lf 3457327) (lf 3457327))) (node (node (lf 2080579607) (lf 1008911879311458320) (lf 2080579607) (lf 2080579607)) (node (lf 1116998273120780440) (lf 7084369471799921393704) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7047274535) (lf 8855392028460266979400) (lf 7047274535) (lf 7047274535)) (node (lf 3309929) (lf 828753594928267302) (lf 3309929) (lf 3309929))) (node (node (lf 26940786663433) (lf 7379472332187444281368) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691389105) (lf 7822338316140471222316) (lf 106115691389105) (lf 106115691389105)) (node (lf 1080995317913796814) (lf 6567788562548890320904) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 107213658325022) (lf 8560226095687728234544) (lf 107213658325022) (lf 107213658325022))) (node (node (lf 34637904994347) (lf 9150503878454858579992) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027432133) (lf 136347495383092) (lf 14027432133) (lf 14027432133)) (node (lf 1121531562716496056) (lf 801734195516096524) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1080963977066709046))))) (node (node (node (node (node (lf 1335429) (lf 15033983034) (lf 1335429) (lf 1335429)) (node (lf 61026184060967) (lf 9150512885654113337368) (lf 61026184060967) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 954868679756480564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 115457138711704186634616894) (lf 936842186350477324) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1006739467) (lf 7527028265980833103888) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 113254932627486) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023641) (lf 1144019866924613690) (lf 2023641) (lf 2023641)) (node (lf 3309873) (lf 8560036937906308562980) (lf 3309873) (lf 3309873))) (node (node (lf 12282159239) (lf 7600959357463881646096) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 900812289283145768) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 9150666034429723279432) (lf 15638257831) (lf 15638257831)) (node (lf 3408241) (lf 882796790993616934) (lf 3408241) (lf 3408241))) (node (node (lf 31339370061861) (lf 8855211858086892765208) (lf 31339370061861) (lf 31339370061861)) (node (lf 1614019) (lf 7822347323339725979692) (lf 1614019) (lf 1614019)) (node (lf 70926084202601) (lf 8560036922513145774088) (lf 70926084202601) (lf 70926084202601)) (node (lf 13086654494) (lf 8781478939281100046386) (lf 13086654494) (lf 13086654494)))) (node (node (node (lf 1613957) (lf 123158994116684) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 900812289282998302) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 123159530078260) (lf 62127843434569) (lf 62127843434569)) (node (lf 3252619) (lf 127550328635404) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723237347941498886) (lf 8855211853688846254096) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101717107859607) (lf 1080973869248479262) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 131956428636218) (lf 15101272265) (lf 15101272265)) (node (lf 3408193) (lf 792723702961012772) (lf 3408193) (lf 3408193))) (node (node (lf 4362330137) (lf 9371873810140984098832) (lf 4362330137) (lf 4362330137)) (node (lf 35738356244527) (lf 8855355982071061905448) (lf 35738356244527) (lf 35738356244527)) (node (lf 108807751488355205353373736) (lf 1008922878588649550) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359103) (lf 792727001495896106) (lf 3359103) (lf 3359103))) (node (node (lf 97318121824393) (lf 918817891967991832) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503794375) (lf 15032811566) (lf 15503794375) (lf 15503794375)) (node (lf 16175194345) (lf 801715504489578504) (lf 16175194345) (lf 16175194345)) (node (lf 878296496611885096) (lf 1044936275599523896) (lf 878296496611885096) (lf 878296496611885096)))) (node (node (node (lf 7305658333200028598407) (lf 684626312090026000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 1116987273641295902) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556937) (lf 8855301946572114755638) (lf 123709085556937) (lf 123709085556937)) (node (lf 3457297) (lf 6789167509130851991566) (lf 3457297) (lf 3457297))) (node (node (lf 5435957263) (lf 918813493921480720) (lf 5435957263) (lf 5435957263)) (node (lf 35737953558553) (lf 131956428636190) (lf 35737953558553) (lf 35737953558553)) (node (lf 778271) (lf 8855355995265201438784) (lf 778271) (lf 778271)) (node (lf 3457357) (lf 1071946878650122276) (lf 3457357) (lf 3457357))) (node (node (lf 55528894341157) (lf 864774695634059288) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672815) (lf 927836086473179180) (lf 69823216672815) (lf 69823216672815)) (node (lf 1958123) (lf 1144046261780856944) (lf 1958123) (lf 1958123)) (node (lf 864780748316999696) (lf 8781505956480817807402) (lf 864780748316999696) (lf 864780748316999696))) (node (node (lf 8560081976655523119240) (lf 900803493190123544) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877768) (lf 1116998268757737518) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16644980948) (lf 8781505937789120135176) (lf 16644980948) (lf 16644980948)) (node (lf 123158389948460) (lf 936856480001851452) (lf 123158389948460) (lf 123158389948460)))) (node (node (node (lf 110512261111943) (lf 864770297587548176) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607889) (lf 112155286732830) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 8855392018564662329398) (lf 1744981) (lf 1744981)) (node (lf 3309861) (lf 1044913185855340558) (lf 3309861) (lf 3309861))) (node (node (lf 96766755192968) (lf 900799095143612432) (lf 96766755192968) (lf 96766755192968)) (node (lf 106115288719513) (lf 123156576976936) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925315) (lf 9372026958916594040896) (lf 1925315) (lf 1925315)) (node (lf 3490135) (lf 765703204708368422) (lf 3490135) (lf 3490135))) (node (node (lf 819747502366670982) (lf 7527028270378879615000) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 70922862583857) (lf 7822284272944942678060) (lf 70922862583857) (lf 70922862583857)) (node (lf 110621361578709332567834670) (lf 6125057697579801018376) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 107212584632344) (lf 828759097049808944) (lf 107212584632344) (lf 107212584632344))) (node (node (lf 24741897609229) (lf 7527172385566955733016) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 139653010145326) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13872528070710259417176) (lf 90163980304396) (lf 13872528070710259417176) (lf 13872528070710259417176)) (node (lf 100066497314868) (lf 8560226106682844512324) (lf 100066497314868) (lf 100066497314868))))) (node (node (node (node (lf 106663500628100) (lf 900827140743299136) (lf 106663500628100) (lf 106663500628100)) (node (lf 34637770743847) (lf 9150539907251877609496) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967751) (lf 1144019866924613684) (lf 131405666967751) (lf 131405666967751)) (node (lf 140204310388927) (lf 828759092217905164) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 9887652990688889487364) (lf 8855193839290336739344) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1387141674337476658) (lf 136347495383070) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 2023575) (lf 1117002666804314170) (lf 2023575) (lf 2023575)) (node (lf 3359031) (lf 6789167521225479897124) (lf 3359031) (lf 3359031))) (node (node (lf 5973155865) (lf 9150485859658302554128) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751533025091634) (lf 7379562412976084877352) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16577781927) (lf 1008919579919499340) (lf 16577781927) (lf 16577781927)) (node (lf 3506545) (lf 91268055531558) (lf 3506545) (lf 3506545))) (node (node (lf 57728185999397) (lf 864774695634190360) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 1008922876306948140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 70926084202545) (lf 765686707470549000) (lf 70926084202545) (lf 70926084202545)) (node (lf 13086703646) (lf 1071954575231516722) (lf 13086703646) (lf 13086703646)))) (node (node (node (lf 2617319431) (lf 131956429054064) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688749) (lf 1144006672784883742) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388905489) (lf 131956428636212) (lf 44535388905489) (lf 44535388905489)) (node (lf 3178761) (lf 114357799878668) (lf 3178761) (lf 3178761))) (node (node (lf 113259362508934) (lf 819734300642885648) (lf 113259362508934) (lf 113259362508934)) (node (lf 7010591510958326464662) (lf 123158993141790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564270233) (lf 1144046255204073530) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 8781451909986754379812) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 9371900831738748370960) (lf 303139) (lf 303139)) (node (lf 35738356211743) (lf 1008922876038512680) (lf 35738356211743) (lf 35738356211743)) (node (lf 128108608430249) (lf 1080987069696573518) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473791) (lf 8560090984400371990570) (lf 3473791) (lf 3473791))) (node (node (lf 128104447402121) (lf 1080947480969248792) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486430125394151096454) (lf 954863182198259758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192074417) (lf 7674674271766769500168) (lf 132507192074417) (lf 132507192074417)) (node (lf 123156577935400) (lf 855785092860592184) (lf 123156577935400) (lf 123156577935400)))) (node (node (node (lf 40134926016521) (lf 7600743184681767469072) (lf 40134926016521) (lf 40134926016521)) (node (lf 91882494649641645491191848) (lf 3892690974) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 132505178579089) (lf 8855337975369133785142) (lf 132505178579089) (lf 132505178579089)) (node (lf 3490073) (lf 6789194530728616263694) (lf 3490073) (lf 3490073))) (node (node (lf 44531361882121) (lf 1080943082922737680) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136281) (lf 1144046255204073502) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843408) (lf 1008919579114192960) (lf 1843408) (lf 1843408)) (node (lf 3440975) (lf 8781505953182282924068) (lf 3440975) (lf 3440975))) (node (node (lf 95119098552453) (lf 954846689523646488) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200686117047) (lf 1116987273641312300) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925325) (lf 639585914816921608) (lf 1925325) (lf 1925325)) (node (lf 954852740864573456) (lf 8560226092389193351210) (lf 954852740864573456) (lf 954852740864573456))) (node (node (lf 32438747504683) (lf 123155503333400) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614601) (lf 954875276826345518) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523800631) (lf 8781587002582412951560) (lf 8523800631) (lf 8523800631)) (node (lf 13086654510) (lf 1044949469739221052) (lf 13086654510) (lf 13086654510)))) (node (node (node (lf 110511187370117) (lf 954842291477135376) (lf 110511187370117) (lf 110511187370117)) (node (lf 1080969475564863632) (lf 131948911951902) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1531272257522516036) (lf 1117015865104990262) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227943) (lf 855762003116408846) (lf 3227943) (lf 3227943))) (node (node (lf 936845489248256136) (lf 1080943082922786832) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 136901614297241) (lf 864783491727261736) (lf 136901614297241) (lf 136901614297241)) (node (lf 1597603) (lf 1008918480139419720) (lf 1597603) (lf 1597603)) (node (lf 3490139) (lf 7010555472807673069606) (lf 3490139) (lf 3490139))) (node (node (lf 1035927981061849222) (lf 8855193843688383250456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 70922862567473) (lf 7527172396562072010796) (lf 70922862567473) (lf 70922862567473)) (node (lf 140203907735783) (lf 738665109706276872) (lf 140203907735783) (lf 140203907735783)) (node (lf 918823944382414872) (lf 1044931877553012784) (lf 918823944382414872) (lf 918823944382414872))) (node (node (lf 33538393350157) (lf 8855337958876459368472) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 918834384642424884) (lf 1679437) (lf 1679437)) (node (lf 113643749955258445145505848) (lf 1044925280483049484) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 15033983028) (lf 1071984263253835880) (lf 15033983028) (lf 15033983028))))) (node (node (node (node (lf 4630585349) (lf 123158188548160) (lf 4630585349) (lf 4630585349)) (node (lf 61027123585067) (lf 1144037460855996440) (lf 61027123585067) (lf 61027123585067)) (node (lf 114363102445710) (lf 1144024264971190324) (lf 114363102445710) (lf 114363102445710)) (node (lf 140204243271870) (lf 96765613572108) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 9887797121270128132100) (lf 774698304234946576) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638307680295) (lf 927847081589604382) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 1144026463994478650) (lf 8120901717) (lf 8120901717)) (node (lf 3522871) (lf 8560054952304818077732) (lf 3522871) (lf 3522871))) (node (node (lf 101715094462601) (lf 1008918476381323280) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738222026797) (lf 7527172394363048755240) (lf 35738222026797) (lf 35738222026797)) (node (lf 66528037642313) (lf 9150539935839179931724) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424633) (lf 1044926381605847078) (lf 3424633) (lf 3424633))) (node (node (lf 57727649128457) (lf 123155503235096) (lf 57727649128457) (lf 57727649128457)) (node (lf 954875284611965122) (lf 1080987067414872108) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 62129454063665) (lf 6567833598545164107784) (lf 62129454063665) (lf 62129454063665)) (node (lf 113262784528414) (lf 8560145031993947045938) (lf 113262784528414) (lf 113262784528414)))) (node (node (node (lf 10134560903) (lf 139653010448510) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622097) (lf 94561892663326) (lf 35737416622097) (lf 35737416622097)) (node (lf 123709085573325) (lf 1144046255204073524) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326217) (lf 7010501416418004992014) (lf 3326217) (lf 3326217))) (node (node (lf 9346855575561) (lf 954842291477266448) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 123159127375902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007709) (lf 7822320312737077985344) (lf 1007709) (lf 1007709)) (node (lf 3342661) (lf 7674674287159932289060) (lf 3342661) (lf 3342661))) (node (node (lf 1351843) (lf 9150666003643397701648) (lf 1351843) (lf 1351843)) (node (lf 69823350956063) (lf 1080987067146436648) (lf 69823350956063) (lf 69823350956063)) (node (lf 136904835670185) (lf 9372062995410194464846) (lf 136904835670185) (lf 136904835670185)) (node (lf 734170311808974864) (lf 828755798514925610) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 101716168319113) (lf 7379517368183718068248) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 15032860718) (lf 44535120453641) (lf 44535120453641)) (node (lf 16174948529) (lf 882780298319200264) (lf 16174948529) (lf 16174948529)) (node (lf 94568939159596) (lf 936849886153408568) (lf 94568939159596) (lf 94568939159596)))) (node (node (node (lf 79791760605869319544422404) (lf 9150269686876188377104) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 106114751766697) (lf 15032762398) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353681) (lf 8855355989767643299894) (lf 132506252353681) (lf 132506252353681)) (node (lf 3440927) (lf 7010564466812788293646) (lf 3440927) (lf 3440927))) (node (node (lf 3288473609) (lf 7084369458605781860368) (lf 3288473609) (lf 3288473609)) (node (lf 31339638497305) (lf 7822194198753371848744) (lf 31339638497305) (lf 31339638497305)) (node (lf 876647) (lf 1008922877649125440) (lf 876647) (lf 876647)) (node (lf 3375445) (lf 1044925282094219300) (lf 3375445) (lf 3375445))) (node (node (lf 92370051022980) (lf 1143997876691779608) (lf 92370051022980) (lf 92370051022980)) (node (lf 17047224511) (lf 7527091331768779194412) (lf 17047224511) (lf 17047224511)) (node (lf 16174915757) (lf 882780298318807048) (lf 16174915757) (lf 16174915757)) (node (lf 1080953530431176720) (lf 801737494722134064) (lf 1080953530431176720) (lf 1080953530431176720))) (node (node (lf 90068884532266470469812234) (lf 7379562404179991855128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595131529) (lf 123159127375918) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712130743) (lf 765690004797243404) (lf 16712130743) (lf 16712130743)) (node (lf 112163272884270) (lf 127551939608636) (lf 112163272884270) (lf 112163272884270)))) (node (node (node (lf 110512261177481) (lf 1143993478645268496) (lf 110512261177481) (lf 110512261177481)) (node (lf 32439284441139) (lf 864791188308672542) (lf 32439284441139) (lf 32439284441139)) (node (lf 729159) (lf 9372062982216054931510) (lf 729159) (lf 729159)) (node (lf 3162411) (lf 1044913187466313742) (lf 3162411) (lf 3162411))) (node (node (lf 1745029) (lf 7527136352371890192400) (lf 1745029) (lf 1745029)) (node (lf 136901614182553) (lf 1080956277062271016) (lf 136901614182553) (lf 136901614182553)) (node (lf 6778560549) (lf 8855365006862502707272) (lf 6778560549) (lf 6778560549)) (node (lf 3309923) (lf 7010564480006927826982) (lf 3309923) (lf 3309923))) (node (node (lf 22542605918217) (lf 6715389545532692463640) (lf 22542605918217) (lf 22542605918217)) (node (lf 8657575993) (lf 9150485875051465343020) (lf 8657575993) (lf 8657575993)) (node (lf 140203773452495) (lf 8560027915313891016712) (lf 140203773452495) (lf 140203773452495)) (node (lf 1080971123154092056) (lf 7674701315354766327856) (lf 1080971123154092056) (lf 1080971123154092056))) (node (node (lf 11879686309) (lf 7822338305145354944536) (lf 11879686309) (lf 11879686309)) (node (lf 100344237589254090412032012) (lf 109955995090996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712016057) (lf 828753594659684364) (lf 16712016057) (lf 16712016057)) (lf 100066497347638)))) (node (node (node (node (lf 1122437) (lf 1144021520621748288) (lf 1122437) (lf 1122437)) (node (lf 61026049777679) (lf 774711497837576222) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1117004865827602484) (lf 1712209) (lf 1712209)) (node (lf 70926621089857) (lf 101163660148748) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 43432789811215) (lf 7527046280379342618640) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107957927) (lf 1116998268757737502) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901657) (lf 123159530078266) (lf 8120901657) (lf 8120901657)) (node (lf 3277117) (lf 792723698397610020) (lf 3277117) (lf 3277117))) (node (node (lf 972878684850667656) (lf 7822347307946563190800) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1423172670715281460) (lf 8855337967672552390696) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 108807751488355205487820872) (lf 1144037464345657420) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3539321) (lf 792726996932493354) (lf 3539321) (lf 3539321))) (node (node (lf 101716168335525) (lf 819738698689445912) (lf 101716168335525) (lf 101716168335525)) (node (lf 954875284410613892) (lf 9372026947921477763116) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13577312605488242360368) (lf 7674638242969750470664) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 131954482479134) (lf 1044932978675613746) (lf 131954482479134) (lf 131954482479134)))) (node (node (node (lf 11208351879) (lf 6346364587667236257808) (lf 11208351879) (lf 11208351879)) (node (lf 26941055115281) (lf 927836086473162782) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858284177) (lf 123157516599350) (lf 114912858284177) (lf 114912858284177)) (node (lf 3293453) (lf 6567788565847425204238) (lf 3293453) (lf 3293453))) (node (node (lf 1140973577) (lf 1143993478645399568) (lf 1140973577) (lf 1140973577)) (node (lf 31339772813353) (lf 123159530078238) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696389844770111562) (lf 9371846814931498893376) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3457353) (lf 855774093315112996) (lf 3457353) (lf 3457353))) (node (node (lf 1351717) (lf 774702701744472088) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 9372026945722454507560) (lf 34638576082975) (lf 34638576082975)) (node (lf 1117020816129196200) (lf 9150666041026793046100) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 107212047761424) (lf 1044928579018129450) (lf 107212047761424) (lf 107212047761424))) (node (node (lf 128105521225897) (lf 8855256894083166552088) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259970569) (lf 918839882200645678) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990835) (lf 74775381114888) (lf 1990835) (lf 1990835)) (node (lf 107213926907948) (lf 936853181466918972) (lf 107213926907948) (lf 107213926907948)))) (node (node (node (lf 92918464454791) (lf 79167924453392) (lf 92918464454791) (lf 92918464454791)) (node (lf 132503030833297) (lf 100059182432286) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906966672) (lf 8855364996966898057270) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3178789) (lf 828740405352136718) (lf 3178789) (lf 3178789))) (node (node (lf 97316511015049) (lf 8855256889685120040976) (lf 97316511015049) (lf 97316511015049)) (node (lf 66524816023593) (lf 9371720700947792756776) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 1080987068757049408) (lf 1990887) (lf 1990887)) (node (lf 3359063) (lf 6789167522324991524902) (lf 3359063) (lf 3359063))) (node (node (lf 88859811084653856798556166) (lf 6715371531134182948888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592317) (lf 1116987273641410604) (lf 4362592317) (lf 4362592317)) (node (lf 69826572574799) (lf 6493893499862860808200) (lf 69826572574799) (lf 69826572574799)) (node (lf 89620398456856) (lf 828759092486406192) (lf 89620398456856) (lf 89620398456856))) (node (node (lf 26941055131685) (lf 1008911879848329240) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 1117009263874179118) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114783927) (lf 765702099425329164) (lf 17114783927) (lf 17114783927)) (node (lf 131952334995502) (lf 8560226103384309628990) (lf 131952334995502) (lf 131952334995502)))) (node (node (node (lf 7379454313395251101828) (lf 6715371526736136437776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12215279778) (lf 1144014369366392862) (lf 12215279778) (lf 12215279778)) (node (lf 581655) (lf 954868679756480570) (lf 581655) (lf 581655)) (node (lf 3522863) (lf 6789149506826970382372) (lf 3522863) (lf 3522863))) (node (node (lf 3691192343) (lf 8855301925681393827856) (lf 3691192343) (lf 3691192343)) (node (lf 1116994424628641944) (lf 7822239234749645635624) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7449927719) (lf 9371900862525073948744) (lf 7449927719) (lf 7449927719)) (node (lf 3342697) (lf 7674674288259443916838) (lf 3342697) (lf 3342697))) (node (node (lf 57727649128487) (lf 7527046284777389129752) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953567416) (lf 1008918478260371500) (lf 12953567416) (lf 12953567416)) (node (lf 1144046262788374734) (lf 6789149491433807593480) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 94568939094046) (lf 1044931879163985968) (lf 94568939094046) (lf 94568939094046))) (node (node (lf 26941189349391) (lf 9371864807339775852568) (lf 26941189349391) (lf 26941189349391)) (node (lf 13960323268) (lf 139646432919604) (lf 13960323268) (lf 13960323268)) (node (lf 8523833403) (lf 828755793682972684) (lf 8523833403) (lf 8523833403)) (lf 1116992774085738550))))))
set_option maxRecDepth 524288 in
private def p32564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17642ee84f095bf2b6426684ab12b2121c2678a1f024a21e48428457089a2b7c308908b8a8e156a844c4510993129c26446ad8d5e1ab2843c72f0da31c343684ff78b9a0b0c7fb5085a08a2b7430c8adb2107115c26750818936145c2f75065898a0d2c832507f8a0e14f283ec01f00ba003a83dc44508351976357865c8997113426546938e321a4a325c7190c9517462ea85d109e140be8178726a0f308647b8507788720ffa83ac54720e7169c2ad408587521242041c083000a0212190c501064141c613b8f90a0df08e47b9506d809a0f12834c5d30b8241a27c5c2771f1541ae2808547206541a630890678ada15bc27850658ac21822831c2c105311a5e3578696a0c312b429885fca0bf1ca4393505d898a173c1a48606a0b70ce47cc505781e6003a822d00915b140fe13b828e8db31b6435dc7250d7540f62808610a0671704278465b8de6196a817c7290d49052600e81488cd7015433587210c5d1a26288850f09210c7609c8511063909fe09c827f05521244288868884ff04e40b482fb0baa09fa816c4e909ba00e40b5464f8de6193a808d03f0cc1401e01f80aa9ba314342bd4dcf895a12426cfc5b50a0e06a429d4d938a8a086404581d49ab3141c0d490468e03003405546b5815600f4248469f8e021a7a350c5010af51a76045821103a91a26022816a8cf31bc435a467782f23612141c13d0505194628184f08c4b0df413846238752003a2c5c089012d0a0609e828089b3021c05d808e86d304f4816434d89461242190c5a70a790c76022816c84ff1444248427d804e401a0ebc1372042367c3288171205e41446c981332022067c0d18daf1b9a075c6dc836904fa370c18286a10cee19e431186250d02093c126858b1b9e14346ac80bb1ac600fc0b78293069909f68108d9f0ca240440cf8daf1b720da40eb81a31b9a40bc0b8827d0cee188c3408dd1049d09f60eb9011026e415c6d482ab04fd075e8288d93204240f48198da9208a416c8109051207a40cc6d48d93052604cc817832103ae136413e86890c460c746dc41d7a0b641446c98133205e0c846dc8d5901121a740eb505ba042367c3289011033e0dcc6d746fb8e221bea81ed01120a2364c8108d9f026e08040ff8dcf1ac6143401f816ea0233564828902120220c8481e8d9e8c771c8c31d50598e521c4a82bd0511b2604cc82286a0a0ab0d3c2bd505389ca15ea105c20b049d41460fa8137209f15240ec503d81e203444565029a062094a328c137207a40a2316c62d0ca1055e09b81568d3b19dc311831d8d3a0c721cfc387073d41360228490a097140429e50498a0214ea823c03f02d5410631d903f8e461a0a81ac16909ba076a814c1531b2604dc6dc9029060e40fa814cd93064204dc0ab8005206a40a457050359b2640846cf8137202208040b5850d1b9d40a66ac8db90022022409983212042367c35090290cee09143118639011d0c866f58321206a36a2190d04103ea0c846c99045860e36e2821c7210cd5410609b8135207f0a0c6d44153826e07d40a9503d83ba054a190c321207304dc01281568cdf04dc0148156864337ac0fa90391b261a8433b8623207640846cf83211b71024e06880928c4f189c337503b83ba37aa81cd0351b52408481d9039202140ee8108d9f026e40dc6d7819f1b0a081c2c08dce875f0e2402084130a160eba81cc19f1b5e40de1428db8a05b16fc1404dd18b2a3742350d021205a367a1a6c6830d42093c1a685850b1618046e785470af540ce6c990331b3d40d609b8282a06740440fe82ab1b8540c633587210d0140be6ac90211b3e07bc6dc43218d3a0c841b78dd0a05b35640e9c08903c6074a815c7230cf140a604481e9063a074c811869ca04f408c31c5025870e00a41ce50238e4219da810c1f71bd704dc6f5501f875203e425783e68c7f1bc431f501d8c7a1ace38886b2a03704dc0a94151826e05420aac13700520552331c7110cc50a0e2df82828a97152c0ec4d118942132a67bc133006208440af46538e52194a675c4830cae1c64371490599d63444482842d0842248a675cceb120a2434211890699d733ac678842519ed33ae218842b19d5406609e82829a2310cc21784291a2124164898919084e24126e3c02f09fa057a6d1cadd0a362dda6cec5930782341a6c5cd8b1b8e367410b8da29b8f08040fe8dc69b17362c6ca820b1b21405e29c81caa02b15240ed500d8e2e1c643544b4183c20c1c5a0462ba01a289c5548519154d18a638d871d0c5218ac35f864f078e11fc08850138e1a1afa808cd851b3e07ec6c9500f894e114c265500da01a28b428b8a2aa01b146c28e8acca01705fc0b98d76a01312a426643d5886e105a1e5c3d5079612421f4c54b0af90f8e1f4848507c5401e1c38473073d056609b8158928302744a080a11299149e257811e8a4b1c9436c44d38a4e134c29243f787d60fda369c62b0da54016253843b0991400e1d28435082d40061d2841a888f111c2644fff9af636640c18da08b03152c0ed457f8b0213742bf4ffd85de12c408f4ffb8a9e13c27fcc55109e13fde13b82989feb03fc08847e98fd21f9c2784ff3893e0b3c2f54ff199c22b240948932896733845648127142911d62328475096611b26f5c02502b135ce09781489aaf35cc00c80151aad35ce6f580131ae5) (ReplayFast.packedGroup 6 0x172c2e68c6aa2ef172c2e689c2a2eb172c2e68c70a2e728540928ac8a2e30494468516f943a2b44092893aa2db1104267516b8d2e1cca8b4c44b099d40ae19e8ff68d0740ac3415167a1ae42f28b2c3a5087a0f9a8b1c07905d60414293516185d2175c830515f859e28d28aec4ad0a620f7a8adc49521e145662b0860aa2af440420551558bfe0d0430351538d1e19228a8c7c520d1453e1d985eca29b15cc20a514b890a10528a4c38d1f8d43fe1a090fea28f18645cd452f8a5e13c2858c61321621852376c6ed0cf20e3a8a2c2e30a3217c28a1c5370bf945065c78499130944d62bb857509e12da628b849b0b9613141f583a30abe101436786d1226a1cbc25d86049137226c8498b6896db027c5b650ef88d643bc1fd513f88d642842f351358de21af437185ef078e03ec15d9134a27b02e4203513b8dce1c7289cc65d0e3d44de24583e6a26b012408f5133874a1052898c105023d44be28c82d90be10fe625e83f8a25b1bc435e8dc6a257434c308512989620bdc891848f023e449e0319056a24b0e8c3945123896214cc17b85fca24302a4007511f873a41da88ec03f02dd446e2e985fc96d70eec28a83bf16d54466385859ea22f174c30851158a6a444e22a83e32223009c1cf510f891e047a5b0c0a3024528e6081800e92f70e9422f489b96c2226c4bd81251471443626f85c6a2170e3426083c8a2130ac4236510781fe0b040885105880a421c3025103806a01f2880c6d10cb1021601e8084a1ff158430450fd890217aa87dc3e521f3122c2fe50f78906404c1e3505da0ba423c7f950f5803e01f21e4c3c90db211aa857c3a5082d2db61d1840696d7075c0e64b67820e003a5b0cb6916c22d9620f84ce96c7017c035800e96c325ec8578b69089a114c22b844316c62d845b58b65093a0e8c87a8b6d0a2e43b45b350f5a0122da2879d087080943c61c6846b07ea43be36386daa1db13041c690cba19611aa25fc4bf0e6143ae202859b0da71b4c3874b6796ce43a625084cca06f1b8c396860c9b5340dc6d450e7813603a2872d0a108d542be2678b68a09f12a426850358a1a05ba80fc09b080d402e2ff86069b8f371c2f34ff5805205626e3c47d07852b7e2b986108fd3419c308472987d61012392c02707351c8e2b083470c151c862af84048e33199c31f80988e2f041c01d84908d870fd420286cb0d851c4630c8ade8c531274314470d800a407a381c5c30fd11bfe12390ae8def12647fa414989ee052237ac139209d1bce09d90348d3b04c434e454b8276152a357c17d2015074e0c28dc6826704cc0e9415f8262057a0eac13303a90e3e1c2838e88df1194237414d825e0532203c4c3080d11b6232846c8c0f13143034123898e048a304c4c50c11181626286048c1b1314306440d89861032205c4c30815101626184048813130c204414b825e052a346c6af0d1912fe37984be8dcf1bcc37346c18de61b02319c7110c651ac639186b08cc31c8c33046c78e1a1b1a323c70d0c8d19d638686748dc71c6437146f18e321c5a372c7250dc91b1639286c48d171c9434546eb8e521baa34cc7290d311a8e35187028ddf1a8c37f46b78d461ada322c6f10c8918d6378863489b71c8426d46438e42190a26dc6f509b51bb637b84da897f1bbc25f46eb8dd612fa372c6ed097d120e37284828dd31ba424146e38dc6120a373c6e709051b86370848282c304c40b0460b898a182a7f9c5cd1fe542ee25890ba9b2704cc6c950478272411a80ac13b2029438e28683e88b0304ec2c04397870e0e5a1cec387073905b609c816c82df04e40b7416b827205aa0b4c13902d1059e09c816687330e1c1cc439b870e0e6a0edc13b03b5076609d81d89aeb075c6ba4da9850636a27fec1051ff9356609c8d58888f129c223439387260ffa870c4a70999437e1d38490a1bb0e9421f83e6a1b7007c07c50d9a1660f1286bd08f0bd5435626f853aa07b177481e50678b86419a869c54d210943461d28490a19f09242d146c98de61b2235dc3a307ee0f1435d86c4a19b056c78750cb8db20f0a35fc70d08fa1afc1e350c9a14217b2863c2cd0b9a17aa806d00d06f54316817837a8d7b1c6435e50c3a1660f0a860c54d09e11c9e2f787130e5213143938606a17f09dc7ab50bd8bfe131419e85cf0c0d42ee2eb82ef0bf942e62b990b78c2218542ef8350a16b0b342e685eea1671b2c35c446b88ca11aa858c547210942be30f85191efd42b628c851d16e942ae1c68feaa1530e8c1e350a78e2e1c6438450a5871a0f0a851c1991af14116809864c8d971ca436550018096013c4be4adf898a172c56f4fff8276413a56fc5610b46182c56ed05f0e092b6e23d847905351c2e386870a95b3174c3094ad79de606647ff467f8d5e19fa56ac15b05352b4e21e90008cfb1c3433e42b1a14217aa157c2af091e0ac250fc5df0c25256620880b090f301d429347a7943e428c4ac8ad9214a128456b8adf024a21e48078ad3208a2b743d384cf08ae113456d854115aa145c1c68feb004e0e62852c4cd15b1428e8498ad8a143149438a509f84ce0e0a84ec5df069e184a84dc2d50bd5426614c830f212f1a4434dc7250d3511a6232838d08d1425682c82988d1f1ca4347509389561332848c5eb20b34164347508fa0be1c4a846c3a30dbf1ca436f8482a10b)) (q (ReplayFast.packedGroup 6 0x23341308de10646102289dc6f10bdd43ce2b283a307d643cc30644098fde1fb4007805f14da039c07884c7013602a40918c21174e195c32c86d1081212e41f586e318360e8c8838c108813107c20484070ac60e8c6178455182144260928a6c8fd3434c3f45107889203c287bc07701dd19a63778668a1e3049446650ef891212341f250c980ee11241f1508d875a02a420b505d89ca171a82dc101205742f48b5902aa07f3aa40ef8f2aa06f11540784e2d867604044e18dfb8d2a196c0914de184c20e026a1c52300aa34de31a86fc9a5b104422f4d2b87d6102267cc22d1c2132c650b861914253296498861912691c8621683eb07461c82651c2570701327622184ce9933125c24d89ea992334b42b18be098ef44ec2f74c6ba02a07e262fc55d0c21316e261908c98b3130c1d190f698a7125c864846c9897113426749c38202270a620c3a3193130f62e38bfd89ca156a5f8c0a3175f455c0914ba989820e3487749c386763fda38fc125135d1ba60e78f488907198c31e447588ea1ba42418f1f03e237ea374c1df03da07ac700448383ca079c708447588ea3a7c6f081e91d1511d623a8ddf03de3a4223ac1e303c2379a1dac00501f10ece17882e506d20bcc15d919518b21334267838118ea121424984a7044e095c1308263037a06fc07c80050156171c26f84e50ab615ec1ea86e909060ecc1da84750e3e0d2c1a08a748e3f29341a18baa88eb31a419e8349149d0ed64e18c690e3d0ece3748483083e30f45d783b3076a2fc423a8c16876b30f41da919108ea314a38fcba917762ff452e43b38dd2120c61e871f076618645dc8e2d1cde02e445943b3876633f25dcc6190ac23f9238fc4c5187a03fc6288bf10e3e46725d7cc3d1386317c5d78c6718962ece28b871089072ecc24146e998b645bc2e786e913812ece5dc8c4118ee0d045d94bb998d22ee419d8a5a98d30d1419c83471521314e6318c5317fa323430c8c9098a7313c30c8c5298c72a9c30c8aaa97fb0cec0808ff7187a04945fe43b58bd61c54292868b138631a44ea8ca5192203fc1da49c398d6318c4e14c69a07e09dc82d8b5098b3465417882f305ca0aec634826104c631d48b991a318b2463c8508c95230e17fc19e86192349325650b8acb024a24d262ccca71956186462c4c758c2616f42e34c69a32a0e02630c07707c531668ba91a3187e273c64f8a8b1956442482e4c5188ca0ed436b86dd0a4a1b7c316871502220ee42f64c398136048a5fec6910d1603fc5fe8c39207e462c63a88ca987323ac63a88e697fb228c63a889c94fb16cc07846e9883e31846288a7d18d21a5c62c844d23351a5e26083eb21e1120e8bb848318c231446208c7718e629f463484c3074617fc2af80fd08ca40da241d1ab09062b4461c8cb11a8634dc68584c704ee11948b344838dd2120c6158d2b19461a5c69f46e9982a323c6838cf90d2f09dc2ff91a889071194262848317fa30d461285ff0abe0e8c81b448388ca120c64e827718ea0a62241c4c5083e0e8c37484830c5a1a5c36891070532013413b88f1195a11342af8729192945de50789b1143a27044e98a0713e2119426291ab04ee459e1d191af053130f68bc9167137e30f44e1516788ca459c50d89f312ae282428b84c702020e8c8bb516788ca46b44e389ef0c32459a8d6c4c5235a26bc4e88953140a04041d18ff7235f1a5c37451ad8c32145c2f7871320be42f4305855f139545e64d589bb141a28444a789eb02021c7a8a7c60b1937423c2f7471f8c32145c2f787130d1e417c7fb860b0abe326223ac0ff18ea0ed429287150bda145c61b8ff7195d0ed6232847508de0ed408886490c5a1b7c38f914e876b0ed41df917698eb119434886950a4a193c23a846f02220ed437343b3898a03fc232917907661c4c34786df0746308c7fb8c9a8767131407f846518ea308c64d8ff70bda1a4434a85250dce0ecc2374c7598ea17b28bcc0ff182632345538ff70d220494292890d234211346784c75898a11941d186e10dd214943168111077e11ba62fc46518c6131461e8c4f14f6317c1d180fd0dc21ba437385250c5a1c742378111077e17b261ec6190bd61c4c82f86070c1617fc2af8c3c98c7119463a8c5318c629fc1d18517098603f48bbc6df0e2617b262dc41f08fa17348bc85cb18ea314c28b90ed18b611348bb51ab820203fc4aa51a98abe0a648b5860ca34f186465351a5a2ea17ac389868f20be181c5658cab18e204047fb51a3892e127c50551a1898211b21e6c3d9079a12428cfc5050a06124281fc319207d466609289a6a31723144d2812514c94286509918b158d30b62608bf9a14211b25f8cbf913562fc46148c2d14d617fc8cc5191a33a186467f9191125e284428b804d1b5546764958a0d024a2b028cdc12511c1442625b9108a2ef172c8bb8a7ea333186482e519784ee23728c1d183119946561be82f305ca4654002801f004e00941ad85c709be13942de816f03b618440e381f90b4e156c2be8539086a0ffa8cac2f101f1464e0f281eb1e4d464663582771949463e4de8a79024a23728c6ca8b139e0494476518b824a24c28c4cc2f0c3230ca8c3c8cd230b29b48c1c125135945ce8b98932a2e326c48b88a70a303125c8bfc4c1221145f62e69108a2ef17348bb812511c545ee092892ea2f3) (ReplayFast.packedGroup 6 0x1e7484e87fb1c5a1fba8fdc3890136028c20e8828a3f3178c1c383890a2a14643d583e500ee1ec28fbc473073947d629684f0a3e726148f8c125114947be47e8cc5085e32e28f6c619158d238e479833b11c547ae00280b2a3d32f9c5f2861917c5368e5c585651741074e0188da2826304c40e951e789ba07628f2c13b03b2139c00751e3824e290a8f0c1271309477e2838168829b00640a651dd8f621ebc83e51db804205428ecc0550c6a199a8ebc4dd0ab536ae0f18daaa3ab14340b6414da36205328e9ca99071a2a4a8e8c877065223ca858d0b11541473e2868168a39b00fc0b351cb8696321a8e4c33706922eb28d6c5072359471e01c816aa38b00e40b351c380724706283816aa37f02dc0168052960b46fc5178345160946fe1a58347144946f61d88458a3770cdc198832b14e946c6241808ea35b05ac00684f0a1ff0d2419e8a809e5f00bc79750b18676321a856c50d02d505860178160a0e73be442d50318a8a07527cbc031043e3cba7c9c039001d3e3608680529e5f13fc0af4f2d86ae0aca377c3071615148e0af85230dde19ca78dca291df325b4092888c9dbb022c0ff86838d060932756c50d208d3aae25885fc9d530d041a58a369d4312b425880808227044c0844e8d80360e3c80e80909cfb00546b94e07808a00fc20b4dfd8a9207cc0ec4dab811236aa6f6c5470a1a16a4208857c9bc700646b94dab8a8a080412886838d0607526d1c20504a240c40af4d7b80aa35de35b86369ad702240fd81d4994712ac2654c758aca18225d4c5cb0c321812156c48f0c22184c28682ad02dd2026211842719dd1f4601b81130ffd1f3e24a8ba88f9717fc87f47c980460f5c1cd47c18a9207d42ad47b98a32145c58e47b585b20b0c16d895e8f5b1eb450a82c118dd1eb616182db137919e62e59156860709742bd41fd906220d43fd87b10fba1464166815b1e0104b609690b109ce18540fe83810b56156c12b909d06fe2b6463a80f505fd080e1018eb91d0e06046bb4203840605d40c68d86840736c40bb8f0083fb18542ac854b0ab204b4858800902b21564181909d03fa0da43fe41fd825a42c43098487099a1f1a096c3030c26121c30a813d026e04ec274812d04061ff40fe855b0f8a0ff426841fd8b5607f43da4203870246b430985dd15b2095c12e853b0fa107f609d8139027a07f47968edd04063c6a096c7cf0c26177430a8ad90f821eb43e0813b027a13a409b812d0606184c2ee861515b205c465187fd0f723aac7c9801d09ee0524333867920e60fbc2a9838f0f7b0ec429c47b98f7a42743dc83390f691f0609d813d026e0c0c3e8919d19461f047568f8d1f2e3cbc0f283050f791f06274855b027604dc09e830315b21ff43e587c90a2e1f0422387c48fa707e43d347d1860604ec09e8137027235ac4048e8d1d523aac73e820f0fa21f4a6b5c613090e13343d748099ad6001c09c813d001605e4404818f00f6046477a4d6b827604f409c8ef91f1a3e5c7978305041e1f4a578caf70a2e2bc26b3cd6b031605fc0cb8d669ad735ac0c881791af535ae8d88d6a9afb3a9c0f88e16901b1e9c8568da317392026404819102f235f2404cef902ee36aa3ffc01f01011ff63fe87ff1e5607c46fe47ff83ca079c70c47fd9d1a3aa40f48de28fef1fdc76181e71c491fde0f481e51bd91fc679e8e0703e23a523e8ceab060a3a323dfc26707011eee0bc817f1d3d1ede2d3853a8f5b14ec2d783808f5720d428b88228f1b3c8475081e51ed11d0e4188823084e20a2381ce1b0bca38aa181c6150a8e2b6463a83030c26177484e87bb21621d0c38187b70fd61e142aa833b07021fc43f9813904ae1f3429d87a902b61efa3a1d09d15b2184c1818c750f7642c400587cf0bba46ec2aa878d0ffe1fdc3a187fd0f120e0412b80ab0fa214ec3d5809d067e1464736478da13a0c0c56c861318ea1eec85891bb0aaa177413b88090f1a0e04406813904ae1f4c29d87ad02b60d143dfc5191e251eee07a837f07020bfc20482570f7e09dc3dd51bb8f7209dc3de47cf8f9e46b612d83808f9f184c30a854715b231d42ee87ce8607184c2ee861515b2077463a854706061f3e1c085ab0ab615f421c847307fd0c0e3098615237e077424391ad060646f48e08f39213a1f3c85881391dc20a5c26687f88f9f184c30a91bf03ba121c8d68303238242743e784cd0ff51f3e13b91bb0f9d47062a58614860707741818307238207c42a58e02a38307742a58e92901738ac0f38f429013202440590b0a37f184c2438ad918ea03d4266918ca37b07741858e2103ce46b475f51bb8672073c79c51b987660bfa8dbc40905fd466e19d919aa35b151c8d68158a36b1b7434682909d17073c74551b3974e073c5fd51b1830a39ea745c2291d1546be6188ca904ee31ba8d5c9c3067646aa0fed1af03fa083c77451af9eb207ec77b51ad800e002484251ab8d221a6c186511d8a1a44728d4c4831ae546961ef81c307c146761318380a3370ce452551658a6a4592805c5cb2015465609c8137038d464627084e70af9462e03580f0a2f30d6c6f04409a2ce10228bbc4b9080945be32c86d10cae131c04f83a30dc612e42035167a1d20eca25ec4bd0809455e2f5908f0c09442625183e688130ecc07b82f1135a0b945f980ff05e630c42e6849f2212))) (q (q (ReplayFast.packedGroup 6 0xf8a955cb6721a14a8e20c841d074a118a86ed0dd25462b1c07a909d1a8e34e42e58497194e0d0c2ff860725531cac953c52523414a8e9518ac6a54b1bc42f552a398da30bc2e682c3194e270c347871324ce03d469c529b81ea30f2848c2c3212143de1619180a1bb2b1c50990dd253603f48508c6d0b9a0b3c653833b1fe62f8c38986530d1e048c14d809b0146056c6978b37087e098487b50dd898e4a6c84e8a13093e03f40fe90a11a8e20bc65385cb068617fc303872b0e5a1cc4378865b0246026c951805b1a7203dc251800f185e018416d85ef17c6145405190dd1a5d4a8e1f592531a5d4a8618c929f839e0c4294dcac72536284c6178ca718da4a764e1868f0e263fca94dd09d253a07f46a390a10b96284c24f8d01105e329c15883430bfe34e430380f70e5a003c37885ef0a2a147494d8b36a53b284c16d8c2ea5370b94130805f02c6072a94cc239064e158c1bd85a3252f1c2c355529585aa0b844d251bb8a2e14644424c43865e0ca46214a7fa37629fc54852938ac64a4436985a0a523158c695528f800a02aa946c24704861e9a1fcc7050e0e417c3628607096e0fe2364c0f7001d0fee218808d07f61694364870ea27f126c260838d227d49461f583a324a14a2e1c48490a513278454e812511fd4a1e4e28a81024a2392942caa113ca4a0e0928902a1cb125c8725281a3ae14ea931cd3d18ca498c64f527f875a116293ecd3d1932327a93dc4211a4d46d68da91a0a4f3040c023527789c6444429d90eea4eb0e3428e8feaa4e72c7459d8f678b960ac27b0c13d02720ad21b2c36506d60dcc7b943659ece0db47d5436386ca0dac1b183731ed10d961b28f6106da3e821b2c36506be3d7a938c3a9008d29fe1948a7ea4df0e7c1f0526d81ea20ac4169056a4d71fbc3f69056a4d324a40948abea4cf125c2f55265919a04a45365263993217fc18a82770bd31cac34d830e80b7119426086e480b334ac36985a280030164000805a88f317a423c85f0a4c310b428b910aa4bf1c4c82f8c98a4bb172c92dc55f0c16421c69552598982125c28b838d21cb43942f850918b9a42444e15257820a01cc92ac2eb023d1e263c4878b001d0ac624d84c1071a0ac2929c43f215d49462e585ff0abe4412090c4c707d60e8c1e186b90d961b7c0908406a49f13041c6849f21ca4202926c31704860dea925c49f22fd492641f8129127d491e18b837aa48b130423452438a32145c4b24a7f864a0cac53f524192a204a442951ad827246b28d5c2772355451624f9144a217125488550ed892a43b291ec49f247948861799220a407152490150ff866243fa8e4c34b239135ae0f18d6a8e47173c39146f785821bda64cc61b24811ede28087b6855b010c1564113806e044a0a4c49f193104be09781488deb07cc37a52418bfe0cac91fc5cb0c0d0ac6158846a8d870fac361523d8b9a0b3c2f6523b871248e625892378ba61242905c387001213ac80c909f09ce138490f920b02b215f40fe87870f3e1e5c3c185631d5d48d603b8458a467107422c522d89ce0e242708443245948c61c3838909c2129c22983df07c201dc29d522f85ea174c755522d8af61052915c44907fd48962bd841c83fb47fc0fe91f981ea3d5a8f2c1b302a13d5e27585c683fb07f4912800d001215648f28c4b02b21f1c81f826108e907f67ab922523fe0024273855b04b6487c1c082bb064603e487484710eea138407e8835106207f424f91f90be21c4c38e92298ca6193c913c1230222026c02480e6a44b47fc275922521d2171a912c755024a1dd2908c5b7099d3d5e00484eb01f243a47ab47ab8f5620c2906c45524211abe6b3920d0d5e3a1c0c48d868fef0e1c1c484af07c91fc63fb87f0a3ff171400491ff07060bd407c45f38be61242911c35b06fd47fe00490090b8a03e417a920909d6406427087ef23fe1fea910c2630a66072a90fc25b0705480621787ce9eaf3d5c00481570aaa40fe40387ef0f62002400687c723ca0c640a092011d213d5e13187ef07060b943fd8281100e3d5c18c85550f8d3d5e3f7880704ee3d5c2aa8009001a05643e391e5207d48761d9921b84c60e0a90cc25d0705485e1798382a42b0e24903c5df240d484e7b58e6303fe3cea908c387071201d425783e0a41f11148a65149884245228a6c389229948366b38da11d4a05dc779515d870e0e248ae520ba0ee0e0c12d855aa41312c41c485d7240f0414248520586a22b62901c1f30ab53aee27881fd106a3aec40c861d1072174c56c881907121e740938775096212448fec10506a14166093879c9d7713c43f7905909e24064004919103fa20d42c291fd06fa47fc3fd834f0fba15ec41c85611d5f3abc9018ebb05123ea2901c287050a3b1a8ffc8070012003413b91ff23ca1f1c18c8f2b2403073c3ee51ff8526003412b87b102da1f7415f815b1de947f61bf82f523f700247c7c5c501f13abe7578f8705163e3a8c8c15904ae055a82cc4f103fa20d4006838305e60ba414087ef0f6205b43fd87dd02b608d47748277100d07f63ce87dd03fa47ec8fe41fd8c3220e430f8819025a1f74006909d02de1e742c287fb0bc60e248c891fd0136027420b8755087e14e441187ab20b20df413081fca0b3126c2e688070f3a0e0c15d87ef0bda41644e151fd8c3e206430c8839100e) (ReplayFast.packedGroup 6 0x14644e79145142e04b41be8c9aa28b172c2ff83430e4d326e8d182bb0766273c4cb896d0a3216142f18235228a285c2e58c9b0f9545167bf8f49a07a14ea78bcf17053a4a9c8a24f178b3a4adc1be80fd053a0ecc15d835d244e16148d183ef04b604b48a78f17173632ac5f381cf24063d228a2c29d0b3a0ecc15d835d244e3c5c77c8c95213a4514389868f01fa04948c792ff11714ade14e859d0576468c1ae9227256e172c980924b193d4c062e583b3057617fc1a1923f0e5a1bc42f7851924962cba8a7c5cb0c024b549808bb71616158428c914ea603172c2ff923f0e5a1cc4378865b0bde048c28c87b901362b9c0519253165530b6616912ea56f0a742ce83b3256e4b6e956855103b54ade2ce835d244e0a741d985e3256e4afe84e91b8a56f16141f785e316762f9c28c823525023dfa956d03903f13c5e191812d25a916762ce89cf0b3a3c5c50b829d1416468c84ac5ff06864aa491f46ef860e42522cec6ef0b3a0a74953c60123464b5495346ef8b3a1bbc16792b719291bbe2ce829d024a325484e88dd0b9a4afa2cec38304c21bbc969838304c2096c2e586010706089c14e835d244e468c96a8fff1e6e4ab45db8b0b0ac214642ce52ad8b9617fc91f872d0de217bc28c87a7039e2b9a377c38304c21bbc17192db213a2cea377c38304c2096c1ae92270b0a0fbc2f192ad213a3eac7ff8bfd25023cdc7dd82810a321bbc7c452ad84b62e6c5f38cab039e4ab206ec04901b94bbe1ee8540a54f46342ff923f024a1cac95389288b3b182c56e859ca5cb01dc0e552719ffe11d28c1cebd1e6e07947d55179813a265a8abc4e90ab543c6073809b1c590a76874829c9f3f145c9804f5d82ce05a402186889683007c1cd429d86ba489c1f7829d1f3e04b41be909d03fa178c8db83690b0a3d74096832308e209f42f1909d05fe0aec07b8b4125ee04dc0db81b9001e03c407392ef015211625a0c0f702b2156c27485470a92003c308847500be17245a089849f3f0a7478bc35d244e16141f79271070642743d683691f563e24901918d060e3cda14ec35d244e0a747cf90f105ca0aec78b50f1853a03dc1ae9227070643c4141919122ad43c611392d304ae47cc96a90f110a6285c4cb843107f302342e5856107f216828abcf891f563af414491829f3f1eb47a99157024a46347cf88cca2af3d4c3d689ad1f3e273a768c49f01fa0442184c3a906990a7607b835d244e49c415d829d06fa098412d815125aa3b447e282831f320a245fd8c33135a2e9c18485cb22ad0a76938829d0bc645e281fc35b07012d0697280e6853b49c41ae922707de0b9407b815718d60b9407b81570b0a178c940903f0ab60e0414e82a305ca13a42a385491682003a938c35d244e0fbc9385157893e15848ab52df826e04ec0fc52718b0a178c1c1921f04c24a0480d8dfd25a63eec75e8f371f5614640f287a69ebb463c8c68277253a4b7c7ae4f179e2e46341a18c949f3f45d47cf85ff247e1cb437886930bd6270c24f89bc9f3f285c94e8c709ea73d4c1a1833b18e13d4e6558349187d3c5e8c68c951df217fc28c923f211e11e25a0c381054a0a8493887b91f3e3f5c7bf8f531e2e3fbc1038b40a4e3128c030808524e14b9604d92e4a607121c24482b495ff423c91f49bb93760b8c1678afea60308ec38852ff8b9a2b5297ec5850a322bc297dc893024a25ca97cc25707054bde12d8c6aa5eb049450649bb92d60b344dd52f3890e122415952bb8912121c15a8f6125754bc6508897324ea27ca977c3a900ce0f92471c09f080d2356471834306922352976c03500f54bae508838d13e54b66092888ea5a74b4c4d682d912d91eb62f187ad25b226b2974d019055d4b9e21692dca5cb127c07e85eb25c744e409152e1824a25ba96fc8530476265a96ec43112154b6e96d89bd059a25b296dc2cf05c62c02878c2db21e14b661678bf29117049444552b9892e126c67d52b186fa3eaa956cfff1e6d45e68bc82fea44f489c86e92b10202273c19d92b90ee61dd43f492ad2346282c50189972342028c36b865302454ae650b902b13594ac691390dd256243c416785cd23024b6494e92b9193d4b66080902b23194ae694e92d919554ac686e92270526178c95c90dd244e0a4c2f192b105264b6c1ad87bea5b74a7496cc807100a1fa2965c3191f55489e86e9227137a4b2c84e8a16a597273c4d685ff068648fc395869b0aaa4b2c4c25227a44e4372963c12511714a9639680490c960442913d2270bc64a9495bd09d231d4a9684e909f0ff61fe43f491b8a44f489c96a918d093e32542e585ff024a48fc466872d05b64a92913c267244e30fc5fd8cab176e0b6c2e5909f249615541728c9f16ba2c2c07b92c6a44f4b5413380fd093e427c15d8555256e17fc91f872d0e62192c32d9226a5af435c91f52b798662f9c5cd8fff256d4b5696a834306962eda96accab067e2f9a969c2db05c62bd2963c151258d4b462228418a59f3d0c79381eb1d354b361d6841ca5970c6418892c9839e265a963c14104523a9a962cc8b0a3a2c2a961c3a506994b0616d924aa57f492c49452bd8a3a13041c690e4a577058c00752b9a36e427a95bc319256b073c7a152b38b96492a955c5db09da4aaa958d1b9213d4abe1a1900aa55b15cc89550dda1ba337a4bdc3e512f6)) (q (ReplayFast.packedGroup 6 0x34ae07e849f01ba3edc67185df0c2215742b98ccf07d6028c09186570cb21bc432586d1022234ac2068049083e10841d0847d197217bc92585152212335a7dbc49f0b96435c8aa4f9d81ba27327bfc59b21d61c2423e913a9e9b0fac24f924b08fa46842028f378da21b6a78bc479214e166a73bce7719020cdc6554e7786520d0c6714d4d865e30fa67fc57325a133f666b8329193d326e240812299133204620c127139d305e4ef8329139d2fde0db80f10822039a4e6c9cd17c30ccc1948bb6939b32044ddc33f17852656962851d065232e24b4c12511f91fde5b383088e2f302409389ac853b0b5416d89de81bb0a7484980dc8c8f03cc93b8a390c8e1fda0b6c68902d9191e270853a87e3138429c43af820a3d84945871720ad03be270838909ce489206ec29d01e603d406e835d07de178c07790dd075e171c26f84ed09ca13ac2de8bfd0c222c6c3db857d02ae415c1d692f70206124425787b908c64b9c7f643afa2ea3d4c2ce922305760bc450889690bfe146491f91450e5a125c3498647184d03be14e80f301ea03741f785e3132a09f42aa81590b8e137c2de86110b5616a42d3838305e2047408a811902d212441f186af075e2bd407783f0932b45d47a9859d24460aec1788a1112d217fc91f872d0de21a4c3238c2717e6125c8634647a302270c63243f1911a2c2c5738b01013a38b206ec29d06ba0b9c082909d01ea0dfc19189cd01ba43741f889950a4d0fc61f785e3072e1ee42a08fbb07e2309c6508c1087e30b644dd40dd853a273417380f30706089c07a909d020a131c84f825d02a22f846138c3315ea2fec4668ba716aa13042e585ff013a45540468bf7092e1cac3978c110a4a016c323852708d60fc406e4bf7809e10bc28e910a97c326ec16c8fab1d7a0a241418f88939b0fbc173838301ea0d74131826122c64374231839725ce3fa47e98fb7139a0a141418f9c9423460464f459d8b3a30ca4e6cc27071a30424ddcb3b165e2c2c24b9094936f471c08f496996162c040808968932b0194936926b092e130423686d70a4a417c38a912f1676402c585496995ea2cec8158b00917f0b345f946e18e2a44ba2ced1751a7a43dc63843fb806a02aa1fcc075206d0a761f785e3053a16743708585117e13342438493094e133c1cb841f07f2427430885470aba156c58d92430a82166c38486f108f2179c4dd85cd194226da1fcc3ef099a129c1cb84cf0b0a178c4b4845d07f2490c2a0808325e2374c1fd884b017e39dc2088fef0ac226421fdcca112d6013c42843f9899e107c26684a707662c6c1c1837f044e0c8c1fd884b132227cc1fc897c87f7145c4e6899509820e341fd89750e22262a4cac9950e2228424e6c8590e2221024b4c3ef099a129c1cb84930b0a178c59f92430a824bc44b482bb228a273465089c692d30fbc26684a7072e2cfc2f185850a824bc492184cf0886107c1c1837f044e0c8c3888969132a49d44c84b3f87662cd6130838296370ecc97c4b19809e372245fc6e107de178c58c84cd094e0e5c45f82bb0766020c95f81250bc616142a0849f23763fac58d8b35228a0e344734b1b99fa326c48848bf8b0a133425383ef099e117420f84870bc60e0c45f80830a822c6c09291ba917f0dfc191822707de0e5c2c282571ffe22fc30885750ab522fe092849f117e2cfc5f089071166239c2b08add8f962b742d04be192122ecc45b4b3f9f663cdc59a838d113a22cc0e788e6966b24244758517228922fe48888ab117e24bc59f88f287a30f4c1e881cd164700a41cf4b198dc216141f785e31e9a2c6258dcfbb021a374a58cd00f093e1b842c283ef0bc60e0c1cb8381193a0aec1d983230a824afc58d84650982328458c8519185a305c8a28bf69633131c5838b19229e2c8a58dc5e30b0a150424f8b3519fe322458d851922892cd628b8f7f1a9a2cd407e849f098e172c8a28c4118ed2cd659a823517c1328628b90aa920f0434930488b85b64962370c3ef0bc61b8465084cd094e0e5c9088a0d13de0e344458257130e26647ff890713a1328637083ef099a129c1cb8f17244e020c908812512562434650888ea44f0fbc2f182671e9b096c61e4f1787de0e5c131826104ae3ffc78b812512193c5e092892b11de22ec4538b3f871a241e0e78f4c8dc30fbc2f186e1120e13341c18381090e124c25382bb07660c8c1cb8b3f141a222c4f74b3f87de0e5c267916d167e34262d48610967f020c26389691e2e342491389c713d62cfc4f452278a3a013c8a28dcb22f70e344e64d09908e34244254f1790b24bac4f9804f1b9525a6263896b12c225a44b98b3f88ca13048a7490787de178c841900f141a27bc1c183970766222e4b7854124e91b861f785e307060ecc59f84cd094e0e04041839706464afc1d982bb0bc63c5c370916d0a824b640928c9b12191b862e5849f098e1b84092888b08ca130465088e7120e453e2ff83eb097e48fa445c8eb1a122422370c0fd1116049423284c7110a222444083eb074617fc02d86e09e2f33f48bd8ca1024a244267ec125112532861c680511b95326e28e80511ba52cfe1c183b305760fbc2f19083201e0e5c95f8b3f0b96127c64d924b194233f4684c51d2289326e9258b30967f178c2a08b3f1a1249d46a0459d853a0d7491391a30b3a0aec1d98f1712da) (q (ReplayFast.packedGroup 6 0xac41878c65020240ac64f430f820a0cdc64f927d062a17fc427872b0a3a1a6c597830f05d6495c13a84871e590db695c82d507de34f468284c1071a0ac492c86c308d643948ba8d4700e61b7428a82eb04ca1a340e68397027e3d8c1b682909367037447e8ce31812037435580f519ae172c4d990dd139632e48c0884b85760b0c42588789397145c89f49b399ae172c1f789b3197201d48c082d9222a2c424d9c4c1092e172c1c6846b0dae417c5e191551901212e0828c448d870ec4260838d24e6147487246ab81ba1aac42586c293570e347d949a98e26499a425c1290be2212c87089d6909717c487489dd0982125c42589e5071a26a48b689db1f3a2db24d4c9dd07620fbc2f189e1072e32844ced03d0a71212e2f885cb1096276c04f842521d227744ce84c1092e2db4366852508d126764eb908913c2496c1a5898e909717c4425900513ad212e2f8884b13c2126c28b89c5109f172c1a185ff247e1cb437885e690970fbc844844113ae344421789dd071a26aa361c0dd0d5617c462f90c70d86213c4ce89a910aa108c87488511366438442549b387de0ec41c6845d13570e5c7f449a9a112212c421849b08420e8c16a90e910a213041c682b108d6172436b86110d962ef24d0c6270c7926762f890c70d86216442783eb21d2214423284c1108e12fe26384be8d8717c48079083133a133487484cf090e124c20f86130c220c8c2ae86c313de27a44f5929513423fac4c849a1934234aa361c6c30a2e26cc16a89a907d60e8c20286cf0d7a0f0c1c689aa9367145c7bf925914011b0e5028a0d074613041c686c2933b17c4875900f133a27cc4f48337084649744d0c0a3132126762f890eb085a267416a89a9134249444d9499da1d610b428b849b133a172c8a29081196a272a4cec51713aa28244d9831525322672875d083140a286c841900f13de274419b85cb084217fc8798998a18f17c464e916d10aa211c8638859200a133487484cf1096121c2498851083e145c1c686110aba210411c8717225a1c22863c5cb19321cb437890c6a14b10b485250c7a00a212c84082d51085317e06e86ab0be2212462f8c9d13b5317e80789d721062784216851707d60e8c86389e5099a121c62f90eaa18f403c4eb842d24a227126e3c46b0db6149480987151b8d0fde21283f69f3b3cdc2354b6d885e0fac5b64f4d844e039a666c3890c452ef62ae87288be3049c2f88bbd05b62fd25dec5f1199a321c5de9286999b17c42e5924b18fe128494385cb201e420c63c84d11906110c8408c7d196b1c4c36587208be317c416d80fd174a3e7465a8125118532d68418c9d1816429c60245f18be22ef48748cb5024a438447d925911e932d60929289099a45b426788fb090e23e420f86110aba3d325dec49f201e420c64e84cd21d2133c243841f0c2215745de8ccd1e9a496465a4ccd996e333428b8f7f87d63dfa5deccd91e9a33422f8c5f1024a4a142e5924b21d223ea445c63b0c6117c68079083218e17c44458cb7256632fa445c49f0a2e4514607888b19b917c68079083218e03f468884430be232fc65a8343214e2ef286bc0491da117c668884432106431c24f8517228a33542f886cf1fd62f222f8c6f10be1431e24f8ce70b9617fc1a192d68d7f1afc3264fef8bbe18427dbc4431a213ebe0ef8ec89f3b2fd419f8ba49a9b173416485ea98c30fac02d4c2d866e0cbc638466b826200bc3354c17865235324b4c9690472090c5a5496997c608ac5cb47f78fee2f8c1238ae68fef08c411c8b368f5b2b9c11587a68d57037464486ab0f5a03743fb89df135a305c4de8315138638b48d5868f0d4a0dec0ff89968fef1aac3d685e301ba0bf406e8127188a0cec1a88fae8d5703743558c888e2f145c21685a28d5703743558716897f17fc25f8c988d571fdc18a80dd053a049c7ce89970252214c4b48a1304720dec35286a70d521b2c29286f11fd6280c35591a31416130492c846b225e11e44f6838b12da145421f8c608d57037414e87f7024e265c7ce896914260c5411c837b0d4a1b2c7f58a0320be1f2c50b86ab0e1604a442987730eea30b407b8fb69fd7108c0519290985b15742d087730eea10b44f680f709464aac89a496981ba0a74093899712d2285c2ef90b90c22280c2ae83eb014630b45058d2b081a11fc23e81232272499a695c6cf0daa1bc432e8c9b9936499a616c5df0c221dcc3ba906692d30c542ff8c990e561a6c18881cf0aaa47823fbc0dd13be0a747ce8bc31a5643747f5896901ba03f45e18d2b21ba429c6678819102e30b407b87f71f6f003c05492cc808f003c5b3816300be02a41d680468fef03745e18d2b21ba03f48538ccf185a177c2bb85750fed30b607e849f01ba335c92c8c2d234232e458886d700ee10fc32990e702451fde2ae80dd01fa2f0c69590dd214e333c24f8819102e03dc7f78fb71622146411a85a30e1e193c0888051001e1fdc65c4fb781ba03f48538ccf093e3edc863889b04b2166c38292290e1d431e11785a50e1242ae3788478a14f108c051812322024a4284ac5c31ff140de12c81f89f6f145428b8fb719713fbe40c8817085a32e407b84a3255613c27f5cbc313be127c14e85e306ae338c7d785cb228a2ee4180924b0a2a145c092857f19ae32e447e8fb7887e128c1d2807707cd) (ReplayFast.packedGroup 6 0x2f2c2a98d0119fa212c58e86a50d5201cc32986f108f6048c04d80a301d210e467a4dc781ba33ba14ec127053a403c62589e781ba279a695c4cd090e184a14eccfb024e273c4cb89cd01ba27e44d6829d062a34ac1bd86a50d52194c378847b0246026c0519003140534ae1138231220e01dc4b64d2782fa3cba67ec2470a3226aa67dc12713d91aae25586aa99e30e8c21083c495ab04041a28ad4996b109c650c3a30d5b028c2b186ac991b044482290a887ab026c1ea4b2b884e0e8c0518b2a98bf03746634bf9893e0b3c2e68c76979310e420b4bbd867e2f225b0c5170a3a2c4a595c33f0ac62eba1cac00f072a0ffa58bc1411d6512de34d8525062212dc2364b0f889e03c2583c39d07fd28461998baa9413113c07643b9871a0ee4500c421224927ae09389f893d30ed487a49cba1260bf24d9c2311357403423c49a9872243220e1c1c301e126564ca8cf10a3a2c9a4cac5190a2e2c5a425c33304720dea415c4ab09a11ab62d186d3081511ee23d90fc8d57115c268430f885a0c3a34cc49b0a2e213a323c5190a2e2c3a1dccf37077117261c683b881bb1aac84980dc861f13041c68517061d0a36583851919190376146812901b90ee624b84c108d50e661758af486db2f8c2b98bd6861b01e48b242b18bc2437a06ec0dd0d560ac406e8c091902125c186909118890c36355830d22c6130424b80dd18120a34588836d0aaa43745fc912e86db02d444d8141047e406c1348ea6861b0374604836d051a32e4217849b19020c3466b84c1071a0c3c23585170dae337c34786cb13862db46228ccf0bbe2b7a1b6c0dd19c632e424d86ab190239dc2ff923f0e56149407a924519ad0ac607a8cd6851b0a3415888dd01ba23f416485cd061a0db2158c28d119a1aac14682b122c623b4146888d061a24a406e88fd05aa130424b8329062a11b48da86dd0a4a1ab438a837b031611e2186c0f50d550ac614680dd11fa1aac48582b1111a0b7c07a92bd12510ac6146890b01ba23f435580f512520c3446e85cd05920ac2186c2eb11fa0c3416a88cc861f126c6e3430d921624a41c683ef072e3eca146c30f0d560c341cc85c901ea2bd461382df092e1304146917d17e50a361cc86ab051a12bc07987ed020a177c1dc45c987321aac1468075095e0c341f7916317e60cbc08080f501e61ccc6109115185e429c5d343998d560a3403a84af01ba0fbc2f1839901ea03cc2e482fb10f2123493784550c8d1726355828d073203d418682d500ea0fbc2e48497098245fc23684810a4a1c5423c851522261a34260846d0dba1ab436b865306520c54091837b01363d32346cb0b225e329a2e4c5df0d56041414680f5095e03cc41583b9999a12421ccc30d05aa1aac14680dd07de458c07a80f30732125c2e4439980ea12bc399916318ca349c64f8e2d01462f6a146c30d0d56037407a92b9051a3044613838d098211ac292871507322bd416f851d0bde11f4876842d084230bc85c8c2087331aac07a828d184e130495c8c11071a11ac29287150dae1b2c23283ef0fde03cc1cc830d098e01cc3468bf30b9a0b2408085ef0dbe0ee46e5468d98221fb45d3804718420fac1d1842113510a36146830d05aa1aac07a92b901ba1a34260846d0dba1494356871508f21ee442585550d31212e59b92bd1a011a6616a884b258a4af44ca831516e608f41bd468d851a0c3416a86ab01ea037467d8b2f0a3a1a642aa8cfd193e34e418a842d048e169494b837a851b0c3416a86ab01ea4ae406e80730d1a0a342e4d17f0b9226ca146cc65051a2e3c12c90f1193d0a3664f831b02020cbc16a8ff704ee46ac348868f0d161a9414681df06f51a363558073061a0b541f780f501e60e6495c81050bbe495c1758f611396130423686dd0d1a26ac41189e925762dcc13a831b051d272e1f7882d19f62f6c4f48333171e0c6c115837b0d4a1b2c0238d2724f60fac1d189a98146101a425c4c105aa2c74585838d05624964194846b09022cdc36b90b90ca62b9c5b08b2a8d330b5467d8b8f193e2cbc28e823d0b3a42ac354430d8d56037418680f51812212c66b84c1092e11b4292871500ea0fbc8c084790b9a14546229163162214648898cde88d31a3c4d4430d81ba206440b86ab07de32e424d89cb057603d40798c0919ae0b0c16c84c1188a2c44234807324ae1b5c34c89e911362f0c40c8c81139a0c324f4c2590aaa03c40238458861b0c640e7830d04ea4aea4e5ccb907de03d40798cd707324604260838d0b9a4394622851d16220bac7d949b386a2184a41bc879020a2fca2cec329248d12fe12f83f8861f26cc18788cd0d560fbc07a859d095e01d40798c33184e1194260873318420fac25f8bfa8e670e9421f926e8d873264817924c8b3b1aac07a92b91866309c60884c108d21b5c82f8c9917f50c3e35589b3061e24d42e582d501ea0db68c08928861f0b5435580f5061e0db42e583370b3a46043618d388dc333341f246c385aa4604508927d062a1ccc93186ad22c60dec1238b2e8b3b01d425782d507de483422a80f3230249bc415862286db0c3c35580f51a7a125c260836d1a8e167423691630a4a1b8459d436d87de1aac07a883710720c3c03a84af08aa03cc311926e861f1aac07a82d506da172c187918119f50c3e35580dd01ea0db42e592b905aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1aea4d5c48521f126a604f809d17b1269e0d48270931f36a46d7490782ae07e241bc5d50bf91c8600480f88e3b002427847118a5617f237cd1f504b20732374c43901d51ab600683890156105a354c33f18751a9e0f48f268b37145c2cd45358a6a0f7a327cd7b071d145635886f88997088c33e865888d3177c1a7861687330eac83d424381f6090c2658ca308d20e6428a8cdf0a2e328c1d8855901e6226c88f8bc30c9e333a352cdcd1da605dc78a464f884e269a2f7c6a50e550e6612184cb194603ec23485ef1812311466b82c3073232022f7c2430c9e132c28a807522c617ba327c0fb0486132c6518cb88a2b154c265c24301f603748498cc4896f08d4388446981ea090a227c5ff0dfd0f56243910e872b146485a437b920e493a164c42d0e42157c1f583a30d9e441425d86e284870b24121837b01f60e541ea89e5138a0d0c2ac889b06ae263c7ff86e887ab03ec26380fd093e113c807844d0996344424284690a2e0f5416d86ad228a337423c8c510e261c5438e847d0d961494327846d08de3b4425a838b077a012483b80e9203e33521eac4c7181e2fd460385cb068617fc232923f0e5a1cc4371865b0746048c1ea8c0488d332fc63c8c01196e172c1a185ff05b626ca227c0fb089e39dc6408ce319ae17fc2e5923f0e5a1bc460482db24cd113e24f80fb1902338c42785150a2e26a465c439581f60e5406e89d8872b03ec234900f0be232cc66585170d4e31ea1bdc243059203ec1bd883701f6131c07e849f072a420c807844d0996339c6418cbb1a2212142e583430bfe336491f84650e5a1cc4371865b0746048c1ea8cd0872b127c07e80fb1812337c73b8c8119c60b6c132844f0bfe03c4952923e86f703ec1bd80fb096d090e16482430d52312c07d89df01f61aa42ac889b01fa0e542248077220e03a4113809b190227345e18123039e196433e82230aba158c8998cce872b127c07d86a90ab2226c60482db1972145c1ca8cd708f21c5438e85250c9e11bc768838b077a41dc4d543958ab2226c1ca841f087226ae6678bc3134f08bc6504395902e20641ca805f01d203c45e180a9044e32d466746a981f611a480784cd1a5603742678c9d090e0c8c4ec8cb31982107c30880fd074615745d780a3177d090e07d82430d5211a241bc55313c11aa62a98cde8d4b1a6c18842c9859203ec1b985e306021614352900f01ba1aa2356cc8718f231fc2e58c508d53178c2a08c4b132a3eea353c49f109d1a9607d83730bc60c042348559113630249658c80896f420c62f437386e6258c16c89a286e70b6c1718aee8593090c07d82c906e6154c234c0fb06f703746624373a1ba302c6638c830632156444d42c98bc60c049698faa848703ec8418c4b18bd03ee23489a7106e03ec1d880dd04860b2416a837313d603d40798ca3223e30bc61085170746109c3568ba684871a944d3883701f6126c84986a90ab20dec28b89cd04860c5428b89691355090e5ae831b04850dee6538b9706520c5407a8d3917c625a40e7837b096e1a9a354c0dd1a36324c28b8329062a2f4411c89aa8d4b11a44d38073106e03ec8498c2f0b3a2fec2ac832916aa493435286a90ca61bc484084810246026c5d380e9014610e461049eb98362fbc2559256934f20dc07d89a705aa049c06e8b08934f049c06e8aff15e6145c4d385591896049c4d689eb23c127d601391f693d70c5419485170487090c4d549a781ba049c4f589a7062a133c64e841f13ea4a644c94b09935a312c4d34aff9426312c4fd4af3939e312c4e44a11865e28424d9caff24cd20de57988372106154c4d9859c95e711a4132883705d60d924d9c0dd01ea310c6494837a10603742a989ea8d1b1a8c339459d81ba306a234c59d08d203ec41b868d05aa2bd46518af28d1b03744d9832921262cdc59285170ab21e9c946868c95e7037457949b39616328c58448378b3a420c06e855316491fde06e8b248e4f0e3409046ff8b961c9a2cec83708d2037407d83b10bc6150484982df0a3a27344d987f70b3a156413586fe8b3b306c18a859c8fef424c16f8c2f062a1fdc4d549b385be14745fd8c93194e091c4d5831b0ab22d7241bc46921260b7c07d851d01ba27342a98c9318362f4418a89b28d1b0c5c4d5446981f611a48418c4b0762178c2a0868d106e0a747dd48378bc60c02346c3b10a2e14744ca85f112dd11a607d80dd13d6154c234447ba2f62722234c3b10bc6150414e830108d2049c4d689cf062a3e9a234c5170a3a049c4b7429d85aa0b7c170895c81f703ec849829c8733173423489c281f70a7423d80dd01ea20dc03a868d065203ec18a83991886112488380e9044e026c1bd8e2d0d4a1aa463286530de2326a621cd1318aa305e24b9090873320dc03a916301ea03cc1cc859d0bdf441c2ac826a8b3b2c9467e8d1a873312bc03a84550aa62094666926e81f71a34194883701ba01d460d80f50892441c61380e9044e125c04d855916aa167435286a90ca61bc409180fb0902040443c85ef17e60e6428c8553185d1a3606e8075192603d42248c9f01d2125c04d868d187e305c08092e31a991a362f18bfb01ea327c24b844900ea12bc8b185530d1a1c54292846f07160f8c1f085050a7520de15d82c905aa20da425c337188511ee14e8c8b1b8e304418a82d50652) (ReplayFast.packedGroup 6 0x247c07a8bdb092e17b4389868f1e6d11e648f834f17ce172c23c85ed092e03d45ed4479869e2f9c48f8bb708f218645f1825d1696098c573810506fa089c38d867512562f2c2938049125d24ae38d867504ba2d2c1318ae7125622e448f8227009e24be0cd8141174d11e623c908f255d24ae1a78be7020a247c2f1837d04ce098443c8be30a8218647dd491f923e22e4130892e923f2fc448f892b17c6098c497492b8a32145c5738bcb22c624aa48fc92f04c62f8c48f8997174e0b0c5d8834f22c6295c5f38bb71796186424d884e923f127c1678bb1069e295c5f3891f176d24be4978ae6a18f06340c08e80a15314042a38eba9e4f3c240ba8ec297e323ec4cb4bef836a406a5d7c2cb15ce270e13092c6925f0b645d3492d86322e9a495cbb105862e9a494c49b0a2e247e30c884e921322e447dc12514ad23ae217838d0791236e1d18429013e2eba465c413016122de25882f72285228e08c801f037a037c976427f9eba0a9c13f486f840e15a2302c47d0c09214615f8ad4853707ec14d475187462fc23a7cf2711b624b43a7892911d621bc3a888fb21264274428892f01fa0d0c30c892b11461954091916d1211228e46d892d0e9e1d4447d909d125e1864495886f11d60d0c2ff88cb0d3623ac45b92a10aaa228a3a7c74f10dd236e85488da9213247c05188b691b723ac437892917de24bc42888db11961d4447d9009099a133c4968a7f21c2121c4e189090d1e18441c187130b6224ac28b923c97df236c19d885101fe232c16082770bfe173c14c86910d2a1a4c34d865b0e5a0c4c6e5860d043222da2f4c2770bd242f248ad0d30b5618423a8d2690ea221ba3a7c92d0e9e037448a49b3898e0e8c0518bef1365430e022816aa16b3ff417781050ba6445c85d85c10506140427882b5035e40b2855cf4d20ad1d3e3a790a9a12624a284ccf911d920a1c17a8faa9e9b040c03285268e9f23ac4288f4d0aa624ac3a7892f0bfe21bc4949009088e24b44848149099e186491f8517083e10dc3969145123e1af4848c10d21513d363a7892f11d60d0c437474f8e9e24b4793d00912511d3e7a6874f0ab222dc47d88a311d6152c0e78f2722d249a2793c8b711f6228c115892b04de187c7934f7f8c3e3dca7a6c8b70e9e427443788eb11b61564451854b039e3d344968f631195132e2658dca9ec70c648d54f4d91b623ac2e08281196e232a3a8d093024e21423a7c74f0ea233362a790850c21113e1a0844e8ddb0e143764b338a0e411a596c1dd0ab50f362dc83cd0a812ca626e853c8e4f3dfc7a68f630c32338a322c5b50a75074e27f817303a517ee232872687b317ec1ec85408117022c6c980a70c8a19ea001c15f00060752516c4af199a003c03283e0912303c40368061001d1a5e516897111222ce46258b3921062cf434b8b2896431b5c57f4697945a25c459c900f1642127464e90e9165a1a5c599507b8bfe09dc84c4a2da1262ce2448c891024a28b2822d2490256049c42e502fa4ca30224bdc24712f6118a80fc8ed232e2332806d24113bd3fde6df83bf1f993fae1d383e4848f12b42548462848b091c12282491789091e45d824711613e761e0890c9eff33846a2861d1a913d8e66f8f4d8c36187c6a34dc79c5a2c2a370c6e100ea03d41d985271e9a0ecc081920b20ad1b860798075095e03d412d910722221b841d38dc707c91b8603a825b220e12bc07a91111e9a12fc29d86e09e9b096c96f4f37976e270c5d347ad839a071401c816e847b1eb4118823d169535de6bb838e9e5700840ab4edf82b62bd271fcefd1dbe07a46fb4dcd8812486a578d2fd15e214746094dcb82020cec0914d4d805a004c05b80548d6313cc098838f0d6219b265ac035015d328e17a8383196a328c2da922e996b0bd41c1837f1a9a151c88b8cb49a9b17046a684b1212637346e58eba9b9b0bd48498d39213a1fb41c19093027204f400588050ff21e6c3ed82771b9a1f1412d82570ea602ac3d7809d02b638fa6e6c13b027a0c640e78f2a9a9b35342a38dcc9cef047c0798a389b9b445c69c4d4d896235346e5c5d5168e371e27184e120ae040c8cf4d4da12620c441790328e3b04dc38e91909a730bd41bf8cb5070533ae15f815b04ee3bd265bc1cf063209dc7954cb5968a0d6a651c2f507060dfc2da90bb06b5328624f82e10bd5327e2b991169937105420c83ad0155321e0c58de298f300c4102815e98cb3a7475c817f1cfd317e97589fe98a30d7430d8242988717341668ad4987746dc17e4c0185ce21e25f7c4bb19d6048a5a6c2a116992f661df838e96a307d40ac4b4d833e059a5a4c2f324352d1e17a8eaa968b0bd40828ffd0bae42ec14181c123860ad25a1c49f168a420c44a84cd211212845a1916d169210bc1c6804d168e130435d8cf107460fac35c86cb22792bbe5a68bd916a218642e58b45201e2d0c577897517de2d1c2218d1106f62d225f7c49b0c32172c26282c901fa28c2577d00f168618642558aef09a2110c5a34bd9969a2d1484984cd21d2403c0a48487099e2d245a18611083e110c28b838d0aba2d1c50083a321852da608285d705de3d82584c00b015529fe8dc82fc9097212c53f4aff892a4912579c49d18a12bbe2118b688d2f109c34b49eb80e647724e6c42922dd26ce21090f2879312541e446bb8842)) (q (ReplayFast.packedGroup 6 0x427411e81d10eca0514521423d8ec6127c0ae8143213a112c3d382bb099e09e420f823d098e03f41478b790a3a014457986bf1da10a3e07e84c7057618642e58af31f16049444e423d893e0a3a0e8c763093e05740a1909d08961e9c15d82a106fa08f4267841f04f20744147ca491476172c28e80510c5217b20e8c44b0f4e07445bc851d00a2049488588ab18962e120e8c0fd098e112c3d382bb0c32172c0e88af316de45a45ba4279899e107c874849f08961e9c15d8b9516e2290430c851d00a203f45c88c8d22da2e1a11ec143112a0df4150832302ba42743b1844b0f4e0aec5b98a4317362d7402880fd0b9617fc76886490ca6417c091860d041a087c10c8fff1db505760a182e7213a43843b287c5148605741be87c723e6115444841d1893e13048d08c530dba359c31690d682bb050c84e90e114861d9417381458f7e47ca0a1c44b06021d8c44d861f08961e9c15d909321f22d543e387c5172e177c56f861116ba184c44a823d14862e242ae83150646028c8338b8f092e050c091847f0902051420686cd0d9e1b5434586f10cfe17b41128179052105161f5907a8287226c5aa83150f86195432c868b0a4a1b4433e8223044a07440ae90f723420a3c148846f04f205140a186eca1ef280483dc55316fd1d8e3b1898921262e623b1c44b0ec6042c180476397320b9c4c4907b171632743b1507ba13a2e8487b908320f6157c5ce50f78ec62622879c125115141ee80790e918962ddc5c989bf17053e2e8418b74943f0494455476391520494523444b88961d8c17282ed11363e2c50f8a470c3629227c5c44b0ec60b9417582ed11363e2c50f812713153e2e44d861b21e51d8e83d90930ec50c961928f8aa0f743dc8048762865f173c080832f062a41ea87bc76321d229fa869c61f0c3a2e824e5cb9d0c362e7a3b1c44b0ec6226c4e58ad91732187c3098b970f8a1f1c86949cb8ec6226c87c82f722011d8e22582f3025a46743b2444b912a4424225840905ca0ecc8b3876306b61f1c3e287e88ec71d8c3b2cb99228e2e5a3b1cb990b861f1c3e28b5914862d74716809b01461b245c491352599112e88791091396443c44d910905d60a94889861f0c36112c3b18765130e262c8448adf0c2225f44c0855d20ce260c1dc916912fd112e874889b0896049c520444b9136133c093844b173e115c87b444b8c2229142ae85732112112c51f8a3b137e28f2889c5891135443e44d835105d643ea2c4c5891311442617982f72012440687d889aa1fb1f1c8a850fba3c6261287ccb9b0c362e6287bc12b115543ce09389889a6f0ec41cb91488b13049c523451f805a0efc02a8d3709a5145627983bb0b120e3c28a851e8a47151c2d5855a822f326c0584037806e045c03d403182f213f40188522a1e306a483f50eb837a046418050e580424792867c51509a543260398c4e9a472ad41ae81291a3e24748418c731a45409e18b929ea03b12b487d4e3d895a175c176914298e7187c12149bf937e2bfa636c61f01b9319e2a590b6989f12c46274c57874610a42054c4f85ee047a623c67f0da92c0e3498ada94f7186c61849bf8dae1b2c50048df8a6e35721e4cc6d0792311c84989bf024e29ea1e4cc6d203a237c71e89bf2012403c6398c4f189643a42678c5718ce2cfc20f84c1071a2c0c28e80510791407653d8e3d024a26fa7c0c4ad0bf93cde51c811e9c7b424c6364dcf8b02241a1c9c4490725357e1a085650bfe18326aec4ad07cd355e208857e9aa7223c44986190d2e40244464cf38c322cda5ecc4f317b12fc60b88175031e063471e8e4d238635725d7c0cb011d000e27f85450426000a34ed043204633dc26b869c975b06fc29e4bab9e7e3c2c1088e66827f04fc74281850d4904fe09f81910d492d3e6b183bf1ce12d0e00b8d56962f3f647a182131e1d2bbe03c852694eb14648674a4da04e0752518c86701ba23da508c1290f45270e65e851b19c9247e48f89c314ea0c9c52649c3864a0cb45274995a03a025a4bac0bf0172354a497c51b121d24b666d838d197924ae4ca86971a42146c679491f86522842484cd5f0196376247dcbb514a20cec5d642978616083c14b8baa91b7172c93348959696424c4ba88db1896225246dc8db11f6424c5a1897491f7424c4ba9009169e2bbc44ac895024a28c246dd009169d1c6e2a586108ddf14f429d85d71b9d11e65db847917ca1c6c5d88b4514ae265c4e1847917ca1c6c5d88b45132e0df43778b4b125a2d2c5738ba720360b5c58b46ef8e362ec452b847917ca2d14377471b85261c6c1ad48b79f563b240ba8f0e8e371c6c45b88b904c2242245bc47917ca174c47d89970e36295c08083230fba1f6c2e09117174e157489a82bf17ae2b9c46d88b71795242657382bf174d23ee38d8baf14ad1c6e52b829308f22f941be85c1174e0a0413b8f811f120c645a58ca30ddf096c96389968b5f16bc88b447986fa11e44cb871b17ce2edc1a78bb111f622e41308ae70b9a295c07e849f123e178c19187dd0fb637f448a8be31e9214647d385ed0dde3cd238dc9090c321c6c5f149098b9611e44cb849f123e0c8c2f5871320be48fc2ff8bb68e3711e44cb8267121111e652b837d08f21c6c5f1826315ce14745e58f4d0fba1f6c82b471b8fba1f6c28b90ab179511e623c8bb10b9a) (ReplayFast.packedGroup 6 0x18b26b3c1111a1243a41d1843d15be22ac5ca908318962e7c147851721d93426092804d074610f424d8d090d9e1af41e383c5022243a41d8843d0bc629043b2838d22d228f2684c43d15be04445248619148a45a451e88950aca280236fc6df0221272e21e85e315be0444869861b1396420c45546dfa1061b7c44f428f887a2b7c14746dfa2d2044221ec43d0dbd2c861f586eb16411b7e0888a470dbe43a45c946df8222424c4c48baf0dbe33fe5c1844d21e51b7e56f8ba10dbe2e74088861d1136424c4c4814506fe0c8c87981112126262407e8c9d1716429c44a46df8dbe22a40889093099a2624844916d099e124c8b48b771716107c5c1804d07462db41c690d88dbf420c08845c98dbe1b5c2e449cd939a372a646c4870c212ebe26781109697291c8af893e95bf044421e84cd21d2121c2678d090c22151c8458437136f44342be4765948a291c28b8a3a8e6b3c0472e82111e691bb62a3857c8caf29148448a3a8c9b04e409b81c4887b4024088440d892a0e3421083a32195044621e840d02220514911443d913604445ac840d17362d5415e86ec84eb15348194111912a0444082840d1736051413a889b21f2187425885d721762e5c29485331ffa471c32642758cae09d45ae8111020a10340a2843d0eca175c85d8ffd0dbb0ad433ac1af238510f62068b9b0222051407a8ca3171e0e0c5cc849704c61e9c5aa82d9087a1cac2928674887b172c24b83410bfe18346af855d171219d429287150bda14745b9843d226519d68d0907a8caf04442068657114a19d465187648ceb051484f465782220414206814519460e0c3b28b9904c61e9c5aa82d90cae149c5b9804f0506369232bc0f502360ebc2ed85c68cab0414326c2830569192e08289b68c47040c08f45298baa14a42fe4111a2020444206814506fe0a4c1ad4621810e2eba088ca43081a05145cd898516b218842eb85c506fe0e0c23c85c10c462e5c2b081110c9609848f8464b972e26145aa87c5028a1e9c16b8fa9076a192c25690a90bf9192e3d3898516e61ffc0288dac8c4705140cdd09f23e1044631081450b8a10345cd87c506fe17045aa838308f2175c2b08111095a38f42fe901b21520a0c7574111930a03f48f88b73130a2d54113914104c21e9c16b80510a36044432686750336406414483b50ffe3692310c40d0eca05141c1826723e5103631085bf0c4210344c28281213a188a310cb5516ba192c44d909d16b209dc310464b881a43ea310c64b16aa18845cc840d130a0b6c5218b5d028a2d647168127024a226c4528b4b0a96195a325cb550c422e64206898505b6290c5ae81450c223fbc2ec8b59050238b413b8127024a226c4528b4b0cae37f41c1440d8c422e645aa8a4316ba05142068b591c5a09dc161864b0aba184424585d907aa0a0444a855d0136028c04e820d171222947aa80e50835192e3108b9916aa10345ac82c316ba09dc5218e2d028a192c5cb861f11362d2c04e88a50caa152c1b486579e5207fc1088f551dea098434546558c223e1c2ec82808c9718845cc8b55081a2d645ae8a431c5a1b7444a440d8c422e6484e889b0c3e2e5c83d85df0c422e6484e889b0c3e2e5c56f8b891486225436e8fef0aba04140a283eb0c96103436685250252229407a8879171e17245b9464b87420e8c90384af16e5188652187c70f8a2b6488b83230b82225489a8b890c4243f45cb90a701fa04044c290b516b118863e387c5222e225452185c1226a2e2405185c5171e2b6419185e316aa2d74300814520d22e5c64689852282049c07e889b0c42048c84e87350caa195c5ac82810d66149432582c104ee1bdc854846f1f0a2f6600b8bd8991b1f1c3e28ad9194642d41a84c5384c24b925c8c12514852e1e780818b1dd52dd68638d8096e3411444d47c39dda39441088f1e8d770e3435d467f82b619fa225c15b05f73b6c77683071dd105160a282fb08960bbc17a9204889705142fb844b05f6051456c91170ec61f0c3d3901b11d71abc2e290da8f87445c56c837d0b5609aa3b1c2a1239d192600380f885f70bec804814485f7192417d889b028a0aec5cd898505de2d545ac86ed94860cbc5ae46bf823209f41f2464985f6188e8f1889a85f72e6c5218b5d028a0ba45ac834905ea261407f85cf16aa0aec2ff827705321a4434a86930d36196c39683131b96183410c8894828b112c3d38649028a2d645cc88951486310c34a865b068a040435f8519172e0bec311838104ce229404e81228c47192422587a7028a1f1c3e2862305f7051422582fa8d7f051422582fb0c921f1c324844b0f4e051435f87c50c460e045ac82ff023a2d2c521815b068a16d47ae8f128c470df417f901b01e6047407a8119022a188c357910d02d1188e2e384df0b7a14fc31184908dbb026c04e80a3114a33fc5c446bf828a19245ac876508961e9c096837d16963d24345815b1de608d45cb468b82d2473c2ee86108cff0ce477b465992ee040449f4649828a112c84982fe8c5b1e9c4c38b8100a20742314ca3b147e147462c4291824a1d3a147cb850c322e0213ccb790c322dd211ecb950c322e420e8c41f221505761c68dc8828b05740a182e7213a1d8c22587a7028a262c4be89850c32147487489871306420c8b4883f12fe400426088ea828b112c0a1901b05ce))) (q (q (ReplayFast.packedGroup 6 0x139c27584ef09c21eac4188ebb0f3a03ec3a18771001a1d540568461013e39d235ec05b1069197607f8bf8880f016c8748f56878f145c6e9407f8e92161403f9083212622ac39c81290ec101fe411807f0aa6209a1e2c327204d050e0a1875480ff016c41a877100fe1d241f784210cba1d5422d83c7078a0efc3c88387001a02bc73843c58ee2016c41a83ef08b610841e38755070e002400683c500fa1f7405780a1169d0f1621083eb0746101c24d86cf0d7a0f141c686ea878f1d5421083eb09360e8c36a83c70d721b2c203c4070f2302843ee46d58eaa01343ba80f5105a1036260840c8cbb20d407d879c80ff1dc43a4814300fe1d54411879d04ca154c1d1882707d6108432e80a30fb919763ce8771001a101c36a865d1b96049c1bc83770ff61dd417580b31c9d050e094879c80ff016c3b8800909c2003429f8143016a01fc056883510461ec43ce851d009e027c6b2414380b620d402d84e10a7e1d243aa88230f62147416f87490f3a0ca43d8805b0ee2139c270800d03b61f740b580b30462028c39a8e551c9a39b412f81cf02860d423b6c07b07c11d263b687490f22206c84188188f231db43a4805b103a1dc427384eb09de13842c2879104863aec30c9231103e203c26690e9090e312c40a86110caa204229ac387071214d23b6c76d103114d625384510a691db6849876d024a1e423f7c4ad05e6450a38ec81903fa1e7232ac55d137d192e1c3922a80b747ec02d90090c960bd427582930502139c270838319461c743f7828b84ee0a2c84c405ba012016c40c464ba01224fa2c4cbf11c8d11ae17a84b10bae192c32a405ba012204c41487710eea162402d846b10711bae07a882c88d70e24258920706ba481202dc3eb0986139c27584ef09c217fc094875501ea20b423284c100b61bac39586d712ee3aec418920d10460e3424a846a92ef42f449fd2090ff5162641385890aa620c22c4c8290eea204c1ae9209240a1fec27584ef09ce138475d8329107216243f748ab8256049c39e879d21061e7a450c04b1b7d115622a915c9053049c409d0090f391e5e2ff855f0c111dc641487711142204c09387969053424c41448a983763caa450c1fd0f2d227e5f383271955227610b8bba91330ca465748979cb638e40c68d6290bb06dc0ab483f8aba4a8a406c1f717dd1d966cd8717818a3582369c3a3071a0fac67890b3080d196632c895b009a2b9232cc04b009e2642145ceb105163e2232bcf7302fe3c3a314c3b3070517ee6b7817d1d0117a60ad8efb1dce0c1c78745898bfe0c542f4443d867a173c36990bc84f31cbc3688a00847b145c37f4145847a402421e8111028a28d45ad8c4b01ba2d5a0a2c23d201209e42c4889f210605141d89009024e226c64e90e9099e312c5c58b93167e107c5c183a3101a43b22c4d083201205148498c9d21d2133c625841f113a173424d85170b1226044c185fb12fd162628b8101098e04442c48b7b16fa0e8c32b45898222037213cd083201205140888a47148a1734849893f21d2312c520837b147908f6849843d2012051408890451136133487484cf092608f4454885d107e09e444c88970e9e173416784c701fa10dc28b846518ee0e8c450423d899a124c2679009028a16244c4893f12ee19642e6823d086e26044bc809f13991626267841f099a124c87481450762044402681251696291c5208a350b9a119407f858922da45a43148397147a1e9c1c691671f6516262328a47083e0ec40888a450eca0dec62c8a3d086e28fa21ec7171156427444d8589112a04444be9083189632740a280fb147a291421e8a3e92fb1c5c4559093213a2dc2455c5890222424c4c58a4901ba2e146258a1e8b1322ac84e9093113640242c448aba0122e8225ec3a3084e157c25e8ba8913b044444e48a782ea3d9244ecb9d01ba2e0238bc7171139227e8498988913b227484990091311227644a9093127e0514267834b047a107c8b4844d130e3e7c41f47178e2e225244bc85d04f245a445347178c0204440a2900921d2133c7548717148e2d7c5c985ff112e1f2c3048b9d22da368a44bc72b0a4a2bfc67f4717a1d21c5c2e581111466290451b82db11b6423c8aa47178b9643a40a284c5022203f409280dd112e1c5c3a78c4b16f9225e44b8c4b16a51c5e16d8af28dbf175c29982ed0bf91b4e8b5862c8caf11945fc462d81fe09dc831443d8746108411c85630e2e1b4c394428f871a41b213cc111113e03744544145a12643840a2423d822225fc80480dd131105164be811120122ddc0a2889d147603746258b6e828b049451d4111822210f40a2823d0c32424c13c9089210622744be81250cad09e60888145087a2b7c8708278847b04440a28adf21c22de20a2c11121d2051421e8adf2126133c316823d172a2e342218437088222ac1478b9f009a498211ec1450222424c267862d087a186c30c889b047a1b7c8b688a1024a28fa36fc43d0c36226c30c823d028a044484984cf0c5a229c0928a448c5b10f456f81111316260430c8441130d051621e8adf0222051484986df0c5a262c30d861911362ebc4c385b707051b7e5b281108c5b10f424d81451a12272c44d8d670b96186411e88a70dbe0dfc42e8323112a03f44d9423d8222133c8749093076210f42f18adf2106312c11e8b3f101a) (ReplayFast.packedGroup 6 0x3d34293806f001d289612b87b10f5e096c78d825d06b6292434b922f222e170481e8551226a15f24c3c25704b6089c12e830312d621f4514896192c2424c49e900921c21a5c3158541144e020c16d898692c30c8c092909312c2256c4b7900921c2027434b89651c5a10cc5d98a25069e28ba43ec87d144604944ae909315e92b5e874909301f1297e26f905292d70dfc181c96b20120df44b5825704ba096c84990e914fe04b42668485090e122425384cf0ab2154422e85c709be16fc18182b9208e10724b5c37d04ae096c4b58a5f025a0cc252fc2e71e3525ae12b825d04b60df456b82e705d225ac0968697145e186452f4a2fa5f628ba56bc25715ae28a456b825704b62b7c849893c95cb2bb459c4ad786fa096c12e825715ae0bd434b8ae521262bb6096814295cb095c12d8ad705ea1a5c8498ae715ca02745244ae584ae096c56b82f50d2e0df443e887f020204b4449902b11012b7e0858ad785fe402478d4a5f95ae297c4ad812510f52b5e78d90e10a8218ac7f14a5f94be03742ac888694bf3c6c092809d12e639bc5dc8959099d289643f895f024a2892198cb0506622b8a4b5c96f111e0494515496792ce0e344b54a4995ea2c046e38a28948f10fc2be497f84ce2c3a48fc97f15e91e8e8068a470f46049454d47a3a01a04ac52346a9923e1e8c3548339068a2a02354c6a914ed1106220904e948f403447e812710e1291601a841101c202ba520c7e30c6128fe27a81911ae520562ac88148cd7004c3354a3d97862f8c30f8be49477104407180b0946f12942484a358a02151c2bd860f143e0f2c2488539094a4a3c1ce4a33824a263250fc03d0155284625683e0939b068c75649cba29613424d0d19b1342297a4c8cfc513223e424d0c33b067e2e8a4c8c30b1e85262e5b487f8927f24fc6c042b782ca0ada4c4c38900b61db438085730839261e0268db093070414600498183f211d4088497f960209dc585493f927e3c2a4bed11d1e1d25e610882191e1925de6cd81851edd24fe0c88e8086632bb41a48a20865b0cb41988be891f7410412848ab8c7e034404c481d82fe2072453c19f0ec521760bf89a1103920c615091cc905308048184093840215140ea867b0c7e024a40fc11901f1207627e8c78902b008c1cf48138b6614f2408c2071a4d203e08c90da8d630efc35848038b561bb2060c02d018201523f2c2950fcd1f8e31d80908ad31a342b447e18fb2332a16ec2dd15f11f7696e8cee8fb3348c69247d786a23fbc1ab47d58026033c02a4783834e1b3a328c5db0ca11d9e17682808e7f44d488b43c78fba016c8b6805b0fba0f1c3eb843b886e133a1e3c3c70fba1f8402d83870012003480484cd21261f8c80284a1133a133c3b387d50fb2110c28b838d0e7e01f40268dc8878f1f74804805b0fba0e2427384e10af6105421d87d50f061cfc4018767009a0034004807d0fca1f843f185390c320f1a401d0930fb91eae6178141166d1e962d88d2c8117086404547a3923e23ea358c0170d610b7e30f82de8ebb18643ae4799802646fa197c2bd065d1e561ae8c728e37177c38d479383da321a3c8c049168503be077805a8f0748b402d477d804221723b8d14d00b51db6907805a8ed7479c823412188420482164c4c505910b7e16f8cfc8ec3108c949475d8846494202cc42300b10f461e883968d5b13048ad43738d5a016a14ec29d06e51d368438c568e93424c5d3474382de010c82646eb835e471a1b3c5d50a0e3aaa105c36704151b3e01c90ac8b9305046b68eb9030a39fa2c1c5830b923a8c0bf8ed28b9305e40b98f7c8b073c54778818b1d0914d629a858315ae06540c98d868b0714d46bf8eeb032e3c0229ac5350b0605f40bf8db08b0714d46cc81851ec914d60bd818303023682228c53508a231940bd81831d4914d629a8b87030e063c77945359cfe39ec0ca8e8688a305cc0bc88a687e3214c509843113f107460a18b3c815b125c23284c30746172202dc05b07e207444038803212602b21f8c1fd03a108a6367872d0979074602d878e815b049c3b5407f895a0f9202dc05b015a1e8c0fe807e815b01fc0fe80ad00b647e2056c3f100fe1dc4273800d03a208a439e80ad0aa615543ca81db0f061e0404680a1039e375a114c26709ce13ac270800d213a15549058535050205bc0ed87830f02073c114877d196e1022114c15b04523b6a0e8c3f100fe160c0e890830f3907463ce873d0ec2114487491690706133c3c987990f2a459c026877d0a3a07422c1c7a50ec201fc3b8800909ce1384006826704ba098c39e807b03b21e043be87830b06012c0e785651b291b5679e8f2303d63a521f8c79f00b601fc3ce90e90ee2002400690930ec243843c983f10a2e1b5459f873d015a01f40268d6501421e0a36ad0e10f26145c8498761001200343be808105c601446e98db10c321e9484e82fe828733cc59d407f80b61d2403f86eb02861b54870879c8dab04a436a8c6d0e8648c4223874c8e871d5432588268dab1d6491888308a6b00240068788828701fc3a4853500fe1d24844920d028514d636a900f08a30e1c0048389001a129c29a84510ed91ce625792068dd7016c41a805b0e9201fc8078a110eb91b5682c877489df139c27584ef0d7b1384203cebb106101fe20386bd080e016c03f83f10e92)) (q (ReplayFast.packedGroup 6 0x1012302c5ff14121cac3cb4405898a1b94366872b0c0a101263bce1b18eb3acc0f38f3098e7157c5eb4c6599760e346634c619d8e38a40f38f408f731ee442748518b9e1c8c8b58850978b2b245638a290a322b2c52b82350ac23dc48248f6e97832f142b0855f17812f166688565178931660fd82071e8616047ec4279868209e232ec2cd0cb917864548dbe856f178415b4c5790be08e4439497d9fb225f473543958b964564847839498033cfc7e0820f1e150db604e809f06d9159e2a2802f09fe084c0af868d0acd2fe65e881cf19250c26184927f09212fc612c906e97bb0e8c491452f866a0cac52744bd8aa23fe42978fea846f08dc5744427884e145c2af85a30e0a1b2c82f84bc97272da485a486f89fe21ba1d7c119075d1e061ae87808f4b038c3d24b4d82da42e259fd0e9167d28fe00a8a3e8f2700fc5a6456f89ea1e4a2b6d1170ada15bc64f805b20651afe1f78d36823b047435f45f1821617c21d7c11b075d227e5c9889e806313d4018413f809204fa07dc35d01f5296e16a82e1128526a64d48a5b01422aea48ac93b0c3a24da3b8c9150b6e1dc225dc38909752f560e78b98979f3ea479882191cb1058e874874e820f041c0b182b497732da4258921520d12ece02d844515d92ebe2d88fd28573175c25282b9056509e62b2827918e90ae615c82ed04fd2ea620b805a974732ac5f381cf17351b4e24a84210da50b4e53882d312a92e861c68fcc973f3da41ba8fa0861b12bc1864b9d8136106215ec2bd16020b445f94b959f9e3b0c0bc8f0897270cd41958bb6971b0bb45144b8b8206017408f4b8795060e34542468989221a248614b85917a21d449b916d016224940518e6a97070e345544b818d163c3a5becb431ee52dee30885512109145672890791e3d13ee27d851496ef137c5bb42c5a26a02c215ec2c5057a2bd25bccedf17e52dde272857c96e3146c2d14adb871a2a9a32ec15b15b60e52261c4c30b9a0b3c28b842721020e8c389865d0d9645da5b7c2390ec112de28c84b6907f026c41f4b6596de2d94694856117a926ce2e5834b13652dbe6488d4096cb15942af8bdc96b74a8c22f474d9abe1594050874c955b14042fe45af85ea48bc2d7838293ef10cc7cf46dd820a0b9c7fe85d7168e0a0c36e4751839e1d424b3c5cf0bdd1d467ff8f4288d742ec29982f5096214a423544bb883a016a25cc0831b650a46689909313ee2ab45ad8cc3097234540b6829089732ab484989f701fa1d4468c84c512ce1d3c64e9009201e34342668d1719da157c21383a30926172c30c82290dc612ec25c4967955a424c4b34751899e107c8708ced212627dc440855d1a560c8c5568bcf024a03f43a78751193a34325add0091a2e04a43a78d1316b61e5468a4b5b824e1aac4fb4967824a27da4b2c96712c912e625c91048f2f0d0c3cb47e5850e1f923e9c007001612c4256807c8ae311d43e943998ae20e62587c1791df92bf66df8ec903223f5a53dcf31042239623c0c78105b926c67818fbb030a36ca36ac6970daa2c424b1cc3314f630224afc96305a60af44af496395fa0b044b14781853a0b4c16889708eff2f9c30d8be485bb0a744d882dd18191b5630d8b3a83bf1b543bf81e503bd05b6133878102da427c173903e8f0305b484f82f50f0218442de8a7d81ea171a3c0c11904ce16a4078477f961e3b0a0b6c55502d90a968e691c501cd070e01784fd1a8505b653e82671bd611d40e182a5213e1dfc2e282f30bf20ed407c87a70212007c0b686ae8eff29f41338deb08ea04440a285530efe2dfc06e8b988eff0a9484f8a7f0b860bfc2a687bf14fa099c6f5847503861dfc3c08b6316b6071a5afcf41041a39225adcb5b09e2143c286861106b5147e00b851e96b70034270816e96af17947984b539b1e3d045a7c8111dc12d2e6aa8e29102237e25a1cb431e8607bc7064b4383c6078471541c38b660a94133909f038603c407680350ffe14c417f41c3a13e099c2d981c2961f1b540f08ea283bf3cf40ef8f6c960b4b3c5828faf1ee52c168c981e11d4d2bb61c4841500b52b7e0db838294fb15542a681d8944f388470981eb1bd111ee23d89c683db07b46be81eb03de37ca0f6ce2b1d9207b47b94987930e4b5452b8341159528262618c60854b289c133838305d20a94841855502222e6452180dd14122dfa513c267070607747ff8a2708e929261028ee0854b0a940ee8a491ffe099c23a4a4984ce406c517844523160562517d1eb02b10a962aa82a5213e289e172901a854b1efc1338555213e0a8c15282a105ca1e9c5138a7d0d5d289e01a801f0ffe02cc96180f8944b12c42949032931b15847a347498e9226324c3d2d5151517be2ff81cf068217bc8aa496b80420562350c5470b4e1a824b0c1a320351ab61f586ac90fb141c8e3887c9127174c7c04881991a133243fc04d144d21f60828ffd0a4e150241ed0e108b91ec606e86968607050c34b42c392d6096c12e825710fa0c0c447887b11021ec4874874f05860d3c6a988930f961cb43789093201220f434b82db11b50b0e42d84c710fe040480486970b9a0b0c84984cd107a129c57988848f63095c12d888d0607095c12d896b044e0974181887d12c23c6c4c38b0b15ce1ebc59b87b1013a03d45978a25069e04145a28b3b0d2e186424b884f0f72) (q (ReplayFast.packedGroup 6 0x245a087c225021e0a6c804847a81430284735447b844a043c14d89b708f624b437fc127170111ee5b284cd21d2438423d8493072e3f3432e88db15460b8437f8ab115b62b02551cab317062b0a46dcb8715111bfe1958c990bfe1bfc39685170de2236c5514ba3993e1d3c1c6886896cb43a463c49b7844a043c14d89b716ca049c112810f053626dc496c92d192e090c6644b6585362d944db4b9393b203744f14b6596ca2e060948b6f048632325b7c85701ba21325b2c92d13b126de23d888121d243841cb899d1f9a3f5c202812b096624ae64e8547136d12ce43488750a2e21ca23dd0e921c20e5c65b429b85361b92188cba119ad0bf624c91a085370a6c2e082fd062203f40938ad90646331466f881710322f0c39f90a7199d0c462e0911713be1dd43b989f9142644d4501899701462dba17ed1170a8e156c2e08a9b0f3a1e6c5638aaf1ff244d42868ab714ae405478782391e8608443b0429b8f460a6c17e895115362a2c5658ac91932172c39686f119410a6e3d1829b05fb090c259429b8f462a6c5638ac90536177c7f7861321160c8c16f8a5717e228a214dca9b12a22b2417082fd1f55043e0879009021e0a6c112831121c2133425083971f9a11ec64e8b3f0afe15047ec8fd716ca24ac06e838d1a0e2f342b08d0a88f711ec09290e1099a12841cb8b8122ce2c6c7d58383028a3ffc0868f431b7e06cc4be8ec8970315040418fd71fee24ac3a8c0dd121d11ee87084cd09420e5c7e6847b14ea1d4458d85411fae24ac06e8a0f071a27c23a8c751028929d64c980dd13350c4687084cd09420e5c7e684cf06223eac1c18caf021a36fc0728083163606cc7ff814510163b224bec1e71c55197655a8ac5071a2aaa215c0dd12390c4626690e122ce0f64643410f8536089421589871f8a0d6c2e282e91f560e0c23c810f0622096c7ff8f431746422c7ec8561194e073c5cb4311844e32548c690a10bfe15843e58fd90e561cbc398869b0e16196c188865d01fa04340918dbf04221e0c787465da1420fc42d0410f92a22a2c5638aaf15962afc08792a90f9510ae4c38fc506b610ac34785ef1a8a19745f2921f04b60b947b98235167117be06e8d1f192627e45e885ff0b96402c07e872b0e6217bc34d865b16fe0c44091825b03fe3dca215c9871f8a0d6c5458aaf1596295c564900b0e5e1c2c67f8ac71596295c2b08ac9085621c490f825b05ca2f12215c431047629d41618f72853710ac14d491f83f607fc100897c8857427409690e1201243a44ce88811fae422c58d8b81125618ac06e869702fe060c9588f7285370894215829b222e17148458581213a0da47c8842b16362e0448f8b9304b64ab25c9d01f231e1d0e092815b132d0a6e0968323213a1d0c4fc8d1d17a2315414d8b69a02a3d0a3a1c0dd106a343432e468f99da03748b9442ba13a04b44a8879d0f3629e452b8d0916f616047a1829b159217043a1429b81fe0c8c1678ff30b9a3eac389837d0d1e0a6c7b94225a12610ac11286e48857424c21547b98d520d447e2442b844a10ac258911715b2174c2e0908b23fa0d4491d849116d2142c7fc467d95b247f41a8923b172510ae112842a8b4b1c6c95a442b88562ff48458fef05023e443a1867d235d10ae21585a50cfb03741218cf08b4b3fc46708d45106620d45f2907d047203d47b985c704b207dc86a8afd167110ae2a88a9b0f3a1e6c5638aaf15924214309832305be28a41a880f522c62afc1878aa4844b10ac69c85a50856424c112865d01ba347c6498b7f0b9617bc5e8465d9ffe19747a14225a126089406e8d1f1926346c67e921f0dc203d417892b90f7108968498d4919520d0c7e28d4506b62f9417380f50ac21f2c7d5921f07062c6c7ec872f1266089c16190490cfa02747eb8183044916962158d3921262abc5638ac90b4a34223a1ca6d151629e414090708b4b424c5658a8b130e295c7e2900b0ac20d6c39782e70e16487c1c18871058610c453a442ba12642742d2842b0ba6445c2e084b1245e0bd41b4903d1f563e443a18f0f052a1fe43fd873f10060e0a215d09308562f567ff8f430cba03745fc8b7e8cbb32a45ea8be4885707f40968323213a424c2a881db1a1a2094842865d17a2346c48b8cc30856027425790d1143e39aa686c0dd1a8a20cc6378be516f604048538d31226a16fc8d78f908b4b424c3ce879b158e2abc68485510b4a42145648b47207a40ca684ca57151633fe3a88a428b4b424c84e8a7914ae04b4191855103b61694438865d84b6487c07981f905e2055a2d2c5a504761c143848f730d1e1bc432e82c28b4b10c42d28f730476295a2d2c2270b4933f669c8d1f1926346c6618d1d06863f141ad82e722c63eac5928cf385b2306a678c917025233122d2c5a50a320b0a676c917024a27e2215c91708be343c2158fd29987245c2318cef08663f4a65bcfcd195f252c4a7838d1291327e435812b1295325e3d190e9192e31e6870839718f1325e648892da1d243841cb90091f9a03744964c9193b2049447b4c8da01e43a4266839709523f344f889fd071a283a641c32b10c931e62028fcc9133320c63c889919cd321e3158fd68f2f1e5c6658329192d320e54e8acf06562a3263cc3370686320a3cbc337068631ea372c357130e3f12202d1d315290fae1f5855f0846) (ReplayFast.packedGroup 6 0x24c7ec85a90b5a3f5c27984d91e86022404b86e50c7a0ec431386cf1e1e207473580e10822440c849846089b300040c380931fb216b47eb8021014238ac1fe8fcd00363dcc0fa8a4502a239ac0d084d910ba3c3a049c187014238ac1fe8fcd00363dcc1f786210112024a0c3c0a103da3b2471583fd1f9a006c7b983ef030e3f5c33a856e830f02840f68e2b07fa3f3400d80011ee60fbc1ee81870ceb22ac3334651835e2cca2f0c63f012916c645480008b5b0f740dd44d79fae0fa671580d500321c642b742ad8cea0002126c1190ffd0306009808714823532000cf73000202960ee8fff168500061568dbf1ee602841f780a51fa6036c7158013013218f431c863f0df618cc8118687049a0fa47eb81970782165c26982550faa030400082e1005e39ac7d58f0f033e3ab21f4c0a1055a3dcc6df80a51c56004c1f78fd301b6026431e86270c72408c12683e91e861b7c26b85ad1e1e00bc0be81fb02bd16b62d385010a8e27340d183210a7f400c2be43e981420ab47b98dbf014a38ac00983ef1fa6036c04c8639204609341e5c1f50a9509367158f731fb241442f040a581420fbc1fe8fcd1c56005c06680990c7a18e431f86270d6618cc811868717b23f5c1268f0f005e05f44088fd9014a3d0c36f81fb09ae057a126ce2b07fa3f341f785070346204c1d8838f09aa1b7c0a98f42814b190c06680130b5a14041f48e6b005a021c1e58f0f02fa0814029824d024e02921e5c50121c6068c801853c855b36fc7b980a107de3b2400a81891c5607b42d880cd1f9a02641c383fd0c7a18e47e98663204615bc73e8fd709aa156429f8fd90a8e169c280854b1e8602246b581d51e1e247c09c86a10ca240cc15683cb0a7114fe06685910a7d1efe00a91b1147d06ee2d681ba8f730a847e242a9855212422dcc5b907ba16ba346c8110d1a21ba3a8c1ff03f639ac78781a11d5918868288f428183004c310888b01811c6e0ee8ff48d9f068436746ff83ee4392372c01b132a0e3a36fc0891ad6075478781ff0a0e068c8238e6a8caf033c1f98e8c8c2f07740ac45ef82e205422f0cf43011220a229fcdab16d1061e764812f0ade05c40c381731fae3eac78785070bee14fa0ddc501037614f22d8ce2b00263dcc0668ec903da062427b91a9013116be07284628b4b02246fe8f428ae736fc7648afd02ee43c4787453186ba08c412242d394b60b4a1b6c36d129112fe0c28fd687d310441f44349985a338c1a48c4488f7157c4df446b901233d42168d0e880b10b448b4339978622e4095899685370a6c2b08c72853734cc2b18be6821f32ac638833917cd0286087829b01410db64f389f085630ac44a4804f12790d964a5842f12910c46459805110f50ac6025887e82f7347c06e8d48814302848499083211243a480483971f9a05ec496840482f743a41cb8fcd21261bfc5d1812b195d028637280a10562174c3dc8bb90f4632241b6825f02f638f417686df06ca129413e8cc5062232e20bdcf73191205ec0938be106ca25b42358fc482f72f0c58889df067e3f142358fab20c204340bd8dbf1e1e00e43ff446b854214c4787436d8e363d0c1b68127259247821b6cbc3039e226a050ca8b15360ac43dc8a5701420db412f8f7306ca08c45c6436d94ae169452142b18dca2b6c0508a8b15922a6c3dc8a57064e3f14158895105c23eac1508f0f06da099462c8f7286db2a6c564895105c20c047d542b1955e03d455f82b1154a0e5c5d042b1820a03d455f8497155e458c43c8a29057612fc5368a43028246d2050ca8b1536295c1938fc5014215cc3eb429b86da043c14d82b12012261c7e2835b05d245845a4846b213e1efa158d009130e3f141ad82e922c211ac84f838316ca254214dc36d021e0a6c84990e1210613348b684a1072e3f3415880b11cd6185c092874f12260e343a842b1a1c2133425083971f9a133c8b690832126197446d8fcd195e02c4735886d1ee6098c5b285b901063f147eb8ff70682294a14dc36d021e11ec4c38fc506b60a6c1338f7307060b9c15082e50bde3c3c2988b3885371a3c17380f507060974131829b0fee1a5a14dcfab05620e5c7e6829b01ba33ca158c105095e3d34158852702d6476c45b447b930e3f141ad8ac902da295c7e2887108f628a4172921a88f708cc7b9837d1f560b64536436d8b62402408785b108f605b41b6453182fe05cc0be8fd70bc23b221b6c5af0ba62d248c68ef906da463c19d8fc50f7e418429884ad06fa3f5c7ae86568f7f3be40418dbf0f7e0494028890a8f7f214c02789ec88f7043c2d88a57136e29e42d7895108f6099c7b98b49123e28a47a1815b156d11ee55785d310e211ec29982f30fde446c55284a5072e2e8455f447b945211ec45045b1821e1efc2d8916d0b0a424c84180b11cd6185c092891301ba2e12489c8b50146244a30bcb6f128229d22d8d16d2126438484184cd21d20e5c24384cf1f9a32bc0588e6b10da3dcc2d88b650c2d21b6062874f10d221b44358a55041a26fa5b2c26306fa020c7d5810d1b7d2956529838d14a91efe08787bf15b715545ea47bf8aaa34221b6c58508d20d3c2b98fc50f7e02c419f8e6b06da22e255bc6f31e1d26de234834f0ae61efc050ca57156e02c4050887088f728a453c8a57238a433214dcd1d1a760e34681422581ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc16146cf8d0e0b0a35bcf091e7a084c7e846b39d56440c0e446b188661f72343c68716ea3bf2343c68702ee431c75946879ade05d46d646759e1a3b1c0bb8dbc8c7f26ac46f45e18cea18fa2b4cd8f0ad236f229fc53f0bc23e9c0ba8ec48cb336e46aa80bd1ac116462c88fd51cce08847e043118cb20c4442046818bca45ca33dc6751f9218fe1e08db6842b085431f467587760ef46dd466d94f63bf2334ce6702f238d2333cde702f2389a328cddb1c82399c27e8e348c833f3c76181911b71086e08c8eaa842b0854720820f1c91085610d82151dc118fe7308f0504223ce231dce911d02084471a45e18bc214fa31bcf3f042e3f02310c6211d8a35bc0cc8eb28c4318840c6818f1b7518ce14e878105ae278a310cfa7032236b22fdcfd51e7e086473345e1830605e475945b18172032c6b045ad9c52380410c8dda8b4b059c00281508b2f38a46fc82131c01164629081911b7a35841108db48a433b1c71a82211d7d13f627e84f50a4219a46f145578aae24fa2c5d1e702d1155e2ab8179030a35ba2b9c5d10bf915be6c78dbd043235822b4c2131b01155e7628dbb02ee3c2a10ec557043a3c341078f408aaf3ce47e182131e0914fe7858e81031e3bf210ec21d042e3b8222dc41d00fe116a298cdf9017a3902289c5131e1a3b8410c8e408a27144c4bc82131cd1144e7a0821f1c9113ce0bb8d9a89b3384405c8e5083a7036c0e944d790361ddc093879e89ab0e0c393417389aa05cc0bf8ec489ab3a040c58f0a890701e43d142458efe2f0a11bc2370a62091411988fe846f223c11b8b1287d33cf40fd8f0887af07740ec438f871e39240fd8e40840b02ec1028df8871f07fc52440db81b6033471242ad838a14343d6425196ce0ad2127c1b90705082e1da807a8027004c02a42019c52081c6fc41ed833e0e0a01bc037070507567a4872683a7355406a81d6832b121420e4193819a36f20c4d09321c2020a0c3d0330ba217f424285128267065c0be8f0a8007363c6de8d8103f6093c34286810c4e408c00140c1818236ec0c98fa68183065c0ca8dac814b035c38b40a196be08040ff8e6881333cfc1008fd4812f3dbc0c78f5e812b02546b781971d8902560c581891b75024e2fd818902e63602048c1ab070500ae287816e803713fc2b48f2e802f398c7288e691cc204bc808820a8003000404a801b0dfe07dc6df8bef1fae005c0b8818502a23c3c00290ac802f000404a801b03ee2fbc7eb86ff1b7e02841f78e2b0b4a004c00b8f0f005e00ac1fe8fd3019e0f04048888b00a900ae05083ef0002006c0fb86ff1b7e2fbc7eb8e2b0b4a3f347fb84f301963a3200dc095000202841f78ec9005605c40498dbf0f063c3c0bc8fd706420ec41eb8fcd012e007427b838f1e861adc3208e2b03ce006a049cec90a8e16ac024817715fa15cc78785011ab214fa015cec9012a000405083ef005636fc04b8f431c5600640f3801b0c7a198c6b9812f09ea3f347eb81c107ae0c82015cec9012a00042d580a107de00540158f0f005e02947e980971e8638ac0f3801b012618f47eb86330a021f541d88099175a3eaa052cec901420fbc1fe8fcd1c5613dc04b8f4303ce006c2418e7c80573b24024809500021434401802b1c0e05ac0d48fd70dea3d0c4be80928057000404a850d100616ac0508ded086a38ac73590f10149005e024850d033a3ab40b581551cd600ac7e68ff717b2005c35b863700aa02d40618baf04d9026601780d91f19025600080a107de3f6404a86ff1b7e02647eb80c11e1e061471585a5002637f458b86b11e5e3f3433683fd0c763f4c0678090818302647eb8001012a1bfc6df81f701420fbc0ce81551c563f347fb85a509e63a3432b80b51fa616dc13640998002203404acec90132202c76480951ffd02967eb80a107de36fc57e80b701820f047fb83fd1fa5026676480a107de02647eb84f5012e3d0c0528f0f02f238ac00d84831bc502960498dbf1fb2151404a800101420fbc0d387a7031e3eac71585a5003618e48118d9303aa39ac10b87b92399024e05083ef147e024c33340999d923f6400080a107de025c7a1854501322c5c71585a5149a006a04cc0011fb202841f78d591cd6364c33d80938c7e024a04bcdfd000102567ec800101420fbc0ee81f30aae38ac7a185a50a8a006c31e86390cc6408c0ea8d93162e085c7358fc51ab23f5c27a8a3f1bc636fc0b8818f01be18947d540939c56006e00c858a80033dcc0528f7300363f4c04c8fd70b2e025c049800101420fbc71580d507963d0c3a88089012a18e431f90230d0e04cc128817102fe06547878fab00724754453829f132102662d8809783da3b247b980971fae006c7e980a107de0fa204bcec903da3dcc05080010126025c787817300363f4c1f781871e8638ac00c80d5013218f431c8663204635cc26a8d6a830f160404940978a021baa049c001012607744b581ec8127006c7e98f731fb202841f780931e8638ac06a8089012e20a2049c093000200845a840978bc219ea049c01b1fa63dcc05083ef1d92135c764801b1fa63dcc7ec8591012639ac06482ad03a63c3a049c01b1fa63dcc7ec859101420fbc0498f0f02e6081c715801901aa23ec04c40938ca2000200dc001030e008430b8187000200840508e2b07fa3f3400d8f7307de) (ReplayFast.packedGroup 6 0x974001858f1d763c347a08e291f52064c2a181fb0112078c1ba8682800724c44bb80cd1b1e36b40f1837500050ce6308848b090e04dc57683e116f63fd212eceed1e3e3dc42798d9b067213fc797854504ba3aec3398f6d0a9e1a8c22f84010ad5064e0c98e2889ab1c9c1ae887b08be100434680cd1226000a11fc0710a26165c0e881b909a907462cb851300e23d240a1c87b03a608fc0a181d115d608ec279423f90f6202c11f82490222156422f840101a21a32342c77d0705189e81c8070826704cc6c04255931244aa098c25500061a1431389791e1a3d047ea81fb026125e66d58b4e84a7081c12986850c4e2d2c0f18b528d1b38a46fc8e011aaa151434641d383a6366c70880cf1ed925de7148df91c02159c6aa433986723bb22cbc91f00e1081e279859703c6081a100ce11040237e249fc035001d247e2aa8dea8df7155480d451380e207dc28986fb1167098480d488b9962285237dc51300e21bec3fbd0b70e4d1bee0fb82652035144e03881f70a264a3c0ac451380e21bec37f81370976144c45c91e90cb218445ad854f21091bee37d82630f3e1fdc28946fb80e217760fb901a80e301c44c042079dc2081c7a045699972108466743399e3e3dc42b38d9a84bb16342cc8f7080e30974038826504c222ac3eb821c80e31bec12e856904ae0444630807108d20ce430a86110e022c241be848f0bb217741408ffb0ffa11e4459858d0fe2118c577918d039e222c8c748b38792045c2318aef231a073c445cee1052a3cc237dc56900e2144c23c86148ad30ce413788ab0a26165c445807104ba18442ac85510bb21774231856916123aea2b4c9310196120c2b440718672097445982570222318437d893f00e2247c58485c10a9e25042708eba923f097419c88b304ae044463086fb127e01c44bb85970b82153c48f87590eae25024bbc3c70b82153c3ed894185e647d40c3407184ba0ce445982570222318437d893f05e6455c2ad84e7022e118c29b81c9006a01c4007493fa3d2165c49f85870ac224d4065856903823c2c1098f3e927f47a42cb8931123f032c1fd8568922724c40468d1a8df70444630825d0a2647a4179891f0a2647a40888c6104ba17042a7893f12261bea49fc51323d212ec3ed91f4923f04445ad891e916709bc45587270ab208742cb888b08c638f41ac488b95da1adc45980d3111524f62c9858d1fa9237e06388de86730ce43fbc5b7022d0ce612e85b715da098c289879f0a2609743ed854d0ba2448c19c479f848a1f6c3b8467585da0d4212ec9810f3e19d412e826704b60444573851301c631843f8858d166d097633a879f04ba1fda489c58711f73b1471381e71e7d202675f8f3903ce38823efcca31e3509763cf86750b6e097408887f115ce165c069888c8f3f260440486750f3e096c08887df125a155c3cf867510121f7c48985f711f524b60728c61123f1fc42c68be2922711e41bf48fb9e9247a23efc513043a037c1be86868f3f19d43cf87df1147155c29f82f50b8a082e00f820a8fbf1e7c2fb867510121e7c451837f0fbe1b9413684790ab21f242cb80d31262245c2c683f31f951f7e3ef855904d9228e2fb86868f3f202433a879f0a7e0df410e861523d11e7e40486751e92228c97791e90d6e1e7c43d858d01a638a246fc0d31bb5228e343837d043a47a243dcca51265202633a898102da16d42db853f172a0df410e88b901a6199a33ac67513011eee3d786d5210a2022279ceed1e3e084c7b8417382e63bb43dd8f6e812713cc0498eec8ceb21ec451827104d622ac07180df0d6e0874576867511421ebc5bd46758cea16344178b7b06ad228e45188df0f5e1dc246fcae711b70d5c10e48a38b6a228c43d48b381a623f2451c557114614fa43dc51310f622ae5f18a3d222e22a65e1861d17cd21ee57385b70b6a21ec5ca88a9080619a63348e40915316dc20c8bd6914f2c4459b861f167122865888b370c3a2cea445c9310c3a1d4c5bd893490ff392471a81e71bb521ee7868fd502f23b1a43cc2a10701206e02191de8a2b141c29d40a1814214523eacbe303a224c41198514818303047b78f5f0332366a04bcbe303a224c411980971d3d025604a8e9f1b3606447b7451f9b3639447af8f6b1ede179428f47038e06389a32cc81b0cb1010e28391c1008a010a110c2210fa921be2ef868a902342ec1b3816e8c6f1884150863703223a4410b8ebe8ecb22ec491856512710b3e61882cf135902960528764840308048148d55102238a2405c80b1b35029605280bf1ca121b61df90cf17b12176414820f1c02033c79e48299f7e033c710481d8422380234ec69d0cbd1bbe1bb86ee9037206c71280b71cc9206e06780c31bb5203673282111e791f0e1bb8cde871f0e3c3e1480b81963842404c6110da905fe4bb817f02fa36ea279c09309e63a7a009c02f002516c62d88ddb017e35523d9cebb0f651fde161826c8fbf1a1c2dc853e8ccf199c6fc47d58c062fa23dcc0d30f5b1c0c6a2479f92622f8c35b80d30b2d1dfe06c8d548eef129425690248ea337e46c080cf1e111bbe06c88fc8087010c377471986ce17f425680828e2f09f44bd46fb81de144c3ef81868b2316441be86208dd7106c4828f3d1fa2086473246e59e4e3e9214bcd8f1b0236d414b8da68d9f0df436746df86fa)) (q (ReplayFast.packedGroup 6 0x71401082070a8e15ec28487ef12d62d442ac838f08c602f42c788ba8063000c10385470af61424350823f030e00ec0bf80a5017a02bc0db8981006202ee2ac8ffe806308fc01d820702fe029400181870d42151c2bd8509017a02bc0db85e302e2422c23181dd076200c4454823b09b100c632880db017608146fc8de70062389a057c5fd015e156412340af815e25ac0e240af8a0214dc0dd80af130103267858e671e7e1a74064423f830e00ec10380030a8e122c6fe86a10afe15ec284823f04b2098406f811123ae41dc14b81b105da0d64404889f06922a6a14bc5fd0eee072211fc003040e151c245857b0a12355c3508187007608fc17982570fde475c2e283ff0bba2c1c01181c8847f000c24582071aae297c6fe8187007608fc0de82ed06ae05fc3a88281052e2174313c8a917c508fe103800304de07dc2a3857b0a121a840c3803b0bfa3aac2e2823f0391122e01d848b030e081c001854704ae15ec2e282f30a121fbc3508b471bd6098435089e9039107460e8812e8917000c10385470af61424285857f0d42061c01d848b04b205fc3138eab0f45122e245826e8c4f06f42d845d9880e40ca0c3c03b040e000c39381870afe17641c18bf709e517767fa83ff2115176610381870bb2000c6ab887b07f601c22ecc187040e000c8f4820f8b020e3a0c3c2070e4e00ec001825704c2044435091e910f6061c6ab820f0dfe06c428985979c4a032c6dc420f800600ec103872704ae044435091e904c221ec0c38d571bfa083c0de87f10a27034c71385930f7108568c48c30841f000c01d82070e4e095c08886a123d2098443d81871aae37f40e4837d05ca300410785930429083e7848f3d041e3efa10ac3c906d231a44148296830f061c09782570a8e07640e8c63b03ce02e4724412f9bf2376c6fe881c8077144c7958003040e0854097803b0a261a84099901b0cde15640e88d5701e1094e5938b31163e0e5c1c682528ad73f3c6dc83bf1f8d159e2a38d5d0a16135201dc2070ace228410a856b025e000c2a3859707060bd42bf857b24a6142401d45978ad604bc073458f8b1e16642c98f6e8b1f3db42ca8fce8ad704bc2898567111a3cac0524567867204bc12e4513825e140e00184f38b02260226ac5c10f6640ca1efc54706eb07644c0412f840e000c19c812f1bfa355c1ba80df07be177412d855702221fc459b859311f50f7e450826b03ee155a1bac003040e151c097857b0a1215fc1d58d5706720854138826d0bba2d1c1ba855705850dd604192ed095a008c1ef412f840e000c2a3812f06ea096c2bf857b0756122e5e491d686eb085419c812f0bba228c3ef42739b1e079c6b7412f8672081c00185dd025e22842a3855701ca15fc2bd83ab082d04be450827302fe07dc09743398d42000a10ac0030f6e081c181825d06061c9c3db8547042a096c2bf857b0756475c21c841701be41dc0aa8556842b0c0c39387b710f609b40f981f70dbe199c8f482151476034c5ca412f8cd202e433340cd870606dc07840c99d8a04bc7e440bd8192033405e40db81b6384212ec1731e5604ca129ce231e0e3b0427e8fc8849f023467c424d9f7e38841f98fbc840f247c103423f895a27a210ec3891751081e2aa80030b5608067ff8980819303246ed40bd9ca202f47b641b98a9204ec17b86c921ea205425691a5074e40ca05dc0bb01b5032670880c91c49061e37f85b082ff24c447e861d1269050e66287e10c36347206dc1731dda3a7c27e8f6e807709343e883b5007628da06ac8fd1266186c49a40cd81aa02ec73240af8a9204ec2ad85c1080e3fea001d015000501c603880af1eda036c6dc40af819e03546cd40719c22036c6aa400380e2000c37f814302fd00a60dc80cc8007000c88b818702fe000c03881370c4e0bcc10089ab039646442e08261000a00240148941203a153c2318415120a02bc7e78fd10cb2161c3b24201800605fc31382f300e206d41c141d192f6074c446418780e205fc00192210df505fe0018071026e07440bf802103263cac0db85c102b2154435e8186832715540ac417f8006074488b81930b2e04cc45081cb05da05fc88b835482ff0874455413382fe04cc77641d18006445c0e888db1155074600180710a661bea0c9d02100e1050e56f86268007050c03880030042165c0ac813703a1050e03880030b2e144c342872682631eb471340cd9ee2161c7b740038a26000c0a18601032604cc0dc80cd016a08041ae82530261080628981430b2e01c409b88ab040e04440e8c4ef16f50336289814300e204dc0668deb078e2dea0c9ceed1e3e3dc46cd8f6f02fe161c2b341438006165c289872706ba050c05a81930266094c09881b98b1e16547ea4131826604c4100413382fe04ca0c9c4f323d1050e2cb851300e221ec0a1817103a6202c0c9858f09aa004e2ac8dea8007165c289807103a2000c1278f48800701c428985970006074411f8013016a04dc45381b9207a405c19c843f00b60de45bd811104a7094c2c78f4103c638a211fc1711e91004e0e88003016a165c2898eed1ee213cc6cd8e111e9205c479786710c6a004c1d885390a0618420e8c5970a2601c439381d1049e0c0a0e8c07102e240e2066c38f040e1c045bd8110800708fc300807103a206e40b885970a2604dc308903d0bb2) (ReplayFast.packedGroup 6 0x41d480184390a7208742e29033000e2c1a049c5d30bea1ad2009c503039603b40018547012615f4280858f00261f0405880bd071e22ea049c1cb0006024c00180310aee04dc0e580ed006a1f04845814f038a00ec05781d100e213ac49f41cb840a03b401880350006151c09b81cb21160ff40ef857d08c214042c0823f147a02c41c7423f912612b40db8fea83bf00c400180350a8e10440ec838f147a0f1c2e0873e839704dc07680350062000c2a3855903ea117c6968577071e019c51e41c783b62602076c00309e6071c01a80ed147a000c2a381cb0afa1404285858f1bd615640fa81df040e01dc1f183e709462c8a103cd011a36108469741df87d23db20e5c1c70006024c0018031006a03b451e8577039602a409b908b029e0744275800e83970f2c1c741c78006151c0e5857d0a02077c0c39235038d077e00181cb006a03b451e8581071e28bc0018547039615f401a80ed147a14242c0838f0a16137c2ac84590b8e0d3401e80b2839703b40018411039507462778ff88397000c01a820f147903b607685028213160400140ed8212071407680f100be02ca0e2c031000606ee2bb81370a8e40cc2758406837308748194109800613cc01880030a8e04242be84df0a02004c09b845900ee06e44494109826e00c400185470aee10e420887c1071e019e1e39032807724c447e861f126500d601d80350062000c2a3812d06fa019c13681f70dbe156416186cf0a0214ec2dc86e506e640cc3a98b0911bd019e0dd803504ae00c4096837d0076000c0e281cb03920fec0018035007600c40968257037604446fe81c503960df403387f10a2622e449885931755019e01a8031025a0df40dd80030076095c6fe81c503960724307909d03a20f6c03c8067079e042424841d186fa095c08881cb039231dc23c81d1175612cc2f281fd22e61d6c89341cb8a0241d44018539086a400c1d28a3507fd07160dd803504ae0444018812d1bfa0df4001860f213a00ec3f785c10b8a07140e0922f13d107160e485f5038a232c35a41c585021ff42d8901e837700d412b8dea810b2034784403b806a00c4096837d0646000c2a3825b03b24274042803b02220984113855d18ee11e40dd80df038a1edc29f8bab0bca1a5a0e2c003006200d401d812d04b60444042854703b21fc423c855d044e098484e832306fa06ec06f863b18ee170409782810f56079c3fe85931e7e3b843f290a883771a1c0748b0b160228a404d81cf0995021601a80e501c6000c018803b04b604441308547025a07641be8c770d0e02143db869715ce17945d5408580760394096837d0d0e151c12d81d918ee427407182610b82422c2248321050248bc3fe8085025e18ec1398287021a2572042cae312b60b04570403b84b622ca01bc5470a020c842be8413142100d60428037006a000c0dd8383038a1edc01d41c58bee00ee2c7803a8377156480d4085806e00d401880030a8e42742ac81bb022202140e281df07060bc42048369231a42848c78599217d071601a80370006024e2ac85dc806f00d401b8003038a1edc2c7803b006a024c0e287c1015e4a3c0ab41c5840a00c4001803501260dcc09b87c1015e02c489a80cd8b8618a2057c38f017a22e2049c037006a00c400180850f6e163c81c817315ca2cf41a78a2b161a0f24076809b1c5a2bda042c035019a081201dc173166d00de01880350006485c27987c1211600dc2c7825d120e00ec57491eb071d00de2a38501007615f201ac003006a02140498037038a151c4ac80af02e606ec2b840af8ab206ec0a8838f004204cc5734037812602140018035038a34b411f8031000600dc307812c806f000c042845f081e34b423180930f820e3c45c80a5004200dc1ed849081270214001854701260e0c057818783762602057c1b70b0225640574093810a000c696838309e606dc0c34085800600d40e28085012640e4042c08508720e0c80a8981036e039c8f5855902b102160018031006a07142a381cb211615f422c86e10a16142404280930062000c01a81c50396116484586e10a8e15f428585092072021684e807718a60ecc251834d01ce021408441cb800600c401a81c50822072c103823f82e6083c5734207800600c401a81c5039610443e0838f04ba2b9a0e5c4110aee072c102d0151301072e09b87c121160e3c1e38ff90b862c6a0e2c5470a0214e42be83dd082210fc05288b9202a0e3a0c3c7c1015f0e3c05288b8806b485c01a80032072024e0b985810ae101ae2a384d4807715dc2a3803a806b000c2a385010afa104401a921710260f7401d809307060bd40529072807704dc0ab8009206500d600185470a0215f421f8439064241d4179921e8063000c01d823f006200d403580f1036e13ca035c187007600d417b8031015e01ac7c741bb8ab20762057c187007600d419c823f038e465410380030a8e02bc208857909be004c0dcc05b211611642fc85c5164612f2057c23f01ce00c201ac207067200c411f81870076000c2a381cb0c9a17042ec84e116c500c611f81870076081c00185470d4215ec2848031006a0bcc05781ca806b08fc00186a1040e00c46ab85470af614242708187007605fc0388035015e06dc4c081b90a9502be0e285fd1d56008425691028063000c350823f0076061c01882f30396))) (q (q (ReplayFast.packedGroup 6 0x3ac25d8003027206f406080391e5626042a485d10bfa007c75041bd897604e428390330aa215244b08980831703ac0098003031611a4152418b870603ac0098003037a0c0c8f480a102a61454035c029012a4714150852100d639440c58e66837b0ba415241ad8272141c819853a81d7004c001850d035a16ac2d491c701d506b6001850d0a8e004c0d6857b037a07048e785df0ec6184a0e0c00304d607dc286816b001a151c8e787830272010c8198621114d06f628685470af642748e741ad8006004c2a381ad0a1a15f48e386e8835b1604845850d02d60014483417385d2241c00291d48267143482a91ce806324f42c38fd08033036c7e5401380260964088826104ca000c0d381a5035206740b88139003212ec45580311ffe0424224863f199a1c9a084c3ef0ade31dc63088fb0bca161c43689f501b7398c10c8f3a8063004c1328261003222ac12c81110006069c0d281a9033a05c437a856f18ee318447d85ad0bca161c01883b109a61bf431a8d4d1c92079c71a40318006004c37a87250026096413282610032044400181a7034a06a40ce8c6111f6161c3fb89ab083a00c410387f08033004c12c811104ca000c0d381a5035206742a3850d0afa152c63b88fb0bca006421c90030fe2105c4d58d9d012709cc6aa40198026096429140138026006400140138126000c00981a10401004e009809301d616cc6f581cc8127155400940179cce07fc79f4013802e004c25d80030272445c5bd8093019328f4057cfff0141024e0018017002604e425d8b7b1ffe02841c181ad00522f8a042c00d2069004e2c0800300262602038cc6519b1005e00180ef00ce01c431380a10a9207640018019000603bc03380710c4e02840fa855903ba1524393817102720214290809309be141c37c802900ee2d040358016812704e4819408582721524819816506b101c60018019070501ae0358f7104423da2035c20d04123f0a033c1390a8e143452f84f0806f07b40014031a03a26ac91940198356039a009c1a101cd000e00180130b5600c44c085470032076201ac425199d00c648f801280331554009c013006a006413880350026006401b803103aa229c2ab90eb0a7d00de0fb826a806300640188013006a09ac0fb806701be00dc2ab806b23d6171433e80f880d7004c3d780310006151c2bb84d4806f037c0718013006a09ac2ac80030a8e140419080370afa12b403580070b8a1cca035c38720d6000a033c019002600d413581f700d6019c00387af0aae14fc2e2881e80cf01ac033821d016a01c42e2907d21b501c600180310a8e0064009803504d606e42bb855903ee07cc0ee85e30aae159c2e2839704a603242358e251cca36e476180870f7d01ae00980030a8e140419092530af9019e00c8013006a09ac0fb800301ca019c2ab87af0032004c01a803104d6039400180670ab201ac2bb8459095a09f47f5406b8032004c01a826b03ee039400180670aae01aa033c5470a02291c1904019802600d40498019002600d40188003010a019c696908b0bc60774057858f046e036c79580710266223a057c5d30a8e1404190857d095a287c86840678006004c042801921164b7c03380af017a163c12e888e815f00c400980030a8e117c2bb825d09a9019e0018013010a422c96f85010a8e083c0334019802600d40498013000602148458019000600d40098085015e163c2f181dd02123cac0b980db06f22c4a084c01901e102be190907501e201b46e74019802600d400c809383aa097445340198026000c2a3808500321044070857d08b214042568feb0b8a47ac1cf40858a8e156480d81868033004c07381091e562602009c013006a00c400180930032021413781f70ab21e9405781bd038200ec2898fcf038a3e920e0c5d32236224c3e985c10d6632d4004873e815f02bc098c03b025f165c069877e815f072c0e44085802600646fe809304b2038c06f8111010a06c43f888fb025e164c1c3882f004e11cc4fa870d001d021600982590032037c04981c08033024c0098171006a00c400c826f03ba07cc0fb80af03a206f40ef8a3d007619b45d580850c761794298859309fa04c20efc5d32236224c75584a513d107460578013006a006413781f7012600c40e486590076072e33a8ad8815f004c01a801904de15640fb81f303ba024c018817108c602bc0de83d31126032451e866d038b17947f840af802600d400c826f012603b42ac87168033024c00980350006151c12c8111003202bc37f81bd03b21fc463b87c306ee164c5d58bc2825f164c1f185e11a0102be07480198026096404980350006151c072908b07de0ff40578a3d025e076412c8111016a05c45d581c1036218ec139801903ce3b8479d802f077e35ec5ec41c19bd60722057c0310006151c057857d0a12184c009825901ca024c01a8deb0cea0722057c01304b2000c21c85228127004c01a80030a02200c0578411038209bc2ac80930a7209f41b9928f161228b43d14093802607040018501100602bc20980930061070600980030a02200c0578dfd037e06d401a854704b2044483a8c7720ee0ddc1c38817206614e41c99120815f004c00185011006070401a80af04de15640e280350006151c32c821d00761d4c81941c588c614dc076c5b1007502be280854704b2) (ReplayFast.packedGroup 6 0x223406d88b880d7000c00b8045034e1e0c0de84bb007247048e2902d0dfe004c138826d03e601ac18191e9008617ec0c78bcf05ce007c03d406b85d20712022c003002e00e40098045010a471c8e0850d037a01ac2aa91db205a0dd2035c02906061f548f4815300d6025a042c0450026000c09c80850aa6155408880a1097644ac04881690286093c12240a1810a155400b800303420f7a042c045000604e404284bb01221c9c5bd80c88123005c0488002810b005c0018045002606bc0d081ab055a151c286857b213a00ec0c380bd0906118a022c003002e01148168f2b038d011600180170342011403ec555040101160018017035e004c0229117097606ac09c807d010a22ac05085490ba202f42fe84ad0175021600b8003035606bc0098045222e01f425d81a10272260405e8549010a17443f7407d80260e0c0bf4045807206bc0d58811034204e42a3850d055a40cc71e800900f9005e02280a50b6e004c00b855504d216ac2da8659111a22e480d8590814b005c07580448047406c23a4017808a008c00980030272005c2db877104c6196406a4017808a008c00980030272029405780d503a2029400980af02e201142aa81110b0a000c2d385a90a9611d445c819f1fea005c1f1851f242608ac5b588f4815f029402285550026033405788b8819b011400181390a1a16a410e80cd218101160118013000601142d8803b10f6427434540458046004c0768003008a06940ce81a904ae16c40848023002622e443d86111ffe2f3c2fd83d50d01042608880230026151c0ec8c7711f616c42f28932808b008c00980030272029445c887b008a12ec0508b7b1ffd011600180230026029401d858103da260200bc0171edd008e02280230aaa044400181390b8a15342a98013021216d42d582690b6e1dc480d865902e60df437a82e91012077c19841738e9e12ec31089ab0396221c442841b0d7e2222084c045004603ae00180a501d647040d640eb8aaa00140c98200808b000c01185330aaa044409c85c50a9a154c00980450b5606740d285b70976072c32c83971ffe1fc433d890a808b008c29980030272011410e85bb0a1a09d2022c0230a66155400181390b8a154c00985a903161444022819f040101161e8845a8047004c001804501d609c40118139037a151c286857d02d61704006873e81d701140098003027203ac32c817f222e151c28681b881d701140758013000604e4084826f034a15642a8897b048e0e1c2b94109808a004c0018139014a05fc88b85470a1a15f42e0873f1d761d62075c013000604e428389a7034614dc07589810a8e07d2033c1390a8e143440191350af50116009800303fe01140338659021209b40f9855902e60ba418e91cf11723574375417383fe004c001804500ce042413681f70cb2188444641098cb2163c45d888f012a03040a9901b02e60282033c003002607fc022813900ce09b42ac855112f6117c1c390330a1a4a8a033c003002607fc0228109095a019c1748f5c8213118c042855905d2406c2c58980808b141c8e091df0a7a00140068045213a171425681090d42153c5ad926e83ff004c00182f303fe485c12b819d0222019c32c863f1ffe23ec3f880930b263e72033c0851126407407783fd00ce2d6a042c9ab0272118c230854f083a14342bd903315b20d3c04241ff8272141c0d481a30a6e26042a481f5837202ee05d846283bf196447d87f10126202463081910782180c71a891108062b4c49341d5854e0aa20e8c4bb2255072e2e89060838b04e481985d10e3106b60098555111a406c04a418b897609d20b4d12b01a903ae00181af0352004c88b8023814a05fa00cc16d0da9004e001813901d612ec011912b002603ac01181690316097c80d811100061bd400c879f0daa010c0a08962803303ac25d80230a9a000c09c85d10b8a06b42a980130316097c80d81110b6e16d43f8801903830a9c2fc868880330c748e28d5d072e19ec6778bcb0b5a0fcc00c41ad8046153400980eb02d2062c12f81110b6a06b43cf86d503b2036a0d6c0230a9a154c00980eb02d2062c12f901b022216dc25d8003027217448199061073207643f88c7706ee15a4662418b8026062c80d82008317155401141698046099c001801302d221e41524169a13e008e0758013000606f40c580eb0976004c001802302d21c9c450826b115607cc0fb85590aa206b42fd8043032215bc07291c500620a8414f82a71a360ae440a8899049905a6011818b01d6004c001825b06fa04440b4830323d2406c2908141042905a608882e92036477c2c58c61101223ec2c386031a8d008e0c580eb0976004c00180230e4e228413588ab03e607dc2a88bcf021217ec0c7804380863b1a084c1390a0e40ca011c18b01d6004c001825b0222008c6cf830323d21bd406dc5fb179e06640c7856f21ca3184021ce3504323a42011c18b04b63ffc00180130316096c80d80eb0bc6044408485d718c2010c85d85fd11f612b42c381690072471c072808123ae1fc4496801100460fbc27d80da82d3188459b41098316096c08880eb0026000c0b491df238a169428791d70c4217f457384ad0211062e07580130006062c0dec86f0c21062e00980eb031622ac05081530a92000c39388a1037a01ac2e091ac837b062c00988a10e4e)) (q (ReplayFast.packedGroup 6 0x156484e80c505fe30ec53f836922ce170c8c682a9079229e44de87fb0ff231545d880fd16f6429c89a8c5c855309dc1248313055245ca189cac7155e1e743cd8a5708622dec11d8f5b226a117a154ce2d024a45e2124c93110e21d543a98917117204045bd90a7226a2482062c55505ce0da484982f5055203141be82c30ab2094c1248303130e09dc7cc887b040e47a404e867f200e395a062c2a921260bd42ac80c5049329b46188c1b23120372062c2f505e20b9c849825306d20aec1818277023203d40628d45159224cc59c824906760d6c7ac40c5860609dc8ba82ad0626081c71680bf018a365a189c17b155e460455f4303879229e46388c6f18aa0ae630c80dc82f7416c0bd42ad90f60896112887084a7329c129829e855303cc178812d06fa15440ed8906854f26f44cb8101188602746fd42a5a1d22b0a150c12504390a7e6548a8b01ba324a122c5ff04ee173c122862c852f0494546428d8892224213ac2750e9d09e60928a1884eb246c48781d102b909ce09288f084e32464486851d04bb0144885425399521864655424f8c3249d2126c0031fad07fe0b881fe848f000c7c842458d221a6c189410f82e2056c1228347021d091677786f3239e47347908f790432394a11fd0d50b8d08f65638a790356295a110c221117209245f1423792e225cc30c896e8467215430c88588447034450e4221846608d4498421d942a254406e89f8841f049450e420d90c6037446c4209885621da103cac923da2b2a077c70101dd08165788af9186a146c60a420185b23eea045c08b0c1907fe28e828c83eb05c4166815b0d163c0a0f6c11901e1077e28c82cd1f75074e3238b61197507468dd892e8333356c70f81991c61025e2ea90de80f7186403d4047812e011a00cc019060507360b8863283970ef432b41c7892a42920e2c46b040d070e05a86b0837b186421341bb830a070a0dcc87d23bd06be0c2866a835b0c5419241ab868e0e520d3c223188e102a0d1c33d068629e20d0c127155d02be19580ae833f04a4498419d824a23d20c9c12b13e1062e0958948815b1734056418788a620aa06bc0d7134505ce8a9862c80cf1264026806682d3424c424414393c6050c50c4153824a2b320a1c61f0c3a2872098ccbf0c3232f2050c84b014104262e5874c81db3d847c9825081d7424c04a40e1824e21ca06dc3370a5d035e0928a6281a3255c06e89fe819b049454f40c98bfe09e2060c0c112ea2422060c0d7018a03446a7403b807633a205eca31120102ee6488a94814302848588c488167011c48140af86860d045284047808e219a050d1c90141029624d823c814343fc53b4099824e2a3a04bc33719050116093804480fb01f450c4095812a21840958942812b049c0948842810b02540428952812b049c09488548123127c8d04085824e04ac439407d92a603744fd407b86561b0a033c06701721b4a033c4c10d75011e1a188e4808b04ac43b403f820a495201dcaa101ba332a01bcb93128d00c60938ad0805704ac4ab4029805204ac09489548053215c0938874802f005c025804f13e1005e487805110ad004e5b7883a80030004001c0030026005c01480df200d00a601b80290026005c6fe80031ab204e401585ab0b6e15543b8854d15da04440189047239a144404988fb18c21fc41e0803b1aba1eec31b824480772c7431b8bca806300ac00b8265000606942db8555006e00a46fe8111012631dc37787f0805700dc01480030026005c6ac803f027200c4756904704e209ac0de84e10a22038c2ac802b11423574320893d1a021b241cb867a806300dc0148013002e37f40018d59034a00ec01887271fde37b4022811111f631dc3f885930f85011612c81308063000c01d8165002e069401b8029002637f46ac803f027220442e080450bb2154401840458272151c0338ebb09ad00ee0018017034a00dc01480131bfa356401f911d02de143c30887270bfa00ec018c11104de038c47d8c7700621f0a01dc72704b215640bf8247025d00de0018017002600dc82385111d5a00fc80380e3082a02ca01bc0170006004c13090068053000c00b81f7033a406a00bc01700523cac102402b837a155439340298006005c0098ead037a00fc8e0802b0052260404a8fff0aaa2282014c003002e004c75681bd007e47040159051006e1e4c80d8555114222ac6c580291e3e3da410b8f70806f00ac00b80c10df62282015c0030026005c1c18831070100a60cb8098802f000c00980290056068403e81ab07061c9c8038139002e03847ff858115da2dea015c205123e01140148003002600fc01b87270076074c6f6802a808b00a40018013007e00dc3938045005718447f7802a808b000c00981390a8e14346f6857d223a13bc2ee814f008d00a60018029008a068403e40458052000c022819f00f901ae33d856a808b00a4299891f039900a60018029033e0812014c2050052000c88b85470a1a06ec2be40298006004c01f81a310220e0c3138039005201140358165079201ec1968b9e80f7339c4f08c0b068e0b047d0406b834617040b785d70bfa4064979404587060d5a01cc5471ba1005e0d089808027000c00b8039002601140d387830dfe47148e081bd00d615542db86f504d2044463087f100f60df417388090c06325203dc8df0222) (q (ReplayFast.packedGroup 6 0xb0c2438489079a1564041839706420b8c16640c5817200f401980d1018a0e0c26684cf21c2095c161848709120f3404185190562374a062c03d01720344062909d1596295c54585610bfe2b2c4a8849f14da0b6c33c40c581a225441508a79093e00cc90c80c5047a2b2a068d09301a242745658a57130e15644fb8aaf154a10c48b184b714510346150909314f200cc90c80c5159605ec52b40c582e23d240ef40b9807a02e4062803d10ed02e6019921910ea21c4439885f01720c8c1bf40c5807a00cc84e88750542218c0fa885e807b00cc90c803d018a40241c1837f044e03442ac835b168a325423c90a10ac204948c683f115b9034601e80c500660dfc1c185c50646089c80492190e9e15641ad8b4501a211e4498891711da214c2b087cb0c0a03f4397873112421c2c32d812301360c0c2d040d1818a00f48048934818b00cc90c80c501a207440cc8d45212609e20e8cbe5212604944cd41998066486401e80c501a206640e8855922e60e0c26790e921c2095c161845d072e08cc2a08017064907462b0823b212632a42ac87cb1a3a1cbc218870b0b4106666a49093041d03460628033007a486445e893b126e23c42b087cb0e5e1c2c4998383099e438411382570586107c0e885a2818b080401e8033243203bc06280d1033203742ac812513f5080601e8033243203bc06280d1033203741008559024a264a100c03d0066486407780c501a206641a580b90ab21a3a0ccc0dd006648641ae909325aa15641798bd12126037401989f70ab233bc41290aa81a3031406e803d033200f4092855901a1066684985591a3d031606e8033243203140cc85591231066601e8199006648641a580b90559066601e8559041103162ac88b48173133c20f84b7054101461ad82b8807b00cc90c909d0ab20e0c15082570d1603142679093201243a444090e11e9228ec04181f7007a066405c801300a2083447040c5a13a00cc1c182570d160a842ac812d243207dc1b480c5222e1704162803d0402027423c420180660e0c1508257213a1a2c1b48172818b4274345812d1e92080423c809d007a03141fd89b0840342741ae8249040222bc0ef88bc840342741004249849224da100c20111c223c467588d0840307d428c820111810b1658487010589068e0d188588387070c680842f1a350c0e20f842d215e1f72179d0dd1a350b9608284af075e047a166c04b1b620494315415d9432005c0ae405185420b2c58d8541006601447dd890f2376243215cc03306fd0aa678191c51b65014601982a116360b2c02884b8854300cc16183828533056c3a482bf1d7a0a247c4418d9e0636240c68e8884e73bfc7da81851b5d094e17187b5059a267a062c0c518620afc637424f8a5a20da031c0630c4509165f98a6d068a2e9a0b9c8ed02e6237211bc5351e561142119d0050105025e2568096844317542568710836f05d46bc41ab9dae3eec0c68dd28347211c420885510ae0d0425b417b859a05ea0c4c083062215046d8417b82b61c8c1a381ab16061cb20b9c8b919d62332062c2d9117d00f672f8e4302ea38ea019c03304b600f417992da807b00cc06282e51bc20d6c0198551018a0ecc23885c30ab203dc59f840905ca096c96f816d202a07e40db80e701e2026c01e84e1080e0a7c3ce87fb1c5a20d201ec00f210a00f418440c58066096c96d408ba34e32aa019c555018a08840bd82e905e6402401985c515162b2c4a88a2910e229e45368abf0346012c2e781730ded00ce0bd855920120ba411080c5057607742e28033231a022c09285ff1ea627e4505918f135a04042e7827705321a4434a86931412196c3968a031b9620fc306408b824a285a019c4c70e9e2354232891711da24d442988dd119a17fc07e84990b9e091431686910d2a1a4c504865b0dce1cb46e58033011505ee11080c503120ecc17284090ab243a40bd918d15962544103843d060505ee8b982a904a60c0c15c817a831308840628559046608dc87484cd099e129c1ec8189072e18ac12782b11ba6372432e8aa30c32318c558838d1581093e43b885b10ea21cc435874f049e21a211bc2330442031415d8a8b15962b2456389511452081c28c849f089e295a119c5590442031415d8233054243a426684cf0926129c1ec818904e60c4c9708697024a25cc921823722890c4e1cb82bb0626005c13c8325824a05764fe8a0f13e2146c0ae431386260494190c9fb141a27bc027851d02b90c4e28c8313024a0bea189c61922890bee62f8b1913e509ce19082fb04e6274a17dc2fb06250c8609289d085f7186417d4313824a275217dc0dd024a2722150c0c5044208cc2ac82a10573049444542338442031415d82fb21d2133426785590e9e124c25383d9083e06241cb82b90466221c6a987b084bb1d3c119c233126e005c13a4233846609c442a423383a20c4c1198619123a09744884313a28a082215cc8f311e223bc15c88e885f70884156c55905530ab44994249a1ba2462110d09d025a15641be855103b60aa417990090b820da4345822104922a2c53c8a6d04ee0c4a124c86310ca216c439832110bd0886154909d018a0bcc34583690b8240242a881db025a0df41918559049246348c78f1b04421d0c17d424984922372190c23508950bfe78d8125054d0aa6096837d0646) (ReplayFast.packedGroup 6 0x145c1d8858502b230cc00b81110762424c07a80f3223e37ac6109271044e06f20acc0170222424c4ce91b31ffe03cc79f8e0902b205ee0f88e9682df16148498c310096187c60480172535016e60c8c2518da29a2019c01723060442004c00900661c72004c16f0256049c004805b0f3a3edc39e416f801203d48748774806743a4004400d83362df2004cf570012003427384e103a215ea004c03300122bb407184ba806705bc004800d0066139c2ad85c523fe076c0fc81d106ae05ec1b141d1a3fe2b641a8920923f505be8ff816f103105ee81c82f70e4105be004805b0886413a006c05b0882003440c816d001100360048455104600243b6883920b20d741e38335098a016c00483c7176615743b68445070e138400687750f3a482407a803303a21fec0bd816f06b220b441381010c1a11941c684950e623c447ed86e702b60edc4f58dc083a317fc40341c387763712004c00923f5066e5a186a71c2d002600484e709d648240cd801702220a040ac81d90ffa07f43c5878704ee1e3a0d1c36f0005066e02d920909ce0e24270800d01560dcc1a8841d15b216a42bd419986e2000a0c4cf95050a3eb20bdc7fb0b9e20e20b9c173149e2eec19b8bb482e705cc19991ca82e72a4419a8a8082cf0ca41938a5c82cb03cc5c5800e828b172c84d4111828a04443e387c502ca26140b38b551486478444d817316b20b040bd8b9b16ba09dc88b83691ffe151c44a90330b8a3e2428683b30bd21e9a0bdc165130a2d540b98b59022210f45ae417382ca290c8f0889b02ce42740b98b9a82cf2e645aa817b16b2059452191e11136059c452811101ba2dfc5ae8985093e1f140b6909d172e2e6c42786990a322dcc3d38261007105ee0b28a4302222d7494e898482cb290c5aa8167114a1f143e3811101ea05940bd8b9901ba090c5bf907d16ba25fc60b8b9716b2260c84e8b730d322e6a0bdc167114a1f143e3817b20fa3ff20bdcb5916aa2d740c4836911360d440d6416782ce05ec44d416782ce2e444c24167948604440c48b9901ba2dfc5aa8b5d03322d6407a909d02ca2e6c1a1900b0b961cb4378926705b21e9c8b18b7302ce22520cccb5d1c5a027444a418996aa2d7408882f501e61b741b4815905162d620bdc129148505ce4c285c516ba0ba40b288950bfe04440b9906503362e5a0b9c343093203f439587310a4a196c17e846f02462dfc1c581250146229483b8b8882cf27dc2a98b9682cb05145c7415d990226ec54d413f827e1a9433b8d748267356c6f981911c61044e0b2930281df377c6ff818f1c1102fe08d87f0809730c42ce8a6c802f005c12d804a80a30b3c5f9403d846a2dc201cc64b051900ce1c3907700b5005e0199219007a005c8048ca3230e005c028909d01de171401e8ca3201200cc025825703ee17041da864904160a0c0558ff909ba08840ed855908c6046c4c78311022646b4288803908363abc15080bf112d044e00b85d700660ad424482a10226225c757821f04323b9208dc1c31216101449840bf817e08643b285871e9d014601e804b04ae07dc00b85c12012328c01985c504161c841da81670c923fe4110855908c60144019801704421cfc81e890505421a9409f827303063612089c5d5155903467af85e51edd03164e8861913a9020e41e84ce802f00cc90c803d0ab200cc06881132126133c26690e921c20a8420f849316360e5c08d80830a82031400b8133059a0b5c8b841338a8209d449b40c58106150417182cd01720974062411b810615040d1815d0642490c30c82fa822700f40688113111621ec0928206822700f4019838304ae15641bf82a101e603448f4887b01de081c1ad809d01ea07dc14185c709be13b42ed825105ca0ebc82384630386225a068c033213a04b42ac83690aa2044c085811b21d2133c87083830542220458d823f083e28ec04181f303ee04cc0689171002e0b5c6d68da5051235b2068c10b01060b8c16680d10e9e1464138411b8226042c8b9817b023642743458113021604b4191836900660a840b982ff14d9046e84e868b0226042c096832306d200cc150918d02e60bfc52b8ceb14f1044e2a8909d06d2156409680330226424c87484cf21c20e0c1508881163608fc51d8083072e07cc099815d0106094c0688af10a320c84422884119d6211a089c113135a046c0bdc1710541046e0898951213a0da4019868b0236274c4cd897119d6270208dd09d025a0c8c42982a70541044e84e83690ab200cc07983830542464412b8f490d1603d47ab85c709be13b42de8b7b20ae200c0818f4d075a118c248811b022609cc09f8da9040a1a92089c1c302e5034639a8188818b21cc30c8876817323cc477861911e1022e0458ca8809700cc1c1403d8066486401e80b920120e0c1bf822708f2012c84e8a8b159621c456387cb0ac21cbc3858559155e10c42d0404b806602e41c1900906fe11e40628257054200f4438895114f2012c165815b0551031605c803d00660e0c12b90390dba0da41bf80f30962042c150921906b61a2c88b85d3245e22dc81e904b10063d341d284910f12044c14c818c817300f40199219017203145648383099a133c87082570586121c24483cd0106005c3158dd2818b424c56440b9817200f40199219018a2b1c1c184cd099e424c87490e104ae))))) (q (q (q (ReplayFast.packedGroup 6 0x42ec509428b8502351c14592051a890a2e0cf8ac70006090a0cfc19f158d0a060878601158e0d5c66f8ca7062a0cdc0ac427384e62b1a13ac1dd1ffe3c7a07dc12901f624c2139c1dd19be043c653896917c60c9c1398d45037a351c0ee8c6719be049c509819f050209ac66f8ca717c6073c039810f04e609d46a282eb22c603d416a8d8d133a34040798f35077e0e74799428183ba319c66f8ca717c60c9c0e781dd12d23c841a88127021e09cc5098d4505aa3c741758b370f56406c745419f833e337a13ac2731a8a2f8c1e48ca7039e3d8c563427384e609d49028d4684eb2b1c1e48cdf065e329a139ccdf03ba25a456381271426041417781291262432459b826b0f56406c1688e9c84e31564088425d83ba406a12dc1b902dd076600b81d884af38540f48f24818b03144e94253a3b2052a004c0092129094600490aa81db0024076424980122dea123c0091449091600485d0847f0024860423d80121fa211dc00916c508ce00492ba8463002451c421f80121b22107c009225106560049134831b00248194187801242120c0c0091ff1059600484f0801f0024007415183be06520a0c52515fd04ce8048c4b210643a400b8c3c803300641788b348047002482b40198012001c00c84b102c9006600c80230d2d006601c81330046424c00c89831601006684981330046006484e8b008033424c011816d166e424c0118b1d2126008c2f1801902822cec34c8b0a8283008c8498a288267424c0998023145104ce01180f5002e04448498b2f0266000c18c8b0a8267305c58540339ad239e40c08e8e8047005c0c6802305ea05c480d816d19460542011c039028204cc0c6802302da005c088909300020c64019909d011500ce00b811100020c6404580170222000418c8171025a3d243458c3f06fa00ca0a0c0f3002e17ba099c18d02da05c4099814105ce00046df84ab030e3d742a084bf1e1d05060c6816d02e2005c80d8150826705040c68023002e0444107813283ff07fc647851b1959083e0b881b9802e406a099c13303be07c40dc41418046005c0888bef03be00e40a081b99bfa3a6a0d5c1831bb9063e0c781791bed066e0cd818f161d066e74081831d65063601180e51056037c03a816d002e0444872818d0a46480c20c81c50fe1063601180e500ea27d41ff415182e206340dc81ab02a2063c0c88db282a3428c75e402387060bd40b68171002e066c0b8801702a2008c1c18171002e0464357876b01cd008e0b8801700460442106cabf01ba34ea0a8c0f302a1082e4af82bf05a20b5c4da4209876214f2103c0af177a2a820dbc29d0f022c520c6c18d040e06040db42079b6605dc75e4201a31a0c648c341fd9bea07c473c41af802e06bc08841f59d3207c470541af835e077e0ef81e512f9077e76481e91be506be00b8111032b383474d81f11e85056e1df81ae827313340ca8082812f002404b903282431554088400b8aaa0c5c0884007800e1fb4005812110661e6c0ad80fb02521d4a090c007100a1fb40058139027a04843b9898b04ee091a090c00b000e0482005c00b000e205a0dec61b062a0b548628c9882b7000c09cc31510090486093879a815704ec09b92df08ea0442019c2bf0b91002e019800b000e005c088813906fa02ac09d8137027a1ff409d8137024104e600b8111027604dc23a4121850a0a2474781e91bc902ae00b8111027604dc09e80031d923e445828287256100ce0198805000f001c56b40338016005c08883190276001c09e899115ae000a005c0170222002c01987eb025a1fd408784e90276138c3e6857b039e0d044c64033802e044409d813708ea00cc3fa909d0fce1f3405580390ed2005c088813b027209841be87a902b60b2c71f40338016048430080ab0016043c00b811109d204ec09b813909c62c14130837d0f9a15ec3d480330ac23b640ba8f188243043c3f6861920121fca055c7410f0a1fb409290930ed1002e3f587cd02da1d0400b8111027604dc00581cf045a1e14055809d067e392c7228e3304c60df42c487a8821f29bc0908c0b037a26bc094810f119d06f60de812183be04844d741dfa12630ba090c1d1186e30bc8048c350b96127c09288cf21d2403c6258c2918263074232838d193a308c59f8205024107466178a6f03a2233c849871e83a3077c0e88c3483bf402461741d1985e403c62590e9193a22046098c1d1852308c2ae83b8837b049c605419b8a8201d4883928082df005c93881108073002484987ed007212c4087816585ea0592087c0390cfa043c08282ef06ae175c14182b2821f002484980f30fda00e433e8a6d09620d540b7811120fa28e479b90c915ea0aec6198bf30b9e2fec2ff8c09066e2e9c13f8231021e2de456a825f1e0a1a4c61783710e5a41920b7c009212630243f680390cfa2fcc5fd8c33062e05bc8948c2f174e18744b3416f97e6173c2ff8a6d15ea0af45d383c5212e2b520acc0031f8900e68498c31007230bc0b68a6d0486258c0ac9093182205b45a68c2101ea309c2a98c1b0772157485b4159a12600e4617816d186229b412187ed12c61dc41fc4039a12630c40b78c0902b2304400b858501ea30f4004898317e601d4257801702221fb401c826115ea3d745d38fff2366091473b815b06fa3b8a0b7c79514d905660b790931862) (ReplayFast.packedGroup 6 0x12142438539051e1074440928f04b20d6c88181c90556041c007417b82f648441c1417b899e43a41d985b704b505be2db813881a30034068816f03de07a412b85e51e39034600680d10e06078c5ab8f3e82df05bc70781e11bfd05be0b785e503c238520b7ce090bca38320accdff03ca3792077c1df1c1902b60bd8e08809f035c00b804f1b9a0972027c0d702de484402780ad06b6056407780070ee204e20acc0d7018740ec00b40ad81ae005c81d80c3015a0562061c04f03a102b607780d7002e030c3c6826301ae03bc00b80c30f1a09cc2d5804f015a07c411640c3848207ac74940ad81de013c06b8017015a09cc51385b70b5608b40f28f4501862de477140c3a38a47346c880c31c9508b67498ecf0432084c71b91cd1d05074613989a114c20d145f640ef81ae02360fc8016809f03bc84980ef22d2013c06b8017015a0744046919883a303bc02780ad04e6027406b8017045a02d48b684cf016216dc6ec40ef81ae005c0e882e724360e0c15381f915ea46cc2a980d7002e02b460d808d0b6a03ba0e8d1850159013e536900914da42245368a6521d2074451180ad009e29c428e8a6d22d2299c217910b14d507466e680d682db037460640d7815a002c604909301ad02b60b680ad0016420c604416d82da02b643088cd0016230c0e8909d11820404003823d0e9e154c4639009211245b446888c5015a23220e8c8d3119a45a48499089118e210c46280fd093a40248b6827311a226cc46440eb85de004a005c00b01d64992009c4b1048e14a4272823e80170b14161800b016a0b040e8801322d24024355822283a30b140e842a185de0a82162c2c1024e29cc0148a6c8017420c005800285870b045ff802917f509d61158317039e09d2160c2c101d60afc2a9804a858303ac0018121062e2fea075d08301d50afe003856c857b26b40938a6c84e71d245d38273115a0af40998ba4857b049c5254273974e292c8498a328483078413941458c360512052c619014906f621086ac82c70cac0de413988ea04e2034c06900ba003a09ec13d0b7e0592014c1630c36420c84990090051062e0c5886882c743a40b19093002645a484482bd06ca0e5c6578fe9024209042db8f7a857b04ac00941638252004e84181630026049c8b490090026420c43588750b964b044304013a106424c8b4900900250ae64d4892510ea028c45e42b5979a22f45ef808d240105e60bc8d82856740ec23a41cd97d6297406e87d8836f0b740e681b681030ec404042b18e9e23d41c688f6855b081c0b942a9885a32e2106c20d0521074601c89ac833f254c1548a1b03a20ac41e482ad13c2005c4e88999039e3d8c50c9009033d0ab615682a9143603ec042888121d224aa158c2a914360ab484e89e11fde03ec87485c716ee327404242ada01203ea154c2ad13c2254c30082a8855b180403e419f833e2742154c12901890a9e00b80f30c2d0a862588b8b00450a7684980fa822340dc08841dd83ba49c2004c00902210a666358110802f005c08842498492044214bc1dd23ad0a3e0ee908a851b0774291428b83ba2fba13cc1dd17f909be0ee915684db07742a5415583ba0552135c551022107de0fb8110829f053c08841f383e60442134c1dd04d1097e0ee826a84b3077413641f983ba3ffa0c0c1dd04dd054e12f8110827307e4088410984b20442070c1810221031603e80fb018a03848048acd153a186c56740e181c2339c84981271435038607088ff0c36402449b40e1a012312c80790e9193a133c20f80e10c3634846838d3f0d5a34d2070ccc7197633443568cd8818b03ec804807d018a23fc49c893711de326439686f101c203d43a78497028a043a070c8ff01c22152062c0fb00fa403c62580c519ca352c6838d21098a2b3465685ff024e286441580f5088634fc69a846509822c82062c2431896403c84980c512a62a9c54e8ab1159e0b847b340c5a1d22b0203ec0fb201204cc849807d126e054c50c407d81f604cc849807d11de0a5c4e8407d81f6402487484cf099a031420f8493212604e413c810900fa286c5068953086e4abc502872b0e5e0e8c29286d111c612d4236427981f6031409c813321d2133c2668493212624e442a874f10e611942e584c501f6037407e92af12321cb421b8bdd0dc5042608480fa827343848498133121a27bc084c1250515031607d90e121260a2c09c80c5024a27ba062c0fb02720a2c874909325ea03ec09c828b2126402413c81390516049409c80c5099e107c00b8111011a1f3a062c139099e424c8048a1b13f610dc50280c50212266209cc28b099e133424990e121d2424c80481331272215449b874f121a172c07e828d123223bc2ff834302721b5c04841398ca6417c091860d0136157409c428d88ca03f42e584c7083e10dc4918c5b0e261ae414685e515e50a3684885ec8517133c20f84cd092643848749093201204cc087887312a62b3c5668ac1154e13142e582db15e611fc546828b156210dc55c810914b10a2e04886d9051d067e00b8111033e043a140c0031e8509ce0f18e2081f703ec08780170222329c0cfc319000103ee56382811a8e067c07d8d4515b209cc1a8419f833e0dc466f40fb81f6337a0cfcac70006067c145827304863512139c2811a8e09cc0888cdf105e17040c08127207a)) (q (ReplayFast.packedGroup 6 0x7e403e84370af200c20b2c0c321d20ecc90e8050806300c40a84161849e06320adc5b71a21056626f853c828b05146e18fdb077e3f7a0a2c1451b820f047ee4145877a070a0a1c5c302c904d638d83e2806b00d466241318422056a087c55300310336027810e811f12c417b824e8063063c2c380ac80271614393808f0026424c0a140138b0a1c9c0478031026233a46648c4b019a004a098c0310b0a1c9c047861d0fb2312c09a4031811e00c4098413582562452018c61d006104c62c28727011e33a487490e119b604c406680d7193a11ec669408f8b0a178c393861f0c32023c3f0909313ca2a8494185850bc61c9c30f8619201e3274874813119aa06f466e408f8bc6187c2c287270c32424c6259284804b4174596401180220a640128ad680232b5c625900f2126001400880f7004a007c013900902a604241808541036e023c3158205028a1a5c09a824303a60dc47d141458a8218840ff831503a6270a09ac69712ca049c0e9408f821206dc1808e1d1f62023c79a905d03b5023e75c84f71b62042405a8089011e072c31e86391f6a198c81180e31bc639741018d93215a3ee206ac173040e0c9c05781cc803b007440440c781aa031a099ca6302da300a08bc4f7005e094a083c547030d035e08387a301ae219a083d09311f9035e80489010bc6035c22388f522d223fc481892911c902ce2a3818c808f011c8e880b281af035c05e40eb86c2000a06bc0131205035606a8f1302ee371206ac19102f1031e0638ecc81a704a451440c79d0606146b84033806631da041c019099a121c04190e90766312c8b480170c2607e4312819a810705ec00b9009003207e42238c4b133a133c21b903b0105022e0d8808a817f049c006c84301a6212405f831b018e216400688570e6e210411580d50ee209d442340d5833e06047bf400d81a621240638859017e1cdc421831b201215b400181f903020032069c0c710b202fc4208847039e034c42b9009222e09b414083191085034e05f80c710b2211c42081cf107642744228f631085031e4238013017e210c18c884103f24ad205fc0170242067c3d18017109220ec138884d18da402442b40b9a4be0512005c31b0015004e30080b9017e004c0bf800b11da0c5400140138c0202e405f817f01aa1d1c06380eb0172235c30080bf01aa031c25888c30e8e05fc107888311ca0d5413b8369002622c413f867e818f02e43d180bfa01202e430080c7018a00a405f8168818f02e430e8619120102fe05c80d7005202e443380fd1202172c84488f5098a0b6c8748af30e9d02e605c90090006041c00b40b9802e180405c887b21c2133c062841f0c3223c44878019086e24942af83a3117a073c1a0822f0572069a05cc17b002e000c47680b18632013a046c5ab0301022e0da85fc80a300642a78051189640240ec8383099a4384267837f086e0a0c0418d9f133a4c0c1ad4083835e005c05680b1010621fc15c87030bca31d2041c0b10066179415c81c903d202fa028c0170032153c04181d90272000401982830ffa0a14077909d000e043c0c3861100a20594854850d015a17940c1808b194608041308af48117005c2e3869701ea09841004051800e03bc26f85c100a230c412885e50a7202b2041c0190a9e005c04185c107ae03bc0458000810700642a78017000e05941eb80ef000240643fe8033050a043c10a8ca3044208044fa90770afe0a6c0c7403382b207a40f1401d83c23a4c0f881aa8033023400c82b3002d006600b903b002e02e45968019201243a482e4019802e02e4146818f05061ff414b8083000203bc00e801904c2031c05680d30a76206c0f185c5222e07f4142827301f2043c2b0801f15f605d401940c78b0e03ea00ec017000202e45968543051a0a0c3fe827d0106005c077818f06ba03ec2c3858d015a1fc42318b5b07ba35640fe84ff003a031c083c8ed0632233200ec1351bbe38146a88289070a007427b81770296197c332904309b61a7c0b0827b063d031e0f880cb1ad102e600b82670b5616dc26780b8817f07c471940b98fe2063c08b8c9b018e24843a988b90aca095449a4083802e06e404182670b5616dc0c784cf000207a423c8219022e0722041c1b906fa005c141828d0ffa07ac04184690c22041c61f80bf000246340f281e904c2056434582951bb9020e0dc801705061ff40f5837d03be020c00081e902b20a145fd4083a012424c099808301722a3c09289d283d7005c18381cf0002402487090e90266020c15a8bd28373005c0dc81e1901207a40d541b9802e077c0dc8279025a406414787fd031e180c185889c8373005c2d585b7031e133c10b8001060a2eda0d5c8091c0607946f4418f831e31820cdc1390706459c0dc40bf891e04e400b801907aa096457785af017d063e0fa81e9031d03be0ef80ef1d3607c4140418f83ca37c2045c08b06320852069c5f70c89018e01184b100c5031e06380d3039105660ac8e1a8307066c0c781f103d2078c0c18e78831f05640c781aa83a3007c00740838266020a083c1d1002d020e00b817b03c2020c87483b304b102b647d80ad03d2041a0f1ce8f1bfe07c47984083810607860bd80170272152459641d1851e22020e4cdd71baa07946ed410783ca37ba041c01702f6424c14b826f0bc61334870837f0106) (ReplayFast.packedGroup 6 0x16e03a80568073016c05092650072016c15e80a1802e302402dc01721d2133c84990e1099a015c24384a900b6301c4d18a63024a230c2218c051896005c0668c030266004c32a861080b7424c04a84cd0952438402b84cf21d2312c221805b014206f40668a6b18da30aa050c0cd183e1e54533405b80b6033204bc3e300ad024600b8ff0811f01e402b408ba266015a03dc0031f99015e047808b00ae01ec84980a113e5022e02b8aab00f7023c00b808b212602440c58091024e424c075809080af005c0488057016a18040479083018a1874804807b191e090c541407b802e023c02b8c4b2126024405a86012106031430e9009012e0db4170807b0021025e04790091552023c804909301a1015e047900900ae025c4874057811e02448498057022a239a02bc111011e424c0a480570122044c05c88c480af024404780e100ad045609589c682270244125808f0256025c0b190931349025e04b808e822343a404740eb82520032070c601012204ac04780290189034605089f0818f005c1a9836280af00a402b40a1824e024204bc091212640240c94091811e402400b909313ae2a4c09284cf11ea115c65d808b002e02446598a932126275c65e80130be1024600b8a932126275c625819c811f322c00b809101f62a940478d051972049c4f6812912161e5433e8d028123005c65c808f1a0a20840908bcb0ee209d2047caa5002e023c4858cb9012231446814091802e32e467d80171972023c485882118220cbc1508c4c811f005c65c8129154900d600b8034811705a40084083802e481203fc31505a23e8203ec497017101c609b813b00a100c60188271006207e4034d03b00a100c60cc801700d200c4393881700e201f42e285c101c214ac11083a700fd01f600b8031035d01c600b806900621c9c40b817f03361704070852b04420e9c08e4031802e00c4038807d198a333c041817b0dd9020e00b80fb1536005c4ef80fd102e151c0c386130646429c5e1407d802e205c0414071802e00c46708069216e005c1d28a9b198a205c2a385770286061c66b861306460d4439c89df012203f436b87a30ca630e49294031802e205c0348ad9222e02cc2a3828f0442025c151803080d3005c07d819900e2338465c8517198a0aa440b8069133a01f466b85c3010615742a38195028611646678bc30a1a28040ed8f150d963d3c38281fb0b3d020e00b8183049101f600b8cb90a2e126c66282a9102e119c260838d081a2bfc1cb8fe7199e1b6c292846320261b1c3858715016a0f0c1fa83a108fa0fb42f682bb00fa09240be901501a101f600b8fe70aba0a3c20885810b3e39cc5e18f4b046a3b72038c017033201a488b85c50aba331466b8cb9035626fc6674069802e01a40bf800703621c9c00185c101c2137403e811b08c6020c038816109120adc1b48987031101c600b87270b8201a43b382ed0bf2020c03e8463023606c400380e10baa05fc0018071011602840db4071802e1c9c2e2807d00d206c400385c101c20bb40418463023614b405080708107005c39380690362001c2e080e1002e13742e0800706aa406404182ed022501f60d8807d00d101c600b83971fbe3ddc7ed8595034601c203ec0170e4e171400385c101c2023c26e81db0222053c07c4069802e001c0d887271142045481c80690b82171407085d5030a0d5c07580c680d301a423184590a7a412c282807d02fb038c20e407da07206c414c4069a072005c39381b102fe228408a806902fa14f400385f70bea01f48cf80170fa2263c0cb820b1dfe05dc75b419781e608c203ec01700f905f60be81f7027e001c13582450b8a061610d90da82fb05f42c18f2b03ad01a600b8115114206c4393811b038a0614034823703da40e44754069802e001c0fb835701d6031c034908d0ffd061629e904b0a0a10520bec18502fa065c78a41859efa06147784115802e05fc00381b10e4e000c83f8283022a005c2e080e10baa0d9c2fe84890372082c1aa80a11f060a2481c8eb4822b005c39381c105f20c7425881150be5070600b87270bae07020dcc0171e5906de7ca82891d9506c600b800303620c6c0bf41b1802e06be0bf819b802e066c00141ab800e445c2ba85770319069e095819e8273446436d412d802e1e8a018c26b000e061c309801986a2005e00b903b002e00640fc803080a3014409c812d006209c462580030636066e18c8c80827309c42a98031030204e2096c19b034e499409641a7833604b401c82bc825b00c40968271181e298c5fa834306ae00720cdcc4b027209c4018804f030105fe0668c090c3a30ca028c15104e100c6018812d04e2154c028813906fa261c00e412d82fe04b42a9813906fa01420bfc17f027106461a886a9003905fe138817f02d209c40c8819902a1064613881510307000c6408319181105a60b4888082ff154c0c0827082f7137c53e417982f6424c006817901ae00a40224179a16e04842d5816480af424c0cf401b84263cbc33886350a8a00bc02b8053085210cc00d416d877a0fcc6bb8d4c82d3312c841828e82cb40ec0ee40eb81d60ab203fc0f9101e009c03f415983f20072087cfe106be3f4a061c487226d020e176816080fb0d5c15785bf25d20da2018d00902ca030c00b90e90106133c870905d0b8e043c01284df02b2))) (q (q (ReplayFast.packedGroup 6 0xbc001831700fd00be0908030805b12bc02b4025804a006c0a9816104ca09740ac401b803607f40b94025800e1dc2010cc411515006e06d816702e5005e1ff80170e3607dc0784017826e008411d8156802b024c81d8053002e006c71a80b7000a03a481d81f900a605940498017003638d405b8e91010e00b406281df02e200540df81a900663a0408682110f3218bc821864319ee3e5c05384f91d8e10043764015818a05940ef903b03f2014c0498017003638d405b80051d22005476080ad02620efc7408057034a112422990ef0066149c147810d0086265a00dc1f9018a059406780c500360fbc00090e92012009200dc16500a6024c00b903b10fe02dc00281e7002a3cec27b879102da1fc40168095018a006c79887e30c6201541d88091037e000422680b2803702dc0868a410f31005e0b28dfd00a60314049801520761e440ef818102e202d4071800d0fe206a400b81bf031e00cc086801b03ce03040178f3b0172045a00dce9100363a02017c14703ce030479d80b9005e0fcc3274053818a00540b280531bb601a46ac80a080d305940298ddb002a031403480a1801a038c0c04069812640ec6f38df902ee00bc0b28dfd1c0200540628791002e38a427f821302be19c431a81df030206fc05a8f8d1c35005e14780170a0241dc376405380d2024c00a8e232076379c062879102ca001406980c3014205c401684f700ae0efc71390f1037e37e470d810d00a618bc31890430cc23e5c0a58e29050e151c280813d1c31030e81d80151c46031404980c307620efc7138b2901660f5c02840c381860012069d0e70009033e0b881de818b00540b285b70b6a0032061c0570143114c0004095810e0224724409383f240ec0494069813616c200ac0a1002a01a407b8095073501a60618068802b00540c081648187028400a816524060e444fa40a18142009c1ce40c19dc2079c6fc40a181420ff488840a18992000200ac1650aa600541cb81f9164605448448002802b16dc2da801502b6000c1268e2b1fa636fc1e080cf00ae001406184a304ca02841f340bd87ca015a05ccf3b077a3cf2059c2970a790256807800081233cfc1df8f3a802b005402b8091000609346df83c11fa502468418094802b0ec40068585012202d40a9826521060554001824d1d9236fc00a8f0e812313240484095825e0012048c005000636fc06c8fd2802b13d400a81ba80ff32a430d8caa80d701ac4fc4071a07201c414c407d81ce0304002407184ba0772023c0b5008e03ea035c1a103a5011e0b480c4808b034c100400d87c601ac02b4005808a07ac002804503950016022807d062a000c03f8091044a011c0068071004609c400281f90c2e0142023c10b025a011603f8091008a05e402381e50e7601c43ab8c6d0e9501fe0229117000e02cc28585d320122b6409684b103da124203ec07d01224024476407d8e8a01142f188ed008f02f40834045808a23b4023804501ae03ac03f81c2808f011c03e809105da001c0228063025901f602288ed012a035c0e0800d01ea1d3c03e9264808f01144768095008e024406b81450e9e125c05c81a2828b01140a241c3808a237203fc1eb06d206b2023c0d7008a011c04a88dd10e223b419781a2808f01140e0800d05de233402280d7008e2234476816100fd0706022810b0259068e022926501ad025649a804581ae424c00681272126003406b80452126003406b90090122127c43280b901290656802805682eb0e9402b414581ea04b209cd0e100ad02fe2538056817b424c00680bf038603f40bc81c102720c8c0f78145045e09c405e8595039a073c0d19005032a26742e185bf202a0e5c0ff8fc91e960c1c7cd40bf827205e462b9093017d04e61919093001a05e404881ef0aba05d40e081c3028a03f40e681cf034640140ca843b00ae170c0e485170e9e10b409c8afe839f05e40e08b2b214e015c22381c882eb424c0bc80852126003404882e102f2187c093888121c2133c259855d083e3c5a048c8750122424c0068127039d041e30981070c2902367da81751e29005e00b808c8407005c8f740bb802e02ea0c8c0170321080600b8b10808f005c02340d7802e035a009c017002507fe00b82b083fb005c10341fb802e19f20b9c01702e5057600b815c815f005c057403b802e00ea05ec017017900de00b803683eb005c3cb41f1802e2f020f7c0170fad07b600b91fc83d7005c81741e9802e17c20f2c0170e8d078e00b881683c3005c13441df802e097a0c0c0170301076e00b8cc083b3005c54a41d7802e331a0e9c0171989073e00b8900839b005c47241cb802e23f20e4c01711ed070e00b88668383005c47f41b9802e334a0dbc01713b506c600b8c7c835f005c54b41a3802e23e20cec017199d066e00b8c7e832f005c4ee4193802e335a0c5c01719b5062600b89d8830f005c4f14185802e277a0c1c017190905fe00b8c7a82fb005c4e2417b802e32020b7c0171001058e00b8c0882c3005c1ab414f802e2efa0a4c0171785051600b88b08287005c5e3413b802e2a7a099c0171535047600b8a9c8237005c54c4115802e2a02089c01714a1044600b894681d7005c1aa40e1802e338206ac01719c5034600b8c44819b005c0358357028a03541b082ac8023005c00840a1891a1a2203ac16f0fe1) (ReplayFast.packedGroup 6 0xb4047803e81cb014c2ae80e4815b03fc849810681530cac0b88134806b02b401a4075815200d2027c04f0069011e03a80348057011c01540b9806a011c05c40a1808e0282018c0470061004e009803480ef011c03b40b7816e00d20bdc3eb006900f601e803482f324a401a402f808e00ba0bbc04704450076023801c8077011c01d4037808e00da0b9c29b00690296052803482e3011c0fa416f8c0a00d20b6c1c7006902d605a803482d32cac01a416798da00d20b2c59b0069057e16f803482b70c3c01a4159a14e00d20abcf17006902ce059803482ab496401a41538ec200d20a8c75d0069053e1bd803482974a6401a405980b200d20a3c047222105163e58034816302c401a413d849600d209bc561006904d60238ab48263011c4fc412f808e3472096c04703b504860238290823b011c0ec4117808e2aca08ac047155d043602389fc8213011c3b74107808e26e207fc04718a903ee02381d281ef011c41240f1884600d2077c42d006903a6218803481cf167c01a40e58b4200d2071c51b0069037e28b803481bb011c59240db808e062206cc04713fd035e023894a81a7158c01a40cf808e306a066c2390069032e30f8034818f011c5e840c5808e053a055c3150021017e0558071000a017c0e84029805201c2061c0bf0265030606481af01ba06e205fc0470006074c06e80e08177049409940ad8b0a02b2054c5850151013e2c2804e80eb161403a40b98b0a46f205bc58516ed02d62c281f0816716147a440b18b0a15fa056d19f041102a628086ec814f0eb403f84168133001c10f4093808e1f22004c0090aee014a02fc05f0009021e023827c80eb402481e87bc80df019c032800e80d3009c07c404f8a020822014c0690009009605f84d0804305d4035806c802300948048029009e0264014804f0216008403780110052013c095808680df013c0148127004a00a430f804f008e2a1409590e900a20c3c54440298052060c0378075022a0374023817e80eb01d40cd8003022a177c02780470c2205fc2ae84cd099e02fc1dc81b1024a024203ad0e9000501be014816f0032041a014c0250052060c04980110026045403a811501ba01bc0bf4093809e045409280868053013c0538003002600440148092810f021c26740a7809e0094053812b009e026403780510052004402782e10b96049c8408a850de249641148a89150e024468840a7809e024e0938a9080eb0494027c04f21260092027c035004a05f4804804713a6251463689c8806b00d400840438086313a012ca8b004a04a40bd4025804a013c03a402582f6008440280750962009461f82ef226201740114075808e01d2012c093004a01c2049ca8b05262c2c001801117f62edc00c885115b232aa027c17b0006024c61f800b010a029c02789cf05ee00641b140a7801602140498a8b02f60afc62082f7018d024e0bd802105da12c40219130809f049c163801115164024547806f150a013c68884d11512496405f404fa0122a3c2e6849f01fe02440278a8709860b242ae8881152101be0498d1109a20ffc05f802700dd02861cf806c813f05d420b400581e2001204ac0e9000901ae035800480d301a4002405b80b60012049c44d000902462218004811b038c002408788ae0012042c1090009017e02f800480ff02a4002405d80ba001203cc0df00090096012800480ef000c106406385ee018a03ac003053d0026005800880e7002c135406f87620e7202bc3e700ad01b61f0805680d710fc02b406980ee015a032c06500ad019e037805680c3128c02b40558752015a025c4ad00ad00be017804a803b00bc10e4011803a002c002801101f5007614e80b50039014e005824880a3015c8078004809f015c2298004808f002c138404380e6001201ac00b024100ae0948125006d005e003800e802b0234769400ba076077400581f920761fc400b802b01ca005401a8043004205ea021c319062e058a01ac00b03f240ec015805100ea09e4079901903be064492b82eb046500ae0fc903b001601d40c0401d800a067c04281250239005e0fc800b207601d40c0816902c2006c00e400b802e00ac00591690301002e015800b00ae005c00284330aa603ea015c00b00ae005c002842f0056080c0948aae8057002c02b8017000a10bc2199093000a00ac0d381d6802f005c012826f0016015c20f828d03be00d484689cb001e03cc023842d00d500d6137829700ae107c0e2904f0a7205a411d87250199002e027841f00161c6c021400b806a002a027c00b002f107c00b803583f20142005c00b000a107c01a804f051604d2027c00b000a403c00181f901dd00d6012806d00c209bc007400b816a060484481e100160c34096400b816a07840c09089006a04b403c800b0029010e0f081b3036a0f8a019c65320be1824303855d09022e74091402b800a424c2678043006600a4015803302520012019c033211213342508057000a424c8b6804f00a604940db4053800a027c5b686cd0d8a04940cb838d09821b4c06583f6809f015c00281110236019c0d74033899e010c804909322d200ca021c5a9110100ce05d80290fb100c65928aff165d000e01881210062013c0018319033205ea017c003006200bc0588031006600bc402877102c900ce0178003006200cc058817a8067)) (q (ReplayFast.packedGroup 6 0x244a78065032a2542009c005000e002c4aa85cb00961cb43788951000a001c00589550006065406f849b0bcd002e8048005000e2542001c007000a003c001900912a9001e0029093002229b400f8000800b004c00b801d000a06ac04380f500ee001c01b8011005e007c03d4007800a0034026806a800b007403480050fb62f945eb84b101ea445c5ed855d00e601d4285806700de00ca002c01d00d2004402680f5000e008c0798103000a02e4016803f00aa48dc00c836918de01b401740058016040c02e8005012a021404d8041014a48e400a8003167234c407180d300ad007696a801d02e602c400181611fc90076008801d01ea2f6c96a8161009a0034043806b006e00c4139401d801a021c07a92d5003a34f40088161009a01ac01b8c330063007c7de401d802204dc00680f5083e000c026814500d61cac39785250e16001c079803d00c208c4018804300ed005e009801d132e005c01d8a030356285c0b085c5141601340058137001a021c20f8015000601ac023803712da02147ba403b8026265c00a80030075011e071803d0e0a1c3c82f86c10c1611f40384013a12601a400990090ef2014c2ae8079009a133c8748091141e019c503401380f240240349093002605dc4cd804d21260044023805b140d01e60268050808f0324023401b85a6006a038c16d008d01b60d6801a80d3011c0b3801a80cf26fc023406582b6011a031c155008d018657f804680bf054402340598296006a02bc059008d013e39480468097326400d4037871a011a01ac2e1003500a609e801a804f03c4023402581de011a010c12b0035007e18a801a802f0ccc00d4015819a006a007c0cb0035003600a800f001a009401b4015801e05d4016801500da019c0328016802b03d40a3400f802a003c849805714d90056023800d001e03a400d9093000602ac7e9400f801a015c01b801b0256011c00d904f12aa032c0ad8d11129d0036043800f001a002c042801500f2008404b808b00961eda00ac00d013d003e014800d80be00d40068061009d0036030801b006a015c05390ad001607dc00a877b0022003c00f802714460c540064015808e03bc071813f002a046400f8080806b106402b807900fe10541d5803480c3002c0424035808e006c077800b03ee07cc042816b006a04fc51086b700220c545114035891a121401a4057808e0134267800300c203bc02b80630116002c3508085035602ca030c01b00c601347e98e2f00c23fa400581f703e63b547a884f7011202ac0a6406180ae024c026809500fe02640a34057808e006c02b80ef00c6013426780031fda043c0b380e3001602140b081ab0d2d015e0ba807100ae025c016806100d101c6031804d00f2027a031c05f009b04a400d4049824e006a01bc01b025204ac4a8401b806e402401b801b01aa01240fd81848093011c0a4815d0266006c06a803701fa05640d5819c8077011c0518152804301ac010809f00f200a201bc047006e01c406f80ef00c60134024801b018600ec14184cf1a56220426690e9012210442ae860f0912006404680e7044e01f400f880f01d902360238707028204940cb4071809206540614063809a424c05f4037809a02fc031804d212600dc092805b0091018e02680490006424c0c3812500b5013606190e9009204ec0ca805b00e20134031811a80e3424c0884063808e037c077910a80b7024426740498186006c01d888121d202dc2e3403b802600ea022c1bd008d00fe08280f3005a016c08f803f000e03d4007807100aa0754050808d24f1006e00d8045030a0114300802b0036023a022c0f5015a02d4849809d0186011c84981e301d23ff4024806300de0114071910a813b424c05686010056004406890bd067a04cc39881010cb6048c04e8148816b424c0c940ad816a424c07a8193016a424c06180b5212603d400380f3001e01740998011028e02b205ac6010056006c0c2808fa01200da019c087017900ae04780028037011c0858601003602d400980bb002203042ff8465098205ec062813b03720d0c0ca8aff0dae00cc0158090818b011c30080b50026006c05d80c10982119400885ff02f607a42e581af029e0652060c047031607a408d40bb808e180405a8013003603840c985cb2582058a05ad0090036064c0858011026603e4034801f017602b6023800302de067405686d715fe05c2056c00320be05140a4401b803602b480480ba815b43a4061401b808e1804003821f0022058400d85c5002602b406180510122030408981e9028502b63008013014e02d40588fe4808f011c07d8047015a047484980510022036c07e84cf012204b40b480c4815b011c0838047212603ea052c02d0141011e0238115014a402408b40a5808e045484980d701960b8409580510022037c05280a9899e220420f855d02ad029609a80a9010717fc0524047824e011c041812f008e002c0988003025203d40908011019e0ca418a8c1705aa057c05680dd018e0bac04280cd1ebd020e0938047026203dc09480cf0022008c02e8ffd06d2020c07f80eb0359011e849804720120432023d0930212011c06c812900a205e400840478196014c2ae812900a2133c06f8047083e3f5c1b5815682e3012c010410781b6049408e408b80d6022a039c0730319023e8048012807f) (q (ReplayFast.packedGroup 3 0xac0008003000e00340108090800f00040048005000e003c80487a100a6157455d80670549002609c8000800b000c02480030002001402880250022002401a80df00c602a40058ac51a2229cc048801f157a016452e400b815e020a004c001000a402402884cf21d2024456180451575001e0248002800b008400140018022000400f803880070044002800700162554004894d0006255c02f813912a1000e0028007129a009c005895500061d7c029855d12a2004c38287090d961bc4027847708fa006c2f54013800e00143af80530aba002c4aa800301ca0594014805080130014003800b12aa000c3af801312ae) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32564 : (runProg 6 (evenMask 217) (s32564,get4 s32564 0) p32564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h48 h70 h78 h79 h87 h90 h94 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s32564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4514 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1152,Z5036,Z1152,Z1152⟩,⟨Z1996,(R Z5608 u90 90),Z1996,Z1996⟩,⟨Z3211,(R (R Z6962 u70 70) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z191,(R Z4788 u93 93),Z191,Z191⟩,⟨(R (R Z1304 u73 73) u90 90),(R (R Z5258 u79 79) u93 93),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨(R u43 Z2224 43),(R (R Z5712 u48 48) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3545,(R Z7402 u94 94),Z3545,Z3545⟩⟩,⟨⟨(R u43 Z531 43),Z4865,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1465 u90 90),(R Z5358 u48 48),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u113 Z2602 113),(R Z5807 u48 48),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3823,Z7526,Z3823,Z3823⟩⟩,⟨⟨Z997,Z4959,Z997,Z997⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),Z5484,(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R Z2838 u87 87),(R Z6797 u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨(R Z4196 u79 79),(R Z7688 u94 94),(R Z4196 u79 79),(R Z4196 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4602 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1168,(R (R Z5194 u79 79) u87 87),Z1168,Z1168⟩,⟨Z2050,(R (R Z5633 u48 48) u90 90),Z2050,Z2050⟩,⟨(R (R Z3287 u48 48) u62 62),(R (R Z7001 u70 70) u94 94),(R (R Z3287 u48 48) u62 62),(R (R Z3287 u48 48) u62 62)⟩⟩,⟨⟨Z310,Z4806,Z310,Z310⟩,⟨Z1391,(R Z5276 u79 79),Z1391,Z1391⟩,⟨(R u107 Z2269 107),(R Z5739 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3608,Z7426,Z3608,Z3608⟩⟩,⟨⟨(R u16 Z729 16),(R Z4884 u48 48),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5387,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨Z2650,Z5832,Z2650,Z2650⟩,⟨Z3866,Z7570,Z3866,Z3866⟩⟩,⟨⟨Z1018,(R (R Z4980 u90 90) u93 93),Z1018,Z1018⟩,⟨Z1784,Z5507,Z1784,Z1784⟩,⟨(R Z2864 u54 54),Z6824,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨(R Z4242 u79 79),(R Z7733 u94 94),(R Z4242 u79 79),(R Z4242 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4737 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1215,(R Z5216 u79 79),Z1215,Z1215⟩,⟨Z2083,(R Z5660 u93 93),Z2083,Z2083⟩,⟨Z3380,(R Z7086 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z359,(R Z4826 u90 90),Z359,Z359⟩,⟨Z1416,(R Z5299 u79 79),Z1416,Z1416⟩,⟨(R u45 Z2334 45),Z5761,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3658,(R Z7454 u94 94),Z3658,Z3658⟩⟩,⟨⟨Z894,(R (R Z4923 u79 79) u87 87),Z894,Z894⟩,⟨Z1587,(R (R Z5420 u87 87) u93 93),Z1587,Z1587⟩,⟨(R Z2680 u114 114),Z5859,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨(R Z3998 u90 90),(R Z7602 u94 94),(R Z3998 u90 90),(R Z3998 u90 90)⟩⟩,⟨⟨Z1034,Z4999,Z1034,Z1034⟩,⟨Z1856,(R Z5544 u87 87),Z1856,Z1856⟩,⟨(R u126 (R u122 Z2973 122) 126),Z6856,(R u126 (R u122 Z2973 122) 126),(R u126 (R u122 Z2973 122) 126)⟩,⟨Z4334,(R Z7771 u94 94),Z4334,Z4334⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4771 u79 79) u90 90),Z174,Z174⟩,⟨Z1244,(R (R (R Z5236 u79 79) u90 90) u93 93),Z1244,Z1244⟩,⟨Z2100,Z5690,Z2100,Z2100⟩,⟨Z3489,(R Z7137 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z386,Z4846,Z386,Z386⟩,⟨Z1432,(R (R Z5327 u87 87) u90 90),Z1432,Z1432⟩,⟨(R u113 Z2513 113),(R Z5780 u48 48),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3718,(R Z7492 u94 94),Z3718,Z3718⟩⟩,⟨⟨Z960,(R Z4941 u93 93),Z960,Z960⟩,⟨Z1629,Z5464,Z1629,Z1629⟩,⟨Z2796,(R Z6739 u94 94),Z2796,Z2796⟩,⟨(R Z4056 u79 79),Z7644,(R Z4056 u79 79),(R Z4056 u79 79)⟩⟩,⟨⟨Z1097,Z5017,Z1097,Z1097⟩,⟨Z1885,(R Z5576 u87 87),Z1885,Z1885⟩,⟨(R u107 Z3045 107),(R Z6934 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩,⟨(R Z4408 u87 87),(R Z7807 u128 128),(R Z4408 u87 87),(R Z4408 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4538 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1156,Z5041,Z1156,Z1156⟩,⟨Z2020,(R (R Z5612 u48 48) u90 90),Z2020,Z2020⟩,⟨Z3235,(R Z6966 u70 70),Z3235,Z3235⟩⟩,⟨⟨(R u1 Z200 1),Z4792,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1312,(R (R Z5262 u79 79) u93 93),Z1312,Z1312⟩,⟨(R u107 Z2230 107),(R Z5719 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3553,(R Z7410 u128 128),Z3553,Z3553⟩⟩,⟨⟨(R (R Z559 u73 73) u79 79),Z4870,(R (R Z559 u73 73) u79 79),(R (R Z559 u73 73) u79 79)⟩,⟨Z1473,(R Z5365 u93 93),Z1473,Z1473⟩,⟨(R u113 Z2612 113),Z5813,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3828,(R Z7533 u94 94),Z3828,Z3828⟩⟩,⟨⟨Z1001,Z4963,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5489 u48 48),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2846,(R Z6805 u128 128),Z2846,Z2846⟩,⟨(R Z4206 u79 79),(R Z7696 u128 128),(R Z4206 u79 79),(R Z4206 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4656 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1202,(R (R Z5203 u48 48) u79 79),Z1202,Z1202⟩,⟨Z2056,(R Z5639 u90 90),Z2056,Z2056⟩,⟨Z3335,(R (R Z7006 u70 70) u94 94),Z3335,Z3335⟩⟩,⟨⟨Z333,Z4810,Z333,Z333⟩,⟨Z1395,(R Z5282 u79 79),Z1395,Z1395⟩,⟨(R u107 Z2274 107),(R (R Z5744 u48 48) u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3616,(R Z7435 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u16 Z785 16),(R Z4889 u48 48),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1575,Z5394,Z1575,Z1575⟩,⟨Z2659,Z5839,Z2659,Z2659⟩,⟨Z3881,Z7578,Z3881,Z3881⟩⟩,⟨⟨Z1022,(R Z4984 u90 90),Z1022,Z1022⟩,⟨(R u107 Z1819 107),(R (R Z5520 u87 87) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u118 Z2869 118),Z6833,(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨(R Z4262 u90 90),(R Z7738 u94 94),(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨Z141,Z4741,Z141,Z141⟩,⟨Z1220,(R Z5221 u79 79),Z1220,Z1220⟩,⟨Z2088,Z5671,Z2088,Z2088⟩,⟨Z3432,(R Z7098 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z363,(R Z4831 u90 90),Z363,Z363⟩,⟨Z1420,(R (R Z5304 u48 48) u79 79),Z1420,Z1420⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),Z5765,(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,⟨Z3677,(R (R Z7460 u94 94) u128 128),Z3677,Z3677⟩⟩,⟨⟨Z906,(R Z4928 u79 79),Z906,Z906⟩,⟨Z1591,(R Z5425 u87 87),Z1591,Z1591⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z5867 u48 48),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z4012,(R Z7611 u128 128),Z4012,Z4012⟩⟩,⟨⟨Z1039,(R Z5004 u93 93),Z1039,Z1039⟩,⟨Z1863,(R Z5550 u87 87),Z1863,Z1863⟩,⟨Z2999,Z6864,Z2999,Z2999⟩,⟨Z4354,(R Z7777 u94 94),Z4354,Z4354⟩⟩⟩,⟨⟨⟨Z178,(R Z4775 u79 79),Z178,Z178⟩,⟨(R Z1248 u87 87),(R (R Z5240 u79 79) u90 90),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R Z2176 u58 58),Z5695,(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3496,(R Z7142 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4851 u93 93),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1446,(R Z5336 u87 87),Z1446,Z1446⟩,⟨(R u113 Z2517 113),Z5787,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3724,Z7501,Z3724,Z3724⟩⟩,⟨⟨(R Z984 u87 87),Z4945,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1636,(R Z5468 u48 48),Z1636,Z1636⟩,⟨Z2810,Z6780,Z2810,Z2810⟩,⟨(R Z4070 u90 90),(R Z7652 u94 94),(R Z4070 u90 90),(R Z4070 u90 90)⟩⟩,⟨⟨Z1103,Z5022,Z1103,Z1103⟩,⟨Z1889,(R Z5583 u87 87),Z1889,Z1889⟩,⟨(R Z3074 u58 58),(R Z6938 u70 70),(R Z3074 u58 58),(R Z3074 u58 58)⟩,⟨(R Z4424 u90 90),(R Z7822 u128 128),(R Z4424 u90 90),(R Z4424 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4560,Z35,Z35⟩,⟨Z1160,Z5046,Z1160,Z1160⟩,⟨Z2032,(R (R Z5620 u48 48) u90 90),Z2032,Z2032⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z6973 u70 70) u94 94),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z269 u14 14),Z4796,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1333 u10 10) u58 58),(R (R Z5267 u79 79) u93 93),(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z5724 u93 93),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3574,(R Z7414 u94 94),Z3574,Z3574⟩⟩,⟨⟨(R Z589 u10 10),Z4875,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R Z1490 u13 13),(R Z5377 u48 48),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u113 Z2617 113),Z5819,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3854,Z7539,Z3854,Z3854⟩⟩,⟨⟨Z1005,(R Z4970 u87 87),Z1005,Z1005⟩,⟨Z1768,Z5495,Z1768,Z1768⟩,⟨Z2850,Z6810,Z2850,Z2850⟩,⟨(R Z4216 u79 79),(R (R Z7704 u94 94) u128 128),(R Z4216 u79 79),(R Z4216 u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4696 u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1206,(R (R Z5208 u79 79) u87 87),Z1206,Z1206⟩,⟨Z2065,(R (R Z5644 u48 48) u90 90),Z2065,Z2065⟩,⟨Z3352,(R (R Z7030 u70 70) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R Z4816 u87 87),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨Z1408,(R Z5288 u79 79),Z1408,Z1408⟩,⟨(R u107 Z2278 107),(R Z5751 u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3633,(R Z7443 u128 128),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4894 u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1579,Z5404,Z1579,Z1579⟩,⟨Z2671,(R Z5844 u48 48),Z2671,Z2671⟩,⟨Z3885,(R Z7588 u94 94),Z3885,Z3885⟩⟩,⟨⟨Z1026,(R Z4988 u90 90),Z1026,Z1026⟩,⟨Z1837,(R (R Z5527 u48 48) u87 87),Z1837,Z1837⟩,⟨Z2876,Z6843,Z2876,Z2876⟩,⟨(R Z4296 u48 48),Z7749,(R Z4296 u48 48),(R Z4296 u48 48)⟩⟩⟩,⟨⟨⟨Z161,Z4745,Z161,Z161⟩,⟨Z1224,(R (R Z5225 u79 79) u87 87),Z1224,Z1224⟩,⟨Z2092,Z5677,Z2092,Z2092⟩,⟨Z3439,(R Z7109 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u16 Z367 16),(R Z4835 u90 90),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1424,(R Z5311 u79 79),Z1424,Z1424⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),Z5770,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨Z3684,(R Z7467 u128 128),Z3684,Z3684⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4932 u48 48) u79 79),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R Z5430 u87 87),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u126 (R u118 Z2769 118) 126),(R Z6718 u70 70),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩,⟨Z4028,(R Z7622 u128 128),Z4028,Z4028⟩⟩,⟨⟨Z1057,(R Z5008 u93 93),Z1057,Z1057⟩,⟨Z1875,(R (R Z5561 u48 48) u87 87),Z1875,Z1875⟩,⟨(R u107 Z3028 107),(R Z6873 u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩,⟨(R Z4374 u87 87),(R Z7784 u94 94),(R Z4374 u87 87),(R Z4374 u87 87)⟩⟩⟩,⟨⟨⟨Z183,(R (R Z4779 u48 48) u79 79),Z183,Z183⟩,⟨(R Z1252 u87 87),(R (R Z5244 u79 79) u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u122 (R u74 Z2197 74) 122),(R Z5701 u48 48),(R u122 (R u74 Z2197 74) 122),(R u122 (R u74 Z2197 74) 122)⟩,⟨Z3505,Z7152,Z3505,Z3505⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4856 u93 93),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1456,(R Z5343 u90 90),Z1456,Z1456⟩,⟨(R (R u113 Z2521 113) u114 114),Z5792,(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,⟨Z3756,Z7506,Z3756,Z3756⟩⟩,⟨⟨Z989,Z4949,Z989,Z989⟩,⟨(R u16 Z1641 16),Z5475,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2819,Z6785,Z2819,Z2819⟩,⟨Z4096,(R Z7657 u94 94),Z4096,Z4096⟩⟩,⟨⟨Z1112,Z5026,Z1112,Z1112⟩,⟨Z1944,(R Z5592 u90 90),Z1944,Z1944⟩,⟨(R Z3078 u58 58),(R Z6943 u70 70),(R Z3078 u58 58),(R Z3078 u58 58)⟩,(R Z4454 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4572 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1164,Z5051,Z1164,Z1164⟩,⟨(R (R Z2046 u101 101) u111 111),(R Z5625 u90 90),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨Z3269,(R (R Z6983 u70 70) u94 94),Z3269,Z3269⟩⟩,⟨⟨(R Z273 u14 14),Z4801,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1383,(R Z5271 u79 79),Z1383,Z1383⟩,⟨(R u43 Z2246 43),(R Z5732 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3589,Z7420,Z3589,Z3589⟩⟩,⟨⟨(R u74 Z605 74),Z4879,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1524,Z5383,Z1524,Z1524⟩,⟨Z2646,Z5827,Z2646,Z2646⟩,⟨Z3861,(R Z7565 u128 128),Z3861,Z3861⟩⟩,⟨⟨Z1009,(R Z4975 u87 87),Z1009,Z1009⟩,⟨Z1779,(R Z5500 u48 48),Z1779,Z1779⟩,⟨Z2860,Z6819,Z2860,Z2860⟩,⟨(R Z4232 u79 79),(R Z7711 u128 128),(R Z4232 u79 79),(R Z4232 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4708 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1210,(R Z5212 u79 79),Z1210,Z1210⟩,⟨Z2079,(R Z5651 u90 90),Z2079,Z2079⟩,⟨Z3372,Z7076,Z3372,Z3372⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4821 u48 48) u87 87),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1412,(R Z5294 u79 79),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R Z5756 u48 48),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3652,Z7448,Z3652,Z3652⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4900,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1583,(R Z5409 u48 48),Z1583,Z1583⟩,⟨(R Z2675 u114 114),(R Z5853 u48 48),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3976,(R Z7597 u94 94),Z3976,Z3976⟩⟩,⟨⟨Z1030,Z4994,Z1030,Z1030⟩,⟨Z1847,(R (R Z5539 u87 87) u93 93),Z1847,Z1847⟩,⟨Z2885,(R Z6850 u94 94),Z2885,Z2885⟩,⟨Z4322,Z7760,Z4322,Z4322⟩⟩⟩,⟨⟨⟨Z166,Z4750,Z166,Z166⟩,⟨Z1239,(R (R Z5231 u79 79) u87 87),Z1239,Z1239⟩,⟨Z2096,Z5684,Z2096,Z2096⟩,⟨Z3464,(R Z7128 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u16 Z371 16),Z4841,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1428,(R Z5322 u48 48),Z1428,Z1428⟩,⟨(R u49 Z2499 49),Z5775,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3708,(R Z7487 u128 128),Z3708,Z3708⟩⟩,⟨⟨(R (R Z934 u90 90) u114 114),Z4937,(R (R Z934 u90 90) u114 114),(R (R Z934 u90 90) u114 114)⟩,⟨(R (R Z1623 u79 79) u87 87),(R Z5449 u48 48),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u126 (R u118 Z2780 118) 126),(R Z6725 u70 70),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩,⟨Z4036,Z7635,Z4036,Z4036⟩⟩,⟨⟨(R (R Z1091 u69 69) u87 87),Z5013,(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,⟨Z1880,(R Z5569 u87 87),Z1880,Z1880⟩,⟨(R u107 Z3037 107),(R Z6889 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩,⟨(R Z4400 u87 87),(R (R Z7795 u94 94) u128 128),(R Z4400 u87 87),(R Z4400 u87 87)⟩⟩⟩,⟨⟨⟨Z187,Z4784,Z187,Z187⟩,⟨Z1261,(R (R Z5253 u48 48) u79 79),Z1261,Z1261⟩,⟨(R u43 Z2213 43),(R Z5708 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3519,Z7398,Z3519,Z3519⟩⟩,⟨⟨(R (R u74 (R Z509 u73 73) 74) u90 90),Z4861,(R (R u74 (R Z509 u73 73) 74) u90 90),(R (R u74 (R Z509 u73 73) 74) u90 90)⟩,⟨(R Z1460 u90 90),(R Z5349 u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2575,Z5799,Z2575,Z2575⟩,⟨Z3794,Z7517,Z3794,Z3794⟩⟩,⟨⟨Z993,(R Z4955 u93 93),Z993,Z993⟩,⟨(R u16 Z1645 16),Z5480,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2834,(R Z6792 u128 128),Z2834,Z2834⟩,⟨Z4110,Z7664,Z4110,Z4110⟩⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R Z5031 u48 48),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1967 u54 54),(R (R Z5602 u90 90) u93 93),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u122 Z3094 122),(R (R Z6950 u70 70) u94 94),(R u122 Z3094 122),(R u122 Z3094 122)⟩,(R Z4494 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4516 u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1153,(R Z5037 u48 48),Z1153,Z1153⟩,⟨Z2006,(R Z5609 u90 90),Z2006,Z2006⟩,⟨Z3220,(R Z6963 u70 70),Z3220,Z3220⟩⟩,⟨⟨Z192,Z4789,Z192,Z192⟩,⟨(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R Z5259 u79 79) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,⟨(R u43 Z2225 43),(R Z5713 u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3546,Z7403,Z3546,Z3546⟩⟩,⟨⟨(R u107 Z547 107),Z4867,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1467,Z5359,Z1467,Z1467⟩,⟨(R u113 Z2603 113),(R Z5808 u48 48),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3825,(R Z7530 u128 128),Z3825,Z3825⟩⟩,⟨⟨Z998,Z4960,Z998,Z998⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),Z5485,(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R Z2839 u87 87),Z6798,(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨(R (R Z4200 u79 79) u87 87),Z7689,(R (R Z4200 u79 79) u87 87),(R (R Z4200 u79 79) u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4604 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1172,(R (R Z5195 u79 79) u90 90),Z1172,Z1172⟩,⟨Z2052,(R Z5634 u90 90),Z2052,Z2052⟩,⟨Z3318,(R (R Z7002 u70 70) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z320,Z4807,Z320,Z320⟩,⟨Z1392,(R Z5279 u79 79),Z1392,Z1392⟩,⟨(R u107 Z2270 107),(R Z5740 u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3613,Z7428,Z3613,Z3613⟩⟩,⟨⟨(R Z750 u13 13),Z4885,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1572,Z5389,Z1572,Z1572⟩,⟨Z2651,Z5834,Z2651,Z2651⟩,⟨Z3868,Z7572,Z3868,Z3868⟩⟩,⟨⟨Z1019,(R Z4981 u90 90),Z1019,Z1019⟩,⟨(R u43 Z1789 43),(R (R Z5509 u87 87) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2865,Z6826,Z2865,Z2865⟩,⟨(R Z4244 u79 79),(R Z7734 u94 94),(R Z4244 u79 79),(R Z4244 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4738 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1216,(R (R Z5217 u48 48) u79 79),Z1216,Z1216⟩,⟨Z2084,(R Z5662 u93 93),Z2084,Z2084⟩,⟨Z3382,(R Z7094 u128 128),Z3382,Z3382⟩⟩,⟨⟨Z360,(R Z4828 u90 90),Z360,Z360⟩,⟨Z1417,(R Z5300 u79 79),Z1417,Z1417⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5762,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3671,(R Z7455 u94 94),Z3671,Z3671⟩⟩,⟨⟨Z897,(R (R Z4924 u79 79) u90 90),Z897,Z897⟩,⟨Z1588,(R Z5422 u87 87),Z1588,Z1588⟩,⟨Z2681,Z5861,Z2681,Z2681⟩,⟨Z4002,(R (R Z7604 u94 94) u128 128),Z4002,Z4002⟩⟩,⟨⟨Z1035,Z5001,Z1035,Z1035⟩,⟨Z1858,(R (R Z5546 u48 48) u87 87),Z1858,Z1858⟩,⟨(R u126 (R u122 Z2978 122) 126),Z6857,(R u126 (R u122 Z2978 122) 126),(R u126 (R u122 Z2978 122) 126)⟩,⟨(R Z4349 u48 48),(R Z7773 u94 94),(R Z4349 u48 48),(R Z4349 u48 48)⟩⟩⟩,⟨⟨⟨Z175,(R Z4772 u79 79),Z175,Z175⟩,⟨Z1245,(R (R Z5237 u79 79) u90 90),Z1245,Z1245⟩,⟨Z2101,Z5692,Z2101,Z2101⟩,⟨Z3491,(R Z7138 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z389,Z4848,Z389,Z389⟩,⟨Z1433,(R Z5328 u87 87),Z1433,Z1433⟩,⟨(R u113 Z2514 113),(R Z5782 u48 48),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3719,Z7493,Z3719,Z3719⟩⟩,⟨⟨Z970,Z4942,Z970,Z970⟩,⟨(R u16 Z1631 16),Z5465,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2797,Z6742,Z2797,Z2797⟩,⟨Z4062,Z7645,Z4062,Z4062⟩⟩,⟨⟨Z1098,Z5018,Z1098,Z1098⟩,⟨Z1886,(R (R Z5577 u48 48) u87 87),Z1886,Z1886⟩,⟨Z3052,(R Z6935 u70 70),Z3052,Z3052⟩,⟨(R Z4412 u87 87),(R Z7811 u128 128),(R Z4412 u87 87),(R Z4412 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4540 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1157,(R Z5042 u48 48),Z1157,Z1157⟩,⟨Z2021,(R Z5613 u90 90),Z2021,Z2021⟩,⟨Z3236,(R Z6968 u70 70),Z3236,Z3236⟩⟩,⟨⟨(R u1 Z206 1),Z4793,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1318,(R (R (R Z5263 u48 48) u79 79) u93 93),Z1318,Z1318⟩,⟨(R u107 Z2238 107),(R (R Z5720 u48 48) u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3564,Z7411,Z3564,Z3564⟩⟩,⟨⟨Z565,(R Z4871 u48 48),Z565,Z565⟩,⟨Z1477,(R (R Z5368 u48 48) u93 93),Z1477,Z1477⟩,⟨(R u113 Z2613 113),Z5815,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3829,(R Z7534 u94 94),Z3829,Z3829⟩⟩,⟨⟨Z1002,Z4965,Z1002,Z1002⟩,⟨Z1731,Z5491,Z1731,Z1731⟩,⟨Z2847,Z6806,Z2847,Z2847⟩,⟨(R Z4208 u79 79),(R Z7697 u94 94),(R Z4208 u79 79),(R Z4208 u79 79)⟩⟩⟩,⟨⟨⟨Z88,(R Z4674 u48 48),Z88,Z88⟩,⟨Z1203,(R Z5204 u79 79),Z1203,Z1203⟩,⟨Z2059,(R Z5640 u90 90),Z2059,Z2059⟩,⟨Z3337,(R (R (R Z7008 u70 70) u94 94) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),Z4812,(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨Z1397,(R Z5284 u79 79),Z1397,Z1397⟩,⟨(R u107 Z2275 107),(R (R Z5746 u48 48) u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3617,Z7436,Z3617,Z3617⟩⟩,⟨⟨(R u16 Z794 16),Z4890,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1576,(R Z5398 u48 48),Z1576,Z1576⟩,⟨Z2662,Z5840,Z2662,Z2662⟩,⟨Z3882,(R Z7579 u94 94),Z3882,Z3882⟩⟩,⟨⟨Z1023,(R Z4985 u90 90),Z1023,Z1023⟩,⟨(R u107 Z1827 107),(R (R Z5521 u87 87) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u118 Z2870 118),Z6834,(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z4266,(R (R Z7740 u94 94) u128 128),Z4266,Z4266⟩⟩⟩,⟨⟨⟨Z158,Z4742,Z158,Z158⟩,⟨Z1221,(R (R (R Z5222 u79 79) u87 87) u90 90),Z1221,Z1221⟩,⟨Z2089,Z5674,Z2089,Z2089⟩,⟨Z3434,Z7099,Z3434,Z3434⟩⟩,⟨⟨(R u16 Z364 16),(R Z4832 u90 90),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1421,(R (R Z5306 u48 48) u79 79),Z1421,Z1421⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z5767,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨Z3680,Z7462,Z3680,Z3680⟩⟩,⟨⟨Z907,(R Z4929 u79 79),Z907,Z907⟩,⟨Z1592,(R (R Z5426 u48 48) u87 87),Z1592,Z1592⟩,⟨(R u113 Z2720 113),Z5870,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4018,Z7613,Z4018,Z4018⟩⟩,⟨⟨Z1040,(R Z5005 u93 93),Z1040,Z1040⟩,⟨Z1866,(R (R Z5554 u48 48) u87 87),Z1866,Z1866⟩,⟨(R u43 Z3005 43),(R Z6868 u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩,⟨Z4358,(R Z7779 u94 94),Z4358,Z4358⟩⟩⟩,⟨⟨⟨Z179,(R Z4776 u79 79),Z179,Z179⟩,⟨(R Z1249 u87 87),(R (R Z5241 u79 79) u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R Z2177 u10 10),Z5697,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z3498,(R (R Z7144 u94 94) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z402 u70 70),(R Z4853 u93 93),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1447,(R Z5337 u87 87),Z1447,Z1447⟩,⟨(R u113 Z2518 113),Z5789,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3733,Z7502,Z3733,Z3733⟩⟩,⟨⟨(R Z985 u87 87),Z4946,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u16 Z1637 16),Z5469,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2813,Z6781,Z2813,Z2813⟩,⟨(R Z4080 u93 93),(R Z7653 u94 94),(R Z4080 u93 93),(R Z4080 u93 93)⟩⟩,⟨⟨Z1106,Z5023,Z1106,Z1106⟩,⟨(R u45 Z1892 45),(R Z5585 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z3075 u58 58),(R Z6939 u70 70),(R Z3075 u58 58),(R Z3075 u58 58)⟩,⟨(R (R Z4426 u90 90) u93 93),(R Z7826 u128 128),(R (R Z4426 u90 90) u93 93),(R (R Z4426 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1161,(R Z5047 u48 48),Z1161,Z1161⟩,⟨Z2041,(R Z5621 u90 90),Z2041,Z2041⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z6974 u70 70),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z270,Z4798,Z270,Z270⟩,⟨Z1360,(R Z5268 u79 79),Z1360,Z1360⟩,⟨Z2242,(R (R Z5727 u48 48) u93 93),Z2242,Z2242⟩,⟨Z3575,Z7415,Z3575,Z3575⟩⟩,⟨⟨(R u74 Z593 74),Z4876,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1492 u13 13),Z5378,(R Z1492 u13 13),(R Z1492 u13 13)⟩,⟨Z2626,(R Z5823 u48 48),Z2626,Z2626⟩,⟨Z3858,Z7541,Z3858,Z3858⟩⟩,⟨⟨Z1006,(R Z4971 u87 87),Z1006,Z1006⟩,⟨Z1770,Z5496,Z1770,Z1770⟩,⟨Z2857,Z6812,Z2857,Z2857⟩,⟨(R Z4220 u79 79),Z7705,(R Z4220 u79 79),(R Z4220 u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4698 u48 48),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1207,(R (R Z5209 u79 79) u90 90),Z1207,Z1207⟩,⟨Z2068,(R (R Z5646 u48 48) u90 90),Z2068,Z2068⟩,⟨Z3353,Z7069,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R Z4817 u87 87),(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨Z1409,(R Z5289 u79 79),Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z5753,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3635,(R Z7444 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4895 u48 48),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1580,Z5405,Z1580,Z1580⟩,⟨Z2672,(R Z5846 u48 48),Z2672,Z2672⟩,⟨Z3886,Z7590,Z3886,Z3886⟩⟩,⟨⟨Z1027,(R Z4990 u90 90),Z1027,Z1027⟩,⟨Z1840,(R Z5529 u87 87),Z1840,Z1840⟩,⟨(R u118 Z2878 118),(R Z6847 u128 128),(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z4300,(R Z7753 u128 128),Z4300,Z4300⟩⟩⟩,⟨⟨⟨Z162,(R Z4746 u48 48),Z162,Z162⟩,⟨Z1226,(R (R Z5226 u79 79) u87 87),Z1226,Z1226⟩,⟨Z2093,Z5679,Z2093,Z2093⟩,⟨Z3460,Z7110,Z3460,Z3460⟩⟩,⟨⟨(R u16 Z368 16),(R Z4837 u90 90),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1425,Z5318,Z1425,Z1425⟩,⟨(R u49 Z2490 49),Z5771,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3686,Z7474,Z3686,Z3686⟩⟩,⟨⟨(R (R Z931 u90 90) u114 114),(R Z4933 u79 79),(R (R Z931 u90 90) u114 114),(R (R Z931 u90 90) u114 114)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5435 u90 90),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u126 (R u118 Z2774 118) 126),(R Z6719 u70 70),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩,⟨(R Z4030 u48 48),(R Z7626 u128 128),(R Z4030 u48 48),(R Z4030 u48 48)⟩⟩,⟨⟨Z1063,(R Z5009 u93 93),Z1063,Z1063⟩,⟨Z1876,(R Z5563 u87 87),Z1876,Z1876⟩,⟨(R u107 Z3031 107),(R Z6877 u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩,⟨(R (R Z4378 u87 87) u93 93),(R (R Z7786 u94 94) u128 128),(R (R Z4378 u87 87) u93 93),(R (R Z4378 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨Z184,(R Z4780 u79 79),Z184,Z184⟩,⟨Z1253,(R (R Z5246 u79 79) u90 90),Z1253,Z1253⟩,⟨(R u122 (R u74 Z2201 74) 122),Z5702,(R u122 (R u74 Z2201 74) 122),(R u122 (R u74 Z2201 74) 122)⟩,⟨Z3506,Z7153,Z3506,Z3506⟩⟩,⟨⟨(R u78 (R u74 Z496 74) 78),(R Z4858 u93 93),(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨Z1457,(R Z5344 u90 90),Z1457,Z1457⟩,⟨(R u49 Z2525 49),Z5793,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3763,Z7507,Z3763,Z3763⟩⟩,⟨⟨Z990,Z4951,Z990,Z990⟩,⟨(R u16 Z1642 16),(R Z5476 u48 48),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2821,Z6786,Z2821,Z2821⟩,⟨(R Z4102 u48 48),(R (R Z7659 u94 94) u128 128),(R Z4102 u48 48),(R Z4102 u48 48)⟩⟩,⟨⟨(R u118 Z1125 118),Z5028,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1956,(R (R Z5593 u48 48) u90 90),Z1956,Z1956⟩,⟨(R u122 Z3082 122),(R (R Z6945 u70 70) u128 128),(R u122 Z3082 122),(R u122 Z3082 122)⟩,(R Z4458 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4576,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1165,Z5053,Z1165,Z1165⟩,⟨(R Z2047 u111 111),(R (R Z5627 u48 48) u90 90),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3271,(R (R Z6992 u70 70) u94 94),Z3271,Z3271⟩⟩,⟨⟨Z300,Z4803,Z300,Z300⟩,⟨Z1385,(R (R Z5272 u48 48) u79 79),Z1385,Z1385⟩,⟨(R u43 Z2250 43),(R Z5734 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3591,(R Z7422 u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u74 Z606 74),Z4880,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1530,Z5384,Z1530,Z1530⟩,⟨Z2647,(R Z5828 u48 48),Z2647,Z2647⟩,⟨Z3862,Z7567,Z3862,Z3862⟩⟩,⟨⟨Z1015,(R Z4976 u87 87),Z1015,Z1015⟩,⟨(R Z1780 u114 114),(R Z5502 u48 48),(R Z1780 u114 114),(R Z1780 u114 114)⟩,⟨(R Z2861 u54 54),(R Z6820 u94 94),(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨(R (R Z4234 u48 48) u79 79),Z7713,(R (R Z4234 u48 48) u79 79),(R (R Z4234 u48 48) u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4734 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1211,(R Z5213 u79 79),Z1211,Z1211⟩,⟨Z2080,(R Z5653 u93 93),Z2080,Z2080⟩,⟨Z3373,(R Z7081 u128 128),Z3373,Z3373⟩⟩,⟨⟨Z356,(R Z4822 u87 87),Z356,Z356⟩,⟨Z1413,(R Z5295 u79 79),Z1413,Z1413⟩,⟨(R u45 Z2307 45),Z5757,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3653,Z7450,Z3653,Z3653⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4902,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1584,(R Z5411 u48 48),Z1584,Z1584⟩,⟨(R Z2676 u114 114),(R Z5854 u48 48),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨(R Z3982 u79 79),(R Z7598 u94 94),(R Z3982 u79 79),(R Z3982 u79 79)⟩⟩,⟨⟨Z1031,Z4996,Z1031,Z1031⟩,⟨Z1849,(R (R Z5541 u87 87) u93 93),Z1849,Z1849⟩,⟨(R Z2891 u128 128),(R Z6851 u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩,⟨Z4324,(R Z7762 u128 128),Z4324,Z4324⟩⟩⟩,⟨⟨⟨Z167,(R Z4768 u79 79),Z167,Z167⟩,⟨Z1241,(R (R Z5232 u79 79) u87 87),Z1241,Z1241⟩,⟨Z2097,Z5686,Z2097,Z2097⟩,⟨Z3465,Z7131,Z3465,Z3465⟩⟩,⟨⟨Z372,Z4843,Z372,Z372⟩,⟨Z1429,Z5323,Z1429,Z1429⟩,⟨(R u49 Z2505 49),Z5776,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3712,Z7489,Z3712,Z3712⟩⟩,⟨⟨Z941,(R Z4938 u87 87),Z941,Z941⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z5451,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z6730 u70 70) u128 128),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z4038,Z7637,Z4038,Z4038⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),Z5014,(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,⟨Z1881,(R (R Z5572 u48 48) u87 87),Z1881,Z1881⟩,⟨(R u107 Z3041 107),(R (R Z6892 u70 70) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩,⟨(R (R Z4402 u48 48) u87 87),Z7797,(R (R Z4402 u48 48) u87 87),(R (R Z4402 u48 48) u87 87)⟩⟩⟩,⟨⟨⟨Z188,(R Z4785 u87 87),Z188,Z188⟩,⟨Z1267,(R Z5254 u79 79),Z1267,Z1267⟩,⟨(R u43 Z2214 43),(R Z5709 u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3524,Z7399,Z3524,Z3524⟩⟩,⟨⟨Z512,Z4862,Z512,Z512⟩,⟨(R Z1461 u90 90),(R Z5351 u90 90),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u49 Z2576 49),(R Z5802 u48 48),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3795,(R Z7521 u128 128),Z3795,Z3795⟩⟩,⟨⟨Z994,Z4956,Z994,Z994⟩,⟨Z1647,Z5481,Z1647,Z1647⟩,⟨(R Z2835 u87 87),Z6794,(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨(R Z4190 u79 79),(R Z7672 u128 128),(R Z4190 u79 79),(R Z4190 u79 79)⟩⟩,⟨⟨Z1149,Z5032,Z1149,Z1149⟩,⟨(R Z1969 u54 54),(R (R (R Z5603 u48 48) u90 90) u93 93),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z3098,(R Z6959 u70 70),Z3098,Z3098⟩,(R Z4496 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4534 u48 48) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1154,Z5038,Z1154,Z1154⟩,⟨Z2017,(R Z5610 u90 90),Z2017,Z2017⟩,⟨Z3232,(R Z6964 u70 70),Z3232,Z3232⟩⟩,⟨⟨Z193,Z4790,Z193,Z193⟩,⟨Z1308,(R (R Z5260 u79 79) u93 93),Z1308,Z1308⟩,⟨(R u107 Z2228 107),(R Z5714 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3547,Z7405,Z3547,Z3547⟩⟩,⟨⟨(R u107 Z548 107),Z4868,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1468,Z5362,Z1468,Z1468⟩,⟨(R u113 Z2604 113),(R Z5810 u48 48),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3826,(R Z7531 u94 94),Z3826,Z3826⟩⟩,⟨⟨Z999,(R Z4961 u48 48),Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5487,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2840,Z6800,Z2840,Z2840⟩,⟨(R (R Z4202 u79 79) u90 90),Z7692,(R (R Z4202 u79 79) u90 90),(R (R Z4202 u79 79) u90 90)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4630 u48 48),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1173,(R Z5196 u79 79),Z1173,Z1173⟩,⟨Z2053,(R Z5635 u90 90),Z2053,Z2053⟩,⟨Z3320,(R (R Z7003 u70 70) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z321,(R Z4808 u48 48),Z321,Z321⟩,⟨Z1393,(R (R Z5280 u48 48) u79 79),Z1393,Z1393⟩,⟨(R u107 Z2271 107),(R Z5742 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3614,Z7429,Z3614,Z3614⟩⟩,⟨⟨(R u16 Z782 16),Z4886,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1573,(R Z5392 u48 48),Z1573,Z1573⟩,⟨Z2653,Z5836,Z2653,Z2653⟩,⟨Z3875,Z7573,Z3875,Z3875⟩⟩,⟨⟨Z1020,(R Z4982 u90 90),Z1020,Z1020⟩,⟨(R u107 Z1815 107),(R (R Z5511 u87 87) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2866 u54 54),Z6829,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨(R Z4252 u79 79),(R Z7735 u94 94),(R Z4252 u79 79),(R Z4252 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4739,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1218,(R Z5218 u79 79),Z1218,Z1218⟩,⟨Z2085,(R Z5667 u48 48),Z2085,Z2085⟩,⟨Z3388,Z7095,Z3388,Z3388⟩⟩,⟨⟨(R u16 Z361 16),(R Z4829 u90 90),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1418,(R Z5302 u79 79),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5763 u48 48),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3672,(R Z7456 u94 94),Z3672,Z3672⟩⟩,⟨⟨Z898,(R (R Z4926 u79 79) u93 93),Z898,Z898⟩,⟨Z1589,(R Z5423 u87 87),Z1589,Z1589⟩,⟨(R u49 Z2694 49),(R Z5863 u48 48),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨(R Z4006 u93 93),Z7606,(R Z4006 u93 93),(R Z4006 u93 93)⟩⟩,⟨⟨Z1037,(R Z5002 u93 93),Z1037,Z1037⟩,⟨Z1859,(R Z5547 u87 87),Z1859,Z1859⟩,⟨(R u126 (R u122 Z2984 122) 126),Z6858,(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩,⟨(R Z4350 u48 48),(R (R Z7775 u94 94) u128 128),(R Z4350 u48 48),(R Z4350 u48 48)⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4773 u79 79) u93 93),Z176,Z176⟩,⟨Z1246,(R (R Z5238 u79 79) u90 90),Z1246,Z1246⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5693 u48 48),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3493,(R Z7139 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z398,(R Z4849 u93 93),Z398,Z398⟩,⟨Z1444,(R Z5331 u87 87),Z1444,Z1444⟩,⟨(R u113 Z2515 113),Z5783,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3721,Z7495,Z3721,Z3721⟩⟩,⟨⟨Z971,Z4943,Z971,Z971⟩,⟨(R u16 Z1633 16),Z5466,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2807,Z6743,Z2807,Z2807⟩,⟨Z4064,Z7647,Z4064,Z4064⟩⟩,⟨⟨Z1100,Z5020,Z1100,Z1100⟩,⟨Z1887,(R (R Z5578 u48 48) u87 87),Z1887,Z1887⟩,⟨Z3070,(R Z6936 u70 70),Z3070,Z3070⟩,⟨(R Z4420 u87 87),(R Z7816 u128 128),(R Z4420 u87 87),(R Z4420 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4542 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1158,Z5043,Z1158,Z1158⟩,⟨Z2022,(R Z5614 u90 90),Z2022,Z2022⟩,⟨Z3237,(R (R Z6970 u70 70) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z263,(R Z4794 u48 48),Z263,Z263⟩,⟨(R Z1328 u10 10),(R (R Z5264 u79 79) u93 93),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u107 Z2239 107),(R Z5721 u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3570,Z7412,Z3570,Z3570⟩⟩,⟨⟨(R u16 Z582 16),Z4872,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1487 u13 13),(R Z5369 u93 93),(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨(R u113 Z2614 113),Z5817,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3830,(R Z7536 u94 94),Z3830,Z3830⟩⟩,⟨⟨Z1003,(R (R Z4966 u87 87) u90 90),Z1003,Z1003⟩,⟨Z1742,Z5493,Z1742,Z1742⟩,⟨Z2848,Z6808,Z2848,Z2848⟩,⟨(R (R Z4210 u79 79) u93 93),(R Z7700 u94 94),(R (R Z4210 u79 79) u93 93),(R (R Z4210 u79 79) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4676 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1204,(R Z5205 u79 79),Z1204,Z1204⟩,⟨Z2061,(R Z5642 u90 90),Z2061,Z2061⟩,⟨Z3339,(R (R Z7015 u70 70) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R (R Z4813 u87 87) u90 90),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,⟨Z1403,(R Z5286 u79 79),Z1403,Z1403⟩,⟨(R u107 Z2276 107),(R Z5747 u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3619,Z7439,Z3619,Z3619⟩⟩,⟨⟨Z830,Z4891,Z830,Z830⟩,⟨Z1577,Z5400,Z1577,Z1577⟩,⟨Z2663,Z5842,Z2663,Z2663⟩,⟨Z3883,Z7580,Z3883,Z3883⟩⟩,⟨⟨Z1024,(R (R Z4986 u48 48) u90 90),Z1024,Z1024⟩,⟨(R u107 Z1828 107),(R Z5522 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2872,(R Z6839 u94 94),Z2872,Z2872⟩,⟨(R Z4270 u93 93),Z7742,(R Z4270 u93 93),(R Z4270 u93 93)⟩⟩⟩,⟨⟨⟨Z159,Z4743,Z159,Z159⟩,⟨Z1222,(R (R Z5223 u79 79) u87 87),Z1222,Z1222⟩,⟨Z2090,(R Z5675 u48 48),Z2090,Z2090⟩,⟨Z3436,Z7102,Z3436,Z3436⟩⟩,⟨⟨Z365,(R (R Z4833 u48 48) u90 90),Z365,Z365⟩,⟨Z1422,(R Z5307 u79 79),Z1422,Z1422⟩,⟨(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),Z5768,(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128)⟩,⟨Z3682,Z7463,Z3682,Z3682⟩⟩,⟨⟨Z908,(R Z4930 u79 79),Z908,Z908⟩,⟨Z1594,(R Z5427 u87 87),Z1594,Z1594⟩,⟨(R u126 (R u118 Z2762 118) 126),(R Z6685 u128 128),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩,⟨Z4020,(R Z7617 u128 128),Z4020,Z4020⟩⟩,⟨⟨Z1041,(R Z5006 u93 93),Z1041,Z1041⟩,⟨Z1869,(R Z5556 u87 87),Z1869,Z1869⟩,⟨(R u43 Z3009 43),Z6869,(R u43 Z3009 43),(R u43 Z3009 43)⟩,⟨(R (R Z4370 u87 87) u90 90),(R (R Z7781 u94 94) u128 128),(R (R Z4370 u87 87) u90 90),(R (R Z4370 u87 87) u90 90)⟩⟩⟩,⟨⟨⟨Z180,(R Z4777 u79 79),Z180,Z180⟩,⟨(R Z1250 u87 87),(R (R (R Z5242 u48 48) u79 79) u90 90),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R (R Z2178 u10 10) u58 58),(R Z5698 u48 48),(R (R Z2178 u10 10) u58 58),(R (R Z2178 u10 10) u58 58)⟩,⟨Z3500,Z7147,Z3500,Z3500⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z4854 u48 48) u93 93),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1448,(R Z5339 u87 87),Z1448,Z1448⟩,⟨(R u113 Z2519 113),Z5790,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3735,(R Z7503 u94 94),Z3735,Z3735⟩⟩,⟨⟨Z986,(R Z4947 u48 48),Z986,Z986⟩,⟨(R u16 Z1639 16),Z5470,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2815,Z6783,Z2815,Z2815⟩,⟨Z4084,(R Z7654 u94 94),Z4084,Z4084⟩⟩,⟨⟨Z1107,(R Z5024 u48 48),Z1107,Z1107⟩,⟨(R u45 Z1898 45),(R (R Z5587 u90 90) u93 93),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z3076 u58 58),(R Z6940 u70 70),(R Z3076 u58 58),(R Z3076 u58 58)⟩,⟨(R (R Z4450 u48 48) u90 90),(R Z7836 u128 128),(R (R Z4450 u48 48) u90 90),(R (R Z4450 u48 48) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1162,(R Z5048 u48 48),Z1162,Z1162⟩,⟨(R (R Z2043 u101 101) u111 111),(R Z5622 u90 90),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z6977 u70 70),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4799 u87 87),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1362,(R Z5269 u79 79),Z1362,Z1362⟩,⟨(R u43 Z2244 43),(R Z5729 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3578,Z7417,Z3578,Z3578⟩⟩,⟨⟨(R u74 Z594 74),Z4877,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1520,Z5379,Z1520,Z1520⟩,⟨Z2628,Z5824,Z2628,Z2628⟩,⟨Z3859,Z7552,Z3859,Z3859⟩⟩,⟨⟨Z1007,(R Z4973 u87 87),Z1007,Z1007⟩,⟨Z1775,Z5498,Z1775,Z1775⟩,⟨Z2858,Z6815,Z2858,Z2858⟩,⟨(R Z4224 u79 79),Z7706,(R Z4224 u79 79),(R Z4224 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4700 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1208,(R Z5210 u79 79),Z1208,Z1208⟩,⟨Z2076,(R Z5647 u90 90),Z2076,Z2076⟩,⟨Z3357,(R Z7073 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z353,(R Z4818 u87 87),Z353,Z353⟩,⟨Z1410,(R Z5291 u79 79),Z1410,Z1410⟩,⟨(R u45 Z2299 45),Z5754,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3639,Z7445,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4897 u48 48),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1581,Z5407,Z1581,Z1581⟩,⟨Z2673,Z5847,Z2673,Z2673⟩,⟨Z3889,Z7592,Z3889,Z3889⟩⟩,⟨⟨Z1028,Z4992,Z1028,Z1028⟩,⟨Z1841,(R (R Z5532 u87 87) u93 93),Z1841,Z1841⟩,⟨(R u118 Z2879 118),(R Z6848 u94 94),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨(R Z4314 u87 87),Z7754,(R Z4314 u87 87),(R Z4314 u87 87)⟩⟩⟩,⟨⟨⟨Z164,Z4747,Z164,Z164⟩,⟨Z1227,(R (R Z5229 u79 79) u87 87),Z1227,Z1227⟩,⟨Z2094,(R Z5682 u48 48),Z2094,Z2094⟩,⟨Z3462,Z7113,Z3462,Z3462⟩⟩,⟨⟨Z369,(R Z4838 u93 93),Z369,Z369⟩,⟨Z1426,Z5319,Z1426,Z1426⟩,⟨(R u49 Z2491 49),Z5773,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3688,(R Z7478 u128 128),Z3688,Z3688⟩⟩,⟨⟨(R Z932 u114 114),(R Z4934 u79 79),(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R Z1621 u79 79) u93 93),(R (R Z5438 u48 48) u90 90),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u126 (R u118 Z2775 118) 126),(R (R Z6722 u70 70) u94 94),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩,⟨(R Z4032 u48 48),Z7633,(R Z4032 u48 48),(R Z4032 u48 48)⟩⟩,⟨⟨Z1065,(R Z5011 u93 93),Z1065,Z1065⟩,⟨Z1877,(R Z5566 u87 87),Z1877,Z1877⟩,⟨(R u107 Z3033 107),(R Z6886 u70 70),(R u107 Z3033 107),(R u107 Z3033 107)⟩,⟨(R Z4388 u87 87),(R Z7788 u94 94),(R Z4388 u87 87),(R Z4388 u87 87)⟩⟩⟩,⟨⟨⟨Z185,(R Z4781 u79 79),Z185,Z185⟩,⟨Z1254,(R (R Z5247 u79 79) u93 93),Z1254,Z1254⟩,⟨(R u43 Z2211 43),Z5704,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3512,Z7158,Z3512,Z3512⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),Z4859,(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1458,(R (R Z5347 u48 48) u90 90),Z1458,Z1458⟩,⟨(R u49 Z2526 49),(R Z5797 u48 48),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3765,Z7512,Z3765,Z3765⟩⟩,⟨⟨Z991,(R Z4952 u87 87),Z991,Z991⟩,⟨Z1643,Z5477,Z1643,Z1643⟩,⟨Z2827,Z6787,Z2827,Z2827⟩,⟨(R Z4104 u48 48),Z7660,(R Z4104 u48 48),(R Z4104 u48 48)⟩⟩,⟨⟨(R u118 Z1128 118),Z5029,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1964 u54 54),(R (R Z5598 u90 90) u93 93),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u122 Z3092 122),(R Z6946 u70 70),(R u122 Z3092 122),(R u122 Z3092 122)⟩,(R Z4466 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4580,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1166,Z5055,Z1166,Z1166⟩,⟨(R (R Z2048 u101 101) u111 111),(R Z5628 u90 90),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z3273,(R Z6996 u70 70),Z3273,Z3273⟩⟩,⟨⟨Z308,Z4804,Z308,Z308⟩,⟨Z1387,(R Z5273 u79 79),Z1387,Z1387⟩,⟨(R u43 Z2251 43),(R Z5735 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3598,Z7424,Z3598,Z3598⟩⟩,⟨⟨(R u74 Z607 74),Z4882,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R Z1540 u14 14),(R Z5385 u48 48),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨Z2648,(R Z5829 u48 48),Z2648,Z2648⟩,⟨Z3863,Z7568,Z3863,Z3863⟩⟩,⟨⟨Z1016,(R Z4978 u87 87),Z1016,Z1016⟩,⟨(R Z1781 u114 114),Z5503,(R Z1781 u114 114),(R Z1781 u114 114)⟩,⟨(R Z2862 u54 54),Z6821,(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨(R (R Z4236 u48 48) u79 79),(R Z7722 u128 128),(R (R Z4236 u48 48) u79 79),(R (R Z4236 u48 48) u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4735,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1212,(R Z5214 u79 79),Z1212,Z1212⟩,⟨Z2081,(R Z5656 u93 93),Z2081,Z2081⟩,⟨Z3375,Z7082,Z3375,Z3375⟩⟩,⟨⟨Z357,(R Z4823 u87 87),Z357,Z357⟩,⟨Z1414,(R Z5297 u79 79),Z1414,Z1414⟩,⟨(R u45 Z2309 45),Z5758,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3654,(R Z7452 u128 128),Z3654,Z3654⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4921 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1585,Z5412,Z1585,Z1585⟩,⟨(R Z2677 u114 114),(R Z5856 u48 48),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨(R Z3984 u79 79),(R Z7599 u94 94),(R Z3984 u79 79),(R Z3984 u79 79)⟩⟩,⟨⟨Z1032,(R Z4997 u48 48),Z1032,Z1032⟩,⟨Z1850,(R Z5542 u87 87),Z1850,Z1850⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z6853 u94 94),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩,⟨(R Z4326 u93 93),(R Z7769 u94 94),(R Z4326 u93 93),(R Z4326 u93 93)⟩⟩⟩,⟨⟨⟨Z172,(R Z4769 u79 79),Z172,Z172⟩,⟨Z1242,(R (R Z5234 u79 79) u87 87),Z1242,Z1242⟩,⟨Z2098,(R Z5688 u48 48),Z2098,Z2098⟩,⟨Z3467,Z7132,Z3467,Z3467⟩⟩,⟨⟨Z376,(R Z4844 u48 48),Z376,Z376⟩,⟨Z1430,Z5324,Z1430,Z1430⟩,⟨(R u113 Z2511 113),Z5778,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3715,Z7490,Z3715,Z3715⟩⟩,⟨⟨Z943,(R Z4939 u90 90),Z943,Z943⟩,⟨Z1625,(R (R Z5459 u48 48) u93 93),Z1625,Z1625⟩,⟨Z2787,Z6735,Z2787,Z2787⟩,⟨Z4040,(R Z7642 u128 128),Z4040,Z4040⟩⟩,⟨⟨Z1095,Z5015,Z1095,Z1095⟩,⟨Z1882,(R Z5573 u87 87),Z1882,Z1882⟩,⟨(R u107 Z3042 107),(R Z6932 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩,⟨(R (R Z4404 u48 48) u87 87),Z7798,(R (R Z4404 u48 48) u87 87),(R (R Z4404 u48 48) u87 87)⟩⟩⟩,⟨⟨⟨Z189,(R Z4786 u90 90),Z189,Z189⟩,⟨Z1276,(R Z5255 u79 79),Z1276,Z1276⟩,⟨(R u43 Z2222 43),(R Z5710 u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3540,Z7400,Z3540,Z3540⟩⟩,⟨⟨(R u43 Z519 43),(R Z4863 u48 48),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1462 u90 90),Z5353,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u49 Z2579 49),Z5803,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3799,(R Z7522 u94 94),Z3799,Z3799⟩⟩,⟨⟨Z995,Z4957,Z995,Z995⟩,⟨Z1656,Z5482,Z1656,Z1656⟩,⟨(R Z2836 u87 87),Z6795,(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨(R Z4192 u79 79),Z7673,(R Z4192 u79 79),(R Z4192 u79 79)⟩⟩,⟨⟨Z1150,Z5033,Z1150,Z1150⟩,⟨(R u118 Z1981 118),(R (R Z5605 u90 90) u93 93),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R Z3103 u128 128),(R Z6960 u70 70),(R Z3103 u128 128),(R Z3103 u128 128)⟩,Z4498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4536 u48 48) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1155,Z5039,Z1155,Z1155⟩,⟨Z2018,(R Z5611 u90 90),Z2018,Z2018⟩,⟨Z3234,(R Z6965 u70 70),Z3234,Z3234⟩⟩,⟨⟨(R u1 Z195 1),Z4791,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R (R Z5261 u79 79) u93 93),Z1309,Z1309⟩,⟨(R u107 Z2229 107),(R Z5716 u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3550,Z7406,Z3550,Z3550⟩⟩,⟨⟨(R u107 Z558 107),Z4869,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1471,(R Z5364 u93 93),Z1471,Z1471⟩,⟨(R u113 Z2605 113),Z5811,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3827,(R Z7532 u94 94),Z3827,Z3827⟩⟩,⟨⟨Z1000,Z4962,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5488,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2845,Z6801,Z2845,Z2845⟩,⟨(R (R Z4204 u79 79) u90 90),Z7694,(R (R Z4204 u79 79) u90 90),(R (R Z4204 u79 79) u90 90)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4632 u48 48),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1201,(R Z5199 u79 79),Z1201,Z1201⟩,⟨Z2055,(R (R Z5638 u48 48) u90 90),Z2055,Z2055⟩,⟨Z3322,(R (R Z7004 u70 70) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z323,Z4809,Z323,Z323⟩,⟨Z1394,(R Z5281 u79 79),Z1394,Z1394⟩,⟨(R u107 Z2273 107),(R (R Z5743 u48 48) u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3615,(R Z7433 u128 128),Z3615,Z3615⟩⟩,⟨⟨(R u16 Z783 16),Z4888,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1574,Z5393,Z1574,Z1574⟩,⟨Z2654,(R Z5838 u48 48),Z2654,Z2654⟩,⟨Z3880,(R Z7577 u128 128),Z3880,Z3880⟩⟩,⟨⟨Z1021,(R Z4983 u90 90),Z1021,Z1021⟩,⟨(R u107 Z1818 107),(R (R (R Z5516 u48 48) u87 87) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u118 Z2867 118),(R Z6830 u94 94),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z4256,(R Z7736 u94 94),Z4256,Z4256⟩⟩⟩,⟨⟨⟨Z139,(R Z4740 u93 93),Z139,Z139⟩,⟨Z1219,(R Z5219 u79 79),Z1219,Z1219⟩,⟨Z2086,Z5668,Z2086,Z2086⟩,⟨Z3395,Z7097,Z3395,Z3395⟩⟩,⟨⟨(R u16 Z362 16),(R Z4830 u90 90),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1419,(R (R Z5303 u48 48) u79 79),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5764,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3675,(R Z7458 u94 94),Z3675,Z3675⟩⟩,⟨⟨Z901,(R Z4927 u79 79),Z901,Z901⟩,⟨Z1590,(R Z5424 u87 87),Z1590,Z1590⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z5865 u48 48),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z4010,Z7609,Z4010,Z4010⟩⟩,⟨⟨Z1038,(R Z5003 u93 93),Z1038,Z1038⟩,⟨Z1862,(R Z5548 u87 87),Z1862,Z1862⟩,⟨(R u122 (R (R Z2996 u90 90) u114 114) 122),Z6860,(R u122 (R (R Z2996 u90 90) u114 114) 122),(R u122 (R (R Z2996 u90 90) u114 114) 122)⟩,⟨(R Z4352 u48 48),(R Z7776 u94 94),(R Z4352 u48 48),(R Z4352 u48 48)⟩⟩⟩,⟨⟨⟨Z177,(R Z4774 u79 79),Z177,Z177⟩,⟨Z1247,(R (R Z5239 u79 79) u90 90),Z1247,Z1247⟩,⟨Z2155,Z5694,Z2155,Z2155⟩,⟨Z3495,(R Z7140 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4850 u93 93),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1445,(R (R Z5335 u48 48) u87 87),Z1445,Z1445⟩,⟨(R u113 Z2516 113),Z5785,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3722,(R Z7500 u128 128),Z3722,Z3722⟩⟩,⟨⟨(R Z983 u87 87),Z4944,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1634,Z5467,Z1634,Z1634⟩,⟨Z2809,Z6779,Z2809,Z2809⟩,⟨(R Z4068 u87 87),(R Z7651 u128 128),(R Z4068 u87 87),(R Z4068 u87 87)⟩⟩,⟨⟨Z1101,Z5021,Z1101,Z1101⟩,⟨Z1888,(R (R Z5580 u48 48) u87 87),Z1888,Z1888⟩,⟨(R Z3073 u58 58),(R (R Z6937 u70 70) u94 94),(R Z3073 u58 58),(R Z3073 u58 58)⟩,⟨(R Z4422 u90 90),Z7818,(R Z4422 u90 90),(R Z4422 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),Z4556,(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1159,Z5044,Z1159,Z1159⟩,⟨Z2028,(R Z5616 u90 90),Z2028,Z2028⟩,⟨Z3255,(R Z6972 u70 70),Z3255,Z3255⟩⟩,⟨⟨(R Z268 u14 14),Z4795,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1330 u10 10) u58 58),(R (R Z5265 u79 79) u93 93),(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨(R u107 Z2240 107),(R Z5722 u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3572,Z7413,Z3572,Z3572⟩⟩,⟨⟨(R u16 Z584 16),Z4873,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1489 u13 13),Z5373,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u113 Z2616 113),(R Z5818 u48 48),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3831,(R (R Z7538 u94 94) u128 128),Z3831,Z3831⟩⟩,⟨⟨Z1004,(R Z4969 u87 87),Z1004,Z1004⟩,⟨Z1754,(R Z5494 u48 48),Z1754,Z1754⟩,⟨Z2849,(R Z6809 u94 94),Z2849,Z2849⟩,⟨(R (R Z4212 u79 79) u93 93),(R Z7702 u94 94),(R (R Z4212 u79 79) u93 93),(R (R Z4212 u79 79) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4694 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1205,(R Z5207 u79 79),Z1205,Z1205⟩,⟨Z2062,(R (R Z5643 u48 48) u90 90),Z2062,Z2062⟩,⟨Z3351,(R (R Z7026 u70 70) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z349 u69 69) u87 87),(R Z4814 u87 87),(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,⟨Z1407,(R (R Z5287 u48 48) u79 79),Z1407,Z1407⟩,⟨(R u107 Z2277 107),(R Z5749 u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3620,Z7441,Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4893,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,(R Z5403 u48 48),Z1578,Z1578⟩,⟨Z2664,(R Z5843 u48 48),Z2664,Z2664⟩,⟨Z3884,Z7583,Z3884,Z3884⟩⟩,⟨⟨Z1025,(R Z4987 u90 90),Z1025,Z1025⟩,⟨Z1833,(R Z5526 u87 87),Z1833,Z1833⟩,⟨Z2873,Z6842,Z2873,Z2873⟩,⟨(R Z4294 u48 48),(R Z7747 u128 128),(R Z4294 u48 48),(R Z4294 u48 48)⟩⟩⟩,⟨⟨⟨Z160,Z4744,Z160,Z160⟩,⟨Z1223,(R (R (R Z5224 u79 79) u87 87) u93 93),Z1223,Z1223⟩,⟨Z2091,Z5676,Z2091,Z2091⟩,⟨Z3437,Z7108,Z3437,Z3437⟩⟩,⟨⟨Z366,(R Z4834 u90 90),Z366,Z366⟩,⟨Z1423,(R Z5309 u79 79),Z1423,Z1423⟩,⟨(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(R Z5769 u48 48),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128)⟩,⟨Z3683,Z7465,Z3683,Z3683⟩⟩,⟨⟨Z921,(R Z4931 u79 79),Z921,Z921⟩,⟨Z1605,(R Z5428 u87 87),Z1605,Z1605⟩,⟨(R u126 (R u118 Z2768 118) 126),(R Z6713 u70 70),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩,⟨Z4026,Z7618,Z4026,Z4026⟩⟩,⟨⟨Z1044,(R (R Z5007 u48 48) u93 93),Z1044,Z1044⟩,⟨Z1870,(R Z5560 u87 87),Z1870,Z1870⟩,⟨(R u43 Z3018 43),Z6871,(R u43 Z3018 43),(R u43 Z3018 43)⟩,⟨(R (R Z4372 u87 87) u90 90),(R Z7782 u94 94),(R (R Z4372 u87 87) u90 90),(R (R Z4372 u87 87) u90 90)⟩⟩⟩,⟨⟨⟨Z182,(R Z4778 u79 79),Z182,Z182⟩,⟨(R Z1251 u87 87),(R (R Z5243 u79 79) u90 90),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R (R Z2179 u10 10) u58 58),(R Z5699 u48 48),(R (R Z2179 u10 10) u58 58),(R (R Z2179 u10 10) u58 58)⟩,⟨Z3501,(R Z7151 u128 128),Z3501,Z3501⟩⟩,⟨⟨(R Z404 u80 80),(R Z4855 u93 93),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1449,(R Z5342 u90 90),Z1449,Z1449⟩,⟨(R u113 Z2520 113),(R Z5791 u48 48),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3739,Z7504,Z3739,Z3739⟩⟩,⟨⟨(R Z988 u87 87),Z4948,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1640,Z5473,Z1640,Z1640⟩,⟨Z2818,(R Z6784 u94 94),Z2818,Z2818⟩,⟨Z4090,(R Z7655 u94 94),Z4090,Z4090⟩⟩,⟨⟨Z1109,Z5025,Z1109,Z1109⟩,⟨Z1943,(R Z5590 u90 90),Z1943,Z1943⟩,⟨Z3077,(R Z6941 u70 70),Z3077,Z3077⟩,⟨(R (R Z4452 u48 48) u90 90),(R Z7847 u128 128),(R (R Z4452 u48 48) u90 90),(R (R Z4452 u48 48) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4570 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1163,(R Z5050 u48 48),Z1163,Z1163⟩,⟨(R (R Z2044 u101 101) u111 111),(R Z5624 u90 90),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R Z6981 u70 70) u128 128),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4800 u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1371,(R Z5270 u79 79),Z1371,Z1371⟩,⟨(R u43 Z2245 43),(R Z5731 u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3579,Z7418,Z3579,Z3579⟩⟩,⟨⟨Z599,(R Z4878 u48 48),Z599,Z599⟩,⟨Z1521,Z5382,Z1521,Z1521⟩,⟨Z2645,Z5825,Z2645,Z2645⟩,⟨Z3860,(R Z7560 u128 128),Z3860,Z3860⟩⟩,⟨⟨Z1008,(R (R Z4974 u48 48) u87 87),Z1008,Z1008⟩,⟨(R Z1778 u114 114),(R Z5499 u48 48),(R Z1778 u114 114),(R Z1778 u114 114)⟩,⟨Z2859,Z6818,Z2859,Z2859⟩,⟨(R Z4228 u79 79),Z7707,(R Z4228 u79 79),(R Z4228 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4706 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1209,(R (R Z5211 u79 79) u93 93),Z1209,Z1209⟩,⟨Z2077,(R Z5649 u90 90),Z2077,Z2077⟩,⟨Z3359,Z7074,Z3359,Z3359⟩⟩,⟨⟨Z354,(R Z4820 u87 87),Z354,Z354⟩,⟨Z1411,(R (R Z5293 u48 48) u79 79),Z1411,Z1411⟩,⟨(R u45 Z2300 45),Z5755,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3641,Z7447,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4898,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1582,(R Z5408 u48 48),Z1582,Z1582⟩,⟨Z2674,Z5851,Z2674,Z2674⟩,⟨Z3974,(R Z7596 u128 128),Z3974,Z3974⟩⟩,⟨⟨Z1029,Z4993,Z1029,Z1029⟩,⟨Z1844,(R (R (R Z5537 u48 48) u87 87) u93 93),Z1844,Z1844⟩,⟨(R u118 Z2882 118),(R Z6849 u94 94),(R u118 Z2882 118),(R u118 Z2882 118)⟩,⟨(R Z4318 u90 90),(R Z7758 u128 128),(R Z4318 u90 90),(R Z4318 u90 90)⟩⟩⟩,⟨⟨⟨Z165,Z4748,Z165,Z165⟩,⟨Z1238,(R (R (R Z5230 u48 48) u79 79) u87 87),Z1238,Z1238⟩,⟨Z2095,Z5683,Z2095,Z2095⟩,⟨Z3463,Z7120,Z3463,Z3463⟩⟩,⟨⟨(R u16 Z370 16),Z4839,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1427,Z5321,Z1427,Z1427⟩,⟨(R u49 Z2495 49),(R Z5774 u48 48),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3707,(R Z7482 u128 128),Z3707,Z3707⟩⟩,⟨⟨(R (R Z933 u90 90) u114 114),(R Z4936 u79 79),(R (R Z933 u90 90) u114 114),(R (R Z933 u90 90) u114 114)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),Z5446,(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u118 Z2776 118),(R Z6724 u70 70),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z4034,(R Z7634 u94 94),Z4034,Z4034⟩⟩,⟨⟨Z1067,Z5012,Z1067,Z1067⟩,⟨Z1879,(R (R Z5567 u48 48) u87 87),Z1879,Z1879⟩,⟨(R u107 Z3035 107),(R Z6888 u70 70),(R u107 Z3035 107),(R u107 Z3035 107)⟩,⟨(R Z4392 u87 87),(R (R Z7790 u94 94) u128 128),(R Z4392 u87 87),(R Z4392 u87 87)⟩⟩⟩,⟨⟨⟨Z186,(R Z4783 u79 79),Z186,Z186⟩,⟨Z1255,(R Z5248 u79 79),Z1255,Z1255⟩,⟨(R u43 Z2212 43),Z5706,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3517,(R Z7166 u128 128),Z3517,Z3517⟩⟩,⟨⟨(R u78 (R u74 Z503 74) 78),Z4860,(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨Z1459,(R Z5348 u90 90),Z1459,Z1459⟩,⟨(R u49 Z2532 49),Z5798,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3773,Z7514,Z3773,Z3773⟩⟩,⟨⟨Z992,Z4954,Z992,Z992⟩,⟨(R u16 Z1644 16),Z5478,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2830,Z6788,Z2830,Z2830⟩,⟨Z4108,Z7661,Z4108,Z4108⟩⟩,⟨⟨(R u118 Z1134 118),Z5030,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1965,(R (R Z5599 u90 90) u93 93),Z1965,Z1965⟩,⟨(R u122 Z3093 122),(R Z6949 u70 70),(R u122 Z3093 122),(R u122 Z3093 122)⟩,(R Z4470 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4588,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1167,(R Z5193 u79 79),Z1167,Z1167⟩,⟨Z2049,(R Z5629 u90 90),Z2049,Z2049⟩,⟨Z3282,(R (R Z7000 u70 70) u128 128),Z3282,Z3282⟩⟩,⟨⟨Z309,Z4805,Z309,Z309⟩,⟨Z1388,(R Z5274 u79 79),Z1388,Z1388⟩,⟨(R u43 Z2252 43),(R (R Z5738 u48 48) u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3602,(R Z7425 u94 94),Z3602,Z3602⟩⟩,⟨⟨(R Z616 u80 80),Z4883,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1542 u14 14) u62 62),Z5386,(R (R Z1542 u14 14) u62 62),(R (R Z1542 u14 14) u62 62)⟩,⟨Z2649,(R Z5831 u48 48),Z2649,Z2649⟩,⟨Z3864,(R Z7569 u94 94),Z3864,Z3864⟩⟩,⟨⟨Z1017,(R Z4979 u90 90),Z1017,Z1017⟩,⟨(R Z1782 u114 114),Z5505,(R Z1782 u114 114),(R Z1782 u114 114)⟩,⟨(R Z2863 u54 54),Z6823,(R Z2863 u54 54),(R Z2863 u54 54)⟩,⟨(R Z4240 u79 79),(R Z7726 u128 128),(R Z4240 u79 79),(R Z4240 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4736,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1213,(R Z5215 u79 79),Z1213,Z1213⟩,⟨Z2082,(R (R Z5658 u48 48) u93 93),Z2082,Z2082⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩,⟨⟨(R u16 Z358 16),(R Z4825 u87 87),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1415,(R (R Z5298 u48 48) u79 79),Z1415,Z1415⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5760,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3656,(R Z7453 u94 94),Z3656,Z3656⟩⟩,⟨⟨Z883,(R Z4922 u79 79),Z883,Z883⟩,⟨Z1586,Z5414,Z1586,Z1586⟩,⟨(R Z2678 u114 114),Z5857,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨(R Z3996 u87 87),(R Z7600 u94 94),(R Z3996 u87 87),(R Z3996 u87 87)⟩⟩,⟨⟨Z1033,Z4998,Z1033,Z1033⟩,⟨Z1853,(R Z5543 u87 87),Z1853,Z1853⟩,⟨(R u122 (R u113 Z2928 113) 122),(R (R Z6855 u94 94) u128 128),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩,⟨(R Z4328 u93 93),(R Z7770 u94 94),(R Z4328 u93 93),(R Z4328 u93 93)⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4770 u79 79) u87 87),Z173,Z173⟩,⟨Z1243,(R (R Z5235 u79 79) u90 90),Z1243,Z1243⟩,⟨Z2099,Z5689,Z2099,Z2099⟩,⟨Z3488,(R Z7136 u128 128),Z3488,Z3488⟩⟩,⟨⟨Z385,Z4845,Z385,Z385⟩,⟨Z1431,Z5326,Z1431,Z1431⟩,⟨(R u113 Z2512 113),(R Z5779 u48 48),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3716,Z7491,Z3716,Z3716⟩⟩,⟨⟨Z959,Z4940,Z959,Z959⟩,⟨(R u16 Z1628 16),(R Z5461 u93 93),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2795,Z6736,Z2795,Z2795⟩,⟨(R Z4054 u79 79),(R Z7643 u94 94),(R Z4054 u79 79),(R Z4054 u79 79)⟩⟩,⟨⟨Z1096,(R Z5016 u48 48),Z1096,Z1096⟩,⟨Z1884,(R Z5574 u87 87),Z1884,Z1884⟩,⟨(R u107 Z3044 107),(R Z6933 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩,⟨(R Z4406 u87 87),Z7803,(R Z4406 u87 87),(R Z4406 u87 87)⟩⟩⟩,⟨⟨⟨Z190,Z4787,Z190,Z190⟩,⟨(R (R (R Z1301 u73 73) u90 90) u93 93),(R Z5257 u79 79),(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,⟨(R u43 Z2223 43),(R Z5711 u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3543,Z7401,Z3543,Z3543⟩⟩,⟨⟨(R u43 Z522 43),Z4864,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1463 u90 90),Z5357,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u49 Z2588 49),Z5806,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3800,Z7525,Z3800,Z3800⟩⟩,⟨⟨Z996,Z4958,Z996,Z996⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(R Z5483 u48 48),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R Z2837 u87 87),Z6796,(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨(R Z4194 u79 79),(R Z7681 u128 128),(R Z4194 u79 79),(R Z4194 u79 79)⟩⟩,⟨⟨Z1151,Z5035,Z1151,Z1151⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R Z5607 u90 90) u93 93),(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,⟨(R u45 Z3121 45),(R Z6961 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩,Z4502⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32564 ok32564)
