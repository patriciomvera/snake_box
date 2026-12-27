import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s34988 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662515) (lf 8781695112063214223410) (lf 57349)) (node (lf 1302559) (lf 9371702673355143708688) (lf 1302559) (lf 1302559)) (node (lf 12550758555) (lf 112163608428616) (lf 12550758555) (lf 12550758555)) (node (lf 1827033) (lf 9002947933666353479692) (lf 1827033) (lf 1827033))) (node (node (lf 110510650499207) (lf 17114718399) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128487) (lf 116558433779736) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953526449) (lf 122606956314666) (lf 12953526449) (lf 12953526449)) (node (lf 14832804045) (lf 9002839851673342902292) (lf 14832804045) (lf 14832804045))) (node (node (lf 927828394321764490) (lf 3326245) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 59926403915789) (lf 8265006128515753967656) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 1062965523690389572) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 1071971071261786192) (lf 16040911047) (lf 16040911047))) (node (node (lf 954846693886673028) (lf 3375457) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825623077) (lf 131955220676686) (lf 3825623077) (lf 3825623077)) (node (lf 53331750395977) (lf 720657313635139596) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 9002812839971183280166) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 4630585349) (lf 2023543) (lf 9003074058645175894072) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 8855301925681393827856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 131955220676686) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 6789167509130851991566) (lf 5973385241) (lf 5973385241))) (node (node (lf 7379454317793767399556) (lf 139654084690112) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92919941079177) (lf 102265185058846) (lf 92919941079177) (lf 92919941079177)) (node (lf 954875284611965060) (lf 950356289404665892) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1585320401457348688) (lf 1098968479770247204) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10035389090457605750796) (lf 3195187) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 15906218149) (lf 138550008840236) (lf 15906218149) (lf 15906218149)) (node (lf 112713566560397) (lf 6272559592575707807752) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388457) (lf 7010528450110397169700) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12282159239) (lf 3342697) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091763) (lf 105565330604086) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 882793497290637324) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 9002803834970951778346) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 13221798021) (lf 16980599019) (lf 13221798021) (lf 13221798021)) (node (lf 1008911880453030032) (lf 139647641436176) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 140200686117047) (lf 1004392885984198664) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007691) (lf 1044923084413141012) (lf 1007691) (lf 1007691))) (node (node (lf 1140957195) (lf 3326217) (lf 1140957195) (lf 1140957195)) (node (lf 128104984289417) (lf 7822284265248361283614) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120437257) (lf 1004399485067329574) (lf 44535120437257) (lf 44535120437257)) (node (lf 133056612319460) (lf 1062942981286101034) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 97317584773261) (lf 3440961) (lf 97317584773261) (lf 97317584773261)) (node (lf 11216124826914660876304) (lf 112162400469046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8707854109071898083468) (lf 6125057697579801018376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 7674647265562168016932) (lf 15906726091) (lf 15906726091))) (node (node (lf 119307817394325) (lf 3375485) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076626847213796245654) (lf 9298077849736501100602) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609906933904) (lf 8560036924712169029644) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856716849) (lf 9003074050948594499626) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 13356032135) (lf 16980549869) (lf 13356032135) (lf 13356032135)) (node (lf 100616656707719) (lf 1245208) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926222979120) (lf 122606285127700) (lf 175926222979120) (lf 175926222979120)) (node (lf 1663131) (lf 6789167512429386874900) (lf 1663131) (lf 1663131))) (node (node (lf 918828891648401546) (lf 3522841) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 129204227498123) (lf 94569274638376) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107668971721) (lf 1098994319367241776) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 1098976176351641650) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403094675) (lf 3359055) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564863632) (lf 113262583201856) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8781650092566125297862) (lf 8560081958509419560968) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824868412175078228012) (lf 9002947946860493013028) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 221203) (lf 7822104113566684741648) (lf 221203) (lf 221203)) (node (lf 106115288604825) (lf 8265060184905422045248) (lf 106115288604825) (lf 106115288604825)) (node (lf 134704470204565) (lf 6789203536828359393292) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 9002947953457562779696) (lf 132507191877809) (lf 132507191877809))))) (node (node (node (node (lf 1161938600137375748) (lf 2007157) (lf 9002866893062316474424) (lf 1161938600137375748)) (node (lf 10551960982613777367054) (lf 94567664025616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138001260109995) (lf 131954818023496) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728711) (lf 9003074034455920082956) (lf 1728711) (lf 1728711))) (node (node (lf 92918464454789) (lf 17114833089) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061861) (lf 9298239960631389061144) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953940561512800755716) (lf 122607895838776) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 794719) (lf 9003074038853966594068) (lf 794719) (lf 794719))) (node (node (lf 9346855575561) (lf 3260711) (lf 9346855575561) (lf 9346855575561)) (node (lf 11611234469) (lf 7822320299542938452008) (lf 11611234469) (lf 11611234469)) (node (lf 59928820162629) (lf 1099008065611399276) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 1099005863165591656) (lf 1908841) (lf 1908841))) (node (node (lf 1677910035) (lf 3490145) (lf 1677910035) (lf 1677910035)) (node (lf 7852154917) (lf 1736788) (lf 7852154917) (lf 7852154917)) (node (lf 53331750395921) (lf 6567707499954620760076) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007367613317292) (lf 9002839861568947552294) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 2483200005) (lf 17114783987) (lf 9003083092232709718120) (lf 2483200005)) (node (lf 106113677910161) (lf 7822320286348798918672) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356211743) (lf 123159530176596) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272277) (lf 7674674275065304383502) (lf 15101272277) (lf 15101272277))) (node (node (lf 2885804043) (lf 3195139) (lf 2885804043) (lf 2885804043)) (node (lf 128104984289447) (lf 123155906297886) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 950360687451242532) (lf 1630279) (lf 1630279)) (node (lf 15101206689) (lf 828753601639153702) (lf 15101206689) (lf 15101206689))) (node (node (lf 88520417992845) (lf 3359031) (lf 88520417992845) (lf 88520417992845)) (node (lf 1450033) (lf 7822320301741961707564) (lf 1450033) (lf 1450033)) (node (lf 130306960662733) (lf 9002677715489687502856) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080992019110461608) (lf 6567833613938326896676) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10330428896601853558792) (lf 3309933) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015777091751) (lf 9298077847537477845046) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178595473) (lf 1098966279404814348) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 9002812842170206535722) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 1543577607) (lf 17114816699) (lf 1543577607) (lf 1543577607)) (node (lf 125905692598437) (lf 7084306412609045069848) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551866527) (lf 1004403881100640264) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827037) (lf 6272631656766815633428) (lf 1827037) (lf 1827037))) (node (node (lf 5167521805) (lf 3326221) (lf 5167521805) (lf 5167521805)) (node (lf 8560081976655523119240) (lf 8855355976573503766558) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135164195684672269221896) (lf 950357389318963242) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 855780696961564720) (lf 7047258181) (lf 7047258181))) (node (node (lf 114909770817673) (lf 3547567) (lf 114909770817673) (lf 114909770817673)) (node (lf 106114751766697) (lf 1490998) (lf 106114751766697) (lf 106114751766697)) (node (lf 100948774286038799349235726) (lf 7674584199774221926408) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 9002812838871671652388) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715631349897) (lf 3473789) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543159) (lf 123157785346106) (lf 4362543159) (lf 4362543159)) (node (lf 1990867) (lf 6567806579146423091212) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 8707664940288851722288) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 22541666230281) (lf 16980549869) (lf 22541666230281) (lf 22541666230281)) (node (lf 100066833784966) (lf 102264782405656) (lf 100066833784966) (lf 100066833784966)) (node (lf 1581247) (lf 950360686377500692) (lf 1581247) (lf 1581247)) (node (lf 6510321741) (lf 6789194534027151147028) (lf 6510321741) (lf 6510321741))) (node (node (lf 43432789811215) (lf 3473693) (lf 43432789811215) (lf 43432789811215)) (node (lf 1053944578930204810) (lf 105564391079976) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8560226109437932765320) (lf 1044951123972915250) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 1062950677867495480) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 3211601) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1572928) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092016033906830) (lf 8560117987306438590472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639725) (lf 6567806593440074252326) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671579283) (lf 9297843639466133225488) (lf 10671579283) (lf 10671579283)) (node (lf 105565532782744) (lf 8265069192104676802624) (lf 105565532782744) (lf 105565532782744)) (node (lf 9002984002601856041108) (lf 8781451896792614846476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175177937) (lf 9003083061446384140336) (lf 16175177937) (lf 16175177937))))) (node (node (node (node (lf 1138823) (lf 7852564565) (lf 8560226100085774745656) (lf 1138823)) (node (lf 105014166282391) (lf 123154966773776) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980074669) (lf 9298086866831360507980) (lf 16980074669) (lf 16980074669)) (node (lf 1826967) (lf 765699907113009166) (lf 1826967) (lf 1826967))) (node (node (lf 110511187435657) (lf 16980517089) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999397) (lf 6862945487022662680606) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 129756533358700) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 801730904363253796) (lf 1843423) (lf 1843423))) (node (node (lf 44531361898505) (lf 3195179) (lf 44531361898505) (lf 44531361898505)) (node (lf 15906218155) (lf 113260972589096) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947140) (lf 6789032397843495747592) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807456308923179341512744) (lf 6567788577942053109796) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893331) (lf 3195235) (lf 10268893331) (lf 10268893331)) (node (lf 7852204053) (lf 1966192) (lf 7852204053) (lf 7852204053)) (node (lf 62127843385361) (lf 8707529812508821061644) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438324303) (lf 9003056034351061729318) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 10000343173) (lf 16577781943) (lf 10000343173) (lf 10000343173)) (node (lf 123705863905425) (lf 112159850332176) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216705591) (lf 138553498501216) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272217) (lf 738678309751390228) (lf 15101272217) (lf 15101272217))) (node (node (lf 13624254603) (lf 3293443) (lf 13624254603) (lf 13624254603)) (node (lf 101716705222821) (lf 139648580960286) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503794375) (lf 1004417077119418404) (lf 15503794375) (lf 15503794375)) (node (lf 876647) (lf 1098969579281874982) (lf 876647) (lf 876647))) (node (node (lf 97316511015049) (lf 3359035) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416605713) (lf 112161729380396) (lf 35737416605713) (lf 35737416605713)) (node (lf 121509793800333) (lf 792721504474628104) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992018976014504) (lf 7674638258362913259556) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10330573028832560971784) (lf 3342703) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015642841255) (lf 123157516910646) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353741) (lf 6789140486433576091660) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788341966) (lf 8707691958588081111082) (lf 1144046262788341966) (lf 1144046262788341966)))) (node (node (node (lf 9597689991) (lf 14020088513050675347548) (lf 9597689991) (lf 9597689991)) (node (lf 1026915284316102788) (lf 94568200896536) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 9371810785588751548574) (lf 1044957718224109576) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810587) (lf 7010501419716539875348) (lf 1810587) (lf 1810587))) (node (node (lf 95117487743115) (lf 3375377) (lf 95117487743115) (lf 95117487743115)) (node (lf 1400875) (lf 116558836432926) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 1044951123436044330) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 1062946279820984368) (lf 7315693605) (lf 7315693605))) (node (node (lf 7674566190327676371080) (lf 3293509) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 132503030833297) (lf 113262180548666) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405666967755) (lf 6789149491433807593480) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 8707691955289546227748) (lf 1941613) (lf 1941613))) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 139650460008506) (lf 4362543145) (lf 4362543145)) (node (lf 64327135043605) (lf 8707628891700623392780) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 7674674293757002055728) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 79790579942186610048679940) (lf 14093884496544902529118) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 126456052375686) (lf 7822320290746845429784) (lf 126456052375686) (lf 126456052375686)) (node (lf 12953575585) (lf 1062965520469164052) (lf 12953575585) (lf 12953575585)) (node (lf 8389369941) (lf 6789203541226405904404) (lf 8389369941) (lf 8389369941))) (node (node (lf 87420906365063) (lf 3408159) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055131661) (lf 139649252048936) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 1004407182856798264) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 1062953976402378814) (lf 7449944167) (lf 7449944167))) (node (node (lf 5704458261) (lf 3424597) (lf 5704458261) (lf 5704458261)) (node (lf 102816619585683) (lf 131954818023496) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434573) (lf 7674728314962298044424) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823917) (lf 6567833615037838524454) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12550627467) (lf 9371657637358869921808) (lf 12550627467) (lf 12550627467)) (node (lf 11585104749883086422042) (lf 116561118134336) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 729111) (lf 8560117989505461846028) (lf 729111) (lf 729111)) (node (lf 16175145137) (lf 9002839868166017318962) (lf 16175145137) (lf 16175145137))))) (node (node (node (node (lf 1089541) (lf 138554908754132) (lf 8707908139066776682552) (lf 1089541)) (node (lf 8191075032088930599054) (lf 102264245534736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16913006778) (lf 131955086458956) (lf 16913006778) (lf 16913006778)) (node (lf 9076798002143725928598) (lf 936836692953399310) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 7379382255801213173892) (lf 139654890127584) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 9371702681051725103134) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 134155385176180) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 936838893184614436) (lf 1843297) (lf 1843297))) (node (node (lf 44533509398541) (lf 3178801) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879686285) (lf 138549740404776) (lf 11879686285) (lf 11879686285)) (node (lf 114912724082885) (lf 720654014831771656) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404873) (lf 9002758795676143108132) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671546515) (lf 3178857) (lf 10671546515) (lf 10671546515)) (node (lf 31339772796967) (lf 102266795671606) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 765699906978791436) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503521126143666995278) (lf 7010555475006696325162) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 11074117765) (lf 8389615675) (lf 11074117765) (lf 11074117765)) (node (lf 1008894837821472912) (lf 116557896908816) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691405495) (lf 139654889193596) (lf 106115691405495) (lf 106115691405495)) (node (lf 761931) (lf 801728704534691860) (lf 761931) (lf 761931))) (node (node (lf 11476885643) (lf 3178761) (lf 11476885643) (lf 11476885643)) (node (lf 128105521160357) (lf 9371765731446508404766) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503777927) (lf 1071979317867429924) (lf 15503777927) (lf 15503777927)) (node (lf 1990885) (lf 855777398426681386) (lf 1990885) (lf 1990885))) (node (node (lf 114910844559503) (lf 3162431) (lf 114910844559503) (lf 114910844559503)) (node (lf 62126769446953) (lf 131952938975276) (lf 62126769446953) (lf 62126769446953)) (node (lf 8117504253868195217548) (lf 936836692550746120) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742763) (lf 9002803831672416895012) (lf 7315742763) (lf 7315742763))) (node (node (lf 88520954929289) (lf 3252619) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322663) (lf 105565599039546) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085524113) (lf 9002749775282748817420) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946257) (lf 8707746001783609655338) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 10134610055) (lf 1711436585663037532) (lf 10134610055) (lf 10134610055)) (node (lf 1324087979945549830) (lf 102264782405656) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 35738356228145) (lf 950352989259120652) (lf 35738356228145) (lf 35738356228145)) (node (lf 1728715) (lf 9002749779680795328532) (lf 1728715) (lf 1728715))) (node (node (lf 112711552868493) (lf 3522833) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994736881380184383498) (lf 9298239963929923944478) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 128107132035269) (lf 1004403883784994864) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 855781796473192498) (lf 15906709733) (lf 15906709733))) (node (node (lf 7674638256168252833928) (lf 3375437) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607889) (lf 138550948364346) (lf 132504104607889) (lf 132504104607889)) (node (lf 131405532717255) (lf 7674611221371986198536) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792233005) (lf 8707718976887310499876) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7969822190145161576584) (lf 83572547584016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11511056563710617518104) (lf 8265042170506912530496) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 119311307415701) (lf 7231916387398939181068) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 8707718983484380266544) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 79791760605869320014209030) (lf 17114816751) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 8855355973274968883224) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953460897) (lf 90170691674148) (lf 12953460897) (lf 12953460897)) (node (lf 1024093) (lf 9002812830075578630164) (lf 1024093) (lf 1024093))) (node (node (lf 113810124955783) (lf 3178789) (lf 113810124955783) (lf 113810124955783)) (node (lf 59926403964941) (lf 9371783751342576058408) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 1098994319904112696) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 1044942876427747396) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235077) (lf 3539287) (lf 117108257235077) (lf 117108257235077)) (node (lf 102266796662930) (lf 116561923440716) (lf 102266796662930) (lf 102266796662930)) (node (lf 44535523123217) (lf 9002947931467330224136) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590573) (lf 9002803832771928522790) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 156136825372692) (lf 7822176171160722800656) (lf 156136825372692) (lf 156136825372692)) (node (lf 16845889723) (lf 131954281152576) (lf 16845889723) (lf 16845889723)) (node (lf 581655) (lf 7674701295563557027852) (lf 581655) (lf 581655)) (node (lf 1990771) (lf 9002893911361545863218) (lf 1990771) (lf 1990771)))))) (node (node (node (node (node (lf 90117) (lf 16577880243) (lf 9003056040948131495986) (lf 90117)) (node (lf 10551960965571011592206) (lf 7379472327789397770256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16845856939) (lf 113263120072776) (lf 16845856939) (lf 16845856939)) (node (lf 1777863) (lf 8707908114877520871436) (lf 1777863) (lf 1777863))) (node (node (lf 92919001325703) (lf 9408965512754617893054) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174537) (lf 8855446045267516456984) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953460897) (lf 122607358967856) (lf 12953460897) (lf 12953460897)) (node (lf 16980353237) (lf 7674701299961603538964) (lf 16980353237) (lf 16980353237))) (node (node (lf 927828394321764486) (lf 3162407) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879686315) (lf 8855301938875533361192) (lf 11879686315) (lf 11879686315)) (node (lf 1053955576194228362) (lf 1071972723750453328) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040911015) (lf 1098992669026058320) (lf 16040911015) (lf 16040911015))) (node (node (lf 116558232961156) (lf 3408225) (lf 116558232961156) (lf 116558232961156)) (node (lf 3825623061) (lf 1687630) (lf 3825623061) (lf 3825623061)) (node (lf 62127843418185) (lf 6051198665889813790732) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 7674674288259443916838) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1409392645) (lf 8523800691) (lf 9002947961154144174142) (lf 1409392645)) (node (lf 88521357598865) (lf 105562780467216) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738356244535) (lf 9298239990318203011150) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288969) (lf 7674611224670521081870) (lf 6510288969) (lf 6510288969))) (node (node (lf 1138699) (lf 138554573062336) (lf 1138699) (lf 1138699)) (node (lf 128104447402149) (lf 105563719991326) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026932878649892996) (lf 1004399484933111844) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1585320401457315920) (lf 765703206855852070) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10035389090457605750792) (lf 3227955) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 130303739076749) (lf 100067101294636) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 6567707497755597504520) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108474212521) (lf 7674611236765148987428) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6715326495144419672198) (lf 3178861) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 9371810780636921724982) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595529) (lf 936836692819181580) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 6789203553321033809962) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 7231862348606289805445) (lf 16980598971) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 86871619387416) (lf 1351717) (lf 1351717)) (node (lf 140200686117023) (lf 1004393985495842824) (lf 140200686117023) (lf 140200686117023)) (node (lf 614427) (lf 1062937482922655764) (lf 614427) (lf 614427))) (node (node (lf 42332338626571) (lf 3178765) (lf 42332338626571) (lf 42332338626571)) (node (lf 128105521160329) (lf 105563719991326) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 1004403883113906214) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 1098971778305130538) (lf 1876069) (lf 1876069))) (node (node (lf 114909770817677) (lf 3473729) (lf 114909770817677) (lf 114909770817677)) (node (lf 11216124835161333661712) (lf 113261912113206) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1695823) (lf 6493992579054663139336) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 8560090981101837107236) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715094446217) (lf 3391869) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 113262180548666) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609772716176) (lf 8707610877302113878028) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722695761) (lf 6789203556619568693296) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 7305658333200028598407) (lf 2072821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875314855) (lf 138548666662936) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575609) (lf 950349691261059092) (lf 12953575609) (lf 12953575609)) (node (lf 2056347) (lf 8707628896098669903892) (lf 2056347) (lf 2056347))) (node (node (lf 918828891447050372) (lf 3375389) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102266125508746) (lf 94569274638376) (lf 102266125508746) (lf 102266125508746)) (node (lf 128107668906121) (lf 950360688390766642) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676933) (lf 882806692772347960) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 3408207) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564830864) (lf 116561118134336) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8191291231262545068174) (lf 7674647250169005228040) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 9003074047650059616292) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 221195) (lf 8264825971336519286800) (lf 221195) (lf 221195)) (node (lf 864792845495894168) (lf 8855355995265201438784) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002018649834406084) (lf 7674647252368028483596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177961) (lf 8707908134668730171440) (lf 16175177961) (lf 16175177961))))) (node (node (node (node (lf 1106053) (lf 8389566579) (lf 7674728341350577111096) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 105562780467216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227823600260169882) (lf 138551887888456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023635) (lf 9003083041655174840332) (lf 2023635) (lf 2023635))) (node (node (lf 92919001325701) (lf 17114734817) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940565910847266820) (lf 116011228725310) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 778319) (lf 747687708834709540) (lf 778319) (lf 778319))) (node (node (lf 26939175854093) (lf 3309863) (lf 26939175854093) (lf 26939175854093)) (node (lf 95119232770189) (lf 109962437656616) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 5460866824533992112136) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 1071986464424575084) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080579607) (lf 3514795) (lf 2080579607) (lf 2080579607)) (node (lf 7852154901) (lf 139652204838996) (lf 7852154901) (lf 7852154901)) (node (lf 62127843418129) (lf 6789068428839538032652) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 8560172046994641551398) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630683653) (lf 16577880247) (lf 4630683653) (lf 4630683653)) (node (lf 123705863954577) (lf 8265042144118633463824) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823350956087) (lf 131955623329876) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368585) (lf 8781587005880947834894) (lf 14564368585) (lf 14564368585))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335497) (lf 131951999451166) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302198343) (lf 1004403882979688484) (lf 5302198343) (lf 5302198343)) (node (lf 8302034753247350751392) (lf 855775199403425830) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 97316511015053) (lf 3408183) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416605737) (lf 109962706092076) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510062301325) (lf 738678308946083848) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855486620552901755048) (lf 6789194542823244169252) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10330573011789929414664) (lf 3342701) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505339063) (lf 113261912113206) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 6272631652368769122316) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374758) (lf 7231952432688632627242) (lf 1144046262788374758) (lf 1144046262788374758)))) (node (node (node (lf 2617319431) (lf 16846315707) (lf 2617319431) (lf 2617319431)) (node (lf 125905424130181) (lf 7527028270378879615000) (lf 125905424130181) (lf 125905424130181)) (node (lf 140200551833759) (lf 950373879711924232) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810643) (lf 6493992585651732906004) (lf 1810643) (lf 1810643))) (node (node (lf 42334217707533) (lf 3211535) (lf 42334217707533) (lf 42334217707533)) (node (lf 8560118005452542083208) (lf 112160789856286) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877768) (lf 950360687853895722) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 882802294725836848) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559497) (lf 3178821) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318390276241) (lf 139650191573046) (lf 97318390276241) (lf 97318390276241)) (node (lf 100949364644900102929465358) (lf 8560027915313891016712) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 7010591500505180471332) (lf 16846250155) (lf 16846250155))) (node (node (lf 119307817394313) (lf 3506557) (lf 119307817394313) (lf 119307817394313)) (node (lf 3825655849) (lf 131953878499386) (lf 3825655849) (lf 3825655849)) (node (lf 1728659) (lf 6789167508031340363788) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 8781451916583824146480) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 40133852274697) (lf 16980549853) (lf 40133852274697) (lf 40133852274697)) (node (lf 126456052383911) (lf 7379562404179991855128) (lf 126456052383911) (lf 126456052383911)) (node (lf 106115691389105) (lf 950367283447365652) (lf 106115691389105) (lf 106115691389105)) (node (lf 8389402717) (lf 7674638249566820237332) (lf 8389402717) (lf 8389402717))) (node (node (lf 9961593089371192508422) (lf 3490077) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 128655344099466) (lf 123156577386536) (lf 128655344099466) (lf 128655344099466)) (node (lf 8560262138234951729288) (lf 1044957721042681906) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 1071957877122252856) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 3244369) (lf 1220629) (lf 1220629)) (node (lf 7717969971) (lf 139650862661696) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 8707691939896383438856) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 6789167522324991524902) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671579275) (lf 6715326490739862650896) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 8855365002464456196160) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 9002812825677532119052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177905) (lf 7010591508201761865778) (lf 16175177905) (lf 16175177905))))) (node (node (node (node (lf 1204359) (lf 139104664576213) (lf 8707800052675719594040) (lf 1204359)) (node (lf 105014166282383) (lf 131951059927056) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980123821) (lf 116561923440716) (lf 16980123821) (lf 16980123821)) (node (lf 2023623) (lf 792721504877281294) (lf 2023623) (lf 2023623))) (node (node (lf 110512261177481) (lf 16980517057) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112224777) (lf 7084306415907579953182) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 129757338665068) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827023) (lf 828752502127525924) (lf 1827023) (lf 1827023))) (node (node (lf 44533509398543) (lf 3244331) (lf 44533509398543) (lf 44533509398543)) (node (lf 130303739125901) (lf 116559507521576) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 7674476113383164837896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282128667113555558440) (lf 6789149506826970382372) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671562903) (lf 3228003) (lf 10671562903) (lf 10671562903)) (node (lf 7852040213) (lf 2064508) (lf 7852040213) (lf 7852040213)) (node (lf 62128917192721) (lf 9002677717688710758412) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438291535) (lf 9003083055948826001446) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 11074084997) (lf 1144050111280365750) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454617) (lf 9298077826646756917264) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823216705567) (lf 139653010145376) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564270233) (lf 747685509006147604) (lf 14564270233) (lf 14564270233))) (node (node (lf 10403045515) (lf 3326211) (lf 10403045515) (lf 10403045515)) (node (lf 97318121808009) (lf 6863008537417445982238) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 1044951123033391140) (lf 13490512007) (lf 13490512007)) (node (lf 1594336947366314084) (lf 792727003643379754) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 114908697059465) (lf 3391803) (lf 114908697059465) (lf 114908697059465)) (node (lf 62126769446957) (lf 113261241024556) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886822541) (lf 828750301493657608) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 8560081973902582349860) (lf 1925227) (lf 1925227))) (node (node (lf 88520954929301) (lf 3408241) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841239) (lf 138550679928886) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556881) (lf 7231862344203410636812) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983758) (lf 9002839863767970807850) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 10134560903) (lf 1711436586065756268) (lf 10134560903) (lf 10134560903)) (node (lf 125355601207428) (lf 7379472332187444281368) (lf 125355601207428) (lf 125355601207428)) (node (lf 1144019871287689374) (lf 950340894631034892) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1827019) (lf 7231862348601457147924) (lf 1827019) (lf 1827019))) (node (node (lf 112709673787531) (lf 3408145) (lf 112709673787531) (lf 112709673787531)) (node (lf 1342104577746755594) (lf 123155906297886) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 110514274869385) (lf 1062965521945559082) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 1071953479075741744) (lf 7852564549) (lf 7852564549))) (node (node (lf 7674638247921714299016) (lf 3342661) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751733905) (lf 123157785346106) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858300559) (lf 7674593206973476683784) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 8781478931584518651940) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7969714099905612644488) (lf 3408255) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543129) (lf 7527172407557188288576) (lf 4362543129) (lf 4362543129)) (node (lf 102762089264516544363790356) (lf 9002776796880513089548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 8560118009296671146032) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 79791760533807327459983364) (lf 14093884496544902398014) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 109961363914776) (lf 1384489) (lf 1384489)) (node (lf 12953526449) (lf 1098994317488193556) (lf 12953526449) (lf 12953526449)) (node (lf 761941) (lf 7010564470111323176980) (lf 761941) (lf 761941))) (node (node (lf 113809185431687) (lf 3473695) (lf 113809185431687) (lf 113809185431687)) (node (lf 59926672416811) (lf 100066832859176) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 1044957721445335096) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 1071961175657136190) (lf 7047274535) (lf 7047274535))) (node (node (lf 5704458261) (lf 3473749) (lf 5704458261) (lf 5704458261)) (node (lf 133603213631667) (lf 1638472) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523155985) (lf 8560226073697495678984) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091597) (lf 6789194543922755797030) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 837756402512576650) (lf 7084306408210998558736) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819325107) (lf 9371900858127027437632) (lf 12819325107) (lf 12819325107)) (node (lf 974931) (lf 8707691942095406694412) (lf 974931) (lf 974931)) (node (lf 132506789224625) (lf 7674701316454277955634) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 872488965) (lf 134706416615636) (lf 8781695115361749106744) (lf 872488965)) (node (lf 8191210140627843104918) (lf 7379562399781945344016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138551351525548) (lf 138552156323916) (lf 138551351525548) (lf 138551351525548)) (node (lf 1777753) (lf 1098966279539032078) (lf 1777753) (lf 1777753))) (node (node (lf 7379454313395251101828) (lf 139654890127552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 7527046288075924013086) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 1004393987374891044) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 1044925284241702948) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44533509398537) (lf 3211569) (lf 44533509398537) (lf 44533509398537)) (node (lf 15906250925) (lf 139649252048936) (lf 15906250925) (lf 15906250925)) (node (lf 130306155323595) (lf 7674485120582419595272) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404841) (lf 6494019616045590200356) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12282159251) (lf 3211625) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930791) (lf 9371783759039157452854) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573325) (lf 792721504743063564) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735787) (lf 7231916403891613597738) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 13221601413) (lf 8523833403) (lf 13221601413) (lf 13221601413)) (node (lf 1008911880453079192) (lf 131951059927056) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691405471) (lf 950340894362599432) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007709) (lf 828750302298963988) (lf 1007709) (lf 1007709))) (node (node (lf 13624500363) (lf 3211529) (lf 13624500363) (lf 13624500363)) (node (lf 128104447385737) (lf 7084387480700872769566) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035941177416278150) (lf 1098994318561935396) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1925351) (lf 882798996190953514) (lf 1925351) (lf 1925351))) (node (node (lf 88520417976457) (lf 3350935) (lf 88520417976457) (lf 88520417976457)) (node (lf 62126769446929) (lf 139649520484396) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707800064226900869260) (lf 1044923083607834632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960491) (lf 6789203550022498926628) (lf 7449960491) (lf 7449960491))) (node (node (lf 101715631349911) (lf 3449251) (lf 101715631349911) (lf 101715631349911)) (node (lf 7010591510958326464662) (lf 9371810782835944980538) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178546321) (lf 6272640659568023879692) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946225) (lf 9002947950159027896362) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 11208351879) (lf 2072827) (lf 11208351879) (lf 11208351879)) (node (lf 1324114369164148775) (lf 105563317338136) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1441187619047669808) (lf 950352989393338382) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056403) (lf 6789149498030877360148) (lf 2056403) (lf 2056403))) (node (node (lf 774698310208405636) (lf 3375385) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1342130966965346314) (lf 138549069316126) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 114912455598217) (lf 1004407182319927344) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 936846589766008882) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 3391821) (lf 1204243) (lf 1204243)) (node (lf 864788446778294416) (lf 139650460008506) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 113813078204559) (lf 8707628889501600137224) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623630630988) (lf 9002866882067200196644) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7969822190145161560200) (lf 7084234350616960499728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288719529) (lf 8855337980866691924032) (lf 106115288719529) (lf 106115288719529)) (node (lf 134704738771093) (lf 8560081960708442816524) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074417) (lf 8560172052492199690288) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 79791760605869320014209028) (lf 17114816703) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 112160387203096) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581233) (lf 122606553661476) (lf 1581233) (lf 1581233)) (node (lf 15101305045) (lf 7010591491709087449108) (lf 15101305045) (lf 15101305045))) (node (node (lf 711647915559436422) (lf 3195173) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941055082509) (lf 7379562412976084877352) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 1099000916973879352) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 1062957274937262148) (lf 16577798375) (lf 16577798375))) (node (node (lf 83572884127876) (lf 3359067) (lf 83572884127876) (lf 83572884127876)) (node (lf 133053390700723) (lf 131955086458956) (lf 133053390700723) (lf 133053390700723)) (node (lf 62128917192783) (lf 9003056017858387312648) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307497500845) (lf 6789203551122010554406) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 156136825372684) (lf 8264898028930557345808) (lf 156136825372684) (lf 156136825372684)) (node (lf 12550824107) (lf 7822338331533634011208) (lf 12550824107) (lf 12550824107)) (node (lf 974871) (lf 8560172032700990390284) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 8560226096787239862322) (lf 7852679219) (lf 7852679219)))))) (node (node (node (node (node (lf 90119) (lf 16846315699) (lf 9003074055346641010738) (lf 90119)) (node (lf 10551960982613777399830) (lf 7527046280379342618640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001528610995) (lf 116561655005256) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023641) (lf 8781695091172493295628) (lf 2023641) (lf 2023641))) (node (node (lf 110511187370119) (lf 17114833137) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999399) (lf 123155503644696) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 116010423418930) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 9002866873271107174420) (lf 16980353229) (lf 16980353229))) (node (node (lf 927828394254614662) (lf 3211559) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318390292621) (lf 105564391079976) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1099005866588143720) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 1062977066146562152) (lf 16577781927) (lf 16577781927))) (node (node (lf 116558434312324) (lf 3440993) (lf 116558434312324) (lf 116558434312324)) (node (lf 7852204083) (lf 123159530176596) (lf 7852204083) (lf 7852204083)) (node (lf 44535388905489) (lf 6272559594774731063308) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368015970476) (lf 8560118003799113007142) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 2483134469) (lf 8523800679) (lf 9003056057440805912656) (lf 2483134469)) (node (lf 106113677910169) (lf 9371810759746200797200) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356244511) (lf 138552290541646) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288921) (lf 8781451897892126474254) (lf 6510288921) (lf 6510288921))) (node (node (lf 1006739467) (lf 3162371) (lf 1006739467) (lf 1006739467)) (node (lf 101716705222823) (lf 109961766567966) (lf 101716705222823) (lf 101716705222823)) (node (lf 1026937276696404100) (lf 950357388916310052) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15101304993) (lf 792724804620124198) (lf 15101304993) (lf 15101304993))) (node (node (lf 10035389090457605734408) (lf 3277107) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 15906218125) (lf 102266124582956) (lf 15906218125) (lf 15906218125)) (node (lf 130306155323589) (lf 6789068426640514777096) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789159081) (lf 8707628904894762926116) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1253401) (lf 3195245) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 109963377180726) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858284177) (lf 1044923083876270092) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773485263) (lf 8560090984400371990570) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1105927) (lf 17114816755) (lf 1105927) (lf 1105927)) (node (lf 10773348923201055662084) (lf 86871619387416) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 105015911309471) (lf 950352988990685192) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007643) (lf 1071944682177413140) (lf 1007643) (lf 1007643))) (node (node (lf 1140957189) (lf 3244301) (lf 1140957189) (lf 1140957189)) (node (lf 6789194545579406164104) (lf 9371810767442782191646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874249) (lf 1044957720237375526) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 801737501433020464) (lf 7315726437) (lf 7315726437))) (node (node (lf 114910844559501) (lf 3506497) (lf 114910844559501) (lf 114910844559501)) (node (lf 11216124835161333628944) (lf 123157516910646) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 61028331806735) (lf 6567779555349635563528) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 8707664933691781955620) (lf 16846282987) (lf 16846282987))) (node (node (lf 119307280490633) (lf 3416479) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 9298086856935755857978) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696403) (lf 9002758782482003574796) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 7674647272159237783600) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1122313) (lf 2072813) (lf 1122313) (lf 1122313)) (node (lf 127004935774343) (lf 139648178307096) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575601) (lf 950352989795991572) (lf 12953575601) (lf 12953575601)) (node (lf 9224371956932425629850) (lf 9002776801278559600660) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918828891648401540) (lf 3391773) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128655344107691) (lf 100066832859176) (lf 128655344107691) (lf 128655344107691)) (node (lf 8560262142083443769540) (lf 1004403883919212594) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 936849888300892216) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 3457359) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827363070096) (lf 123158187999296) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8781650092566125297806) (lf 9002812823478508863496) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873101) (lf 9003083054849314373668) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 483355) (lf 8855121781696298680336) (lf 483355) (lf 483355)) (node (lf 105565532897448) (lf 112163071557696) (lf 105565532897448) (lf 105565532897448)) (node (lf 8117540287063797563540) (lf 8560090967907697573900) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 9003056039848619868208) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 1138821) (lf 8389566565) (lf 8560172056890246201400) (lf 1138821)) (node (lf 88521357615247) (lf 109960827043856) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953542829) (lf 139651399532616) (lf 12953542829) (lf 12953542829)) (node (lf 1728663) (lf 738678309348737038) (lf 1728663) (lf 1728663))) (node (node (lf 110512261111941) (lf 17114734785) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727649128485) (lf 139648178307096) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953940565911115702276) (lf 122608298491966) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1040479) (lf 765702107344224292) (lf 1040479) (lf 1040479))) (node (node (lf 44531361898509) (lf 3326247) (lf 44531361898509) (lf 44531361898509)) (node (lf 130303739125925) (lf 7822338313941447966760) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 720652915320127496) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040712) (lf 1099008062188847212) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3691192343) (lf 3539297) (lf 3691192343) (lf 3691192343)) (node (lf 3825508373) (lf 131956428636256) (lf 3825508373) (lf 3825508373)) (node (lf 62128917192777) (lf 7231790286609372577804) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574827) (lf 8560226090190170095654) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 4630814725) (lf 17114783975) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454623) (lf 109960827043856) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823350956063) (lf 139652204838996) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368537) (lf 9002947934765865107470) (lf 14564368537) (lf 14564368537))) (node (node (lf 10403029131) (lf 3252619) (lf 10403029131) (lf 10403029131)) (node (lf 128105521160359) (lf 1294366) (lf 128105521160359) (lf 128105521160359)) (node (lf 4899528711) (lf 1004407181514620964) (lf 4899528711) (lf 4899528711)) (node (lf 843877) (lf 882796797167697958) (lf 843877) (lf 843877))) (node (node (lf 114908697059469) (lf 3178809) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941055115281) (lf 7822338316140471222316) (lf 26941055115281) (lf 26941055115281)) (node (lf 130306155323533) (lf 747685508200841224) (lf 130306155323533) (lf 130306155323533)) (node (lf 1049465172316979368) (lf 7010555471708161441828) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10330573028832560988180) (lf 3162479) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107859607) (lf 9298086854736732602422) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 6493992581253686394892) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 7674674290458467172394) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 4764803079) (lf 16846250171) (lf 4764803079) (lf 4764803079)) (node (lf 94569275629700) (lf 7822176175558769311768) (lf 94569275629700) (lf 94569275629700)) (node (lf 864796144299327646) (lf 1004417075240370184) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810635) (lf 6567779561946705330196) (lf 1810635) (lf 1810635))) (node (node (lf 5167751181) (lf 3293455) (lf 5167751181) (lf 5167751181)) (node (lf 8560118009301034123400) (lf 9298077834343338311710) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485861384) (lf 950367284923760682) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852630117) (lf 936845490254381104) (lf 7852630117) (lf 7852630117))) (node (node (lf 114910844690577) (lf 3195205) (lf 114910844690577) (lf 114910844690577)) (node (lf 132503030833321) (lf 105565599039546) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929432590) (lf 9002749773083725561864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 7674674287159932289060) (lf 15772246187) (lf 15772246187))) (node (node (lf 119309428072601) (lf 3539325) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825655833) (lf 9298239979323086733370) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 7231889365801174908940) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 9002812845468741419056) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 40134926016521) (lf 16980484317) (lf 40134926016521) (lf 40134926016521)) (node (lf 126455112851590) (lf 7822284261949826400280) (lf 126455112851590) (lf 126455112851590)) (node (lf 106115691323553) (lf 950373880517230612) (lf 106115691323553) (lf 106115691323553)) (node (lf 794717) (lf 8707655917696434176020) (lf 794717) (lf 794717))) (node (node (lf 87420906365067) (lf 3522845) (lf 87420906365067) (lf 87420906365067)) (node (lf 1417261) (lf 1376296) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 1098994319501459506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9003074085041038983332) (lf 1098979474886524984) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5704425491) (lf 3375445) (lf 5704425491) (lf 5704425491)) (node (lf 7718002739) (lf 112163608428616) (lf 7718002739) (lf 7718002739)) (node (lf 44535523156041) (lf 9002839845076273135624) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 8707628905994274553894) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12550660251) (lf 86871082516496) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 113262583201856) (lf 34638576115755) (lf 34638576115755)) (node (lf 729159) (lf 7231952416195958210572) (lf 729159) (lf 729159)) (node (lf 132507057660081) (lf 8560118010396182773810) (lf 132507057660081) (lf 132507057660081))))) (node (node (node (node (lf 1204363) (lf 139104664461525) (lf 8781587028970692018232) (lf 1204363)) (node (lf 105014032031895) (lf 1179664) (lf 105014032031895) (lf 105014032031895)) (node (lf 12886425772) (lf 8855446073854818779212) (lf 12886425772) (lf 12886425772)) (node (lf 1630359) (lf 828750301896310798) (lf 1630359) (lf 1630359))) (node (node (lf 110512261243017) (lf 16980385985) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061833) (lf 7600815249972386922526) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377215173) (lf 130856044986478) (lf 125908377215173) (lf 125908377215173)) (node (lf 2089183) (lf 855774099891798052) (lf 2089183) (lf 2089183))) (node (node (lf 26939175837705) (lf 3309867) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879686309) (lf 123156577386536) (lf 11879686309) (lf 11879686309)) (node (lf 100344827939109294114947084) (lf 8707493781512778776584) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960348811304) (lf 7674593222366639472676) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10268893319) (lf 3309923) (lf 10268893319) (lf 10268893319)) (node (lf 1499191) (lf 2080894) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461298487368) (lf 738678309214519308) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110621361578709332567834702) (lf 6567833617236861780010) (lf 110621361578709332567834702) (lf 110621361578709332567834702)))) (node (node (node (lf 13221568645) (lf 2056315) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454609) (lf 9371864802941729341456) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823216672799) (lf 138554572243056) (lf 69823216672799) (lf 69823216672799)) (node (lf 1008925627771322520) (lf 765699907515662356) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 11476787339) (lf 3350935) (lf 11476787339) (lf 11476787339)) (node (lf 128104984289445) (lf 7084369466302363254814) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503843527) (lf 1044957720103157796) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 801734202898137130) (lf 1892581) (lf 1892581))) (node (node (lf 97317584773263) (lf 3506491) (lf 97317584773263) (lf 97317584773263)) (node (lf 62125695672337) (lf 8855446056262632734764) (lf 62125695672337) (lf 62125695672337)) (node (lf 130306960629901) (lf 855771899257929736) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976939) (lf 8707655926492527198244) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122774184073) (lf 3457393) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322675) (lf 139650191573046) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178579089) (lf 7674584201973245181964) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 8707718980185845383210) (lf 1974385) (lf 1974385)))) (node (node (node (lf 11208302727) (lf 1711436586065756252) (lf 11208302727) (lf 11208302727)) (node (lf 125355869642884) (lf 94568200896536) (lf 125355869642884) (lf 125355869642884)) (node (lf 1144019871287656606) (lf 950349690724188172) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056415) (lf 7674584206371291693076) (lf 2056415) (lf 2056415))) (node (node (lf 95117487743109) (lf 3457297) (lf 95117487743109) (lf 95117487743109)) (node (lf 1342130966965354539) (lf 9298167906335885885470) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 128107132035271) (lf 1071972721200316458) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1098975076840013872) (lf 7852564517) (lf 7852564517))) (node (node (lf 7674638256168252850316) (lf 3408201) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132504104607913) (lf 131953878499386) (lf 132504104607913) (lf 132504104607913)) (node (lf 131405666967751) (lf 8560036922513145774088) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 9002839860469435924516) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7969822190145161576596) (lf 3473791) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825541145) (lf 7600959383852160712768) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400632852) (lf 6567833600744187363340) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 8707691961886615994416) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 79791760605864921497911300) (lf 14093884496544365527102) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 7822338305145354944536) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953526433) (lf 90170691575844) (lf 12953526433) (lf 12953526433)) (node (lf 8389369933) (lf 7674647256766074994708) (lf 8389369933) (lf 8389369933))) (node (node (lf 113810124972175) (lf 3490079) (lf 113810124972175) (lf 113810124972175)) (node (lf 24741897609229) (lf 7084387486198430908456) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181295691) (lf 1062965522885083192) (lf 7181295691) (lf 7181295691)) (node (lf 7449927751) (lf 1098982773421408318) (lf 7449927751) (lf 7449927751))) (node (node (lf 696341) (lf 3490133) (lf 696341) (lf 696341)) (node (lf 133602945163411) (lf 139651399532616) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412361) (lf 8707800026287440527368) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091565) (lf 7674638259462424887334) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 156132396138508) (lf 7527028265980833103888) (lf 156132396138508) (lf 156132396138508)) (node (lf 12819325099) (lf 8855446067257749012544) (lf 12819325099) (lf 12819325099)) (node (lf 778263) (lf 8781478918390379118604) (lf 778263) (lf 778263)) (node (lf 16174948529) (lf 9002866889763781591090) (lf 16174948529) (lf 16174948529))))) (node (node (node (node (lf 1409359877) (lf 1135041812513980628) (lf 9003056044246666379320) (lf 1409359877)) (node (lf 8191210140627843104910) (lf 7527136352371890192400) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16912957612) (lf 139651667968076) (lf 16912957612) (lf 16912957612)) (node (lf 6510288981) (lf 6567779558648170446862) (lf 6510288981) (lf 6510288981))) (node (node (lf 7379454317793297612932) (lf 139654889996480) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 94568603549726) (lf 97318121824421) (lf 97318121824421)) (node (lf 125907840311429) (lf 950352990869733412) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517712) (lf 1062939682751217700) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10035244958226898321416) (lf 3244337) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 720657313366704136) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608430249) (lf 6567806592340562624548) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671546503) (lf 3228009) (lf 10671546503) (lf 10671546503)) (node (lf 34638307680295) (lf 7822284278442500816950) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595533) (lf 801728703997820940) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 8560081977201117233194) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 11074183301) (lf 17114833147) (lf 11074183301) (lf 11074183301)) (node (lf 1008911880453079184) (lf 9298239956233342550032) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117051) (lf 122606285029384) (lf 140200686117051) (lf 140200686117051)) (node (lf 761883) (lf 882793497827508244) (lf 761883) (lf 761883))) (node (node (lf 7453250302387237781643) (lf 3227913) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716705222793) (lf 102265185058846) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 1099000915631702052) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 936842191719497770) (lf 1990887) (lf 1990887))) (node (node (lf 97316510998665) (lf 3375425) (lf 97316510998665) (lf 97316510998665)) (node (lf 11215908654132547092496) (lf 102266795671606) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8707854109071898132620) (lf 1062937482117349384) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 7010564478907416199204) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 109963645616186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353681) (lf 6567788564747913576460) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 8707908131370195288106) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 13355835527) (lf 16980599029) (lf 13355835527) (lf 13355835527)) (node (lf 1324114368224616454) (lf 123155503644696) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 175926223028280) (lf 1004407180038225934) (lf 175926223028280) (lf 175926223028280)) (node (lf 1728667) (lf 6494019607249497178132) (lf 1728667) (lf 1728667))) (node (node (lf 918813498284261508) (lf 3408153) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102815948431499) (lf 139648580960286) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906181) (lf 950367285326413872) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 1044932980823097394) (lf 15638241477) (lf 15638241477))) (node (node (lf 3422724115) (lf 3457357) (lf 3422724115) (lf 3422724115)) (node (lf 1080969475564863656) (lf 109964048269376) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 131405532717199) (lf 6789194527430081380360) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824881924623630630956) (lf 8560226089090658467876) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1269787) (lf 7379382255796850196496) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 109964048269376) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510330671253) (lf 8707655913298387664908) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194321) (lf 8707746005082144538672) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 84122371432583) (lf 17114783983) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339370061863) (lf 9298077831044803428376) (lf 31339370061863) (lf 31339370061863)) (node (lf 1581217) (lf 122606687879206) (lf 1581217) (lf 1581217)) (node (lf 15101305037) (lf 7674674278363839266836) (lf 15101305037) (lf 15101305037))) (node (node (lf 7600770206283894702214) (lf 3227941) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 59926672416805) (lf 7527136365566029725736) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 1044957721847988286) (lf 15772278987) (lf 15772278987)) (node (lf 15638257863) (lf 1098986071956291652) (lf 15638257863) (lf 15638257863))) (node (node (lf 954846693886673028) (lf 3391835) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133053122240658) (lf 1671244) (lf 133053122240658) (lf 133053122240658)) (node (lf 53331750412305) (lf 720654015100207116) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127393965) (lf 8560090982201348735014) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1279072873453092876) (lf 8855193839290336739344) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12550824091) (lf 8265060189303468556360) (lf 12550824091) (lf 12550824091)) (node (lf 103367511432038938879508502) (lf 8707745985290935238668) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 8781587025672157134898) (lf 16577896691) (lf 16577896691)))))) (node (node (node (node (node (lf 155655) (lf 9224480056519836713138) (lf 9003083062545895768114) (lf 155655)) (node (lf 10551960982613777399822) (lf 8855211853688846254096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 102816351084699) (lf 8855446071655795523656) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777815) (lf 9003056020057410568204) (lf 1777815) (lf 1777815))) (node (node (lf 84122371432581) (lf 17114833121) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 131951596797976) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 122607493185586) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135030266232471756) (lf 9002947938064399990804) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 1187857) (lf 3227943) (lf 1187857) (lf 1187857)) (node (lf 130304007577771) (lf 9371810772940340330536) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710733) (lf 1099005867393450088) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 1071984265401319528) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 3473761) (lf 1237015) (lf 1237015)) (node (lf 3422855189) (lf 131955623329876) (lf 3422855189) (lf 3422855189)) (node (lf 62128917192781) (lf 6493920523659648335884) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 8707691956389057855526) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 4630618117) (lf 8523800631) (lf 9003083079038570184784) (lf 4630618117)) (node (lf 123705863954585) (lf 7527172381168909221904) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823350956091) (lf 139651802185806) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973286937) (lf 9002812826777043746830) (lf 5973286937) (lf 5973286937))) (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 97318121824393) (lf 113260301500446) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276964839556) (lf 1004400584444756004) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15101272225) (lf 801732003874881574) (lf 15101272225) (lf 15101272225))) (node (node (lf 79724190736521) (lf 3326259) (lf 79724190736521) (lf 79724190736521)) (node (lf 8707655931444491223180) (lf 7527172396562072010796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 7674512142180183867400) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110461640) (lf 9002776810074652622884) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 31337759285257) (lf 3244397) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669491) (lf 112162400469046) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085573265) (lf 1062937482385784844) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773452495) (lf 8707664936990316838954) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1006706695) (lf 17114816747) (lf 1006706695) (lf 1006706695)) (node (lf 95119098552453) (lf 9297870665461944008728) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200551866551) (lf 1004399483054063624) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608356753915930) (lf 1098966279941685268) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 3020038157) (lf 3293453) (lf 3020038157) (lf 3020038157)) (node (lf 8560118009301034123428) (lf 109961766567966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 950356289807319082) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852597349) (lf 828759099197292592) (lf 7852597349) (lf 7852597349))) (node (node (lf 97317584773257) (lf 3522881) (lf 97317584773257) (lf 97317584773257)) (node (lf 91882494649641645356941328) (lf 131953610063926) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 100949364644900102929465414) (lf 6789140484234552836104) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 8781451909986754379812) (lf 16040943819) (lf 16040943819))) (node (node (lf 119309428007061) (lf 3441021) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (node (lf 1745107) (lf 6494019602851450667020) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 8560090987698906873904) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13745036271623) (lf 2072797) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005875298439) (lf 100065759117336) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575585) (lf 950356288330924052) (lf 12953575585) (lf 12953575585)) (node (lf 6510321749) (lf 6567833605142233874452) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 3440925) (lf 1171471) (lf 1171471)) (node (lf 128654404575370) (lf 102265856147496) (lf 128654404575370) (lf 128654404575370)) (node (lf 7969930299079227113608) (lf 950367285460631602) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 1044936279357980728) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013756563) (lf 3539279) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 131954281152576) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 7674674271766769500168) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873069) (lf 6494019617145101828134) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3959676955) (lf 83572547584016) (lf 3959676955) (lf 3959676955)) (node (lf 105565532897432) (lf 9371864829330008408128) (lf 105565532897432) (lf 105565532897432)) (node (lf 9003002018649834406036) (lf 8707664920497642422284) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 9003074054247129382960) (lf 132507057856689) (lf 132507057856689))))) (node (node (node (node (lf 1204357) (lf 8389566549) (lf 8707746009480191049784) (lf 1204357)) (node (lf 105014166282395) (lf 116557896908816) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980123835) (lf 113263388508236) (lf 16980123835) (lf 16980123835)) (node (lf 2023647) (lf 747685508603494414) (lf 2023647) (lf 2023647))) (node (node (lf 92919001391241) (lf 17114603713) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833158153) (lf 92369580261406) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 116011631378500) (lf 117111747322053) (lf 117111747322053)) (node (lf 778271) (lf 792723705108496420) (lf 778271) (lf 778271))) (node (node (lf 26939175854089) (lf 3162411) (lf 26939175854089) (lf 26939175854089)) (node (lf 11611234445) (lf 112161460944936) (lf 11611234445) (lf 11611234445)) (node (lf 59928551661581) (lf 6272523563778688778248) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040680) (lf 6494001601647080685604) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3691241495) (lf 3162467) (lf 3691241495) (lf 3691241495)) (node (lf 7852204069) (lf 1835104) (lf 7852204069) (lf 7852204069)) (node (lf 53331750363153) (lf 7674512144379207122956) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 8781587019075087368230) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 9463472261) (lf 17114783927) (lf 9463472261) (lf 9463472261)) (node (lf 106113677861009) (lf 9298059812248247402512) (lf 106113677861009) (lf 106113677861009)) (node (lf 34638576148511) (lf 9298240000213807661152) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272265) (lf 9003083042754686468110) (lf 15101272265) (lf 15101272265))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402121) (lf 138549069316126) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 950367284521107492) (lf 13893181639) (lf 13893181639)) (node (lf 876645) (lf 1062940782262845478) (lf 876645) (lf 876645))) (node (node (lf 88520417992841) (lf 3227961) (lf 88520417992841) (lf 88520417992841)) (node (lf 62125695672361) (lf 8265060173910305767468) (lf 62125695672361) (lf 62125695672361)) (node (lf 130306960629957) (lf 765699906710355976) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992019110232232) (lf 7231916400593078714404) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10330573028832560988168) (lf 3211631) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135802102669479) (lf 116560447045686) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912724066449) (lf 6567779557548658819084) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144046262788374734) (lf 8560118005998136262698) (lf 1144046262788374734) (lf 1144046262788374734)))) (node (node (node (lf 2617368583) (lf 2072701) (lf 2617368583) (lf 2617368583)) (node (lf 125355869667493) (lf 92369177608216) (lf 125355869667493) (lf 125355869667493)) (node (lf 1144019871287689398) (lf 1044951121154342920) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056413) (lf 6789140490831622602772) (lf 2056413) (lf 2056413))) (node (node (lf 81000834017446539126980612) (lf 3326223) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8560118009301034107016) (lf 113260301500446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455614661) (lf 950373881993625642) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 1044931881311469616) (lf 7315693637) (lf 7315693637))) (node (node (lf 6493974569610265067656) (lf 3227973) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 106114751766673) (lf 112162668904506) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644899552838074382) (lf 6494001586253917896712) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 8560118002699601379364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 119309428007049) (lf 3359103) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558553) (lf 138550948364346) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972254741) (lf 8560054939110678544396) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 7010591507102250238000) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981128999046) (lf 105563317338136) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12953575601) (lf 1044951121959649300) (lf 12953575601) (lf 12953575601)) (node (lf 6241820749) (lf 9002803822876323872788) (lf 6241820749) (lf 6241820749))) (node (node (lf 113809185431691) (lf 3359007) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941055131685) (lf 138549740404776) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 1099000916571226162) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892455) (lf 936853186835775550) (lf 1892455) (lf 1892455))) (node (node (lf 204821) (lf 3391829) (lf 204821) (lf 204821)) (node (lf 11289920815357227327506) (lf 113263120072776) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 53331750412365) (lf 7674701293364533772296) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 9002776811174164250662) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12550627475) (lf 9297870661063897497616) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957909018) (lf 8855392024062220468288) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 974937) (lf 7674674273965792755724) (lf 974937) (lf 974937)) (node (lf 16175145169) (lf 8707691962986127622194) (lf 16175145169) (lf 16175145169))))) (node (node (node (node (lf 80273610948740) (lf 138554908754148) (lf 9002947957855609290808) (lf 80273610948740)) (node (lf 105014032031887) (lf 100065222246416) (lf 105014032031887) (lf 105014032031887)) (node (lf 138551351525548) (lf 9298167931624653324364) (lf 138551351525548) (lf 138551351525548)) (node (lf 2023575) (lf 882793497424855054) (lf 2023575) (lf 2023575))) (node (node (lf 6198790635083801870468) (lf 16175079617) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 92369580261406) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111478853765) (lf 134154579869812) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826975) (lf 882795697656070180) (lf 1826975) (lf 1826975))) (node (node (lf 44531361882121) (lf 3326251) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318390243469) (lf 131952670539816) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 9002641686692668473352) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282160193960214593576) (lf 8560036937906308562980) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12282175639) (lf 3342691) (lf 12282175639) (lf 12282175639)) (node (lf 34638441930803) (lf 7084387493895012302902) (lf 34638441930803) (lf 34638441930803)) (node (lf 101553901283135817486237712) (lf 747685508469276684) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503584177088541573222) (lf 6789194546121779052586) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 10000375941) (lf 8523849851) (lf 10000375941) (lf 10000375941)) (node (lf 864779649745617040) (lf 113259361976336) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 11732417495893935570974) (lf 139654083887216) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 761939) (lf 792721505279934484) (lf 761939) (lf 761939))) (node (node (lf 13624270987) (lf 3547567) (lf 13624270987) (lf 13624270987)) (node (lf 101716168319113) (lf 100066161770526) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165191) (lf 1071972720797663268) (lf 13893165191) (lf 13893165191)) (node (lf 1925349) (lf 828755800662409258) (lf 1925349) (lf 1925349))) (node (node (lf 114909770817679) (lf 3522875) (lf 114909770817679) (lf 114909770817679)) (node (lf 35737416572945) (lf 123156845821996) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898132676) (lf 882793497022201864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742795) (lf 8781442902787499622436) (lf 7315742795) (lf 7315742795))) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (node (lf 100617327796375) (lf 7822284280641524072506) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353737) (lf 8707601870102859120652) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 8560172049193664806954) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 13355786375) (lf 1711436586065690716) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 100065759117336) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 1004392886252634124) (lf 1581121) (lf 1581121)) (node (lf 1826971) (lf 8707601874500905631764) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787525) (lf 3490065) (lf 112709673787525) (lf 112709673787525)) (node (lf 1342130966025822218) (lf 131951999451166) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 128106595147913) (lf 1098994318964588586) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 828760198708920370) (lf 6778560549) (lf 6778560549))) (node (node (lf 7674638256168252850312) (lf 3424585) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 132503030800529) (lf 1523770) (lf 132503030800529) (lf 132503030800529)) (node (lf 131405666967695) (lf 6789167505832317108232) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 7674701308757696561188) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7969822186296669536392) (lf 3506559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953443865) (lf 7822320312737077985344) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726246480931749908) (lf 6789194529629104635916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194345) (lf 9002839867066505691184) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 79791760605869319544422404) (lf 14093884494345342271550) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 8265060162915189489688) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581241) (lf 116009483894820) (lf 1581241) (lf 1581241)) (node (lf 761933) (lf 8707664924895688933396) (lf 761933) (lf 761933))) (node (node (lf 113810124955787) (lf 3522847) (lf 113810124955787) (lf 113810124955787)) (node (lf 59926403964965) (lf 102265856147496) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 1062972119954849848) (lf 13893214411) (lf 13893214411)) (node (lf 7449927719) (lf 936856485370658884) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235091) (lf 3359063) (lf 117108257235091) (lf 117108257235091)) (node (lf 133603213598867) (lf 113263388508236) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434569) (lf 8781587002582412951560) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057627309) (lf 8560081975002093977638) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1279072873453092876) (lf 7600815242275805528080) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12819325083) (lf 123158187999296) (lf 12819325083) (lf 12819325083)) (node (lf 974919) (lf 9002839847275296391180) (lf 974919) (lf 974919)) (node (lf 8892402629997261095088) (lf 8560172053591711318066) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 2483101701) (lf 138554908639444) (lf 8781713129760258621496) (lf 2483101701)) (node (lf 8191210140627843072142) (lf 8265006115321614434320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16913006764) (lf 123159127523406) (lf 16913006764) (lf 16913006764)) (node (lf 5973385289) (lf 7674593210272011567118) (lf 5973385289) (lf 5973385289))) (node (node (lf 7379454317793767399558) (lf 1144052859925168320) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168335525) (lf 100066161770526) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026937276964864197) (lf 1004396186398179364) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1585320401457348696) (lf 1071946882005975076) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10035389073414974177288) (lf 3326257) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11611185293) (lf 1409068) (lf 11611185293) (lf 11611185293)) (node (lf 130305886871749) (lf 6051198663690790535176) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 6789167521225479897124) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12282224791) (lf 3309929) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855638) (lf 8265006136212335362102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858316945) (lf 828750301762093068) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735783) (lf 8707655929791062081578) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 13221666949) (lf 16980599027) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624741008) (lf 138548129792016) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691372703) (lf 950349690455752712) (lf 106115691372703) (lf 106115691372703)) (node (lf 679963) (lf 936836693356052500) (lf 679963) (lf 679963))) (node (node (lf 1155085) (lf 3293449) (lf 1155085) (lf 1155085)) (node (lf 128105521225897) (lf 9371783745845017919518) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874309) (lf 950352991003951142) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 1044928582776586282) (lf 1990891) (lf 1990891))) (node (node (lf 114908697043081) (lf 3408193) (lf 114908697043081) (lf 114908697043081)) (node (lf 11216124835161333661736) (lf 105565330604086) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8707854107422429315212) (lf 1098966279136378888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846266603) (lf 7231925407792333471780) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715631349909) (lf 3219847) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 112162668904506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609906966672) (lf 6789149493632830849036) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913457) (lf 9003056036550084984874) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 11208417415) (lf 16980599021) (lf 11208417415) (lf 11208417415)) (node (lf 10847144912192706764806) (lf 131951596797976) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 175926223028272) (lf 116009215361044) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056395) (lf 6567806583544469602324) (lf 2056395) (lf 2056395))) (node (node (lf 7527046280383705464964) (lf 3424537) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167038635) (lf 9372080983420424912926) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 1044957720908464176) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 1062947379332612146) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 3490125) (lf 10134659219) (lf 10134659219)) (node (lf 1080961228892078224) (lf 112163071557696) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 131405532684431) (lf 7674638242969750470664) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016382146554406048989228) (lf 8781587017975575740452) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 253979) (lf 7526956208386795044880) (lf 253979) (lf 253979)) (node (lf 101717107875993) (lf 7600977398250670227520) (lf 101717107875993) (lf 101717107875993)) (node (lf 134705007206549) (lf 9002803818478277361676) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194289) (lf 8560226095687728234544) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 92918464454791) (lf 17114783935) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663433) (lf 113259898847256) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115288670369) (lf 116009886548010) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980386013) (lf 8707691946493453205524) (lf 16980386013) (lf 16980386013))) (node (node (lf 927820697673220230) (lf 3309861) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 59926672416781) (lf 7600923341861002149928) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 1099000917376532542) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 1044949473497514064) (lf 15638257831) (lf 15638257831))) (node (node (lf 116558434312338) (lf 3318163) (lf 116558434312338) (lf 116558434312338)) (node (lf 133053390676114) (lf 139651667968076) (lf 133053390676114) (lf 133053390676114)) (node (lf 62127843434513) (lf 6567680478356856487948) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167116) (lf 8781451911086266007590) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 156136825323532) (lf 92368640737296) (lf 156136825323532) (lf 156136825323532)) (node (lf 16845856947) (lf 8855355999663247949896) (lf 16845856947) (lf 16845856947)) (node (lf 1777875) (lf 9002893890470824935436) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 9002947954557074407474) (lf 16846332147) (lf 16846332147)))))))
set_option maxRecDepth 524288 in
private def p34988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x264c36386b30e7244361908d74a2131ed43d5c8810f5524b688483091ab20bb48328d2702c600f413987d51abe0c7c19083f31a2635d46b7817b014e11640d282d3121e229c48c892d067e1f146b982a31aa60e6c1ec510b8e7e1d063a08664a1fb0bb43ea90fd1abd44261848d5905da4194693816306f20e5487f831f0642344c6ba80a70e720b64233c90f1222229c4558919120a359c0b1837f100a200c1bc803d04e61f546af846705460ec46b98d6f0f8a116419f4467872a312c6268d5304b2011402780171a3602dc059866502f6060c0cb862d0d060f0c0ec8467083143fe6ac82ed04e61f5487f8d5ea20f240c4de8918a0cb41946ac91058612441435b86b907f60dfc00a82e8a20b0954006800f07f643ee1bf86bf05d141963ea8d5f21f64194850c2f105e6344c6ba803921b14196832839521f6440c6bc83911ace0ae46b987d5053e354c1398d5f220a1ae437286eb049642841be8d751ae2141400a87390f8a143c16a8d13121e037c453810712320d02882d1031af21b1c3798255001e006401c804106fa344c6b886bf215614142878d7510ca1e1a881c6e910020954007837ca1f709cc3ea8d5f05da43ec6b3829f0572354c6b986f3064235d439c86c50f8a0b54880c90f114e2664387506584e61f546af906505da43ec6b390ff853e0ae46a98d730de6096c48288ab122243f685882d51a261ce41918d74a1f709241c88d7921e3200486ec863102d41968608d67072241946bc50c184e61f546af829f0572354c6b986f304b6241445589112162344c01c82550dca35d439c82f305a942c605382f105a5419613987d51abe1ba44008255001e006401c8041218a344c6b883f3014e0bc46b782d3121e244445388ab123224148328d53053e0a8c6b38d7308b21b2419f8b1d21521ed43e2840f0a0a4372832c25b0d5a1bbc37b90a90d8235dc287873d1ae91f5618a90c11ace4194693838321620e448788d631ab235e4139829d056a20043748d531ae60954379800f007243141be8d1307d60e5412d87d521f3241487bc9bf122143d6005800d04da43ce35d82e6a1e30c54861d0bf1ae2093c861824ca1df0c54876c6e9049d43ae3a182e68fab029c16d87330e761ce46bb8d750faa24964348780915f22bc49250e9920a096a873d0db1185439602086eb0945438e44088a0a1c3010486fc6eb094943763c28d74a1b726f448750d98dca0952832c03d062a43046b38c4b04aa1ae437586e91af20e146b18163205a060c0bd81970c5a076483284790d06107a86bc1411a71435605782e6a1a7004417350d18a1e14ec59845418c0e0f0a29dc5410c9a14ea867c4fb0a7943361098236a19725fc46350c99372253a863c90f05ad4316400837ea1830ac485f8d712182093c861c03d1a4e00e46898019001a1adc36186e50dd235d46bc850f0ba212344a5894f114e22b448789a705ce356439c80a705f20b643b083eb109e1072860c2b1049942fe02086eb04a142f62368d38a177269c85cc9b911f942de3a680bb05d142d61fd837ea16342c469390b51ace0ac4127824d0d6e1ba40068d7905d20e2c1fd8d62a16b0e0c1c88d631af20fec859c6e910020dfc0078254a16300f4126825505621ae43748d671af20e146b183fb215f058c1bf50ad816a095435b82e6a157029c85488a71206243c12d82d3072a0da41f583791ac542a64a590a782ea1232852c0b521471d2417350a18d861b946ba87390f8a0b5484fc75f121e26f44d1509d86f20dec00786b904a9426e68983291a36054c0858a048f1319ec31486aa8f0b1e1435b8788a133013c12e509793a223ba84ac6dd0e4d040e3308538820304040088102a1272b5c51d80e918414246400881a947328e44078a3ea11f012c846c6f304b92b8e571870b1655422e16682c50dbe1c9a844c0bb0cc9421e381873d0f654216348862f0b721aaa398c6e709491cbe39886b50e5d417e3fa83629a971a442e386290c3134a614082751a95347e68f8d29070e353268fc38b0712347a26ec69320bd134626e84d10c31420e3a487ac8e971d2c1735081a1021f243e39018a1033f4c3e18fd4a0ff213442586c0a0fb411c110907b83d6005a277c6f304bd13a6277860309d141e62f086e7094d41de43f88a08e8b1d1c3a28664a0eb1ff44498816a0e718cc0eb50718c660762837c9830e2f27144b747158e2e1ab438a506d92e226ec473506b91ca41a64e28982a0cf13cc289506584aa060c37485e2a0c73a5c1588ecaa0c336541588d9a8beb17ec2fa8872a0bf12bc2b3505d895e1a442d08562a0b713dc29b5059909220141bf50579a9e35741428d608f631d2417547af8f621aec3d7505591de274446d5053905e114a828c87313af23d44c589d6a09f07941f741db8e9a19920e8c1db0c0e0742826c40101720ba24b4c94d137e25a2825c7390eb9412600682e68f331bc439d8798a08f06640f48220a08b1b6c393503f8676162c06481208ef31a3c0ef903e8ed31da43bc86c0a08707b410d50418792108c1b4839ea07f10a481b503d83a6075404783e4a0771a2430e86670d3d40e681c83d3079a2e8281cca6f0792299a81bc18f0409307e344868b183d40d633485890a2540ce6bb8d750f76357a058c0ad01621992818c6b7205f00f412a502d82c60df2815c03701b9) (ReplayFast.packedGroup 6 0x1b5c233848b1aea1734434881ea21b268c47c88c3014e001c6a480250d960914139828d0522357c6b3831b08e635d488687b70f6a35dc381836304d6041c1d180cf1ac6141428791091ae1443639c875f08ce14146b891091ac60e8c1f25109800e35241c383891a4e35e4880c03f20f126764dc899ca1ff1cf43c050fd83e207bc00b50f180b609c2874c73905ad4346481890f218f097400282d6a187244c4839098914b229400450c18dee096a859c10b06791eae37c87d70f5522a64548008a15b1b943c050ab8f7e1c3a854c66508020b8a470c9b9134d14be436885f0161147e297851f0cc922de45b88e0a13f017430c509d80c2186284dc6f90e552486381826c915b00e418f824c88cf1ce423347d580b609b21b6c9bf1235092e13586ff1ae5001e003836d05da1f546bc832104951f5600387d504a600f469380391a2600641b682ed125a35c43698309064235646ba88ad014e143c16b90db21511f561b6909f06da0bb400386e5124235643ea8d5f0dbe35cc6ba87c5115a1b0c4968d7108cf029c28790c686db430c003c00707d6119c1b68d67223a358c8598d79072243021b6c46704e6001c1f587d51abe0a7c15c8d531ae61bcc1b686e904aa003c00c8039008200f48628d131ae2349c6b186c9213635641f682f11ade42ac231850f082e21a46ba509b800e0fac37482550072344c020800d0faa357c17487431aea0bfc874436d9af20db484e8d6286db0ae46b986c7053e354c379846704e6001c1b683690716349c01e82550dca35d484d8d590e72096c3598905137e264284dd031007a001c1f582e9015e447c84d509d88ce001c1f590ad21394306693803d02c6095435c837ea15b119c00383eb07b61052233c2730faa357c17683091ab2119c6b3829f0572354c6b986f3063e0c846898d75014e1ce436287c522020b5a233d10d078e42b46b183091ab20bb400383eb0e720c7c68980a7218235e41c88d2708ce0b5a860d0ad1ac6092487850ad86123564176800706d20c7c1908d131aea029c39c90ad1ace0e146bc83831a4e0bb4184800706d2356418f8d13014e0c846ba873907da35bc12382490faa357c88d90c1054635cc36287c5218f1d7c4d188a7914e431a860cd590e7209cc6a982d7121e244445388ab1346241486e825b0d7a1afc35686f70ebe44246bb50ad9ab209cc14f82b91aa635cc379825b214f43e416b48b5916a26aa850c9bd120524861848920800f1f546af800721420bb4127824d0dca00e46ba82ff1a25428600390a10dca0c8412750a1800e24b46b88d75049635e436688ad12420c246ac90a104a6006401c803d1a26349c053850f2152436c16c50a1800e092c6bc8921061235644568d750d9a24b46b887d51abe1b7c6b987c52066427e18f8d12a067029c2878993a13e0b62496c0410dd6094a491c6cd004e143c246880f0ec124866ba90bf049a35c401c90d11a2522b66ba87330e723564184836ba0920932125cd750faa1ba41278253003200e4020803d1a2635c469388ad06d61ce412548ad9aea357c3da87c5206635cc3fcc6f90e510dae6ba86cf0a1e1d7c4d388ad129e429a125c3091ab1001e3ea8d5f04e624b46b1824b1ace0e0c1c29117223a349c6bc8d5905da0924123831f064243f46898d75121e24444898739114e22ac456891913462414491911b000e0cfc3af83c90d5a1b1412d8d730546354a003c2730faa357c3e28d73054643746a987f907320dbc00382588497092c184836a915f268c3af436b849622bc15c8d73053e354c379892d1ac6356487f836b124235d436290a092430c84125c8af057235cc14f8d530de624b46b182730faa357c856800d001e006401c8041049600f46898d711a4e1b241c58d791242356486090b121560dac48985050a1e22b46ba899310d21acc3998786924305746b886c90de643a43a1886905d21e1c1fa85051ade0e7412d8903120a229c455894b124212341b785cd0ff2206a874cd711a2643446ba50ad915e0ae46b9829f1aa61bcc4968d6304e61f546af82550d6e1b0c37286e91aea35e43e287fb2142356484d80af05d2036c1fa81071ade0d041ce891d04b6241e4568906a13709543758d710dca35d43ea8d5f1a2614ec28790ad213542868888739122e265e35988b5132d22be3ea8d5f05da22bc8508d58921300e412a48af85da0ae46b9829f1aa61bcc4968d6304e6447c8918d77115e095435b86c30dca1ba41748d751af21cd43fd86b307ea26446b788ab073a43a2457d11f05da0ae46b9829f1aa61bcc4968d6304e61f546af8039049600f46898d2705fe0e2c0ae8d751af21d0c43482e907ea35bc1ce881704b61fe448488af06dd448e88f912185da428a88fc2ed0faa357c00680af04aa344c37282ff1ae944761c183851a4e44546bc511b8a0a143c83c8d70a23306fc69c511787060e146938d790612445601e910f8dd20952832c05d0abe1c0425d492d8faa357c8328d27007a058c49682550d721b7c372837f1ae635d43e2910f222a0bcc889511584e60cfc48c88a7121e4444889c3fb1ab1444639c82d4a21f4194693803d125a095435c902d072a058c1bf87d51abe0fec1f98d591ade430422c8d66925b419469383091ab224b46b3829f057243fc6a98d73072a43f4379902d12261fe440088ad1af2)) (q (ReplayFast.packedGroup 6 0x42f6176831b063235d48988d128e8342f43a08d38935702dc2ad80fb00b21862463c16321891da605482d688df1f7c23783628e8304d4866452f914e23e2233c67b0bcd0fb6030826c860f02d4173424ba2320e8c6a983a1224e0dc41b983a7074a0fac1258c4b189a44741fd83ff07fa11cc6ac852f060e35d439c91111226245c4dc893b11fa26ac1f68d130632119c3a08037083e038c0c1868301611d060038d49189631346938029072609146bc827b1ae61b6c8864467863214143b0884f083d0fb60038d491aa6444448b893b135624544bf88c7122626e44a788fd121e26f439c84731896313401280a707da0914233827b1af235cc1c989230fe2349c6b88361007e134436e810709461414067430788e6001c6a48c4b189a0c6c3b490d71a26009418382d3122624544dc897f11fa231c122827b1ae61f9c36c8361020e033c282841f0f0621b43a050d78a4644d23b4c0071a92349c89987688a5f449c1fd8d59049611cc1fe83ff000e35246258c4d05da44e417b8d131aea148c29790d701c144d601b80e30a5f14bc20f5119a24e001c6a4913b1aea446417b9112a23344ec6ba80071a9244d489e8d790daa449c1f5824b2282344c01283fb08e6356439c80a705b2244c1c989b91a4e23f4122827322320f8a8a0c24b063245028a1c6650162450a8a0d135227a35e412580071a92312c626914107260df4693880508e600dc0c1817b083e071c34186650162178c8a1c52101c545061fe9126a27f436c47c513d90020df289dc24b08e60c6c432841e92a325fc4a85139800e352417a9112860f028c0538d59060e43aa89bd0a111f144d689380071a92312c6268015001e059c89a82ed07f60ffc6ac82f505ee344c6ba80e30a47148c29a8664a26b001c6a481631a4e00a489383eb049644741fd84731ab20e4c6bc91331aea444448989b911fa091413983e4a26711cc18d8869083d449e0038d49224e0dec1bc880102c635e41c98d26a24f449c12583a108e6105418c83030636344c6ac8d7522631ce405388a707d9443615f83e9102e206c341910ca25f06fc1f4512d82c644ae01b817aa21b18b488685e4a2531484332512784960bb42398414a24b02bc17151098e721d82481c6fb0d8111ae235836291571edc48143778966005a12dc5d10915092e6af80071a92096c13a8d5304e60e8c146824a84b7357c12d88ab07d60e8c0038d4906ee44241348271055a1c0c6b98d770d96444c0038d4905de1cec16a8913137223f41228029205a349a884c3a300260df26b7c0a922110dde1d18c4b189a1af41bb8803100209c46bc800b00c2017c30c80071a920e4c69381c702f522ae12d83a31ade1af445582709adf0e8c1bd425b9aa6357c0038d491896313412d89bd11f235bc88e824500320004001802d005200946b88d271a26058c0bd8183038e06dc0df85dd22461ae440288030162186400b84b300ba128c290866507fa07cc1bc83a1043d448e0b1902d06fe0e541f583fb04b2356448290f705a544760038d490daa35e440080071a921b0c3688d7510d2205a488c0071a92006401680291ae2349c2f081630305096e6a98d5f04b62442868c6f70e764342481c7350eb9096e4878903072a096c12c86b10dee00140278d771a3635bc16b8d590e9202d41fd82ea9adf001c6a482ed05f60bbc6898d59015e0fec17149119aa6357c0038d4912220de489183eb2226243c48182d505a61ac4002825c9223243c6af80071a92058c6938d6f1222001c6a4911d22470bbc889511d87d60b548894d6f800e352448789031aa6357c358825d000a35bc1f5911322130bbc1694d6f800e35240b18d2712230dec4008769872635e212dc0071a920e541d18d5304ea096a1f6c0a7000e35240128d6f11f21da416b82d30d5e1ce41f583ed048a35d46b182730636357c146828904ea35cc6b38d530dfe0e8c13788ab80260de23b4c7691aa6244445589051346252c47c82d1000e352401280bf1ade312c62691091aea0c9c39c86d1048a09cc13b827b1ace35cc23984671af20e241c989231ac6349c6b886dd07ca0fa41d283a7038e443626886190dfa1cb2233cd53000e352447c80250da2091413d8d7304ee359c13989a31896313436d83e507d2065c8868d63078a0e1c418882b1a4e119c40d85e11ae144360cb86db10020e9c40d88170c5a213c30c904b0dfa1ed43945109800e35248868d790dc2442412286ad04b60e541ce8d631002205c208837aa213001c8848d48a22f18ac30c510d800e352436a8245221309d418d8d5e8ed323e416880071a92009405f910d1ae61bfc8848d63222e091413987691ae2119c6ba911d1af20e3c1c98d671a4e0e8c0b18379081a0f9288ec6d904e6200488d8775102d446e36c872888cf001c6a488f9004a091413989a312961ce4233850f12461ed42448d79097a1b6c3954769800e35243b48327223635e488e8d67071a349c0b1911f807e17840c1511d874611cc1f2511b8dfe001c88d8d488ed31bfc0038d490ed235e488dc38f1ace0e8c13547698dba1da288bc0071a921b0c36886d51aea35e43b4c8010ed2205a884d10d1ae61bfc4d1894b000e35241c083870712359c6938d79055a1b6c3968729097a1ed488b8d71221217843bb881f1aea213c39c86d10eb9445e0038d49004a) (ReplayFast.packedGroup 6 0x463e34b84af0b4a463a901c0d7002d174e2e285d2a40303240fd51ff82de478423051fd91ca24fa8fdc93d08bd47e61189084a3ef218429d514182ea45028fac17503f147ce1c581f8916300244bf88b0a34719b40ef868f234547c61e8845ca3df062c0d645e78b8e1a0c2f351ed82d607e281bc68f086a40da8f5c1d103a6065c1f251e98c6602440ac81570156038c01d803709ce18540e951e791ca234a4bac98b12e923664a488d892c327444b04a0786720cdc5034a5380d201b452941b1805e036a0d4c1b10be206a28f2c6450c7607e28f1c5ad0a7547860d691df91be25028c4c5c7231147760648573024135e62e38d78a3b712ac2bc84caa3b3124429d49b5936e26d22f1c4950bc546ee31091baa0af3ddc14d9056a3af016c13449899312262c4a28460a3ab168c26e51338d1e44ca8e9c67902de46b48bd81aca0a31a34828515d8d1a45728e8c697033e07b411051cf83ca46b28e6c6150c260efa8e5c4f70cc90ef60bb801687770eec30b83bca39323ac4c589caa0a3414410251c7832e18b40ea51618d2e4582898d13108bd45c6328864922e147160489070a387021c03e8016925724ac499c9c5126524a64e8892892ef27444bb85fca38320a441686c0a37f19148b145e78c5a179a4a3c949128d46f64ea8965936e25920d7c06b035d46ee0b881aca3371a3c21a919aa373108c22e51b786d2413a821c6970892410a34dc6230b1a1a6a8dac5c90cc946ce37f872aa36302c400b51af8b52159a8d6c16f03f146ae03581aaa28b1b7c12750d383be20dc21981f921a645128d4d0d3139d45e634b9178a34f1a5c21f91a700a2087a8d3c697087e45cc85881e9002d466e41b919b206d4696311858f0d3945e621d9042a2bf19b48af48ef927a25144e8898b11de26248bc820488cf171c23351a3a2be062c4c6820511ef252447b51a18cfa16cc355519f8cda18948af81ad233b261446fc9bb11bd466e4eb9162a26744cc10249c3938a270c42b5199906e456a8cbc93d128a27444c588ef1312081431e869ea2b710ac8ad9164a26344c44e75175a2ea23ba8cac5570f59464e01b817b002a038a8b4c5c9108a201a47ac8f522d2117a8c8c69510921124441518f81ea158a8c6c5c70d02179a8c5c5c70bcd462624785e2a30f1b643c051858b8e178a8c1c98b131146060b18378a2ff07940fc517d83f245ee47288dca227077c0c591130409415682a81ac8143062c8a9409f813e002c05051798be21a7a8a0c5c5228145de41c88548f3f1e6c3cf86c0a2df1a348b7517593a226028a2c68d228945ce34b843f22e3067c10d516f8d3e26044e8914591de273c8a251478cf2451a8b6c1eb01da08628a5c6210b8a452a8b5c45d131245a64c58944a2cf27444e751658d1a209c2158872a2c71a34413843510e54586222819f2085451e2169146a2bf189434f515d90e6456e4e789d1127a11728acc1e710721a3c0c78369085e0fbc49989c511e208128abc4af09d945564e289c2a2a71a3c21281e70409271e4e389710ba925be4ba898b13962152266c4cd12de27144aa4971937625c28a8c6730b8a18742ea906f2075453e3468837223a21cc8a6c9c3138a274a8a5c5d5035a45264b789c511b9451e3468837223a270c4e288f113a6451610285fb10e545062ea89711376239c0fc5069a0d2270a89dc80910a944e683581f891cb2714472513588521de4899c45d11de44c64e8893ca247065c41783bea23b20dc42a511983be1de4889c1f9221b23bc869c9d111c543460c990428f131a443c450b183d6086a82ec02d048935e6340848f0bc935d627f905c9ae302bc85147058e0e1c1430c4d5f87ca0ebc1f6c6190e0e0fb2693c6bf02ce0dfa689c05504d9313601b80e298971b9c2f0881e92231b6c394490f8dba134439647418256036a241c32522690396072874086db1d0c057831305d10b561b688fa81cb0394889424b8dfe43c2072c3eb07fe0ff42418d5f000e3524177824b1ace0a246258c4d071a0e3c6938d791222039412288f9137a243c858911105aa344c6ba87330a460c94297c8690dc21e1a072c0071a92312c6268d7081c3038400680e48907120c29750798fe20d726b8c6d70da235c46ba803f0a3e41e2297c52f0496359c0038d49071e35e485ec863083d35de381874921a609c26acc74305c9120e2418d389aa71bfc154872891fb004413647418496359c00388fd1a9114be1258d67000e3524176830306360c646ac8d751a261b4439c8025014e1d046b982910a5e091247ec38d071e349c4638d788e8344641818d590632344c0038d49004a0c6c6ba87390da21d04176824b1ace312c62690bd07e6119488e8d5304ee091447c88fd137a26e486889a71aee1f6c37c910d224635c42878761224f213c20c51238dba1344393511d87621bfc154826aa17b0c0c85e8d58a2330c0c6ac87410496181430b880303ae058c1bf83f3217944360c983b308990ed637d8803076a21fc41950d78dce205a866c73b0ed11d061818d5906321d040538d129a371bfc15487d48e831d046a983031ab20bb41258d67000e352418d8319217a35d468983b108ca1b4439c802505ae244c4dc88fd048a0f441e5c3cb167d1d061818d5905da092c6b380071a9209dc85e87411a3602a4027838d071e349c6bc88012245))) (q (q (ReplayFast.packedGroup 6 0x25ea856c74321594c5e0b8867303be44e689c915ea62b488c989d06b22bd4c461e681aca61f46fc4c0522f80aa48ba986c5890b1e2c9a985d1752075275e4eb8876a61310bc0f38981212e48ea983c74d01760b9a982c83b22dd4c0e38e87230d814c0639e86c0a5ff1c8c24884e4a55703a4955854aa5fb0944005826c8f4f254c48047a58f4e1e9436052fb8dc6128a07bc1eb01ee086281bc1df206d4be63c7883722ce4aa443a80e70842087a97bc1df04094bd625d8618a5674acc10152f38162036a6dacdef071e36d2822c6db208a4bc635e8816926f0fbc49b89cca5df13ec29f52eda5a24bae835869ea5d3460c34f52e78ffe205a972c19501354b8e0238008a5c302ac06d52df9092220a96ec19703b14b6e2578560a5b3020c0ca81d2a5af260c96ac8e522aa494a969c6410a294b460ef81f8a59f272c8c186a0a59b181430b81d2a59700ec25052c9895647fa963c0f3002d4b1625286e30a79416e2ce905a915f1acc45752c3a2ea1a72960c08f03a14afe04781d8a57b0dcc40352bb8c0618540eb52b9820e08f295bc6eb094d4ad630b81d8930f25944c352b38bf21522958c56f23fd4abe24284eaa55b10bc0f3923aa557190c10152a9a2ce258441b878f10e217dc2a652a780aa0b1a952c44b04354a8e4b289d510ed1336243866f099a174a950c03b094546f62a391bd10e14a7e83e82cea53b255c264529b8ce205cc40785c4a533067c417844b077d4a5e242816b0bc94a5632f853ea52720bc2258882a5232574474528f80a20262946c0992517004c0bd528992ca23ca943c83f0cc94a162ab8882a50720dc43852818c86144a93fc03701b545268a481a8a4fb13e4360527b8c8221c293cc64510e50236046849709cd46fe84b9167237e40da93bc1ed044149d60188098a4e700540bd52718bf21322420c809108149be3a2855d0a0549b627d8538a4d712ac2a449798e1e25e44cd52698dc21e02933c4f90cc9499605580e2940f06845034d7581de35d28fbd189091e47da931c18b03be080a930c85f0cc9497e336869f03be260484b8202a4bb4434101525b8ba61c5c4c1869ca4b3066400b5257906e21ca92ac21903da113a929d1e510a949463a987cca49f1b9c2514d639ac60e04003524d89ee158240fc0e70956153240cc81f0d72206216ac24505aa0d1a925c4f30a9149263218548a0df1a7483785c4a48f1d143d652458dba128a921c67922ed49060978089135948fe05780e2a47b0104912c6eb04a947fe2798546a35f23944d251ad8cda48e28d3d185234b00fc251519f89ee158a8cbc51b0cc945063c78546a25f1b7424f511389f6005a869c4af09c9423e0b5918ca0fb00c401a85e4a0bb068402b8618a06705ac2f44d29807a17a2503c19b002d27463169224938b0f4c8ff49bf8d9e40ca4dec673228126e60cf91a6936f19e486946898d12467a4d8c689232d1a3e347911291df1a2447749ad8d2e41f24d2c67923590cae1958a0693431a4c8d749958d1246924c8c6d720b9262e33c911c91571b14455494988ea44ba351c27f1a511a2e143908e840f1a3c10345d58d121a8a2a4c68b0a9117162e285d48baf17142eb46a18d121a82439c68d10e5082e347820a84071a3c10142098d1e082243ac68d10e921c634688708a9f1a2c2a7454d8d1615322a3c68b0a8d152e345854a926f252449b48d79316235a475c98b11d522f64dc88bc925f26e44974979937e25e2454c9bf115125364df894c91f726fc47d498f937e26924aec9b712b923564db88d491672714459495b938a256a323c9d10c8d24c64e88930927724ec4d8497f927626824a9c93b12a523364bf88cc917f25fc45f46b3937a1aca452c9bd114925f64de89ac927326f449c46b3931e1aca4bdc9950d6525e64c886b28c8f25ec32348b392fa191a2fec9790bf9002645980088d371a2434d50dd8db6437291dc18f040b1a3c10252398c4a1a76344869ca31318ac3409188a46f064c10d48778d1a21da2f1c6830bc5468634891a0a1631a5c85850d18d2e4342848c6e9212135263819082900f172440341698b9605a2355c6910d5517ae2e385ea8bcb171c2f245e98b8e17a22b1c6930ac5159634985648ac31a4c2b045678d26159a2b4c6930ad1220e34a8882800f001c6a44d6381ca358a10fc697043d086634b821884371a5c10d421d8d2e08724a7c62f129d474622291d0a2d320a48b450478d2e411a91ac19103a5088634b8220a46712c430c523189ee14f2917c02f012d48b62259170a4571af439445e38b8e20542f152298df61cb2913c693095e1862912c1d503b205dc8e1516d8d2e45b2670c5d119c1271e40789c6929f1a4433e85ab0d552386470894ea44719e48bf521d901e48728cdc1df233548864e5895f9316257a4e3c5c50cf2271a4bac9751395271e42a8175138d457e344915ea43f03b40788016a43b19e48a0521b8326410a34fc6890d3d45f68be81a8a433089c8b052178d22089c86852158d1e062c10252138ce605c48bf484182d6462a41fc841107e1b024ddc59f0a6d255e4dd89568edb46740d447638eda1d8a908c98d22fe23b64a488ec8ec71d8c36049cf93a21a344e78872a41f20ec3468431104e21ca906c66d241720ec904c1e5086645be8b785f10bde4142903c83b086246da902c0c91b45) (ReplayFast.packedGroup 6 0x2d2c2148b6aa8935114a23caa308562a7aa22c42d086a2cfaa20c6950d2e51045ad9443885a2a82a20c6950d2e10942138ab0a87f50fc14d828f196950fe6288291188150f6018809aa8771bfc3605439a80e50f4a1d8cd904ee0a3ca1c543da80e09cc6518cab04fa0a5464d9435188150ee139827505120a2c6619435189150e61399407198250d4623543780aa09a2a1ac05528671bfc1365431808e01d2a17c109008e01c2a16c7bf067d2f5e54c8c8c960f188c5eb4ab3885a10ac2138ab295331a4434b823c95231a5434b8a910d2a1a5c54c8a9308662c1a54cc6950d2e10942138a98957710d42188abaa8571a5434b8b4d28532a8c2198b6aa41319e441c9208a84f012ca0c4bbb885e2eeaa12c2a700aa2482a11c04b04bd50862628710a83f1a5434888a0a83b1cec16b4af98f7e1bc43884af58bc24d0a548caf5152210b457c541b8d2a1a4444e54198dee09723b5c76b0d814236027908ca82f1d24a0b41f783be19b40fb54178e061eca57fcb0115fe15bc57e541584ba504e388941192fe2432a07c05101f94fe605493f90679503638187d4a8171a4c34b9409816a016c0825407a80e33cc66c828d195511c682384710431501ea038cdf0522328aa03c289052e32d2a02cf55203a0a347eb5403851a0a4c6ae5401803e09129ffc6d127fa42ec3af53718de24dc29fdc0a727f54dc6365937127f9465639e87030fa646529fec02504894fee39d834127f34ce416b5107809e1bcc1a0910704b91ab635686b10ebd4fde03a93f592a623029f9c0a705ad0e7e1e6839e8d1305bc1ea8688a7e318c411891a0a7df12ac2ba8548a7db15ec2a553eb8c6208cc0ea53e98c4630229cdc02f024e4e6a9f3c38d07063ca29f2d3e5071a0e0c7a253e59ea20e1c7f7405380a606d49e753e38f4212d42b053e18d0213dc2ce876f093214da943c685250d1a7631185750d394f7e0b080b3002d4f7631185d4a7b7016c9c94b439686483c5a852a3833e10fc114821ea2831e3c8a0882725454f66316808702f2074a9ebc66d22d61a7a9ead0131fa21f148084f0b9e163b4c3e28f06a76f0c2c01c80e29a9f1a0c34284a69a87350c1468281053235026a1cd43052609ec6a74d43a76e350a9e9c00f01b94f4625e848895c72b8c59c53cf806202729e6c7cf22354f2e10680b301f54f260de80969b1b00a401680251b1941be30e906ea78f23644c653c5844a086a9e1c0b124fd4f0683581faa77f3c9c7b182f31e714ef66dc8f6305fe3ce29ddc08b0106005a9dcc2f71c854ede1438f0ea76b4c4c8e753b3856609329d8cbc906d22ec29d7d3af27620bdc17a8de6a7633d1417c8daea75f3e9c78e83011b9139e673c93af1f920bbc7a253af85e60bdc7944ff1802a060a73ccfa71f2a0bf478e4e718162487c06d4e4d9ce239e47a483911c9939e61c7838d1cf139c67f88e7107263cea9d6d3ad1b5e0bbc6ea53ad85ea0bc479453ab9b923e5417d8f1ca75303d43d653a78dca093a878c037030507f633b80cd03f907fe38190f083eb07d431e81fea74b1bec41953a3a74616242c98a78a74727942c389dea743152c31c869ca6671c94999539f8cd21a729cec03b273702ac06e5399807a17aa9cbc03d008217929cac6b70f594e4e138882d0e06220a987d30f0d3d27564ea896522814e46314867b270e20048169388a71f20049c6c6e1102d40de8c2903723154e2e34085eaa713205c37385e4a70f462c8c28163206f00fc0bd49d7886a275c81b53858b761c94276483f907e4b9a9c1c70504e14e06823937f044226b433084b70ac54dfe30a819d0ac64df627f8016a6f7159c2b286150cc208826bcc62b1af14de635d8726a43f00dc01d85e4a0f74da490f9369043e08740ce907aa6ef022403f8016864700e41915375815603fa9b9c6250d3d4dc6388936f92fe24029b6c1ed04394c2e303861509d548ee985923aa6d712dc07985629e430bf4790481b8d7e206a9a4c09326914da60f4819904354d9e40791508f4f1e9c24453658b7605629b1c18b0d11030606280c0a6c322fc4cf535f8aae16fa9aec18d0d114d6e01780dca6b315bc9abc4f30a95452e0b9914aa67b063499e5259833a49628a0c58309e612ac8a05355901e2eca82ac1710c42077c82a5207a40e24cc4e9920ea6a716e4049862f09d94d463a9883910ad4d3e2818664a29719c48a55055831e415491d496f92de17129a6cddf05ea3e82462d0b911894d2e3ac8856a6931c942dd84e8a68f0bbc17d8dd28347057c0d15345a68a2a7c2198b3ca68b10c421a8aa0a68700fc25344e18c761a7a26ac4e109aa1862614c6fd0df61862266c58309992a06540862518514d06177899086471b941918254835b06340d6533f890e174a4bac97522394cf60c58ab685a702a4169533b862643aa495c2df0d810e7e0c683690862209c903892b073d4ce687b891aa66f079433c81faa66b35f468c81151c254cce25785a309d94cc62c986a0a5a319b4968532f812a0f7c0cb9070a65b0f348e9532b82de1a22988c16f26214ca646f91ba830b01a40d4417f830a003c0bf532782e21a22992c9870a994c8e37f8270a6432394911531f8b6a054a98ec00d013122c61e686888f1b22c43c640c181920304244800992a6002298dc03901b54c662ab85c092f720dc4e3478d8f1a)) (q (ReplayFast.packedGroup 6 0x54e6a9c88a2a1af179486b918aaa93115c45155478cea215c3208510aa8b47240fd49c9936a2722957c4a9255d550e19c8460a49715bc9255541905e111ca9fc7d125bd54f63d19536aa4f14247814b97886a2e5aa84c4f32a4d12ce0ca84b292e725b44b9916712ba54244395233906248caa9dc33715d554e644e87dd2a6f20bc22392deaa6b1b8c24f5533832e0f7c0eb536586a24d92a98c197012a0f7c839534b8cea4d2aa97c4fd238154b63a68502aa570cec2305529a0fe199228bd2210a2d549e2b98548aa4b548428b462f8d6a1eb2233c62908cd168631784af0b42139aa91c6e30db21392a90c485101251b2a8fc7250fed54762d3878892df05cc4b7551b8db21c9aa8cc8bf00e9545e4168882aa2b20548c555138b4a1372a88c6b70ee20bac19352f18d6a4bc249bc93722ed1dfe35a877eaa1f30a4393424b858a092c167550da03237c4287900caa1702aca8255098c82144aa83c1970785541602880faaa070f0c1dd882b06fd4d96048936493c3293403689e0a56f010495b55018d6e1aec39454ff807a094aa7ec03d21b153ee05580faa9f31b6416748338ffa205c35a8832a9ef09a4135805f0e0953d63148467249e518aa79c26d00be0efaa78c757066a032c6ee511781760baa259c4b3222d53be03f8261058953b630286070781491626c9244a9d71b9412954e98db64bc4394477f8d761dfaa73c6050c0e0efaa72c6b70d7e205aa71c0e90a91538635f82eaa9bf014404b54dda9b23ba2a6dd0191ea20a4c6b554d99c86069c69e54d787760f0c0cd837ea9ab0e0473b54d38c021992a68c80129754b1e2b7939e81df03bc963454f8bf2153aa67c6e904a5533634984af222d532e3758908a54f4a9c16754c9a0d245daa63c8191d0153163b386c08a8318142a052a7a54e0262a61c6b504e153062b78beaa6871b8c9a154bf895e519aa5ec055013552ee3748816a9730154138481b8d6e206a5cdd1ef233a4dca55fd07d03a52ae6214842517352ace5598ab9157d52de005800d01f552d6195833115c152ce19c833315c14b4e42b863b25a552c61bf83c4a95f20c425a8d4aa95b1d4c42954ab85d21adc12a54a98d2a171c341883d0161529e06880d5002d48d6316817724693f8e3f787e91fc552962ff860d03a54efe9df94a505fa0bbc7e054a59fce0bdc7d054a39bbe17446c34f9b9f360bfc1788fb89f373f7417c8f9aa9431adc35d872ca93f06440b4549d8bfe18340ea549b832a018aa4ccd911b060bf46c354978c1617241bf83c0a92b12cc0314ab9884a2ae2a49c4ed09ce1b7425354918c66074c0ea809507c901ee4e9893307dd01e603c800100f5523e0cb808f07be0762a46c195010a074aa45c82f10520df2a25c62f0b421aaa9ffc5a70d56180c3038563267f198410c466f8cde4cfa55cc423084e2ae2620cc4128954f5618093fea20f0a04883530f8cda4c3a840d08127a9452e407914aa6a319d49a852018cee4802988c18d2621133630f84cc957710ac55d53f385e24fcaa01c6db0ff14f2601893c8a0df0a44a0146678cce41ba238c19908e10236315808ca28f077c8a354618dce5182a44c83722c948be153922ea79b1be49e653c583264f129dbc0af276d4ece01993b2a90f02d417152a5833e4a9294dc6212535201640186bf0d7a1eb44028882a4b71874333925aa4df064c93754638c52518a2f1c62b0bc54fae1ee819727d551ee0ba947aa2df20dc216916ea90b23d4103537d8ace159425b937ca4df08948bc51178b8e445a269c665016e49ba02bc05709a612eaa41d21d0c8a271aa40c1ed0d2e210c3428664a8ff07b410c547d8446064c0ec916d238551ee333861d25d951e627993ee92df203c4b7546d8c5219ec8c24e59836a18626a1ce4d1d020e0472c46a39a8651b43518f1705163552a3bd30b20e110ce219887328eb17ec1025473a8e23ec417e8f96a8e30bbc17b8fd4a39f20bc8e7546f9bae37cc1798dcaa8db350c6b08f3304f23dda128c2b504a1473e0cb8618a35b46b483591cea8d7067c1e1511982ea19cc88c54699c720e24718546781de13fc2b152518b164942a32c5a321a5518e33d85e4a8c317842524859866a5182429c8530c762162a30c7550f9945d63509175040d517ea298c46a67716145ec52fd8f1e2fb2662c00b001a041265ac6ff053a1b7c97e4c9b815e4cea628c74f0d81310e09e835a98831fc46218c9b196a0a1c6204c43998a310c13d8c50998b09e41498cc4a45f04f49174cdf80aa025a623ccdf188d51769b7870ea8b71fc41b24c8398f6320c1778c8084a31b7c01c825097af115c5eb4c9398f6324c17e8c82a8b31a5434888651139515e09a8100a8ab0ea422a54538dfe09aaa28c04700e222f4489543f8dbe0aec0198250989350fc6248caa99e7023c11d4c4998920a4c679544f80ea22fc47f53fb85e24feaa20c7df06c12c9e2878b2699bf337c628828b1969337e146944e99b31f8c88d4c479946311c1498cde99871bfc1374bbb97762b125cbc433172d33066618cd9194609dc6604cc3a882326c1448cc2a88309f413a8caaa8575104a15544f85323102a26c70304d5229e39d88a6a897512c6608c4704f2328aa25d44b04ea09fc620544b98860a2c64d4aa78f1e2a9aa24caa316c203a45054b4b8e6a1d7a558d4491562) (q (ReplayFast.packedGroup 6 0x58ee15e81c9012d58e605a82eaac6f15f431e53db801a03fa265c5f10bf2132a9c9d39327b606741105635939a21522fac837085a077c47a845f0bf617d293dc96122ce49ea8a5c3d32295567633c88e522aa488cace9176ac67238c4e09223248656760b5959ca71318b434093892319394e2b08565096e03ea47ec8fd214536ce14693fc813b0154150809c9b1b36347298d83005636ca729c023004e394ab18cf2b1e9e0a04789562f9d1e3a4c14b8e9aac5b0f5452a4e4f9c9e0e2c7aa562bac560a341448ee6ac573b3c1488ec6ac531c1497a562788ee0fa2b12c4572071588e0c9822520e148e64b090972471434e2cc90d2ac4319a42c486a0ac3f05840bd561d8b8e172440e5255844e064c92a88a8a7c3163c9f0561b905e220a93dc54d0a9617dc93d424786e20e8c00b82470591586607a93ff0456193432885632c2f185410c55ff87ba471247bc57d11e62604aff88f69153064c113821e81872414485894d115222fc24480c300e943ee007800d07f60c2487d56158d7e0dfab09c01b0d8a143cb08c4c30911583e23d8ec6ac1b041caf38bd90b222fd2b05c1e513795826214818f2c0f077c47a514f8bde453ab02c743060d580e117948eabc30154153826ca9e719b434f52ab87761af441594f2a53b06841df496582e21a3a479c961212e4aaa2f6c8f3253a25942f6854c91ef1a842ea863911ed18f633586a0841310b42be8209130218f255cc66b2bc12ace55c8ab2a7ff08ac9ff55e583de579295ec82b257919be30f866ea91b18cca4654038fae500a238c1e908e1445e3a691169ce3171c738516f8cd645ba9bfc19926fd4cb60c6932cabc713e43a754c98cd65324aa554e38cd6578a219c1e722ce425c41d8432a513203c5e3505181d22e0a6b1c18f20a118f6074857d1ac6175431e86390bda081c94494e2ac0302d4ab048f78be223daaffc63d0d4123de07488f70a9516763d1859cabfb10a45a454b5a96a2632afdd54b0c462caaafcc2a906c54f762c793dc9ac715f435082091301273e3f787e30a7526c66b18d668beb273c49e44e1885a24f44a289b122ce460c27085f4abef20dcafac3c922b5558e4079562abe3260435049f993f201ac58455d18dbe40ba8ced19d035555be1f983c2aab3443cab78254a49320dc42b51d98b9617241be4beb8b5e47625edd24917d62f6a924c58d2ba141464139050973718945cd420992c2425c0748209040e17e4924459d8d2613dc2ce9559249952fe2d294be8e3f1c7caf855f38c0e0f12af8c7190d8157be3bb853cabdb164c2ea55eb8afa2f52af3d5e71436164c5ed55e98a7e14ec27b85c0abcf163c2c68a20a3c71dcc8f155e586e2527aaf1d06910ad568621295a0abc320e4aefc75510ad577627b859d0a79576e03281d6abb3171c959c69309ee16749f192b2a3971a4c8e555d78936179282dc69309ee16749f1905b0ede1d948da55d58e221224ae9c94d13354aae07492ab0bf21532a94c4f70b324b6a9f0c06b02454e8634993e323694ace9f09528a36b1b0483f91b4a47303a4959420384064aac31e8961130248e2608ca330afa304294ec8f3212e25944c093a08d3b15d494e869c97d716345f54d739ae63d7413c8f8ca5db19b497652eb8cda4bac0fb55d18af62f528d8c60d032a46c2ae7c4b50c31573630a94932b9700fc27354c18b0e5302ae4d1690f3d4c3e9878bf2a56b181495a55c782e21712ae2d1c11105570e05880e2ab83462c2f5862b21c92fae2ba8beaab7f16045ae55bd8dc6129aaddc62d25b2179424d8016ab734574adbd5a308b956d60b19461807a060a4cbc03f28c1249e1808ed086df265c493836eab67065c22855b18bca493c8c555af8d0a03643be956cab5b00f412655ab829e05642d28104ab53169427340438c6605e402155a7905e172c0b08163244e5632ad2c197105e111c96f86951086171c341862d0c3243f438084bb0ab21992894c6830b8e210c43183fd22524612ad1c93f11ca4792ad0c42916792ae62168ab8ab3f23bc22e559d9012119aacdc7251141566640992bcab2f09fca1355578b5e555aacac8e525a1564e34984f727c24f8c83f86652b234dac87e558f8dba1ca2ac6c82f088e4b7c1e28d490815259e37186e1230923de4b388f70405191e2788646ab1719e43ac95732392215a8cfc59f233d56262dd84ecab0f20242f455858d761e02ac0c08f2b01560e3a1904cab030d5c0ac496f8ea251bc17c82ff1f2d19c6338896eaaff1fc4451557d8fd61e125cdc66b173555ee0288016aaf316d40ac51fd88be47f40fd52c9a59207eaabbc45711394b169628538a597149c96555758b661e22ab9c677019a07eaab8c5b50a7555be24c85eaaadb13dc2cf853ca96b251c22f54b38cfa16c4355432b865652d4a5989fcaad70cc422f5569818e07eaab3c457113555961998460aac71d54429556180b603eaaafd21f01b92146288952110a1010e24b907d243e4e5c02148f591ea0812969c7530cf203242c581fb11d223b44ae89cd25a54b2605f8154a52315b4964451389e64a44289555b8cfa556aaaec3c702d6471aaadc6ab0b62226aaacc6090cc9555e06c81588a9f190c2a755558b361aaaaa9c5b90f11554687e8664a53b4a744c2554f81560562aa6c8190cbe193c97384990dc214daaa5c66b0d3d) (ReplayFast.packedGroup 6 0x198c9495055848208f40c99276885310a41e79054ad7f0f7441783c2a3f710b421991faad7b0d4c047814e8a9b12ac2bc854c91eb077c47a845f0bf624f449f916711ca479443953c78cda031c19893c6aa8705c42e951a3885a468a4b6c96d12c24a42a92d0430892212430b95430439488691088568c8323a4476895d139a215c42986412a495aeeab9864526954c4e98992d0ab8f19ccae356b982de0f4cb5c81f511ce239446f893f0352046c23056b98232045cb5bc46123be06a2b5ac01101b95ace8f381f4ad631a0c332516f83be45ba8e4d1c913155abe84b92f6ad5b238c4729167130621cc2f7869ead5707b40c98223043551fe0c9822328fd5aa60ef842d03f6238c84b916725ee17ec92b53c7a78e1a82aedc46102460f1caed561181ce042c110842108bd235e46b8944a18f198432885af0926035c29c4b818aae1eba454c19311512dc636496108ed31bdc39d90c68d63428486d90990d621da25b7cb6f0b0615b45c04b6f96e215c45b756a7ad4e3c541438d72ad4f090c1498d72ad4b0974a08870eaa2f09aca269516ad471a042478536ad430254838514982e201bc8a4476d8eda1a7ab4fd16b22bd16fe2df91890b8102b605680dcad3b0e048025289a5122f3ab4dc1d3057a0752b4cc5c906fd5a5e39782bf0582074258ec197078607640ea832f80aa50f2196c33b14290cae1958b1d065a2c0c19a89f2865b0cb41978a20ad2b0f2450b5693816e03fa568cadb101e2b42b48cd9b021234c2ad0d5a1153e108c550568f92a6230403951cf8d2a473ab46d68d1d1d3c6e17c8f1aab0b1ad4ac2568d9d660bd46cd568b986a203c6155689969a2a8c2178b3ead0f065c0c9844ca36306448d856858fea0d82b41c42d03be20dc8ae85fb226518de0c6931102de236c46e897711ca18fc31b81f8a91f18c4118948ead031bec268872eacff03d4951567d81c21a14058567b856a4512b3cc163205a10e41bf56778f3a4b6a89ac3c9226947d633991f491e715fc47956758446486aa2bc21328ad330e1568cc2ace7007436384c30ba2122cb38d5d30e2559be0e681bb0c3144de00f9423226e0912b2ac2b12ca953de18a93b29abf357ca7b55df8da20c049fe45f792c2459c8ff85f710e1555633e9554a73f19e4aef5315855250ca8a6d14d26a141a6834939ea27305bc98a436982de44e203dc36900f6483ab36c839209d59ae1e4845ca5d317bc974515b906e456a933d2670d81550e26988829153089c3189543115159a6413842b2b71599e41d915aaa87593410d527987a2550a49bc839126d138649e84e111de459c2f79278a2b70f3c8ad56658ede1b0234ec62309561a72861d07d2b613146861876894e31bfc3ea4a298a021d3c33180bc93f3172432c865b18a127864f089f900de01a451449e193c229c2b31c6dd0949598639c8768acbf14242608488a223436c888478385da1e0ab2ec7b90a8a165ab2dc14501c159661c3838b1d41322e6468c8b0c31357e1d68d5eacaf0bb483c5655862a093a16cc73905b1594e3bb853aaa27137ca89533ba676287ab28cbd90af22fa2b11c011001a026a5a5c10d1b352456008800d012d138e3dc8b4a839f073c271809e919b03ac4668914ac33243448b90c6ab570f3c8dc5557885a1a3a0d6c3cf0359544e36e872c835f189c0d740858c660ddc00b808509cd53a60f48218a92b10fc0cf93c5044a0f740f4964d2a0618143ea83bf0d7a0dfa8a4d1490cdd144e33b846728da05ac242851303e952362d39618a4db065411180f10431010e04886330d02123c6bc85af0086139c0bb837701a649b2972c1d525ca0742231c46307cd442617b9108a8bf0e841bc53d5809a01da9b2c013002a03fa985c00b0026060ca46420b88ee082a92ec16103e5192628793d484170d3c117809120e206440ca94a72c46074410595ab001a060a105c4130c66024411792350416529c06a80d106ee06548e283e129d20d3caab864883ef19b40fb911b91ca260c3504649845e06548e283dd07c252340b580bf0b8e0244319911b155a4974a26805b29ee09aca8986490d221bfc9789185188e1214985525d832a52340b580bf012218cca4a80e7025a03cc2738789090a4c2c92e8ba717622eac2b78e991d9a0a2c69c525d831e4972985cb19161e2c4458a86750ade144c968525d971e077c92e92d0a2371a5c07894f729351dfea2f94f6841708bc048834f26ca053c0ac80e70b72104cb2983e107ba4c2c206846320f659448eb8aad07ba0f84048822f069e05642dc814f01ce4d94aab820b02d65234ad580b5064e1dfc88d86a315d959461ee83e10c66533c49685e902d65942a74c92d04a61b7c275530b812218cc24b93d902f217a4a74930aaca7104c048822f069e05642dc814f01ce41c40e89623032e05ac2069651955a082e5a48b57172610bc41c81e7041623c4472893307de4b449d8517583be45d2842c22b210958beb1093c7a78e048289dd13b08cd58aeb15962ea7eb1b24261807927ea1222b27d06b244559360ec81d500a200c49ef564b8066592636f8252ac8f4b04047902f058959162e585c7030549864369260ac8714e429f91950fd2220c44c4abf8c5a05e455f420b83ce063c217820aac83011c00d810900e958fe36286f3098a1f0c388563d8d921a2c244894d1209))))) (q (q (q (ReplayFast.packedGroup 6 0x9ccb718ebb0d9e1b9c25e84171d1a1d4417694dd02ba59eca7b829d1d863afc6978ea30de659c438996731b325b464cd8e3500725bbaa6ec4171d1a5b8c75d86cf0dce12f4139875105da5b3c75996cd0072443c76189090dbe3afc3e287151336253412d8e3529ba34bc04980952da246240bf425b8056096ab71c41721be3a32912c6eb205d1b9e20b8e8d0dce3aec86fc04105da4892373d0df082e3a34b7682b51d7e0a7475186f30dce1b1415882730ea234bc261848505da057476196e9007a5b8c3898d992de3266cb77c94d29b95bb686f84171d1a0bb4b76967b1d7d5bb620b8e8d05da56b43738d2f082e3a3417690bf1d7638d4b6d8d992c26252c850824d001e43b41278ec30d725ba475ac38b1d6a0df41ca83a31d465bae02586f3050e097ab74ce3507223adab6dc0390499437e20b8e8d0ea20bb4b6796cd0072093417684171d1a1d44b6796cd00723acc8878ec30d9a1b9c697827321be40bc36f86eb1d7e3aec26187c52db6537601084c309162dc42e685050306005462650df85da105c74687512d9e5b3401c86e71a5e38d47088ebb21ca437c29895589c23007413982ed082e3a343a896cf2d9a00e4759910f1d861b34708895112a6267c46096a51d6e069ca6e84c31d7e5b5636f8908ad4b09cc14f82b91d463afc37984c30f8a1c42708c01d05da105c74687512d9e5b3401c910f1d861b3412d84c31d7e1b7c12a46e7882e3a343a882ed006650fc75f86c50dce5b3c75996cd0f8a4ee413982a11d461bcc3878999214242647089415824e4b829dcc2ed25e700cc12646e7882e3a3417693b2882f0bb417e82f706023acc6cc84171a5e04f4373913d88e63af615e835a9d5f013ca0a4c818a0a1222435c85d10d64bca373c2431a7a1d44373838d27711b9e17e82f71d660c046cc84171a5e04f40178c810ea25bbc17680e101b600540c1817b0d0218b405886e70a4e461442e96de8dcf0bdc1808d99082e34bc01782ed05fa3acc09e875101b603849708e1109f61b4475e96a32c4609cc16082a72dd63a8c3e186f30bb3013cb52441785ee0c046cc82fd1d661b443a8824305da019400f84171d5e176469e828f2daa38d401b913d1d7a130437380e101b6005427d838f030614dc2ef8ec2a27b00dc0a280e101b614ac00a818302f618b40ec9185032e44f41c08eb4a7ef11ec1b251b3855246ca2ecc2fd05ee3acc23982ed0bb2265e15f90788bb31d4412184171d5e007c17b83011b320bf475986d12dd60a4c26185d90dce265c28296e8932f130c149801f0da25b6c24446e7820e04ac0a28e111d7a011c9fb965e8bb30bf417b8eb308e60c046cc82ed0f863af40a296848a431194226441785ee0c046cc806505fa3acc3a884171c6a00ec64096ef05da1484b78838f07123adc75a847302c6107c20a81830d06210c2ec80b12252038a290c03b220217844cb85310a42060c0bf819102c241c4332847310ba107a20bc2f70602366417e8eb319021d44b7782ed070e0e4cb6a8eb51d8611cc37384170076107c20a8d4f07fa450a20bc85d07fe105a3a0c0ab0e815b56121838d1a79537603b8079008e041c9708e109d5f5bb474b4d3d9d260bdc75b415d85da43b488a86e9221e24241398019008200ccb7a96cf1a7a59ec14e82b12df23b0472196d51e0a537475780a70de6012c03b88b921422294a11815d072a440c76f56f985f238d475d8ebf1d6e3a8c2619613034e012cb7bc953118201dab7ac27305da3604b668da71b423434b3d829d05621b3c6d28d971b3e130c379804b034e01dc45d88c12de725344bf84890eae1c42b78cec305ee3c32b77cc7f05ee3242b76cefb05ee3aea9dcd3b91c695bae75f82f71e095ba65f7886d05da5ba417b82ed01c255f46d356e981c2366269ecd3d05f234bab73c3fd1a4d55f6432957ca6c31c4c9b08076adc70bb481786c30dca5b8ab72c47306b55046a08871293bf033406389de94eb143c2e88a74adc70bb4b3d801b007a0934139829d2ce20be47828efb2daa3abc379804b0e26266c4cf894d117e12240658074ace33b0475f8ebb1d46584c26186f32ce15b864318818adbf11ec20f4bef818e2fbab6acf0509863bea436d6d31da65b74b6a803310da0bc4697811517df0334518486dada63b4cb6e96d10dca0bb443696d91b5121b6b698ed32dba5b540198d0d0082368417696d10dca40bc6c085d110da283c19883350236368c3f48bef08ee5b7a436d3a710121b948178d81001e4e64436841f0f0e1afc1c58d9d06fa0f6cb6fc3911b3d5b76b6e8d9905de3652b6ec2fb05e23a32b6ac2ed21b25b42769d6d32da20bb47598d9b05ea3a3cb6a8ed300824362769c2ed05ea3a3c372886d0f0e539439e8ed30e663b5476582f51d1e0bb4372902f1c6e21b401180a721b200cc69886d30dca40bc71b93a7083a09cc1f582db1226241c864942704b63a9426182a31d9d5b6eae98714adab366c17a8e8f0dca0bb4b6a96d990d2205cb6bc6bf0f0d5b5617686e5205e38dc86c8ed52732010476585d1018e283ab69c2ed01c15b4617696cf01c25b32b67d6cf05fe0be475956cf9d820bc476856cd9b36369c1798d98ad970f4c99556c9a17e17a2b63c22b22c15b1686181d6a78319b40f280c727821a82b61c05b01fd25b64b6866ea73301049cc56c1a54a) (ReplayFast.packedGroup 6 0xa0c3598e9909825bdcb2f46b39c6231ec63b82ed028a0e0c74886b30f2b0e4475046b38db60384400851d0a56205c42e886b0cca003c1fe90c48013105c4bb86e705f236541798e8f02ba0bb401b87411c1a011c0048c7b00421b3c242873912fa06940c185cd0c5a1acc4a5895321b623043ca8683230a21747388107028a01cc2608e988f2b3834054879508391ace01086cf2cbe1acc246400980421b3c00a815b01b604ac0a28e0d1d3202a402380092cbd25f601b802102fe464c0bd85cd0a0a00540ad848d01b6254c0958e0d01524b8a4bbc15d00ca012437382f905e60bb44bb8ecf1b4a3b9c01c910f1e1225f481786b9115a0a7462183851db931d63ad81829887058c81690af02f60fcc95a950692fb0bb401c910f1e123b9c1c88e4092ef1b9c17c875105da25dcb3d96cc92ef0bb4b6a415d80921b9c17c82f305da05744bb8d311a1a094469d497785da50fca7b8ece82bb105c695841700923a6c17686e705e63a3c17c8d95058204f49fb8049082e3a6c37382f30fe23a3a06fc97d1d1e36546958473057a310a024c4850dce0be439c82f3082e0bb402484bd098612fc4bb815d01be25f64be88ad049a00cc686497d85620adc69840df9d1e3654695847301be3af24bbc97718ee31ec7478d951a563a6406f803701c2036c970852b0022005405196231c1a02641398d2d009e0714379825d120a43dc16d83eb12fa21ac20e497da30a060a4bbc03d222a25dc6cd8d311d9a04fc07080db0a56004400a8099030607148c24977a22a00f4a7b8d0d1a72037c452c0e101b614ac00a818302f61d6e316918482bb012426186e705e6105c0ae8e311a3a53dc71b415d882e1b9c0ae8049097e130c17c8d951d320bb41798e8f01be3afa2cac7f51145057602484c30dce0bcc3a8815d0b2a1d6c1c88ec68eb71654a7b83911a65165676a94f71a7d037e09e81451a71012637382f905e6105c02480df1d1e22b46cd40df80921b9c06f82f905da22b412694f7049e002c68686b504da0edc6cb42b3a0a22ab206fc0490dce0be420b82ed1b2a0acc74585950e12037c13687030eb5037e242800b0022015406f81451d3213a42848b6c8eb722942e78e0d1d3e1d6c2848e99028a1fd41af475b8d9e1d6c24448a5804234ac09e80e08eb71bc43db8739129625444be89a90f2e1e643ad886f0a8a213c23d889b0fea3a622cac5050dce105c176804905f236542e78e0d01521b3c39c8595020e04f40a28d2b1d3200840238b710f86252c4a8895321b626a4460875b00ea213c14d8e9308e6106c3cac3eb05b5165617680490b29173e095859588f60d6a159c417056634ac1dbc2871a5d0ace15984170dce0be46ca804905da04f41db96e51d250ede17c8d95005e1bcc17682851d6a42649708e0c85671bcc20b86e705f2365402486cf05da0064010802b1a5638c409e80db25c2245470681c31a7a0a141db40498d9e1b9c17c841705da09cc02480190042165469686f305663654695813d25c20edc70642b38b2a34b437982730d9e0be417982b3076e38422cac2730d9e0be41798e8f1a620a847518ea50de60edea08909880931b9c17c82f3082e0bb402486f30b2a3a3c6cd8ea500720a7c150910f1d8e3b541c88385121238dc76286b902c640b41db818302f618b40ec459580921bcc37382f9082e0bb475d859505620a747548d970072443c7588391070a24247198ea70d72058c816818302f618b496e4595882e1b9c179873905f201242ca86f31a5a011c05482730d9e0bb46ca8e8b054a34f42e784892cbe1ace282965b1d31173e4a58953114a23040ad8077034a069c8958e308b2b1bc437986cf0b9e34b43598d951c1a3a2c74f812b00b64dd42a185571d321f0c284965f12a243244d4896b0eb61654427869908f61f7c45146b38de60bb414e8d971b32383a2e7c6f305da3a3c6cd8e131d4a00e4055805b053e443c7638ed507220e1471b8ec502c6005a024c2730d9e1b9c17c82f3082e0bb476980491d1e366c75180391c22443c76a96730e265bc471b40499da63acc13986cf0dce0be41768049053a365c7078713007202ac095899b01be25346404049882e3b4c7598d2d04e61b3c37382f90e720bcc1768d951c1a3a2c095805b054a34f49ba8049091225444cf87110f6a11ec1b040498a86365470680ab18ea31e436782ed0a0a14243ab8c4d1d321c4471885571332266c4cf81a71d3e25f4359894d117e01e49ea8795091601dc09088230b9e01244bb88d09da709cc75a86cf0dce0be420b82ed2132504c4cd899f129a22fc24485051da634b40238075020e505414e80e11b2950560708d969da709cc37382f3082e3a3c7528ed30542041ca188d30a82709cc36787129d7f11ecb424d2d9d7634b414e8d2a9d770a9c1598e8a9d6b1b3c48296f312193ace1398d2f0dce0be4179841705da384475182b31b2a3834017813d25c13a8e1768e8f1b36384c01994149c230bb46958d311a1a34646ccc0390e8134be37984c300421b3cb1e868b0eae504a373cd991d6e5b8c75d86cf0dce105c746875105da057475182b705620ae469796cf1d663afc70896cd2da25a92751cec30d9e12f4126824f001e00f401986b90dbe38d46978ebf04b6252c8508eb49b33105c746875105da36640ae8ec3049a00f41c88e349b33)) (q (ReplayFast.packedGroup 6 0x34b613f827d1a59354634095d695073d4417f8db094ef29dc5419057052e0a546aa4a8394ee35447b982991f0929de53b8a8304fe0a046b44a8394ee35741438fd294ef09f414282831ac1241e4838a772c6209f41428f32920f2a0c483828905223dda541cf131e1e0a5c78b4a7784ea09ec75d452f8e8614ba4f1d3a313c62a0c2c58a769b27093c12686b7001a0ba210ed487043936266c58d93070a3622a65c6d128013c2e78594cb0f761efc78254cb9da21edc767421d843a07ac17150e7870e439aa62c19f2a0548ae35c922aa2eb19b48ba545ba086185c8c854418306005c0ca89d0932f0f740cb862d132d50fe1ac8898a86319b48d95415818e048282ad05526d9504e032811ea8230f844cb420783be081a9fbc0091da14ca69948940a7b749ecaf853d5812241ca963c6232522258496353c18d32227a993c3cf264d3c1e8d789828bdb1e3c3858f068407062c074857d0bda080a9ccc37d08154dd60b5880922ed4cde22193c4a5ef05ac97b53238446064c8e252238c66473a8bbc679244623b44e691769e1340943548f08a61b16d406c9652a5ef1a0c2f252e38b5a1ddcb5152d7845655d2727c5bd04561e22726d463222a51b26a1cd431c9a0e141c48e4ea58f260496352c3a5864bda873c38d1dad008e41c8679266e488c42b8023014e033c87390e8a57f20ec3c788748ce318843384d439c9a350c1c183871ea90aee15d964aa53f187c90e528d8cb6195430c50bb8e6a1b443ae90bb2801372e6d88dcb05ee37ca8d6c66d235942a6307860b0e9a42a2922c683230947be207840d0f09474e3b894c4a37720bc450425b8d8e130c12d51b3a2be05bc96b51ab86120feca5551438b264f0289ed1672c6534360858d0ca263060c00593daa21b375c6d882ef1b95418eaa585ef24ad41869a88b7ca08322545c94f7b912e297a7bac0931db93bf60478edc9df34f9473f4ef7900a0df276ec2c526460b3a769c68523953b2e8af8a509d7f459c47291e522c93af60b796b6892713b4274849306ed3aee13b8fd29d6b003412a4eb390560dcc1df4d4f9a9e5882757c0c92c4241ac0fa4ead87ba4b72751c03f24893a7e34f85f122a53a5e07391d09c83554c4a786310b7247a4048848103b257340e84e338326113c10d48a9867654ac22f83c7084222a270bc4d325bd384689888749c1f0f4c0b991ee9b4b189c8d54da1a53e4a9a6ccd397221d281684e962894074c3450285811405199e0ba86669b2f077c968910d0409353e835920083b7076c2054d3d9f123c4c1c48f7a9a773c4c1c38f7a9a6f193c3a74d2f9a5e3f447c182751e9934be6978f3104fa3c52697c27705123dd2696cd5d1aa209d46a349299252410268ec6bd10620dfc1df4c8180624a3263cc0ab2055310e909917b23752dc6414837a94a700845b84997845e4afa4bec79b0e9d25de047823c92cb11041e149079f0a0a347b948cf9af22cc2466c0310301232e3129310914b1a04aec486b8192294c68648178d7a1cb23e7ca531a751e660ef91d28e1b08b48b046e7a1da4e64126463784524a922a2c67312c9105e0ef818b23a50b6e2558636842f1b643e7878082bb0fcc1bd40df8d9212fc3de84892ba61c32054c2170166394c080400985da105c37382f301be3a3c00496de8093149c9224009882e1b9c06f82f31d1e11ec20b86e705f2037c6ca80091d2e012469e82f31d1e0bb401d8c7b18ee1ce43a08817082a3834083813d028a0fac4218d2b1d32011c2a28e9f02ba02a443382518076450a054ce0d07d6011c2a28e9f01520ff40f783f71d223a541cb82db1226241c45e82591d16094403a8079003a06940bd8e308bb31b7495045cf8f86131414d87148a8b02a42a288cd05b5094625e84c51d361b743ed91b282bb09cc14d835d0fb63a6a075c6f3050a176206fc04900121b9c17c82f321be3b2c6d080df1dee3b8c1768039221e3bf40a280eb0072443c45240df85da0bcc76582f91b42094477c8039221e3bf436687c30e8222b4a7b8e17053a34dc75684c501bd03ae1c88e3c8093002437382f905e6105c176804901d6368483090be81d7242445686eb20c501260248e8f1b2a3a5c0ae80eb1d32149c07040eb82ba03ac89e8d2a81d71f0c0ae84730d8a13140758e0d0f32173c745886b28823a7a435c6f10e22266442ed0a10d15173e15285ce8f3309cc2e740eb80ca039c0548047022203aa0aec6c5020e04f409581451a56383474c80a9008e1f0c075c15d1d3e15143cc885d01d505766958e0d098a037c74582a508e61f7c1ae40df8de60a1c757404981be01246ca8e9b02ba3a5a42ec93b119d05767478473057e1ce40ae945a902f00ec0708415083e036c2988843016105767478473057e057474c8c7b18ee041c0958e0d0152011c40b87db1d3e151407588cb21ee0b6c1f58414902f1acc15f84730dba00ec20a841f1086353c39491b12d011ace15f847307d1012640b8ecb2996366a004c6e705f20bcc20b82ed0092002435988171b365b547674817856259ec4568da48d673a3c74d8473132d05763f9814506c900260ae80490dce0be4179841705da25dc7478d951a7a3a6c0048e31034e1acc74582a91a36383440b8e990fe605149fb4817808e008436784c12cbe0444b4746b39c62069c17c8d9505e63a3c01086cf0096) (ReplayFast.packedGroup 6 0x4394017803518b2333429f83010ba2143c59650e592d6332c02a90bd1e11025e2e58055002e197432c922f012e04c405e48cd8b8e172c0e188cca17b576463f50bb9e2a25ac6658f091ebe196c2e4860b114622743ef888302ba0e24664501f826a31fa805c4c327e93d7e7848f5d92d6332c792c47f18fd3c5666b896b19963c2423990bc90bb217465f4f098b8e3c24b708cd69e13331c58f82fb18b2394e1c98be518c9382e4b58ccb0b8e0e241c98cc918ca47641ef817e9c03172436c93009beb04e482f4db5829a31fa6d5c4bd0986131466692cb199d35ce023810f00e9345e356870e95bf171c01d9663009212f4667811b00f125ae1c6838f18ca335c4b78cd105222f9462c85cb223e25ac6668adf18892f9601b964495bf26ac669896f19a2130c1809426935721a4ab0496f8b9243724b5c5c70b9600c40c144a18cb2171c32584a092d3042408a8c5b18fe001c66344a1a58a12820bec17d18fd013e027825890f700bc2e580ab2af505f62e385cb037a05f22cbc5ff29a5158624489690b2d13fe088850912d5128e260850b13ea1c94513446f85da0bcc8178d84880b25bca3782f11f610fe64b78fd487570eac17d82ff05e23c921d5c2071b6e0bbc6e8420785e60bf46d54007842604d4236823d10f611541ca800705da0d8444880a985da107a003c007042611b443d813506c2114c208889a800f084c236887b08aa04d411b819728ae08f422983ab295e538c354846f0d4a18c4a5b832908421ed43f587df1122101440484a32462493ca7a81bf0152197c4d593cb10421ff4a5d81bd059652dca7a816b01ce081c5f283f917ba2c145118585000d0fe6b2583f92016143c809420788be24f449f909722ce239427f91e5040e21cc56f44ff927e4554472893d22ce495c5bf867524a5128ea5b80ab1ca613dc06e440588da04d4109823d0fbe1fac43d8455046e065ca2b83ab295e538c354846f0d4a119ca3681bd037e1014055939d09ee394a202d231296e128c87286c30f6a114c194842101ce13fc20285611a2e14341f98d671ec60e147a24d67871e5a7268bcd73071e359c1478d169ae736e41c283f31b5d359e6b3838f1a2d359ea00890112fe0e3c7058e070de213143894561800e15846da8e00800f09cc3ea96a71ae60a44003456188aa1584784838f1eb915863da85610de2409c1c78f5e8ac31c3c4cc899b214223ec9fe8f61000e0e14a118f4107623c52202c4051bde40546b38f4d2022006c14986f128ba0912202c3f91be637d46888db11be20a4c26290bb17ba3034b418ac687f31434a6d901f1ad640647a884c526e10eae109846d10f61154229813528ae08dc11e86a90d4a18c48ab889b0fbe10141d589ab01530fe405444ff97ca521456544058fbe065cb2984ff13564f8c05487d5080a0f0227fc7df032e5974a5b86130ac213fca82818303ad594e1a6841ea2af114c5fec411163d21ee2368135042608f435486a5046e18c4a2b887f135621ea237c63317fa11bc8ab561d8fea170a4d5c6930cb226aa054c5610152156a43dc135110202a443d55618dc2587243dd45710f6156c440813504261aa42b086592ca54f2e09a805b2ac24f2c05b855b0ac12ffe2c7859317fd4b6e1f98d42a2af4b6c8ab84ff2a092ff6319809522ad28ae5fe858b0b0e28aa5feca270b262ff2a42c1df2909156e34986090ab61992a71c7f129c5592e6f7965f1be5538e109813508da0d84a7183f908220fdc11e86a52c95597e2848decacbb004c00a80faac9711b444d846d026a084c11e94570d26592c3329653aca613fc07d54e388da04d4109945708a6597411e965f0c12538ab2fc213026a515c23694b71a360d8c16082bf2cba08f48298453089a1a4c11b96870c620f0430c953302c6017482c93cb030619ec332565d842611b4229813528ae196427f80fb2ca608f2b2dc6130781594e02c805d0d4e1a4c43f8618ac971964304846d026a084c11e945729c722043548560a0a7414c22654278a1e00b2853c73b214e509aa51c01b022e01d24b5d5f1098243244b5965c920720ac4814dd9a94637622ead4e30ba94436886964b1e560bc478f564b85f60bd47cb563dadba5a32866ce951d1e11647494f8fa1b61ac48668f8ea82b0cd4a0a448b8986122ab1dc0ab025a155cb6156318fc24d7a270c42d09c15686ad09688a7eb0084b1e47a780424fd2016c02d0f4d50be00d942e92fb19e49244847908e25f2b17c1972d7d58a611796bcaa871884aa155f18d9e597aaecc1472c75442636891089b670bec6d954978b96525a4dfc2f9137d123636b848ca15b0bccb30430d861a42b28d5d0fb2355085e39e8216aafb0c6cabe415d87420572a85c1272a15571e31095c6abaf13f4b3b41cf8586073a04ec033013956664259598a7ff03d49ff55838622560aa96c0bb2a5957363ea86bb060d56ee34095baab4f057cad3558d90925632aacc6812ab1525e3069496937f1ce44df538581264e12accc82b2b312e5e2168b96aaa700f40bd448d805a1232a83c2c703920b22961c66d258553762c4962ea747077cab452bd83264f6483d5057831e365a7bbc84b25793c5e0d380769e2743b4b6447a78dae1e9c4c84f0f88d2113a75dc6d10489231675d88c52bbd3aee012850d021a033a6aed6e70e89355617e82ff1b29))) (q (q (ReplayFast.packedGroup 6 0x17fc04b803509ca0d8c2db9437047e0ea4110424392d6332c00f81c90902316c1c98cd700520a4c6688b2d0486331c24f828d005e04ec7af88f92142423465f82ab8556337a240c39319ae007c5968243090231fc292887b093d14964b58ccb003e07241218b2d0a4a014414985ff057a11fc48a809f01fe51941b1448192d6332c00f839319ae014401485c7006a1cc425e90bd05263344365801f12d6332c663828d1ebe2404240897f197e2be41558f148a4b04c4093849f93560c9a240c29319a21bcc13d801f006a24044bf88f921422cb412185c7198e426462d8481094a12f426d831d0f92333a240c6e310f60c9a18ec6cb04f61bcc388429382fa31944b7839319ad05f600f803102f901c60a5813f064d007e32c86090c9617fc6228293063a333c2408c5b0222149400f86d90dba334c29b8ccd09ce14242608a26803f0a4c622801f04f232fc37f831d00e2331c4b58ccb057e394c3f387db13f1007e292831d199e31142408c5b0222011c30486590ac601c4663896b19960a4c15f849f003e3d7c4fb89fb11fe15d4a8c4525863a333c622848118b60444023801f0a4a12f432d944f1ebd196e149831d165a01c4663835112d6332c15f8e528a4b2cb40388cc706a225ac665829309df0afc397448180e2331c80f8c45052601c46638d1b197e09e4240801f1ebe240445a88ff12a20c74667896b19960afc59682ed0cb619642e485c706c61f9c3ed8cd319aa1d3c36895f109c61c7c6668505225d12060388f5d198d0c760388cc712d6332c792829300e2331c3f9896b19960afc1b180711b6a331a149c071198e127c622801f12d6332c66882931ebe23fc45f8525020e0c7425e84c51b5601ac6678c59285e25a462d84730cb6182c3fa88a1250a170218eccd10a4a311400f82931ebe24044bf86cb00e2331c24f8b2d12d6332c32d860b0f7a333c2778cd50de21c443da87b719a6120418e88a118b225a444147bd8a4a311400f82931ebe24044bf86cb00e2331c596896b1996045c0888c5918b60c7466987c32c7e1c4465f86ef054a1f52277c071198e1f846688525020e311400f82931ebe23fc45f88f9214225ac665847306c60a9465f804b09de01dc1ca81a507cd1496622801f05263d7c480897f11fe22fc86586cb00e2331c24f8b2d05da25ac66587bd199e149466a87c100ea011c0258c5b197e0a94a0647c18fc2311425e8dab18b21f0428280cf014a316c09c93188f8312f46da85c28a4b25ac6658c45003e01c466386cb05263d7c47f88bf120225fc3de8ccf116a127c59682ed0f82149466984731156165642785948f831ef46678075008e012c62d8cbf02720a94240905e8f7b131403a80470096316c65f82a50faa50343778cd50f7a1c42038cc45003e2cb4176828b1ebe23ec48d8071199e046c3ec8cd50f820d023eccc4500e2333c00f828b1ebe24044bf87d91e1233423ecc6f91c0231140388ccf0236007c1458f5f11f6246c47f88bf12a20ca424f8b2d05da090c2e386090bfe334c19395f10f8e33341a386dd00762b7c22b84a52926069406c824118fd01c6622801f05163d7c47d891b11fe22fc47c90a106521f9425e911f19a229c43ec8c5b008e043c03887eb217632fa3f5c1a5165a0bb44b58ccb04b20cf41ca845707cd1f6662283290fca447c6688a710fb212f424f85570fd61702538cc4506521f9488f8cd1097a335483c810f14e2316a3f2cc45003e0a2c7af88ff117e0ca4596896b1996090c6b98c5b21ca3164193811500ea012c65f915719a21b643f282ad232b1bfc39450e5988a0a2c00f8f5f11fe22fc6b98c5b093e04b48ca8cd121ca29c4917c7d926bd29c66688c45003e0a2c7af88f9214225ac6658cd52b2e29c2872cb2d05da43928cac28b003e3d7c47f88bf1ae6316c480897f11f242843658af919aa58ec3458cbea2af331c59682ed04863164193919519aa1efc9b8511f965a090c6d58525064d1fae09b8c7e893f1fac24f8c44a1cb1414293802d19993c56a068cd4893f331c78a849ea1771f644b58ccb055a1cba83cc01f05163d7c47d891b11f2428459682ed12d6332cacb8cbf055a1bfc83c8cd30f760d0283cc6d90fca1caa24fc01f05163d7c480897f11fe432c47c90a1165a0bb432c85c70c96333c08d8f0919a241e425e84c1199a1b74b31849f0076141429e8c590fc6546c06786ef0dfe001412e8cbea0f325ac665811b003e0a2c7af88ff117e35cc03a8c5b009629c665f82ad14e13c2614587c9098a1c523f5cc45003e2cb44b58ccb0fd612047848273057e0a947af8cd1197e23fc480804b117e25fc78a8ccf098a58fca518cd3063a3162292c5c7097a130c66685252a691fae00f87b50fd6334c36887f119a20a4c7af890112fe1f7c3fa8cd5199e1bc4a104f099e120d8a7afcb2d05da091436a86cb19ae25bc6684f099e123c563548c7e9e1325ac665864b0bfe1aac11883e89ca7311430485ff052609e46688cbf0e5e1bfcac784e6965b3d7c596841e9c171b742734b2d965a3c2458f907918b2382c32585ff028a05043554e0b965a22447af83611e1136ae2e38daa965b3c5470590bb165a2b8483c8c591ca63c5283cc30110ca334a596cb2d04e63d7c83c8f08965b42ec4328cd31e2a25ac66586590b8e192c668827b052632fc62288cd18ca) (ReplayFast.packedGroup 6 0x11ec2ea81fb0ea202fc78596630a7d254623e8b47103a18b44a849698b0e41a49a8495183ca22c4615493b95a645645d849258cf21a84375898280472ae49a880229163187490e48ab84c60f0a43dc17502de29b242ec00d24e521060cb8a0507891ef641e88490831132e42487bd169a2234265884916a918de0c688b089971ef44248bb90d8e132c424888f1791132e33c883d1092198c32f88350c9e2104534816f22be46cc4c18985131a202494488e522aa255c46f88d925a207d442b88cb157a02fc3a887531732110c0cf8bbf0c6e08848c4853d1432039c5de856b1b4a4f8403587c509952106422883d1092198c3279337108219e441a885510ae20249448753157a18b45df81df0dd646244c1869b177921064e588eb157a51ec9688bc702d61f2240ec845109211040cb83dd224642bc0ea46c58d8a0f123f9c6dd0db646123f6c66d2769026e007809a8fd708bc0cb95fe8fcf0f3cb4f47e5907a228a3f0c62921ad1f661e883d3149d1f2631690d68f83203c5d747bd907a21243d3c4570831086e0c9822704351cc602d93828dd719e441a864f11ca45540fc884110a91b1e41e8b928d8b0f7c6af46ad927e117a32dc9311279192e2e596988ac710b4a3a92568a4b1eec4be44eb9076109c22e915d25d22512272c3111ab1127e6388d090ba23402240c6cf0f761cd4287875e88ff11fc146828b189d11fe61f829919650d96140908c857b1bcc38742b5858e241c57042a38e7a0a4e370892484a7171c30485ff04a5097e1638aec84a756f4a9a803509d900a601488f8812f1f8c04b42498de21b1c14b90aa84870a8468941818426114a0bec73b283a1efc378891712761e5a04bc865113501de14b942c8053436c874401f86422c7a00ec01f193a00a415d801f193a00a4019801d198e19642e485c70b96192c6688077199a025c62c818119ae05f446682b718ca53ac2e88cd30a7e143c5868281071632fc66483a306f905f60be801f193a3344665801d198e0a5c04b8c5900ee333432c864b0dca334c29f82ff0a1e2c3c1248b3082fb007c64e80290302335c665803304a60a840be8385199106062e485c70dd2218c40e4097803e32740148033063e443c66b88ad17ca0adc6328391199501de00f8c9d0dd601dc2e3801f193a438401484db256e1964325853d064248f2014c01d198e007c64e86590b8e192c6228181034a00a4668825f0532090c1908c5919a604543e28097199a4adc870853d0b5a16bc51d40978a1e1e9a014c01f193a025c6658c45003a331c32c85c70c961b7c4b782b90052335c4569145125a53fc0058c590642333429f8c6519a6143c2e88b0d04fe0e2c65f8cc90746330a0c0c01f193a025c66586590b8e192c0c086df12de0ae466b88ad228a24b4a7f8c590642333429f8c6519a605bc53a4181803e3274622801d198e334414c824318b2045412f82ed0642334c36287c50302333426196130a1e25444d4899f0d5a1c420c0c01f193a19642e385cb0c964adc87080410a7a06042d685af18ca27940b98a0e84bf3344121801f193a311430485ff247a333427584c3052626aca7e8cd704be3192149cccd18b2007466386590c96334c29f82ff164d097e622801f193a025c665923d199a130c00e8cc70532171c2e8825b1612252c14f885c848700746638c450532007c64e8097199600e418f8dab115a0c8c5f28255221e48f414f8cd318ca1b0c66b8ccd197e1f1412d86f32ba61c4204bc01f193a097c632809718b200e418f910f0722335a04bc09719a2311400f8c9d078e097c63281a70bfe18340eb801d198e171c304811504864adc870923d09da0c842d685af19a61f144f24243803a331c6228115012e334400f8c9d04be31940d38295199a1e9c2878cd3072226ac66b4097988a007c64e83c704be31940d385ff0c1a075c00e8cc7052a025c12182a318b2007c64e86590c9645144968321199a14fc669850f1495097e2e385cb28c1090e1e3817d070633220bec5c90b96182c306837f2ade0df204bc01f193a1b7c03bc039063e0952014c2b92c91007600f8c9d062a007c64e807721da00a4622801f193a01dc88a8c65003a09cc14e82b1056a32fc6658cd100961bcc04b8ccd09863c5c45c90a104be0e541cc91031991025e00f923d193901de014801f193a335c04b817d04e60a7415882b5197e332c66886c7244a33443798c450096333401084c30e2626644cf90a1117e097c1e6807682fb007cad68c9c812f007c64e8097199605f466886df2ca905f6632801f193a025c66582b1217e33342e88029188a182430685ff0e12130c275817d03a611fc12196db18b1090e2e38b290cb2192c05f80cd17f614e429f814d0fda0d920bec6090bfe00a438484eb188a333426186590b8e192c4f08c7f0282053462c8ccf0a72142c5fd409780523114632801d003e32742e3860d0bfe0f1c0d381d7012e09cc14e82b5197e334402586f30d8e59cc66690e1097a4d8204bc029188a069c00f8c9d0b8e42fc66685d1149a0a0c14d8cbf196a3342014c01f193a4ecc00f83151939007e00f817d18c9007e63f848100520a4c66886cb003e25ac66581c904860af40a3847f013e12f404b8cbf04f61bcc7af890112fe1c443da8362812f007c0a3896b1996072415e809f08fe0a4c32e86090c1a)) (q (ReplayFast.packedGroup 6 0x32ea7dacdaf1e520bfc7a248178d72205a7cfc22f07c24b027ccd3ad27553e5e8868b0907020e147294f5f9c120e2c6f34f5d801600440714f35815e3cd242fc32310be43627acc015001e038a700ce011c953cd601780e29e5b171cb584f258d7a20c4a584f17915a093442fc033029d1d8e434885f0ec516ee2dd91e89cb30ee41d88e0b900e50ea3b1c8070ec532ce7058cb29b270714b228e58985b004c0058182946b257c0578926843b3c9478b821d08f611dc43288891126219c23e840f08263cb4336947b146a23944c194f30d42188c61b8c2d0b0e164c6068c1d0086290251ac66d03be4b440fd957302d602fc06396cf124e42dc91e8d930a7e4b0451a4f2d843a222444a8c329e4b08744448895081e30cc790cbd11e371fb45464f17843a11ec23b8865111211a444a889308fa103c2098add17a230cc61b91430fda29045468193043e521c83d8087006e3c5601e83aa9e1f3f0c79d82fd1fdd3b460048ee8843b087444a840f16ae2ab49068b8e843b11f4234847b10ca103c2098ed1043a41ec4af803916f53b46209840f08fa11a410e869708f6216c432800916f6257c648967d263532ce6598f2a9d8300dc01c8d429a0318b47874cc7998e34026d3ccd724b9366e12695ad010d257e0048d5512be3b426aac0091d81257e1778e9c924f249c6aa8e9d05f6369a493ce8f124e366a1d5c3ab12bd3c3e341923d1b324912784c6830bd53be61788e671cde0e147344eb580660a841264e7b85fe3e5272fce5f1cc23ecc1c58fa29cbf397c73283831f51397e1c883851cbd395e1c28d869b23397417f8d849b0f3e846e982ff1f81101620282f105f239b2202cd8705e63642172c2e505c61adc75a43f9880a0fe26e3cd992309257e4af8dc706023c6a6e3cdad05ee371a680cd011e59382ea398e0a9ca736e41788f269c173c7c1798f509c0332741798e568053029c01495de9b6b0bf49f294d51df136ae17e8de7070237ca6accc290e59346668c8d591cd20e1c7e14d59871a0e047334d199e564f9c7254d09802a003c06d4d019fb20bdc7cc4cd7801a3fc266ac0af1899334e1c28ca499a306f4667c03102f52a0e5418f2a999b0bfc7a84ccb872639a41778e609993402473d83931e95331e6638f5905de3ed2663c2f31e41330e3748908997f183430583be996b0bdc7364cb3a8e23e5a64ece631cba0bf47244c7f9cd239fc1798e6098e32174b0f934e98cb0e6476c443d887a1ca43fc882d25bd316e220962e98b30eec3818b148bab20e42ea491580a2040407f81eb278a2452422c8450ffa220a169c7051a25013e16990f9009d2c56135826d105e4a72459ce991dca0e0476d48afa6d2067c10f94c51a3a1f52043c22f010e0742412c5af0efa14ea411c77d0d0a57a239bc737051e0a5479947379fa60a2c7a745638d9a22ba283c42d24ae208c41285f3106e1a3433c81df228e17d42b196a911e24554459897d0e6e1b3417f8507115d158e0ef85629627453490741e783ce2a3a573c66b26a2161c9674ae5884646dc32d966a83cf2b9c58a8ae50cd610bc0f3818f1b2e4ab491d816b11e2425c58988e522aa26040fd866b1072490c34f863d10ae202430d850d231a2c3a5a7c68125dd2d06117808f06a6591c16286df059916f69b2913080f7523c03d8f0f111e523c03d8f0f0437221c20c407b8436523c2de8b57172a4d145a4883b00f6079c55645bd8436523c4478aad16d210c689a8b48843718c40c994110832523c9f888870b7a086c5ca863103265044a478b57084e10c459f45bd969e2dfc9038b40843708c4443821b0ca2421431886ab0b7a5234a478b91172a2d245b991411705313e2c587530a2931161ac9578937713dc4dd4c2b87c24eec0e84c13a31235e4404816b1501301611a957497f72124205495f87563cd47cf82f51bb9238606488eb12be4a0490046cf8d9e29cc4708760975f2ec45d78bc78cda2ee6908903a970b0b9c98382e503e219925bdd6cf2d99231618088c496db05840c14b2d9b960be41808f1e965302c46264b2789a60882584cb09164e3f341c08f38964f0e3c1c28f28961b37541c28dde96133f5c79583891f852be67e28fd1070a3f8256fc6832a292a960f384252b3d2a0633c92d494eb05d48fa906d0cdd29ce3678027091129c605a80fe82230444089811b1a31044669881111c2529b67668d39022a368a526cb75085a2a92525c7df1105289e638850d18d92836053827905ea429a4fdc6850a7927de0048da71d820bd474e49e58d02472a4f0c9e116f616345b649e18b02162450643218dca0c8481749c785e6043c4d4d0ad12d74ce41a049698cda446c0fa45158c86191491085148d8f2a0430e86211509197e81b817e8997197c3de888f0d8e132c89c8b8e8cbf197c530495183ca19e4aa29242927718a481b49259c161cba458c8e30be25aba43cc26d106b002c945481d950a29cc53f92c714f5198e47291ec8cbf1ef444686c709961ef432f847d111e198c99b8835103a24ea41ac88f106a18b430d89c71709197e36384cb0f7a197c33193371559197e23e915912a2079445891590cbe2ebc31689250b1a161c2c98ba5174e010c50b465f83ca22c441a86790cbe193c4178441032e0f7440e83bf0c3618cc316905910f225a4a798c051826003c4c1858d11ca) (q (ReplayFast.packedGroup 6 0xb3453b8b0b1622293c16d8af28293589422b83e701f2484415a87490892115c1f381ed10924e4c12f88a3029210441b541498e92115c1f3825f059a10440a442b581f2112422b962507ce07b4424939304be484434a8ea52a9247640f6841107ce219c3a28149059a2c7c45691f2829300cc0a4862f04a9052607a927702924db212fc90704bd03e622b87bd056a0ca459980f908964a4c54286f907d248ac62c91b921c20dfa599c2b508ae2ccc59cd16123be4742599c2b50b2f0ca4b128461128a460c2cb42b5856a295652a88e523ea07945ab4a559306165e81d8b8e856b115c3de844903da0ad48db87e528b63b3c1f3939311461814309882d048204dc8a1812f21160b14273841124790ad60f684570f7a1a5437c82b522c247441208129026e228c07a812f0f5a420c35b873d0e8e1c9c4fd8867082234ec2cb84e7090a48f41d58b3714aa2ce4599857b02e2496a15ac6f903da112422b87bd0b9a58941f3939324220ad484180f524ee181c30a88a322c63bdc15d86df256e56a43934ef78df2420c07a936d24ee3bdc397918f241f10449834ef781ea0b14044814982924dfa15ad62508ae0f9c908844903da1ef49c986f91d4a552420882b5228a0aec36f908b243a095407a800f1ded0ad637c920f279a0ad2907d20f05894876224904706fa228c40284110b4a24240a952118b9a05fc22b824102ea38ea907c09301121c9c83d86b9025e480e823837ca3e72d4c1fc51df826a0902542c2bf055246e207cc0f9150a47562118b48a37320bc225946a950b52d454240f9973229a407c8bc8a36f20bc22587e4a2874644a2d86050c2620b4097813722853b3e76791908fcb1f944414b5390ca228a542c5cd0d8e19cc34f8a8516a62ec2767c4490c2e49da752c44903da102a698cea51d9e0a1c69851b3805e588c06e51ad8a3a14ac33249bd8026064497a40df8de2037a458c1df23ea22c44de519f8e0a1f521f8c16b2641008e0f2802310720fc28bac17526cd310e1e781ad23be54aa5a9c18d079e310c5a9516381ea467a8abc68709a503e60c6932681ef03dc07c801691af16c4af743d787ae01a423088d7023945362d584e680c703c40315149889241528a1c9250e512e2ea9484af25fe1e92499c933171544e627e874e9bbb11ec6ee51318d322262897c19503b1448eaa78156a23f1d5c5904e418416390288dc00b2d6906161ea8184a207455447296baa1f323b44049634939324942764859a73e272442c4125a7d63ab40b5806503ea479c092465ba61257b21f7c65b07dd43a608c86a0a1cb15f435050e1802609b285fc66d266142f6063833123f930166029330a1770794336842511de117c74f81fb0232042c8ba4e9f91c6239484b89831d3d2fce9068bf2a157045476350999302260c49888e5171745545c5508d8446458283cc7930ac541b63b29664893b16b4a8f4491905e54dc3e8879f2ae2124424e863520ca128430c50698af649ea833c98329e5417623e81f903ba45ca72dc0d32405385e92c92769b971e3c9f64d6b818e07d269dc449109207b430a86130c12385c93b49298792108c9eb91b90be217bc494893c980b0ceca5a49b9844e18c475689b900624faa5c5c1e52cda19e48f9924296ff0f4c22e49c3aa124abc8334959887e41ea2fbc8970bee2e42457d161115d17de2fb888f1729214641b91631386274a2fbc851180a08d43c4856b208217dc5be4851846a1e242d38b828bef1e3c41b86750ea613cc2fb8959138221425bad52d0cc921de31882270326074a3d0c67d2395116e02e86090cca156cb49408181ea02042d4906904221f7c836421182ae00bc0aa4081a0f2088c04082110fbe116a3b1c2f91ad5116e1a8841f01ea47442d4948d26f615944d0864d0c06218c81c8421065240dc3b1845b16d11d8e3638945230653cc5c744b59a76396a121c7e3064d084683c82111b96523444e4211810203d42d4841104220b9c983879d0ac908460408411044641e42d4824302760c7c00b80390b52104418f80f523a208441f38edc863f4dac27b8f5c8423104407a91d107c60c7ca26821107c6219481c8cb2863f03d48e883e3082216a49bd89a107e6184c25a876320720ad66598b1e8487020420880f523a2088c83c85a902a64ddca1b92f304864dec4d083f30c2612d43b183ab163d090e1f19039221a08463eb82b4810341e407a85a9082a10641a8877501024e049bd80d50f62054c0198326810341e420a84192b5e0d441118dcb01ea16a4a46869708420844846878b0f42113c84c9553063e054c01993770486218c433801707d2570404094970c6a4174410887716ca2d3452d8b5d16be16048d64af19cd23f5c1c58fc290ef1f6422e893d22ce21dc5bf8b7515e22e2c8a48a64a133113c3d8841508321dd41a8832702760354a53817b096e018c1d483b110c6350a846c77506a203d42d4937d23aa26843fb80d5096a054c04480332a221cb26e5c0f50b521e8c9bd8449110a10623b6c6250ed92cb65968fb11b960bd47a8507981ea16a41ac822902ae05540179068a0db03d42d4856513421984b0b506981ea005c9bf933f26d5417e7ac90f0a0b33b0c75082ef1da9407e31681c321853fc62e3921f2b853f667e88fb505fa359a7e8c381070a4ef27e2c3931f9932966318ca50716) (ReplayFast.packedGroup 6 0x8c43188133112217148fa88e311ca425c49f820508ba061c1e381d90293023c19c41338f7a013421681df0f7a010424985b923ea2ecc472948f127e47c458c404d8f7a165c020823127e218c43de8457029219fc44891f90d56169c2e98193211a51fc868903d026610840b581d916920f1c02645d395962b5c5638acf02ea1e3c4b641498f7a05240b8cadb116216e20a4c04104621ef484690d10842124c2dc8bb2818305d43de86730182555c53040c182ea17340bf87bd0082115c2e985ed11220524060817114d117b63de88b10bd9174e2e6817f08ae174c20c8149ad8e40e40a445ed8e1629122e9cadb148a20dc33841ad91222e4a0c4caed16e617b45c140c18f7a0104060948d10a606b2060cb910f7a2d5c5c18427242646a495f406787a618840ba8673067654ac75e89c5127e01ac033818911ca1c5c0fa95c72a862044060414984565b1c1f38e3a80830524020859796ae05c641d842702ea19cc8bf88e31262413c472893f22ce21cc22e85ef070a582a020c149008219cc61986c717a105265c78149171e40ec4c188e502e2174c8468a1502ea45d40fa85971725174e3de8493169105c65c787bd2076260c8aa871711ca26048b389610c3a19cc22b91f50c8619148b28b4922c2474412080e7026e04a40ba8a6101ea20740b885d307a62e0c242932b27de17e45b9924b23c62df246cd16f172522c62168aac90eb2af48b78bce90a7109ca21482383be079455e41718ce629845c981712a86215c0fa84850ea2143c29d8b7c903b2e446e58b828f7b01045ca477d92ee54ca3bdc3f507f60efa2bcc08f2a6513d62bc84ab24d61534a8484f520f11dae4ee861f12f51c2e1e981712b7211742fd93288d8f05d45dc46a788ae10aca228a9e8d4b209c4eb462f87da0f021f7c1e51076109c1f74609832a01f40ec45d7844e5552292c83711c623b429245c5885a05d447a4525a2ce273429288748b7319cc407914f12f513b64ba85c4892705d41b5c3c92cd1013641395b88083013444387a7009a222c026888709da0dac0ef911923ea23a447689b5139a010430495370f160cb450a8b93172249445be404186d6077c8fa88e5127e238c2e6881909da01040268631092654dc7bb878b065a11841e88a1517262e4457688f3253e2e0c5b9859b1715124e88c93552bfa22c21b5c5cd103205d42768041009a0cc431884cb15a22b6c56b89ed1502520c19d893f1366187c93c845f08c22b1c54b8421078e0f2404a8ab7032e20bca9b8f77265e54c41e1878b0d52335cad3870324a2060c8788acb007e14ec249836b042d13b6020804d110e4fc4445833109da077c88c91f511da2734304948f23ea23b44e688e5127e239c4b881750b9a01040268231110e20649f8888b0ce618bc53a86a52d1630d460488530bae16e4a9346a5a4f22c6440794ac8c5f306493c8b0e8c132ecc9aa8b47295a2e9a276c5cd00820134118888710324fc4445845715a22b6c56b8acb29061d4c20f861f1e1a2b1c192957d012216e40ac44e9a6922a5a026cb8f009a0526a3d8aac809b05d4020819309d219cc0a484ed171e187481d91511d5e26044c1898d102225844728717128e23648fa917f03ea174c0ee864303c202fc06384852c22165c5df8b25110a1df44118bcb0a7612f419d85930b3203040918bc3009a15222cbc0c717f9151606496b3207d13b650a814982ea01042e682232cea2e3c81d8983131a23944a391f503ba4a94123966b029113a65c79175172513364078c30898b03245be449f8e1613321f7c3ef08bd0ce619c8b9089232b5c196960888532d5c8308b9286730ce4576436b8ef61daa19bd60915590cc6113921a865b0cb45c842b584464b02123d1d516ad086e50a833715d903e650a8331163d0106530804101f2115c10d40f98c42010444380f92906188456d81df1c1e45ec8fa40f981f2173402088871032115c3de817f02e220bc34a819f2d8e45848e881ed0d4a1a9c354845b0c3231b463996b9147106b62a28aac825f033456540f981f205d422b83e72c4a17340bf8041025e221c545412f8b9a213c40794c681f30104445804101f204bc44382b4825f4cf48a540f98b9a05fcb12845707ce05c471d8041045603e44438b9281f305c431085cd109e20647408a3926aa310cb45404194c203e40b8804108ae1ef40d685cd02fe1b1c4428819048e4a4c3ee87d10fae22140cf869503da45848e88f77048204bc094849122ae17fc3048c6f18a631b461d84ed098a289c60041ad835a298216dc82f1092111c52542b595b610a45d942478ce62e3c34f898311ca484c5ab41ad82e217343638673171e1a7c4c288df035a2d220a4cbaf1731010602080f994c22ab498b8b8e8083295422b80411672165c020c1ed10920fac07c869508ae17340a491612a6e067c8e88241114603b407a80f1026e04bc094817f2b1a01041f483a3048e0b2491e90a521222d4c433853b09a6127c00e817518de314c6358c670f8a26fa020c1ed08ae05248b0824123a203c407680f5033e56341b880170b9a05fc094812f026e54dc3c588a301f21a548dc87030faa1eb4167873d10ce010429d874509d220740ba83d318d105260f68449109203e42e686c708ae58941f39393242205243f2945b1d9e1814309882101ea04dc0978c1f09da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59ac4bb816b128a2b2c8c18d7927ba2b1a16dc2db1691158e405856285b70c2410181ed0bda03b42158b8f0cda1ef41b5966b2bea05ac4a2864523061a7c3118a15217a104416d47bd88561ef41e495f7147e25dc4528c1a8f7b19b4215966b2bee251451f8c2523064392385d5f715b50c2618485ed0e162d24380877915591c2e51383098bda0c245ca408589f635e424785ad02ee0212375c6811af21bac9f78c0c86130284101862d01da2e3c44283090bf322142cec66d1726215450a430988ae452410180a101da2df40f6844910924e4c90d81930d2e18b42e384570d02167422d866513aa186427c84fb291620a48e080ff1d4a1f243f98051083e0c0c18481bf14ee092c57645ed8142080c22b8a390c5a064c0f6822322da310c93693d907790b6e5048b2b2c42233a101c04117110286530820301420b6c8d185ed11625a7a16dc0a104062b4c1e981df031610b489940a181422e52101ca610142080c16d854f01820f4cb4f454f8fda2f4216dc0a118661ef45e442038406067c34b80411712171c22b916103da474412080e701ea2e3c16d86831086566433284f122be26044b085c717065b2c9f785f916e6492c31592330bc649f45be42db814255da101c0a1172a1c2c5a440a18a9e2e3c05084570a9e08ec3f38b8f0cda03b4a9b82db110a54e43c587a314c22ab45c1862522be077c0c5925f0406260c0738a1511ca4b222a7c7e701da2e3c5308c4f22be260c472898112c222145c9953723a21e2c3d180e717065b2c2a789a48fcf1f9c5c78b4914c2457c1e789888fcf2b7c5c78a610fce2d22602cacf09562b1a56fc459171e29845a4816f26b923be32189a481db115c07688a08e8f26fc5a44701a26a27b22afcadd226a2ed20a4ca1911ce2902076cb910e8e01045c480ed0c5a115c56f81970abe208c5c7866d16ae1c040b58c6d180a2ab455288ef078e285422f814903ad31b62128aac8e032c94556455f8b8e18b48e7882f032e1a548db844b0e02228c3418c69130e1eb42af84b7208e26b48628179231531a60cb86c58d8a0efa56fc74715be2e3a621c193044640f256fcb57119724a45a447a5a26a24a455e4747972201045c495490d06232c34a80ed0c5a171c51c81972a6e473cacc870118862b7c8c585e50f4a1b0443080570e8a1d1c0eb953303ba0f1c19c8461127e25144729183171e19b435081fb0ad615ec2c380bf0a7a303a621c041171203b44659549147254dc2e3862d239e1c04223882f0d061a540bc817718861eb43a281f106ee31661fe88409887171c31691cf105e065c91384b72b4928e65a491351559289e51c8ad29197112442481ed01da064c93b96750d2a01045c4862d0b8e5524341866508b6473c30c88291196522c81689d515be54ba465c849241e3a9240ec623158d0286530915f1302425c55680a116ad03b60768b8f14c2289c55640ed88ae228422b8041171203b4120881d18a62e3a40ec6970b8e07b48a4884928b6410c451819d0d06199405b855d01fd03b65c78a61189e07b45c780ed0d2e01045c485c722be232c4c0839523a2258462180e701ea1a0c421866509e220745ca40ed971e03b4629ca61189f1fb45ab40ed88ae01045c484cb2a921a0c0768a6111972e3c269c8cb169103b60f686970b8e067c8b091d1236e03c407680f5026e04a4269958d06e2005c24d8b530a75232e8af898511be232a621d15f13022d248e880e701ea2e445ca8b93170615ec9544c3b82de26d2288c75312b6455428895212959307e9038bcc9773202449d4bafa2ce141a5c5c3851d8908c6118951c8beb03640a94525885a14942fa4b87a0123d2c1c48fea968b3bd474a83891db12ce67628ed507123a3a599c3f323012c963368e9f22fd2c4e404908e8ef319b40ef877911e223940fd9097130243a4b044b118e9e578c32691a723152b96311869e953f062c1e9913294eb4a842f445178eb20334ac5934b0c86145a52ac62325d9293e0bc8d50949743f43a24a39a26a2d1220bc627082d17c69688d9711ca17c48334a2783165b2a4eec33b170d144e404851293af251c5a349d5a6ca411a4e2c7ed14c526fe215885308bd26d62118ae52b4659aa42ad6211d5e353c4c6898302d6191424291552b0e21524c6c0c92c42353c4c1864312b640d24c3cd270e8925de8b5962092eb41fc93345498cda1a844c0898312c21bac2a449718ade17149ac46eb8b8e190c27886eb0cc925b699286a0928f032462792d29267109c4ea92be91cf109c336883b2d5a45fa429c93d1d7e24fa408c8370cda109c84c96ad20c624cc4e947bd9076109c3de45efab6e17ba3dec16f07a617be8ae845d0bf617bc8f0470b82de0daa363c193044645b40f6926d002d17164c386a08b7305dca4f459791ca256c8aa8493a95a20243a9849310ad125691e8d288927551c8f28485206505c624a85e8826735e49ba918880cf442c3c0404d96262862020c7bd00ce10b402680410b7206b42e240678f7a165c3de806709262ab402092191691019e099804d008229840338891172104ce3de845702e2106436387bd0082485c21084930b7204ca363cb930f7a20dc3388a608bdb0f4c52245d38856109c5cc41ad820e06b4196420582d607d2099cadb24322eca060c42716ad013650a80c10f7a013421681df0082) (ReplayFast.packedGroup 6 0x2024233816b03f2238c2928bae83531914102411d90de03b422b8b7d113603b45c98837035a29840cf80a10c52393c50a80c9040a23744b188d304121084060927701ce047410d8459061203240768b930cf207d40d488e900ca01ac08d895d16e64ccc39289c31705047606491dd02420f5c08e8b830b0a2bb4032933316e5082605080ed172620dc102893f035a2dfc53042058cf223948aa8205227506b605080ed08ae486420c40ed80822e24076820883130f4c0b7952b127e250447288df03ea06a405f806b181a16ac8fb40ed831203b453088b1155a077c54f40ed81da06241848a61033e0284314889125ae2854196867f0d220f4c2f78ebd08420304032806b24ee210c0f68b7308b6123c8a640ed831203b44588a61155a2df40ef92150cee23c4472830903f103b60c480a101da298450a83092d8e0f4c06085ee81db06240768b9116fa0c24083832d0a8a3a5c0d6430982de29820c4c0a10312218c2334189831208260508887172906260c480ed02d602840f388b111ea2ab20c4c0a101da18a433f8227110e1aac0509219044e079c0b582090b3616ac2d987af172a02840f381970c52171c348845701822d5c22f883b07de24f41b3916710e6208450283c107be070c3978363031234c458b4209972a06b60608b57035a117a0f3c32d291e0ce20d6c93f11ca2df433b917e829302840d68b950182117c49f88e5098a07d2076c89101432e3c0208b8904122d5c465820916ae115c07680a10612082427084270292112c41786970c5a171c0f384cb18d24a4c3d189d5218a46342a444e183ce2852213c309029203b40f3866d02d645fc26588e52526260c3d186a1142a15f45c1414982922e544088b92829308245ab80ed110a05242138b948293028431680ed110a13840f3866d02922e5441d84eb11ce19b42a483831af2413c5b98935230626520a4c20903ce19b40508149148220ec275838307a2413c4ff89352a62460c5728a2c89c3082405081e70cda03b40b58179029245fc4738eaf11ca30744c184e1132a3032270c773063f16b404296a28613079c1048309063e2af45cc877914310c7e18481e70cda138455290bb2d290c261048b5708ae079c11e80a1155a19b4592955d1549079e0208b8904122d5c22b82090b3a091c05081e70c5a19b4621816b02ee45fc472893f08ba0f1ca3e41e7814218b42ce8309063e079c2b1430981da22142ce820906120824411859d048e19b42af930509c116760208b890142065c2ce822327b21714225907a8b8b08245ab80a10b3a088c31681970cda17140b581d5078e13ac5ca45c591ce2e522cec20916ae2ab41048c6d0142171c31685ed0b3a20bc34a8823032e19b45528b25078e05ac2bc862f06ce0e441e8893716311676104866d0b3a17e42e245ed84122d5c0768885014218b40cb866d0bda17e69058b948bdb19b456e88e709d605ac1e383d103ae023c54b45c595b6204456e459d90ea2f420f3c2090cda2a941e3859d07a2079a2cecb2502d619b405080ed011e075c95d8187270a454c84b89810d3e188c4948ba483cf079c58c4563863e13864948ab6863f0824184c7a517310b6e2da90ce84130c2418f80ed05b617b45c782090b3a22c433684e12ad645bc2b1459d972a54f45c1420991ee08243c5953717290c7e50a85c5171e19b418480a105b6065c10180ed0bda0c7c5c1953d172a22c427088d90d06167218fc5c5040603b42fc831f170517e65c785ed0b8a236410180ed0bf2221418f8c268bf303b42da82030d020b6c050862d0b8e115c2fc930d01b21ddc24c853d2462194c3538c268dd71e7416f91388d3b1a4c41895ce8b8b2e3c2f68a150cda0c2405082db032e080c31685c5116245bc270869d0be211742ce816b078e0f4434181d7011e2c6234ec66d0c5a1a042f8845d02d60f1c1e885e51af2075c2428065011e1a7458545c58dd62e5433680a105b6080c31685c72a6e473c3c584a90b8a2df2375c0ed0dd617e44428b948dd703b42da82030d020b6c050862d0b8e115c98680d90eee126429e8653172a1a9e2239537105e1e7c1b98c688bf3115c20f45ed86122ab22e2c56f0b8a4ac218fc6830b521dccad79231114a035c18f90fc8b3b18b42f8845d02d60f1c9ea96c486d71b0440a84990eb50c2616d80a1211a080c3168b8f06d60c242a4cb7d131a3abc2ce848525ed0c261018681061207b42e380ed25662e0a184c36b171e19b418482db23a2039c050908d01da1ed42be86a1278e4f6c4c089830f221e4c4b091550a922df406494dd1d5e51e410d816b2a622dca2a4c5050a92158e5fe8b928a9325f42b1911c86d70b6c050908d14290c265c782db01424234101862d01da0c242fc8b9486130b6c10180ed06120daca9e8c1c86d707b4452430981da028410182db171e19b418491d101ce18b42e3836b183a303ca9b91cf0afa1e2c254896c86d7028416d91d104062e3c076866d0612039c0f686970c5a171c340836b184e15f49e38b3b0a92104461c45498afa4f1c59d8681014218b407696370a9226044c184ab12c21bac6068179010a4b8a1b5d1d1211a07b434b884908b6473a184d1d101ce42340f686970c5a171c52088492a6e473c3c587a308b628dc340897114610b6e18482db0bda080c5138b490d4e1c041e4913506d6)) (q (ReplayFast.packedGroup 6 0x18b4527404980760122101c5a32bad030e00d80c283cf49bca4a41af8cea19020d4d0a905cd069e30891b083132f9424141498dc25b62091c0652d4d048633c93a2823b08d472040f9a66a5a440878d0c818307c427d91b48143489c3d6407ba47a3932020c203031202844488457008206bc0d3844f00f603e408e82470312213c08380a10c52030419681a9044e064c92a878902923b246fa816b2d35030607c81af00f6048419c80f9035e01ec050867b0c52010422b9039018230745df839f14f504860208ba7176a2e645a386770192174c0f2833b23f903e60d7818900f6041c05086290082115c4488247065a069c22780f903ce117c0d48943044e064c92a88d50f12555476490b101ce03fc5c0856b06c20c5418181210246016c7798e951d72283475540f9834e03e20f3cbb517322d1c2e9883b067638448fd878f156e175c5d541af8312028444881a7023a0d9c03d8107065a06bc050867b0c52010422b845f035224fc472820902d6079c113819310ee0754a48901e8413041c19680410e8e07d40648c1c83cf047403d8107065a010422b903903ce0c244df41e7835e069c03d80a10cf618a460e80c1186d06be03d8107014206243148891034e19ec2e3811d0352520407c82270f121464431918481f301ec08380a103122244196804101f20c243a341a9865a0cda0d3c189110e02820c4c7a7034e0624050867b0c52115c0d48193044e0cc490b8abf0f12226c21085b72b6205ac5c9807b023a06bc06481f511ca24fcb3541afabee30720d4cb930352298408e915b172906a633c81a700f6028444581a914f6251c54341a9808201ec0d380a1111606b4083832d079e118449f88e5035e306406481a9240106be03d81a70cf2251c5be41ad8cf2275c5d341a7831201ec08380a10c5201040d38247035a089ca59832d08be24fc5ab959d172506b60d3811d00f6041c05081ad065a222c0f38b92835b01040d38247023a117c49f81ad151630ec5e741ad814206bc0d641e78142079c5468a69227a52220f3d15b18762f420d7c07b01420f3c0c68461127e2504ace88df035e304c5de41a7831202843148457034e089c198955a834f2e4c050804100f6041c0c4811d034e079c8cc8b94834f07b422b888b10921124196939320720f9c9c88ea5083e0c0c7e78f73073a3f0a0c4c189023a01ec08380a10922222c0d382311725069e3858adc8313047403d833b066d01ee50a807b0312028433d86290082115c96b8e4f27fe421411588870412064c55f903d02d605dc36381a7043608de61b92071795086e020821b136a08da104c07b0142221c08e836704122e54184885286cf10ac5ca4339950e30dcb338bca846f2efc5e18bbd22822f4210dc4230ba62f420d3cb47174e2eac5d28bb512662e6203dc189034e285405082270cf6064c55f86290082115c9f88e4f210a45b4ad8889b02ee59d4a20807b07c9069e0c48a15014219ec2e3869108ae4b5c727822b113604740d3821b179630d4543959d127e56aa10dc041048e082449f91550851082622e81e7879e29820d3c1ed2a4906265568041086104760208b4881f302844488c3703122a32076c0c90cee251c5e58c2112a215cc28940c18192162c33b952b127e251447288e1252e07d2046c1772bc901060208b89011a028433d80ed0d22115c08e819f25ae030407c81ed23a2079c44d40f98142023408e92d7018203b45c88a1517262d5cace893f115254ac1e98a6081830284046811d25ae067c0768b930cf618a4348888b0b6252cc5ca822714c203040f691d1114a039c9b280f922aa2ee44c540f9914a2e0c50a85c7127e25544b1820901f20f4c23040f9942a0ca410d80f90eee069a104cb830f161d142a687b324662dca0d3c7f7093a1c245b9862700d6476a060c0ed1726028408e888b172a20dc346808d25ae285433c867b16ae03040f2959d2c6642f410489d3163e02fc92b88d70be6191a08ec0ed172619e404680a10c52115c55681df04622e44ab38339142a0cb41b38b572a6e1e2c08e8b8320a215fc479893d11a2238ca95812303f205ac0d38a61032e576a08ec8490c52171caaa8237239e293c08e4367884a5674356433981da02840468b9304622e440ef867927e216cc530830903f20f4c47188e522fa425c49f806524c61184ab280e7065217d458f423183be19e405087b511162e548a385071012274c331846683cf20bc424845b1a9506b6ace8a68823b1e8425b90fc811b028433d80ed023a2e4c5ca8b7d0cf220bc0468aad033e222c6a58b91035a251c50a408d823a2e5441780ed172619e45be80a10cf618a44458b91128e2854118842516ae54dc3c5808d03ce160c2b88b73170635d4a668a0720fa125c2d041e78ea619e43e685971365023608e8b9516fa02840768b93111608c42128b572a6e1e2c33c8b91128e28543a984590672079c530808d170615c4279851112c626cc94891ff0f962dcc254870926a502360c58b930b4e0d9c30a81a10336519c00b808d16e6189c3cc4367905e533420b8b72846303b45c986791722251c50a80a10cf618a41b3960708be062c49f8a6111ca256c8aa823123f22dbc249436781da2e4c33c80a103ce2984184868e835b112c0cf822b210a5b04832821e823b03b4050811d17262ab433c81df228e) (ReplayFast.packedGroup 6 0x4fc408f8a3f046618c433e86ab0ad6555406384eb066a07640928bac823f4fc40ef8679106e1d549cf8851139623ac0908a1723da4faa074c2330c6219f4355856b2aaa225c9f8812f147a308c06384eb01d22d1c9f58ead02d601940fa91e7023d04be44b93f1142620dc11986310cfa1aac2b59555112e4fc410080c709d608145a388d31d5a424ca0940ff81fe04bc5c4817f103214ba097c0ff05da17dc07088970f0a1494543854713cd03fe0ef80ff09c22e2207fc6290bee225c543847d0cfa1aacaaa856b13ce076453f40ed85da01ec33e869108ce518c97894e5052612642938519075610048da40c5912a03fc07681af035a04bc17687b50f0a2e240ba8819018a2b4456680cd0eae3a2482f8e08825f0bb43da8785171205d4407875505da2064744841d20be49bc0978e08835b08b40d640ed835e08cc318867d0d5615acaaa894f171203b42a2897b0692187c4e08ac71806064c97c40ed8466253c44b80ed046f25ec30f8c08835f0bb42fb823701c2225c3c28515035e15244f78acd0eae151a2a4c75513da151e06383351bb91456176926f083906be1768897046e1e1407682ed0bee038411987890ad6225c03d8679045a2b240668759035e14546db81fd08ee0e346f9422d912e08b211bc2370a8b2b6c062d26f1372031211bc5f70466225c3c4856b0c62555411b854513da20dc55388588a8b08cc3c4856b106e4e7c4e0819325f226e493791670c6255545a140ed95b249bc4dc80ec846f2aac116d26f137208dc5a340ff81fe08b2292c52515121d6453c422d971205fc40c822d0a5f225c176878502ea14bc5438e890a4b1d543ab8a7c845b2e24116894f112e20640bf82ed02ea2a1c297841d08f639bc19a85452342181c30d91790a4915163b589e88a5f203c545422d845a2912292c97b148d03fe2fb8897150e03fc19a89d881ff17dc07f82ed13be038452182ed00f6107423b847b0e1a375c6d693910a270e046ea451188f6249a07fc2ed1ef618a444b8a43045a253caaa80ff25e2539482292690f5211ec78544eb83be46fc27588e30c7655a2283c16321e113fe02080c7019a2872279c0d313a206440ca8e5a863f082418f44ed85da041c0638e471b52342487841d983be03a4a0a88d111a648e447286392ad106be3ac81ae809b2c7c02681d909162e545c7904102de26dc27641d983b22e3a24ed5031a3a09b20ecc49d03b113ae21a8d62893f01045b044718082288a0ecc04d09162e54275804d08e22c7c0ec84f2886718c41198ead00ca4fac0b58a3f27e2047444b948f1836302c61a849f163107669f5816b171219cc0ef81f911c610cc0ec840d179d13ce5c484f3081a0312279c1df03b111c65c9804d163e11c4276c40d16ad13ae2458a5114c6077c2708b8908e2103452c44e183b22a2a256c04117b912ae1fb83fd077d11c6219963283b3203c8e491f480df069c0ec404d809a122c44a8b8e80d301a44f9806f143501a6035806915f5090e97e8b6683c713dcb5141e1a4e23692026c24309162e3c0268aaf02de013433c81e30cf201342fb8add13da078444b8ad7128e2b2c23e894e83c317dc4f686290cf22b1c44b8ad703c2251c5678acb08fa55520f1cb8915a218842768adc835b225c56b40ff8bee19ec233893b10ba20d407f8470809b01345c940ed983e2d1a062cbb3240e2f3a026c0c5163e013438684ab106e078a026c22d129e225c25688370ce22e2433d85f7289610340768a3b1462013450b40ed835a481c0768bbe895b19e42568c37128e3072256c40d148217dc5c4867103c720e45e840c583c620dc25580c5163d12ae3388b890cf619e411681a5087e45cc9b481dd127643e44d240c5845a20dc3388b89112e17dc314840d018a285c9038a18818b03145d28b4703c206b4aaa8baa818b481c11b80c51779078e0b7822d034a2cec606862729062e2433d840d08d22f449b48bb922ed078625584ac831b01045b140c5904e0634346816f0c4e369499688db11ba22dc31f81e103c6459c4728a810bfa4a0c06281f4895b16440b7878f095a17ec6d288db11ba258447288ef0a8d12b641b91bd10e2190c8d789d2818b1bd4256880b101a03143c644c58c42520a121c243093a13142098b36898b090c249849d912a122a24bc04116cd090e1218b1e891f18b40cb87c9231620ac40083be8693203c4c54243891e127424b8a5d09262aa41ee8197044a10fc8b99369216222bc10f95030692098444c84a9185659349ef90f1038a539c01e8d27059e0bac12144a98c5a593224bca5d092e124a24eca61091626e45564497a4de2aa2249c04116c9123e2478b49172a481c5ab449194ca295c9038a58891f1034245c04116d103260648afc8907010452d4461906222aa22fc697164d1176340853e88b7020c0e84431ac72054a215c3df0c5a1df48e3442994961eb2213c7210dd910960489588884703843408e70883f54ec50844178f1e41a21f7c4d50e4d0f5e339867716f10f3e11192bc83531d2c0d4432d865a2da21cfc279226d0b6e06982da86cf0364412402985ee00a219dc02109fd081e17f8206867304a497043378d92122a052c0a511890cc6ad68f12861304e4b1842a3905e2592123c8491d4908d61878cd48463143c539422b8fa20a8a113c3110a5d086e3658db28413))) (q (q (ReplayFast.packedGroup 6 0x3c4336816f262250c42628d6b24923abc0fa880b171202fc073806a89231ce44c940e78f6a20240f68b7d1692462445291d116e62e0c07384f480d71d44404869916fa2e4434091890b262dcc03595e8882f03c450a42438fda2862114c5c713c906ae0ba8bc681e3122c53080f109a504de7778edb072e3b92078c137111a298422188890452132c34c882f254a48b4b608125254659fc0ee878b01e2039c8af898311ca1fb44d28bc50cd22f02078c19f0cde4a8c07886610cba049411493690d2e396c86390650c3218d424d853f2c861cf479293a8830f261446f8242826f122c09b822906b2224c530862522be260c4c2871711be105c0b79311092210ec8bc8607030e0674995868903560f1c0328bb315e6103483d929b28623b745c48809092912468af898511be189498887ed167a105e8af898311ca08a4449812522e607743f689a516b104de09b854f22be261446f862509220104121d311167d04de24884970922153c9e0915f13022584020870d23a24584073813701ea1ebc121849f0af64d5c20b854b1a062f9c27894808e1b12442a7870b80821fb45a6454f8082296c248c4912262153c2078700892344c420784910a9f08a48b092a32cfe039c530854f0fda2d522a7c54f22be260420b87ed16a11c068af898511be189498887ed17311bd68af898311ca1fb44d28bcc8cc7188c331459b91262c8228bc517161d090e3da82428abf09ec2af456384e6158a12ec2ef04b9081e17f820684f309e42cd4573820e15ca375c84d0dd5109631984248ddb17ec5a9448185fe120212bc32904ad151e150854683fb049c0fe44338a6610ca367d64518e11b1ea20817a8d631adc58846af9cb2514a356c3291fb101fe03f92408947045c251408584120212355c5cb13791a9e0188d9283b721340ed446f871e332a103c46f040d1a8632589868cd319a44b8469f8a1e1b3a348c3e116811a3e9a38e528d1b19e4ab4425784ae34b233fc581143519f613683ba8cf701045cf467780822b12298c53104a119d62fd889c8ce711ecb1e46718fc6241a20dc2ed083519be11489588cc705ac32dd64f2a95191e7368fdd0ba23f9a30ec61d160d190e311865a8c83163c2c48bd28c7f17ec451463bab0a33620b8c62b02e118e62fd8b8e8c6345645d2462987ce40e459646278c2618144e44621a3a2480a035c48500d50fbe37c83ee8bdb2acc2f6461f832e0f7c0ea45fb808217ec5b445fd8a6e0c9429c45fb911e17e634c804c8bef596477083931d2117d635b93788487090c5b545f39a6642ac6cf45ed8bda2eec5d140678b8e019a2f6cb970bd917be98386648bdb2aec55a45d788062dd22e9cf031daa046c69f45178cf2145a2e2cd110ec6355a275c6b50b890eb61d684ea8b8b1aec3c3456fa32617a22b6c56d0b0215bc5ea433780420cda2dbd047047516ce5af95bf16c916c6b37823a8b5b05941bc40db805e036c250885d1af116ae0cc94e88943004498e405380822fa201ac4df006a1cac25080532d0115b65ec856d17d1169e30681d6842704a402d821329f5168e38188fc8b430bb4173459b85ee166a2cfc13b26b5167601c8d0902f65562185c0af06164c6a18bc31726350f5e37c83d68b371ac447c94ca8b2f0bb406d4591809614ba2c5c64f2529160e11e8193044115fe0208b028afb4f442e045738b2228aa243c00b090d158e3ec83d514dd157e37986cb0e1e4dbc9fe41cb84d209ac00890f28373072c0dc86188a9b59bc1f345498d021fca102c205059d151e0198cde8a8b281c1e04059816a03f402c909e8a5f006c03a405980b203f228cd0db0ed1145639c82f918a114463a48305860a4352276c6af27e50c760859106800309d417e86d109c6268c4d390a1217250640008eba84bb0a3436586f3063a26644cd90a111f60974000824489d70ebc30c44e18a1200b224cc58917fd121e35a826c88cf25fcb0c443584f60c749b795de88671b8c95043d78aae420a0fec02f29bd01b64ed8a6b00da2922066c0cd185e447c60b40cd83fa2cd43a98b2e818f031c0668a3286c338dc71882fd1c850d2635c86bf0f0108de7618ed505e236a2119ce01193a0bbc65a41e18012390a035c06b0c4e255c46f81e0845b0bb41b04205805e4a9a0fec7550eb23052076c03700623112062c2e7001101ee4b38780809b0134245821d018a01342458b8f00f62e242628b9280f705bc176807b0bee18a433d8691083a069444b847b08fa1e24076885d24fe171c176963d124e1004033c96700cd03b6176807b0c5219ec348841d0fc203b44258bef1fe21e14a4c41d985fe367a0d7c5230f0906b617d8ccc83234bcc126803d03a104be10e841c824b08a48b04121a9ca0b9a08fc6b92dad04760c889d081ff18b491e8d990eb503160628b8e81d3167c27b9591239503165ca804d0916225406280ff0466077c074811f17120f5c0ba8121020e047444b8125025e306c2198c0b019a2ecc2c184870cde10d44138972825f05d4ab1897b1396187c47581fd1801049611b8c3482432e240ba881905da038444b87850242049451f85470eae306a092c2ed01c21d544078bef1c11048640c968b09da28ea08fc0e904660bb42fb807b112e03843c2851081d308cc9f88897129e047c0748b8910325a2c0ba823709da28f2074c0e9023f) (ReplayFast.packedGroup 6 0x8c50484770882132cb0d869904721034570847b2c56500c0b8872f231205ac2098eaf1306565454d44c7881a131c20e42bb881a0aec20e42a38d02259a105c243105e110402186990472213c206802304160f6c2a5923d0546181ca73854106e2534414e877b2aa64e2c43642a38d3208e4011840d07b61104265961b105e11ec0c78eb30ef60a8ca5d918910d9063e91e86150336554c2f485e525e2539488794d10ca21eb400694b7031e102a151c82f0d2a171c1518a050ef612ac114886c8a97082c1ed884f0046090c265882f0d2a010c34c82390b8e0aec30384c788f61dec255895f10da10fe291963c85771a54206842308f6019a105c47704861104206820b0662093412784870a81082e021884f0046090c22084cb2c361a5434c82390cd61034105861b0a82552c2d18983001223948aa88570c8a1a3421f89e684171034211835f00cf1034493963d23de1004340806683e3103415d8a9c811702bc93f40438b8e213c34c862d008618b420682430d2a132c211808b03e2131a045c84f00460234220961b18b6171c31691cf00c20f744178695032e281483285590116082a0f8c47d265d022e04581f10ef602f22a2c32f07810aee0ef843f14a10a067c48fd704ea09fc1408f551ada0aec80e453fa06e4e1c0cd83be895317ec25444f58d021d6a24cc00f02c6151224ac499092913c6316892d272e533c3ad444391122e542218aac882742fcb108c1883c716640f1440d8826103224cc4990ae6301c2c28c148247048c07244d3810644ba264c17702d1022e2e3862d002e473c04581792575131e31685c7041510362fd840c898b105c56a440d881a12a60118b8e893f061c026449b8cda1db224ac9e11421123e58d8a970d4a2bca241ccaf18c6174465d442f8d720df21f8c80320590d3e60885890b0228ba16dd4370efd082e0cb8695105e0fb462d41e986e64aaa0b8c72f087a1ad421e891102e1063e98390a30ad1062e312818b233a4dca011cb9303d20b6c5ab8023031e45645a4418f87ba482441c81df082e063c4468c1d2b16353c59d8a41041608bc6068663238d063e20b862d2412077c2e3834f0936063c5be434f986e2b9c60e42db96ae482416d888d1e350b6e5ab81df00461254573843f14f5063e5738d4f147503be46390c50136075a011cb57004622340c74023882e03bc24180230cda0b6c1a78d7902d645fc2f888e5085e260c85f8b4685b7008c0c782db082e1a0433683dd0882123c0b5917f11ca260c85f8b9085b703bc4e2418f81de063c24141339d220e0c74940ef8906482420b813301de0b6c31684a885b748244468f2081df105c0118133093e18b416d80ef27d2202485f918d07e2260a24fc7ed14c1120e0c38aa1030e2abc24184170c5a061c099849e89530b6c311888d1819127e40e82da869f30d460586431765063e9068c3881df0b6c92193e91396460c85f404389362262011c0ef111a03bc0118b57082e18b42e38187069e28fc56d8c350086126c6058bb30c4616340c7842f25850d3e20b862d0b8e0d3c09982db0c4628b4318849b8d2a065c62d882f2c060fb21a7c839082e1a040c3866d15ae27b41178043158e188c34d858d1302260c4c2896122aa255c9218ab910ae202454e87510eb603641a784852ada2b3c60284c9098e01943db881f029d008e5ab8495138a105c0998b730cda008a24ac18710461bd45434483830e1252077c417093618b40778a4118722f440218c0d0c460b6ea648b130cb503be5ab84170906126c1048681030e483456d89ed008616d41ac822f158e188c9038ab707ba065c8e384f313a205dc0aa82db01de1d4456785750ba9126e7908b57030e483424ac7ed1489120e20b866d090630e461b8bd102663034011c6230d36196ca648981130624c447291550716008a241c1e9088748345ab443f9e0e457a04dc0130135105e0f483cfa8f62e22121c699109e2262112d20713d507e61c78e3083d3061c55641e78cda21520eed11313f506ae2c3857b00862f7a0c3c06b091503de39a869e81e3088c719406b81e222340d5818700d608940c980f10886087c99b81e903ba1944444926f0cda2f3c50c8bcb217e260c47281e722ea0f840fc8b8902d618b455f80f703a506ae0358225032603c4221821f01ea061c444926f17962f0c1e7857b17124a24333418788ee01ac112819301e2110c10f93370356061a0f3c06b24de08940c981e7179d03c6035926f01e22d5a0f3d175030f12a45c440f181e22e549038b4881ef087c07b8914830b002c00986c681e301ac1128193087e087c8b8936907ba45cc93794c500b603c48e38abf27bd03c6336806b171240ec4c188e501e205ac82e40f1844a064c21f821f26d242c461581e680d70104035818522be03c4312818681e31a64078806b048245843858185890601ae530915f130623940b780f10c4a261446f9311030a285c6b5806b081a2c8a0c2ca6122be260c472816f0cda4172035c06b088622242658a6101e21a5c380819f2526090c0c287ed02de3abc5df4185882e2e248af898511be05bc0c287010fda260c4728bcf0d02171c44689a503ba2bdc114874507b611843d644178fda13145e7406b98a6103c03540e7a08e0dfa035cb93172a105c6298a6122be261446f898322aa23944c089610c4a)) (q (ReplayFast.packedGroup 6 0x2b843da84572c563a4c76387ef0fc60a2c13a8ee51dd234cc75486ff0686544c48e8ee32192142424641e3881a065c316822f0fd607540d0c16b03c623944c195fa813f11dc03d840d15c2010c34c81a11d9608e4b168a09130658ac7498ec711ca1fbc14581e31dca34cc0b58589119e027a0d0c07b081a2b84021847d0c5a065c20681d52c5605ac3f181e311ca260caa5863d1412188c2c48b2b063e2cc20c5c59d01c101ee03d884f004501ee035807a817702ec06dcc93124e257c20183fb29ce108a05dc7e90fc60b1c167826301b501ee23e807a8127171c34080d72aa101ee05d804300f60d541ed8439111a19ac427840d0126040e0b8840d247a10e41aa83db04e60fac3da85cd08ae0e5408180091da24fdc5bd8ef11df624243908f050342041c1a2891d123224bc864893907b20cdc21b816f031506860d0886c82e348f4200840307f605c4a7385e910ba07a681882e683431a042ce81e716f60feca734103881a48f421c83db06aa1fa486c83230fc6003401982cd02b2098c875886d0d02040c0d040938b8e213c0498c93124e257c200840307f602bc8e694e705ce108c35b94e503b64e14340919314e9024e335884f0ea21fa43f182c7059e098413180db0112024c87e81a102924bec0f491930bd2186caa5898322aa440c9248c1c83d358f4b0281548343171c340876f0eca41b483f81fa81b7036c43683fb0e8643ac8e694e70f0e548c25040db8b8e1a043b7876501b641b483f963d03e23aca05dc47d087201ec1ed819708c23acc046862d2c06010c1aa840d09a6075496e8179017603fc076ceb50d020eec1fd886c817702ec045c9270116257a05dc7e90fa241b400b80e110da02ec05a8565142a2fbc1598d7c80f711dc23e804303d20d6421c840d00f60cc412693a7115a539c87d8b7a80f7010c446807b03d203b421c8359081a07d48c981a10c0e0b4c4af83fb015e0eec87a8a068343010c44681e906b219ac20486050c361dec121954b00121f8c4c1962b22aa0682204c07b008607a4076840d111a10e40fa91931eba0d64169895f04860fec418867c85a705243f185e92c56121458d88370a2d07d621c8359081a249c33987e907f60554ae683ba80f7010c0f480ed111a10340cb862d27b206440ea92dd02d601ea0cdc62d25ba065c2e383fb0ef60eec30782d280f7010c1ac884f0cd610340cd80bf24ca3cd40fa807b001223b43f189cd2c5606869248b1a833710e41ac840d124e19cc27587e907f605543ea83ba81db0d64427840d0d021024373843906b2171c07686010c0a181ca7384ab0ef6090c1ff843e81db1a042da84390b8e103407686110c2e06840cd853f1cb65394aa68b850ce503b634085b506b210e42e3840d1d66435c076817b2c3e058c1df860f106225d4836854912be063c3fb44098b6a065c31693d9011a18240c880171cb6055405a963c83d3010c206869903d20384204823908f610e4427840d10da0fec8e694e707760cc4b00892709d61fa466c87432c561e1ca9188b3013e04444ff4409808607a423e840d0c5a0cc4070884f065f11ec96e819703aa10e4206886d124e0fec3a187e9239a0eec3c39523065d07a623e8681008610e4427840d06e610243038617066214fca7281e921ae4e3442e927f05ce27da204c043109e11ec21c8eb306e61a042e3840929ce0eec1df90d7106221e2204c4391d660fec1ff840912be104e4568b7a881310349d3906d190620c426343738d0210e42e3840d032e18b40c88abf1d660dcc203c31f271a46221b9c439032e3acc96e81d5081a2c74a5e96230c1e20c41dd927f20da27dc20484070bdd010e0358042848711f43bd895e80cf11f4033407b881a11f478b895e8087010c206807b04173b2c4c188e503c605bc52841fb86e63acc20581f18c222e120f1d2d1153901ee23e807a82e35394a68910f2092102a03dc07b07b6213c01184390d32226434a882f099654dc0b886070c36539c23084ab0826552c4c1910316f905c6427802300f605c4021869900cf103421c83db03c60d4c44c953700ce48f40f3868103e2330c2b741f196f60fec85283bb0542053a0f3d23d1b8d019e44c95370d2a10340338d7112bd01ee02181f108fa01ea0f1c7850d020d24ac2938d12ce4e1c81b86c120fe07bc3a1840a80f711dc4278023087205c4335840d04861a54a9b807b0c361504aa585a3281a260c00488e522aa215c32281fb017e19cc979847b029d01ee2068331109e008c23d8439081a019c0c7895f23de14d439e807a831f0fec2d183ba82e3078c206804304162824427802302e20f6c12184410996586c41786950d3208e423d818f0c0e18aca73854108c212ac2a3841301c2280c2e18a6c831f10340f1804304162824427802302e20f6c12184410996586c417869503ce063c5988461077e153e25584128a97079c59841e3881a010c1058a09109e008c121844102e20f6c265961b105e1a5434c823908f6078c303862b29ce1184255841301c2280c2e192051661104e2e38681239635743d641e394121a6411c884f0846079c59886810826462497894e50456078c3d644139b421a6437c90950e4e41142a485e91406170c6408a6c82e3082c0218699047210345708a0902e20cc497991450c562b8c3e74171841610341218043109e) (q (ReplayFast.packedGroup 6 0x5dc92e94a9218a42bc3ad86b903e246920fcc889105e1a540cb862d0b8e1b120f8c68310ca14f20f1c8890176171c31691cf00ba12dc0cb8885105e221c077809d107a05ac44184210249077640a881310c228a436040efa36e112c83289ac80bb001c2e3862d239e20bc34a81970d5612ec502805d01de474422591b9043e21040df818ba18a179a077c82f0c5a1a542e38007110a1a0c0779537088e316492340ef8b8e18b48e780070976004434a882f0d56221441e868303e63cb488b924701de140c1b585c70c5a473c00384bb00221a5441e882f0d5607cc4428683248e220c21088871112204c2f3816b024b01040f140ef8d2a20f431685c70d06442c43186b0817b2224442849680cf01841d640078316001c03380bd024a0f7c20884b10d7a1aec0774125817a001c258818b0d7a1aec0928d0101de098c04a871d059503be1ae871f01dd0496208806681df0d6c212835c817b103c033c00700ce008c2e3862d032e48cc34a804c80cf019c00384b10d7a1aec38f84250b8e18b40cb92330d3a1a5434b8453020250ac62e8bd72891019e2e3862d032e0494003c1f1000e019c0c5835b0bf602f40f8800700ce18b42e381970d3a1af420890af06fe179c04d923501de08f41d089d4817b07c40038067031618b42e381970d3a20c405d81dd10820f1434b86530cae099c08084c906b6005c18c8303017907760f8800700ce062c1ad81f1000e019c0c5862d0b8e065c41886b501761a0c208831906360d8c44284530d2e186425c88630fea179c3ad817703ba46920f8c00700ce062c41886bd0176065c31683dd03f211b40f88ead0a8a4b920fcc023112a0f74341800709e2019c31685c7032e20c405d83c30e0a1bfca5e8c4915d507c6236967925c9001e0c588310d7a065c1ef826308c20f04003846d2cf2471a003c067031607c40cb81f90d7a0f7c230883104c60f042fd800701060d3405d842b215e569445041f983160f7c13185fb03e20d348dc88a0800f0f7c316953325ba42bc00391d1047907d67118e1f214e38aa0f8c3df1062065c13183c108c20fcc20a4067832e18b403383df04c606bc2bc40678316019c24541e3958617c45fb406787ba103c23e846500cd06be41886bd07860f041f990ae831f0104549418b8c5a171c0cb88310d6a02ec341818b07ba0f7c278818f2466186425c88630bce1d6c0bb91a5002e13ec34185c710b62194058866521fa02e41938414831f218c341818b07be13c41ee80bb0bce05ac4a48177038621943778395031e31ec63e8c3d1932324c36a839e83430c3c86a418f8bf6099c37f83a90746005c623818f0342502c0a780f908e1068632b8655064e102c20a418f8cae195434b80af081650ac57585f1151d062e0cb862d0d06171c0c5870504c61bfc2789407031e066e0208ae8831f103410e8ae0831720c40cb83c30d7a0f041f990af013905c60c38492824b507c9194103aa6e2282076c14d0d52587205dc179013b218c2f3408d86ae0b1203dc26329d900e60fc8e3a8047008c03580390885019e0cb91c70c5a05dc304849c80870e247494023804600e623b8417011a20bc23e804301760d4c206803911122c844249537111a1a5421c86990b8e265c03386070c56539c2a084610ef601ec2a7809d06e20024aa987851dd2536454540bb811a11ec23e840d007222245909537111a02ec58c40dba2a22e22046c40f008600e4092808d14c6457c0b7898311ca4b44557408d808602344cb8416811b010c34c943f008644c401c8417081a2c841ee822f032210e40cd895f0fc658ac577407b8ef612ac2068243190606bcb1e40438072103434c808d11122c8402180db082e11ec1ed807b04722124a9b840d111a222421c80ed031605c45bd86e521fd03b61ed882f0d2a171c15d8607098d036e046807b0d32010c11c803911122c6423b840d11122c84a9b888d06be02ee21c840d031e02ec063d3a7082502ee4af863b2c55010e23d8042813f335c851404380720234444882f111a54dc04f840d1642010c62d83dd032e090c15084170c5a11f4756409f881a1e14115873d0f021b8c27a841680870f74206888d11120d7c021408d8072103404f859b013e224c0c38699011a08e404f803901760ca423983552c1e2bbc1ea8a628177061c34c82390cda105c21c840d018e0f6c08180ba818f11dc0c386990472105c21c8039081a2c64063833103164e9c30286070ef62dea063d62b0fc6036a046c09f007210342cd809f1126027c0d0847d06aa105c31683dd0872103496e808d01da079a046c41707ba471c0bc816b06aa10e431684d3265e065c23080391d6602342068017146a1fa43e8906d018e21b4b02896926fa0d3a0d0c417013e11f4316840d06620f741b980e1065d027e207913080f711f48b040398072105a021d537099620bc34a840d18b6168c0cb840d08fa0644263963d17ca527201cc84f004600e403d806b081a010c4cb820a8087010c01c83db00f601ac21c840d0416065c759862d109e078c9c48407034100e6021807b00d61034570809f247a0cc4979824d2b5a4e9c87691450bd618b431580390d0258b459881f106b211dca86847d1d8e0a6469941f18d3208e44358a0883c7152c504409f88f6027c23b8107081a010c03d8ae10b9a078cb16847d081a) (ReplayFast.packedGroup 6 0x27e206809e872f11a420683fb061a11ec65f83779aee097a1a6cc9b064611f423d840d069a49a41bb840d163e0e5c7478ec708de0e347374397881a2c7c1cb82ef073e11bc7d9439f85de0e342378e64872f103458f8e931c620e4482c43778bf60ddc265889886ef103420e8be5006e0c8c062853508fa11ec1bb839e869b10341a4938d0e7e031429a847d081a0d2423d8323069a10741bb8397006e2f941cfd3c30a46061487e4397864614cc1838b89072e148c1fe8d42872f33746708c66869b103420e8323018a14cc23e847b081a2c7c1a68377072e171c00e8be517120bbc24143978e7e031429a85330a5a103405180b107fa07bc1cb80370d8e4f0a1cbc3231a850dde2068c83163d0dae20b804c869b10341a4938c860f1a049c685ea85a758f458f41219f32346488683810706048210ecef91b1107a6816837d1cc23994007838f21b239220ecc1d91f660e047d441d9871e0e247d14173949a2d72090ce4901c30bc46c140cd87f20f6417982f91619031623d8121043a11f4206812f247a17ec58f80c501c240bc81895d10d7205cc0ec80cd0a4a008c1f0834d205a11a41b58009060e07a404a947683d312542e18af905fe37e46f783971bc5076610e840d163e11f409780e106ee00f420794ab001105ce206821d08fa2c7c00480e1025e069442e840d03d104de0ec8ec681c307d41698b89018a11dc23d8121043a11f4206812f247a07c42fd8b1f083a0334011834d02e614940e880951f3e038424a85c305ca0fec1fa813682e705cc1e68c7f276e0e7a169c47b0242087423e840d025e48f42fd8b1f1e120eb420e80cd00460d341e68009276e0fec23b82d31dae0f6e1c58eec875b3c242f4862d0a490b961728d87056617446c842e585e60be46ec40c5881a11f4097824d001a093c35b821d018a2c7a090c12f081a0484172847d081a2c7c004821c840f0eb41ec8383040e39721ecce7b1b910eb620282f305f20e0c6ea439f9cd20bfc6c5412188fa04bc2069115221e0034876800f1856330c10e81f10bf62c7c20780cd0a4a008c1a683cd08f611dc09083f886ef335c680885c86e70ddc1fc434587f20dcc1c18344863f0c7c1cf8fef071640821cfc31f07220e0c802437786e60e147f38e0905e23f021b9cfc91bce0bc47d3421d88fa07c423b821d1dd10c1e20683072c5108762068b1f043a107423d847d025e07c41b98cc3222a2dec72183fb07063b7a1b9c40d163e087420e847b08fa07c47868391070a390c76f836b07f62dea1b5c12f081a56b40708f5d20be464c348899703b90d162028e62863f3a2473b83851cfd0b4e6c482ff1cd104be0f8840d163e04bc23d82d3063e0d1423b8cb3150611f41af4345881a2c7c23b8344863f0b4c23d81f1081a2c7c1e3831f01c208bc4af835f846a3cd40e8434d968e1d5c3aa8ba885a711ec0f8840d163e11f4493840d163e07c4097847b08ee0d7c16983fb069a11f48c98e3107063a421afc1f1069f11ec23e840d12be2c7a1a6c47b025e07c42068b1f19660b4c23e8e92868b51cc169c3fb05a50cc61fd89f6865f0e449df4329871e0e4c73f431f83e205a2077c40d01de2c7a189c2e71e4d03be07783aa85cf3d8c17c8db885a70b4c11a82e706260c042898dd686273f241c08fd485cf0bec6d542d39b6a3462097c40d025e2c7a0d6cb090d5a3c3c0d68df7071236c2165cf411ec20e147a641f1881a07c43c242bd9f2e3e6215dcf6705fe36ea159cf9b1b990a86347934d1e710a6601895ca84871dd458f4239848e106210fc1970789082e2f0853883f71ad49ca41f98e8a1ac2079c4b701e6526a0fac40d03e3087458f41dd831609a20d5c07d030a07420c5c22f081a0f841a98f9f011e06140c58edd298640ba0c2c0110309062e16695d1058905a623d8123881a2c7c23e892681df11e44fb40e59e523ce41c58e4a817b3aa475383811d1502de22885ed1d9102ce189923e814713e48858536813b2a845ad842d169901e64ee8a0e80bb0a1415e405781de111c22580b700ae497404e4057816e03bc440882f032e0174a668007110e02f444494a9016602e40ee91890316171c31691cf00ba1a0c00380b7017203bc44080b3295207743ad84cf0d2a20bc0cb84d10896221c05e88851112015c11e932f1e023bfc1b187bf1d99015e2e3862d239e01743418007016e02e40778881016652a40ee875b099e20bc0cb94cd00ae1a5426885e70146111c25e88851112054c0a881bf00f218bc1a5841480f3041c34183b100f102de07788810896111c417819700ba53342f184bd0c5a001c44380bd110a20f444480bb0d06171c8e786951e5a445c0b48377014652a427d80b70a020774360875b100e134402b84cf07420ec496e823d020e054c0d5807980f20d2c68082ca80f303940d284f106ba0bb4091807903ea22e47c78f231f5a0e3c7dd41ab8356078c2b8805283c701045f041ab808206aa0c5c4930af6161c5bb4169800e1a0c0cb862d02ee05a42f283a100ae075a077c82f0d2a01742598197299a001c442883d01761a0c2e3961b085220bc02e8197299a221441e961b000e1a0c34a87ad0d4207e202ec62d110e221441e888901761a0c2e391cf0d2a065c02e84b72b4a03bc0f188810aaa156433281f903e2059c0c541f18d2a171c41e86830cca))))) (q (q (q (ReplayFast.packedGroup 6 0x6840ed881b18c25964643413d854a0c6420a83fb07ea100405780a92da61a141f381a9060a0f14306861103b5040e18c85fb027a0d5c1a984150012144418283f50d6e12dc27d85f90bf6040c1f345f9a59a10922f7cd1f1a8913ee18c800902660fec27d45e59f5e406417c8df083c30e440f045e1aade0f022ead10b0dc610f22e6c88d018916ee206819a8b5f385c17445a383b6144a2cecd871fce0be46ef42e585ca191a2cdc6bb09f24a1a2ccc40d02e1164e206889c8b1b221424f45878fa2220a2c2c18717ed12fe36484bf0de25752216c15519e6054a1eac3d516050bb6176842c83630bb40d8421184222c7a08fc2ed023d15e64958b1e83cf0bb40f3440d881a2c7a298c2ed0a6115de2fe8b1e86930bb41a4457385da40ba07fc2ed01fd15be1768d008ad30bb493f45658dd62c7a2acc2ed24c91556176905e8a9f0bb47ac454b85da217a2a3c2ed0b751516176967c8a7f0bb4594453785da4f0a292c2ed2ba114661768cc28a2f0bb498d451385da2e121b3c367163d14261768d0889f70bb4892429385da0a4a19cc2ed067108ae176822a80e301c458f432b85da0caa0d4c2ed035113ce8e98b1e89e30bb4ad644eb85da4512272c2ed2c09133e9868b1e899b0bb488744c985da43b20a4c2ed0291131e176874084a30bb412844b985da59ea25bc2ed121112c617693068957544458f44a985da4362250d4a7163d127617690a4891b0bb4970448585da4e9a241c2ed222911be17691e888db0bb48c9446585da3132230c2ed216d115e176874a889b0bb4818425585da095218dc31b163d0c5618a8b1e864b0c9458f430f861e2c7a18cc319163d110e176904c86230c4458f42df85be2c7a181c303163d0b861708b1e849f0bb4127424d85da09321adc2ed06b50d76176835c85c70bb417144418ece2c7a1a8c351163d10fe3bb8b1e887b0bb43c340e385da038a174c2ed05d10c9e1938b1e886f1dc458f441d85da107220ac2ed08290d2e1a58b1e81a3034458f40d581aa2c7a16ec2dd163d036606c8b1e885b49fc5f28cd70d0202c2214c12b26d910963f288a08847108c55581871719108e02085f9111e2d9a1f0cfe11cd60e4c79841b1827a06c21b0c1872761022e206808b163d0d7e0048e9c867b224c06241d983b23c7479383851e3d0bd617a825e85a70e14750422fa1421462108c40d05da0104580833d030e4ae2091c123081a2c7c062835908fa257a091c12302d611dc1fd847d0265077641a93ce824711f4091418b8e921b02091c087081a2c7c06283590246464c1b040c78b6a1a042e39592810f08bc04383e1011e4ad41a98f9f081a2c7c0ee81ab0316065ca47899719ae031c10e80c5083a1dec21c8210818f031c0c54211842205840b18bfb1131084600b8e5b1e2907760c5889500462e3a0c5c18b010d04fe9df8cb3070a39e2097c09f124d021e576847b010d01be09e80d700dd021e23b8086823b10344938b1e810f11a4139840d1b360474483808703ea103420e85fb113204bc0118638825f2124a8b411d810e07d41178273081a366c09785fb083a2264397843d0c6647142d780910c2a2492043c087018f008c446804c810f223420682d3084a031c0559265189a11dc04340c7818e0d6421182d308d2103408e8273084a08bc2dd81dd06be3d6440b837d0bb23d7409f8211085243f4396840b0db6193c3ad836a88530474063842305a611a4212827303ba0d7c37e840d06b208bc2dd8f59102e0df49d28f5d0422055c87e8477081633041b5864f0d4e18b486141dd881a3d740ee435f86b20d7a212c2d3045e11dc279836a86bf11dc48342d3818e047421241cb881a0b4a063c11d06b209cc117840d018e2c7a0c8c7c1176504fe3f7813f0d4504761ac8273045e103423b8191111a0dac0e589070fde0d7c0aa8159016a04748e1435f89e60d7a0e5c40d04e6072a212c40d163e08bc1ac963c88471034449841c882f05ec0bf803f2489104e22695a116891046432821c8813220c2a88804880f2f6c5ec8be90aee2fd21eec2c703350eb611e803980720eb41c68794875b3bb41c98e9282670eb48738132875b38e471d83811c610e7e11d803910f643341c9838d1dd900e601c8e46860f17ec020830716010e5e3ec8b0486ef04649fd434dabce583450f430d85120a546a0430780822e24a3d8a9285471d6c81c421d813e18fa10bc0e1195233e41c48ce281c303846698cba81c30e041c78cec813f103458f834908f60d3404f8217230e43743a184a9043a0c8415180e0843b12a4206809f230e1d0c1a490dd042e0d3423d80c50bf60874a9b8898843b103458f80e1247a4364183800f17120df472f817504390a8e011953700990a8623e840d0541027e04f834d08fa11ec2068349018a2c7c2fd938d054648f419083071712105c26682368547103404f834d08fa0a863398b1e83d34da48b0837d048d038688682a1057a0e441c7902d03d20384725409f813e139212fc25f1bee0e246f0425f87020e3c6f5409f881a1d0c934830d07f6350c062840d0e861e0423485fb1132027c96f86050546335c875409f87f61034186846908f6027ca738376813f0e5c23e958308d210341fd84030e861e04371830d08f60314151809f04be35242d18d772146472c869861f239a00342949467254d) (ReplayFast.packedGroup 6 0xc9418d8b0904be0a3401281e3078b041c16a41e380ce18d412185fb081a078c377828b89e645a444e41e3812a007c18d802d0e12078c1678031058e0c9431a80671612097c365828d27fa24044bf87b50e2212f495381b5038a007c10b8635048617ec2069459113a1c148b484f283c70c6c192801f0c6a00b40338b0904be0c440ec80a70d960a349fe88f921b65074480897f087e090c3da85fb081a0f143f487d1113a45a427986ef0e22078c8138ffd070a40520f1c1190b0227d2033c6350fa2078c02f8095135600b438484370486007c18d85fb081a4bc49c6889d0d2a2114033842d05160b3a216c6951032176c97889ab085a118c13881b721390a2e1ab94b884d744fca0e4067848609b4135844500ce01520f1c01f005a1c2418d81e3058e0a2a276c7d1083f22741abd5370831078e31a8095003e00b4384831b05160b240e18243086e4b9c20683e702d60c440f1428b851616ea16dc40d08310a2e31a8095135600b43848311003e0c6c139828b09da241a145c28d04e6090c206828b088a357c16d86550cae0ea4205942b19b50a2e139859920dd00b604a863504860c4400f831b081a00b4215835704e60a2c4d5841f0b321cdc6b482891ac1166612192f11a25107e20f84451abd0a2e13984b505160e247f68ceb19d2161e6af81c707d10a2e1398d051fca5014683828b1abe35ec0e283e886af10ac31a83570b0e0e242cc87e920491666215832506ae161c1c48e0706363f941888fbf0c6a1ed408c93fb0fa240a22c3c357085618d41888325200637947d286d5004a029c12288f921b650743e89000896b0e041c7900286af10ac04a8635087e1ed41888325063644041ab84b5070237947fb8fa50b0e029c4c887d311f2229c80044b58f6a3f4c8068df11f5e264405384b511f2404486d87d3283a406a2c3cffb1bca3fdc25a8fc680bf090c31240558486017c02a82cf088a1c141f687fd09e50d5e4d5802d0856025431a8243062210342dd841f06ae018402f826509e61ff430c84458bb62062216c3a925ce161a1abc02d0c6a090c2228357075210b2222c635086e090c9734357881a0c4431a8243088a0d5c2058418888b103401680950b7618d40b58243085a0f7c31e442da5e209c220fc6970d2a195432b9455081650ac67e402d8c6a1f8c01641e3883218f40f68445081500b620f80950c6a10fc1888325063617ec206842d1f8e376c7ce8389070200940538fe51fa644047ed850b0b32264401688ff097a010486581e30c82033a2ccc31b003e09cc276c6a30386589a216c41f012a18d421f87b5003e0c9418d840d085a3df46e0838907023e447c291011f1612d413986a303860fa2216c41f012a18d421b843f0f6a0c4413a842d023212d42cc8341123a246485c90db09d916667d283890bf112d608c80250c8510b613a80950c6a10fc18883251bca373c1c48e07220237ec9a088f9045e1f44702441f883e10ae3f18634883f18d418d8751083e3f8c7ef441f812a18d400f831b081a10ac2168275083e15c41ee442d8c6a1fa47c6442b8bf6166220fc7e91dfd0f1620f8b00861b103431a82430831025604a863504860c4420685fb0832091c44e41cd80c24e0a04ac6350fd218d4121840d083218d4121801f0bf6103404a823b026619d4aa083e6812b073431a8243081a02540cb89ab0bf64e3440c87fd085618b4a0d83ed078a111c44e4095803e103404a830d07ca06ea186c0950c6a007c192831b081a0f9418694370ce2066a186cd1902a6475c0cd8257061a12d204ac01f064a0c6c2fd840d012a06ec216808f049506ee2fd823d026502560e689ab0c6a10fc121801f064a0c6c2fd840d25e2206431681bb047a4b6413887e30592025412985fd1d31094e2fd8239808216ca0ddc5fb2b0210b40dd889d0d2a1cc43f19506839b18d420682430cea0c4411c801f0bee18d42068243083218d421b8441081a007c12186752382572434a831b01ca350c21f87b5064a17ec11d823d039a06ec08395370fd213ec3f183e504e6541c3828ca504a618fc6c686438dae0b5602082d489f710dc279907f100d027604e80412851039607284fb1cce0e2473744fb870e3f12239c4fb08e518fe673838718d50d362fd8041069917de2fb94691c8d18f61e385fb0c77124c0208a5b26c62a8a31ac40d0dd913b627693fc87ab0f5452f46319a8e34941c98d6c8c5f192c10b40439dda010c76b46258ffa4e3230fc803215d17462e88b888c233c0c772838f1d3114a629491968c130ff40b383788ae317ec2b8460787e611421c6c38d1caa3d841c88f4c871b0e34743838f1cf90e361c68393202d18062f6845120463a0c1c98f568bfb38fc1c38eda8bf33edc57a8fbe8b1320bc1e24571837e08ea27dc4fb1eb60e2c79e44fb87260e1c7fa44739ce639441c48e84862f0c5c7b08f410716395218bc3171ffe0e1c743435783da1062085cecd1b46042c70c4353a0463d5c1c48ff2862f0e241c98e74860b4cec2c4867e854b010458040538bf60a9418281a90ae2014a182d4c10af62f7a152cb8d29822f8a0edc5fb0082101a029c5fb00a506a62fd81e2827b31dc62f83871909040e18c8103027a11cc00480af062e13ea09ec1030632105405485092da61a14004830b015e10041fa83fb09f606c409e94a52b76)) (q (ReplayFast.packedGroup 6 0x296713817d02963ffc05287b904ee401ca128f8082fb10340f18ee080531ed4014827306c502b600e817d1acd00961e38003048602cc00e8d670da210341c0838f1a8603840128fcd0606076439c80a7015a389c0ef81b51aca0a3ca6588f91202436c45a826585b2412c10cc3eb224d06d61c0838f036a0b0415384b50abe3e020dac051026200c41c0838f29be50f40da81c5097a467c7c08277086a19244fe84b51ff21c64a8941df87020e3c2fd810703be090477041df9dc206f46b2817d851e00a2056c38f070200746b380251f9a10342fd80ad020e04240be40ad881a02b41a8834b0afe06c61e88bf8815b1034014829107a212d43f88a20804b0094368840d051202b416a85fb022a05f677081e31ac902b63688289004a0f12001c0b3003a359c2068381071e17ec1e38d4306320c3c7608b0903b20a24001817d08320fac0ef80ad020e06c471381291dc106c64b58d6e815b31e481580ad0362389c42e8193138e08640de8d6483bf0f1c6a1840d08320c645848ec1061e17ec3da87c70f76227c7ff90071092091c44081b1081603440a181610d8d05f61c78381016600746b383c706322c2418781d90512000c0be87391d821b44070884f0eba1f1c7ff885b10ce02c406e81431dc105f636889a3134e436c85c90ad2802389c9cd8d64800702cc00e8d67078e0c3c0ec873906322c2414486d1081a14140018419109e05f488440038bf60e3c1c0840d078e03640d88505003a359c18781d90e720c6458482890da20fac5fe8247113e1ed43af8491134e000c85c8eba836308f477040b387020e3c1e380e103be3b040d88b0905fa0bbc8028fa90166098eac1836d0806148a0d8c381071e06c423c8ee083630e3c1c083c71a86077c76084c71c4e03840548415108608bc6b382f71f52219c0578401046a144412881b10cca14748038ff91aca0cec7ff425d8d0615520efc381071e0f1c12181df06023f341179004848b09141c7838119dd091665e8385194d090e12f825c845f219400f80a908f208bc1c783811dc108be23c822f070a3a42117c4791d41086e67d83891955077e17d825e82fb268c4d390db2172091400182d6812b10345b4406783be19b41b44061828e04ec193405f98f632241c08c86803f103431a8243061a110421b801f0cea4704a9f40558c5a1d6c8d2918a805b067c2d6401f803a0fcc186401d8c6a1f8c10d840d06360c9400f83110c6a090c016806100ce007402f80950ae205f44d5805525e20d5c138417d8bf60c6c192801f062218d4016801d043615c40be886f0f6a07648b4822f0dde13ca0bec17d1e9d08be117873b0f2e26bc87b941d014e09766d783851b7108be7a383851ec9078e0de824080bf1ed434a869318ae50e464f908719720ddc3f48cb0803b01840168311003e103400e805f0d2e1a5432a865728aa102ca158cac803b019c030802d012a18d43da8311003e0c942e4801d119a30fc62a84f3022a1c0c37f8cb708fe4fea02fc061012a18d412185fb081a017c2c3889d22d213cc0f1826307cd037e285856080bf18d43e88635048610dc9c6805f00c202542fd840d113a10b442240678c6a090c2fd840d113a037c18d801f0c6a10fc04a802d064a36b43f48f310fc63ccc3e88f3700ce328c6508061081a45a427981e307ce098c1f441e3836e071c38240df8636007c31a843f012a00b41928dad0fd23cc43f18f330fa23cdc0338061086e090c2fd840d00be2274973842d1105019e58491011e5e009c28580de80c3019c016801f00c210ac74d40618c6a103418d801f012a08bc0d981bf03c606f416287e300c2066a117c6350486103420c85fb04760c44123821b8c6a090c2fd859280cf019c31a82430bf6103427641e3812a18d41e081af105613ca033c709012a007c18d840d00c2019c1ee417d8486103478f8f2b1b621f4444e80a71ea621bc0be406787ca0f9c0e182c880c309cc48386a303860f8a016c061045e007c01687090636086c164825c80c3078c04a8635048617ec206826b036e071c132806104d2248413683af07521c1c946961b1139018613281e3012a09ac0e381b700ce18d4030827b075e099c946880709e509ee20683e484cb019c31a82430bf6103413d8265051509ee13581e307be02540e381bf036e019c31a82430bf6103444e8695270632141c48c9684d7078c03386350486103413583e7075e098c27d841884d710341f481e284bb1034146819a843711140f180950062070c15581e3012a070c0188445005a18d43da8311064a08bc146827b071215c413586f3043637a46e4873b04ba314425e928f1afd086e379828d0d96103410d831d11f22404850897f07ce1c441ca84bd21824a3c712426b9efe3da41358dbc84f700b411781e3012a11140338635086e10fc3da8311064a1f4413d8f6f1b8a3e4c135c0a704d6086a13dc28d038600c4365840d04f626449fe8dff1ba6469425e825c84f71bcc47c8901214225fc1b28711097a0f9c9478395218238ba117c067005a1b2c1888325063615c413d83891f42377c7f4822f1ef109ee3658f711f9637547ca822f84f608bc47c93fc8b03070c0df81588ae31f4431a444583c6025431a824306220c942fd840d08321fa43e8889d048e54dc2b883e52b020f9a0f1c067005a1b2c31a87b5003e) (q (ReplayFast.packedGroup 6 0x3d246a180e11612006c0148ec1009239e411a805b01521054342884300e30fd402ec4010b45016e001847d1d21012602d804908d9016e14a85050a663cfc3698021098212244a988c11ae6387419c8e90808b098c11a4029878e0af47da84e502a5006e01483c7000600741658d451612046c14a80051e92350c070803504860af47da95830036011479f93430bba21942ea40458a16128c16789f48037560c00d87b5023614143b9841d0806147c79f86d30982122406f89530a8623042979641008a29c470e4029878e00146a18029006b15a4b698cd710ba02bc8c484f5086639e2014c3c7000a000c2088fb4803b000c1e380e11a8600140148243003a016c01a847b09fd00d601a83c716123ed43a187e903e21e0ca7c832a80b700741e380e11a860014014800300ba0af47da805b2b061dcc2948403083901763fa847b0459016e1e380e11a8600140148003057a3ed4ac1851b24c2087200ec3c701c2350c0028029003a000c02d8fb5029e11f400288650151016e0a68e9080a30d640624035a75e08bc7cc4029805205140a18185006a08d42368e790093021c0c44035828a034c295851d0a5a396c73c816108ae1992014c5692da6335c42e852709e9007600283c7003a3b04096848c803b0f1c0148b09000a007427286ac8053001400181390fea0094116401d878e007409c80291d821232014c22f275d009623c8e90803b0f1c15e8e791d8214b42ac400580063d242fd83c71a8600747a286cd004a090c18c830f1612076400287b50f8e1eec3e282cb1e8e3d0c0248f3f005235140108035123a246486490db215a3874096922f0aae14142be40358f8a3d0c0248f3f1a8a008414a87bb1e8e10341e38e91028609040d280352c763874856810f28a100d61628210805310340388116800b0f1c0128243061e076418c8b091d82350c0018f4900523d0c002827304fa0a5478894351a8900161e3830f03b20c645848f49003a3d143668d43000a3c4400e8f45006a268c45a90db123e42b419f8e1d08b23a441098f3c800b00747a28739006a268c45a90a121b6247c16b833f000a0f2412c4035803a3d14206904b00a2213c083841906820fac8888918805300747a287390d9a0f1c14b80291e8e00d4788805d0de6119a01ac709063200747a28035020e016c4d48e1c80b7049c167940c806b1c2418c801d1e8a10342fd80350e2a12f402889a321b642b470e80ab281a016c9ef81ff20ca03ec16782050d4e078c1dc923680a300747a28739081a17ec3af850518f238744e3814a806b1ce44cc899b21b6263c856875f1c3a141463c4029852e1ce436682491332266c4bf90db131e247c856875f06823874282810718f100960018f49003a3d141e380bf004a076419380291e8600d47a387b70de2014403b801d1e8a1ce4366870f1336263c825880b12f101de20681b080a300747a28f49078e01443fa82ca80a3029c366850d09c6229c4d14035803a02fc01283270fbe000c7a480291e8600747a283c7004a076439c80bf064e1b346a1803500a2387403b82cb0a1a1d7c4d3899d0b9e01746a294251e2101de2fd81390219014600e8f4501d63c44a128d450536029c206810900a250bc45c88bb21b6263c1324051881a06941e983d50696288201ac00300523d0c1e3802503b2007405f83271e8a17ec3e182cb006a141428783091e7e38740288913117a01dc0768e9080ef12f426d8d4505365902028c3092cc2387201ac5fb0006007401283c703b200a47a18f450f860b2c02880a70e723d24366840d1a86029401a4051817e0c9c7a2801b004e351479f8071284a136c78885c1050a1bcc2ab85151c3900d6053840d019d00a600e80bf004a0c9c1e381d900063d147a485fb1a8601dc01487b5006a04c47a380ad00a104c605387390d9a1034a0e8917116a16543b04051814e10340288f3f004e033e0678107021a3874084814a822f078c748410d8aae16fc2de40518dba136484d834b058217046a285570036387408480ce806b00a43da83c7000600747a28077004a076405380bf064e350c1658051015a033c00d80271a8a3cfc16086dd006902b61e38003003a3d1403b802503b2029c39c8f490d9a1034052c8c31192436c45a82d904321d82028c107022e04346a28e911c3a0b0402893c88053000c00e8f45078e00940ec8739017e0c9c0538029283a3d1c3ed840d092d01de6a185050a1e0292014cf490d9a350c4898917219222d43af892301590096001801d1e8a10347a485fb078e350c1818b09005200947a380771e86010409888b5123e0d0c083811502973a440f18d4482631cd47a486cd1a861d7c24080ad8a0a02962868f3f1d460b2a03bc01d1e8a1cd4366840d0492266c4bf898f123e1d74427807708b23cf41fa8418804b00a41e383031612000c7a4801d1e8a1b3420680251e860a5c05282cb0fba125a052c50d023202940208346814b247448d899d131e345a012c3c706062c24001802480530f1c1818b09000600747a287bb0f8a3d1c7a18025881a1d243d58f3d08b22da2001c3c7071e0e04059801d1ace1b440018243004a1ed40148fa906062c2414487c70f761f149fe8fff200e12d447d83d71236389c02090b280530f1c121801d1ace10341c0838f0bf6350c1688327015a359405281310051) (ReplayFast.packedGroup 6 0xd7c4fb8393004a390a05ac0b50156042a05cc0b92111078e2fd817083bf51ec5fb41cb830e01045618ba12b42415a0dec84319ee33d47a8886310ce408419483891fde0fec0b183fd165a094401a90f109ea44aa02ec3f507f60172091c4212c365682028c40d00a2047c00c8122836b107416d41b198822a420d2c6050c26139c914419d8c9a34da0c4c18907a20f24579418987962c120b6c5fb060a0424452864103510426b2880cb8b1e57aa061c18b144901ce1f2821f07d1012e0c589f0808f062c5004021965a17941fc802129ee1712010c00b00960fe459680210986030c06582f904623dac4a9829d118213c41278e610d6a1f547108109008e05bc03940cb9b7e0a7412784870499030e00583b700970fe4596804b05f206247d5404b87f22cb40c48dec80170fe45968df329ee06242e2900f09861b24005902121de120c139829d1cfe3e1c025868b120a030c4a6816d066d002e0c4900f0d92202406584f1049e093473f831f0d6a002c12d812d12960e5485096eb04da3e1a065c4c304e60a747c386f30e26130c4cd899f129a22fc52980cb0b21062e0ce818b08e2103c51f418b8316010442781a5004602a404a41a5942e062c0c3919b13d9067650c819d031606940c38224834b2864906818a833b11c4011818b90de013203cc07916c5062686f8314830b2ff4451413d827a0c8c0c2413d98ee2f9420a80a9027a317c1fd83930012325c4348c90830b0c2c0048c9082fb53b427386152cb5052e121825f1b61047e23e840d023e1d0c19e843d0dca1b840a5414f9e76329c002414b881a107423b83fb0293010c02f80b305a600120a3cda91b2a0e246ce411f88f6047c0a381ca823f03140a3840d090a12a41aa8033023e21b40ac854b0b52331208fc0c511261034254800f0dca047c21e841d0e7e10ec0f691612731051e191833d003e1074b69808708da11dc0a383fb044e350a0a3c32301ad0486370938d25ce148c08f40d7881a11f43398121010e035c23b847d08f610346419059007200dc0bd816300860e14002412181ae0d3c23b847d081a0a84b6985090a6a14cc01c856921e21d6c42e40d7881a07d420e834f08ee027c3f4847d08d211ec370938f1356206497880a701fe20fc205866103de035c0a3820b0241051e32b85370265035e20680872c7a04cc06b817a82770e6c63241319d160a0c695412d849a093c007842e805f00bc01b81d0810303d4110904703d60202044d16d0b564dda03fc08900fe41ea08cc6b70b35045e22481e88227005424c40f1810e03c2087c4772c1d018e0ce8062821b04a463c40f38882159203ec07d01e5042e1d5832681ff052400f40ed874e0fc2036c087188501a6020806900d903ae08580eb1afa046470940eb82262d2a06fc1111d9a38640878d3881a713dc3b793a080d734841788d0a80b72d1c1e68a5e8033034c00c83c70a321334241880910c6534440c94e50152107406f805b029208246a8888d00d610e4a7340df878e00342d0834480d702a402680e1079a2a2c546867900d6214452240d381a6037c37487510032120c28c820703ea534206fc86301bd03862fd8bb3176250c453340df899a0034a7285a08033006406940758d1624344bf890b117e1bcc02586c90986402c38894f100e9033e30295f2803311dc069847d0a32006406740d390c602a2067c1371dd101de2ff85a680370ccc19a801a803321a400c80a701fe206200cc86900ee006405394bb023e1ffc4d591cb0ffa016c2668033001a002c28c85fb045611f444e841b232208fc082931e814f21a40a486811031006643484c904e6133400c90df0a3252ec08f8349015214143da822b0fd211dc4e78ee51dc63bac25f8ee680ef437c28c86510cc201dc43494bb023e0d243f4853880ef029c266800d00ee14641fc847516f502b617982bb0566373c1db8d0e814f1464053807b0bf6105411d840116f5029e32880ff2dc1029611e8b7a8127511c33b407b83da105203bc40105c501c637c818a80b721a4a72829280930adc9dc403584ba14fa012c2ed2da5007611e8ea08037061c50f4003882a00141c280030bf6007400d91612071006e05485fb000600141c2801b048200940a68865277900962fd824101520f1c6a1817f1086000c0028385003a07b4796868310ba006c070802510ca3f4417381351e4e44841fa937b0bad00961e38d4309f221941c28fd105ce14ec09a8f27007e0fd42d7401d84763a8200dc003078e350c0708ec1015211b420a883502fe587c421868523120bb476980930a62148c27c851d230a0a8c165802900f63ddc360842703b5001600183c71a86001400d801d004a00d409d8e90804b016c012801d0036001400185fb078e350c07082bd1f6a01241fa8e9109ca16dc6684049ab06012420d4025878e000c00d80251a8501262309260804b06f4748401d80060094001801b003a051c74840298ac60e5a00ec01b00060f1c6a18e910bf6078a00dc00300360094014801b078e00740028d430152105442180490d0a08bc17693af096214f2024c3c72da613fc1214029803608bc00d80031d2205040248051000a02a49d788670051012600d8003004a006c001800501521a14014822f275e05047484029800a1054054884301c201c200dc3c7000600741658d45000a)))) (q (q (ReplayFast.packedGroup 6 0x1c7c39080d71a860fec0858165002a476430483ff0bf606246598bfd113a1a5496f86050102026c0eb80690c61020630285e90c2617ec26786870cca140c0408567073e04a4a8592cc80e71b7c36d8d430d720dec1fd804f0db21adc2fd80d7114601cc5fe9303031232ca039c6df0db61ae46a1837b06fa0fec102807301ae1b7407b804f02ca004c2fd872f1dfa0e7c310807f049503de2fd85eb1e121a0406288a280e7013c36f86d90db6350c1fd810b0bf614242068184809f1b7436d86d90dbe1ae435b85fb08f61fc402780f72afe01cc10481050e4604d4b4b8d4306f62ff411685fb029a05041c6853b047104d6433875b0bf611ec450902d19ae04d41a584150b422fec0ec8b6d006e4ebc59682f5070a0c4a09accd70bf604d4af48569063104d623d85fb2c3a12540f1812b8bf608f4459410580e6082436d804f08f617ecabf87f1114203dc36f86b90e5e0624082902d042e04d409581b3008504d623d8189026317ec0f18206825718cc35b86b5012247140a6862701421f92082cd4306f60df45fe816527aa0d6a039c6db009e1b7423d85fb2afe219c3ad87f11142132ca0f80f70db21b7c35a91bb032e586c08282bf03de18cc039812b0b1250941f689212bf207ec8f58659029a4daa095c633057e132cb0d819703f60d749138bfd0c9501ce2fd847b1142132cb0d91bb0d7230b40df892100e642bc283833117f90416265961b032e0f0c15495e112421cbc616907281ef1fc423d85fb03fe03dc22388a081ef17ec02781ff0256065c3f8847b237604c436d86d90dbe10540da831910ce216c0be941f07420afc0f790e308d62fac07b8949029a04d418b84dd0082014a07bc0910c6612f40da884f082a1b7436d86d90dbe074c9858cd71b4e041426a8147192a324407b8c8e820b0544492855b020905f623d84150bf6013c0ff812b032e1fc48dd81310d7205f416082a906960f0411e90af03a105f60cb86dd0d721cbc1b18091238a4f540a68c2d215e50cc0be412b8fe211ec09541ff83fe148423d81e2840f08f402141ff8412081c0ff420988f60afc1f242078fe211ec2fd820683ff1ae436f86db040a05ac23d811680df050403741178842045a098c421009e1fc423d86dd0db617ec31685e9248a05ac44f84190892045e2fd812480f717c4551404f8fe211ec36d86df0d7217ec02786b300f6045c0ff820502fe04c420a820788922282102d2db06f6350a0ffc07b009e1fc423d85fb0257112c4504117809e11ec08b407b809e11ec03d811780521fc423d85fb11422a1481c407b8d66013c23d86db0db21b7c35c86b7022e02a420a807b10b604ac6a1840b03e321742d0412b882a17ec1fd8621165a04ac284824122c20df208bc6b3009e1fc423d86db0dbe1ae42fd8303026205fc6a181f10c422ff444f91df022d07c63f8847b0db61b7c35c85fb1a860dec1bf91bb29ae346c82341318fe211ec36e86db0dbe1ae42fd8131036a178c78481ef215e1cbc1a581398482010a098c7f108f617ec0c2404f8fe211ec36e86db0db21b7c35c85fb047607c40f7803902fe20d409881ff0086058c857902d225a0fec66783eb072a2cb409c9315009d07fe2fd847b0db61b7c11d81f103de00e442e817f0fe21b7436c81ff040a02a420a8009248a0fd48908605084908162fd847b0db61b7c11d81f103de00e441a817f262a11ec36e86db0d7217ecabf9039248a2ff485794ec827304e42df85c30aa611720ffcf0d071e3a72098c47b0fe207c436f86db0bf608ec0f7861103b61a4c1a68131007205fc2e3885d0dba1b6435b88a12afe00a426588670696144c4dd846513ed07c62fd847b04761b6c36f86b90d6e4c0cabf83e90bc605fc01c41318bf611ec11d86db0dbe07bc01c8131008507be3f884ee826317ec23d823b0fe21b6436f86b902c642bc89690b513ee0612027c04f1d263adc70a8ee91d5209e4699404f809e0e3c7618e1b1a7e3c3413c8eb0809f38347458131009e3a320f6cf770bc21b043068d5c819303244f941eb93623eb47c18f4d1c5209e480941e7a2d20fcc40241c19eaa0bf4810413d871e0e140a740ad815a0e441c18fcc815b39bc1c28e66815716741c884051cb901d634081e680930fe41b98b0d05e6395c1ec402b805637ac1c18df680570e441c58de08017437c00c800b015610141798f5f1bfa3824015839107f2012468a80ad1b8609fc03a8e03025b0ae427540ad87460a7c09640ab8032002c86f8dd11b0e36141c583911b920fe402480ab09d604b41d180ac81570ae414f80ac80170bc417f800a814b2b0c2fd802783be2e22005cfc1014a398c27885251f7a009c00583851f4e058c6aa803d21be554c0c181c109ea49145f780870151009e86f8fb90092009c6ad40a5a1be3ee41c8838b1f623e9c0248d5b004e13ac0968fbd072a0e8c12d8f6d12961bcc14390a12845009e013827305720a7c1588fbd00ea3db200dc01b01522214116401b8152218c34a80a9082a210c2fd80a5003608f44af813d0a8a145a00dc0a9082a210c05296d3110a1a1434a80250bf608048a4807b015612340f6851700761d6c21193bf0466006c1c985d11e5d02962fd80a500f607ac0f6c5fb04824a941f341eb8152221420a85fb014a080408590df0ade486c21181bf00360b945c441e98012) (ReplayFast.packedGroup 6 0x3465fe8069011a240c24f8134811b01a410b8d430e9a0b84332849f24b901be042886300162ff403482171a86216c4338077009e221403791c10e9a0b8433281e324b901be8b48071060601a410b8d43110601bca8085f50e9a0b840e0866502c2497410a820f2d42197a037d16900d2085c6a186c10dfa1bfc04686a7058a1cbc319806f185102360828d42810b01dc02785fb083202a4451889d0fae132c04282df07ea5712042c077083217ec44e88a30fae54dc26587ef0152007cabf800b009e091c08581b325be0fdc08b90dd12de021481c823b1d263b5c1c3863a810b20642658695015218b42dc808501a2036425081ab0b3e0654259819f011a205a042c8190c5a10640dd812b0082177c50586650162557c042816c835706ac250414f8bf6053a0e0c6330c5605fa0d9c87f2382102c3308846822f350c0b58419048e045c96f41ad815a1b0207ac0f51965069e20b81508343059401685ad032e105a0cfc1cd0c31066e5f2810a833317ec120803883273b040d34135826a17b409e800507023d6a0c8c5fb047a326463d838f1911063e229809d195a33c41c78cfe831b1af461490af042d00b66a185ad005a065c0a84187832656ca037c1b3008500760cc81930cbd000e0ec8069042e17ec001813d01664efc173801d00de00d20c2c57907f645a203ed4bf095e169414c817b00fa005a065c37d205a05949ea8150812b0564020804d0186032c536407b8082013403d8175012a2eda096c3b30b590326441961b16e102b60ce80c90159049602085fb15462d7452a849281931ac489c86ab030502b6b22961f03f205fa055c19723760f0203dc041009a127c03d409583ca0254560903b20d647d204ad47b17e500ae2f38a6e8017002c006c0410129002e03b804f025a12e4054852504aa12dc00c8865001a002c8d5831f00560bfc0568af080ef013c206847703ea11ec0da807701920fec0878525096e002e00c83f9001602aa087c1f5036a0fec06b40f5865e08ca064c07708f6103406490dd00321afc07a81a101ad03d6206801902d1032603b847b08ee11f4206804f0192149425b831f00560bfc056810e805700ac6c440c988ee03d203bc1f508ee1f8c04f4069848a0322027c6df0db21b6c0278069024a01dc20681f508d206d406b83fb1a8606b4a7382351d8202bc2a48597010e05fa0a7c23b008501de034814f0082049436e86db0dbe00e403b80f70fae04c44428f09009a05f61e78ac281ef010407b80a480ef01a40be81970dbe049436d814f1a861ae42fd849f2372112c265961b01ce1f5ca06820d11460abc0fd886700ee3b4c22f417d829e010409286db0dbe17ec0adc58502a1053e0928069009e1b6c36c86df0d7217ec0ad814f04760524021c043027a3a841c082450009053e0cf849f253220bc0a7415b82d6010403486dd0db61ae435b815b0fae1c7c0988867110a1d6c026849f0c3a4bb4561415b80d217ec45088a300af015c01340e7a3a2039a0a8c5fb047600e20a7d0af225a1dec085412588ee04940a6c5fb008216140ef8ac28297067c2c4412588ee01a402786dd0db61b6436f86b90bf606340a583e90e420ab445088a301ee219c0b580cf0842112c092414b88ee063403486dd0db6036c3ad87d710ce04c2067c5eb230a033c0a4d0af07f644b408541318bf6107a06dc5fb1142228c02b8b8880d31b7436d85fb00d211dc1f283e70e42228c433875b004f17ec02081e3004e2b0a039c5fb01b619ea034c6db0dbe1ae4034902d00e603d6206847d0291032610d8ce480e701cc02786df0db61ae4034902d0dba1b6435b80c90e4603d4098413986c20072098c16b0bf601040e58bf6820b217417540f58bf6228c43388a10996507c10b8bfd035a00d401289bb01ea04f402080b3277e101c22191ad059503d643384cb042e2ff40d680b10b4232ca064c5fb00e6228c02786df0db61ae4034902d16121ad439781890bc605fc6168b8904de34f409885fb01224c8c12b82a528f6063a039c04f0dbe1b6c35c8069205a2c2436e86d90d861adc35a87ef0fae1c7c390807303120324009815b04de34f408280f50271051e24f8134827317ec04d8257054a058409c81870b720c1a07ac1891a7a05840078b0902d617ec07a8419113a04e42dc9675060e09d4140814f032218e4568839d20ad04e60c485fb03ba095c15281870476010a07ac4cf10ce221442d8bfd026a1a5c078817f0d9e461407a8603134104d622885ed170d041658480a9082a32cc0de8f0f03820fac1fa82fd0ff62e1c7a9839d0dee1cd41b740c98d6e1ae481680730192041405481ad10ce44ac3ad90f0820b1ae4816816b020a44ac878830f0c5a51f43ad92450c9e194420c8117081504160c486b9205a2c2435a85fb064e041420c889d07ea0b7458a8d3d0336095c8e18cce820b219c5fe81050eb6051a082c85d0955032635a86b70d7240b403981890bf6041409a853b019222744338bfd028e1d6c09c414799ae12aa064c14b020a0c9c2fd888508320fd458a8041019216cc69741358312041489590f1061e13d488d8c79236609bc12981ea820b06b46598ec1015e165a039c40d035a01cc89590f10103021c27a96d280e7103400a85a101ad01a602786dd0db61b6436f86b90d6e350c102837b06fa0fec03987ef0fae)) (q (ReplayFast.packedGroup 6 0xb6018800b0c5e01dc20a800500de216c43388650006013c2fd802d0d7a1afc1ba87270fde1fc44428073012200ba039c0b1010901be34b8190805f01bc01780170176066493a8041093e184406180fb022101be13082c5010632040cc402f882a01bc017817f033100be017807280df060c00b845b033100b6018800b0c5e01dc20a80050006013c857837f005a06642f38015001e059c252803910b6219c432800b00ee013c2fd8a99047a199403480890e4e1b043f8806e81131c6c37c91b7114101be051874d01ba0c9a018c00510ce2194001800b00ee17ec03787f1110a00c40b183750332022404d81d10123127c11e408980ee002c001886510ce1fc401881630332059431785fb0e3e007410181d500c208f41da89d4806318bc20a837f0d7a1afc4018817003a06840148061006241c454c890f0eb6335c283807385d60c9a018c0312a2631d2030d07303aa135c54c81b8805302340cc401d838218cc0cc400590ca000c005807700c200a4039806f0fde221400e881706ea001424f8088811b070432f408982a207040d3401d80c200a40378885003a000c014800b00c201bc8578077110a0242037c00b0c5e000c03b804f0bf601ba039c00b0c5e01dc001804f0bf61fc4037c8a10e521cbc915919523721bf4857922302a100a6030802910ca000c005807717fa0fecb2b8cb280c300a443388650006002c03b85fb00c22ff41fd83f306e206f46598b2d0fe20aa40a091bb0bc2150408181970cbd018642d88650006002c03b804f0bf61054317806100de054401680690b1a01ca042c0b9064d01ce34b8077082a0d2c42d886710ca000c005804f0bf62284949844b0df21a8403f872701124c0a034c6970fde22848dd83ef2525018603b84150696002c317802910b6219c4328003009e17ec03087ef00d22282030c4150696023c16283b10dfe065c046808919924f5415a86c1013a048c3cd87268053219c4328003001601dc02785fb005201cc450959b0fde1fc4a778085082a023404885e7056a0182044d4ef0d7e0dd425080888123127c0a8408da9de058c857806f09421afc047808988620c9a042cbfd07f63ddc1b880f5021605242838e5b00a901ce014885b10ce2194001800b00ee013c34a8885105e01cc5fe83fb2a6e3ddc37c81ed0d820aa46ae819b01e901ce2fd84150c5e0d2c034804102b601be1a5912d215e2174a70832680d320bc34a808f032e0b1437f83b10e4e0324a9881c11aba0282014c00300ee013c0148197003a22143fc872f245654dc85793d4803b216c43388650006002c03b804f0bf622843f787d70fe200745fe83fb07fa3ddc07a810b17ca141c3ad800704a21b04329874e803b001440b872d24521bfca6b849f08a500163178415032e4f540e091c52646024430f9227000a0c9c0a9818128120f0a002c19727aa187c0b19323082a141c250818f0965000e0058077009e17ec042886510c6219c42d821700d201bc0018bfd00e62c240858ec1016200743f787d7110a022404680d9022602aca509139016604f4002804100520e040488f611a9a0a5457f40b3893e114c04e8b86811b042c7608d432056578c04681470157240c5038e0b078102360c480291206065c1e086af077d0226042801d110a1f5c3f7885b0016218c10b806910ce01bc4328073021602c40018d4300ee013c2fd87250e36022481595e30d82201c3098903249a023409e800500820e0406181091ec102365fe8146811300743928085110a218c037800b10ca01cc0018bfd10ce01dc027810b00860364044849f029d022602a822300c3027403d401d810a216c0058863042e01a4433806f10ca01cc08580b11612000c5fe81d91a8601dc02785fb114245a400e827300c2064c04493032d421ccc046902b021a041c991814324ba199427e804100a64fe41658e29071e38b2046d189023205848784089aa1e1c9c0e286ff05890186027807700160214431886710b6000c5fe806f10ca01cc085801d042e01a40588ec11a86053c92c808d0e4e1bfc1628c81024e0184044408d810a216c005886310ce01bc4328073021601dc0a785fb11424a646a1883502fe013c0018bfd003a070492284df1db900760348d43011a00740c9814e80e702140018bfd0016218c10b886700ee013c2fd87f1114202cc03980ab0e521cbc0c486fd244502ae027807700160214431886700062ff43f880b300e601a40028381027a17ec154834b015604e2059c0691a8617ec0a7801d06960904021401d8e5e02340e0801c80e717ec03b87f1009e01cc6a980aa80e701dc0f18072811b1ca439781c1031901ce03b808500062ff4431800b0a4256845c34003810a218c005806f03b201a410b8d4310b6219c43280770bf6105409f87f11142091c0a7835d045a0b0415480ab000606f459682f702820514760853f03263d3483880e903b5000e0a78d4302d601a409e80050166000c78c83990c5a01ca037c00b010a218c034821710b6219c03b806f00ba1052037c00b010a218c42d886700ee013c2fd8bfd00de22840688807020a045c04686c0822f1c6c37f83bb022706240a3410581a2201c5fe8d43089e041436086ff035e044ca768187003a069a082c069042e1d34082845281a32ff4034821701a2113c481874d20a60416332820f0085) (q (ReplayFast.packedGroup 6 0x13200ec5fb047a503c04a401b802a1fc43f187d70fde003c001800b00ee013c2fd87250e320fa41f281970c6604c41d183a70742221400d9227093e08f400e83fb082a0c3c00f80b5281e01640d88c8c803f03ac238401d8bf608f4080895f17fa11c404e80df09ae322a00dc5cb0b9242d44fc4015801e000c03b804f0bf62284a0f88a30996219c00d8bfd0c960074064907707420574231945f025a2ccc30486bd0d7e00543328727292218cc26892270a060d9c0f1823c803b003c03b85fb1146006c5fe864b10ce2284265941f0dda0034001800b009e1be443e87f921c61a8439382bf05861b0403987ad0f6212bc193801f0cca3b4c204855d003a03540ab93810b61007600e902b01ba0e9401d822101ed007e02786f90e4e003c03b941f0bf6228c433801b17fa1a843d684af00161bb445084cb0c96000c3fc82bf00e612f4139887d001a19840b3860903e60e949118069231e1344a66802d048215dc00f89e302de38c472184e11c79007e2fd824107c238fc0ba8078803b17ec1f391810b5a160ca48401b80ee17ec45188671142507c376800f0006002c027841507f60ff41f9801d003654dc96f8209105220b4a45810b12ea153a00dc00f00ee10541fe85fb1142132c4518867283e013c00580030dda007433283fb0036003437c887d0ff235749238727057e0b0c36084af0aba15447bb854d02ad007620a83fb00360fcc2fd860b0b9247643f287f9057e0f7c085895f047604a4073400f800601dc02785fb001e007401486ed1142507c45184cb10ce007c20a801b00e20fd496f860b00b9007e03b85fb02e201dc2fd802911462ff403b801d0bf608f4005800d003e00a40a680db082500a600e800d001601dc2fd87e30fe200a411e85f700a600d444e84cb006100d64428bfd0069014e4938a350ad100d604e8453168900c6001801f00ee00742fd8029047a002c00685f7038e1fc43f187d7001e013c20c80a9113a04c434a83e50e4a1c6c0c28327036600dc0d640298fe21fbc00f801d001a000c0058077005206fc0e480e5062e00c408d8470806317bc68f8d650726348a014c077003e127c442921b0831007e00e800d0006002c03b85fb0d660fa412083e7058617dc41a885d003e1fbc3eb8131110a127c07d80df08e1007e03b85fb003a0904005800d00061acc1968b38803b0034001800b00ee17ec00e88a1283e228c433801f07d20f9c156882f005200b42fb823b0896052a016c17f038202342e3924502be1342014c5fb00ee00740278003003e0f9c1f4800d00161c9c044823b005217da00fc0770bf60074451941f11421bb4001800b009e00b40e381b700620afc00f87270bea543c37c86fb0b8e2f943f28cd702160fd4175401f800601dc00e85fb1142507c451802d00620ab415f81b7038e06fc43384cb001a002c02081e3003e171c0bb875b231201f426884d908de014c43f887d17fa048c1a9403180ae0f92016c0770bf60074451800d00590076007800d0006002c03b804f0fde1f5c3f187f1003a1a542658885083202a409883e507ce1c9438d96750d8206140ce80f3064e578c0d980d500aa00c418b80410bf62b0c2b683cf035100c60e380ac803b1fc43f7800d0006002c03b85fb093e00741f4823b05861c940ac85f7017e05ac02084ad17ee2b0c31192ea803b01dc001800d0fde1fc42fd889d10ce216c24f801d17fa00b40e18581037e00dc05f8be52246038c0748041005f05ac2fd801f231212b45fb8ac317da15d40fb402d8bce009a00fc14d17e1007603b800b0006003424f809d08a6007a007c00d0006002c03b804f0bf6172435f9169012e2274450886710b61fbc3f888070c0a184c48183e5055a0b0c007801d093e2ff400783e70c1e1814558802d0b02009c922825108020fdc663402d88aa11ca014c16b024900761f383e5082a007422885ed07ce007e23981bf16890076078822300da018c0b084a12b01003e1f3860f0c2e1814007849f0bf611442f6823d1689003e5fe800f0a26042a007c5fb004a02440e9400d80ee218c002c0a90019000e001800510024372002c003001601dc02785fb000a1064abf80a9114622741ff83fb07e6007c3f787d70d2a0c9ca9b888323b2181430b8829105a4704a45902d108e067427c85010026003c86b84a701ba09c400e8d59034a032c9ea81fd1d9d0076162808f00fe0542002c003001601dc432800523b20074014816b166640b48c08bfd07f600b43f88cb3031240e439296ab024900b61fd8bfd0d7a058c42d8865001601dc02785fb1142507c39381c1005a042c2839129006900b60e0922b03ce0aa403e4029803a00144328003001601dc2fd802917fa0fec1f980f50fe2228401681510bce0104052402dacea18a40a08428805300740018005001601dc027841506f20dec00986bd00521ca4393834b1ee900a6442849f0bda05442f3807a803b000c00291d9001601dc027802923020dec2d686bd100600743938885093e17ec1d6401d83320074030402980ee002c037885b10ca00b4001400590b62194001800b00ee00140378029005b2ff41fd802d0fe208b2016c0f5004a042a014c077001600140378867000617ec3178031005a1c94acd801d23760684913861909ae00a40b181d7033100a62fd837f00522014b50844b0479) (ReplayFast.packedGroup 6 0x122c003810f0916001c23b847d008600140b5848b0012001c06b84770022000c04f80c508d211f423d840d000217ec40480130802100c0058be5015e15a40438c93235a003452f931317190036200840302fe08a478590811a9202f41dd813b01c1002e04f811c800f0014245847b081a11dc0088003013e11f4003803d02d6122c23d840d0032437c23b80110006027c062800908d211f400685690d8e021c0b1817f00ea186ca7380bf0bf6006c00592eb1861002e3aa8a5f171a016c5cd40038012122c23b847d08f61034446800321be00640028321000e002c2b496d3001b217427a8cd6801710340b5808708da05fc03a861b25da0132003c01916f6441400e4003800e122c004820101ae223423b846908fa11ec206801100020014001962b02d2022c0218037046a16d440c81b5018e1fdca0b878b058e0eec24740078916002410080d70022000423d847d08ee223408f87e90eca560c00581b508060fec043876f081a0014021962b00be26ac40c85df0bb64bc483a81212396030402c800701d6011a005c48b0fd2035c446847708fa11ec0088005036a0fec0bf85c70016017c022400b881a13940aa80eb03162902004c48b08ee11a423e8011000a004c005800d26d200248bc817b225605fc306803f001e223424f400f8d2e1034062809f0b161a0402e80ee801b002c2458013000a11dc23e847b0022000406b800d001e22342fd809f0802100c0bf80c504521a542e383fb02d246b44598ad715a658ac785857b1a920b1c54a400f802217ec44c848b002611ec23e8477009a003400580d708020fec00280110002003c0118835034605fc2e380432c56017c62592f11066177c2ed80510c32416c27484ba801f122c009847b08fa11dc0268023000a00340bf85c710ba002c06b840107f6103400885690096010c02f808b014e03fca7288330bb61fa4069805901d500362458011000a004c006847b08fa11dc1b585c7010e002c06b840307f61034021805f0116029ca728512801b122c04380130016035c201800508ee11f423d840d00221a544468025025d002e245800508d211f423d840d0022437c00c85730d72003400581632b6a40b4aa9802309ea1734026400da6d20024aa9400b891611ec206801921be0014005800d009a0dac040802302d6291431b8ab6801b002c002848b081a13c401e832108f60064009816b08ee11a400880010bf61a54424888d004a0314043817f2c3e08a403a8bfb0c0a539c96f8d49059a019456d800d14be2e3402d849a801b122c23b847d081a1d5400d400b800a122c206832108f6006486f801308ee004400085fb001e100c200800b001a223400a808709ea108c2628ad10eaa3f9c19a89ec802b122c000840d08f6006423b80050642003c22681f0801b001401e8321091611ec206801921be11f400885fb06d6462427a8b4f0452226441a95710096026407e80f880170004245840d08f6006423b80050642003c23e80c5111a002c3fb849d02aa03ac025400b891611ec23e8477018a2234002856b0015001e003862d09a5002e026840d00320c840b5801b002e0bfc4b44009a4de06d2002c48b08ee11f423d840d0022002404f87e90fa21ed4005801906461214254800d04e600cc8828237000a0e4471b8d811c6a3914035801527f5002e01c938f02650026245847708fa11ec2068009021e04ca004c019001a4414004800b1da10036006801f1c8e0e0c770401f870a0e4471c401d802e006c17f81371b3a0e146d4401b9dbe3c341c28ee8802f3b545c58ec6802b046c08a8d8e802700440da400f801e0dca008c1f50915003e066802100920e1417f859c801b3b5c1ed8e3a8007058c4938a3512be00dc00b83fb0005002e0f08f0c800f05e41de40058be63b1c7758eb727f6367a001c01100265854174400180ee000c0078015000200141d0846307e618240da888501e2181a002c015001a01dc00281b5110a06d424f809d004e01040268aa30082019c2f8816b0055001600080150fe21f8c3eb800f001a000c0058077009e0ffc1fd810b000a04c47bb886717fa001c01383a300364e1c067862b0bb1006e2f38055037e151a003d61b2bc61b0438d83e92d56001c026804102f9001600a87e300161fc400783fb021602fc1ff8001001a000c03b804f0bf60f941f391d90e4a5aac002889d10ce2ff4663804d008205cc0a686230036179c316921f00aa03a4017401b81264c3c5ce400580ee00544428004800300543f887e30fae003c0058077009e17ec000869700360074265961b0192220c8ec860907f64154414882d2382522c0ce810b016a25d49e9401d893e000200dc015001e000c03b83a107e606d4442844e800300543f887e30fae1fbc007800d0006002c03b85fb047a00041f283e70586007400d83f30c0e22140da401b8036132c96f80c8803b03b4966401b8bf608f423885d3113a216c00d8bfd07f6324c0f4401ba30202dc2f68601023634d2000c5fb00ee08f400d80150fe21f8c3eb87ef001e000c005804f02620e941d183a110ce221400e895f17fa02747788eab1d2a3bbc7798ec900021414129401d805a17ec11e83fb082a192c187801f016a007434995dd00520b0c0e78d58805b010406140298bf608f453680410c82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34988 : (runProg 6 (evenMask 217) (s34988,get4 s34988 0) p34988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h64 h78 h87 h90 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4409 u23 23) u60 60) u87 87) u124 124)
  have u81 := (R (R (R (R Z4410 u23 23) u60 60) u87 87) u124 124)
  have u33 := (R (R (R (R Z4411 u23 23) u60 60) u87 87) u124 124)
  have u97 := (R (R (R (R Z4412 u23 23) u60 60) u87 87) u124 124)
  have u14 := (R (R (R (R (R Z5112 u23 23) u60 60) u78 78) u87 87) u124 124)
  have u26 := (R (R (R (R (R Z5518 u23 23) u60 60) u87 87) u90 90) u124 124)
  have good : Claims4 f s34988 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2928 113),Z7724,(R u1 Z3 1)⟩,⟨Z724,Z4798,Z724,Z724⟩,⟨(R u94 Z1500 94),(R (R Z5793 u60 60) u124 124),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2227 107),Z7025,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z174,(R u128 Z3246 128),Z174,Z174⟩,⟨Z996,(R (R Z5044 u60 60) u124 124),Z996,Z996⟩,⟨(R u128 Z1669 128),(R Z6244 u16 16),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u109 Z2360 109),Z7255,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3496,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1114,Z5377,Z1114,Z1114⟩,⟨(R u109 Z1936 109),Z6638,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2613 113),(R Z7385 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3758,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1309 26),(R (R Z5568 u23 23) u87 87),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2060,(R Z6901 u16 16),Z2060,Z2060⟩,⟨Z2782,Z7520,Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2999,Z7764,(R u1 Z39 1)⟩,⟨Z776,Z4864,Z776,Z776⟩,⟨Z1572,(R (R Z5847 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u43 Z2246 43),Z7097,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z193,(R u128 (R Z3315 u124 124) 128),Z193,Z193⟩,⟨Z1018,(R (R Z5224 u23 23) u87 87),Z1018,Z1018⟩,⟨(R Z1779 u97 97),Z6302,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7305 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z3555,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u94 Z1139 94),(R (R Z5429 u23 23) u87 87),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1976,Z6751,Z1976,Z1976⟩,⟨Z2667,Z7415,Z2667,Z2667⟩⟩,⟨⟨(R u107 Z558 107),Z3800,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1387,(R (R Z5669 u60 60) u124 124),Z1387,Z1387⟩,⟨Z2080,(R Z6925 u16 16),Z2080,Z2080⟩,⟨Z2819,Z7576,Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 Z3139 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z829 u78 78),(R (R Z4902 u60 60) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1605,Z5972,Z1605,Z1605⟩,⟨(R u45 Z2309 45),(R Z7183 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u14 Z249 14),Z3359,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1034,Z5271,Z1034,Z1034⟩,⟨Z1850,Z6356,Z1850,Z1850⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7328 u16 16),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z393,Z3616,Z393,Z393⟩,⟨(R Z1224 u23 23),(R (R Z5524 u23 23) u87 87),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z1995,Z6779,Z1995,Z1995⟩,⟨(R u113 Z2713 113),Z7438,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z604,Z3873,Z604,Z604⟩,⟨Z1410,Z5730,Z1410,Z1410⟩,⟨Z2100,Z6954,Z2100,Z2100⟩,⟨Z2850,Z7628,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 Z3195 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z970,(R (R (R (R Z4976 u23 23) u60 60) u87 87) u124 124),Z970,Z970⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6172 u16 16),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2326 109),Z7217,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3439,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1078,(R (R Z5313 u23 23) u87 87),Z1078,Z1078⟩,⟨Z1880,Z6486,Z1880,Z1880⟩,⟨(R u113 Z2553 113),(R Z7351 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3680,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1251 u87 87),(R (R Z5544 u23 23) u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2043,Z6824,Z2043,Z2043⟩,⟨Z2759,Z7477,Z2759,Z2759⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4745,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1456,Z5763,Z1456,Z1456⟩,⟨Z2201,Z6982,Z2201,Z2201⟩,⟨Z2876,Z7676,Z2876,Z2876⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z2946,Z7746,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z749 u16 16),(R (R Z4810 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1510,(R (R Z5811 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u107 Z2232 107),Z7032,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z179,(R u128 Z3294 128),Z179,Z179⟩,⟨Z1000,Z5052,Z1000,Z1000⟩,⟨(R Z1754 u33 33),(R Z6256 u16 16),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7288,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z354,Z3503,Z354,Z354⟩,⟨(R u94 Z1126 94),Z5384,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1955,Z6694,Z1955,Z1955⟩,⟨Z2628,(R Z7390 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u43 Z516 43),Z3762,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u26 Z1316 26),(R (R (R (R Z5574 u23 23) u60 60) u87 87) u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2064,Z6906,Z2064,Z2064⟩,⟨Z2786,Z7529,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u107 Z3037 107),Z7846,(R u1 Z43 1)⟩,⟨Z811,Z4870,Z811,Z811⟩,⟨Z1578,(R (R Z5854 u60 60) u124 124),Z1578,Z1578⟩,⟨(R u107 Z2269 107),Z7131,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3319,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1022,(R (R Z5230 u23 23) u87 87),Z1022,Z1022⟩,⟨Z1784,Z6310,Z1784,Z1784⟩,⟨(R u128 Z2481 128),(R Z7310 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z381,Z3572,Z381,Z381⟩,⟨Z1201,Z5475,Z1201,Z1201⟩,⟨Z1983,Z6762,Z1983,Z1983⟩,⟨(R Z2676 u124 124),Z7423,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z586 u16 16),Z3816,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1391,Z5685,Z1391,Z1391⟩,⟨Z2085,(R Z6930 u16 16),Z2085,Z2085⟩,⟨Z2834,Z7586,Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u109 Z3147 109),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z922,Z4942,Z922,Z922⟩,⟨Z1614,Z5992,Z1614,Z1614⟩,⟨(R u109 Z2313 109),Z7189,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3380,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1038,Z5288,Z1038,Z1038⟩,⟨Z1859,Z6406,Z1859,Z1859⟩,⟨(R u49 Z2525 49),(R Z7335 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z397,Z3620,Z397,Z397⟩,⟨Z1238,(R (R (R (R Z5529 u23 23) u60 60) u87 87) u124 124),Z1238,Z1238⟩,⟨Z2018,Z6787,Z2018,Z2018⟩,⟨(R u113 Z2720 113),Z7442,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z608,Z3877,Z608,Z608⟩,⟨(R u26 Z1414 26),(R (R Z5744 u60 60) u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6960,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2859,Z7639,Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z158,(R u94 Z3202 94),Z158,Z158⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z5009 u60 60) u124 124),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u128 (R u94 Z1655 94) 128),Z6194,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u45 Z2331 45),Z7228,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z309,Z3455,Z309,Z309⟩,⟨(R Z1093 u81 81),(R (R Z5330 u23 23) u87 87),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1886,Z6514,Z1886,Z1886⟩,⟨(R u113 Z2557 113),(R Z7358 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,Z3690,Z455,Z455⟩,⟨(R u26 Z1255 26),(R (R (R (R Z5548 u23 23) u60 60) u87 87) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2048,Z6843,Z2048,Z2048⟩,⟨Z2769,Z7490,Z2769,Z2769⟩⟩,⟨⟨(R u109 Z657 109),Z4749,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5769,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2205,Z6989,Z2205,Z2205⟩,⟨(R u128 Z2880 128),Z7685,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u26 Z2966 26),Z7754,(R u65 Z24 65)⟩,⟨Z756,(R (R Z4821 u23 23) u87 87),Z756,Z756⟩,⟨(R u94 Z1554 94),Z5821,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u107 Z2237 107),(R Z7055 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z185,(R u128 Z3304 128),Z185,Z185⟩,⟨Z1004,Z5197,Z1004,Z1004⟩,⟨Z1769,(R Z6278 u16 16),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7296 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z360,Z3519,Z360,Z360⟩,⟨(R u94 Z1130 94),(R (R Z5400 u60 60) u124 124),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1964,Z6721,Z1964,Z1964⟩,⟨Z2651,Z7400,Z2651,Z2651⟩⟩,⟨⟨(R u107 Z542 107),Z3767,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1323 26),(R (R (R (R Z5581 u23 23) u60 60) u87 87) u124 124),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2068,Z6913,Z2068,Z2068⟩,⟨Z2801,Z7559,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u107 Z3045 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z821,(R (R Z4880 u60 60) u124 124),Z821,Z821⟩,⟨Z1585,(R (R Z5866 u60 60) u124 124),Z1585,Z1585⟩,⟨(R u107 Z2275 107),(R Z7173 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3325,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1026,(R (R Z5234 u23 23) u87 87),Z1026,Z1026⟩,⟨(R u107 Z1818 107),Z6328,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2495 49),(R Z7318 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z385,Z3589,Z385,Z385⟩,⟨Z1215,(R (R Z5485 u60 60) u124 124),Z1215,Z1215⟩,⟨Z1987,(R Z6767 u16 16),Z1987,Z1987⟩,⟨(R Z2680 u124 124),Z7428,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z591 u16 16),Z3825,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1397,(R (R Z5699 u60 60) u124 124),Z1397,Z1397⟩,⟨Z2089,Z6936,Z2089,Z2089⟩,⟨(R Z2838 u87 87),Z7593,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3179 u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z932 u81 81),(R (R Z4952 u23 23) u87 87),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1621,Z6012,Z1621,Z1621⟩,⟨(R u109 Z2317 109),Z7194,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z276,Z3392,Z276,Z276⟩,⟨Z1042,(R (R Z5300 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1866,Z6430,Z1866,Z1866⟩,⟨(R u49 Z2529 49),(R Z7339 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z401,Z3639,Z401,Z401⟩,⟨Z1243,(R (R Z5535 u23 23) u87 87),Z1243,Z1243⟩,⟨Z2025,Z6796,Z2025,Z2025⟩,⟨Z2734,Z7449,Z2734,Z2734⟩⟩,⟨⟨Z612,Z3881,Z612,Z612⟩,⟨(R u26 Z1424 26),(R (R Z5751 u60 60) u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2175,Z6967,Z2175,Z2175⟩,⟨(R u128 Z2868 128),Z7646,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨Z162,(R Z3232 u64 64),Z162,Z162⟩,⟨(R (R Z988 u81 81) u87 87),Z5023,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u128 Z1661 128),Z6218,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 Z2335 45),Z7238,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z331,Z3462,Z331,Z331⟩,⟨Z1098,(R (R Z5339 u23 23) u87 87),Z1098,Z1098⟩,⟨Z1890,Z6540,Z1890,Z1890⟩,⟨(R u49 Z2576 49),(R Z7373 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z472 14),Z3710,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1292,(R (R Z5555 u23 23) u87 87),Z1292,Z1292⟩,⟨Z2052,Z6863,Z2052,Z2052⟩,⟨Z2773,Z7501,Z2773,Z2773⟩⟩,⟨⟨(R u109 Z664 109),Z4783,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1491 u30 30),(R (R Z5776 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2214 43),Z6996,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z2884 128),Z7695,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z2995 u90 90) u124 124),Z7759,Z35⟩,⟨Z772,(R (R Z4856 u60 60) u124 124),Z772,Z772⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),(R (R Z5832 u60 60) u124 124),(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,⟨(R u107 Z2241 107),(R Z7062 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z189,(R u128 (R Z3311 u124 124) 128),Z189,Z189⟩,⟨Z1008,Z5207,Z1008,Z1008⟩,⟨Z1774,(R Z6288 u16 16),Z1774,Z1774⟩,⟨Z2435,(R Z7301 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z369,Z3545,Z369,Z369⟩,⟨(R u94 Z1135 94),(R (R Z5415 u60 60) u124 124),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1970,(R Z6732 u16 16),Z1970,Z1970⟩,⟨Z2660,Z7409,Z2660,Z2660⟩⟩,⟨⟨(R u107 Z551 107),Z3793,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1362,(R (R Z5660 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2076,(R Z6919 u16 16),Z2076,Z2076⟩,⟨(R Z2810 u23 23),Z7570,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 Z3115 45),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z825 u78 78),(R (R Z4891 u60 60) u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1599,(R (R Z5872 u60 60) u124 124),Z1599,Z1599⟩,⟨(R u45 Z2299 45),(R Z7177 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3351,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1030,Z5257,Z1030,Z1030⟩,⟨(R u107 Z1830 107),Z6340,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2508 113),(R Z7324 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z389,Z3606,Z389,Z389⟩,⟨Z1219,(R (R Z5503 u60 60) u124 124),Z1219,Z1219⟩,⟨Z1991,(R Z6773 u16 16),Z1991,Z1991⟩,⟨(R u49 Z2688 49),Z7432,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z596,Z3854,Z596,Z596⟩,⟨Z1404,(R (R Z5714 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2093,Z6944,Z2093,Z2093⟩,⟨Z2843,Z7614,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3184 u30 30) u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z957 u17 17) u23 23),(R (R Z4968 u23 23) u87 87),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1630,Z6050,Z1630,Z1630⟩,⟨(R u109 Z2322 109),Z7200,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z289,Z3399,Z289,Z289⟩,⟨(R Z1067 u17 17),Z5308,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1875,Z6456,Z1875,Z1875⟩,⟨(R u113 Z2549 113),(R Z7345 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z405,Z3671,Z405,Z405⟩,⟨Z1247,(R (R Z5540 u23 23) u87 87),Z1247,Z1247⟩,⟨Z2034,Z6812,Z2034,Z2034⟩,⟨Z2754,Z7464,Z2754,Z2754⟩⟩,⟨⟨Z616,(R (R Z4737 u23 23) u87 87),Z616,Z616⟩,⟨(R Z1438 u60 60),Z5756,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2196,Z6975,Z2196,Z2196⟩,⟨Z2872,Z7663,Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z166,(R u128 Z3239 128),Z166,Z166⟩,⟨Z992,Z5032,Z992,Z992⟩,⟨(R u94 Z1665 94),(R Z6235 u16 16),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7246,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z344,Z3488,Z344,Z344⟩,⟨Z1105,Z5372,Z1105,Z1105⟩,⟨(R u109 Z1924 109),Z6562,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2602 113),(R Z7378 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z500,Z3724,Z500,Z500⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z5560 u23 23) u87 87),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2056,Z6872,Z2056,Z2056⟩,⟨Z2778,Z7510,Z2778,Z2778⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4793,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R u94 Z1496 94),(R (R Z5783 u60 60) u124 124),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2223 43),Z7010,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2893,Z7716,Z2893,Z2893⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2934 113),Z7725,(R u1 Z4 1)⟩,⟨(R Z746 u16 16),Z4804,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u94 Z1501 94),(R (R Z5799 u60 60) u124 124),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2228 107),Z7027,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z175,Z3263,Z175,Z175⟩,⟨Z997,Z5047,Z997,Z997⟩,⟨(R u128 Z1671 128),(R Z6248 u16 16),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2361 109),Z7266,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3498,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u94 Z1123 94),Z5378,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R Z1939 u97 97),Z6662,(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨(R u113 Z2614 113),(R Z7386 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3759,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1310 26),(R (R (R (R Z5569 u23 23) u60 60) u87 87) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2061,Z6902,Z2061,Z2061⟩,⟨Z2783,Z7525,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u43 Z3011 43),Z7806,(R u1 Z40 1)⟩,⟨Z808,(R (R Z4865 u60 60) u124 124),Z808,Z808⟩,⟨Z1573,Z5848,Z1573,Z1573⟩,⟨(R u43 Z2247 43),Z7101,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z194,(R u128 (R Z3316 u124 124) 128),Z194,Z194⟩,⟨Z1019,(R (R Z5225 u23 23) u87 87),Z1019,Z1019⟩,⟨(R Z1780 u97 97),Z6304,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7307 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z3557,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1140,(R (R Z5451 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1979,Z6753,Z1979,Z1979⟩,⟨Z2670,Z7417,Z2670,Z2670⟩⟩,⟨⟨Z559,Z3810,Z559,Z559⟩,⟨Z1388,Z5671,Z1388,Z1388⟩,⟨Z2081,(R Z6926 u16 16),Z2081,Z2081⟩,⟨Z2821,Z7578,Z2821,Z2821⟩⟩⟩,⟨⟨⟨Z87,(R u109 Z3141 109),Z87,Z87⟩,⟨Z883,(R (R Z4923 u23 23) u87 87),Z883,Z883⟩,⟨Z1608,Z5976,Z1608,Z1608⟩,⟨(R u45 Z2310 45),(R Z7184 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z251,Z3372,Z251,Z251⟩,⟨Z1035,(R (R Z5274 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1853,Z6364,Z1853,Z1853⟩,⟨Z2522,(R Z7330 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z394,Z3617,Z394,Z394⟩,⟨(R Z1225 u23 23),(R (R Z5525 u23 23) u87 87),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z1996,Z6781,Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z7439,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z605,Z3874,Z605,Z605⟩,⟨Z1411,(R (R Z5735 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2101,Z6955,Z2101,Z2101⟩,⟨Z2852,Z7633,Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z139,(R u128 (R u94 Z3197 94) 128),Z139,Z139⟩,⟨Z971,(R (R Z4977 u23 23) u87 87),Z971,Z971⟩,⟨(R u94 Z1652 94),Z6174,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 Z2327 109),Z7223,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3451,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R Z5324 u60 60) u124 124),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1883,Z6494,Z1883,Z1883⟩,⟨(R u113 Z2554 113),(R Z7355 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3682,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1252 u87 87),(R (R Z5545 u23 23) u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2044,Z6833,Z2044,Z2044⟩,⟨Z2762,Z7484,Z2762,Z2762⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4746,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1460 u90 90),Z5764,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2202,Z6986,Z2202,Z2202⟩,⟨(R u128 Z2877 128),Z7678,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u26 Z2953 26),Z7748,(R u65 Z19 65)⟩,⟨Z750,(R (R Z4816 u23 23) u87 87),Z750,Z750⟩,⟨Z1518,(R (R Z5814 u60 60) u124 124),Z1518,Z1518⟩,⟨(R u107 Z2233 107),Z7034,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z181,(R u128 Z3298 128),Z181,Z181⟩,⟨Z1001,(R (R Z5054 u60 60) u124 124),Z1001,Z1001⟩,⟨(R Z1755 u33 33),(R Z6262 u16 16),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7293 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z356,Z3505,Z356,Z356⟩,⟨Z1127,(R (R Z5387 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1956,Z6714,Z1956,Z1956⟩,⟨Z2647,(R Z7392 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u43 Z519 43),Z3763,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1317 26),(R (R Z5576 u23 23) u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2065,Z6907,Z2065,Z2065⟩,⟨Z2787,Z7547,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u107 Z3041 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z812,Z4871,Z812,Z812⟩,⟨Z1579,(R (R Z5857 u60 60) u124 124),Z1579,Z1579⟩,⟨(R u107 Z2270 107),Z7160,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3320,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,(R (R Z5231 u23 23) u87 87),Z1023,Z1023⟩,⟨(R u43 Z1789 43),Z6312,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2483,(R Z7312 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z382,Z3574,Z382,Z382⟩,⟨Z1212,(R (R Z5478 u60 60) u124 124),Z1212,Z1212⟩,⟨Z1984,(R Z6764 u16 16),Z1984,Z1984⟩,⟨Z2677,Z7424,Z2677,Z2677⟩⟩,⟨⟨(R Z587 u16 16),Z3817,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1393,(R (R Z5690 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2086,Z6933,Z2086,Z2086⟩,⟨(R Z2835 u87 87),Z7590,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u109 Z3150 109),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z925,Z4944,Z925,Z925⟩,⟨Z1617,Z6006,Z1617,Z1617⟩,⟨(R u109 Z2314 109),Z7190,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z263,Z3384,Z263,Z263⟩,⟨Z1039,(R (R Z5289 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1862,Z6410,Z1862,Z1862⟩,⟨(R u49 Z2526 49),(R Z7336 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z398,Z3632,Z398,Z398⟩,⟨Z1239,(R (R Z5531 u23 23) u87 87),Z1239,Z1239⟩,⟨Z2020,Z6788,Z2020,Z2020⟩,⟨(R u113 Z2725 113),Z7445,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z609,Z3878,Z609,Z609⟩,⟨(R u26 Z1415 26),(R (R Z5747 u60 60) u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6961,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),Z7640,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨Z159,(R u94 Z3203 94),Z159,Z159⟩,⟨(R (R Z984 u81 81) u87 87),Z5012,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1656,Z6206,Z1656,Z1656⟩,⟨(R u45 Z2332 45),Z7232,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z323 u23 23),Z3456,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z5335 u23 23) u87 87),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1887,Z6516,Z1887,Z1887⟩,⟨(R u113 Z2558 113),(R Z7359 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,Z3691,Z459,Z459⟩,⟨(R u26 Z1258 26),(R (R Z5550 u23 23) u87 87),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2049,Z6844,Z2049,Z2049⟩,⟨Z2770,Z7491,Z2770,Z2770⟩⟩,⟨⟨(R u109 Z659 109),Z4772,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1466,Z5770,Z1466,Z1466⟩,⟨Z2206,Z6990,Z2206,Z2206⟩,⟨(R u128 Z2881 128),Z7689,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2978,Z7755,(R u65 Z25 65)⟩,⟨Z758,(R (R Z4822 u23 23) u87 87),Z758,Z758⟩,⟨(R u94 Z1560 94),(R (R Z5825 u60 60) u124 124),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u107 Z2238 107),(R Z7056 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z186,(R u128 Z3305 128),Z186,Z186⟩,⟨Z1005,Z5198,Z1005,Z1005⟩,⟨Z1770,(R Z6280 u16 16),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7297 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z363,Z3521,Z363,Z363⟩,⟨Z1131,(R (R Z5405 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1965,Z6725,Z1965,Z1965⟩,⟨(R Z2652 u60 60),Z7401,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),Z3769,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1327 26),(R (R (R (R Z5584 u23 23) u60 60) u87 87) u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2069,Z6915,Z2069,Z2069⟩,⟨Z2804,Z7564,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3047 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z822,Z4881,Z822,Z822⟩,⟨Z1588,(R (R Z5867 u60 60) u124 124),Z1588,Z1588⟩,⟨(R u107 Z2277 107),(R Z7174 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3327,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1027,Z5247,Z1027,Z1027⟩,⟨(R u107 Z1819 107),Z6330,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7320 u16 16),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z386,Z3591,Z386,Z386⟩,⟨Z1216,(R (R Z5491 u60 60) u124 124),Z1216,Z1216⟩,⟨Z1988,(R Z6769 u16 16),Z1988,Z1988⟩,⟨Z2681,Z7429,Z2681,Z2681⟩⟩,⟨⟨Z592,Z3827,Z592,Z592⟩,⟨Z1398,(R (R Z5705 u60 60) u124 124),Z1398,Z1398⟩,⟨Z2090,Z6939,Z2090,Z2090⟩,⟨(R Z2839 u87 87),Z7595,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3180 u30 30) u64 64),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z933 u81 81) u90 90),Z4957,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R Z1622 u87 87),Z6034,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2319 109),Z7195,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z277,Z3393,Z277,Z277⟩,⟨(R (R Z1063 u17 17) u23 23),(R (R Z5304 u60 60) u124 124),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨Z1867,Z6434,Z1867,Z1867⟩,⟨(R u49 Z2530 49),(R Z7340 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z402,Z3641,Z402,Z402⟩,⟨Z1244,(R (R Z5537 u23 23) u87 87),Z1244,Z1244⟩,⟨Z2026,Z6800,Z2026,Z2026⟩,⟨Z2748,Z7450,Z2748,Z2748⟩⟩,⟨⟨Z613,Z3882,Z613,Z613⟩,⟨(R u26 Z1425 26),Z5753,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2177,Z6969,Z2177,Z2177⟩,⟨Z2869,Z7647,Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z163,(R Z3234 u64 64),Z163,Z163⟩,⟨Z989,(R (R Z5026 u60 60) u124 124),Z989,Z989⟩,⟨(R u94 Z1662 94),Z6226,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7240,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z333,Z3464,Z333,Z333⟩,⟨Z1099,(R (R Z5360 u60 60) u124 124),Z1099,Z1099⟩,⟨(R u45 Z1892 45),Z6552,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2579 49),(R Z7374 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u26 Z475 26),Z3712,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1293,(R (R (R (R Z5556 u23 23) u60 60) u87 87) u124 124),Z1293,Z1293⟩,⟨Z2053,Z6869,Z2053,Z2053⟩,⟨Z2774,Z7502,Z2774,Z2774⟩⟩,⟨⟨(R Z665 u78 78),Z4789,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1493 94),Z5778,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2217 43),Z6997,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2885,Z7706,Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z2996 u90 90) u124 124),Z7760,(R u1 Z36 1)⟩,⟨Z773,Z4859,Z773,Z773⟩,⟨(R u94 (R Z1569 u78 78) 94),(R (R Z5835 u60 60) u124 124),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨Z2242,(R Z7066 u16 16),Z2242,Z2242⟩⟩,⟨⟨Z190,(R u128 (R Z3312 u124 124) 128),Z190,Z190⟩,⟨Z1009,Z5214,Z1009,Z1009⟩,⟨Z1775,Z6296,Z1775,Z1775⟩,⟨(R Z2456 u64 64),(R Z7302 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z372,Z3546,Z372,Z372⟩,⟨(R u94 Z1136 94),(R (R Z5416 u60 60) u124 124),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1972,Z6742,Z1972,Z1972⟩,⟨Z2661,Z7411,Z2661,Z2661⟩⟩,⟨⟨(R u107 Z554 107),Z3794,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1365,Z5662,Z1365,Z1365⟩,⟨Z2077,(R Z6920 u16 16),Z2077,Z2077⟩,⟨Z2815,Z7571,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 Z3121 45),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z826 u78 78),(R (R Z4898 u60 60) u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1601,Z5962,Z1601,Z1601⟩,⟨(R u45 Z2300 45),(R Z7178 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3352,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1031,Z5258,Z1031,Z1031⟩,⟨(R Z1833 u97 97),Z6342,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2511 113),(R Z7325 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z390,Z3613,Z390,Z390⟩,⟨Z1221,(R (R Z5507 u60 60) u124 124),Z1221,Z1221⟩,⟨Z1992,(R Z6774 u16 16),Z1992,Z1992⟩,⟨(R u49 Z2694 49),Z7434,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z597,Z3861,Z597,Z597⟩,⟨Z1407,Z5716,Z1407,Z1407⟩,⟨Z2094,Z6946,Z2094,Z2094⟩,⟨Z2844,Z7621,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 (R u94 Z3188 94) 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z958 u17 17) u23 23),(R (R Z4969 u23 23) u87 87),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6118,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2323 109),Z7205,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3432,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1068 u17 17) u23 23),(R (R Z5310 u60 60) u124 124),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z1876,Z6464,Z1876,Z1876⟩,⟨(R u113 Z2550 113),(R Z7347 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z3672,Z406,Z406⟩,⟨(R Z1248 u87 87),(R (R Z5541 u23 23) u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2035,Z6814,Z2035,Z2035⟩,⟨Z2755,Z7466,Z2755,Z2755⟩⟩,⟨⟨Z617,Z4741,Z617,Z617⟩,⟨Z1444,Z5757,Z1444,Z1444⟩,⟨Z2197,Z6977,Z2197,Z2197⟩,⟨Z2873,Z7668,Z2873,Z2873⟩⟩⟩,⟨⟨⟨Z167,(R u128 Z3241 128),Z167,Z167⟩,⟨Z993,(R (R Z5033 u60 60) u124 124),Z993,Z993⟩,⟨(R u128 (R u94 Z1666 94) 128),(R Z6236 u16 16),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R u109 Z2356 109),Z7249,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3489,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1107,Z5373,Z1107,Z1107⟩,⟨(R u109 Z1925 109),Z6564,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2603 113),(R Z7379 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3733,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5562 u23 23) u87 87),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2057,Z6876,Z2057,Z2057⟩,⟨Z2779,Z7512,Z2779,Z2779⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4794,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R u94 Z1497 94),Z5790,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2224 43),Z7017,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),Z7718,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2937 113),Z7728,(R u1 Z8 1)⟩,⟨(R Z747 u16 16),Z4805,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1505,(R (R Z5804 u60 60) u124 124),Z1505,Z1505⟩,⟨(R u107 Z2229 107),Z7028,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z176,(R u128 Z3292 128),Z176,Z176⟩,⟨Z998,(R (R Z5048 u60 60) u124 124),Z998,Z998⟩,⟨Z1731,(R Z6250 u16 16),Z1731,Z1731⟩,⟨(R u109 Z2363 109),Z7270,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z352 u87 87),Z3500,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1124,(R (R Z5379 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1943,Z6682,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z7388 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z3760,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1311 26),(R (R Z5572 u23 23) u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2062,Z6904,Z2062,Z2062⟩,⟨Z2784,Z7526,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u43 Z3016 43),Z7835,(R u1 Z41 1)⟩,⟨Z809,Z4867,Z809,Z809⟩,⟨Z1575,(R (R Z5850 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u43 Z2249 43),Z7125,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3317,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1020,(R (R Z5226 u23 23) u87 87),Z1020,Z1020⟩,⟨(R Z1781 u97 97),Z6306,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u128 Z2477 128),(R Z7308 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z379 u16 16),Z3559,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u94 Z1141 94),(R (R Z5461 u60 60) u124 124),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1981,Z6754,Z1981,Z1981⟩,⟨Z2673,Z7419,Z2673,Z2673⟩⟩,⟨⟨Z565,Z3811,Z565,Z565⟩,⟨Z1389,(R (R Z5677 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2082,(R Z6927 u16 16),Z2082,Z2082⟩,⟨Z2827,Z7583,Z2827,Z2827⟩⟩⟩,⟨⟨⟨Z88,(R u109 Z3143 109),Z88,Z88⟩,⟨(R Z906 u17 17),(R (R Z4934 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1610,Z5978,Z1610,Z1610⟩,⟨(R u45 Z2311 45),(R Z7185 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u14 Z258 14),Z3375,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1036,Z5276,Z1036,Z1036⟩,⟨Z1856,Z6384,Z1856,Z1856⟩,⟨(R u49 Z2523 49),(R Z7332 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z395,Z3618,Z395,Z395⟩,⟨(R Z1226 u23 23),(R (R Z5527 u23 23) u87 87),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2006,Z6782,Z2006,Z2006⟩,⟨(R u113 Z2718 113),Z7440,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z606,Z3875,Z606,Z606⟩,⟨Z1412,Z5736,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6957,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,Z7637,Z2853,Z2853⟩⟩⟩,⟨⟨⟨Z141,(R u128 (R u94 Z3199 94) 128),Z141,Z141⟩,⟨Z972,(R (R Z4978 u23 23) u87 87),Z972,Z972⟩,⟨(R u94 Z1653 94),Z6182,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 Z2328 109),Z7225,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3452,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R Z5328 u23 23) u87 87),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1884,Z6496,Z1884,Z1884⟩,⟨(R u113 Z2555 113),(R Z7356 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3684,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1253,(R (R Z5546 u23 23) u87 87),Z1253,Z1253⟩,⟨Z2046,Z6837,Z2046,Z2046⟩,⟨Z2763,Z7486,Z2763,Z2763⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4747,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5765 u60 60) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2203,Z6987,Z2203,Z2203⟩,⟨Z2878,Z7680,Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u26 Z2964 26),Z7749,(R u65 Z20 65)⟩,⟨Z752,(R (R Z4817 u23 23) u87 87),Z752,Z752⟩,⟨(R u94 Z1547 94),(R (R Z5815 u60 60) u124 124),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u107 Z2234 107),(R Z7053 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z183,(R u128 Z3299 128),Z183,Z183⟩,⟨Z1002,(R (R Z5055 u60 60) u124 124),Z1002,Z1002⟩,⟨(R Z1756 u33 33),(R Z6264 u16 16),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7294 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z357,Z3506,Z357,Z357⟩,⟨Z1128,Z5391,Z1128,Z1128⟩,⟨Z1959,(R Z6715 u16 16),Z1959,Z1959⟩,⟨(R Z2649 u60 60),(R Z7393 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u43 Z522 43),Z3764,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1321 26),(R (R Z5577 u23 23) u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2066,Z6910,Z2066,Z2066⟩,⟨Z2789,Z7552,Z2789,Z2789⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u107 Z3042 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z813,(R (R Z4873 u60 60) u124 124),Z813,Z813⟩,⟨Z1582,(R (R Z5861 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u107 Z2272 107),Z7161,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3322,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1024,(R (R (R (R Z5232 u23 23) u60 60) u87 87) u124 124),Z1024,Z1024⟩,⟨(R u43 Z1793 43),Z6320,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2490 49),(R Z7313 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z383,Z3581,Z383,Z383⟩,⟨Z1213,Z5482,Z1213,Z1213⟩,⟨Z1985,(R Z6765 u16 16),Z1985,Z1985⟩,⟨(R Z2678 u124 124),Z7426,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z3818,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1394,Z5691,Z1394,Z1394⟩,⟨Z2087,Z6934,Z2087,Z2087⟩,⟨(R Z2836 u87 87),Z7591,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u109 Z3151 109),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z930 u81 81) u90 90),Z4946,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1619 u87 87),Z6008,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2315 109),Z7191,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3388,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1040,Z5290,Z1040,Z1040⟩,⟨Z1863,Z6422,Z1863,Z1863⟩,⟨(R u49 Z2527 49),(R Z7337 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z399,Z3633,Z399,Z399⟩,⟨Z1240,(R (R Z5532 u23 23) u87 87),Z1240,Z1240⟩,⟨Z2021,Z6791,Z2021,Z2021⟩,⟨(R u113 Z2726 113),Z7447,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z610,Z3879,Z610,Z610⟩,⟨(R u26 Z1416 26),Z5748,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2155,Z6964,Z2155,Z2155⟩,⟨(R Z2864 u64 64),Z7641,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨Z160,(R u94 Z3204 94),Z160,Z160⟩,⟨(R (R Z985 u81 81) u87 87),Z5015,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1659,Z6210,Z1659,Z1659⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7234,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z328,Z3458,Z328,Z328⟩,⟨Z1095,(R (R (R (R Z5337 u23 23) u60 60) u87 87) u124 124),Z1095,Z1095⟩,⟨Z1888,Z6526,Z1888,Z1888⟩,⟨Z2574,(R Z7360 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u26 Z469 26),Z3707,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1261 26),(R (R Z5551 u23 23) u87 87),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2050,Z6846,Z2050,Z2050⟩,⟨Z2771,Z7497,Z2771,Z2771⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4781 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,(R (R Z5771 u60 60) u124 124),Z1477,Z1477⟩,⟨(R u43 Z2212 43),Z6994,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2882,Z7692,Z2882,Z2882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2989,Z7756,(R u65 Z28 65)⟩,⟨Z762,(R (R (R (R Z4823 u23 23) u60 60) u87 87) u124 124),Z762,Z762⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),Z5828,(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,⟨(R u107 Z2239 107),(R Z7058 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z187,(R u128 Z3306 128),Z187,Z187⟩,⟨Z1006,Z5201,Z1006,Z1006⟩,⟨Z1771,(R Z6282 u16 16),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7299 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z365,Z3524,Z365,Z365⟩,⟨(R u94 Z1132 94),(R (R Z5409 u60 60) u124 124),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1967,Z6727,Z1967,Z1967⟩,⟨(R Z2653 u60 60),Z7405,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u107 Z547 107),Z3773,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1360,(R (R (R (R Z5585 u23 23) u60 60) u87 87) u124 124),Z1360,Z1360⟩,⟨Z2070,(R Z6917 u16 16),Z2070,Z2070⟩,⟨Z2808,Z7567,Z2808,Z2808⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3105,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z823,Z4882,Z823,Z823⟩,⟨Z1591,(R (R Z5869 u60 60) u124 124),Z1591,Z1591⟩,⟨(R Z2294 u124 124),(R Z7175 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3328,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1028,Z5248,Z1028,Z1028⟩,⟨(R u107 Z1827 107),Z6332,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),(R Z7321 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z387,Z3595,Z387,Z387⟩,⟨Z1217,Z5499,Z1217,Z1217⟩,⟨Z1989,(R Z6771 u16 16),Z1989,Z1989⟩,⟨(R u49 Z2682 49),Z7430,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z593,Z3829,Z593,Z593⟩,⟨Z1399,(R (R Z5706 u60 60) u124 124),Z1399,Z1399⟩,⟨Z2091,Z6940,Z2091,Z2091⟩,⟨Z2840,Z7608,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3181 u30 30) u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z934 u81 81) u90 90),(R (R Z4963 u60 60) u124 124),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R Z1623 u87 87),Z6042,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2320 109),Z7196,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z285,Z3395,Z285,Z285⟩,⟨(R (R Z1064 u17 17) u23 23),Z5305,(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨Z1869,Z6438,Z1869,Z1869⟩,⟨(R u49 Z2531 49),(R Z7341 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z403,Z3653,Z403,Z403⟩,⟨Z1245,(R (R Z5538 u23 23) u87 87),Z1245,Z1245⟩,⟨Z2028,Z6801,Z2028,Z2028⟩,⟨Z2749,Z7451,Z2749,Z2749⟩⟩,⟨⟨Z614,Z3884,Z614,Z614⟩,⟨(R u26 Z1427 26),Z5754,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2178,Z6971,Z2178,Z2178⟩,⟨Z2870,Z7648,Z2870,Z2870⟩⟩⟩,⟨⟨⟨Z164,(R Z3235 u64 64),Z164,Z164⟩,⟨Z990,Z5030,Z990,Z990⟩,⟨(R u94 Z1663 94),(R Z6233 u16 16),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u45 Z2337 45),Z7242,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z335,Z3465,Z335,Z335⟩,⟨Z1101,Z5363,Z1101,Z1101⟩,⟨(R u45 Z1904 45),Z6554,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2587 49),(R Z7375 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),Z3713,(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨Z1296,(R (R Z5558 u23 23) u87 87),Z1296,Z1296⟩,⟨Z2054,Z6870,Z2054,Z2054⟩,⟨Z2775,Z7506,Z2775,Z2775⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4791,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R u94 Z1494 94),Z5779,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2221 43),Z6998,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z2886 128),Z7710,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z2997 u90 90),Z7761,(R u1 Z37 1)⟩,⟨Z774,Z4860,Z774,Z774⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),(R (R Z5836 u60 60) u124 124),(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u43 Z2243 43),Z7071,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z191,(R u128 (R Z3313 u124 124) 128),Z191,Z191⟩,⟨Z1016,(R (R Z5219 u60 60) u124 124),Z1016,Z1016⟩,⟨Z1776,Z6298,Z1776,Z1776⟩,⟨(R Z2457 u16 16),(R Z7303 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z374 u16 16),Z3547,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1137,(R (R Z5421 u23 23) u87 87),Z1137,Z1137⟩,⟨Z1973,(R Z6748 u16 16),Z1973,Z1973⟩,⟨Z2664,Z7412,Z2664,Z2664⟩⟩,⟨⟨(R u107 Z556 107),Z3795,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1371,Z5666,Z1371,Z1371⟩,⟨Z2078,(R Z6921 u16 16),Z2078,Z2078⟩,⟨Z2816,Z7573,Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z3134 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z827 u78 78),Z4899,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1602,(R Z5968 u16 16),Z1602,Z1602⟩,⟨(R u45 Z2301 45),(R Z7181 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z244,Z3353,Z244,Z244⟩,⟨Z1032,(R (R Z5265 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1837,Z6344,Z1837,Z1837⟩,⟨(R u113 Z2512 113),(R Z7326 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z391,Z3614,Z391,Z391⟩,⟨(R Z1222 u23 23),(R (R Z5521 u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z1993,(R Z6775 u16 16),Z1993,Z1993⟩,⟨(R u113 Z2708 113),Z7436,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z602,Z3866,Z602,Z602⟩,⟨Z1408,(R (R Z5722 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2095,Z6948,Z2095,Z2095⟩,⟨Z2846,Z7623,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u94 Z3191 94),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z959 u17 17) u23 23),(R (R Z4974 u23 23) u87 87),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6140,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2324 109),Z7215,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3433,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1076,(R (R Z5311 u60 60) u124 124),Z1076,Z1076⟩,⟨Z1877,Z6466,Z1877,Z1877⟩,⟨(R u113 Z2551 113),(R Z7348 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3675,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1249 u87 87),(R (R Z5542 u23 23) u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2038,Z6819,Z2038,Z2038⟩,⟨Z2756,Z7474,Z2756,Z2756⟩⟩,⟨⟨Z618,Z4742,Z618,Z618⟩,⟨Z1445,(R (R Z5758 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2199,Z6978,Z2199,Z2199⟩,⟨(R u128 Z2874 128),Z7669,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩,⟨⟨⟨Z172,(R u128 Z3242 128),Z172,Z172⟩,⟨Z994,Z5034,Z994,Z994⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z6240 u16 16),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u109 Z2357 109),Z7251,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z348,Z3491,Z348,Z348⟩,⟨Z1108,Z5374,Z1108,Z1108⟩,⟨(R u109 Z1930 109),Z6612,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2604 113),(R Z7381 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3735,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R (R (R Z5563 u23 23) u60 60) u87 87) u124 124),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2058,(R Z6885 u16 16),Z2058,Z2058⟩,⟨Z2780,Z7517,Z2780,Z2780⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z4795,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R u94 Z1498 94),Z5791,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2225 43),Z7018,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),Z7720,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2942,Z7730,(R u1 Z9 1)⟩,⟨(R Z748 u16 16),Z4809,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1509,Z5807,Z1509,Z1509⟩,⟨(R u107 Z2230 107),Z7029,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z178,(R u128 Z3293 128),Z178,Z178⟩,⟨Z999,(R (R Z5051 u60 60) u124 124),Z999,Z999⟩,⟨Z1742,(R Z6252 u16 16),Z1742,Z1742⟩,⟨(R Z2381 u78 78),Z7281,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z353,Z3501,Z353,Z353⟩,⟨Z1125,Z5381,Z1125,Z1125⟩,⟨Z1953,Z6684,Z1953,Z1953⟩,⟨(R u113 Z2617 113),(R Z7389 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,Z3761,Z512,Z512⟩,⟨(R u26 Z1315 26),(R (R Z5573 u23 23) u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2063,Z6905,Z2063,Z2063⟩,⟨Z2785,Z7527,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u43 Z3018 43),Z7840,(R u1 Z42 1)⟩,⟨Z810,Z4868,Z810,Z810⟩,⟨Z1576,(R (R Z5851 u60 60) u124 124),Z1576,Z1576⟩,⟨(R u43 Z2251 43),Z7126,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3318,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1021,(R (R Z5228 u23 23) u87 87),Z1021,Z1021⟩,⟨(R Z1782 u97 97),Z6308,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u128 Z2480 128),(R Z7309 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z380,Z3561,Z380,Z380⟩,⟨Z1144,Z5473,Z1144,Z1144⟩,⟨Z1982,Z6758,Z1982,Z1982⟩,⟨(R Z2675 u124 124),Z7421,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z579,Z3813,Z579,Z579⟩,⟨Z1390,(R (R Z5684 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2084,(R Z6928 u16 16),Z2084,Z2084⟩,⟨Z2830,Z7584,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 Z3145 109),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z921,Z4935,Z921,Z921⟩,⟨Z1611,Z5984,Z1611,Z1611⟩,⟨(R u45 Z2312 45),(R Z7186 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u14 Z261 14),Z3378,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1037,(R (R Z5282 u60 60) u124 124),Z1037,Z1037⟩,⟨Z1858,Z6402,Z1858,Z1858⟩,⟨(R u49 Z2524 49),(R Z7333 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z396,Z3619,Z396,Z396⟩,⟨Z1227,(R (R Z5528 u23 23) u87 87),Z1227,Z1227⟩,⟨Z2017,Z6783,Z2017,Z2017⟩,⟨(R u113 Z2719 113),Z7441,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z607,Z3876,Z607,Z607⟩,⟨Z1413,(R (R Z5740 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6959,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,Z7638,Z2856,Z2856⟩⟩⟩,⟨⟨⟨Z146,(R u128 (R u94 Z3200 94) 128),Z146,Z146⟩,⟨Z982,(R (R Z4999 u60 60) u124 124),Z982,Z982⟩,⟨(R u94 Z1654 94),Z6186,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u45 Z2330 45),Z7227,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3454,Z300,Z300⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5329 u23 23) u87 87),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1885,Z6506,Z1885,Z1885⟩,⟨(R u113 Z2556 113),(R Z7357 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3688,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1254,(R (R Z5547 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2047,Z6842,Z2047,Z2047⟩,⟨Z2764,Z7489,Z2764,Z2764⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4748 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5767,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2204,Z6988,Z2204,Z2204⟩,⟨Z2879,Z7683,Z2879,Z2879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u26 Z2965 26),Z7750,(R u65 Z21 65)⟩,⟨Z753,(R (R Z4820 u23 23) u87 87),Z753,Z753⟩,⟨(R u94 Z1549 94),(R (R Z5820 u60 60) u124 124),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u107 Z2236 107),(R Z7054 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z184,(R u128 Z3300 128),Z184,Z184⟩,⟨Z1003,(R (R Z5194 u23 23) u87 87),Z1003,Z1003⟩,⟨Z1768,(R Z6266 u16 16),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7295 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z359,Z3517,Z359,Z359⟩,⟨(R u94 Z1129 94),(R (R Z5394 u60 60) u124 124),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1962,Z6718,Z1962,Z1962⟩,⟨(R Z2650 u60 60),Z7399,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u43 Z531 43),Z3765,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1322 26),(R (R (R (R Z5578 u23 23) u60 60) u87 87) u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2067,Z6911,Z2067,Z2067⟩,⟨Z2795,Z7554,Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u107 Z3044 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z820,Z4874,Z820,Z820⟩,⟨Z1584,Z5864,Z1584,Z1584⟩,⟨(R u107 Z2273 107),Z7170,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3324,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1025,(R (R Z5233 u23 23) u87 87),Z1025,Z1025⟩,⟨(R u107 Z1815 107),Z6322,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2491 49),(R Z7316 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z384,Z3583,Z384,Z384⟩,⟨Z1214,Z5483,Z1214,Z1214⟩,⟨Z1986,(R Z6766 u16 16),Z1986,Z1986⟩,⟨(R Z2679 u124 124),Z7427,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z590 u16 16),Z3820,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1395,(R (R Z5695 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2088,Z6935,Z2088,Z2088⟩,⟨(R Z2837 u87 87),Z7592,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3158,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z931 u81 81) u90 90),(R (R Z4949 u60 60) u124 124),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1620 u87 87),Z6010,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2316 109),Z7192,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z270,Z3390,Z270,Z270⟩,⟨Z1041,(R (R Z5295 u60 60) u124 124),Z1041,Z1041⟩,⟨Z1864,Z6426,Z1864,Z1864⟩,⟨(R u49 Z2528 49),(R Z7338 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z400,Z3635,Z400,Z400⟩,⟨Z1241,(R (R Z5534 u23 23) u87 87),Z1241,Z1241⟩,⟨Z2022,Z6794,Z2022,Z2022⟩,⟨Z2731,Z7448,Z2731,Z2731⟩⟩,⟨⟨Z611,Z3880,Z611,Z611⟩,⟨Z1419,(R (R Z5750 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2170,Z6966,Z2170,Z2170⟩,⟨Z2867,Z7644,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨(R Z986 u81 81),(R (R Z5018 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u128 Z1660 128),Z6214,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 Z2334 45),Z7236,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z330,Z3460,Z330,Z330⟩,⟨Z1096,(R (R Z5338 u23 23) u87 87),Z1096,Z1096⟩,⟨Z1889,Z6528,Z1889,Z1889⟩,⟨Z2575,(R Z7371 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u26 (R u14 Z471 14) 26),Z3708,(R u26 (R u14 Z471 14) 26),(R u26 (R u14 Z471 14) 26)⟩,⟨(R Z1280 u17 17),(R (R Z5552 u23 23) u87 87),(R Z1280 u17 17),(R Z1280 u17 17)⟩,⟨Z2051,Z6857,Z2051,Z2051⟩,⟨Z2772,Z7499,Z2772,Z2772⟩⟩,⟨⟨(R u109 Z663 109),Z4782,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1489 u30 30),Z5775,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2213 43),Z6995,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 Z2883 128),Z7693,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z2994 u90 90) u124 124),Z7757,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z764,(R (R Z4846 u60 60) u124 124),Z764,Z764⟩,⟨(R u94 (R Z1567 u90 90) 94),Z5830,(R u94 (R Z1567 u90 90) 94),(R u94 (R Z1567 u90 90) 94)⟩,⟨(R u107 Z2240 107),(R Z7061 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z188,(R u128 Z3310 128),Z188,Z188⟩,⟨Z1007,(R (R Z5205 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1772,(R Z6286 u16 16),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7300 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z366,Z3525,Z366,Z366⟩,⟨Z1133,(R (R Z5412 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1968,Z6729,Z1968,Z1968⟩,⟨(R Z2654 u60 60),Z7406,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u107 Z548 107),Z3774,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1361,Z5653,Z1361,Z1361⟩,⟨Z2072,(R Z6918 u16 16),Z2072,Z2072⟩,⟨(R Z2809 u23 23),Z7568,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 Z3108 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z824 u78 78),(R (R Z4886 u60 60) u124 124),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1593 u23 23),(R (R Z5870 u60 60) u124 124),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2298 45),(R Z7176 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3339,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1029,(R (R Z5255 u60 60) u124 124),Z1029,Z1029⟩,⟨(R u107 Z1828 107),Z6338,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2507 113),(R Z7322 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z388,Z3596,Z388,Z388⟩,⟨Z1218,(R (R Z5500 u60 60) u124 124),Z1218,Z1218⟩,⟨Z1990,(R Z6772 u16 16),Z1990,Z1990⟩,⟨(R u49 Z2687 49),Z7431,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z594,Z3830,Z594,Z594⟩,⟨Z1400,Z5711,Z1400,Z1400⟩,⟨Z2092,Z6942,Z2092,Z2092⟩,⟨Z2841,Z7613,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3182 u30 30) u64 64),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,(R (R Z4967 u23 23) u87 87),Z936,Z936⟩,⟨Z1625,Z6044,Z1625,Z1625⟩,⟨(R u109 Z2321 109),Z7198,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z286,Z3397,Z286,Z286⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z5307 u60 60) u124 124),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1873,Z6442,Z1873,Z1873⟩,⟨(R u49 Z2532 49),(R Z7343 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z404,Z3654,Z404,Z404⟩,⟨Z1246,(R (R (R (R Z5539 u23 23) u60 60) u87 87) u124 124),Z1246,Z1246⟩,⟨Z2032,Z6808,Z2032,Z2032⟩,⟨Z2750,Z7462,Z2750,Z2750⟩⟩,⟨⟨Z615,Z3885,Z615,Z615⟩,⟨Z1430,Z5755,Z1430,Z1430⟩,⟨Z2180,Z6972,Z2180,Z2180⟩,⟨(R u128 Z2871 128),Z7650,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨Z165,(R Z3236 u64 64),Z165,Z165⟩,⟨Z991,Z5031,Z991,Z991⟩,⟨(R u128 (R u94 Z1664 94) 128),(R Z6234 u16 16),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7244,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z341,Z3467,Z341,Z341⟩,⟨Z1102,(R (R Z5370 u60 60) u124 124),Z1102,Z1102⟩,⟨(R u109 Z1918 109),Z6556,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2588 49),(R Z7377 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z489,Z3716,Z489,Z489⟩,⟨Z1299,(R (R Z5559 u23 23) u87 87),Z1299,Z1299⟩,⟨Z2055,Z6871,Z2055,Z2055⟩,⟨Z2776,Z7507,Z2776,Z2776⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4792,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u94 Z1495 94),(R (R Z5780 u60 60) u124 124),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2222 43),Z6999,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2889,Z7713,Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z2998 u90 90) u124 124),Z7763,(R u1 Z38 1)⟩,⟨Z775,Z4863,Z775,Z775⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),(R (R Z5844 u60 60) u124 124),(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u43 Z2244 43),Z7089,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z192,(R u128 Z3314 128),Z192,Z192⟩,⟨Z1017,(R (R Z5223 u23 23) u87 87),Z1017,Z1017⟩,⟨(R Z1778 u97 97),Z6300,(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7304 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z3551,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u94 Z1138 94),(R (R (R (R Z5428 u23 23) u60 60) u87 87) u124 124),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1975,Z6749,Z1975,Z1975⟩,⟨Z2666,Z7413,Z2666,Z2666⟩⟩,⟨⟨(R u107 Z557 107),Z3799,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1383,Z5667,Z1383,Z1383⟩,⟨Z2079,(R Z6922 u16 16),Z2079,Z2079⟩,⟨Z2818,Z7574,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 Z3137 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z828,(R (R Z4901 u60 60) u124 124),Z828,Z828⟩,⟨Z1604,Z5970,Z1604,Z1604⟩,⟨(R u45 Z2308 45),(R Z7182 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z247,Z3357,Z247,Z247⟩,⟨Z1033,Z5267,Z1033,Z1033⟩,⟨Z1849,Z6350,Z1849,Z1849⟩,⟨(R u113 Z2515 113),(R Z7327 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z392,Z3615,Z392,Z392⟩,⟨(R Z1223 u23 23),(R (R Z5522 u23 23) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z1994,(R Z6777 u16 16),Z1994,Z1994⟩,⟨(R u113 Z2712 113),Z7437,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z603,Z3868,Z603,Z603⟩,⟨Z1409,(R (R Z5729 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2099,Z6949,Z2099,Z2099⟩,⟨Z2847,Z7625,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u94 Z3193 94),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z960 u17 17),(R (R Z4975 u23 23) u87 87),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6170 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2325 109),Z7216,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z296,Z3434,Z296,Z296⟩,⟨Z1077,Z5312,Z1077,Z1077⟩,⟨Z1879,Z6476,Z1879,Z1879⟩,⟨(R u113 Z2552 113),(R Z7349 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3677,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1250 u87 87),(R (R Z5543 u23 23) u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2041,Z6823,Z2041,Z2041⟩,⟨Z2757,Z7476,Z2757,Z2757⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4743,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1447,Z5761,Z1447,Z1447⟩,⟨Z2200,Z6980,Z2200,Z2200⟩,⟨(R u128 Z2875 128),Z7673,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩,⟨⟨⟨Z173,(R u128 Z3244 128),Z173,Z173⟩,⟨Z995,(R (R Z5039 u60 60) u124 124),Z995,Z995⟩,⟨Z1668,(R Z6242 u16 16),Z1668,Z1668⟩,⟨(R u109 Z2358 109),Z7253,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3495,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1111,Z5375,Z1111,Z1111⟩,⟨(R u109 Z1931 109),Z6624,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2605 113),(R Z7383 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3756,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z5565 u23 23) u87 87),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2059,Z6890,Z2059,Z2059⟩,⟨Z2781,Z7519,Z2781,Z2781⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z4796 u60 60) u124 124),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u94 Z1499 94),Z5792,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u107 Z2226 107),Z7020,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z7721,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34988 ok34988)
