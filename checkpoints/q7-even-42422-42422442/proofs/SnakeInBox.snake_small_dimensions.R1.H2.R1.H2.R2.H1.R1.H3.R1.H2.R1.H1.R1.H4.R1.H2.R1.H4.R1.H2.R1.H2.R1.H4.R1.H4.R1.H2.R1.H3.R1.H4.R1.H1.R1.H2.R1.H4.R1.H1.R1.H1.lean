import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s30269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 7822203197156533583896) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 131956428636256) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 6789194530728616263694) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001325701) (lf 3244397) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906218149) (lf 1080947481506611224) (lf 15906218149) (lf 15906218149)) (node (lf 44535523156041) (lf 8855355999663247949896) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 9002803831672416895012) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 954870333990141982) (lf 10268876947) (lf 10268876947)) (node (lf 837769598262853778) (lf 1080950780041494558) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827015) (lf 950360688256548912) (lf 1827015) (lf 1827015)) (node (lf 8892402629997261095088) (lf 8560226092389193351210) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6510092313) (lf 131954482479168) (lf 6510092313) (lf 6510092313)) (node (lf 12550856863) (lf 837765192497971246) (lf 12550856863) (lf 12550856863)) (node (lf 12986944728738600517712) (lf 7231889363602151653384) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1720444884832141406) (lf 8560226102284798001212) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 128105521160329) (lf 139648178307096) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 1144014369366474806) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 7674728318260832927758) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476885643) (lf 3277173) (lf 11476885643) (lf 11476885643)) (node (lf 11879702699) (lf 774706005379743774) (lf 11879702699) (lf 11879702699)) (node (lf 6510223433) (lf 113258020143182) (lf 6510223433) (lf 6510223433)) (node (lf 132507192058031) (lf 1153035864822644772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282224791) (lf 954870335063883822) (lf 12282224791) (lf 12282224791)) (node (lf 16577405111) (lf 11275272232) (lf 16577405111) (lf 16577405111)) (node (lf 8120901657) (lf 950373883201585212) (lf 8120901657) (lf 8120901657)) (node (lf 13724936101522781798484) (lf 7231970450385677025328) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 95119098552453) (lf 112163273244748) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575921) (lf 954858786567913518) (lf 4362575921) (lf 4362575921)) (node (lf 1876163) (lf 6936804508817045258248) (lf 1876163) (lf 1876163)) (node (lf 17249059056) (lf 8707908145663846449220) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1220741) (lf 3375445) (lf 1220741) (lf 1220741)) (node (lf 129205167055019) (lf 918817891968090136) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124504285802504266) (lf 109959216431168) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15906726091) (lf 8560081965106489327636) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911367) (lf 3506557) (lf 96217938911367) (lf 96217938911367)) (node (lf 16040452263) (lf 10604216350) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898670280) (lf 1071972718918615048) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913489) (lf 7231970444888118886438) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 828746454143238280) (lf 15033172003) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524816023593) (lf 900812292772921384) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827019) (lf 1099005866588143720) (lf 1827019) (lf 1827019)) (node (lf 17114783927) (lf 8707908134668730171440) (lf 17114783927) (lf 17114783927))) (node (node (lf 100616656707719) (lf 13087244408) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377247941) (lf 12483231802) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 8560226073697495678984) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 1153055660864077932) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 918817895189413912) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028331806735) (lf 1008922871206674496) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630956) (lf 6494019616045590200356) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 663561) (lf 107212584779800) (lf 663561) (lf 663561)) (node (lf 91882494649641645491191848) (lf 86869740617758) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8117540287063797563540) (lf 950356289538883622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074417) (lf 8707655929791062081578) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269909) (lf 1080971125435793466) (lf 1269909) (lf 1269909)) (node (lf 12550824107) (lf 11543740460) (lf 12550824107) (lf 12550824107)) (node (lf 8389369933) (lf 6125057697579801018376) (lf 8389369933) (lf 8389369933)) (node (lf 8523833459) (lf 8707709980683172020280) (lf 8523833459) (lf 8523833459))) (node (node (lf 31338833174537) (lf 92369177608216) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 139651399532616) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 6936714440123032567822) (lf 15369543845) (lf 15369543845)) (lf 3326245)))) (node (node (node (node (lf 155659) (lf 3211577) (lf 155659) (lf 155659)) (node (lf 101716168335497) (lf 9371729699350954491928) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 16107110512) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129454227529) (lf 8560081961807954444302) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 900803497552822404) (lf 3211631) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189349415) (lf 1143997876692516888) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434569) (lf 109959485259848) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574767) (lf 8707691955289546227748) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235077) (lf 89620801880094) (lf 117108257235077) (lf 117108257235077)) (node (lf 8929061901273685835922) (lf 783718698434543656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1630359) (lf 1004410480854859824) (lf 1630359) (lf 1630359)) (node (lf 1990771) (lf 8781713122063677227050) (lf 1990771) (lf 1990771))) (node (node (lf 352291) (lf 139651063988288) (lf 352291) (lf 352291)) (node (lf 17114292383) (lf 954858784151830574) (lf 17114292383) (lf 17114292383)) (node (lf 1153045214564942040) (lf 6567833598545164107784) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358985975) (lf 8707908141265799938108) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123400) (lf 8264961083723387158552) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893214411) (lf 900822184887844922) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110461608) (lf 9002947934765865107470) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1417349) (lf 3408249) (lf 1417349) (lf 1417349)) (node (lf 97318524477583) (lf 783713204634501150) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573325) (lf 116556555026516) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773452495) (lf 1153051257985663012) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31337759301653) (lf 1008913530592428078) (lf 31337759301653) (lf 31337759301653)) (node (lf 12282388631) (lf 819747499211669544) (lf 12282388631) (lf 12282388631)) (node (lf 15101272265) (lf 1062952873400983612) (lf 15101272265) (lf 15101272265)) (node (lf 16443654356) (lf 8781496952580097933360) (lf 16443654356) (lf 16443654356))) (node (node (lf 8412490009117514285188) (lf 1008922877850550356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 1144009971320455214) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 7231970428395444469768) (lf 1892547) (lf 1892547)) (node (lf 17248944352) (lf 8707908152260916215888) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 1080947480969347096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980293) (lf 954875276826345536) (lf 13758980293) (lf 13758980293)) (node (lf 16040943787) (lf 1153018271562596372) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206178758790) (lf 3441023) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1450033) (lf 8855256897381701435422) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 950356288330924052) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 8781496947082539794470) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972878684850667656) (lf 1597560) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11511308765289750265880) (lf 8855364989270316662824) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2056403) (lf 140753327874156) (lf 2056403) (lf 2056403)) (node (lf 66528440295481) (lf 8781713125362212110384) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8486322024707362447522) (lf 6420178589958019465240) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670170696942895236) (lf 13825065024) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 1153035862943596552) (lf 7852564549) (lf 7852564549)) (lf 3178773))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 927825094175735832) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929432590) (lf 1080987063388209216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 8560054952304818077732) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1204243) (lf 954870333587488792) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 900806794946347038) (lf 132503030833321) (lf 132503030833321)) (node (lf 974937) (lf 1004399485335765034) (lf 974937) (lf 974937)) (node (lf 141303419347177) (lf 6936804527508742930474) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 120958896783508) (lf 109955995140131) (lf 120958896783508) (lf 120958896783508)) (node (lf 16845856939) (lf 9371783753541599313964) (lf 16845856939) (lf 16845856939)) (node (lf 14832804045) (lf 6936714436824497684488) (lf 14832804045) (lf 14832804045)) (node (lf 17114816699) (lf 8707908139066776682552) (lf 17114816699) (lf 17114816699))) (node (node (lf 26940786647049) (lf 7822176175558769311768) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 13691224140) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 8781388847497343172622) (lf 7986815079) (lf 7986815079)) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 109961363914776) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 17046683772) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 1153018271159943182) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2885804043) (lf 3375473) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060967) (lf 756691603112132638) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965263) (lf 954875279242330188) (lf 7583965263) (lf 7583965263)) (node (lf 69826438094895) (lf 8707709969688055742500) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691241495) (lf 92363272028195) (lf 3691241495) (lf 3691241495)) (node (lf 65424767508519) (lf 8264925063722461151272) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 1044957720908464176) (lf 6510288981) (lf 6510288981)) (node (lf 16846332147) (lf 6936777509209513541680) (lf 16846332147) (lf 16846332147))) (node (node (lf 1400995) (lf 1080973872671359048) (lf 1400995) (lf 1400995)) (node (lf 17114194079) (lf 95665833639982) (lf 17114194079) (lf 17114194079)) (node (lf 942181) (lf 7674638242969750470664) (lf 942181) (lf 942181)) (node (lf 17249067255) (lf 8781713131959281877052) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 7379535382582227583000) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893197963) (lf 1144016568389730362) (lf 13893197963) (lf 13893197963)) (node (lf 1080992018976014504) (lf 9003056021156922195982) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 10603724830) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353743) (lf 950356287525617672) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855513644349823500462) (lf 6936741474914936373286) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 31337759285257) (lf 1144021519413788718) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 927833887450071080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 140751649865788) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 8560172052492199690288) (lf 2023543) (lf 2023543))) (node (node (lf 30239724216359) (lf 1144030866671910996) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 116560447045686) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 8781496930589865377800) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 1153051260938453072) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350187) (lf 7822320290746845429784) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027432133) (lf 112158508154944) (lf 14027432133) (lf 14027432133)) (node (lf 1941613) (lf 1153024868632461332) (lf 1941613) (lf 1941613))) (node (node (lf 927837191354310790) (lf 878288798956634136) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 62126769446959) (lf 837756400431480862) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 1004399484933111844) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488242360368) (lf 1153035864956862502) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1302683) (lf 107214598045750) (lf 1302683) (lf 1302683)) (node (lf 101717040758936) (lf 9372026945722454507560) (lf 101717040758936) (lf 101717040758936)) (node (lf 2056347) (lf 6789041405042750504968) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164280) (lf 1153052358302613552) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1384489) (lf 7379409281792660979736) (lf 1384489) (lf 1384489)) (node (lf 6912860231) (lf 983104) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 9003074032256896827400) (lf 16443580645) (lf 16443580645)) (lf 3424537))) (node (node (node (lf 1677795333) (lf 3178857) (lf 1677795333) (lf 1677795333)) (node (lf 103915728511141) (lf 8855392002071987912728) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858267791) (lf 131949449314368) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057627309) (lf 1153014974101405732) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013723795) (lf 107212585238552) (lf 12013723795) (lf 12013723795)) (node (lf 131953275027628) (lf 7822347315643144585246) (lf 131953275027628) (lf 131953275027628)) (node (lf 1777875) (lf 1004406082405629994) (lf 1777875) (lf 1777875)) (node (lf 141303419347121) (lf 8560136020396645777450) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 253977) (lf 112161125400640) (lf 253977) (lf 253977)) (node (lf 1548349) (lf 116559910174766) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 8707601867903835865096) (lf 778319) (lf 778319)) (node (lf 68727732084845) (lf 9003074058645175894072) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 57727112224777) (lf 6715389545532692463640) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 13825409102) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986798631) (lf 8560036925811680657422) (lf 7986798631) (lf 7986798631)) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 123155503644696) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 927841584031465526) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751456828358694338600) (lf 8560136005003482988558) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 61026049810447) (lf 8855193846986918133790) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192781) (lf 1144026463994839116) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361574202983892762670) (lf 7674728330355460833316) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12282175639) (lf 95662008434734) (lf 12282175639) (lf 12282175639)) (node (lf 12416639155) (lf 109962437656616) (lf 12416639155) (lf 12416639155)) (node (lf 6510288969) (lf 1098994319367241776) (lf 6510288969) (lf 6510288969)) (node (lf 66528306159701) (lf 8707691961886615994416) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10773348923201055662114) (lf 1144024269602144328) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 139650460401822) (lf 8265069182209072152622) (lf 139650460401822) (lf 139650460401822)) (node (lf 106994141370981130044981282) (lf 1153018270757289992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114783983) (lf 1153055657642852412) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1122437) (lf 3440975) (lf 1122437) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 8855274908481676066840) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162629) (lf 927851479636181056) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 1153055654555844622) (lf 7449960491) (lf 7449960491))) (node (node (lf 43433863667727) (lf 3391869) (lf 43433863667727) (lf 43433863667727)) (node (lf 11745452175) (lf 116558836432926) (lf 11745452175) (lf 11745452175)) (node (lf 132506252353737) (lf 936823494854443016) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 8560081975002093977638) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462613) (lf 1597504) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524816023607) (lf 92367030321192) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 1044951125986181200) (lf 1810643) (lf 1810643)) (node (lf 8523800631) (lf 8560226095687728234544) (lf 8523800631) (lf 8523800631))) (node (node (lf 88859811120682653817520134) (lf 123158389555296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 12214829110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 8707745983091911983112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 1153051262549065832) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723179) (lf 9371846792941266337816) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906480325) (lf 1080977167783411776) (lf 15906480325) (lf 15906480325)) (node (lf 62129722466349) (lf 6789149506826970382372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 401423) (lf 10939990040) (lf 401423) (lf 401423)) (node (lf 7583703085) (lf 927828389891932190) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632852) (lf 1004417077119418404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 6936768498711723900970) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671579283) (lf 900827140340645946) (lf 10671579283) (lf 10671579283)) (node (lf 12685107379) (lf 116559775957036) (lf 12685107379) (lf 12685107379)) (node (lf 6510321741) (lf 8559928836122088685576) (lf 6510321741) (lf 6510321741)) (node (lf 13872496542763149099064) (lf 1153024870645727282) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57727112241189) (lf 8855148807692109463576) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 123158724870216) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 6493920524759159963662) (lf 15906676933) (lf 15906676933)) (lf 3195173))) (node (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812916909) (lf 8855446045267516456984) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297806) (lf 139646433427520) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855504637150434525356) (lf 7674638258362913259556) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981044251920580612) (lf 10940039198) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 63225878470707) (lf 954849990474891294) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777815) (lf 1062965521945559082) (lf 1777815) (lf 1777815)) (node (lf 132506789224625) (lf 1153024870108856362) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 794655) (lf 113262784528448) (lf 794655) (lf 794655)) (node (lf 68723839311917) (lf 11677958190) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 7674593206973476683784) (lf 1827023) (lf 1827023)) (node (lf 14020088513050675216444) (lf 8707746011679214305340) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57728185999369) (lf 6715398552731947221016) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614661) (lf 131955623329876) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 7674611224670521081870) (lf 15638257863) (lf 15638257863)) (lf 3522863))))) (node (node (node (node (node (lf 90117) (lf 3227955) (lf 90117) (lf 90117)) (node (lf 101716705222823) (lf 8264925054926368129048) (lf 101716705222823) (lf 101716705222823)) (node (lf 119311039013061) (lf 15033368672) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 6936768483318561112078) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370117) (lf 3309933) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906349229) (lf 1080947481775046680) (lf 15906349229) (lf 15906349229)) (node (lf 62127843434573) (lf 8855365006862502707272) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929871) (lf 1153018272636338212) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295408787) (lf 1008913529518686238) (lf 14295408787) (lf 14295408787)) (node (lf 1089973376620322978) (lf 86869741076510) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2023647) (lf 950362887279837232) (lf 2023647) (lf 2023647)) (node (lf 9445818464107209818288) (lf 8707800044979138199594) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 794689) (lf 13087211584) (lf 794689) (lf 794689)) (node (lf 17114292407) (lf 900815587818078254) (lf 17114292407) (lf 17114292407)) (node (lf 141302345441489) (lf 7674611221371986198536) (lf 141302345441489) (lf 141302345441489)) (node (lf 1720444884832075870) (lf 8707800054874742849596) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 6789194545579406164104) (lf 7379517368183718068248) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302231115) (lf 9371846809433940754486) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 8560226076996030562318) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624500363) (lf 3309941) (lf 13624500363) (lf 13624500363)) (node (lf 97318524510351) (lf 9371720695450234617886) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583965257) (lf 1144027563506466894) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 8707908128071660404772) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282159239) (lf 1008901980485435427) (lf 12282159239) (lf 12282159239)) (node (lf 101717107859607) (lf 11275305000) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 1004417078730031164) (lf 15101272277) (lf 15101272277)) (node (lf 13724936103172250566740) (lf 7674692308155511570480) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 125905692598437) (lf 112163273277516) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362543153) (lf 8855446057362144362542) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 7674674271766769500168) (lf 1876131) (lf 1876131)) (node (lf 17249059040) (lf 9003056050843736145988) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 1351813) (lf 3391829) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 927825091357048856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124504285802504260) (lf 109959484866624) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15906726059) (lf 8707655917696434176020) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403384938639) (lf 139648580960286) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080987069898653896) (lf 950352989393338382) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913457) (lf 7674692302657953431590) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972861642219094152) (lf 15033720928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524816023577) (lf 7600977385056530694184) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056415) (lf 1071986467847127148) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 8781695110963702595632) (lf 16577781943) (lf 16577781943))) (node (node (lf 127005875314855) (lf 139651063988344) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 12483264570) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 8707800026287440527368) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 1153055660998295662) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865974057410602) (lf 9371864807339775852568) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 100949364644900102929465414) (lf 116556286296128) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016382146554406048989228) (lf 6789167521225479897124) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5436219401) (lf 900827138058944536) (lf 5436219401) (lf 5436219401)) (node (lf 97318524526761) (lf 1144001175226941470) (lf 97318524526761) (lf 97318524526761)) (node (lf 9003002018649834406036) (lf 950373881725190182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 8781442906086034505770) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1548443) (lf 107214866939962) (lf 1548443) (lf 1548443)) (node (lf 12550824091) (lf 6863008545114027376684) (lf 12550824091) (lf 12550824091)) (node (lf 15101305045) (lf 6272631650169745866760) (lf 15101305045) (lf 15101305045)) (node (lf 8523833403) (lf 8781496956978144444472) (lf 8523833403) (lf 8523833403))) (node (node (lf 57728185999399) (lf 6715371531134182948888) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 116561923440716) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 7674584203072756809742) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 100065759117336) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 16107143280) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 8707655914397899292686) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900812293645844612) (lf 3244399) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941189349391) (lf 1143997876692549656) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465225) (lf 1144024264971583560) (lf 5436465225) (lf 5436465225)) (node (lf 62129856700463) (lf 7231970443788607258660) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295408773) (lf 107212987924510) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 7379481348182792060968) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 950373882396278832) (lf 2023575) (lf 2023575)) (node (lf 8255348851) (lf 9003074050948594499626) (lf 8255348851) (lf 8255348851))) (node (node (lf 417827) (lf 918844288233209928) (lf 417827) (lf 417827)) (node (lf 12282355871) (lf 1008901980485582894) (lf 12282355871) (lf 12282355871)) (node (lf 1153045214564942032) (lf 6789194527430081380360) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358985967) (lf 8781695117560772362300) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034107016) (lf 819738703118647320) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772262603) (lf 918836583665762362) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 1153035863346249742) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1679493) (lf 3424633) (lf 1679493) (lf 1679493)) (node (lf 131403519221927) (lf 9371729702649489375262) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178595533) (lf 1144030862041350228) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773255855) (lf 1153052357497307172) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3825410071) (lf 1080971124630487086) (lf 3825410071) (lf 3825410071)) (node (lf 16577388723) (lf 7379535391378320605224) (lf 16577388723) (lf 16577388723)) (node (lf 15101272217) (lf 1062972120223285308) (lf 15101272217) (lf 15101272217)) (node (lf 134706416615636) (lf 9002857881465015205936) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1026913085091496068) (lf 1080980471888609364) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 102266795671606) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 7674692286165279014920) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 8781695128555888640080) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 83570937298968) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906480331) (lf 1008918473160097856) (lf 15906480331) (lf 15906480331)) (node (lf 16846250155) (lf 7674692292762348781588) (lf 16846250155) (lf 16846250155))) (node (node (lf 927828394254614662) (lf 3473791) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416622125) (lf 819742001921966110) (lf 35737416622125) (lf 35737416622125)) (node (lf 1990867) (lf 950352990869733412) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 1153024869840420902) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 972878684850651272) (lf 1335420) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 9371873823335123632168) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728667) (lf 6051171642093026263048) (lf 1728667) (lf 1728667)) (node (lf 66528306077785) (lf 9003074054247129382960) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8486285992611741450374) (lf 86871619387416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 14227767360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 8707908112678497615880) (lf 7852564517) (lf 7852564517)) (lf 3195157))) (node (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 927825094444171288) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858300615) (lf 123153356161088) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057873069) (lf 8707628904894762926116) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409704) (lf 9371846796239801221150) (lf 97318457409704) (lf 97318457409704)) (node (lf 974919) (lf 950357389318963242) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 8707691958588081111082) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302559) (lf 109962102112320) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 7527172396562072010796) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810645) (lf 7231862342004387381256) (lf 1810645) (lf 1810645)) (node (lf 16846315707) (lf 8781695115361749106744) (lf 16846315707) (lf 16846315707))) (node (node (lf 57727649128485) (lf 8264898033328603856920) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745221) (lf 139651667968076) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 6494001589552452780046) (lf 7047274567) (lf 7047274567)) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 128104984289445) (lf 112160387203096) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906121) (lf 7527109351664846848054) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487820872) (lf 6936804512115580141582) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 2885902347) (lf 3408241) (lf 2885902347) (lf 2885902347)) (node (lf 61026184060943) (lf 7379454321087469649950) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395977) (lf 8855446073854818779212) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834702) (lf 8781496945983028166692) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268893331) (lf 92369916002344) (lf 10268893331) (lf 10268893331)) (node (lf 30239992635415) (lf 8855220874082240544808) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 1062965522348212272) (lf 5973385289) (lf 5973385289)) (node (lf 16443662515) (lf 9002812845468741419056) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 1080973874818842696) (lf 1466531) (lf 1466531)) (node (lf 102266796621982) (lf 1144009971319963694) (lf 102266796621982) (lf 102266796621982)) (node (lf 876647) (lf 8560081958509419560968) (lf 876647) (lf 876647)) (node (lf 17249067247) (lf 9003074060844199149628) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622626) (lf 7527109335172172431384) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634004080183119200394) (lf 9371846811632964010042) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1153049057485979662) (lf 1925227) (lf 1925227))) (node (node (lf 3154370575) (lf 3187075) (lf 3154370575) (lf 3154370575)) (node (lf 11745452199) (lf 109961766567966) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 1004399483054063624) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762365821102) (lf 6789194543922755797030) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3825410057) (lf 12483584058) (lf 3825410057) (lf 3825410057)) (node (lf 1515577) (lf 954855485616947240) (lf 1515577) (lf 1515577)) (node (lf 1007691) (lf 140750105600060) (lf 1007691) (lf 1007691)) (node (lf 8523817079) (lf 8707746005082144538672) (lf 8523817079) (lf 8523817079))) (node (node (lf 88858040197222780681601030) (lf 1080987068958376032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 123157516910646) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 9002857859474782650376) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 1153052360450097232) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 3490135) (lf 2617434119) (lf 2617434119)) (node (lf 59926672416811) (lf 8265042148516679974936) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832771277) (lf 1144026463994478656) (lf 14832771277) (lf 14832771277)) (node (lf 68726792478797) (lf 9003074038853966594068) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 122889) (lf 756694357796782104) (lf 122889) (lf 122889)) (node (lf 7583703087) (lf 9371783745845017919518) (lf 7583703087) (lf 7583703087)) (node (lf 64327135043605) (lf 950362886474530852) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312604388730732592) (lf 1153051258119880742) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269907) (lf 900827140072210486) (lf 1269907) (lf 1269907)) (node (lf 12416516248) (lf 95669054717996) (lf 12416516248) (lf 12416516248)) (node (lf 9224371956932425629850) (lf 6936615357632695353352) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466033208) (lf 1153055656837546032) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 26940786663461) (lf 7526983234382605828120) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 1015872) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 1153051256106614792) (lf 15638241477) (lf 15638241477)) (lf 3490073))) (node (node (node (lf 2751668233) (lf 3211625) (lf 2751668233) (lf 2751668233)) (node (lf 11879686309) (lf 954846691940007960) (lf 11879686309) (lf 11879686309)) (node (lf 131405666967695) (lf 131949717749824) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307497500845) (lf 6789194542823244169252) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 107212585271320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131953275027624) (lf 927828392710619166) (lf 131953275027624) (lf 131953275027624)) (node (lf 1827033) (lf 950367284923760682) (lf 1827033) (lf 1827033)) (node (lf 132507057660081) (lf 8707709972986590625834) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4362330137) (lf 112163272884288) (lf 4362330137) (lf 4362330137)) (node (lf 35738222026797) (lf 123156980039726) (lf 35738222026797) (lf 35738222026797)) (node (lf 1040479) (lf 6494001586253917896712) (lf 1040479) (lf 1040479)) (node (lf 68727329366077) (lf 1153055657374416952) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31339370061833) (lf 8264916047727113371672) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135164195684672269221896) (lf 13825441870) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 6494019603950962294798) (lf 6912794663) (lf 6912794663)) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 101716705222793) (lf 131951596797976) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262138234951729288) (lf 954863182198341686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487591464) (lf 8707709957593427836942) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1400971) (lf 3506545) (lf 1400971) (lf 1400971)) (node (lf 61026049777679) (lf 756691606870229022) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 954876378753957966) (lf 6510223437) (lf 6510223437)) (node (lf 132507192090831) (lf 8707745998485074772004) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671546515) (lf 107214061174830) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 113260972589096) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 140751649767472) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415253) (lf 8781478938181588418608) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88255274378863047984037892) (lf 1008918477656555596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650191966366) (lf 927837188803641390) (lf 139650191966366) (lf 139650191966366)) (node (lf 1892581) (lf 6936777487219280986120) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106334) (lf 8707800059272789360708) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 837753101896597528) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114947140) (lf 954873077803057216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7181262891) (lf 6936741465019331723284) (lf 7181262891) (lf 7181262891))) (node (node (lf 96217938911371) (lf 3416479) (lf 96217938911371) (lf 96217938911371)) (node (lf 16040452267) (lf 123155906297886) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322191048) (lf 950373879711924232) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946281) (lf 6936804525309719674918) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094462601) (lf 13826023502) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279136297) (lf 92367298756648) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810635) (lf 1044957723055947856) (lf 1810635) (lf 1810635)) (node (lf 7986798647) (lf 8707800048277673082928) (lf 7986798647) (lf 7986798647))) (node (node (lf 88859811120685952352403462) (lf 1144037463741677664) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 12482773050) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 8781532959386884407304) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 1153052362060709992) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350181) (lf 8265060162915189489688) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906611405) (lf 113257751363648) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429613) (lf 6936723459416915230756) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 663567) (lf 13087473688) (lf 663567) (lf 663567)) (node (lf 4362477609) (lf 954849988058808350) (lf 4362477609) (lf 4362477609)) (node (lf 134704738771141) (lf 1062965521542905892) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107185) (lf 7231916403891613597738) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671579275) (lf 918841538850160698) (lf 10671579275) (lf 10671579275)) (node (lf 12685107371) (lf 123156845821996) (lf 12685107371) (lf 12685107371)) (node (lf 8389402717) (lf 8781289765007005958152) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 7231970454783723536440) (lf 2056315) (lf 2056315))) (node (node (lf 31339370061863) (lf 711652312061558808) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165191) (lf 131954818023496) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 6272631653468280750094) (lf 15906676901) (lf 15906676901)) (lf 3227941))) (node (node (node (lf 92919001325703) (lf 3342697) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906250925) (lf 1008889887468552216) (lf 15906250925) (lf 15906250925)) (node (lf 8781650092566125265038) (lf 139646433460288) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218401956012) (lf 8560081973902582349860) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10182981044251920580612) (lf 13087522846) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11289668611578869858322) (lf 954849990743326750) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728711) (lf 1071972721200316458) (lf 1728711) (lf 1728711)) (node (lf 141303419117745) (lf 7674728333653995716650) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6510092319) (lf 116561319460928) (lf 6510092319) (lf 6510092319)) (node (lf 12685107373) (lf 819750793988456494) (lf 12685107373) (lf 12685107373)) (node (lf 2089183) (lf 8560036922513145774088) (lf 2089183) (lf 2089183)) (node (lf 14020088513050138345532) (lf 8781532987974186729532) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 97318121824421) (lf 6862972505321892069400) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 14228062292) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 8560054940210190172174) (lf 15638257831) (lf 15638257831)) (lf 3178801))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 783709906099617816) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 15033401440) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 7231916388498450808846) (lf 1908841) (lf 1908841))) (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488486564) (lf 9372026936926361485336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465229) (lf 8265096218100487585864) (lf 5436465229) (lf 5436465229)) (node (lf 62129856929839) (lf 6936804524210208047140) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10268876933) (lf 1080971123556745246) (lf 10268876933) (lf 10268876933)) (node (lf 1089971177395601554) (lf 1144001175227400222) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826967) (lf 1004406082808283184) (lf 1826967) (lf 1826967)) (node (lf 9445818464106941382832) (lf 1153035865225297962) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 303139) (lf 10939760704) (lf 303139) (lf 303139)) (node (lf 12550791327) (lf 918829986595995694) (lf 12550791327) (lf 12550791327)) (node (lf 9445746397716005191888) (lf 8560054936911655288840) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1720444884563640414) (lf 8781587031169715273788) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1335443) (lf 3375433) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 7600878297068635340824) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167996939) (lf 7822347328837284118582) (lf 5167996939) (lf 5167996939)) (node (lf 132506789159081) (lf 8707800029585975410702) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1417355) (lf 3252619) (lf 1417355) (lf 1417355)) (node (lf 131403519221931) (lf 95668115193886) (lf 131403519221931) (lf 131403519221931)) (node (lf 7584096337) (lf 1144027563506499662) (lf 7584096337) (lf 7584096337)) (node (lf 132507191861423) (lf 8781713118765142343716) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1253401) (lf 1008901984982138926) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 819747495453573160) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 1062952873400885308) (lf 14564368585) (lf 14564368585)) (node (lf 134706416615636) (lf 8560136023695180660784) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 774711505958748292) (lf 1144026468625399884) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1441187618913452080) (lf 1008901982096457774) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925351) (lf 8560117987306438590472) (lf 1925351) (lf 1925351)) (node (lf 141304291786976) (lf 1153051260133146692) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1613957) (lf 3424597) (lf 1613957) (lf 1613957)) (node (lf 8633913991695816810658) (lf 954846689523925016) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912724082885) (lf 1144024264971190336) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 8781442893991406600212) (lf 16846282987) (lf 16846282987))) (node (node (lf 113811198697607) (lf 3383707) (lf 113811198697607) (lf 113811198697607)) (node (lf 16040452239) (lf 7379517371482252951582) (lf 16040452239) (lf 16040452239)) (node (lf 696403) (lf 950356287928270862) (lf 696403) (lf 696403)) (node (lf 62129856716849) (lf 8560136018197622521894) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972878684850667668) (lf 15033983072) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 66524279021593) (lf 8265060171711282511912) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826971) (lf 1099008065611399276) (lf 1826971) (lf 1826971)) (node (lf 1144050111280365750) (lf 9003056039848619868208) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 100617059360903) (lf 6198817661073102192664) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 13422362688) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 8781587002582412951560) (lf 7315693637) (lf 7315693637)) (lf 3326217))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292645) (lf 7822347312344609701912) (lf 97318390292645) (lf 97318390292645)) (node (lf 100948774286038799349235726) (lf 116556554731584) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824868412175078228012) (lf 6936741473815424745508) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 663601) (lf 918823944382414872) (lf 663601) (lf 663601)) (node (lf 132503030849709) (lf 7822320294045380313118) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002017000365523092) (lf 1004417077253636134) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363505) (lf 9002803834970951778346) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1548437) (lf 107214866972730) (lf 1548437) (lf 1548437)) (node (lf 16845856947) (lf 819749698234925100) (lf 16845856947) (lf 16845856947)) (node (lf 15101305037) (lf 6493992579054663139336) (lf 15101305037) (lf 15101305037)) (node (lf 17114816755) (lf 1153024871048380472) (lf 17114816755) (lf 17114816755))) (node (node (lf 57727112241161) (lf 756688304577249304) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 123158993305676) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 8560027918612425900046) (lf 1892455) (lf 1892455)) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 102264782405656) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668971721) (lf 1015928) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642281) (lf 8781442890692871716878) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900812294652502150) (lf 3285391) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026184060971) (lf 6420223629252828135454) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192783) (lf 8265069198701746569292) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438324271) (lf 7674692301558441803812) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954846693886673028) (lf 1144021518340046878) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772796967) (lf 7527055300772736909352) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002143725928598) (lf 1004417077924724784) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 7852679219) (lf 1153051258388316202) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 954873085252239432) (lf 1351843) (lf 1351843)) (node (lf 17114259631) (lf 1080959575597252654) (lf 17114259631) (lf 17114259631)) (node (lf 843877) (lf 6936768480020026228744) (lf 843877) (lf 843877)) (node (lf 17249067259) (lf 9003056046445689634876) (lf 17249067259) (lf 17249067259)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 9371765728147973521432) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980235) (lf 927843783054721082) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 8707908115977032499214) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1679533) (lf 3449251) (lf 1679533) (lf 1679533)) (node (lf 11879702671) (lf 100066161770526) (lf 11879702671) (lf 11879702671)) (node (lf 123709085573321) (lf 1080987063925211232) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 1153055656032239652) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1677893641) (lf 107214061633582) (lf 1677893641) (lf 1677893641)) (node (lf 12282290327) (lf 900812289283194920) (lf 12282290327) (lf 12282290327)) (node (lf 14564270233) (lf 1071972722408276028) (lf 14564270233) (lf 14564270233)) (node (lf 134706416615636) (lf 1153024870511509552) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1026915284114751620) (lf 116559172272212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 12214337590) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 8560136001704948105224) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 1153049061915164752) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 83571205734424) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 1080976068271767616) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772246187) (lf 8560136008302017871892) (lf 15772246187) (lf 15772246187))) (node (node (lf 927837190347636870) (lf 3506559) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3288719405) (lf 837756396404949022) (lf 3288719405) (lf 3288719405)) (node (lf 1728659) (lf 1004396186398179364) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 8560226090190170095654) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3959676955) (lf 1597564) (lf 3959676955) (lf 3959676955)) (node (lf 12416630952) (lf 8265096200508301541416) (lf 12416630952) (lf 12416630952)) (node (lf 2056395) (lf 6272532570977943535624) (lf 2056395) (lf 2056395)) (node (lf 66528306077753) (lf 1153051258790969392) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8486322021408760414342) (lf 6862900447727854010392) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 15033172032) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 9003056017858387312648) (lf 6778560549) (lf 6778560549)) (lf 3277077))) (node (node (node (lf 1677795335) (lf 3309923) (lf 1677795335) (lf 1677795335)) (node (lf 12684992683) (lf 9371873814539030609944) (lf 12684992683) (lf 12684992683)) (node (lf 131405666967755) (lf 123153624596544) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307900154029) (lf 8781415881189735350308) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422724115) (lf 1080971123154092056) (lf 3422724115) (lf 3422724115)) (node (lf 1080961229026328744) (lf 918821193455861790) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 581655) (lf 950360687853895722) (lf 581655) (lf 581655)) (node (lf 132507057856689) (lf 7231970447087142141994) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671579279) (lf 109955995164736) (lf 10671579279) (lf 10671579279)) (node (lf 138001260109995) (lf 8855392013067104190508) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810637) (lf 7674584199774221926408) (lf 1810637) (lf 1810637)) (node (lf 16846250171) (lf 9003056044246666379320) (lf 16846250171) (lf 16846250171))) (node (node (lf 31338833158153) (lf 756688308335345688) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 116562057658446) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 6936723447322287325198) (lf 7047274535) (lf 7047274535)) (lf 3326247)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 113259898847256) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769540) (lf 900819985864589366) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820840) (lf 8560117990604973473806) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5033517067) (lf 3441009) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 7600815249972386922526) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418185) (lf 1008918475039309900) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332567834670) (lf 9002857874867945439268) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671562903) (lf 92363473551400) (lf 10671562903) (lf 10671562903)) (node (lf 11437512781245968695318) (lf 9371729708147047514152) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8120901717) (lf 1062972119417978928) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 6936804530807277813808) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 109964249989192) (lf 1351717) (lf 1351717)) (node (lf 139650460467374) (lf 8265042160611307880494) (lf 139650460467374) (lf 139650460467374)) (node (lf 942183) (lf 8707655911099364409352) (lf 942183) (lf 942183)) (node (lf 140204578889967) (lf 1153051259596275772) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 7822257240352062128152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 7822338323837052616762) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8781713106670514438158) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301854223) (lf 3219847) (lf 5301854223) (lf 5301854223)) (node (lf 96218744414351) (lf 112160789856286) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579145) (lf 950362884595482632) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762097385646) (lf 6936768496512700645414) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84628054252196339615170568) (lf 13087752250) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558569) (lf 1008898681950699560) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 140752455172156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147447) (lf 9002893910262034235440) (lf 8121147447) (lf 8121147447))) (node (node (lf 88859811120685952419553314) (lf 123153356161091) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 131953610063926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 1153024867827154952) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 1153055658985029712) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 33538124898341) (lf 900803496411463704) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906513101) (lf 954876376337989696) (lf 15906513101) (lf 15906513101)) (node (lf 68727060930637) (lf 6272640672762163413028) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3288457225) (lf 783715955561054232) (lf 3288457225) (lf 3288457225)) (node (lf 3288703017) (lf 900806791725056030) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632900) (lf 1004406082002976804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1153055656166457382) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269899) (lf 1008913531129298998) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 11543248940) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 7231763262812585050120) (lf 1810525) (lf 1810525)) (node (lf 113643491687329514818043960) (lf 8560136024794692288562) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31338833174565) (lf 7600770210677578252312) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 17046683712) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 1153052355618258952) (lf 15638241445) (lf 15638241445)) (lf 3522841))) (node (node (node (lf 4899151881) (lf 3228009) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577765) (lf 954846692208443416) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 1144046255204073536) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 6936768495413189017636) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1220629) (lf 1144003925751349272) (lf 1220629) (lf 1220629)) (node (lf 131953275011240) (lf 9371873817837565493278) (lf 131953275011240) (lf 131953275011240)) (node (lf 1777863) (lf 950373881993625642) (lf 1777863) (lf 1777863)) (node (lf 141303419314385) (lf 8781496949281563050026) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6509813785) (lf 113260637044800) (lf 6509813785) (lf 6509813785)) (node (lf 68723839311931) (lf 131953073193006) (lf 68723839311931) (lf 68723839311931)) (node (lf 778271) (lf 6789149491433807593480) (lf 778271) (lf 778271)) (node (lf 14020088513050675347548) (lf 7674728343549600366652) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57728186064937) (lf 774702706844860440) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877768) (lf 139651802185806) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 6789167509130851991566) (lf 16040927463) (lf 16040927463)) (lf 3326251)))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 128105521225897) (lf 10201530392) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262142083443769480) (lf 1008906378532094006) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205353373736) (lf 8781496933888400261134) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1663115) (lf 3178869) (lf 1663115) (lf 1663115)) (node (lf 11142328842871013425166) (lf 94568603549726) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 7583965261) (lf 8855446074954330406990) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090799) (lf 8560226089090658467876) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282159251) (lf 900827139535339566) (lf 12282159251) (lf 12282159251)) (node (lf 12416639143) (lf 123156577386536) (lf 12416639143) (lf 12416639143)) (node (lf 8120901705) (lf 140752455073840) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867093) (lf 9002839867066505691184) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10773348921001831055364) (lf 1008918479804039244) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738222010417) (lf 927837189072076846) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 7674647250169005228040) (lf 1925349) (lf 1925349)) (node (lf 141304358904033) (lf 9002947964452679057476) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 9371783742546483036184) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249052440094493458500) (lf 1008916274136809536) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040960235) (lf 6936768486617095995412) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955787) (lf 3441021) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403384971407) (lf 131951999451166) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080978823360118984) (lf 936823495659749384) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946257) (lf 7674674288259443916838) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094446217) (lf 14228414548) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279136281) (lf 1144006672785080360) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056413) (lf 1062977069569114216) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 8781587024572645507120) (lf 17114783987) (lf 17114783987))) (node (node (lf 100617059377319) (lf 131954482544752) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 116560715481146) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 9002893888271801679880) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 1153055660595642472) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 8855355973274968883224) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 113258019799104) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 7674593222366639472676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5436219407) (lf 878301993096364056) (lf 5436219407) (lf 5436219407)) (node (lf 7583703081) (lf 1080950779504230430) (lf 7583703081) (lf 7583703081)) (node (lf 134704470204565) (lf 1062972118612672548) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 7674638261661448142890) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12550660251) (lf 954870335869190202) (lf 12550660251) (lf 12550660251)) (node (lf 16845873339) (lf 131952938975276) (lf 16845873339) (lf 16845873339)) (node (lf 6241820749) (lf 6936642379230459625480) (lf 6241820749) (lf 6241820749)) (node (lf 8523849851) (lf 7674692312553558081592) (lf 8523849851) (lf 8523849851))) (node (node (lf 26940786663433) (lf 711652312329994264) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 13422755912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 6493992582353198022670) (lf 16443547845) (lf 16443547845)) (lf 3260709))) (node (node (node (lf 110511187370119) (lf 3178861) (lf 110511187370119) (lf 110511187370119)) (node (lf 12684992677) (lf 1008889887736987672) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092016033906830) (lf 7600977402648716738632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1067481769849749676) (lf 8707655926492527198244) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1243039678052057092) (lf 900827138461597726) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11289920813158002606098) (lf 1008893186003435550) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023635) (lf 1098994318964588586) (lf 2023635) (lf 2023635)) (node (lf 9445818464107210014928) (lf 8560172049193664806954) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 532505) (lf 123156241842240) (lf 532505) (lf 532505)) (node (lf 12685099180) (lf 7822239238048180518958) (lf 12685099180) (lf 12685099180)) (node (lf 1826975) (lf 6494019600652427411464) (lf 1826975) (lf 1826975)) (node (lf 14020088509751603462204) (lf 9002893916859104002108) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 101716168335525) (lf 783709902341521432) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 14228095060) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 8707628892800135020558) (lf 16577847527) (lf 16577847527)) (lf 3211569))))) (node (node (node (node (node (lf 155655) (lf 3178809) (lf 155655) (lf 155655)) (node (lf 128104984289447) (lf 783709906368053272) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 139653010145376) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454243913) (lf 7674638246268285353998) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 756688309476966532) (lf 3162479) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 83571206193176) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 8855446071655795523656) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 8560118002699601379364) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295441557) (lf 107212987891742) (lf 14295441557) (lf 14295441557)) (node (lf 1089973376418857106) (lf 94569274638376) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023623) (lf 950367285326413872) (lf 2023623) (lf 2023623)) (node (lf 9445818463007429755056) (lf 8707908131370195288106) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 319523) (lf 13087244352) (lf 319523) (lf 319523)) (node (lf 17114292399) (lf 927837185984954414) (lf 17114292399) (lf 17114292399)) (node (lf 1013431976714764496) (lf 8707628889501600137224) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884496544902529118) (lf 1153035866433257532) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 7822239225953552613400) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7181295691) (lf 954863184882860086) (lf 7181295691) (lf 7181295691)) (node (lf 1080992019110461640) (lf 8781587005880947834894) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1679499) (lf 3375481) (lf 1679499) (lf 1679499)) (node (lf 11879702695) (lf 783713200876404766) (lf 11879702695) (lf 11879702695)) (node (lf 114912858317001) (lf 1080980467123880020) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485263) (lf 9003074047650059616292) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1677910037) (lf 1008901980485607470) (lf 1677910037) (lf 1677910037)) (node (lf 12282388647) (lf 8264961092519480180776) (lf 12282388647) (lf 12282388647)) (node (lf 14564368537) (lf 1062965523153518652) (lf 14564368537) (lf 14564368537)) (node (lf 16443654372) (lf 8707709976285125509168) (lf 16443654372) (lf 16443654372))) (node (node (lf 1026915284316102818) (lf 1008922871206674499) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 565315) (lf 1008901982364893230) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 9002839845076273135624) (lf 1990887) (lf 1990887)) (node (lf 141304291786976) (lf 1153055658179723332) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1008889885857677336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027432139) (lf 927853678659469376) (lf 14027432139) (lf 14027432139)) (node (lf 16040943819) (lf 9002803822876323872788) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198828687) (lf 3408255) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781442908838841073806) (lf 7822239229252087496734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1745107) (lf 950352989795991572) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 8707709970787567370278) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7969822186296669536392) (lf 1335416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11511056563710617518104) (lf 8855355982071061905448) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728715) (lf 140753327775852) (lf 1728715) (lf 1728715)) (node (lf 66528440393833) (lf 1153049059767681072) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6715398561535624495238) (lf 6346391613663047041048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 13690830912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 9002947931467330224136) (lf 7315693605) (lf 7315693605)) (lf 3375377))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 11879686315) (lf 8265069170114444247064) (lf 11879686315) (lf 11879686315)) (node (lf 100949364644900102929465358) (lf 1144030862041055296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623227781164) (lf 7674611236765148987428) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1225023082331226120) (lf 918841536568459288) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 132503030849705) (lf 8855337962174994251806) (lf 132503030849705) (lf 132503030849705)) (node (lf 729159) (lf 950356289807319082) (lf 729159) (lf 729159)) (node (lf 132507191877809) (lf 1153018273038991402) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1810581) (lf 1144021520219095098) (lf 1810581) (lf 1810581)) (node (lf 12550758555) (lf 9371765739143089799212) (lf 12550758555) (lf 12550758555)) (node (lf 1843421) (lf 6789140484234552836104) (lf 1843421) (lf 1843421)) (node (lf 17114816747) (lf 8707746009480191049784) (lf 17114816747) (lf 17114816747))) (node (node (lf 31339370061861) (lf 7379454317788934766616) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874309) (lf 13691191372) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 8707601871202370748430) (lf 7449944167) (lf 7449944167)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 101716705222821) (lf 10201071640) (lf 101716705222821) (lf 101716705222821)) (node (lf 119311039013001) (lf 17046683768) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129453998121) (lf 9002803819577788989454) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812294652502148) (lf 3342703) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 26941189316623) (lf 92369580261406) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223439) (lf 8855365009061525962828) (lf 6510223439) (lf 6510223439)) (node (lf 61029808201775) (lf 8560136017098110894116) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 3691192343) (lf 819747502097350696) (lf 3691192343) (lf 3691192343)) (node (lf 31339772698647) (lf 7600842277067709333544) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1044951123838697520) (lf 1777753) (lf 1777753)) (node (lf 16577896691) (lf 1153055656434892842) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368227) (lf 1008916280780783688) (lf 1368227) (lf 1368227)) (node (lf 17114259615) (lf 95665565204526) (lf 17114259615) (lf 17114259615)) (node (lf 876645) (lf 7231916385199915925512) (lf 876645) (lf 876645)) (node (lf 141304358953199) (lf 1153049060572987452) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 2483101701) (lf 2483101701)) (node (lf 58827831861259) (lf 837753097870065688) (lf 58827831861259) (lf 58827831861259)) (node (lf 15772278987) (lf 1008908577555349562) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110232232) (lf 8781695092272004923406) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112161729888388) (lf 3473785) (lf 112161729888388) (lf 112161729888388)) (node (lf 16040468655) (lf 102265185058846) (lf 16040468655) (lf 16040468655)) (node (lf 132505178595529) (lf 950352988990685192) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017710) (lf 6494019617145101828134) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825410069) (lf 107214061666350) (lf 3825410069) (lf 3825410069)) (node (lf 16577388711) (lf 918826688061112360) (lf 16577388711) (lf 16577388711)) (node (lf 761931) (lf 140750105501756) (lf 761931) (lf 761931)) (node (lf 16443539668) (lf 7674728336952530599984) (lf 16443539668) (lf 16443539668))) (node (node (lf 1368103) (lf 116561319755860) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 112162400469046) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 8707709954294892953608) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 8781713142954398154832) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 1143997876692058136) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 112158239719488) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 8707709960891962720276) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927837191354310794) (lf 3539327) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4362477615) (lf 7527109338470707314718) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 950356289404665892) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 8707800042780114944038) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3959644171) (lf 878304194132918326) (lf 3959644171) (lf 3959644171)) (node (lf 12416630936) (lf 8855446054063609479208) (lf 12416630936) (lf 12416630936)) (node (lf 1663131) (lf 6493893499862860808200) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164312) (lf 9003083061446384140336) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8486322024707295297670) (lf 711652308303462424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302198343) (lf 16107044928) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 1153049057083326472) (lf 15906709733) (lf 15906709733)) (lf 3293461))) (node (node (node (lf 4899020807) (lf 3342691) (lf 4899020807) (lf 4899020807)) (node (lf 15906218155) (lf 8265096191712208519192) (lf 15906218155) (lf 15906218155)) (node (lf 114912858300559) (lf 1144037459110920256) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823917) (lf 9002776810074652622884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 89620399194136) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328744) (lf 918821193724297246) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103367511432038938879508502) (lf 950362886877184042) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347153) (lf 7674692304856976687146) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 999886538786652302) (lf 109964249595968) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224218816401005428890) (lf 11677466670) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 794719) (lf 8560027915313891016712) (lf 794719) (lf 794719)) (node (lf 1144052310303654074) (lf 8781713129760258621496) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 57728185999397) (lf 94568200896536) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 123159127523406) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 7674593210272011567118) (lf 7449927719) (lf 7449927719)) (lf 3162411)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 128105521160357) (lf 116558433779736) (lf 128105521160357) (lf 128105521160357)) (node (lf 7969930299079227113608) (lf 918834384642506806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 7674692289463813898254) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171595) (lf 3457393) (lf 1171595) (lf 1171595)) (node (lf 61026049810471) (lf 8264898036627138740254) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448841) (lf 112158508515404) (lf 5436448841) (lf 5436448841)) (node (lf 110620845065368920025317422) (lf 1153024869706203172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893319) (lf 1008898686447255592) (lf 10268893319) (lf 10268893319)) (node (lf 11437512781245968597014) (lf 11274813480) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 5973385241) (lf 1071972721602969648) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867123) (lf 8560118009296671146032) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10773096719422698307588) (lf 109964250021960) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 139650460467358) (lf 8265060175009817395246) (lf 139650460467358) (lf 139650460467358)) (node (lf 942187) (lf 9002803816279254106120) (lf 942187) (lf 942187)) (node (lf 17114816751) (lf 1153052359107919932) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 8264979098121896673304) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710789) (lf 918844280247222336) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 1153051256509267982) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301985295) (lf 3375485) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 113260301500446) (lf 131403384971431) (lf 131403384971431)) (node (lf 132506252353741) (lf 1004406080123928584) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372022478413690945710) (lf 7674638259462424887334) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84122774184073) (lf 1335360) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 1080956277062369320) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 1098994320709419076) (lf 1827037) (lf 1827037)) (node (lf 7986896951) (lf 1153029268558086192) (lf 7986896951) (lf 7986896951))) (node (node (lf 88859811084653856798556166) (lf 123158389522528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 12214796342) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 7674728314962298044424) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 8781713156148537688168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 900803496679899160) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832738501) (lf 1008919572671742016) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930605) (lf 6494001601647080685604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435940873) (lf 878297595049787416) (lf 5435940873) (lf 5435940873)) (node (lf 4362477613) (lf 918821190502973470) (lf 4362477613) (lf 4362477613)) (node (lf 102762089264516544363790356) (lf 950373881590972452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 6789194546121779052586) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1532059) (lf 107214866481210) (lf 1532059) (lf 1532059)) (node (lf 33539064487979) (lf 112161729380396) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 7674485120582419595272) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543862660726840) (lf 8707709977384637136946) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 22542605918217) (lf 7822131139562495524888) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 116561655005256) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 1153055654153191432) (lf 16443613413) (lf 16443613413)) (lf 3178789))) (node (node (node (lf 4899282953) (lf 3260777) (lf 4899282953) (lf 4899282953)) (node (lf 12685025453) (lf 9371900836136794882072) (lf 12685025453) (lf 12685025453)) (node (lf 8191291231262545068174) (lf 8322482240) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152620) (lf 7231916400593078714404) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1243006692703223812) (lf 774708756708950046) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 32439284424723) (lf 8265096195010743402526) (lf 32439284424723) (lf 32439284424723)) (node (lf 2023641) (lf 1044951123436044330) (lf 2023641) (lf 2023641)) (node (lf 141303419314353) (lf 9002857878166480322602) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 532511) (lf 113254932701248) (lf 532511) (lf 532511)) (node (lf 68723570860077) (lf 11677925422) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843423) (lf 6936723444023752441864) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347516) (lf 8560172059089269456956) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 57727649128457) (lf 95667712540696) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485861384) (lf 123159530176596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 6936741461720796839950) (lf 16577798375) (lf 16577798375)) (lf 3391789)))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 128104984289417) (lf 10201563160) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443753096) (lf 100063611715638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404841) (lf 1153024868229808142) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3195253) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 8855211861385427648542) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 1008919574550937678) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 8707800041680603316260) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546503) (lf 918841538044854318) (lf 10671546503) (lf 10671546503)) (node (lf 12416639127) (lf 131952670539816) (lf 12416639127) (lf 12416639127)) (node (lf 5973286937) (lf 1071972721737187378) (lf 5973286937) (lf 5973286937)) (node (lf 13724918087124272316500) (lf 1153022671488221232) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10773348923200854310916) (lf 1080976073842098252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575929) (lf 8265096203806836424750) (lf 4362575929) (lf 4362575929)) (node (lf 1990885) (lf 8707664918298619166728) (lf 1990885) (lf 1990885)) (node (lf 141304291786976) (lf 1153035866970128452) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649227) (lf 900803493190172696) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124497688531386436) (lf 1080973869248479296) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16846266603) (lf 7674638249566820237332) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198697611) (lf 3473789) (lf 113811198697611) (lf 113811198697611)) (node (lf 11745419407) (lf 10604183582) (lf 11745419407) (lf 11745419407)) (node (lf 1080987069898670284) (lf 1062965519663857672) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946225) (lf 8560118003799113007142) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119309428007049) (lf 14228676692) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953443865) (lf 7527172394363048755240) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810587) (lf 1071984268823871592) (lf 1810587) (lf 1810587)) (node (lf 17114783975) (lf 1153035865627951152) (lf 17114783975) (lf 17114783975))) (node (node (lf 96218610196615) (lf 131954482577520) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111478853765) (lf 123157785346106) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 1153029265873731592) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 1153052362329145452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (node (lf 59927477755949) (lf 918817894920978456) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 1144027563506122816) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 8560036937906308562980) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 401417) (lf 878304192119652376) (lf 401417) (lf 401417)) (node (lf 7583834161) (lf 86869472182302) (lf 7583834161) (lf 7583834161)) (node (lf 9003002018649834406084) (lf 950352991003951142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 8560081977201117233194) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550627475) (lf 1008913531397734458) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 11543707692) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369941) (lf 7674512142180183867400) (lf 8389369941) (lf 8389369941)) (node (lf 8389615675) (lf 8560136028093227171896) (lf 8389615675) (lf 8389615675))) (node (node (lf 57727649128487) (lf 9371657641756916432920) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 13422788680) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 6789140487533087719438) (lf 16443547813) (lf 16443547813)) (lf 3309861))) (node (node (node (lf 110512261111943) (lf 3195245) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884133) (lf 9371954879332323426328) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 8265060189303468556360) (lf 1712209) (lf 1712209)) (node (lf 1080994217999302828) (lf 8781442902787499622436) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1243039678253408260) (lf 918841536971112478) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 11289920815357025861650) (lf 1008893186271871006) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728663) (lf 140751649718314) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014896) (lf 8707746001783609655338) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 794649) (lf 123158389325888) (lf 794649) (lf 794649)) (node (lf 12550856879) (lf 8264961095818015064110) (lf 12550856879) (lf 12550856879)) (node (lf 1843297) (lf 6936741458422261956616) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 1153029269363392572) (lf 2089087) (lf 2089087))) (node (node (lf 92919941079177) (lf 7600842268271616311320) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 139652204838996) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 6567833601843698991118) (lf 16040911015) (lf 16040911015)) (lf 3162419))))))
set_option maxRecDepth 524288 in
private def p30269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22166c181d1083e07f410b8d79160237042f681b5197608d23dbc7b71109410645987e290130634404489d84d22272404c24d101140fe0c6804b0bc206aa81ec18d0bbe010c0d5503b82ca357a81cc7af0fcd21be2cc87b710dd407620f8d91031a093481c901d1b0540e6126841f1b22063404d8043035a16742ed82491b86097c1ad8daaa06f09a412350358c6e08ca818c7271b8d40be33a902d8c7e19042a94fcf849a3f3a815c27d1b5540a61938b00a04f1f8c45987faa03b094c805cdc3008640aa7fac18d0bbe1c4c0d6801106093f3e1198cbd8c6e0a046e14cbb8fca22d43f8441f883e32e60fd889e914307ec0c6829f114206a42cd859d204d2286006800f03961694123489f84e622760c68809808606923e5c5df0e3d1ee60c681ac883f107c6e385df04e61c7e0c68631808606b220fcd7904e6063420f86311b82084c818463184e61c7c6ce830b203a368c3d88dab030e17b40f186310ee6370c6e485db0de219dc319863d0c8637146c182970e46355c04880d10fca1eb43f8823906ee08d2391c2ad05e118c6139901d1b46078c2f6874d0b7e40a46af87cb0c320f7c4048723113a1eac3f186308f630634805463184e640746d1874d0b7e40a46af81e30bda1f2c30c83df10121c8c45087b1103e1854188830f0e2a32f465c8cbb113e1c2c6db83a7006a0fac1f083b909de21443dc8839119240bc3188b590cb2370a385c3a9009617841e34631910e219c35c85ed0b7e061c65e85db0cf218cc31e86430b3237146c186310e1603443c086990846119244fd0291abe10d444f8db7074e00d41dc489fa05232ec1d4804b0bc20f242b484e30a46227c22c8dc2913f1ae435d8dc91b8a21de3c987a69013133c2698db70f9f0ea402585e107911f2e139901d1b461d342df90291abe063443987ad113e1c8c26987ca883f35e48148d5f04e640746d187cf03a2084c6e085bf0e9a17b420f84cf09a636dc1d4804b0bc20f241ef861910ee1ec4405902c883f35e4139818d083e1f2e6db804b1fe9107e3e782131b8217b4139901d1b461d342df81d1030e40a46af803510121ae430a887110e61eac3d687e30f96107c00380fc901340a46af8035075e0e9c3e782131b8217b4139901d1b461d342df81d1030e3f3c3d587e3036a40b4404880b0f5a1ec440d889f10ee0edc39190350c2940b68168da2a06b09cc80e8da30e9a40d46e1865716bd40d62ed86770c7a190c3184fcf874e16fc40c8871113a0ee430a8723086a3f3a3e7d0291abe09cc80e8da3203236dc1d385c9006a134c81a8dc10e9a17b40f190370e461f3c3f187ab103221c41dc8615086a1ae47e7c6550cf6370a3e7cda303c617b40c38d5f036a107c143800705da1ae430a88730f5a1f2c7e780fa8f671ecc3e7503783c617b40c3889d113e1eac3d687e310e606d430a82870d720bb281ac27320670634818c5d5034d40be2b584e4900f22cc3f7471f830e40a46af8273203a368c076870d061a0bf43ff87ab1032227440390191b6e0e9c2e4803509a61c7c1db874d07be37046e486f70c5d201e139901d1b460c340c3870d2052357c07682fd0ffe1eac40381d1042637043a6902d9f9e0d22814c273031a011c8148dc32057176c0d648018fca22d44005029808e09cc0c681ad0bbe40a46c18dc702ca36ac3b9825916c140a6139818d1f96026c1508246a04f072c00b8246a04b1494811c56b09c54086452881ca03b010c80e501f8542090a80ec20f203706340d25019831a012c2f081a8a02f22943ed50158b8e00cc0cf50138c9a028c124486b8f5e21ac2cc50118c92091a807c663201b1fbc459887ca0170d6418083030022167c0d6467f8ac6148c2c34283850619ee33d859d0cfd03460c48051052a06da067c0cf002e0342641c7130e5531f68058c7d190212146414c7d893a124463e49e386820ce41a189e2a017128c24b848b191d402650e807517b9401e02785ed036d2b9e05185529057174439247bd813e190c12547bb915622b4409460f8c1e2a4c574860d15cd13b645788b10f761ef441587d307ea13b409a4dbb913220aa580cd791b220a246c14a9b95662afc3058abc8c6318c414b8dc507ce36ea318cd8307ce3602307c60f1536182c54c460f8c1e1844580462f8c62166c31750058df60bca801c577098e148c286500183be074c6b74fff8aee12a421484769ffb05440b74fe58af23f92684cd091a0e14327fdc361061216b41254ff98c96091a3b6c36f0ed71db43b585b8883f17b40dc4419883e13d420c4ff7831a3fd62f081ac8c8f0a1c0598ff48c8b191c32285529feb272405b89d49fe7054c0aa80289fe314b40a44fef90be187645d88428c3718742c6861a9fdb108c21e4feb886211f23c4c57b0a1a1e242a9483d8f7a20f27f4c57907a610a425384769fcf15dc2568fe587a611ea7f1c3d30aee12b423b4fe18aee12cc2b285849fbf10a422e46b58c92092a359c6b50b4a1aca0a5c243048e055c325864d0aa505060a584f902813f7631b86609fb7179c31c86969fb30b0c0e74fd78ba2189a7eac521067a1d4a7e9c6c10d7a3e227e8cfd1030605dc57e4fd195be05e46354bb7943a2f4419b8bb69f9f357c0978da29f9b37146e186bf1b21026604c809d0aa53f2e2d8859d1f93011c0d64fc781de0c127e2c1850335) (ReplayFast.packedGroup 6 0x7040cc87d71aae22cc16288011b8909e613c837c9b8f09341be47e3800635b40c882a1057636446e285ef20ba1f8c45987d70382096c12e8dab1b860d6c0d6c643013606b2050c0a10aa536de04d901e9b3b0abc8338d9c8387064c0e14d9d800635b40c28287055a08d40488d569abf16b433b4cbd8dda173c2fd82070c51200631c8800960337146ab87fb8c720a6404882348fe30aa42fd8207208d07060018d6d030a07020ccc051052a06143f881b70b1a164c0cc87fb10411fc60c287e30fca22cc45a87d70fe206642c78820910b017c286487581de0c060c983009043024414a823490030a5c2f790608fff1b9417944e38ac6138a3d8c09f0f611ff604d80ae8ff7201c3eb47ef90b620823d8c2a3048d1ebe82087d68f5b112c22d85528f57175c393471f8ba21c9a318c2ad05e513761eb8028883f0e9c26983b6879706140cc422f832616942d681cf00320c220e1c017003e073c2d38308838307046e381c31b86171c0cc41c3800635b40c281970bae000c6b6802b006e00cc6db8d5f075213741e541c1830a172c0cc41ad84de09220d1c5250a19057e03381cc8007107c6c887ff000607f46d181a31b560e740af822f0402370482f8d83031240740e8818d0502370c31b86c90b7a1ff417087730ff6371c3d587ef20d63f3c6ce8355064e1c4c18141a384fa08ba0afc22f20be360c20f81ad20523674821863102be2eea0d0c0970191057e31887ff000606b40e081c3083e417c8148d831b220a2c6ab822f0342068c0c6893904fa025c0af876c8c63107c6c887ff000607f41d18da2845f1ffc00181fd1b46107c6c883a3045d09fe4528874835b000c82f8d83083e36440c681ac846318f433b415f82be00a2117d01d16a906b6146828b1b8a355c2ff80611fb1000e20f8d91000636ac1d087ff03a2407482f8d831af2107c580822f042e37042f681ad20c21eac3fd8d9105c21b246e182810ffe08bc10b8dc1083e36440e8901d20be360c6bc8b010bda06b483087ab0ff60b843618dc50d92370c31e85db0d7219da001c27d000608bc18c87b0835b417c6c186371b86176c0c6863120be32f46c140039af236743ff81d120be360c20f8b01045e085c6e085ed00061fc43d687e501a2355c3f787ab0ff640746c881ad04620b146e286c305c20e8481542318ffe068c82f841f1602360c0c48d7903a208bc10b8dc10bda367400187f10f5a1f940db8007000a1fcc3d7880304fe36ac1ab82ff0e1222120d6d05f083e2c0480e8b531af21ffc0e8905f1b06062420f8b01045e085c6e085ed00061fc43d687e501a2355c0db800700021fbc3d587fb0f9240746c882c51b8a1b0c17083a102fa36ac07b903a800735e43ff822f042e37042f6905f083e2c046c18189203a07440c6906b04620d5c8328dab0e3e1f8c3d587c9100208d40018009008605940d68d5f0bc2177c07e8fcd1b6d200682f8d83031a18dc805471f9af21ffc11782171b8217b482f841f1602360c0c4901d03a206dc06880051aae08d416290668463062411982310b2e001400481b710020bfa117d05f083e2c046bc8d8303121ffc0e88da304521754829822f1b3a0c340da87e50f5a1fc438f906ba0be360c0c490431f9d41a62ea871e9f9b134c6e3422f845e368c80e8fcd16a941860c487e30fde06dc00282349f9b107c6c8839d1b560d641be422fa0a6368c82f841f160235e46c18189203a1ffc0e88d91045e371431c9061036e001411a87ef0f561fec1d1905f0ffe107c580901d03a2364417082811f99418680e87ff03a2107c6c887e30f561fec13e82811b563f341ce82e0845f1ffc829841f1b46417c5808d791b06062480e81d1045e0c2c0da87e50f5a1fc48348d57012241aa117c41f20be2c046c1818920c23f3c837822f20d941be82f841f1602360c0c49061203a41ae65e8234a0c31ffc20f822920a6368c82f8b011af2360c0e88d910fe21eb43f280d11aae41846d5839d20d54186162818d06b20c0c2d686af1b91414e20f8da31b224184829839d205541b682f8d83031240740c68fcf046a0d5404883031aae1c4c13e8281058a371c6d58dc30ee62de2829cd790bde371482f841f16023644829906b858a2dba834d05f083e2c046c882c507462dba830c043083e1ffc0c682290baa06b2818c7f320720342442c70d206109fe3ff82171b82417c20f8b011b06062480e8d9104fe370c83086370d9222145ba830b0e0e1e4c1bd8394a0cf18e46e25065a03a2d4a82fc269031a417c2ea86308d5f17d436e86aea0c7176c33b50378c92063404f82bd206d418620f8d910ffe085c6e08dc30d9207f46bc8dc50e020a445ba505f9b82407420f8d91031a09a4021809b035a16742ed82471b860aec364870116b941760c38287036e014415c8d56a0b71b0c30a50598c96154a82bc8a511014156126871ea0a703646ab505187520f2e22c83caa07b0e9c2e484d307713f260c68fc88fff010c81e47d591661ffa3dfc7bf0fa9228e3d988a2835706342ea81aaa07b06946d5903d1b8e063481f81ab0baa176c6e084191b861dcc5918bdf0c223032827c74d164141360c681aaa0970ea41e5504980ce1432357c7930d5d1ff633082e10ffa21fa0d2c18d008609f40d2504780c2072a3fec8b50ff941162ef81a7831a069a821c3572055)) (q (ReplayFast.packedGroup 6 0x3f5445388a9109a18741f184d49ff7170c7e24ff78aae1c742b78fef09b13f6608d80f29b6f174c1e343f18e9e13ac1f848c58846118a45dc75d20b922d6385822a916700ec01f84e0915b048c455c05d0a19147e2b18584823b047401444ed8a3e13b20a5c19102950fde28983f69133010c7fb488f83263fea446c4af20d5066e2e6819a910f15f4830487f84ce36da410c18710411ffe15787fe90f70774800486d83ca401a432c189206916060c290148367061c0d942fd831e3f620c5c18b05f90bfe0c582fe85f7062c17d41b7830e06da0dac187036908d60c48234846f062411b4233831208ca1dac3a707690ede1d383b687730e9c1dc419f830a067a232c57108c9136626284d889ab131426a456f8ade16023c0c5730f011e0e2b987828f0f15cc3c344698ae211a2231c57108c5119e2b88466833b06140ce4197830a065a427c865109d215645a8854903722d440d47d9916a1f62434c8b510fd20c644c883089df22b42774867915a22aa428c8bb10a120be45d882e8fef22ec3fb4853918a214a406c80d111d216e406887a9047203441147c390b61f0a405c88d10151f3644687cc8b3322cc2cc48599166221a2ccc8670b31215e436859890ab21a42cc453590b214d2429c8550a69214642b853489df2144277484f90a613ba3dac84f09dd002e3da800aa18b17b40dcc1870371127e2b7849e8f0b15cc3c24fd58e6a3f522b4c4c70ad140f601a903c8ff706243fd47b183221ec2823c18f208d180e0c886029ffb15f47fe47bd83221ef27fcc1911ff13fae2bc8fea8d6b064435a43c387520f0a1e4c3a9079103ce26680f2835306340d441cd831e07320e7c18f039d090e0c882428b1715dc2c545878aee161a2c2c5770b09072e0c781ca8393063c0e441c7831e071a272c4c709c9138626384e088670eb421943c587520f121e3c3a9078d11de2bc847687bb0eac1ee424b8322092a122c191048909260c88248848f064412344798af211e223ac57908e911ee2bc847a88fb15e423e479b8af61e6a183c193060d0c260c98308860b064c182430383260c0a7e3c1931f8d05be2be816ea0af14a482b41ad832206b23f8c18f0fe1404e0c89012914309944504fe18a523f82861c029203e044c0a143f7892e0fda860c5670b1315dc2948588a17f159c2bb85290972161a85ec53d02d142ee1ea850ca173006408650b78072021a85ac50b028942ce2bc83d30a1942ae200850ca0af15dc855481da0ae2072858c8c11067219441950af90922302413c3cf1fda0fcc413882ea15b06c47654fcf9f9e0fc2855c5650966161a854c8b90ef1429e2b284a908b94296454874e8f771eec1d24829915a20a2851c7571187229c452c8c50ae6230c3c04803914a200a814c76320510fde308807707620fda850c8351049135e26284d6a13f15dc2c4509d879e0fd244ac6d3115622b444a509b8282050c08c834ca0d70f4c83550998a12050a84bc4a31e7121264328848a12b15dc2958588906b231441a50538322414a849d03b11210eee26383ba912f184428e8077079e122c1fa48179132225a3fcc8170ff142363a988b9a11a22e2848d0111021423e8438752a11b22ec454508b820e04642938144a113131438e84d8a10f187445450858e663f32812c4c72049420e26283b109a942063ae9028a0ff00e40574805918a2012815c56b205541f681d88a6909b231442684eea047131c811507b8aee12e42948584902b205c40a5079919620ee44c883aa0ef182c32a8f88a0eb14743058756a0bb15cc82e449f8a32127c2c050738bf618aa838c0990051138e26384e28fa322b43e8506f8caa3f02836c8c305be231440783a4a0d71a8c23a47658ece1d942dc506785323ca2832c5cf0ced137e26384de90c721944315061823e023e1eb850c811b0234006808ea0bf1d7c1ba8778a0bb1a243c14dc58ace05a2421cdc51085414e3218246a087217481dc8c5118540ae0838168a05315cc39c8780a03f04140808028a03b0f4c20e5011917622e2805c3f71f9f210c413c8bb104d211645688449f9b15cc3ae8d6d0f02371e45c8dc59176231a6d1c1150289367608c81449af3218c43288b09adb1d743bc467f8aee19fa0cdc037033515a6292856b09c10eee2b483bb09c1180e04d82b72021180630186010a19057e0c7860302bd2c062d885a500b6072a3e9c8b110ca1f4a400c7d50fad1f9e2e786288fb717443144279849a19da11cc5a70e4d07062d6872683770a1c0018d6d030a07040e888011b061f6c1278d91054e0ab41578d791aae37140ea8051012218e42f78da304f208e43f988a50fce06ea13cc0031ada20046c187db04ae370c1278d9104aa36ac1aa8278900307040018d6d05420acc6c881d31af11f6e0e080031ada06143ed88a50fe636746c881d31af20b0415f8b008fb707040e88287000635b40c287e70fb60a9c15682af1af2355c6e281d500a217bc6d181bb83761f8e185834c8fb707040e880031ada36440f381d31b4635e418e834c8383000c6b681850fc635e415382b305820afc6c88d831b8a355c12787fb0fe622943ed81c08fc73f346d587e31b060a1c0018d6d030a371c1aa8801049e364415682af1aae371404886390bde40c411c4fcd8fc6360c0018d6d04aa20026e3cdc710031f8c6c180031ada) (ReplayFast.packedGroup 6 0x15dc37d87a4a49f17ec37487e6a49b1044045524b8bf60732924c05b00ae0b1a923c0a50051491656d83b115a9490e2fd805b0399490631b8234a47f31b40bc8ae0a01b40343fd4b9d8d0e2e7291ec5ff039148ee03081c6a47302d45c352378c6a198a91ac4611fb548ce02d81caa463016c0e34b0f8d121a1c5874b1396261a445a4522f8f5e4872916c5450a8615ec2be8397073608ec1b7522b809e4862914c5ff0395489e02781b8a44b0fbc30b520b8af215f404b920aa44718e411a51a58b861b0c2f391a507954886361921f8bce185a90ec0510536486290dc297243317bc0db466d8cda16e290bc0970195485602885ed036d484e04f86b4a42306dc907c617241b216c3f6520b80ae032a54bd20b152e05fc4e2520b82f205c44f552098bfe411a903c1eb03e2362a902c09f056a091a901c02f1f894806203870aa3ff0af4123458d8b1a164c33151fd8d221e0a8fdc3cf090e11920bdc17502f629128fcc50b0f3617fc160832d039d47de31e8674a3eb102c2e9803f079144962899124a3e71464243856ea3e314642ad856ea3df026c12551ed807e174c20583c6a3d70a9412351e9820e13828ead1d51d0e397c0f08d6ea3ab47540ea81ed1af547566d281d71d7d2c7e1ef862696332c7c3058b189ae735cc0f581df03ee35826b9d1d503e207646b951d5a3aa35928f3d1e71de23a3c1278f24a3cf479c128825b1cd1479e73d82551dbd47963249142a3c703bc18451e1825a01e28efc1d9079547760ec81df1ce9476e36a87e6a3b326dc305898ea3af115425f4e6f9cde3a9c1298e80a3ab079472b51d38422406a8e8c5db034d0bf62ff82fca39f158c291909ea39b126c2528a5ca39715642b751c98b4616d439351c7818602f401451c58976470e38384730dfd47060c7818d044d46fe55f8735155946f62ce86b0a37715ac26f4b57a376195c32a8b56a3772fa432c8b60a37314cc23147ab8e261eaa8dbc7270bba13821ddc4c1077612fa8dac43100510eee29283baa367190421951b18082011427051af8d220f3c21190eea35b0ddc60251ab81be3cb28bac04322e946a63af8778a34f025c0665147893a451a8d2c6172347216c3f051a182a215b40b4519f8b5a1caa8ced13107693f660ac8fd8a3371d4c45c877ca33305440b451978f8621e28cac473097d464e2118466a10f047c84351918a2a147452851578aca455a568c75f0caa1dea51dcad102e228ea892c55d076244928b8d17117ed463e39a915ca31b19743bd518b8e3a2fda8c4c24f04ba096c779518784aa095c79350b9801a42e28c2c0472307177c3dc5181801e007c086507d8f0a41f43ab5043a08615ba8bfc55d09b117e620683fd0a1917de2fc85f70a1945f62ab84d8a2f7125480551798aba110486384d883130624127819aa2ef095412d8ee6914b22942b751758bb60a043dc517382e228628b8ca1702ea2ae28b7c73322b945b61d884d69923157c2b08c9091871d74461516b8ea635e42b75169a2d2276c0bc8a7aa2d305fc0b88afca2cf287c0b88ac0a2ab455450e516582e22bfa8b1c3b122454586258858aa2bf09bc829515d8a2a456e38e855f21e94566020810ca2af12dc2c5515582e22afa8a9c8a920221de41b88168a2a302141a581191fe10efe1df810b0ad144f689e8414a29f1edc33148a5914a21728a6c71d0ea5452e0078088a293027c014406d818e11f2005c86f00da002a8a3c6550881418e3219062a28b1bcc2c251438136091a8a0c4ab08f144fe02d90b696d7126c2508b6aa27b00fc825513b875a154a89cc6a308e944de27a84748c4706f411246218c42188c2dc485790ae1fbc1da513585561ac2899c19f2263208c3f04e499e6e134c72446a98a5644aa353c6a90d4e16e2897c5d9078d056e0ad80bd02dd44b61ee850ca257159c84f5129916e1dd2893c0b521a9449626a90c70885448e2ae8fed218e1352429c75f10a5448627788c8a23f1c44393511d822e022a88dc3d308e9446603d81170285445e2118852a22b13dc2858142a22701141e25111808a17741e4510f879e2312886c0bb018200a217ec06105f9442e2b68ff302d13f7e2558fdea21311a406a86d0a20f17848255105822a3ff2881c53902d1440608a8148a1ff14cc22050fd822e430a87dc3d3019543e6263855309c2011422490dea1ef20ec4658784a0170ec42ae900b09ad43d684784d89187230c3a950f3808a0f1a878d0af0ee922c645888caa1df118c83c8786a1db030c7fe50eb812e02ba874c1211ff9439e22085330ee9439601f8088811f015c044405f80be023a871c455015d43862998786a1bf0264057451f8a46147a866c6350b7a185c331886910e522c641d8466909f1ccc3ae84ef109e232445e88b1219943763ae90db8e661e1a2d3c5d11fae169c39250d9807202bc00b8088a1af1d8c3c0c7330f0143561e78464a1a7185442a8872a1a300fc1e250cf8856154a08ec123023943363c3874f0eea1a04865c6050ca21c02864c75d0ee93fbe7f784d4887710ec863c831108d3f3e23490790f05226e2ae83b11f9e135a41ec83d1135421e08d8028a0d71ccc830c75d0f0141760b7815d072940d632a86cea02b13e47fe50078bba0f1a800d08709a91cbe21484748e531cbc2cf87288a2f159c2c343e38e6a145c262871d0abe))) (q (q (ReplayFast.packedGroup 6 0x4d2e1349184a693168c2d5818f031a189c11250f58a2a43d29a3c00d015d4d1604b933ea6872104423903b10621e04299843c886f14b4045414d8aea05343af8436a68309cc8e9533f80ae0322883c04b220d14d6321824a89df13bc29a533d867a2ee299dc4110c5d4ce68c2870b24fd4cde0e381c900ca180299acf931e96096c75353338a46138c80384e09ee3101c45983c69edb3dc478e86c91ed94cc62ee90f2a65f028c125444384b63aa221fc43f0a5e110a996d28b117d4cae35c860d163136de2028db6a65317847e450898a2a4222993c46f0aa54c960b08552a5df154c32292eea647169433a5321808e043298fc7731f714c76388876ea6370f5c03f841a838316740e04e5380ae021a6e8ce53025a3742940c75d25014c6653b83b114b14c5e0978e4e9edf3c647b486c31edd29be0b88a6ea253099c3fe432b8bba0114825432986560ca428648538ebe214c8945281a50241aa98ac27b0cf513ce2798552a62715ec809809b0aa61d9c12453118b3e16b433a48538aea214a642c5150a3a32128b9d173157605fc4e5530f8bb61ee28b9c17922e51f463e88134a61b177c826530b9df23b9c12d8e70a6130f6c23e53078ad6154a982d1d31d2d46de2b591b720454c0e0628028a60320bc21e52ff850a02ba97ec22d1df14bee38e8bb0a5f319ac2dc52cda59a3c1a975c71d25d5432638e865d21914bde32e8440a55312bc95452f58eba22927f7c2050ea3016c0454437a02218742b085150e3a135421b87508927124c1d88fef0add4bce2ef8726a5e311e423e83d309854bbe3558432a5db1c745fc4437886e1dd2975d011105e158432e90e6a53b149c94e52e9820e4b14973c8b302854b9645c84e8a5c70d0c50852e1874a42443bb52df8d16464c41e86cea5bb12743459193107a33c28c9c68b23254b6e006800f0191407629484ad2039225616d82d7160d1d5e44a8756a1ff14c487f52d98206042c01452d786ea0dcc5b052d58322026c01452d382e22b52968d15902d13b8673e91871dc14b3e39a87331841350e5e9871d179534f66898d3d0d86350a6fecae102e229326f3ce1b1bce09546fe52cd9dd61d3478552cb849216743dc52c98756132428652c7949205c456e4acd945e05c456651c18b4616ac31391c0a58b47a42939007253943f627c90fca58713c427f81429cdf39bc961825d049e3c2a961cf4b04ae3b92960c11301e54afe7908e7704c23cca85ac4f109fe051227bc4f721690f762a58ff30a1a16ac1ee43318326063c19852bd9e423cac2698e3ca13313d484c4f1f9e3e0e7c1d18f2c9e3f3c7c1d08f64a577107420b85d320954ae62b58527253d4ade0c18bf6a56b015c959c03901154ac62968143028a02141a652af830605dc57f52ad82ee21460c18aba8eb314b48f48107080e050a3a8c4c50aba2142274c75109d21d62955c4950c16402a954c6a522354a9e3998687254b1e14951d079232540062ae85150c160ec4800875890a705344294fab8a2a3eaa484c909121600a2950c11700fa050a94fd1e9253a17748d883c6847f08fc11d80aea53b041c811529b86ea4a6a8cfc59d233d4a6e399855d0e3a3f3294cc529095a161a54fc6550cba2a7a94bc561211f0ec4847529582ee2772949c4f50b0d271e0bb89c6a5230b5c1b983a4a51f15748b651a583d64692568c56115a145ee289917aa017144c805489b8a26226a3aac5210ea9481e0f792068237046c0b751df8b86477a8c3c24f230d40d62ab9034a27f081489f51db8bea476a8fcc06523f147ae32491eaa3a700f48e951918a424642446c57b1119066e0c2819a90ff064443f44e18a461382946c68723721e0a8dac47b08f20f6c8da528b902e1b4a0d1c4c70345423e38e908f09a94a2624383cf08c54236399908d1ad91d5639a833d0ea94a1e0ae816ea4ef0ea42d985a10ad649da942c42323f54a0e1ba8ad0929b3c0c79d82511f0524fe49f871d12994a0646390110ee947a62b591e8a14f0ea41d690a6914f1d3c453903b20d549fe291856309bd49f61d485b30b42148c2b19276a4f71c747de5279875216cc2d0852724ef1c9c26f52758ede154a8ecc0ad0ce93eae38e8ff69d733ea479c86bf1f55397e10881a89af723c430588e29ae747644d9487b9ae63ae443d8e5f03d235ea1b3c3670aa549ce2bd84c9075626c63a089b0a3d3149c8f451ff875a0eac89c4eb99ae6364c73d81d71d7147de10990329363046428649a592e60ec44bd4999934a26641d889b0a1e347dc33a863f0f3540d6288856e9fef157c87884d899e3127481a44e18ac613823bec2d919e11dde3bb85310ef933c632b86ce99ab146c7fb4cd1813e19248ff4ccd99a23354678825b199933561288cd499a33414668825519d1499e0069263802e02ba66ed26319ba096c1308d1499bb334412f8cdca0a301142ec90508d43499c66c469d8d421a742dc527196722ccc38e8b3aa3af15e42bb91d6a4df17ec0fd85d5035200340e5526d98f21a4462d515f8136457a935c19303220dba436c18710d9200640082fea4d3016c04352679a1a096c6914cd5849e3352932c0430051498e6958d0504ba3352930d2550339497e04d8242a4bb0c7492dc5fb0391496638682fea4af175410c803d0351490e1069242a4ab1f0c3ef5253843e1be417a52518af6) (ReplayFast.packedGroup 6 0x1ad61b086b4a7d309ac98741c7857e07f40e353e782fa2d52997c64d048d4a8600d80210191464e2419192a2fb14448be4c858a363212947c513251d213e29692a08237056408d422f8c9a4cba0e1c32705660d840e1822f049515ce2b9884ea213124488450f98ad643e21f1c10f07c546be24091ae904f120441352838ac24a0a9f2c7731b2d2e6e05a80b3173543f635190fca7c7081c179532181de4c827e4c5d51f914f863ae877aa51b133426583048f0b1e14275928ca7bf10a498440b9961202e459853dd803a008c1d580c908ed43f62bc8429095643f43975377a6ee283a9edc3431425126624c90fea7b3010c3ab53878e2a4a746a1513b899244ea1a0c341270d447e7f9855288933e4c77b82531e550f0694e91e90782447c22453d7915a022a9eacfd5141d4bee97d8bb8903f1f3440f53d3899a132c18444498ada131c22453d18c4a10528a0c42922814c0e22a844b08e902fe05f9302a79f206c43946a78d4e11f29e6c429094e446a9e5c33b18cd44e621484ab22714f2649b89391fe537066e08e9d03ae3b32838c4ff022e41c21ecc3d90a194f1e0de8222a78b283c1a28b16a78700bc9e0c5c703394efe19c834314514ef63dd9074a77720343f650a38e66428a9dcc04720354ede1a0834313c14ed60ee922aa04b4b6481253b3808e4c329d8c11118a10fce1e7848107e54ebe2ec85d709bd4eb605c93ab8d1620f29d4c5a50ced4dae9b58b54a74f41ac4219088a74b16c433b488580c622129d1c6f70f51226e24a889aa743015c014514d8a2a4532271c71d09c54a5e28e9296a73f4cb43bb539b8e3a4d928b5c52b22d54e5e017819ca7031144889537b8e3a417a9b9c5a100514dbe9bd885e8b23159425b858685ff0bfc2c8819ea60317340cf42ed85560bb2949c0f522b910ee1d8843b221d141e9b786a3096214ec29e84750a0e1e6a887c481221d45ae2b2916aa2ff03d4844c55f211145ae84a8587224f12dc3d050fd89f6154a864c55f20bd40062b284a925261cba224c553089247a24bcc52b0b0d25d6056837c92d720343f048538ab6146c8b5483d8da220f42344847843a18ba274c79d22ad138e24a92de87ef0ce41a18a0a82234e049cc8111020e10d42b393730a56041c21a91e90ace161c27185dd1ee20ea426383bf0a56050c08b85670aee0fda088c17702222f2a1fbd11f0e4e16d47f990fc829b0e1c179411182224e049cc86a90f4205dc08883f7099e4e049cc852b0ace161c25c84b11a862f4c274814d118e420460c9301182905369cc93810a56159c2c38177099e350c5e9847f22fe05345dd43f7a7024e6408886a90f424e049cc81190a56214c199814900d6051407a81770222157428a84cf0ace161c23f84b90962350c26c8841108e211441a8dbb117a13a41fb807b12d60ec41f983cf18ba25d44bc900092d7157428a80f509b2211445e8c4312d625bc800d0c9203e02945aa43f7978a449c1fb8b3090a7214c399938102ee04449cc852b0ace161c35487a10a2a133c25c8d430ea622a430e939707622f12429c17702222f522bacff31b8913a625c84b1188a317c1d8912708774d649cb433b87624e5a088c4cf02ee350c0bb939927021aa43ce855d098a14ac2b3858708fe2f4c5e7865525be04445dd8bc510a64a642118bc882234e049cc852b0ace161c23f86a90f3a05dc2748bcf25be2f4c32a855d0a2a13142ba917f1152400439a811106761d3c5e287b5162e181494c83cd010a106c5e483af084610ec9cb5001a002305296fc55d0762182c1f85001a532306405a92df070e2dea274c17727324e04354879d0aba1454267852b0ace161c23f81191a8613a4199814501ea1364423883117a62f3c32a90ff1f5513a62679399270205dc6a181190aba1314295856717a64e7c800865507062eec0a6875f10a622a47d5842309d203d4306814506964e6a9cfd38127321aa43ce92eb82ee2f3a8bfc1570a2a1874975917f16aa03d49cec37b02d14e6e596929916614e660bb8bcca72f14542ae84d4a72b4b04014539386962c729c8d18b180942ee3a190ba969f0b6c5a7475784d21ff219dc73505ba183419d8756a1fb154c04e90fc87e314741f85091a1220e929c7c73523354e361d88f7ca31b15841bc918ca717158482f5389816602d44ff53018aba121421183b1224e4c0441b53798a5212b42c2470b8e164de41e343f189aa211c30e8dbb11520fc29c0c17727014e1e30684e8a70b19342195383890a1192893c4970846449a9c0c171141d4dfe38e8b70a5db148c2714c0ba5da302a9bec52907a612b420b44dd875613729bdd0110eed4de62ec8284a1cf20bc80890e6a6ef0cf45d652df893a0b4c96f516da576011420b489b8aba182c8b6889b0c3a13ac4549074a6eb159c9b9c52323624cca89ec4ad07a614a489e901ca6e3182c5e2411d814a04729b7c79d22c14db61278e96a6d70ddc5dd53698eba1d7c6184ae795ce052a9b3c33922b94d9639a83390ea54d8e38e8778a6c306fc113535f8aa60274219535d8fde0eda9adc1550aa54d6641d88468473166c11c5357a4ee46c47f953558c0207329a9c5a10b5218a2991c59b26451d162d485b30e8a4b2293ac5b30b5e0eb493a53518b4216a43134431875a10c480f534f8e3a2ffa9a6c61117b116ae2d185ab0c51)) (q (ReplayFast.packedGroup 6 0x4cec078834d0e52228c664cd0f1bfe346209bc6a90a5633240788729026e00e41af808b022e01746ec813d20b904de66486a90a5615ec68c8e47020a04dc3c8850d00ba022a664d43d0d521e7499d840723d233240a8872902c2390472393d706be05dc547860d157d3326295943d080e47a439484ad20ae0ffc354879d2676159c2bd8f71199239046e28e4725de4f5c72186bb1c8a1e2c322935e9ee31ca409b813d1ee20d7c82ec1651a0315ec3c8850d1a020e7c6814f718af634646a14e0f80ae383604b8e09a34e0e440654dff8c1e37ae0bb835e9bb333242bd88ad011604ec02e8d438f2214323a5c59b275100ae354802b0f2638321afcd4317a103e62b3945681e3159ca1e852b23d222cc2038451258900ae01582870a56159ca1e80f11c1e1ca426791e9020e46dc2ee87131bfe03e42288f7081f3376407681251a9e426c0a0802d03a203e43e487cd20821f749158deb041607f4704941f1bb903c601586810d521e742958715253a4f5c1af9071071a353c38a929d270e417470080f101ea041409c8ffd0e9503c60788142a0e314ac0158715253a0d7c9c3905d1c0224fc662813d071a0d3488c80811fe6057c6e2505d86720e3497d474b8d020a1c97d834d0e6a07443a58deb058e48ac3f287d91c0a377410b93e91c121aec7054e058b964e5a3a5c333041638243a581771572456c56040f1850e049408c92fb0672380409c813b069a37641c38d4f01e207440168dff28261f243e690410fba48aca108deb03fa37721afc35f022a517a662c18f03220b1a1afcffd28bd00ae66286a90f3a14ac2b3943d0af600ac0ab815f07121da42a98e03205605a4935913b0e52041408090711c1e517c223809d198a4e1c1cf8e0120ba143423584dd097900ae66286a90f3a14ac2b3943d0af6517408c874124e63ff428687930f1a38341af87292116383c9bf93d70d16517c9c3802b02ee03ee38e8ab880570464662812517e60f6c235855302aa3fcc80f802b1bb205140a18319007e00f46ff8e051bba173407d545f97a2516e0bb8abea7af302c604537f831e06446f582971be5422e3948e0f16ee2de69bf8b7886bf04643ac908b020e04241a593d70285057e1b886a9287a159c295815f06be516c1be545da8b23ff41c9545b82ca33142bd80a90f2251647fe8145028614341c9834b11460ffc0455459823204541c952ef88aa0a0a0afccc528aa058c0b2857b014a02b413680a925de0b1c3c68791071a063c89d94570c0205140a1820902bd515e0899070a5df15ec3c592eea8ab0e1c1be446d8c8a11b4219435f9c060dec3b485670af6055c66285530d521e74a1e852b06be37cc0b28447050643e46ec90df1c161ca402280431c1e38146ee84d304ae2d62a29c101020a04f4042807b269200a4218842d0979514637d82f0a64f05b49934ae782ae0da45734fd3a8a23f4c7c086bb1f0551467c28f8b0d8e3e428c3d4512312461c76c54519cea3a441298e64a63f4c7c7de544f9f321d347c7469b8d36446a925c20b2495513601685bf07da134c1db93cf0c31511e09e9446a89700bc91387af1f890d7e0ab835f15cd512613891d2a88f00ec10d8e52a88b0a4434b5443822a4a1a458c691016e22c43c348c5906a40ec46284eb0f0d2db632e865516d95106a0392d0a19f433c2dc543f841a022aa1ec52b0a2d50ee08b807d1fe150e67ca8e9704ae3be2a1bd18121720332818c7931a35215e1d3885690031da41be478f856246542398583234e1acc25e878f00bd165e81888208b1f163c2cb8801033d50d63c982c50d6550ce15a85fb208d4d7621c83e9076916062e3803326ba1602a18c6f90bf218ba401c4f90646057a17fc7f3202e200c17f542f8c6e08da0e6c4132155057e0af81cd00ca14329aec7df09a64d72a0bc40b282d48be917819ca0bb0c842858791073741741cd542d864208841a6400f802e003c043542b8d7e48daa14c6bd246d509e1929242a84b04fc209808ca847103431754218b9600cc0ce541f8b860672a0ec1d50339506e3f687f5283306dc0028234a82f174c3165415a51e4d64232482d905a110288ec057234d10f6417843c915b051488e8140914715ec3a088ac8e43046408385270ad605446d1816f06320e2c0a1810900ae056207dc0ed09a61c3407d88a30e41271e0be89c6a82703b407b5411a55a2ac40bc8bcca81f36d41f68f7ea81b008c00a80aea817008400980aea81300dc3ec881b033619641da54078032007c06652a78d861b247df448389064a9a078c30110ea03c40a154058c5219d420d86410c7e14042a95403a07e41342ea841aa803027c1254d798a2a146c5fb449f8a36182c24f8d790e9d4dce0c6937320994ffe01e81aa83632ecc5b981b116394cae04f824296334cac58c861117b54b9e9738f470d823cfa973c6c50d863eb2084c52702124b9a21ec3b108794ff62de85ed07de1b1c30b53fb8b8221b49fcc3b527ef206c3f253f58b9a4cfe3ec819c82b3025c0438029267e0564960511f8c960922282c1410292041427f8505022e447a9f9c57d02a244ea233c8352076119a9f8c47508f20f6c06453ef80a20a3c0db53ed89a62f8a896c60122594c661fb8bb6848b192c1224a63a632298a396c4c709961cb2233c46908ce13ac87041c7863a071a9f5c3ed0769) (ReplayFast.packedGroup 6 0x15d605694508a0b02b417a4301a70e2f4c1808bac886704540b743dd816e4eaa180c2c90e6a2f145e4860b0e9e22bc6dd8817112e1b4c3688b170cae1a2c5aa82e316dd04e628a851d01f230ea015c139005624dc180402b827200ac354879d0afe415c1ee843197a2058e0b18bc6879b31340888adc860304e401586a90f3a0f3418043dd87222f3c1698b6e879b2f3c05682d916a90c0609c86a90f3a14ac2b3943d097a057c5e88139178e15fc09c816382222ac20afc57b02a204540b780bd0f221e3499380c32592133480f80290072050a09cc02b05be00ac354879d02720e441678b7482731aa43ce8177157903c60bb890481032a4459c8111165d019e44a8b5505aa0b6459b402ba87a15ec07c83011632020401580671c1a03c4223809d086616c480f40f1810205940b0810501ea14ac2bd80f906021aa41af80f10f3a159ca1e878d0aa60f3427d8ffd1a020d2c4d84067805602040b281610202041407a852b0af603e41808b190d520d7c3ce93d701e2159ca1e811700f605241a5806702723ff46f587648273018c3c481770eca40c41c88d1716362de43458bf30e3a2fb2033c07b022e05241a5854700cd00ae040816502c20404082852b0af603e41808b190d5203c42b3943d0272045c03d81490696019c078852b027201ec08b8149069615ec07c8301010203d41af8cb102ee034c3b280c3005504e62bd852b01f20c04a1e84ad010203d458c86a906be1e74078856702be470480f8431012e058c1a581391ffa26c20b1c78d0a09057e2bd813d28a64d2480f87930f1a025c23e84fb01310206295857b01f20c0458c86a90f3a4f5c39480f10ace50f488c815f028605140408085042a08840b185b507ba12a4868867b015e502c2f18155013a05a4400809909f6132c35343dd8f3a159c25e84470af61e4c3c8878d07ba154c27d85748b6b50f404b80af095238220b1c52b02be05140788143044202142bd80f906021aa43ce93d70ace50f405684bd04da058c237847308e215d42a58d428aeb05a43c492ef1a1e345c35d8d1284db055c9ce416382be3ff4078852b02861aa42bd80f9060205141a582090102446458c879307260b1c662826d0ae9057e354878d022a13fc29580f1223215ec07c830116321aa41af879d27ae159c04c815f010202a4055867b02c605a41be83870b6a032401545b596ae0d6e0698d9482c702ac054815702c62d5c6cb8f2682bf044c29591190ace4b54a2b85a3031a16c40af9349027647020afc4ff0ace0264a1e9057095a02bc33a815f02c60a1207cc567287a14ac8f49277020e4a748d891b708a24cc42da871101f21d62180c0f10d5214ac2b3872919920d6c49981611b3a0c02499c52b0e520d6c3548567199224cc68c80f10f3a50f42bd8dc5020a1e342a983cd28a60522499c0f10d521e74295857b02ca050488c814501020214089934901f200a4052880086b714ac35485670e52332468c80f10f3a50f42bd834b060224cc0b292ef2232312409b8f4f0f1a02642a98d0906fa0e241ad8359070e3b9496080c900560a645a98e6f031a4992684c57b1a32159c354878d013250f4295879d25de3d2c0b28e4701e244640e8824d04da09f47728e810066171c7e287d7100e1fec015846f1c1131262bd80ad088e20042a949338a561aa407887290ace33241a583011a3250f46e28105020204e4033446b9892044456d40678af61e4c3c8878d0a1a02642a9844708d610cc9c2859d0b4a16c42d68029060a019c031876d058e5172180c52b02a2055c0a9816102c60c0488c8f2b1e2634246cb92d51fe63b941ab89329b2f02a496b8177155d34260ab93c917a602a49b54cc9803a0054664815111f605dc9e44cc98af61e3489d4b1b97e21a2c5bb4b19927e25224d8c1770ecb2ab48df8ac1157e4d9c55c446d82ee241a09bc57b0f160264236855281e303c4354879d0a56159ca1e857b2136041409b834d029205840b2878d079b13fc89d94570aa6168c0c681910b62111c33a828521bd057e27f913b28ae02642a985b1086504de29580f1213604040828137031a406c0af9403014a13720afc6a90a5603c484d8105026e406c0d581070e5204043ce943d014a4dcc056838f097a0f6c66489b0826f1aa43ce81370a5603c408c81492136041ca1e876513621e74394862f02c20f347a28e8102be365a1e6c5670f3a4f5c1c783cd0eca18bc23f857b28be2c643c6831d071a154c43d8b7908d62a3c9d68b1a8ecb18bc6678cb11a1e057e58c81f1164104de29586a901e2426c0838729020a1e742b3943d20ae04dc0b0838f02be34641af85f982ee160656080fb157d057e9398741023215ec4d890bb0bf20fe41eb815f0042029404c867b0bc61d920afd0c3015e168c0c89405050904de29580f102ca426a078c6a90f3a14aca1e933b026e03d407883df07fe101c82b84ad0ad21ca46ff8dc51c1e06940af92ef1c8204643a089b11a1234646678d1327ae4fb432c85809c831ca407a92b1069a04547208aad15822afc55c8a8f157a2ac419a871d1ed939060bb80b5179137fe295813701ea50f4078808300fa0ffc2bd854b0aa205444d892b1279205dc6ecc8f911f603e24d8c57b136122b663183b11881228e08b88aa81e34ad401c943d0116045c7fe813701ea14ac45686a90f3a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee08a8ffd071602ec0608ac7a03e4ac254dcffd0afa00740118745071603324d8d43d136212c445749b19322209c29581151ffa02c44578bdf17e616441e78a9b17d126466068827a87a11fc2b3852b022a3ff405888af0b2212c425c92e913222b1c41383331b4603d49d389b117cd2b1ea1e847f0ace22bc2958591096212e408a92e9132200ac7fe80b1181e2fd45f58be1079e2a6e2118a9b26b24e0a4c8cbcb17f626445f14827a87a22bc25c882717ba2b1628a88c2904f157c29581150ace22bc2c8943d09724ba4258847f1ffa02c428988c317ce2fc44d883b101ea050c035882691871c7439988c2955b05442be84c927e60d7493a4a9f8d7e1b2469f415980ae00e40ac4a9b8ace00ac29583b10a2a157421a81151ffa4a3c19d80f50e3a368c0a1806b00724ad404b8827069602bc1368395018e2fca4c8ca9b0ac22fb45eb83cf084614744c88bff0eba1ccc877869116e23f34452837502222ef41c28ab8932310d40158bf72396217c430901110ce26449b28bbd07062ec254dc5610e3a2fb45eb8423079e05dc07d81151ffa02c423288351076217446591f320d6462c015934e93632fec5f88bdd079e108ca0a4991a71643245f1494ba3e61a4442e883520764384944494786863d9249ec48b21a924ce28e871d22c522be354802b0f41225e23986b2900317049f547658bde18e414b94188e23410440380d10b262082369c6d31cba07946e046d3832a07c46e046ab836e483430a46a79c46355c1f68e208c1f3bec1f68d828aeb1a44399907c8a0b3e5c77c82971d950d062af83018e3a42120afc38106ca4a342a9414d810a3fc207cc11721d90206809864301420922015c05f010200ac354879d0a56159ca1e857b029a057c25980f917ba2fec2898301181a157c5e0905f02ee230455f884902a2136407a834082bf017c0408be728b6017c2958c0d128e1aa43ce8c0900560b242b3943d07120e441c7815f28ba2ddc3698bf086030e24a2d414d860214ac38a929d0d521e749eb805f00560b242b3943d029a2afc08a83911ffa02c44a38be7181a2ddc0af92dd17e10c0602f808128b650f435483010055008600d80210199017e2ba81510aa2017c0a6802b0d521e74295857b015605846ec85048aeb14ac354943d0ace1e74015805f068202040a685750722041c07a838d0ec90d06282816909fe312202fc14d00be0d041c48ab48683183c2bd80f90681183e0a6805f01020ce455a838f175d0d061a0805f010200ac164860f06ea2f8c38e855f2122417a307c341029a017c01586a9287a14ac5678c3507220e3c8028c130bc6183639a92928683017c5f4414d82ee020202fc57b01f21aa42bf8111086a0204015943d0f3a14ac2b3805f095a05343948341200a18bc1c880fb0c1e1a9c08283c50c191a9e07d843521364344306cfa3079b2acc1d88ab886830d04a2883cd04da51640a1821b0289178e08a8da30436050a1e6c729086a11fc2bd80f5020a0f1430683cd022a057c7fe878d264e168c2d88675127a1c746a28d370caa0ec44c843cd8bc60f32306c101020a04643a0927306960cc40a4807b248d178e1858764868310d423f839105c60e341e68a9f06720d0407a876486830b8c33d86ab07221c441a0821b055a426423e854f28aa05a21a0ca9b1ed10536a1e805f0d5215fc088852b0ace252c0af8ac080bf1aa42bf8111086a0204015879d0a5650f425e85e3029a0c2c19c87350c1a1a9c9588bfd020a03d421a857b06821d945f9838907223ff443a8bc30f261e445bc868b02ca44a48d3805f19f634b41ab8d1e8d4f1aa4a1e879d0102178c0a6860d0e6a0ce423f846b0d5250f43ce802b010215fc08885e3029a183421a84bd06160b2495880f50d4e1d945f683911ffa2de4369c0b125b91a9e32a833905922ae41c492e106ea2ef2306c73506720c2c21a84bd18164ac407a8bf90683157487a414d829a1aa43ce8341071e2ed21a0c14d0d521e742bf811115790536354879d005602042f1857f02220b240a6834115720e447fe838f16fa02c496e8c2486832bec1c78c26829b15fc088814d15820e3c5dc414d8a2a1aa43ce80810bc610d4a1e84bd0caa1c740a68389071e4ac407a8ff70ebe2eaa0a6c71d0d521e740158081086a50f425e857f02222ab48a8814d151e2abc1a088b92505178e2bf8111022a04645568115287a15fc088847f157a2ae439a8339022a2b04235c55d0caa453438e90e711510f365638ac515962b2438e92de810315ec07c808117a104e61c792b0810315fc29586a9287a1e74015813920ae12b423585b50e52178c08880812562045455840818af604643a091510286401499d83ff072214341e680810c1a35022f1c13920ae2f1a235c5b508fe03d40838bd1178e2f4c08885e3084611aa2f1cc5915b2315432a83891f561d7c616446b859211ac08a83911ffa2dbc05892dd179d11ae1e6846b0caa14548bc41398a561aa4a1e879d0ace04e425e893702be2f3c29585670d521e74a1e847f0bc615fc36985b50d4e11ac96f8bc68e2318bc10e821f02811b4e61b811115a91a9e2bd80f88bc716d46278c7118ee310432a9125253e318a09cc13917a114160a18145043614122dac715253a0d7a180c3910ae904e6354879d287a12a4015857b02722f3c23f8301071a) (ReplayFast.packedGroup 6 0x2b1e26684c70a964b42556c03b021926c602483c4932312bc88d4941808205a2467c17d13e923362b3858a9163173c36a867686b30d641814863a7e2033a42bc4511b6d214e2e990f2904f0aac914434986160d2240fc131005a01e23e3c50d064a4d523acc5e70c2e21c4820829710d91ce642c86968e431bec3d445b583ca16d238dd04110f21f149138619067a01e22dac5ed07da00c42e293fb10da1964907441f806a107a1e8d03d006a134c1e8457580b204ec0434555843600e40c7805b227e04ec09f935506360c9496092c9005114ce0ec85ed00a24842298c407076e022227bc20720e5139e076925889bb4fd443944d98bda1aaa26bc03d1cbd119e01f912e884f18648cb807887a3207c07f43c187be02221dbd2c5078906c62e683b700e344c40cd400b80e2002a084c039011104160be80831431039e843850c81071d640848083179902ee1e7848b08d1020e0848759017625144a181151ffa0404082910d020e020c0d88bd901ce11fc1e08c07012e14b45b98bef1286033426e8057287610741998605180635e42ba43c181761d64084810701ea0f02073c1090eb230143ac808302122fbc27b83d109d6139c0d880bb128a250c08a8ffd020204148868b73059e041c5fb894101ea02c42af8531180e1a443ae846711621f1c4208423084e135c26c85c90e36215c01880e68a631d6405d810702122fdc27581b117b2045407a838f176614c48ae8c028a630ccc19a8ff1010a2c7227bc1090eb202ec08a8ffd020e2fdc0418bef01ea02c42988469106e187427b8c048a631d6408481151ffa020c5f78945017604040828943221a2dcc08380f50d22301c1e0c38f17660f0460241b182121d6405d8945128604547fe8101020a44345b9810701062fbc07a80b1079e122c0d88bbf180a1d7c24f8c07071e2ecc1e0c53111520f02298cbf70c3a13de8448c02893f1a447e741b187120e046038bb30d221ce487b846882730ce41d241098176041c3ac81390212123c81a8183017603d442f861d0b6a45f20afc42325ed0426041810882734adc5e540bb81061d6408a8ffd016204e45e48bcd17a224dc49c81b108762f1405d815e8877146c243843b23f620d441d885d119615bc2988780836304547fe80b10272020c5e48759179a26445ea838f25622f140d8883510ba121c8f88bd283634a144138bc68273020c3ac81151ffa02c409c839107160e1495881b10306301a0d8c183036110ee28d87330a6614bc45241b197de300c5ec8bb3177e122c1e783392052232c467883b102a1194948842316b602b45f241398eb2020c08a8ffd0272469c02b81430a4e4ada09cc49f0272020c3ac8151087605a41b88183036110ee2b68183099e2fbc6018b7317ca4e445ec86910875127e041811502be3ff20d8cc03068230120afc84f234d04e60c18759180e05443ac8c03022a0e3c9588bd917661cd419c815f02d23ff404b838916e6020c5f7857d059e122c09c91a7001a015c88c8527258605440d88c49097506c64138bf717b22f940579113076209dc797415f8a3a15542b6856b17ca30148478bf682734ac45ec8c03069a48ec58e81b1216a13dc75e86111d6650c475f410983062f22041c759022a3ff40a880c701f202f409c877f010604244a289431766407c39c8c050eba418446388c92022219c1ca8bcd02be2f948c68b5b06f640ac1e0cc031af2462c9b24109810604240c1849e82bf04547fe80bd01f205442be856d085246840af8aad01564e52084c11502a215f42b58107253a47a408492b10782401a24fc853010604e408a8ffd017a03e45d6893917a22f2c39c901f0a36155c9588bc517a6128497a40838eb2127c04181831285020e4318381027204547fe80bd01f21d640a888cd128a2efc80f87631b46050c601833306960c649c98721258235e401490a301064d32466c183093d218e24f81151ffa02f407c875910c6407c0c1894490c7127c3ac88630306300a431c527093e0e0409c875903062fdc431882717c9218e3ac8381177e4a6c6024827815a0df48d0449f870204e43ac8bcd17761d8c5e88781119a218c24f85270a5a2f2c5e284a12069127e09c8759179a04547fe80bd01f224e449b901f17a2146c1c08bbb0ec605446d1814306660d2c18c90a3162e4b04308802901062f1209cc13917aa0e3c09c849f022a3ff441380bd01f224dc563499187122f5209cc49f022a3ff441380bd01f21d640c18943180e407c09c449f904e1d6424f894310a7060c49b48278eb2204e4a28753830624e224fc827071e0e2408a8ffd017a03e480f849f0ea60e3c3ac88130ab61ea40c18bc5175a2f442da851909421cd442983331b4613d42938bcb2272124c5e3449f871e0e2408a8ffd017a03e480f8753093e204e0c18bd2893f0e241c78753093e060c5e8449f87120e3c3a9855b02a2060c5dd9387178a2eb43af84a10e6a47c4429849f10be0ccc5e7901109ee1a8c3bc879b06e242f23a9c1151ffa031c3ac8bd916e62f345df8bb31806301428e82cf06ea1cd419c83a51026219c3a98715253a462a413c759180e060c5ea47598056209c608852b0eb2164445747598eb226c441385670a5604549748bfc8eb326c44c8943d0ace04547fe80b1217e415c94c875917f22f8c2418bec936326c4564d0bf115d)) (q (ReplayFast.packedGroup 6 0x17a49fd3b7278924ee01b83b892731e1c83c80ba926b0444561490d826201e2485c56d0ad6412a484c5cd233a066a483c05b104d241624b84a30cc50b0e16192089203171c7e248ff8516024492048fb9d0e079472c48e99c923d4a470c8e111d239e40ef8e9c91d307640e98f3891c33b3475b81eb1cb9237e27f816e91bb473453c849d14b5230e24d849714a5204e2e392028eb704b471f415f890a057a3a2c2bd2425149e097834685c30b8481381b489132bdc57f871d15f911a65708adb0e3a2b7a1f1c8e9137106067d68fb10d763eca078c1111339017e078805f02d611a449d85b30046168400e818107c6261c4bf8c0924fa1da4392897b0e3a04440658973016a38e43d084b7287a38a4244848b12dd03c6078893487c705dc02f418182f2017e234805f01e20f8c46f85210302257c47d81510ace4fcc3ad89570686149c1c7896524fa253c4ae873522b6157c38e914d01ea454a293c0f107c623ec0c08c7112bd0f8e1f1818112890f8e47d83810a4e13e41f1912b18121da43d043e38e8a24ec234805f0a4e13e42b88591075216cc2d0801d091249dc4b7872512f623844c38951134a042438e83e31b791d1602f834f08d2017c605852709f21d1446187a11025230e93e8591002a008c2b380af002a009c086826c902716cc2d091cf0e4a24fc7b9474586860ce446e452791f6008c00e8385019a4a1a02fc8fb0afa045402f88130a4e14ac4804527902623ec02f8115030215f4234897f13760e044aa87450672143c29389a9118626e2409c8fb0712017e47d818108d203c402f895e88771cd4087884c830323ec07888ff12ae060407888fb11fe255c234851b12760ea408a91e91ffa25740588557102625648f9843b10c2259c433838f12ca4e6c4a74813902623ea47fc46912760e2447f818313121ccc4c3855b24ee14944b7894b120924061c0874491ff060c23489010b661684392857f07121e8c4bd89870e3a23fc482c385123524061c48183131123fe49d85af0b520a1c34886b71f852346468898c8303060446f48fd83ea07bc6b248ed923e0ec448e48eb89a6393a474c71d1351239e474871d11e5236e4d5871d137d234638e899690533bd4771825b1cd9205e7778edd04b6399a2c4c0ad0ced03c649c80f10ea605dc0be8589120623ac409cc350a5a205a2c4c0f10ace162440987a101e2415c49c817d08d2204c0bb802b11a223cc47388ed24fa30d41ba85610caa23a458d88dc902f008c00e857d022a3ff4482874488db11b49bd456f86ea157c28a875f091b1c746804489875200541d5801d0a52332425c8d3688db22e48a64469927211a40c189b688d324e423488f10056300c236446982fa24e2078c9490b661684078893910261ea4234872526a212246b989b924f626a2244c5b30b4203c449d893910261ea423484890e4a4d4424689970c162c647de448d927624e440980f108d212242468c850ab615bc42f90111632417a244c993137a26cc4df89ab090e40d438e8bf910bd11a62b5846924f2236a234c181128903c62bb83550992159c47f80f102a249d2078c813127203c447f893b102e26544e18907079e12246128687119620ec05a8468902f23fc49d890111fa243486b86871192232c414883b102e2ec2480c177127123fe49c88ff0056238c4ca852124fa265c4c681730e3a432447e88bd071e219c9b2895291ff204c49c85670046007447f93f3120224161c880cc92033ff427c878d225523fe0158015003a02249a8893b0b66008c2d080cb24fa1c9447f8173120e242c482890100ea182c38e8dcc91ff16cc2d0872526a223cc47888d111da23a405a8d7b0e3a38c2409c9391276008c00e881311fe2424065802b0f3a16cc2d0927d0e4a05f447988f111d2234438e80b51c7124263ce8023003a44ac27c8c2691ff159c1aa85af0b6649f43b793f31a8611b42b385b306aa16bc3b793f30afe00540138023003a23fc4d18111121123fe2b385b306aa16bc3b793f302ee23fc486929b1201350e2b385b306aa16bc3b793f3096e50f40be817711a12a6e6e393e080bf14ac02f8a9a9a833be479682531f2934fe0be88ea9a6f021c20b4c278722309a68cc71d12f53426270918524fd34063bc901121492ec6248851d0c160f3c5d84cc987520eac29484b927a1331616180cc892714442494c718b5e16cc3b7856727e5312634880b71ab530d60908023003a0e2c613c0cd1ff930963b186870f05304e1d483ad181b15b422e4c0b8ed230262bb856702ae44ea603c157072d300e2958a9b822a2a6a5fcd01121912fde10c93fe97eb190c9024bf198be1a2c5c9427184e24112337c66f25f12fbe154904697db20343fa4be9a05a41925f0c5bf07da107a5e0c26509ad2ef610a930c876f11441db4bb984ea47da5d8d10921392ebe6c68bab81b2354a232c097268e469a1f9c3cf0762108c1f990a108c921be0c385ef10dd2df66b481dd1cb52de6465883b221d2dde19b833913e92dd61e784890d0e46e486d4b718aa6111c86f45078f3a141a3c2d03b106a1a1c248878496af0ac417848c5918a22da416c75d0ac2195424e84230d0e23144164b53897219fa59bd3e713dd2c6e19c85150e3a4e3a58bc7af240526c64d890d102812bee824912c959f0a8c9954acb8822130a400c0311001) (ReplayFast.packedGroup 6 0x106c3a683ed18810cae0c58cdf017233ec4648caf125604bc6778b2119f233fc37293e319ee0cac34186c719ea270c29346838316337c05c8cfb119232bc01781ed032e1f843db85c71626164c330432b925613ec0978cef1642062c66f80b919f6232465781ed19fe1b949f18cf7005e065c3f087b70fbe1fbc67c84c709e21dcc67e86831626163421a832b19e6106c1f68c3e8d07131c363865519ea2004679845106550c263c986b2817324ac2a384fb0d020c240b58cff0d0602e48028475019d02e634183090d0224ac0978cef0316337c2a384fb198611f43428cf70bf648cc65781ed01711a1627d85470d0211f46618683061224ac0978cef03de02e61cf80b88d0733fc495818b19be0744102820719ee179c58986c10d7633d43418cf8861333fc0c58cdf09f6151c340830908fa1fc467b85e703de11d44959005040a2c4c35d8cf9125613ec2a384750d0709eca2843098d1a24ac3418cff0d0a32bc0f6830916962c54347868b16a22c4c37b8cf686131a1465781ed0d0633fc495818b19be0c2467b86f724b60e3c5468a950d162a62184c685195e07b4017868d19fe24ac0978cef030a170c2f38b13283e1f5c3f0885b06111a16346868319fe24ac0978cef0316337c02d9233246217ec67b81ef0d0a0e3c1cf8a908d0b2d2c58a868b16a21bec67a8461234e330a341ccff0316337c1038cf703a20814657802f283e1f8442d87d70bce170c346892b025e33bc0c28b1306130e7c2f384cb099a24143428b8712322a9c3418599071e0e245bd8309161e2e02342c4cb099a1a14345897715b216641c7838918320c246168b0f85f233aa482c5e71726317c3458c750c2e1bec1f78cf48d1b1a04495812f19de062c66f83330a8e13ec27f84f119fe1a3423a86fb200a0e7c1028caf029204cc4fe868914911a3667f892b025e33bc0c58cdf161e33dc0f785e70d1a24143438b49040a0e7c5844b4983de2c4e2e184c716252416495812f19de0e7c5c3468d961e33dc2f381ef0b86062c66f84c70d221a343448905040a2c4e657802f283e1f8442d86150c2e1d341ef83ed19fa4444679490583de170c0978cef16921bec3788cf5164233e41e587e10f6e216c4828616961f24ac0c58cdf0bf6081c37b9233195e07b45878b129257062c1538cde921f1044959482b87be0fb41f78cf3270233d21a3c18b19be469406a8cfb0586330a097c165198e04bc0b28333216a0d1a396ccf7209e33f21a3c18b19be0d1c6578165198e131c50b872d040a27840f78cf723ea33cc26982fb19f91cb60c58cdf068e32bc02d818f0992133467381e713c20834396892b19f2097401c924713dd0d1e0b28cc70316337c19984c709fe13c403581ed0262051c4f08a17068e33f42698cf30e5a081c673804510ae0cc2396ccfd19ee1d3450e434789e2059419984ff00d6051c663813103da27840c58cdf032a0d1c293c0d319850d1e035818f0992133427d84f100c2025c014804519e60d1c3f88cf708360fb450843478996131c415822a85f71744396418b83160c3467584cb06162ec20c5cbbd0fae1f5482081d5066606541a38cef05f6149c0c58caf244e17bc67d859519ce09dc37082f08b2b037c657433181c633d20c5c5270662339c48781b50366165400380510316330c67581931745243e1478291198633ec02b91a708e6039467a4527850e06d40d985ef00a233ec1628cc2866309dc10f82eb050e0abc0da85ef19f50bee0d7854b0a9213f427f853919ee17b48629227036a01340038051195e0a1c6618097174603340c9833119d6243c17d822506aa09dc1ca940b21fa0bc21a3cbbd0fba202c0ea84c7099a0e7c2938347198e04948ac4527873e149a612c033181305946634bbd83aa131c5de8c038b76172c3968cfc97f3414467c4bbda83a0f2c01b803319e6331c8288b2102ca33ba5d8c4cd06092e8e01c84c9099a025c9d04b2184c2095467c44f389e213ca58dc1d7126317bc90e892fa7761a5a496c6fb098524ae2eb872c92530cfc590492189421294640491f898e4c1a48eced51f7a07946eb491b8a26420a483c49d094a31fa064c019003e0322476c5ef289508ce31c82970465235e31c8297245632ec11a436786d20d9a464c205120d1dd616782df17451d3e3a789288a37156c28d904321b90cee38e833a8e9f017c1d583ad11ae12c423a86810a0e24c42d0867f125a24bc49087330eba437428a871d0abe231c464861d2022219c26a87750e9e19443028953227a23b246bc05f1252247448f84a90aca161c295891b02fa235a48ec9291256017c497892d0ace49f494c892109c6247257fc3ed1b8524a6494818312352bf657e898105a6246a57ec2df059e24aa57bc6ed2629270e04b847300c233124dfc6e72329200e2858802937700c49fd49a58b9a50224a4c2d31291242601b890882bf15840af41b1806e06c24c6c5c526b9124e2ac84929277173449d48ff84a623fa135c26b20c522c60f68e048d3718f4458435986320d62217c42f0d3517261109424883f172420f420b8416497235ac2bb0d6925161d6894492cf00f45de496584e647da4afc28123a1028e051938492af028c9974955a3fe017a4a9d0a700bd254616782cd16a9253e15a90470b4a48124a5d36527a9226e28a889a929302dc96e4945a7ba))) (q (q (ReplayFast.packedGroup 6 0x332c0969045031632bc05c8ccb025a4614663802d03a207ec107821319be33b467b804f0bda072c67983ed121a1f0482081b906160c347fa8cea839702e444c8cca825b062c05c8ccb19fa04b40e5820f042633b467b874d265233dc65784fb09e233cc20d83ed17b9072e05c93b9199504b605c8ccb039633b4107812d206633da096ccc70172332c0e58ced041e406467984d3031613fc278814309f613c40c58605083632bc67983ed098e04b452841cb831632bc663802d0172332c26384ff09e20ccc0988147039607440fd821319be33dc02785ed0b7e1d34a268cf30f9e0f7c21341cb831632bc09880b91996131c80c8cf309a627a40f081f919be33dc153926e831702e466591d3017209cc66540ed807a131c266813d021902e626384cd017233b40c580ed0456331a097c6ef0ce903b617d8cc301da036467340ed81da02e4676818b04360bec661803305da33dc0978cdf03b201442e587d90fca1f8c862412f825e0b9405c8ced0316086c3ea40ed81da33f40c580b919da149c66f82a700b6086c26584c70792072a293c0b919da062c10d82fb198600cc1768cf703b217b402885cb0fae41040db828705e513262f693ee8793166c39542fb81da33f40c584cb098e149c39540ed825e093401982ed19ee170c0cf87e110b61f5c820818b017233b40768cf305f6337c1e4821b09910f261768cf70bda07640c5803f0fc2216c3eb9041098e339c9f78cc30a4e0f241ef840701fa1b3467a45278b462e8a264c2ed19ee17b40ec84c9198648749f78cfb19ce1ffc67f44c9831600fc1768cf7098e015c04583df080e03f467a86c717f10bee26484cd031600fc0c7805b0052029409740fd8b8607642f6861681db04bc126803305da33dc2e1819f0fbe1fbc3ee87cd0fae41040c580b919da132c26684d3083e0f7c29381d10412337c07e800701da4314675830b06090bb60c5812f049a02e467684c7044247d467980370b9a0bb466382fb19fa134c0cf87df0fde1ecc20f83df0a4f023409280fe85db062c26380b905da33b2198c54b22050cae1ef808c8317062c67a80e1195d062e1988ce7017233b40c5821d0df218c466180d3195d062e6578cf7090e33dc657802f03e2172c3f0885b0b860cc4673812f0a4e33d41958cfb0bce185c35d818a8a4f32bc01781f10b961f8442d85c30662339c09780b919da035c661827b19f21b1c9fe861719be17941018bee865732bc293833119ce1b9c67b8caf03e20cac3429194866332bc1988caf0b0a03546614585995e1a0c2438cf70b0a1b7c1ef832b08e613022c2ccaf0d06121c06a858519851a0e65781e901aa330c195868319ee1a142c2868d8dbe46522c2ccf7195e00bc0f485cb0fae410405c8ced0b0a33ea342c12f049a1a12341c1e9005e172c06a8cc30fc2216c3eb90410b86488467d89c319be17b443682d30c2d0cae1958683195d1a1621a8451121233ca341c0df19cd16161ac8cdf057e082a1acc29127690cae657802f025e02e4676832b06b2074410e82030b9633dc66f87e10bda216c2c28cf527fa062a2c2ccff005e172c3f0885b0b860cac097827b19f2121c30b86bb01a633ec661847328690cae01786b9065633e42e3858519ee07c42e587e110b633fc37286fb19f633d42f392248b0b14e427886f70df216121acccaf05e60d640f881d719ee337c3f8852686b300bc2e587d720820d6429345cb825e09346018fc486b30a1c15882a919f648ac66f418b84f633e2097c35903a2062c67f812f0a7213c434182f486b302e467685cb005e00cc6578359198d172e67f812f017233b42e58cf70d0a0bd4178821b04060a1c6578cdf10da1f943ec941e8d0b062c67f812f0a7213c4341c6fb0b0d172e10e86f705e9121e263882a86b3131c176c4cd045704f4556418b99fe04bc9d18cf706b21a143478cf50d1a1e8c67c8cff025e1b9467d86350d8e02e467682ed0316172c3bf888904562c8467786830fae1f8442c885b0d26121c30b422b8456062a444c0b919da07440ec81f119be32bc15387d5863a48c2347ccff025e1bec346c7a919fd1a16097868519fd0d660978cff06b21a1637887a885db17b42f38cdf19f6080c37282ec8d075084604435999f2062c602877319de02e4676812f19fe4e8c67b85cb030a132c26387a90f461ae4372877f19f618d42f3835919d61c34342859910aa1f5c44486828d0b26d438e89a68d07062c2e5812f0d2a0a1c17581d1184a0672273c3ed13750cae29c84f10de245120c5ccfd098e1ca2097c4c7025e1ca467e412f99ce02e4676822b04ba33e40c581eb03a607a467b812f19bd062e19585cb031602e467684cb033a1f5c3ea816506fa331c1aa84e706b233aa1a3c4d317f908ae5b084c716be1c745ac418b99de096c1d08b54825f32bc18e92428173062c66f80b9025e339c0c7822b1986037c5d18cae8457035406e8caf19ea065601c805b041a4932097c0b919ce079c0978cef04b6062c66f818f066606541a38285160e1a0c11543478172339c0c58cdf031e0d1c657868397460364661432b898e00dc195434799ee02e4673812f19de096c1998195098e01ac115834707da0cae8288cf2817304bc677839f0316337c05c8cfb119232bc2ff818f0996132427d84f1065618f42dc85cf0bae176467b8cfd19e6) (ReplayFast.packedGroup 6 0x5f44e948ada2e6473c45690c12226329a456ccbb239e43048898f7f022222b265dc171148132be63e84bd1f0d329e6168f7e994b2b5c32a8ae0990b036470f4c759e5a31ce06f8db498e308bc82c4347868e312a626c5bd09b130d62cf8d5e891b1ccc3ae848c985b491456b4a5d948a1c7452546598cb22a0c32e8a5c8cb3195c32c8a60984f42bc19d4c25984a195c32c8c50984b31cc32e8c4c981319748924b8d80ea01cc5964b87971a1a243438b86971b31643488b8c980b3be43a28f9698071a4424280b725492ff605b833e97f71ca47cc42d199260b445cb42fd9f2e0bf470f4bf9805e01e492a843697c318e402785ef052e06dc9dd8694839348f40e4923b0e7e05bc2a8879a977b1d347924bb18e3a1eea368c60b0da12ea68898f9e927b1cd423647bb86721eec9b24421884224f25cec4910c160f725cdc5cd03390fc638e860b09460fc41d7845d0ca24e7a5bac735067211b2368c6870da2224441a903b16e92e4e0bb89ca876f01141db446d8abe11b25c0c5ef28892dee4bb91b48b0b16f42c24b798abe4dea14cc6c105312b1e29c8ac6900713fc4014b7783ca4ff2036c3ab00d910de0178436931b00c44c641c780c2071a42bc04510ad10be257842e887b157421e4b6d814a19ea3c7c6e70f1d137601984dc8eb307943ac49338af24c9a21dc521087514ce2e1853285330a6491a46d380d61b4a240c4811265149e2f38526964b0d0c4e54af388c20a6c4984aa997362aa405b8af2860f0c1c31347438d222c921ecc5790e860f6219fc423067d01b62d085b300d911f61d583ad08f90cfe24090d4866b0cfc19a4b2196422db45b04b4f85be2d3a5b2c6e71f0d2d7e3b590ce96a31a445bc91fc964f131c9d7902e867f0cdc19f8b26962340b433b43f38a2612041f9469d8ae2445a036c69d075a01b402f478585b60b3c58843cd879a2ad2367c4910d0e1e14367467389521cba315c5d30c5519b6339866c9697380c8338ed89693111c2298552968f28ac142433594520cd44f54b298d22121495190dc964b02dc05d43dd879e0f72590cb6d0cb2329a58ad2f1097d2c4e7b0825d1d092c3e3608f2487bb0b4c1ee447d88fa017a57dc69112712ab60af90b123192a6615f9046952b07646ba4a8d81460d9a196c32d065e2bea49dc93b194a1a2c5d4493b8d122e72341c52b0d0501c6038893a9457010c0d549f19b6a3a5c0f88f8e937724fc5db4929927e28744948bd0936b093c77b4817902e26ec12a89b4937726ec74649ed84aa3b6a4f4cd8d04aa35f24f1cef5052637da4ddc81704a239e24daceef049e3c8a4d3d30b134e4db479649a7a2ee0944741497787560eb423a805e92cf461c4b3897704a2097c73549779cfa09647304967a30e46241308ee09257085c819491b8136092248cc55d123524364868e851dd2093c78a490d921a3b5c12d8e62921b09541288e72920b395472b82511cb522264448eb1049e3ad2444c25b04aa3aba34ec6a500be1a7221fc495076210fa415c03d03fe406a3ffc5f70c591f8e10090328fab00f480d47c180ea2a4a3d9c60124651e5e8e786a902191cb605e8fea8d9f2244367472b894a126c5a346ab8a9a1e5c23e468f8d1e07b40f98e7a8d1f3c5c0f48e868d0b1e842c54683822a050a2e5c4a90aca162a2cac55f0eba0d0c399871d21524532264c4c913c6165211bc23716ee2d922cac33f066a28aa2c7c2bd00ae11cc26f45858d7648da293c6bb2199137e04f80cc899313244f289e313d913262648b25067a2ce2264c33713c62ca2243c473097910de2e181f11f89109e022890a8283407c0a0431f863e14321e4c54d0a7a44dc2c3439d8bda165a17dc2fb1aed0d1e32a8c68861b00640088145086e0502183c5d30ba2137a182c01101150bfe02885ed051e1aaa17dc2fb1d890bf617e8eca85f707c472d42ed8caa4cb494142e185724caa076c29101d908de1a18b7713e1051e14881468457077c26441e188e61b8ca1a41cb8bce16fc0fa874d20b506d62ff82c1039d062e0ff9232828f076c18680ed8bde06d205cc58f05fe08da023c28d244500b605c8ccb005a2fdc05c8ccb005a00f4076827d230633f40238cf319ee131c0d28165042a331c67684d30e9a2fea023c0b9199603b42f0818a805b02e466580ed008e33b40168217034900b667b802d19ce32bc0fb80b9199603b40238ced008609f424381a522ea05943dc9183113207f467c8cc70b7633f46798cdf0d922f842f6812da79e185a023ccaf0172332c27f84f10666011c66381470262072c67b812d090e28420e5c0b919961754076818b808609f43dc40ed99de152c2a484cb099a03b41b7830506160c9c18c8cdf005a339c676839d03b602e4665818d22ea33e412f818b17ee2e8c67b8cc30d9217b414782e0831702e46658043005a339c676839d098e13346578149021a331c0988a0e829313fc278814881db132c266830719d600b467380ed0b2904b626384fb09e2106c20e8451220d03b60168ce719de02e4665917519f2097c021818d17ee2e8c67b8cc30d9203b4676839d03ea04b40ff8cdf0bda0a3c18682e0825b00b46738cf703ea02e4665930d0e5903b667c8cef0172332c263821512ce03b481f8cfd198e33cc3b98346808f131c26684ff09e2011c0a4810c805b02e466582730172)) (q (ReplayFast.packedGroup 6 0x2e344f889e4817b22b405e838b017a0a1c45680f9022a3cb45e6822d018e0b1415c82bf1f2e3be40da8eca845b387c08a81c981b23cb20dac6390bde0b6c16b80e501be506c7c38db510b612ec1ef840708223dfc7c785c12441056e12680ae822b0ab417282e7220a045419a8cf8822b2cd452380731b6a003c83f40bd822a03e44568395017a3cb40da815b0f0a3c7c1a5831d0bc63b2c14882891809056e0da8c6f189630bc17e80e501be3e1c6da80570072469c257808e817b22b407c811505261a8c5b9817d0106296c51b8a7f0ec6056c05e81c905d22b3c309415b8162056c24f8a66817b28dc05e842f095e092c7c38ef901c208b46da864b13e51a8e5b98c6f189630bc3b182fd148e1aac3518c3d19f601d417481408d5702c462b815b093f300c275849e8d4730bc05e842f095e092c7c38ef901c233cc6da864b85d2153601c8e5285fb1d8c0a8902b18c231ac2ae90d7118e40449b18c6c852722b408a81b5a1d20e520a0d0d91b690456456838f115a0e44456815101f2192c08a8f2d0f0a05040da8293059e178a149d02b22263dfc167854c836b3cb431281b50bc60bf477c87bd0e8a1bfa0dac08518e5050670f91051ffa178c08f8293051e3e5c0da8eca822b192c3558141022a12ec7c3815b81c244746da41158c961aac08a85e302fa28dc0ad82e92656184e97e89f282b728a491d90ad13d504561ef81410c961aac3bf81511a620454815852d02b6184c35182e9029a4cac10185048d4748ec28284df069a50ea309c799110e469a0adc2c90d722e5c493892316fe2e7c5cc84851f0e26fc37986f91f2e3e547c785bd0c6a179c34a888b04fe21ac30987190a2a1eea0a0c64b0d561a8c05e80c302b605040be8a5b11863e1c3798a7d1f2a19744f982e9039302344f58a531b6905060a881152056444c7bf854d10fe14140c781c9039e081410185a9028115365cb8b9507622e7a0adc54d124a1d3c2f1811502b51aae70f91051ffa178c284850b0ece1a8c355879a8ecf05f405b8a668c972e2c3258f2d05fa037c06c8ef91b6a387ca00874500ae16947cb81cf05223b2a325cb8b185e192c3b382e9265633da3b3cc1d171648ec8568b348a9b1a8c061888d0a9a08bc3cd85050e7e073a0adc15b0186223480f853b2331192e70f9105016e034c62b8db50d4621fc89f8504892b093417a4347a81e3e3a07cc8ad1a62054407c912b119a159c35484f90a4614a40b4816f2226010404b808f195e121c0578db5018e24cc7cb824d068e0f6477c83950616037c79682f304e609ec16881d11d2e3e542e388ed1d964f8c7c7940f17b50f663259400868f05442b38169008244ac27c816f012e2334057824d0a52121c7cb8d31195e24cc06180c708be1aa40478db50efe0e3c3b394011df218e406f8f2d05e609cc13d82d103a23a5c7ca8be110263b2c3eb81cf10b2179434942d1849a0bcc139827b03a23a5c7ca88130d761f5c7c79041100e4f8c66540f9998e22b416883d918d2324c24a838b0eea3cb417982f1049a03e47c38497190e0d1c8a88f65195a0d0c53c40f987b231a4168849507161dd479682f1049a0bcc26180f907be29e41a38947195912566348395018e44140be8a7887b325f41c583d91f0e12544be899b0eea3cb4179915102fa237224acc7f092a241a4bec2d107b23e1c4cd8395018e44144be499b893a312a1ecc2d107b22f340639105071625f64be93bf02fa28dc5148a7f20da40a21ecc2d102a20e5409080f902de178c8ca8f970d1231bc0be8a7e81f30b441ca8121098634c488280f90a5a02f48ca915121660f64179904706422e9c78f8b8a85a30b44600434783a2087410d820f04063e3c6da8e971d96170c90191a301f90b4616883471f0e2374664817d18950d1e1688391071e178c4cd8347232a280c625434787220b442f1838f098611fc4cd80bd232a280c061834694073e5c2f184c90eea3cb44be93bf1eca08741018f8f0a0a1aec3de8f9492fb05f453d434792fa25fc60e8c6b18da291c39a833d0a420d1c2b0919b08d61c548128c609337130c1e981511c3e05bc35591f91d960a3c14a8f2d10fe3be22f1cb8b02fa280a168c39101f204540ad82d1174a3322168cc4b133626741688c7f203e3cb429685e305e52e9608a815b071e03e40a8902b220a0e44698847f0986465429690b30e621cfc0e78ba7174a2e5a5d3cecb1f2e441428282910322500479685af05e6407c2f14ba597162e945bf8ba7173e0ce42354cc7897e3e1c6638c93090a3272663c4bf1f0e12746634cc9893a3e1a456ccc9115933fe51f807713c91f063e089d100ee271267ec9d3092e27423e0c0730f8102ce67e80b3247133f656c80b7154d33ee0468b8d1b6913262648cf986a23d9267bccf31df1332666486a9217e473c8898f7f19ea33ae6758c2c99eb473c8898f7f0d5205dc0be8cc499e72e2c1168b549993332455d4cef86a63d92676c0d901be387c95a8db494a701dc5294ceb82e2339e52081111495337e1a78f6485fb0a24145828d05f922b64568cdf0d522aea66fc8ad0d523322665c7651d95332666481111fa133260bb8c4a998f12fc64684911f0d31fe2618c7f09463e1a662c9d313ae0ec44e84cc38e3a4b92456d173239e22b40bb90c1194e05f44ee89db13b2275c27189d0994f) (ReplayFast.packedGroup 6 0x17a42f58661109a33548a6812901d603da0d5cf951e5a3a5c12e81ab1f0e0724383839d893624820e4d1ed1efe10e42508908835715fc26184bb1f2a00e47968e9708be06ac1fd81c91c3d06ae35c825d23da1b7c7bf8f97033618d43eb885917023b2c02d943e8347068c02181ab04e60e7428cc1d120350e766da8f9512ca3e3c1398043225202bc77c80970c6e387c1ce8cb91d960a542da84dd91323dfa1cecb0703f60b961ce8eca8417035c7c341ab8346010c6da80bd1e5a082c0e881f703563e3a105c043041609343fe8d4084770934834420b9e5a36d42bf82e501c63cb46da823b07be082c217cf951f1e16f479686c90086025c05782691df218dc2048ecb13863e5c37f92210bce0a3425f887108be1ce2204c2890bda185c42d941a84773cb411d8db487f7471426142e59e5a36d47ca80e31e5a36d4105857f1b6a0b9420683fd07be215c7bf803100861a347cb83fb1d960804a0143fb809e0d643f587c307f50b9610585d50086130c25d868d0d72117c7cb863505ca3b2c100904c85cb0d649dd8b80834736d405e81a3235508ee26184bb2386082e06a8e1e81c7038c7c341a39d2e36d47ca81a304ae3be411d89f103ae07b47658f65053e082a11dcf951d2e068c12b8ef9013609348f58f970b8e36d42bf823b07be0b947c39129008201147288f7f08123e3c26e8678881344a40228f7f07be026c8f58f970df212fc22f82f10c6a0a1c151829f1c3e3b2c58d921d134a1f92172c2571df2093423f82e501ae387a172c09b23d61ec4151864d2236119211dcf950b8e15fc11d8f872252130c02080451ca23dfc26e82e48477026c8f5823b1efe0114894423b84763e5c7ca86bd08fe10e44c68b3f1902208c37e87c52252174c0208e5083473a5c2e38db50afe068c7c386a3102610243eb87e110ae011442c87b710b63e3c8948ef90a320f7c21745198c6e3e1c2bf9007098612ec7cc86b90dce117c7ee8f970ab61dc42f386790c2a1a4c28c874711491a8e74b8db51a6234d40e889f103ae07b437c8ecb1eca12fc26185fb2846200c1e9850d064a0a9c99b442f8cf23e5c4df842e8cf31aec90f45d3840e08747658f65009e207a204cf7f1f0e15fc6da85c703361f8442d82e509860f7c25f83d308123e3c20d852d1f0e15fc0698e1f137e060c0bf8f970d762922204c19b0fbe1f0c01784091d961fc42174409809e0fee0bf807885cb1ae437c86e71f1e3e5c1f6921e83473a5c6da8d311a6a11fc33c8f7f008a1a8c0e889f103ae07b442985d308120fec7658f65257617ec40181a3064a18a499b935505ca498a351c0450b8e36d440987e10f6e0cd624d84a522520cd433146799d2e171c6da802f22662632325c28b0512387c76581ff058518b6126889889af176c13a84d68c2709348e945f38db246522f2c9bf1192387c76585e383b213de38887d703351326126930e893f0f9c1da4337807a015c8e1821901150cd631b8ef88527093433d41dd9f0e3e54383843903b908fe2ec90f284770fbc1f48f8f03bb214c7bf41cf8cf2190c4d341419b6a3a5c4f881d70b9e13dc765411587be087c10284071f1e3b2c7c386c701f902f614986a90ace02f40e7823b20f602346da811503ba0cdc7968335160e05044af89a702ae159c4a0823e866b07a40f981f71d2e3d944958f8e82833e54796828706aa2c1c19a8140866f0cdc37988cc866f0774354856720f602346da8f95066e127c1538eca893f075c0f28e9712ca3e3a19bcdb5160e0cdc77c82571d2e40cc80c8f8f281e2d0432e8b3e866f2c1c14386b9053e0a8c1528ecb1c3e3e5c31a921d12621f9423087d91f0e1be47c785b51efe40649e18e9683bb0b9419b411585261aa40e78567017a08ec83d808d1b6a04541758f2d03ba2c1c119915f12be269a119cd311a6a08cc6a0442f81a6387a0eec1e903ba07dc74b8ecb1f1e17ec2ea862c822b02f414981cf0476045419bcf2d0ace41ec676411584f61aa42b3907b011a04541398db50d523a5c0f68cee822b099c1398f951df20934354856720f602346da83551d2e204c3eb8807285e024470f858b22c204540678381099108ee11d82f5093d08ee19b842f04760a1c1aa827b1df209343548f9510ca1fcc80b90c1049a02346da82731d2e204c31789f0893f019c796442f85e60cde79690c119d90cd612e8e97008608fa0a0cf951e5a3be46a088650fe6405c0a08e9721b2010c6da80af01aa0b6e04b8e1e8283204c0a042338136052a0e7c293017a08cc0e790c105b50c06765863512610bf65928abe85b71aa48e7911319d63dfa168c21104260d1a119c1cf218233d20e7c1d10d52159c0ab912b119a0e2427c85230a520e040b49113250e0e1404b8041011e02bc0e784b1280e04320e7c24d1b6a3dfc1aa8d311a6a12f444b80c308de3e5c1b38ef901be3cb413982d11d2e17340cd87d70fc2201c42d82331d964f8c0e78f8f0bca503c30b4293a82202f41c09411017a0a4c625815718d60b6c815838918c231bc2ae830118d90b6e6358c1d148e0cf466f4293a822020c66f8a19066e2eca02ac5f300aa06da116c22b1d9506d66258c61076230f207ccb4f18d20b7459a40bd81f222b40a880bd225623342b386a9217e13e429184b102d23ff4020808f1b6a510415691aa822b36d437c82e904e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10d42298451088e014c076824d03123502076c5bd1e5a1b2421a80ed1d96077c2f680931df209a40c4c2bb23c903b60ff85ff058248ca029cf7f1f2a3e3c2de8f2d0d9200f46978d331f2e1bfc31a81891d96014c1268d41046603b410a901a81db026c7cb8f2d1d960a447c781df1a6234d47b282b91c3e0bfc4988367289e117c124934b233e34241dd40538522077c0c385e70c6a0e9c2de86c90a4e16141f583e110fa220482088590b3209fc07681b70d2a1cdc3b0861500a644843c04189807a3e54796805b03fe022c04383df006a0456126901a806b16f4293858503ea22047b29021027a00d2075c00517ee31d2071c0570115024e31b8289229e506a002cf2d000a0fea038c637201e23fa02ac55b1f0d00167ca8f2d1d2e09742e38c75015e10d42288f7f006e00147c786c903d6240403887e1099e1edc42d858d0cce185438e8bfa800b3a5c01b8f951e5a09742e38d2f1a6618140ca8ecb03a6240448480710fae1f842899041100e1edca158f9701c63be41428289160e490402a8221000a024c7b240e388fe01ac6978d330136163c70f828f00a24fbc02a81b30be20fd4412884d06261ad47ac40bd88aa02ba04ad40f10024f3c33c40938c6e17143eb87df0fc2410440387ef0f6e06cc920886507721994188830f012602542af875f09dd02be05e80eb031209ec0718039015e025c08a8f8701b6387a08ac18901c600e408a4189a2ea038c0d58f871e5a00e40c480af012e156a0c4c0e303563e1c74b8f2d0072093413780a51df206247c786cd03d6073c1ef81c91efe0ea482885d9121607741168eca83bb07ac14481dc845b063c02d8ff325b205a20eec5c30bda03f4438887320821f640db80011f89073e0f584671efe0f9c0e4418984de3be412691ed1efe06247cb86d5039e07448ed41cf873a0f7c8f681c91efd062601c8d311a6a06241ef8401082607240e881e703a63d9476594270aea14320e4c49b1211062601c818903a2074c045805b1d9506260c487d72082201c3b287fb1d96387c10692b483573a5c79680390afe07243fe8ef903563e5c36c867a839315fc0d18f8f03d611fc328824d04de3be40d58f970db246542618e1f07be101c14580911efe06240d889090fae155c81a880710be08d4417863b088106ae0d18f8f0b8607ac0d583df080e48847bf88730fb206220d5c28d03463e3c36181eb0976119c22f8f7f1fb625ac0c441a38dd62b2a071d17501c5062e2308930822b09ec3798b6d015d038e74b818b1f1e170c4f881151f0e36d4071827b1a6234d40d18419008a176448590df0c7e19f20d1c3ef0afe0e7411f89070db63dfc7cb85e70c2e21cc40d849b1001062e57b80e2822b038c379931481c745d46da8f2d01c636d47968e9703d200bc2bf81151f1e170c0c583df033a170c0f487e110b603549108e1f0be63e5a0c5ce970b8636d479681e909861b647cb823f1efe503c910887110e641043ec819b01aa09344d38e1f17ea0d6476541159d2e3cb42e786eb022a09340e7411590ae3dfc2e6857f0dd6130c1ef847f03d2194490181b112121f5c2ab90352082201c42f80d5105e387c22085f3084a3e5c02383591df23b2c15a915e81d702f40d180eb268200e48948ef91f2a15fc6988d351d2e095c08a818b1f0e06ac7c786c703de07647b28ecb031e232489f805b0dfa25dc09e8ff30aaa02945ae41ab8afe3a5c0c58f8703a200e48948ef904ae171c8f68f7f006e10e40d583df076a1fbc4418334835747b47bf8439007244a477c8637073a4ad435c86e11c3e198c8068f968317074401c8d311a6a062c7c781ef03b23d947658575227e016c09f808b26aa0ffc094c3250a1904567ca803922523be412b85c70afe06ac7c381c91f1e1b1c0ee83df022a1cac37e88c91d9603f44398869066904560d58f87007244a477c825707be04a47bf85c7022a21cc3ec83ca83bb3e3c7c38f95007244a477c863716d60e7417486fd256a23241728e1e835700e48948ef904ae171c31b818b1f1e06ac1ef84071efe17940cd8f970fc2216c33c41ab83163e3c01c91291df2130c3738f970bce06ac95a808b1c3e016c2cb8eca835700e48948ef9040a0ba476580af0b2e0b6a0c5c6f9159503ae0d18f95017a15fc79680eb031606ac1fd4035876a00d472841ab83a200e46988d350eae3be40d58f8f03be07d47658f6500b607362ba808b07fe103c3e341ab8c6e104448784c309764ad402d86b90dbe117c70f8ecb1f2e23fc5f68b8083173e54796857f03163e1c36580390eae3be46a0863703560f7c0e68f8f0e0e16f4204872b03fe3b2a0e6cf871e5a3e548f682191efe1cac21c87030c96123c58686a5168506ae2bf818b1f0e0e7438381dd0432128459f418b9e5a00e43ab8d4103160f7c208842f1909062e01c87571df23cb47ca84c30976117c19b8e1f035623fc7c786ff0fe61a7c3529039031608b20d5c6b90432495c48786df04d2016c7cb8505060103ae79681a31a6234d474b80eb03a2079c0f581d31eca3e3c765805b2486509c19181cd256503ae7ca8f2d1d2e068c05e81ab01d614422adc0dd1c3d144679683fb81ca3e1a094c439121103ae1ef825d0b8e34bc699847f080e10447bf8f8f006e066c0d886c90fba1f8428890350f9a1edc42d885d10c2185c30d88670b26) (ReplayFast.packedGroup 6 0x7940d48ecb001a209a057c00500e2025405784d71b6a10d422c896512be3dfc7c781fb041e0b442e0803110023b2c7b288190fde208c02785ed0e35025602a800500e202bc74b809503a202f46da88c91d9607648ed8f8e81a300e42ba40bd9d2e18f436d806b03ae27c40a08ecb0bea1fc47f49134812b01c402a8005015e02546da80bd1df223247658e9704f603f470f869b1f1e17b40c493f701a103f613d86db16ad025604a80e11f0d02f60388055000a0a948af4095817a01c602a8005015e3e540388f8f012a3a5c13980fd23a636d207ec0951d2e09cc21a80fd1d9606cc0d58f86836703b477c843508a23dfc27382950316387a0d5cb7710e6206c40084dc83170ac437382f081fb0aac0fd82c31c3e035c5b282ee812b03b477c8637086a095c04a8db511923b2c0ec88c91d9617b40768ef904ae18dc2de85971c3e0ac402b91a708e63e1c36386631102405c1e540958b7a10d421b87df0fc21fbc3db88010cc63dfc36384511f0d01c602a8005015e01c476585f50dc23e544b28e9701da3be431b825701fa07440eb8db50356387c41087f3012a062c7bf4095806e02520d5c6e10c6103f64b28e9701da3be412b85f50dc203f470f87110fae204c0cd8db51efe087c0c5c40b0c5503f637082b101fa3e1c0708db5025b087c17940fd8562259474b85f50dc210d422884731efe1ac4484859d163d03b61528649012501c602a80050dc202bc1558207015a0bba02ac005015e3e5c02a807109ae36d40768f8f01fa3b2c0f285e71b6a10d422a84591f0e3dfca0786c10b8204b440040fd800a015403881fb12bd03b60028055177201c602a8f97015e3a5c0388f8f01da3b2c22a845903123e1c7bf87ef0d820f9c43c80fc8313170c21a845508b23e1c7bf8037093d03b67cb80711f1e179c74b85c300aa0014057843503123be422a84591f0e3dfc360803707ce0ed440c87ef10b221e414c86171c3e03b44f8418983160152038ce9700e201547cb8005015e10d43768cbd1d960624282845508b23e1c7bf819f1b6a087c17a419f8b9a00dc0eb804f07d24fe490c418b800a0a7c8af4189800a015437680710c86419204ad017260101c602a827b0009015600280af1f2a01541268071012a3be412b930481d7061c35d85e70c6a486426c87e510d2215438b865e812b15b4126809b1a6234d4150814a80e301541268f971f2a001405784351b6a01c40758ef9008625947c785bd0d76062428c8094831325947c7901908a207ec7c38ecb07de1d62075cdb51f2a18d400280af086a228476581891f1e16f435d81e5012a34c469a80ea831347dc00240719b6a3a5c0c480711d9503ae22880eb1f0e2bcc70f40719f2e075c7ca805504ae3be401785c7049a01c49178e1e80e300140578d351a6203ac151895700e23032075c2a3013603aa038c2a300e106267ca80551d2e095c77c809b0b8e36d41268f97000a02bc21a8d311a6a0a7c0c48f8f13e203ac04acdb5012a3dfa0c4c055049a3e5412b8ef90136001414f82470b4a16743f882071c3e18a437c820a81d7115c0a540559f2e3e5431a8005015e10d402a8f8f0bce1aec2c2887d1102201c42c902101d606246da818b033e3be428287fb0d2e387c22f8057055a469a0cfc211178209942ef85e11f323dfc81e93b91ca1062e01e82111a6234d4450805b1df21fec70f8bef0552394c0459231023214b4300418981d63e5c05784350b0a2204810827f10fa41040028d311a6a20047bf81891d9607945bb886d243a3e1c14385051c3e1114226826506ce4caa0c4c00503f609cc80c40eb9f2e02bc21a85851102405c43e88072082001474b84371b6a03ac77c87fb1c3e03b476581d90ec903b6154820500ae469c9e692b481d702bc21a85851102405c74b84371b6a09fc43e90410d7606440758ecb03b203f4480921d03360f7c0198e1f1efe026c72880570752407c87240eb9d2e10dc6da8005040a0a7c580809384ce450a02ac05512ca001202acf951f2e001405780551b6a087c74b85c70c6a10d40498ef901d6387c3fd87f50f6e50a43318f870d724cea075c5c700ae4ad448783df08163e1c7bf9429006e20741da40939d2e171c31a84351a6234d4133809b0ada052c14382a3053e387c76585ef01263e1c35e942908c21ce443e4093843e1be499d40559d2e171c7cb800500aa3be40498ecb0a0a013c0eb85ef162e06da049c02f0b8e1fc470f87fb0fe6405c0cf40558b8e001405784351a6234d413380551d96075c90187d70fc241043db922b243a50a41438e1f1f0e01c64ab932b08a60d9a02ac00504ce081c14f8b0724b607b418e8f64800b0014288400190e221cc820881b036e00041da4053849a1a6a002c0bd000900d61069432800b014c7c38f9501d63e3c2de8f2d0d92001463a80af086a00d402a8ecb03be17b4038824d1a8233442ad407181ba024c70f90371df101567ca8f2d03fe0b0c2ff8e1f24660adc77c8d4100e100d607580531f0e3cb47ca8f8f0d92001463a80af1f2e18d401a824d1a8220ac76581df0522062c70f856d057208ca01acf951f2e18d402980eb1f0e3cb47c786c918ea0014057843500aa161443e8859006a3b2c0ef8b810916149a01ac0571f2e00f421a81ff0116394c1ef8035207e3dfa029c0eb000a31d40578f951f1e)) (q (ReplayFast.packedGroup 6 0x1442236c37b12e90f363ce857f079a11b4a1e84b70a4f24d45f5446d879a1e7413843cda17e01dc210943d096e12c428c92b901f705dc39480fb08da0ccc1d189b1079a3cd2236c7330a4e0dec557846d1571149e3ae8a9d156a2ab455b451982ee2b02289c56117c510860bb817d13950ebe0be89d480ef0ebc5e883af0df61e7403b8371287a19fc14590bf08420ba45ea8371051613be1b8837d06be1ca41c0834f07924cf462180751b4d0f26835875d118e40442468bca8517293c5268341148901de2b386fb287a0ebc03b86f70dca15dc2bf828b019e4b6c80e900109aa19fc2c383c9084213c417490de89bb2b8c0888c5288432e3421044d599ce273a145c6fb075e1b94173828b217e2e340dd817115aa122c24b8ad720022b62210c353127e0d7c3948da685170b9c37d943d075e1e741b88a4f149a2794399875d0cfe42fc1458a4514ba46442af8d00875f01dc37286fb0f3a0ebca1e842102fa2a22210c421217e05f413b943d150e29541568a0505920dc44fa84d5074a0df41c0931889ab1d744078811106a40443a1918d14d2400452f4421a87a0ffa1d7c6fb00ee1bc4372879d09ba159c2c384f5287a42fc33f919101620b241b884ef0a2605f452c8a770a321c742af88b7118220d4424833b09aa2fac1d7867308ba1084536451994ee1c745bc87bb147a0e04516451382fa2a2a277d43d0cfe0dc42778511868214160be8a1689df50f426fc17d143d137626e86fb287a01dc37b86f10dca137c17480cf25b640744e3817702fa08d433f900119fa274c66283c50cba3e6a26fc4dd04ee0baa26ec2ad00ed09c60bb817d13bd08d60be929480ef1bec372879d00ee0b9c11a8270891b157c9b14271a87a0d14138847b95be05c45254271868a50f41388a4f02e22b8a138d43d068a1ccc85f8271016611ec0b88ae115aa03ac56c875d127111ee52689fd147e290c3ae8afa868b159c80a8586846b01dc17386fb0dca1e74a1e8567046a09c42c384f91ffa0384069817d02ee389c4ea89c90d22277a11ac5670df650f403b82e70dca1e74138858709f23ff40be817713aa272462489de80ef1bec37b879d00ee08d42b3943d217e161c27c8ffd07fe0d1423cc17d02ee27121ffc17d02ee276a1a2c3450376036c0be81771ab218444e8434585d60dec1cc427184e211ea11ac6fb046a50f44f285670b0e13e47fe8171152108d637d879d0dca1bdc03b8371217e159ca1e867f0b0e13d427c847b1ffa08d40dd847905160d141ff447981b6356211ac0b31ab63564145823487ff310424b8c4e868b45042c8852b051631042458c5a851718441458345147d0a7e2ca8ae484e311e427a853b0b0d08d69368b8e81d72b645718691154d01de03b86fb217e159ca1e858709f23ff40bb87c080ef09dc37d86f70f3a0dc40758271277240649768419053e01dc59d8b39167a2ccc596851d0abe123203bc3ff00ee30ec622823518810a7e14f9271165a0fbc1f68f9c853f01dc0fc828b987631146208c430abe1c7428a908c846b157c28a848c81d709dc5aa86fb0dee1bc43ce80eb05162cec0708fa9046a1974597428b96aa0bac14580d71f523a743698257053e3c02145cde51c5a075c12b8df1053e37ea075c6e50de21bec13b8b5509be0bac14385e70a0a24544888b3b09ba170c19a84ef1c4a18d412b865d1bf20a7c6f7804f036e16d407587e51c4238a442a85dd051513be1f78b2d1fce2cc42429057165d08d68b590bf0469137637d84ef0df609dc26e450583e21374277c0e11bc5137e13b86fb0dca137c0708e2689bf1bec26ec33505d512ee38690d286470eec25d4129864604a21cdceed1c76134c77b423d83220e6c11e839489af11540d144bb9f0236ac1f68f7489430544603449f802e452a233c09b20fd1186140809721c5115e06f81ba85eb004c012810c841b029c10641cf85ea073c75a444d8e1e4bca116c22d169507760ee8e751b1a07c479244458402104401e87508467386c1298df680e32ebc119807088830f7c261442f81c23e0a212c0591155103e2e485750bed0ffe03b8c4285eb073c17a8e7487f719142fe87950d590fd67748f6104ae3a121f5c4a3120d0c4603084de85f70c4417d8f5f03aa3a3a1f0ce9304ae3bd21e3c061234d0eee1dd8f7707de36a21ddc3e707d236b2189c3131f110cde6b48daf04ae35fa17dc2fb06210c061808f82866b034c06d81ba85f7078c0ec8e8483cb079417d42ff85fe3b1a189ce8f04ae3bc20f2c31303b207946b443259bc2095c6fb43139d1e36b40eb8ec486233b1472d81ef1d750c0677782571d190bfe72d82571d610bd60eb8d8c85cb15a47eb84e4847b08f484342db912a254416a8b0885a3166c2ce8fdf0d6d039e2be80e68587421c7fe42c1a042107a14ac15125a10a3e01e926885171c243934289808602b480d427f85ae260213ac8070ec908d65c689e48467037c5d5422d93c60a341458e1c841b407c885420b84ba3e220e6c05b007207320eec1dd1ad207dc74741dd83d607a46d641cf96fa07a40e98d7683930f7c25e41b381ca3e0a0d5c5e70bde3b120c4c0d91c3505062b6814a81fb0f7c1e340bd81d203da057c5ef125e48aa04ac1910ed6447a038c0d31c0501560cd8f78800b001402a8071012a135c13a85db1b6a47dc7c780af03a2) (ReplayFast.packedGroup 6 0x2a0211cc17d0c2201dc89585230b2605f411c80750e520d7c6eb423980ee05f47f08bc483831c742af914d117246a20d8c17d179d03ee8e78077838206c407d856700ee15fc11c879d0056292452684d51482127c94c8a4312920e444fe4239847214441418239287a070407d80770afe0dc44578ac909620d7c183843d09ba144c6b688b7118240ec424906b189e310448c8c62860f0d7c035910501620c1c28993690ef222dc460903b10920fcc275858118f24f2c6224581a0d6420460f44eba20a0e2c88e43f398a6313c86b8c2a860f31946218c5d07e63142141c0fb06f62d5403b8239287a07042bf8371115e2b241af84b109d610f426e875d0a261de4460883310920a0c1838c4f02be316a183c111178d0a0e30d8ad6847307040d880fb00ee15fc26a85850f4107060d880fb0ace01dc11c82830056292c52481c10b02148c45990570112023c51f805d0a5e182c7ff87410e7e290c2f2834f060e02d470a458192ea06c407d8283005601dc11c8a490b260dc41bd860116a911ae02e8ffe85071e8411cc1b101f60dc43ce84b7287a292c5268a4f09de0f220e0c593139d06c60b8862b01f60a0c2358bcf1562159c2918077099e18c431585eb024a03ec035857702a20e3c1c4849f0cfe2c9c2f2834f06fa0f7c94c85d3080e104412680f524fe1c540e0823907221ac42c086551ece3dbca2482f31d1207440d84581824a17946278581182d11ae31587a0850718c431585eb01f601dc1418bcf156204942b3838f093e17945e885290b0e11fc5e58bc7175a1cd423542838bd618c4289862b024a03ec2b3807706e22ac45e3849f0d0a4a6423f8bcf0caa0a0c5aa837b26d22f545e4877b0bfe2312141c28317a9144e2af85128c6305c403b81250b2603ec558462b80ee04942c280fb0c21186e2348adb12322b522f5c0fb17a5164e82b849e8b03043c0928521026a1f4c4a542718b022a1a07dc0fb04e2163e015842081f701dc138802b093e415c07d838f26320e241b882df09be05f450985eb141903ee07d82710056164a138c7a101f703ec3ce82710a562b24288859117d6163c6088bff181e05dc0418ad315d6309c5bc458f81f61e740bb8ac300ee09c4a1e84b109d70e1488e944284e313ac3ce80fb04e1161685f849e8a33161452f434b82320d2c0a240fb81f6516c041858e81f71dfc2c780fb0a2350f4295856700ee4a748f488b3080e449c80340fb8b1e50f429585110efe1e8456485910df612c407d85188b1f1444210452f80b20174801451181061dfc3d084eba17e01dc24fc49f003a042224fc109093e003400d80570585118e54d9080866746740ce428388c612445e4407785060ccc2c780770ad214441c785e4887b10f463b44638eba195c2ff877d1122224c41a903b20221e1c9f084eb0a5e157c2318c548c03293416c86570c0117c64e58111142517969bb8bb68ad314ac880428380ee14441c7802b0b1e0e241a7837d04ee15a403b8511071225d213bc35f0e5209dc2f840778a2200ac2c78077258e01dc2c785110056186c0ab8dfd0ed20dec2bb81650506148c87c428382ca2d5416c865706e20d7c39486010bca0a0c6e845e596aa0b6432b85670aee02ac82b862b0bca2f12315d2ef1a8a2dc230dc58f0a220df4056857f00561354308c171156118062bf8a4b09aa297482b8777147e22fc251860b25151236661848c86b70d6c70545ff8d0e2f2226ec4dd18f117f65c38bf08bef05c452745f3952205c44f245f19b4e037c78e44ed8946182c03a84ed20e90fc62af83f08bd31c745f145e5894601d40dd82f11b21163e2f28077115e1e841b88421071e4c642c7905702fa28745058a1105be1cd49de458f8b1e01dc45783710bca17a421087a1071e4c640be8a13141a0b7c2f5d09115a117a603b87a1071201dc45784208bcb01dc45785928ad315a40b285d3877e19fc291927d098e4bb48db84e1014a472439e83f901cd16660be8a128b2705f450d458f89be01dc457458582e62bb218fc321063d1606530811113b9144603b87a085170a2c62244ef896e19fa236c4b712a6058e36b897680ef058c03b8bd082c701dc3ce816317a90a2e38e833b0c3a211445488bd1faa1234610838126d1058e03b828b287a12dc041857f02c510f69d88ae0851701dc3ce8371087a42fc1458bd30ad20f22145c371096e19fc145846d096e19fc85f84ee887b01dc2bf843d0a222ac221ec077087a2ac2288c111197510f625b80770f3a0dc433f8171051501de03b879d0a221614a1e8ac908fe12dc2588c8b1932328c2118177160a441495c80b1087a32aa288c51100ee42fc2c2943d096e020c2c0458d96a22e822c0c37125721634648817715da2be42c08d6d215e24622c6c17715d1161603b855b82fa2872288c0770a2250f4564847f096e12c46448c971942108c0bb8b03220a4ae40588ca9087b0cfc21e88368a2301dc1e6c17d150d01de1e6807702ca1a0a03bc0770f3a0cb60be8a2080ef137c1e690bf00ee0dc428884b709621bd42c1832d07024c642b4817d0ab515a60b293748ab71ccc5098555942e4a5c508432d82fa15dc29d84c70aaa0ccc49f9319065a08a22aaca130ac214ec3ae8733142a2844601851d21463f344fb86110e2a0e2c4f091bb069e22d229dca13142e4a6c50645118cfe))) (q (q (ReplayFast.packedGroup 6 0x12c44bb868101e2260c4bd898912de4374421833a81e342fc036c05f075a01b4078827f130e260c4bd89730e3a124c4b7847d111a26443d18681059511f613f8987130625ec38e80f112e616cc2d087250b5e19d43d4906f13010f8e2f489a0859703c403685b30b421c9402f83a91f4e0b2c7da851b095e2662165c49b00d909fe0c1806c81e303c42ac874f015a041c166805f01e212ac6098b190ac503c62d785a10b122c643d485b30b421c947e080150b4202b4083827f1ea60bc423e8f0f04ae1ee4756406d8b66168439289b713720f8c03680f113661ea416580ad1f82195c08342cb92fe03c44d982df136e0f8c2d985a10e4a1ea47a985af04f619da078c06d0ada26dc1f1897f00be0ea405685591fbe041c3a782cb0ac501b64d489b707c625fc2d985a10e4a017c1d483ad01e226742f2806d0e9e0b3c2b185eb0be21e8c4468955131e24b41d88f348be3017c1d48fa708720ec47da84af131d158e2d985a10e4a17c42b18f528be31e8c37789548bd716cc2d087251f823d2c3d186fb12a917964ce89b707c626e42d985a10e4a16bc4d986750f5241ba2e9c60b11a1172e46d89bc8b6f1d347a545a782fa238a078c9b701e2240a2c9c5cb00bd0e8e2c983a107463d822c9cf27073e3c622c2cd9507da3cca2b8c2611d05158e37986db12ed156602f84ab0d4a25da13fc2d904fd13862ac8d411dce09647a6442b885640b422e4107820e2d521b7c76902ae15ec1b7838715cd08de1a78228820f060c5aa8177046e041c4674237820e020c5504107846e13841a185630ae22da40b9815716b6041c11b856716c201dc551838102d218345b345718ac613845ad8107046e159c5b0807702e62de455188c102a221248bf81688ac713841a18b5b16c22b1408344e193de05dc0418a9c846f2d6c5aa82370056271a11bc02b0ace01dc1c48151071e05a411b80f5119e2d840839089231e21145b183bf917a2de2083cb590ac601dc2b88b3724f2161447b8107077e13822c2cb370ac601dc2aa45818f42473a2b8c17716a913869ba867f08a21382287c2c90a1e14422b7c25f04a63bc477b874d1dd115666a0825104be3c322abd4390aae3aa412c8e708aaf09541308f0c8aab041c8cc453b8922122c61f45318d761af47d6451fa5ce3d447dd86cd1f650f761ee8f391e821af47a143dd87ba1b1c3608f4887bb0f7479d45119d721b143658fb68a1f1b0c3668fae89d709646ed44d59e563a5492f89b4891b2c4c78a447d854a0a8c23e43eb943a28849d38a16873b0e741f58c87092e324a08ec0a902390efe1df902a849731c4125447b8d8e3c92232c7330e3a229a21ec5590aae2f8a21dca8f02f22c721dfc107077e10ea1ffc3ff02fe45921ffc3ff14f910ee4278ff287ff05e44ee43f7a2be11721f9c63d0d590c1600c830487e303d49d343dd8d763cf2104c6b90bf9073610481cc879300fc29843c7a632179216dc24d05b50e962de867886230ad4188438385520f1a147c1ff051d034610d80d086fb01dc6e2423f88b208fa036c5b700d90dee0538b6c86e3128c1ee4341816e2ca219cc88912090c1e0eb88ec84ef031c02f910c83831cd419e915c81f701dc8b940bb979e4dc45e8407781f601dc35481c1017611ec0e080bb00ee1aa41ff40bb838201dc35480bb0afe0c1a0e0c0770d5207041c4838f2182127c1be834f06722edc13b86a90ab50ce60e0838906fa01dc86086a9093e0e3c19c834086bb05dc6534341869e179413b433987ee05f450f8a0b141a24f450b43078be205c42108ab085fb05f452a428b82fa2742141c17d14c108e61d88a3e82cb15c40b241c180ee1aa403b91cf038202ec11c8c4f18c601dc8608c410762292c03a817115be127c8898dbe847307045078077239e070411c80bb00ee15fc1b890c10506137463d828b18cd0a0e0e0837107922f4a11cc0bb178d07062ad81c102fa288403b91cf017614ec50f41c180ee473c0e080bb06f623348608b5506be11fc11c8a41149a29146048a3e847301dc2b3909f09f213c446681c106f602ec0b88ab11ffa0e141ae893308c907060be8a1d143e288403b91cf0176430439984210702284c98c8554817701dc2b29095017505961e7843a817708e450781c10472059405d83ff00ee3f8411c81c102ca02ec141860b060e4a540bb80bb139a0bf407d89d685fb1d7c1b882fd09190c1e03b838301f61ca498c834f0bf23dca05dc0771fc22334895838f071212a427c850f0a463ff4183839101620b7c1b880bb144a29a45358bb114c902ee16f83710672281434580bb107e205498c83a48673182c5ce89fb140e28044fc87350add0c1e52b8a55144628c45ba8a5082cb070416f823900ee3f841b88165060e0a0c0bb856513b627744ea84a90852147c1f889d6860f0b7c03b8fe109220a0c0bb89df0da2276a141c17713a105960e0823900ee3f841b888cd2256164c25484f90a463ff40b28a6914d629b41a08a6482cb0dc414180b105be1ae40b280ad0e4505961e7847f0d7236640b284511e6e0fb441e8f470d0e169c4748a768507296452b8a55068229420e0c283047201dc1b881c102ee01dc18341c1919a44ac1c78389096e148c5da8a83150228e4538873506720702183d15713b10a0e11c837100ee233489584b70a462a0c5428a710682) (ReplayFast.packedGroup 6 0x9dc161431d863a0b1a0b5c16b00ee1aa49cc8aba8d5301dc0b5810517990f660be8a18862f1cec2f6831682d705ac354823d8306020c0bf8a0e82d705ac35540f381e600a2117c10b098e12ac161806301cd04860a8857d045e247c1ec816f024208f2355c07728211aa6558807710a1092632482488b97176c13c45af8c92091a288c5db0461143e28d816e87bb0f7428786c90a2106a62d781a90baa1c022d7c5db0352172a22ec62d08b9093612685ae8b43093448d43a9849a1682118c24d04610dbe12683a8820f09341b7401d849a007200ac015020d135612684d48d470934875469f849a1c8a34dc24d0e951a5e126926688cf0934233418b849a062a11ec23d020d1a561268c34828309340a04095849a02522acc559020d1a4e1268b108d230934829468d849a2c82343cb47020d1a0e12687d48cfb0934684467b849a1f2a33cc24d0fc519de126882a810309340404673849a4192170c24d05c119c6126894e80cf0934033466f849a2fa2293c527020d19b612693b88cd709345b84667849a2d5a332c24d15cd09b613681068cc70934a284661849a447a122c24d0489197e126932a8cbb09344ab464d849a460a325c70b020d191612693388c7709343fe4631849a4c4a315c24d2595189e12692568c430934929461b849a40ca306d22d020d180e12691e48c03093466845ff849a46122fec24d0f6117e612686028be3093480c45eb849a404a2f4c24d1ff117961268fca85030a0408345d7849a1ee213ec27d020d09a6134810684e709cc083427b84f6041a137c26f020d02a6054810684cb0994083426784ce041a0d3c24d034d06a612681a885d7093417542ef849a0bba121c24d04850bc612682f08ba719ac08342e985d2041a2e5c671020d09261268248848f0934123414b849a052a171c2e3020d16e645787a8841b02ac10645b7805a16dc128824f19a516de6818255199d0e6e95e839b04a623ac7bc45b3883212d43d445af808205843d690de8b533d843a68f888b4f16a42d38f408b53094412f8f0687570eac2d4825908922ef478a45a99dca3b5c3a68ede8b4f096476f4275a08209d22d0c09b0282499a2cdc1672649164e7c18e8d04ba3c8a0f6c13103da498403c411d8c920fda00ac015023902fe00a80be8b1300548e3420d802a083211ec0150479025600a809481cf005407342c3802a0b0a2b1c01516bd156600a866c8a4f0054337451b802a421a0acc01502b112ae00a92d8893700543104499802a442a249c015203d123e00a8ff288fb00543b5446d802a1db21fbc0150b7100a600a802887c70eec6d543ad84a24b321d5cf410b6e3c621d4c5a327490cee19d8ea304aa3c1a19dc26104b239a2105c33b1d1e082c792433b8676096c1308f4086773a8c12f8e7a85eb09446b142cb84b23b6a15ece951d4e097c74042958bae320a142c5cd006e07bc1f3919d283d08a624c877a844708a41118485091e324a114c491093a12946464223993a126c64740f19fb209da012c025126d02b60568106804b060c4a18025005603c449b4025926e08a44a18223004a004c0368797052a0a1433f4295804a004c036879702a2159c03b92d1287a0a1637d87a0845308a44a1427f8f46269a114c191031a01dc0b18567036214ac29182f500da24dc111c17711f106c62d885a30b0e427c22a812e82c70a144b3810681e305f446c40a5814a041a044c0890362286a044d2eb01062af2036c56700ee466202fc59b2379009e00a81912291008e2938c0e803b08a47e48222802b00541d491e924fa1d4c69f897e802b017c03680230d52005400e856726f202242d085a9004e189c07885cb04fe0a5403a81631b9e174c4e042958046017c036856726f223444ca416381e209fc01385cb094601d40b1427f804601b435488e711e1058e078805f00da008c3548015003a159c9bc8089004e01dc2d785a11b9236d425487730cea374a078c05f00da008c3548015003a159c9bc80890b4216a4013862701e216cc39283a91f7a375c7d383ed0b4d008e036805f004609fc258816284ff008c13f85a10b5e4762011c06d00be16bc4a98027052a4d4425680230d5e25da14ac0f1004e1e84036895300ee16cc2d0872500be44f414a82bd132626544cb865511a2302c7c9837512b10af60368953004e03c43d082950056302c15e80f100da01dc1d482cb06ea0cec32a90771ef20ec44d7433b80da01dc2d985a10e4a0ea44d585cb27190b2e4b0896309c6257214ac5a100da017c89e80f100ee16cc39289a307c626844cf898b0c163e341ba8c0b12b5009e02f806d096225dc352894500ee009c2b3943d05290af60be88f284ff09fca0640f181e2261a13fc06d0b5e16844a9827f0ced03c60788d19130509fe236915681e301b403b85b30b421c9402f83a9075a03c413f84b112ee1a944b9856508da254c1fb8f991e1e19c436d810704a23d4a13fc0f104fe25cc036805f0aca12a4342427f80da017c1d582bd0ce61e4c13f42bd81e225ca13fc59300d903c621a80f1059609fc011c5a10b5e19d4036807700be0ea400a83ad00464df42568fe3227a25dc15882bd26a6086497f42cb8b4210d42d780f10cea01b42d9872500be0ea44c0827f0caa4df489e8afd26a6087c7a5427f930625ec4b784e3130103c6036805f0a0e)) (q (ReplayFast.packedGroup 6 0x13e423f8ffd016202d40848be3024e05f45328a75067e144c41b883f107620bc40a88cb1fda41ac531838907220e3c51a8a01144e0dd41678138824f473c0848567217e4254005817d14a1042605a800b0212159c84a806d01ea42fc0939089274e211445e8b7902fa29641c48a30824f159c84a90bf021f05f452b4109816a159c84f84f900da3ff4058909522c2002c07a8109251e210441a833f02fa2852084c567212a01b407a80b3021242249d3817d108a2fac45e838916f228ca084c567212a02cc14140b5816642fc2b3800b22c2473c2b39095213e13e47fe80b1016a01b407a82fd016f02dc0be8a5e816f4a3c4208835067e05f453440b582fa29ca005cbd100da03d45e980b5274e01b407a8bd3016a422442084c5217e02cc0058c53186e141c015838f188e29040b28c16801742fc059806d00822f4c05a84cf078a1c7400580b7092e0ec40848c5f09621ca47ce4109a17e02cc036804117a602d426783c50f3a141c0158109093e36fa05bcc450a0e30e2005c06d01ea02d4844861d1152212c3df8841100a1c742af8515098a42fc24284810846448c622896d12d245e41d9838900560e3c3298c29147e30543af833d021e1cd418a87550d3a04d418b82f905ee053c00540b5816a02dc8e7879d17a902de03680f5217e02cc6338be31876141c1c8802b071e147462a8b89148a306c5fe8075067a043c3e88838816b2f2c0368041217e02cc33f81030962009483588c7119620bc41d8bc9178e0d040af80a5058602c413b833f170502ce25b867f09d202cc8b58127016a293405b8a4e816b049c25b84e9016602d433f80ad17a601b407a8377016e31e46188c670702157c38e8c21259e0cf487a40b780da2f4407a93a7179502d60939057096e19fc27480b322d601dc036849f01ea04ac03a8dab016a01dc059856520ae13a48b5849f22ae12dc33f812700da03d409580751b5602dc05683450b2213c42bb86f7034e0ab433282e0825731140958c42834f01d419b87cf07c504ae62093a71875049e25b867f09d202cc8b5817d00da287c07a83ea821330e403a8a4281d727a46b240c9805a032412882591a25032668182531a4d02ce05984b722ae50f40648fff09ea1642064c0c90d4a4002064c097096e03ac08484290aca218c96d92a101921b9436b86dd0d6e3f7c0d380ad0c5a089a075c429096e14a47f483d325521be49a2841c816f1ba422c83ba816b03946c640b389d212dc03b80b3016e50f40d382e705d602d409384ef217e02b416b83791e4603ac095848b053e2baa095caf50b2a2bc2075c0eb13a9049e05a80b7096e50f417580b3034e0b9c56c84b7287a273c29084e915c619fc85f8adb08d22b54262855f079e15cc095812722dd02d605b84b7287a0bac05981a705ce08d43ae873302ee05c433f90bf1486291451f9191016a157c38e89390d024a048658464846b05dc27484b7287a17da075c48b13a102de25b943d22cd02ce05b80b3096e50f46fe40b7896e02cca1e8234816702b417584b7287a069c8ab80cf09d201dc381828b049a02cc4ef8ae315ea2aac03a834305ae02dc11f40b3849a033c3ae873301660b5c1bc83af0916385c791822d0de201d41808211000502ce05980eb12722b62126c3df02ee02cc126428b859a05dc16684b7287a42fc14542cd86721c0c17584b7287a069c8ab80cf00ee02cc26a8ad5154e0b3431282d089ab12dca1e84e9217e09360b8824c86730bac25b943d09d20de405990bf25a60932175c4b7287a4552168c6b91bee386470186e50de2387470d865b04ae378410881fb05a21d646f642d19aa609646a6424d949e27f45218a3f0eba1ccc57d423f847e09346a78e011be6085412a8ddc849b09346fa8d5104aa08446ef424d841e086c6a582551a9908fe7018d530436384a116c647271227220d4c0690051069e1448353034e12dc05681a90b2214a4291842112521ca4046835f0e1e369a0d4c38b068a0ae4156823e834f1644294808d09ea159425b807709d2233405682eb01561c0c0d38163102e1b5c981823f0dd208b41c081a90db6077211fc07706a226ec48641a98daa11e42458b30834f17c40d3895f05a206a2116c0ad05d601dc25b85650b2214a438180ab119a13a404684f509e21ae42bb816323ce205c334823f0dae4c0c116806d068a0934a0391a700421adc1ca931d009a0ce443d830b0bda06e43f6885b09aa16fc1f383ef1b0209546b545bf96562d041ba8b2c89ab0eec26a85bf0c2d08b6175808d019e1c2c11681dd07762c2a36ac6d516591b6e046892906a61b6c38786ab06f22c8a387cb8d19fd0fd61fa870f1cc60984775470f84aa0964744470b8e1637f41b98a3a8e170de41bb8acc8e0f1c1c6678cdb04be334a383c70704b6098468947079a4e097468147038aee026c0a084f10b211bf66da8dd70ee6374a37cd3cd0dba3f82368c6d108e91b6636c8f3a8dbf12ac99946db9ace096c6c546d38db61b7c3698d648dbf097412f8d688db736546b8825b1b5d1b661308e788dab2a4c0b989e68da709846c646d189ea145a35bc09700c200a235accb31962154a2facd0f1a22154a08ec5f5023911ae10a86828213042402b846a8d633c5c35d8f1a869b0d341a7813d044d1abe0f38d928d571a3c35581f11ce51aae0fb868e8d53) (ReplayFast.packedGroup 6 0x1fb40698e190bfa062c778921b1f15125e11d816b1e4a0b641b140018bda000430b43e382d63c7a11cc16b0aad06d61f1891d152d05a60b58168814314fc2a58157014105ee75582611f7d05d661681b502ea08e40bd41f983f2125a1e6c6ab0799125e8ea8497152a359a24bc1f111f5125628d9286840300e404b8200891312247dd8fb90d7e3d1a244d2a71e9a1aec3648f50890b3c8c5878f28820b168c2d88675067502d608280b489031144022863a865b0294255832c88f72e4c50744698bca091a232cfb11f5a1b2479f446197760ddc5e942838bd60a0a22ec3670505113666e87070281112669e8a9f1a1e1aec68b443f807a1932204ccbf04be32d21ffcedd04b23c8a1f5c40907d50f8e1ff91690e3a0f8c4eb817f091110ce1288d86883b106c2d3825f04b21b1c76e441b88361b2c23d441b9f021b24791440f81ca3c9a1d6cf271f121b0c7c843ab875610242b783ad0b510fae22483eb1e951026224825f04a23c2a1f5c2591dc90f8e0bc8a6e86db01840d0436b835a0db43d640818aa215142a5853f06d6020215ec2bd26690f863b48660857b0af4130825d1e550f660bf818313c90f3e01286a883f347540f781f8879b36949038d668777086c1a043b38dc204b21d7c58905850e060ab856d0ac50df637b821d09290d9637b884686c7002c044434b80161ea21a2c1070c610d0e15c811a8683002c24a433f8c7e1dba19dc18d0322058a19cc00b115d0cde22a82928663164c36c825f04b63a7a085c53b18b2128c61c400d8ad60034085832c817f02fc9848028865b4d5c0b44325817e2dea190c0430d4509c619b827104c209546c343179cba098476743159d1a1bec74b424587c209120fcc1e303f23582172cf8909ce3de213ecf211b1a3c942738eb4827304e410bc6490c7a058a100c057005106a62a58425091d06960b58ac6829309cc30981a50292010c26384cd021a05ac19841a584e6083c29c81a50a9619b40b44165898e4144064407d80fa18b403e84c7015a441a0a6c3151a8d03ee052802880fb13ec278807d01f625941398613083501f602184c7099a13ec27f84f1021a01f4042814d042e106a03ec4c7099a010c086818d09f613c44049403014a01f424940fba2ea010c172818d0a92151c26584fb09e203ec20d8417280618942ea849b04024154134864f02ca4654239806d058a033a0b2c0a5035103ee17280fb04fa0cc207dd3d9031a2e8c27f880902ca02147fe80fa85cb063426684f1015a010c40490550baa4c6c172431584be346a17ac0eb04b60bd46b24313805a094468543018992117217ec1f911f90bde36686c105ed0be63c6879e85ef20a479482551cfd0bae1b283630f590b9e05582e5814e00a2168cdcb1b5a09646c242cf8b3a4152166c47f04463f941ce429f8e56022424e8b4485170f6c062847684f3190c13c42838cc2154a0d4c4ff09f613340d4424d9bce0c94130824c84ef0c0413b825904c2399a13bcf0304aa3a7a138cd6304b235c2126c4eb1bcd09167848f9104aa3a92121c00b052508fe19d8312847b37740698d648143197412280a10485069e00f801102b504460d389a6804709546f9400b8046002c5e380b3004608d2005c1110046002c11ac105179904460118ab102f204445e841a7a2ea1382011c023020b15fc11e94108047008c05ac1052821008e05a80b300ee002c01140a3814646cc0b140b5834e02d41ec80b501064ab205ac79d016a163a0d3c23d034d08861bc83731785069e2bf92ac82e74a3c863843e82bf05cc552808302be27da0b9c17716dd05962db91750191057e0be8b6e829f1a5c85b41438ad60b9209cd1ef02c504d601b93008257063c35b411d83220472093c56b0aa9048602184608213077c20440b78442103a03bc00b00ee02cc2bf80b702220424a1e90bf257212c45598ac11572120455b41098016108205bc17700162afa03bc0b300ee02dc85f800b021205dc57741098a562f8c3bf8577021203d41be854b094204641a58143028a00e40458321114504269d38be6816f002c0598ab5016601dc5f1857f0a324f6c562817304e101de5a980b300ee4ae41ae400ba17e02dc5ee8109016e01dc05a879d001642fc5eb806d01ea1c7484485150c3a211445488bd26ca43249d38c330702308a084c0b7217e2f7a05bc083016e01dc05a800b079a01b43ce80b3021205f453a410981ea0a0c2ae8497251e0ec40be9343151502de05a879d001601b408480b7010603d49d3832c816f042403b800b00da010405980c1024250f425880b68243156c00540c1804a05442199181058502de07a80b1010602da03bc0b50f3a01b40208567217e02cc03b85770a4619fc25886ef0df60094093815b09560b0c11780c10242192c0b1844d24fd04862638a8d0241049e03b80a5013619140b14109816a002c85f815100ee0424052809706f20d1421986fb093e01c2084c0b50f3a01b402090bf01660424093812b287a4b14882810109622f8c65589ad04ee326c3ae858c825701b402080b314be29cc4778a890a4619fc08182c3045e1d7425882770e6229a48d78a04824f05f40054109816a1e74005808302fa01b402080b3142e19fc2588025058602c4084906b14410426465883b14260cfc50a40b5801642fc2b380b3239e427c2c59161212a)))) (q (q (q (ReplayFast.packedGroup 6 0x4fbc16385970fda0b6c313885b042a3e247b081cb0cf63e4a030c02704d205ac013803d00aa3c9c3138f8900c208540ff8f611d8e022c70d809f1f26072c4389041028e3d5c1b082e0813f10fc013408b82d6009c11587ed10b6072c3268f9280c31a0c013405582d6009c02a826500c2184c6d7406182d6009c02a8061054601ae0698e1a80c302bc132405582d63bcc013889f02d6009c02180511b5e084c0fd8ec7052e05ac0698e1b012e09cc0ad803f086a0b92028d341004d00d601a81d1113e009a01ac16b03a2009c79380351b5e07dc1fb8f8904d21a1a01ac16b004e3c9c01a8e1b03a20144147808d1d8e077c7c4841100d5014601381d1113a05ac0288f61027e074401380430aea3c9c01a86811a4e34ac77980551f12077c763805b0f660c749aa405582d601447b0813d1c9e04fc0e88027008615d49868f93006a386c6938d2b0baa186c05b87fb282e1ffc3f98f7907be0b02028c16b004e010c79381d11a4e34ac0fa81f303b63e246d78ec7051e490c3a8852d02321004197850c806b05ac01381d1113e3c9c02880351f1101460b581f503be3d840e38ec6806b28ac013c16b1d220144013803500aa36bc02b816b03a2349c695890f1f1207640f780d11d8d01560b581f103d2075c02a403582d600d40b1802700a2349c695808b013e02f47638061015204aa030c31108de0db40e1806102ce3f6205ec16b013e022c02880dd1b5e02f49a240dd82d600d479380271d220d643d780dc817b05ac01a808b013e014419d8f27017a0e8c14885ef02c6009c7488d271a56015c100911d08be11bc03084530792059c7bc8fd903360d8418c87d728020e5442c86330efe1a6205ec16b1e4e0a440288163004e11fc6938d2b01be36bc02b9345223a11bc030845307922e142b3856b02ce3de45c58b911712393c26984d126de472a04fc16b006a058c15c8050811705ac028803502c60ae40b58051004e025c0b18f271a4e34ac32f85e9075206840ae8b4908ce037c6d74061813e05b41b3824a806b05ac04580351b5e009c0288e91015e037413387d70fc23bcc42d82751d8e063c03087f107060db47c485c30bce02f410182e91f2a051430c872102d63d846d784ad0ad204cc9718a3e828b05ac04b83df07da3de42288045078a1b7c26140bd82d640147ca40af82d6198c7ca408b855a014201fc451008a1a8a01ac36302d6014402b8027006a3e2410f890e806b1ae4028869f02d63a442e1805107961f5c01a82f3040a3b1c13a80ae806b05ac15482a31d8e09d4779402782d6014474886811f0606546d78057004e00d40a29447043602f41dd8e4f1f123f4c01985c30bce3fec3f0885b0c2e0f7c1f3808b007e3de20a2c16b025b103c7c1403582d63a440968f2702c607ac0e98f89006a3b1a096c16b03a23a44a2380bd1f120764763818f055248ec18d8158817b05ac74894471c9e00cc1dd8d271a560ee47bc85cd00724ad405b83df1f2a1bdc3ed8f932266107a013c16b00a23a447b0802703ce07bc0ea80559e4e3e243f88ec6804f05ac02881951b5e3d8402b8e9100aa393c0128033025a065c05e9421033a3e4c2e68f79081647d401f90e509b6009c0898144817b05ac0ca8daf00a23a4472780330fba1f3498b820102d602f4727419782d61a040cb412d82d63a4402a8e4f006606546d78681025a065e7e98362825b05ac0b18263043e1f5c1a0819680ab05ac02881951b5e015c748803b041a3e2414c87d7025a058c10f808b0682102c02a412d82d606546d78051025a3e0a14cc16b041a3e240ca8daf00a23e0c131812d85720d8c00586c5025a3c9a131c16b100e41040288ef302c61fc410f8ec706821d92106c16b1f061b041b1419782d6065c74840af84ce3bca03cc29724561fac3e18639009e01e424584a3015d06560b5842e81bb05ac21b819b1f12215c7bc40d1839a3d82049c16b041901ae06e8f8280a305ac02881891e4d01460b58e1b1d22349c695806b1b5e00e402882671de61fec3f990172072024c7c180d10532098c76381951fde07347c484071ec2170c7bc81ef006e3f1214cc16b03a2081424b426382d6487409ac1d926763e22068c16b0df63e52049c16b00d636bc02882671de6386c3fd87f5101a0a647c487f32072405c01c8e911f2a024c7f7840b026a3de2049c16b1c36349c6958ec7243a07547b080d10b920d94a1690aa80a305ac340806b1b5e0b2470d8e911a4a34a41a083bb09420744102821f1ec23e0c7e98ec71f122bcc028829b0b8618cc31c84d90a663bcc131851d0e920f9404985a10fee1ed4005830f06fe2ed2250c16b00d636bc70d8e910c420d047c481d1040a170c76384b10d2e0f2425044b182d6074470d8ec71d221144250cf79093700dc917406b80d605ac70d80d31b5d0ee620583650771125e90e8ec687ef05ac0fb81e91f12186c74843b982d63e521a4c16b099616dc0c8864307ed09fe0b58ea11f0e0954782423382d609fa0c5c16b0f4a269a08ac16b0466380a018c16b008645d433d81150476175c31681d11f1a3e242ce859f0b763ddc24b820f0c2607ec0b58f5f1b5a3b1401880d31c3100c60b58031026603847c0849b10460e9c35185fd031610d47788f8b207a0ee431b82971c9a21bc915870d0e321fa47aa880b06923f1a24dc16b009e) (ReplayFast.packedGroup 6 0x334045845d058a12241d1c23b02c504462cc802b06c60ec46df83a320120e7c44d40bb8ace427c00590c101760ce450791cf179613e401581a5119a11fc2bb807502e2402c5588bc702a205bc056844708ba1a7c08844a1883200aa042c0850055122e82b802a890b10a488d802a80ef02cc242402b89422f6403b802b09162f121a7c34f02b101de03b8bc509422f6419c817d14b1125e32a8000891705f4508410f8cae0de4170800080ef043c258877f00ee1e848e784b706722f1452a81770915043e5e28497178a0ce408744b782fa2f12258c497178901de5e28077092d12860c18bc489330ddc000449783062f6207dc0a901f512363d4800489170ce48c88a5113a21c7403680f5274e422452c861d071e22a49b28a22890b1594342444383b606cc1f4836c87734f940d9434380c207a40f583b685c31bbc19b42cf86861aa2079c48f01e50ade15b81628227055c1dc407986fe01e41b540dd859e037408982e081bb037422142cf823203747a6421b9bc60984712413f827e00020a6c14d0435099e68e826704be3522068c0d1028904fe09f86bb0611091e04d82cf048d05ae0b58484864705ac191441d82d6107220dc16b083510260b58408889b05ac22643ff82d60ffa1f5c16b07d504160b58104865b05ac196400d82d60032122c16b04890d160b58344857b05ac15e433b82d60cea17bc16b05ed07960b581e4827305ac09c40eb82d603aa17ac16b05e9121e0b5870684fb05ac13e416582d6059218ac16b0629085e0b5821685f705ac17d40c982d60322168c16b05a109c60b5827088df05ac37e43f582d60fd2051c16b014511b60b586d2847f05ac11f427782d609da088c16b0221119e0b585b6875705ac1d5434782d60d1a198c16b06610e6e0b5839a841705ac105410782d6041a22fc16b09c1049e0b58126888b05ac24641dd82d6077221fc16b257906ae0b581aa886f05ac4d3443382d6205a217c16b1fa509360b5824c885b05ac95f442782d64b4220fc16b0d41103e0b58ccc881705ac4a6440182d646621fbc16b0c190f960b58cdc879705ac8f343c982d646821ddc16b09310ee60b5846c876f05ac72d43b382d63b121d6c16b1ef90ea60b58f5a874705ac7bf438382d636a21bfc16b1dd90db60b58f2086d705ac760436582d63dd21b0c16b1c2d0d660b58f7a865f05ac696431d82d63e1218dc16b1e510c460b58db0861f05ac7c5430982d63e5a17fc16b1c390ba60b58f6285cb05ac76442e182d63a5a16dc16b1d250b260b58e64858305ac745429982d635a20b1c16b02c50a460b58e3c851f05ac681428d82d63412142c16b1a4509a60b58d2084cf05ac69a426582d63572131c16b1b3509760b58e4a845705ac65a421b82d634c210cc16b196d083e0b58f10841b05ac7c0420382d636b20ffc16b1e4907de0b58f5e83e705ac6d941e982d63ad20f3c16b1ce9076e0b58f2283b305ac76141d582d63a320e9c16b1b55073e0b58eba839705ac6bb41c782d63d720d9c16b1b1906be0b58e18834305ac777419d82d637da0ccc16b1d61065e0b58ef0832b05ac77c418982d63bda0bcc16b1db105b60b58d7e82bb05ac6a9415982d63c520a3c16b1b4105160b58e02827f05ac7c7413d82d63b2a09ac16b1b6904b60b58e1e823305ac796411384ba0002084c179155e020c0bf8a0c803742dc2a6801b0585038e07184331b29038e12c825f1af9037612f857081a3382c12c8df2817b05ac7c08f0104aa3a7205bc42d26b502be05380ab0d51027e0b5845502c5023e37282af0611022e00c811b234e0206156811a80e302041b5406b82d601c2002c16b000901860b591dd1e4a074c747405582d6073a028c16b05fd009e24992c0800305ac0138f27031205ac02880271e4e00047c8847301be0b1488e8dae80a305ac013812c808f083c44f403582a600a2013c16b00023e4401380351c36036c7c1803d8dce0abc178403582d6009c0008f91006a199a013c16b00023e4401380358dca3e52013c16b004e3b1c0008f91006a36bc01e8f8301b6386c0288f890bda09cc74885c30562011c02b91a705e6086c7b091df0fc2216c02a8f7900c2128c044406182d63e247c180db1c3600e40008f910c2e186425285a91f2a3e4c2ee842700c2023c4bc8bd880c34a6443b40558b860f9c142849d0c2d014615883b2808f05ac0008f9103a2076417986e11f1100f60b582731d2200047c880ed1de61b9c01e8e1b008e014404683b71ef204d427b405182d610442038f890bc63de2023c16b1d2207440cc403d80ae0ac423991a6806b05ac0008f911a4e34ac07080d31f06386c37380ad232a121c3c790c0804f05ac0008f91119236bc01389c300d5009e0b580011f2223242178dae800305ac0008f83004e01440708dae804f05ac79381b3000305ac0008daf00aa037c793400182d6009c02a8681000208641d68362800305ac0458ec7008e015c02a8f2700c23bcc1468639004e00f401a868101c6243c1ef84071f120eb47bc85c10002042421a8320811705ac013818d008e080401e8d271a5607fc14787510a5a044c15f87b2808f05ac02a80611de6009c01e8f27006a386c048808b1d8e07fc3a8844507be101c7c48f790b82488443888070cee011a045c16b1c363c9c7798639006a009c34081af0bde)) (q (ReplayFast.packedGroup 6 0x1c0e8867100d503a624383e502c6015408e829101d217ec00d848106da11b4000840d005601d407f800b057a10fc0a1868d07a103fe2fd800b1fad001e24383e502c6015408e829101d211b40f3802f0036120407f87dd0f9a070c107941300ea00ac1fe8006823b026c0b3806b056a052a003c00103ce171c017836d07ca121c14880ff0fba1f7c3e687ef076a001c21a86970239001e00081e70b8e00bc222813303da001c07b411d8252492a07fc0012782079a074c00102c601542fc831b003612040f385c708da00bc030820b03ba0e9499f887280ab006c0b18481025a00ac030846d03d2015404d83e5090e03a40b3806b0572052a074c02b00ea0a4402781e7005e058c00093c30fae1f7482087cd01fe504c07b843f041e03a42e88713023a0c6c2f7922b03720a1c185888e825b11b40f4804f00aa00040f3802f02c6026c1ef812d02b6010414893c30fbe1f0c8f0412d803612d4259848c824f150418041218366094c0b640ef8646002c06f822b043203bc2298455088e0004236825302da0d9c07cc09b02aa0a0a077c29301d70004236825327b205b2072c4b5005502e6143866305e202e434b86f30dce0d1c09e8309047200ac14d809b095e033409640b9896a0d1c01540918046002c048827305c2000417880f9055e0512048c00b004609cc17882870562048401f800100621aec18882e50b6a0d62011c02300d6048400081e100e7109c18d86c9061d01860d9806103fd008e113800e802f009400b8041005203bc25582c30046257c9d9844301720d6c03980d30772459a039c0b900e5008e035816320a203a42218023012202e616e8362812308f403980d31b12363c6be8357006e024405c40739a9e01cc23d402382c6069c07582d508aa034c0708e06802f005c04d8097014a42dc40480eb00d6034c06f80230479036e394835f1ee5019e03386cb0d7a0c6a033c06703b5035e06b819c80cf1afc18e403383a6036c0ae401b81ca0a7a007c00b001e006c056834100ce06cc07081db08a20db42469057005618bc1f681fe8037003c2dc8159006600043d0801b184a02a4052808d02e2049c1c7813b13760d441a780df028d0236044808d1481006e3d0800f0b720564019800102fa022432c82df0152029400d838f0276063a00dc17702fa006a0c7c9bb069d05660c7818d0b560794469817d1225053e4b88655130904ee17980810d51049e6528adc811b1954526401b93ba1954653400f8b7242dc02d81270276003c1a982fa801f023401c800f003645cc82b814f216e016c093854d027609cc0d781cd06a605620d7c1ff01b206ba0e6c1f503c607a20acc1f702b2077c0e7413b8b7204ec046419ba0ae19fc8b641458d760c4406982fe81f3080c06981ae806703e40f5803300d501861f6836c806707ac4af8033216e023402d812700c204ee2088413001e00e400d851722e5049e00780390036110a030c06106860eca019c33901f24414019895f0876066c1468145024e036c26b81da824f01840f3828f028a07fc0f480db03de049c0ed40f981f207ac4af81cd0a9a04ea0e6c0330b71066e16e8088827707749278054824f07340ac40f98066194407c854d00ae0ce421d8127011204ec4898b351666024c21e872b206a2cbc42f882f202208a459d413b81f2153419c843b024e4144019808902a2015c0f5809705be060c48b8b4d0402124c96087ab087d03e601980f920a2116402285d9121604ec2dc84428277131c2be8151205d03e6019895f01f2115409d826f07aa037c14c838302da066c3eb80df26460f62221c4790be50f6654c81e1039609d418843d581f2115409d826f006607ac4af81e706da05e40cd87d726462a640f081e904ea0c6a09dc033052503e60f58033027600ac20c85cf01f202b4033829f83b603840d940f9827600ac20c80f9082e0f5431440f98a5214b414f83d901f2076a0f5c34104f504ee22180e581ca037c0e9403388c2025c37886e90dae257c0f580e501c2079c147828d03fe06cc2a68057256a14b401981ef0686056409d93550f660e2c87d812880674ad41ef80570a9a00e40ff85c30636179c04b86b90c2e21cc3ec80250926024c019829083d7118404b86f10dde1ba436b895f03aa076c18e820d03d6037c2e181d30072153402b92b507be488443987d9004a124c049825d0067056c0198ffa88c31bc4377846101ca03641b0446183b6036c0a241eb8dde1ba423081eb01ca0832230c95f0dde03940ea445d83b607fc1f3836c82ab055402181570c55109e35f86bb03fd0dae0e5836b07da0eca165c36d05963cca191c419064600aa110c22108c10f4e5268377145d0cb61b18bc717922f542418bd085eb0ce42bb81a50b3501fe03f802a826704cc0ac42c587a600aa127c7a70009044632b8110846f14a4015422f80da159c2bb84c70a46473c3c68791013208ba11ac0751481045e0b88ade80cb01640328117046d03ae07582f50532093c0b640a18a8a028205dc62d02c502d62b5832c8117022c05a80ba82230de400040bb846a022e19c808b141e18440458567213e13e40a8816f00da025c07a80ba811743044668339239e0d8c210806d093e03d49c0808b02221412045d1cf067201b485c8567213e13e40a8816f012e109c0d288cd0aee12a4056844708aa) (ReplayFast.packedGroup 6 0x40ba043c007014a16c42d285ad02c615642938641042e05a40a9815101621ea404340b1800e16c42d285ad02c6156400fc57f06721084218401180724924247400782c6085c2d88011000e00e4924802900160dea003c02f042e001a008c1630c7e19042ce85a50692103c2cd85b10032007c00883bb02b500be0ab8387005e005c2b38232805f0e1c0b185a50b6216b429380e1005d021e05480fb017e492425f82231b9212fc111806381be3cfa017c5a50b6216b42ce8113002a3f1c136401782c618fc32085a50b3a0d242078552802b0e34043800b002a15b40568685031500560b1800b042e16c414980a50152005401782c7038a06f419380fb091e03cc0138016805f16c40058163052602a410b802f24922e8c905848f205a0e2c2b39410805f002c0b182930152021c2d8838d0c7e190410b838b016203ec192812b00c6002463e82230a52066a004c1630c7e190410b81bb01be34346858f3d1dba39e475b859b005e075c46b82750eb638fc00487c901ed02c600c84cd02a6485c2bc86d1223611d42cd891f0f4e093c015839d1752426479f8dc9074205d411a40078442001a043c163010e174c3778436810f058c22a85b1071a18fc3208217066e475c05280a9002a02c42cd838b010e0b1c062848f01e6154c18c80e90ace188c0d193c681d3475c90b84710b620cdc00a80a90c7e19042cd80f3065203ec07483050a5a42da062c0c5097e12f43d090c081d3475c2d88337002a03ac31f86410b3602a407d848f01e6247c2a982950632159c18687a70369021e2d88163066e02a405291d708aa190410b81bd01d2021a058c5b102c60cdc00a80a9014a11541c6830b0c7e190410b84fb099a131c07d80bf20a207149248069016203bc1b182df065903be2a5853919c2333c68b8d070d6a173418340eb8b4a1f9a074c5b1071a18fc32081c50256123c266855301c3159c3d3808a810f005405482c7162a0714193833901e6005e043801681af0f3417e868f0d5e35ba05cc3ed07d2082c37a833080f310b412f807881231e9c06e4079885a096c74d40738c1e096457f8f9a80df372c1f48fa080c30fbc1f38db904b23602028c41900561a9c1f783e71aa9011e0398000806716147a040319e5e0fb479c40058016123402880050066259419180910bbe19f40238435096600ac01880e101ae0ce499040478066014433e800b0086069c05c803d86720432018c033000a01444b28047068207ec00582f1050e01e40008061012200c42ef803d03a20dac03783ed189a1d341d64091a0aa014201ec079007a0014028803312ca0c8c1a081fb012204fa070c079000200f40028051006625941a081fb03a2011c1c18311028e080c0f982650b8a06ac35d874d207a4f3c30a40d780f2000401e800500a200cc4b2834103f6074402383830622051c0e5820303e6098c1d385c5035618d435d81870e9a12ea05cc005006601444b28323007a010c351815b013a2c542b3818d0d2e123c0b44079800a00cc028896501d500f6002803300a2259401e832280c307dc1d485b5039d0146019800500f20144155806106461b9c178406185561b8410382ee80a30184028409581c209c2030c00500f203b437080e904e2199c0304051800a01e401983230dce0cdc0198323000a02e403c80ed000209c411f80510b6a0b0412b837e80f3002c003800505420bc2003c033000a001c06b809500f20c441ac85cd005e0d0414981d1086a115408a831c81d7025407c407981ae0254003803300f203e40198383006e173404a80050682074410381cb245e1a7c0ae407981ae02540038033000a03fc19180eb005e0d0417881d1043a081c1438293086a03bc03c836503b2173402792190f5e507203cc02f01de04c403c802f0b9a04561f4833281d7035c01980ff0646173c04a80eb01c20a14134836104ba025c020815b08b6058434940eb816203aa07fc0d708aa025414940d7800e00cc002800104e2091412b837f032a035c3318061050e0d040e883a70002095c2e38635030a0aa4028804f0b6a17bc90c823f0fca0df43ec885507ea1c24458871f0311035e0008257000a00cc138819506fe0c8c0d086f70872035c3f882f100a20a1c0cf400785320b6c0038061000e03fc002869f0dee08e207fc0330582001c00085c505920a640028323047e11fc1f686bb0eb20edc18a82a705e1001e0198299012a001c07cc3370645001e070800703a903be0e383a905d2067c0e740e98b9e08c204ac033000a1bcc37683228067001404a800b05e2114407482a3006603ae07080d306c103a631680950037114400d827101c209da04ac62d008a1a8c31d801b04e20186069824c80ab000421780ed04ee1b1c11f403f8a92150c2a886928037116412140058036002c19b8004800f11543758292800b01ac0758007012a03a402a8679007e0184015801b064212cc2d98004807f006c01f806a81d7001c04a80e900aa19e400d80ef007e1144240811501aa03aa074c28f01be102204ac007051a08ec31680ee80ab001c0008095024201ac06f823b03d205e40038321086a006c01f8055052e0c6c0f08118812b001c021801b013612049ec84350ada050407c828702ae19ac1f080550c36175404a861f0f4204d406f811880ab03bc13e400788da037c0b1805501d2))) (q (q (ReplayFast.packedGroup 6 0x11c43d8023055a045427f84cd098e01a400985a301f5011e0e88063000e03f400680f3011215dc0908115023a042c00480470892019406b4047854e008a003c00d00c603c42ec802300124144137827b239e001c0974023801a042c0318567213e03cc01187a1001a018c00c810b0ace427c03680f10092054405280fd0aee04540d280e68047017c011800d0216018c2b3909f014a03f400c80f301e215dc0048047011e033c0278088808f033c04480a3008e013e8b3804f02e24e2404680731c69017e006810b00c6159c84f80a501e603c42bb81150012017c29a827b017e131c5938105016a01ac0a8839280d7048c28687410f41013e5538ad712922b62011c00d0216018c2b380a501fa006407980f10aee0474004802300be09ec027405f82ae2c9c828404f8bb2042429a80bf098e40bc0a880cf00d60dd48b34023801a042c0318567213e02940798089003203c42bb8121022a0474004804f0146058c011804708920e7c075831f151a0e4c0a8824a808f04e4359805f02ae1e2c48f80128047008c023404f81fa069402740ff86ea125a027c00d00c603cc08580a501fa022400c80f10242045408e800901fe0d74047804f02fa08b2027c0cf05be05f40bb89d51392464c345883f1c5e356c6f487f9027a013c14e408f8ace023c84f40ff8ace427c2bb806d02a201243d080e78f1a1e449af85b101cd03f619c806281ab0acc11340bfa0a2058a032c12906a1018e00587a901150036005800c803f153c0a980be801b00340568440801b007c2ec844f01fa04cc291800c803f007c2ee804502b9007e00f8045015a04c200fc0ad0a46408c024806300ca07240818025014a0ebc00f40658df6473a031c00b0012114402281310a4603f42ee9023239e058419d80a50956040c26388570ace0ce404481c9075e019409b804701aa018c9b081a106a603aa06ac32b00b614bc11287410699019622880450b0204c2031c08922ce057c169819f00ea11ea025c19702d61b34362830e8013002c02587a90096018c0448273050202b42448065232a0022032c1a308c90026025806301120a04056800901aa01940d192011f61035636486cb1f5a38cc90080d51b9d0026025808904e602b40d18f3f240200246cc40659c6e03546e9404b815a178402580fd02f2178481f804b015a441c07e827300c603fc0c68115239e1e8405a80650f22400a011c023138601aa031c5e1009602b407e812123da05e404482730f52068c0318002834712742528be483430e7c3088a0e833f0ee46ca419d801609aa089c1130211066e3d4851e832f05ac10686c306390656251812c818b0314250418f878204aa0c5ce271c461aec712406780ce000201dc03b078101ce521868b13f90186030807300dd031625180c483132fcc1bc8bc8830f122437f8088830b0e24084417b8d0a1e9a03bc0770f4d05e62b382370b0d05d61ee8701011104265dd817d021105b611b80f10b0d05562148154821328340848339177d059e110800482bb02b407e4159846e44aa0aac2c508ed015602a80ee82971a4422641478a8a06a20a2c21b06c1009e0a9802680cb048c032414382f60c22038c07104dd0506328841c827f0c5c0ec413d83e22fe2093c537024d00fe29e803e80a3181402840e381c6001205bc56d016d04ee33d816281630c4c1344013808a02c2006c013001904d61ef84c082670f7c1e1413187be0f12015c415005504b620b802a8257129c0154121880a00aa08ec407005504561fc802a821b0ef4015410b880600aa07fc525005503e61eb802a818b03146e440f78d721ea2079c4b9005503c6259802a81df106c00040eb9ede1ac435f86c91ed503a62d3800103fe094c0cb40db85b2425a03ec62709f601f40168ba308ee00ac06d82d704a2042c13440db8a9615246838d0b07ce17d2018c4190056036c07480311b2103a61f383ef1b1d036e20c80db005503861f383ed0375036e79c8d9307d23cc206cc43307960f9c22e89ed1ced03167d683ed1f3d01ce03980048163114482540879f72374c1f68fa480df3c047d4825904190186002806105a201bc1f482591df900f61b98004805f0ffc2054019895a00aa00ac7a9078e0f8c06d4011a55e48fa004c0df01a63842003c5b10b5a058c00382170012004431f924901f613343208015005e00642a98567014a00f48b98303004d00f601e85b10b5a058c0038217001218fc92480fb099a190400a802f003202a42cd830301e100f62d285b10b5a058c0038527042e0024008863f249203ec2668641002a00bc2ac80190aa6159c58a82cd0f5238ac06c8f3e803315f42bd83968013001c2d885a50b5a058c2ac85270b3a021c0b08167007a002426680190afa40ba004c0b1007a16c42d285ad02c6001c2ac80a9014a149c3208217017e04ac11184bf001102c60b186410c7e0bd4043403d8b5a00bc00a808723c616c42d28163000e15640b080a90a4e18fc320821707ee166c48f84cd007a2c5416684571a15021e00385b10b4a16b40b185590a4e190410b80870ace02c458a82cd03760cd406f8e06816316942d885ad02c6001c29380870b3a15640178015018a02c488a85b921e20e5a062c5a50b6216b40b180070a4e159c2ac80c7044612fc15f80088163021c2b391728033006426692170af2) (ReplayFast.packedGroup 6 0xd8c2e780ad007e028c057856d002e002c04480b702a60544029872f07b60b9a029c0cb00ae01ec0024049815a0d8c00b800b014e0e8c05a80d100cd005e1b180ad0092128c248800b002e041c029805900ce025615d860280b3002c02c8601011b05540c44059801612140c44053802e128c248800b068203b410f84850312001200bc01707460d04109821f0129005e2518491094a002c22d8053090a005c1a0821f02da001464f837918ad005e2e780a301260164046844b08b61164251800b007a02ac089801709e6049c06e862709f604b2024c00b015a0b640248d0d1a1603ac219802f031a1754048809301c903ae05680eb020f173c06a40eb815a002c024823b06610126005834104260124083827e8093002c0758341043e06ec1098049054602340698144820f03ac005801500ed041611b802a8017002c05641018d720fca004c6b9001103ce35c81c880fb1ae403e40f186aa059a075c6b905e103a635c817a80ef1ae403b403f8d7200fa072c38102110376175810881af125408440d58d7209e2068c3550441033e35c810481930d5419f40bf8d72144205cc6b90b9502d61aa824881671ae414940af8d7208c2051c6b906dd02860838108813f0d549e940938d721a6a048c6b90d29023e35c8684811b1ae4339408b8d7209aa044c6b90cdd021e35c889680ff1ae498840798d724c52032c3550359017e1aa887e80b311f4084404f8d721aca024c2410211011e35c86ac807b055c08440338d721e8200fc6b90f4d00761aa8394802b0e1c084400f870a0422005c033003a005405580a7008e115419d803d00160544167838b07220f24287845f10ea1e9c03280e4801700541108033003a02ac053804708aa0cec229803d0092092431583e5090e0374141800f091e007c03f800b0269012622a80150442000401980ab008e0cec01e8287013e08ec074813b101219dc23580110b7a074402783ab0cae1364044804d00d20392019c01502cd007600a8167067203c405580a7008e115419d83c100ae0b0c00a845501660224084805900210056055804708aa00f40ab80150066189c02f8577016603c42548339078201240448385067215dc00e80788093114c023803d09fa01241fd8369249101e603c8022803b022416c8583003901e606482bb0891017e01e838702ae017c22a804700f22d243d1826680f3115402387a30299012627e804880bf0054055804708aa0cec01e876906d2017c22f80e50dc6492403440658402015c01383c08067011c22a844708a6027c1f2848706cd00560ab845508a2011c002801508da0f94243807916921da4019806501661e84045406581ba02e40484033808e03940788090802b00f41c2823b002900760408f4c802b00cc02384550676114c01e8809002a07f4032401582ae05a40538809003a06f40df84ab01260052019c45508a2011c05980f10066022200ac00b00290196229804708aa114401e82870016022401980f100c900ce16c80330103195c008406582ae05a42ff80890f52021a023c03d050e002c1a08089008e06340a481fb0c26084c228845308aa01ac040815700ca05a42ff808724a21e9c3b48b48810f001421a80110cae4c7c2378fa509ce3b4a040c005021201ee1bb801080d702040574065807a0e14008804702ae15dc0a48b490ed203c4005845508a2184c1a082130112195c3d08086808f1154023803d0016022411c87a1070e042402c83910021016632b8498808f0a8401e401180220ce48b3403d807a010e00582f0807b011c01e8043008f027c04d8046807b091c2648059000a0324071845100f60b2c032806b06f200f4044810902ae023412c8ce916921da402f84a90d6624ec771408d80b2038c228800500f60b2c0358089019234545a4876900be12a4359893b1e9101ee22882d904a2097c044806b1dfd0196228805901c6032400282cb00d6019403d8577067203c45a4807502ae0f4a03dc7a908bd01ae07283ed08be1bd4074406588a20b2c02c80e30112019419c80f1095201d41f689fd06e2290a032c2f908bd017e3d3845e80b315b40538455008e01642a580c908d205a202cc455014e011c3138065030e016407280f10f51016605584550676029c023806900b201ec14440598156115419d806900b20174032805f00d6029c16180470c4e061c228856d06560854046816902ae0284084839907261d043269167028e13941f583770b060e6c8b8408d814e011c23480a7008e17fc0b08455030e111c2b683ab22ce45a4059858301121e2416c8657021e08247a4406b82564f7c034c0930781017e0558201223a015c02f8101031d019605380470c4e11542d780e900ca11cc88e406588aa029c2d7833b01560b0c03280b301e212a4044860b05b22aa40684065814e16bc22a845f0dc621da02fc56d08024d12027c00103d2094c0cc40498a062d22023c14b013d002611b8008804710941e04013866a062a006c51f0e0a0222004c19b0111001e004800d023a048407e8023000e004c05280470676058c02282cf01aa110a023c02305c6018c00980a501fa110c036808100920f3a009c00700460034090811d0012004c02382af10f5011e15582b6802700240068121023a011c07e81d103f2018c2bb81150216004c18f835080270024006811d0242)) (q (ReplayFast.packedGroup 6 0x4c0048025045d0026002800918ee318c01b8076801300140048a4d00b22912004c00500ea013460d833d0e6a01aa001c00300c6001e2bf80708007018c2b3857702a201b40208007002244ac3c680151ffa002427f8509013a000a00ac063000e004489587930f220e440c2838f0aee008488e8097045e0334442809f002a347c660832f01be0d5c68b805f00590056031800700da0e440c2838f01ea0ce403980170ebe006400a8c1918b6070462a4019800a00dc5c78fab1711005e62e801517210046036839100820ce42918044800f159c0328011010a0562000c00101fa283a000c77f003600e400d80190002003c3bf856700ca054427c8583000e05ba000c01b0032049400e80170026031c03a8ffd09f2031c7fe811f0a16142427f811b002601b402085670afa008c00086a901f61cb404d806f055e038a000c193032206c403f8d9f00020d5c6c340179792005c5e9401d80321dfc00e90e90022001e002877f0036159c0328019012e001c02a806d024a44ac8e78237010a01d4061803b1baa36fc01e83b11711006e0bf8bcc80331dfc08b801100c600142b38171239e427c5708adb00b208da00bc0570009004e00c8178800b004c00f8013002e060c002401780260ce40be801a8027004c0be8032802702040098035005600bc00b805d006208bc045c011239d017603680f500660fc4844805d108a0efc0c2401381020ce40094081830600ca00bc03302ee005a01cc0112255008e01c8022808b50dc0604007800e0114040405b807e00f4025909300b5022607f83628007000c0734087a28e0d8a042c363000603ca040c00302b501ce039836280ff000c0a7836280fb000c9af407b82d60d8a03cc3630006033a03bc17306c501c6001843080df000c121406b89da0d8a034c00309b9019e367836280cb023c1b1406185da0d8a02ec00317d5016e45d836280b3138c1b14057905a0d8a02ac08706c5014e001807f06c50146001807906c5013e4a48362809b4aac1b1404b99e20d8a024d28306c5011e8bd83628087013c1b1403f85be0d8a01ec68906c500de32a8362806b000c52d403380062f1a018c00317c500be0018a5e8057000c4724029893a0d8a013c60b06c5007e0018c508037000c53040178006274a00ac68b06c5004e0018be4802300cc1b1400d80060d8c05981108017040c1d7400982a215f446f859a800b3254001c0ad0012005c1b180050916000c0518341001a02140359172800700241a0800d0422001400b83630006002c245801104ee0a941a5818080230014004848b00160d040068211002e0d8c0018055092212948d680110472005400f40118012001400b800b05460232006c0050012005c1b1800300161284086800d00220a9406a848b01ee06040a185310d823ee2008c00d000a002c001801b094100360058005000618b425040058012005c1b183410006002c251800d0422001415182a5033a004a002c009068200341088003001600143168060800b002c00b8009068200341088335000a11641568050800b00241a0800d0422001400b83630946000c005802700de116422d80c501d20e44008402780120d040068211002e0d8c251800300160a8c19a8e22801b0d8c25180030016003469c820d1a7602f474e82611f5a3ea403b807108b60194050400d802e0d8c251800b005209dc22d827f01d20e440068011802e00441bb8014801b002c00b802701c200241b184a3005209dc051800d0682081414381d103aa076401b8b9b0fae410490a8360801b00e4006402980120d040058017004e038410283630c12128c0e882a3054a00a40ea81d906c2126c18e40298012005c0c883410016009c070820506c6181c251828703a200e42b6806b00d200440268377007a00ac01b8b9b0fae41040db8ce51da2338c014813e8057002400b8363032201ac00580110cae15b474f8cd719b23a84014c071068a03a2013c3630946002400b82a1001609dc22c8e991df609541b2401780860022006c05700d100261b182d9001a128c0058009005e026c0018175016a180c00780811e75003600680090176002c001800901de0b64006802f028212447a6803f058a0622006c0090016000c04a817480130b64001800b012611642258031002e01948af800d00ba0a2c013802b00120054080402780160b6400184590062003402d8057002e457c143808b0946036c73c8f2f1c0e238475b8037242a1ebc5cd400d80160b640018459006200e400b809b0116028c01484cd001a128c1e0841f00e2009a006c0170c86457c03284590126000c005800d0056002400a860102aa011a006c0030016133400b80650c86116c0498501058a01c4050804701d2003200bc00b05b2000c22c80310072116c0518093002e10dc06c840f08ce10cc1e582f7007e03e416281010f16026401a87ac807f000c005810501ed005e00582d90006116401880390896116c04880a3012602e405f85db024e01f4215804b01ca054403d4003815a000c1a0821f01e2005a001c00306c6005c056800b119a0b6400581191e7e12948d64003807e0d8c02480ad0ada0d2c00184a302d9000e08382d9001610cc703862701a6000a01fc36300b2012405681070146014c01f40598aee15ec00f4053801613c427d816501622e8c0ca403f8092) (q (ReplayFast.packedGroup 3 0x2c5004013800a000400480110ace019400680a9014a00fc0a883750112014c02880c900f20a3c499850e80230014000805b007e00dc033833902fa15844ff838b001e28941ba846280130014000800d0152029419c817d0ac200dc0048a6d0846013c0438a091062003c45f804880130ce447a806d0006002c53b4007800200140be8029007e003401b868100962244449903b105e4044024818500c60ce42b3800f014a0194054804308e643fc06b878311e9000e036800501ea01dc009400180c6001400180010afe0ce4003806918f2293c03680f50026009c03a80470116319a003c0070672000c036838f01ea) (ReplayFast.packedGroup 2 0x2000c04183392559000e00084df0002018c19c842100c600040028007005200fc0a8857d001a159c05280a9000606141ba808900c201443028079023201ec147850f0f1a40b4499807c80070014000800d01520294036833902fa00dc004805b0022000c009800f11aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30269 : (runProg 6 (evenMask 217) (s30269,get4 s30269 0) p30269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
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
  intro h8 h16 h26 h64 h70 h78 h90 h95 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,Z4973,Z1019,Z1019⟩,⟨Z1873,(R (R Z5643 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u113 Z2616 113),Z7108,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z181,Z3813,Z181,Z181⟩,⟨(R u70 Z1140 70),(R Z5051 u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2050,Z5792,Z2050,Z2050⟩,⟨Z2787,Z7432,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z486 78),Z4232,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1301 u90 90),(R Z5307 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2235 107),Z6454,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2889,Z7618,Z2889,Z2889⟩⟩,⟨⟨(R u16 Z796 16),(R Z4576 u96 96),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u95 Z1610 95),(R Z5532 u96 96),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R Z2456 u64 64),Z6811,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7782,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1035,(R (R Z4990 u26 26) u90 90),Z1035,Z1035⟩,⟨Z1890,(R Z5671 u96 96),Z1890,Z1890⟩,⟨Z2664,Z7152,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u95 Z1176 95),(R Z5219 u124 124),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨(R u8 Z2067 8),(R (R Z5850 u124 124) u126 126),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2820,(R Z7478 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u107 Z557 107),Z4400,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u95 Z1393 95),(R (R (R Z5349 u26 26) u90 90) u124 124),(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u43 Z2252 43),Z6578,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2971 u26 26),Z7653,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z921,(R Z4640 u124 124),Z921,Z921⟩,⟨(R u16 Z1639 16),(R Z5574 u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2509 113),Z6839,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),Z7823,(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3707,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1083,(R Z5013 u96 96),Z1083,Z1083⟩,⟨(R Z1967 u6 6),(R (R Z5758 u96 96) u124 124),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2713 113),Z7233,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z343,Z3878,Z343,Z343⟩,⟨(R u95 Z1192 95),(R (R (R Z5245 u26 26) u90 90) u126 126),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨(R Z2100 u72 72),Z6018,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2846,Z7532,Z2846,Z2846⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4449 u26 26) u90 90),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1431,(R Z5388 u126 126),Z1431,Z1431⟩,⟨(R u109 Z2319 109),Z6682,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3044 107),Z7678,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z970,(R (R Z4724 u124 124) u126 126),Z970,Z970⟩,⟨Z1774,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z6869,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3351,(R Z7851 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1113,(R Z5034 u126 126),Z1113,Z1113⟩,⟨Z2006,(R Z5774 u96 96),Z2006,Z2006⟩,⟨Z2756,Z7411,Z2756,Z2756⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4084 u96 96),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1223,(R (R Z5275 u96 96) u126 126),Z1223,Z1223⟩,⟨Z2203,Z6354,Z2203,Z2203⟩,⟨Z2873,Z7574,Z2873,Z2873⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4540,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u95 Z1503 95),(R (R (R Z5441 u26 26) u90 90) u126 126),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 Z2337 45),Z6779,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3117 45),Z7737,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z997,(R (R Z4939 u26 26) u90 90),Z997,Z997⟩,⟨Z1840,(R (R Z5624 u26 26) u90 90),Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z7073,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z4978,Z1023,Z1023⟩,⟨Z1877,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1877,Z1877⟩,⟨Z2640,Z7113,Z2640,Z2640⟩⟩,⟨⟨(R Z189 u72 72),Z3820,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1149,(R Z5055 u124 124),Z1149,Z1149⟩,⟨Z2055,(R (R Z5814 u124 124) u126 126),Z2055,Z2055⟩,⟨Z2796,Z7449,Z2796,Z2796⟩⟩,⟨⟨Z500,(R Z4246 u126 126),Z500,Z500⟩,⟨Z1306,(R Z5330 u96 96),Z1306,Z1306⟩,⟨(R u107 Z2239 107),Z6468,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2893,Z7627,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4588 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u95 Z1614 95),(R Z5545 u96 96),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R Z2484 u80 80),Z6818,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3238,Z7787,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1040,Z4997,Z1040,Z1040⟩,⟨(R u109 Z1918 109),(R Z5708 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2676 u124 124),Z7161,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3859,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1180,(R Z5232 u124 124),Z1180,Z1180⟩,⟨Z2077,(R (R Z5860 u124 124) u126 126),Z2077,Z2077⟩,⟨Z2830,(R Z7485 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z568,Z4404,Z568,Z568⟩,⟨(R u95 Z1398 95),(R Z5360 u124 124),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u107 Z2273 107),Z6587,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7657,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z932,Z4676,Z932,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5586 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),Z6849,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R (R Z3316 u96 96) u124 124) u126 126),Z7833,(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z3316 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,(R Z5017 u96 96),Z1093,Z1093⟩,⟨(R u70 Z1976 70),(R Z5762 u96 96),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2720 113),(R Z7237 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3883,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1201,Z5254,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6186,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,Z7536,Z2853,Z2853⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4460 u26 26) u90 90) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1437 u26 26),Z5399,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2323 109),(R Z6700 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3061,Z7682,Z3061,Z3061⟩⟩,⟨⟨Z984,Z4923,Z984,Z984⟩,⟨Z1781,(R (R (R Z5610 u26 26) u90 90) u96 96),Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R Z6873 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3412⟩⟩,⟨⟨⟨Z139,Z3767,Z139,Z139⟩,⟨(R u70 Z1127 70),(R Z5039 u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2021,(R Z5779 u96 96),Z2021,Z2021⟩,⟨Z2763,Z7418,Z2763,Z2763⟩⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,⟨Z1240,(R Z5282 u124 124),Z1240,Z1240⟩,⟨(R u43 Z2213 43),Z6404,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2877,Z7588,Z2877,Z2877⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4553 u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u95 Z1507 95),Z5463,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2360 109),Z6784,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3147 109),Z7759,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1001,Z4946,Z1001,Z1001⟩,⟨Z1850,(R (R (R Z5630 u26 26) u90 90) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2577 49),Z7079,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,(R (R Z4982 u26 26) u90 90),Z1027,Z1027⟩,⟨Z1882,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1882,Z1882⟩,⟨Z2648,(R Z7117 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z206 1),Z3826,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1155,(R Z5198 u96 96),Z1155,Z1155⟩,⟨(R u8 Z2059 8),(R Z5825 u124 124),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2807,Z7457,Z2807,Z2807⟩⟩,⟨⟨(R u43 Z531 43),(R Z4273 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1369,Z5335,Z1369,Z1369⟩,⟨(R u43 Z2243 43),Z6476,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2924 113),Z7634,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4606,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1618 95),(R (R Z5549 u96 96) u126 126),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u49 Z2492 49),Z6823,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u95 Z3244 95),Z7791,(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,Z5003,Z1063,Z1063⟩,⟨(R u109 Z1931 109),(R Z5716 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2680 u124 124),Z7165,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨Z1184,(R (R (R Z5237 u26 26) u90 90) u96 96),Z1184,Z1184⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨Z2836,Z7492,Z2836,Z2836⟩⟩,⟨⟨Z579,Z4420,Z579,Z579⟩,⟨Z1410,(R Z5375 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2300 45),(R Z6598 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,Z7668,Z2999,Z2999⟩⟩,⟨⟨Z941,Z4692,Z941,Z941⟩,⟨Z1742,(R (R Z5592 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2517 113),Z6853,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3324,(R Z7839 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1097,Z5023,Z1097,Z1097⟩,⟨(R u70 Z1982 70),(R (R Z5766 u96 96) u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2734,(R Z7264 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z351 u72 72),Z4056,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1210,(R Z5266 u126 126),Z1210,Z1210⟩,⟨Z2170,Z6304,Z2170,Z2170⟩,⟨(R Z2865 u64 64),(R Z7556 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4476 u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1464 u96 96) u124 124),Z5414,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2327 109),Z6738,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3074 u64 64),(R Z7686 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z989,Z4928,Z989,Z989⟩,⟨(R u43 Z1801 43),(R (R (R (R Z5614 u26 26) u90 90) u96 96) u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),Z6879,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3793,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1132,Z5043,Z1132,Z1132⟩,⟨Z2029,(R (R Z5783 u96 96) u124 124),Z2029,Z2029⟩,⟨Z2776,(R Z7422 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),(R Z4112 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5292,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u107 Z2226 107),Z6416,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2881,Z7600,Z2881,Z2881⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4558 u96 96),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1519,(R (R Z5515 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6789,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3163,Z7764,Z3163,Z3163⟩⟩,⟨⟨Z1005,Z4954,Z1005,Z1005⟩,⟨Z1858,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2590 49),Z7090,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,(R (R Z4986 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1886,(R Z5665 u96 96),Z1886,Z1886⟩,⟨Z2652,Z7140,Z2652,Z2652⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3830,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1164,Z5204,Z1164,Z1164⟩,⟨Z2063,(R Z5836 u124 124),Z2063,Z2063⟩,⟨Z2813,Z7468,Z2813,Z2813⟩⟩,⟨⟨(R u107 Z548 107),(R Z4383 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u95 Z1387 95),(R (R Z5343 u26 26) u90 90),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R u43 Z2247 43),Z6486,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2949,Z7648,Z2949,Z2949⟩⟩,⟨⟨(R Z905 u26 26),Z4620,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R u95 Z1622 95) u96 96),Z5567,(R (R u95 Z1622 95) u96 96),(R (R u95 Z1622 95) u96 96)⟩,⟨(R u49 Z2505 49),(R Z6828 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u95 Z3255 95),(R Z7796 u64 64),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3683,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1068,Z5008,Z1068,Z1068⟩,⟨Z1955,(R Z5754 u96 96),Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R Z7172 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z320,Z3874,Z320,Z320⟩,⟨(R u95 Z1188 95),(R (R Z5241 u26 26) u90 90),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2092,Z6005,Z2092,Z2092⟩,⟨Z2840,Z7507,Z2840,Z2840⟩⟩,⟨⟨Z594,(R (R (R Z4432 u26 26) u90 90) u96 96),Z594,Z594⟩,⟨Z1420,(R (R Z5379 u96 96) u124 124),Z1420,Z1420⟩,⟨(R u109 Z2314 109),Z6654,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3018 43),Z7673,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z960,(R Z4704 u126 126),Z960,Z960⟩,⟨Z1756,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6865,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,(R Z7845 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1104,Z5028,Z1104,Z1104⟩,⟨(R u70 Z1988 70),(R Z5770 u96 96),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2750,Z7401,Z2750,Z2750⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z4070 u26 26) u90 90),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u8 Z1217 8),(R Z5270 u96 96),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2178,Z6328,Z2178,Z2178⟩,⟨Z2869,Z7569,Z2869,Z2869⟩⟩,⟨⟨(R u109 Z657 109),Z4520,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u95 Z1493 95),(R (R Z5437 u26 26) u90 90),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u45 Z2331 45),Z6743,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3078 u64 64),(R Z7704 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z993,Z4933,Z993,Z993⟩,⟨(R u107 Z1827 107),(R (R Z5620 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),Z7041,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3489⟩⟩,⟨⟨⟨Z165,Z3799,Z165,Z165⟩,⟨Z1136,Z5047,Z1136,Z1136⟩,⟨Z2046,(R (R Z5787 u96 96) u124 124),Z2046,Z2046⟩,⟨Z2783,Z7428,Z2783,Z2783⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4202 u26 26) u90 90),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1267,(R Z5300 u124 124),Z1267,Z1267⟩,⟨(R u107 Z2230 107),Z6434,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2885,(R Z7604 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4564 u96 96),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1534,(R (R (R Z5519 u26 26) u90 90) u126 126),Z1534,Z1534⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6800,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3181 u64 64),Z7778,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1009,Z4967,Z1009,Z1009⟩,⟨Z1864,(R (R Z5639 u26 26) u90 90),Z1864,Z1864⟩,⟨(R u113 Z2604 113),Z7101,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3557,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1020,Z4974,Z1020,Z1020⟩,⟨Z1874,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1874,Z1874⟩,⟨(R u113 Z2617 113),Z7109,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z182,Z3816,Z182,Z182⟩,⟨(R u70 Z1141 70),(R Z5052 u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2052,Z5798,Z2052,Z2052⟩,⟨Z2790,(R Z7433 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u78 Z492 78),Z4236,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1302 u90 90),(R (R Z5310 u124 124) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2236 107),Z6458,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2890,Z7619,Z2890,Z2890⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4580 u96 96) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u95 Z1611 95),(R Z5542 u96 96),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨Z2478,Z6812,Z2478,Z2478⟩,⟨(R (R Z3235 u31 31) u64 64),Z7783,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1036,Z4993,Z1036,Z1036⟩,⟨(R u45 Z1892 45),Z5679,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,Z7158,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1177,Z5221,Z1177,Z1177⟩,⟨(R u8 Z2068 8),(R Z5851 u124 124),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2821,Z7479,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z558 107),Z4401,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1394,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1394,Z1394⟩,⟨(R u107 Z2269 107),Z6580,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2972 u26 26),Z7654,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z922,(R Z4644 u126 126),Z922,Z922⟩,⟨(R u16 Z1642 16),Z5577,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2510 113),Z6842,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),Z7825,(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3708,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1089,(R Z5014 u96 96),Z1089,Z1089⟩,⟨(R Z1969 u6 6),(R (R Z5759 u96 96) u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2714 113),Z7234,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,⟨Z1193,(R (R Z5246 u26 26) u90 90),Z1193,Z1193⟩,⟨(R Z2101 u72 72),Z6118,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2847,Z7533,Z2847,Z2847⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4450 u26 26) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1432,Z5390,Z1432,Z1432⟩,⟨(R u109 Z2320 109),Z6690,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3045 107),Z7679,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z971,(R Z4728 u124 124),Z971,Z971⟩,⟨Z1778,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2526 49),Z6870,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,(R Z7852 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1119 u6 6),Z5035,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2017,(R (R Z5776 u96 96) u124 124),Z2017,Z2017⟩,⟨Z2757,Z7413,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z372 8),Z4088,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1228,(R Z5276 u96 96),Z1228,Z1228⟩,⟨Z2204,Z6378,Z2204,Z2204⟩,⟨Z2874,Z7575,Z2874,Z2874⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4544 u124 124),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u95 Z1504 95),Z5443,(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u109 Z2356 109),Z6780,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3121 45),Z7738,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z998,Z4940,Z998,Z998⟩,⟨Z1841,(R (R Z5626 u26 26) u90 90),Z1841,Z1841⟩,⟨Z2574,Z7076,Z2574,Z2574⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1024,(R (R Z4979 u26 26) u90 90),Z1024,Z1024⟩,⟨Z1879,(R (R (R Z5648 u26 26) u90 90) u126 126),Z1879,Z1879⟩,⟨Z2645,Z7114,Z2645,Z2645⟩⟩,⟨⟨(R Z190 u72 72),Z3821,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1151,(R Z5056 u126 126),Z1151,Z1151⟩,⟨(R u8 Z2056 8),(R Z5815 u124 124),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2797,Z7454,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z503 78),(R Z4248 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1360,Z5331,Z1360,Z1360⟩,⟨(R u107 Z2240 107),Z6470,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u49 Z2898 49),Z7628,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4592,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 Z1615 95),(R Z5546 u96 96),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R Z2485 u80 80),Z6819,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3239,Z7788,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z35,Z3656,Z35,Z35⟩,⟨Z1041,(R Z4999 u124 124),Z1041,Z1041⟩,⟨(R u109 Z1924 109),(R Z5709 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,(R Z7162 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3860,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1181,Z5234,Z1181,Z1181⟩,⟨Z2078,(R Z5861 u124 124),Z2078,Z2078⟩,⟨Z2833,(R Z7487 u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z571 16),Z4408,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u95 Z1399 95),Z5364,(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u107 Z2275 107),Z6588,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7658,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z933 u90 90),Z4680,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5587 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),Z6850,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3318,Z7834,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1094,(R (R Z5018 u96 96) u124 124),Z1094,Z1094⟩,⟨(R u70 Z1979 70),(R Z5763 u96 96),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2725 113),Z7259,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3884,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1203,(R Z5256 u126 126),Z1203,Z1203⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6298,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,(R Z7538 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4462 u26 26) u90 90) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,Z5402,Z1447,Z1447⟩,⟨(R u109 Z2324 109),Z6733,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3066,Z7683,Z3066,Z3066⟩⟩,⟨⟨Z985,(R (R Z4924 u26 26) u90 90),Z985,Z985⟩,⟨Z1782,(R (R (R Z5611 u26 26) u90 90) u96 96),Z1782,Z1782⟩,⟨(R u49 Z2531 49),Z6874,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3413⟩⟩,⟨⟨⟨Z141,Z3769,Z141,Z141⟩,⟨Z1128,(R Z5040 u126 126),Z1128,Z1128⟩,⟨Z2023,(R (R Z5780 u96 96) u124 124),Z2023,Z2023⟩,⟨Z2764,Z7419,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1248 u72 72) u96 96),Z5284,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u43 Z2222 43),Z6406,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,Z7593,Z2878,Z2878⟩⟩,⟨⟨Z724,(R Z4554 u96 96),Z724,Z724⟩,⟨Z1509,Z5473,Z1509,Z1509⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6786,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3150 109),Z7760,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1002,Z4947,Z1002,Z1002⟩,⟨Z1851,(R (R Z5631 u26 26) u90 90),Z1851,Z1851⟩,⟨(R u49 Z2578 49),Z7083,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1028,(R (R Z4983 u26 26) u90 90),Z1028,Z1028⟩,⟨Z1883,Z5655,Z1883,Z1883⟩,⟨Z2649,Z7128,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z211 1),Z3827,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1158,Z5199,Z1158,Z1158⟩,⟨Z2060,Z5828,Z2060,Z2060⟩,⟨Z2808,Z7458,Z2808,Z2808⟩⟩,⟨⟨(R u107 Z542 107),(R Z4274 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1374,Z5336,Z1374,Z1374⟩,⟨(R u43 Z2244 43),Z6478,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2928 113),Z7641,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4608,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u95 Z1619 95) u96 96),(R Z5550 u96 96),(R (R u95 Z1619 95) u96 96),(R (R u95 Z1619 95) u96 96)⟩,⟨(R u49 Z2495 49),Z6824,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u95 Z3246 95),Z7792,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,Z5004,Z1064,Z1064⟩,⟨Z1939,Z5724,Z1939,Z1939⟩,⟨Z2681,(R Z7166 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z308 8),Z3866,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u95 Z1185 95),(R (R Z5238 u26 26) u90 90),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2086,Z5984,Z2086,Z2086⟩,⟨Z2837,Z7502,Z2837,Z2837⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4426 u26 26) u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1413,(R Z5376 u96 96),Z1413,Z1413⟩,⟨(R u45 Z2309 45),(R Z6599 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3005 43),Z7669,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z957,Z4696,Z957,Z957⟩,⟨Z1748,(R (R Z5593 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u113 Z2518 113),Z6854,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3326,(R Z7841 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1099,Z5024,Z1099,Z1099⟩,⟨(R u70 Z1984 70),(R Z5767 u96 96),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2742,Z7288,Z2742,Z2742⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4058,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u8 Z1211 8),Z5267,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2175,Z6314,Z2175,Z2175⟩,⟨(R Z2866 u64 64),(R Z7563 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4480,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R Z5418 u26 26) u90 90),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u109 Z2328 109),Z6739,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3075 u64 64),(R Z7687 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z990,Z4929,Z990,Z990⟩,⟨(R u107 Z1815 107),(R (R (R (R Z5615 u26 26) u90 90) u96 96) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R Z6880 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3794,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u70 Z1133 70),(R Z5044 u124 124),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2032,(R (R Z5784 u96 96) u126 126),Z2032,Z2032⟩,⟨Z2779,Z7424,Z2779,Z2779⟩⟩,⟨⟨Z455,(R Z4116 u126 126),Z455,Z455⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z5295 u124 124),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u107 Z2227 107),Z6422,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2882,Z7601,Z2882,Z2882⟩⟩,⟨⟨(R u16 Z783 16),(R Z4560 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1521,(R (R Z5516 u26 26) u90 90),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6794,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3176,(R Z7768 u64 64),Z3176,Z3176⟩⟩,⟨⟨Z1006,Z4961,Z1006,Z1006⟩,⟨Z1859,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2591 49),Z7095,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R (R Z4987 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1887,(R Z5666 u96 96),Z1887,Z1887⟩,⟨Z2653,Z7141,Z2653,Z2653⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3831,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1167,(R Z5205 u124 124),Z1167,Z1167⟩,⟨(R u8 Z2064 8),(R Z5840 u124 124),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2816,Z7470,Z2816,Z2816⟩⟩,⟨⟨(R u107 Z551 107),(R Z4384 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1388,(R (R Z5345 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u43 Z2248 43),(R Z6490 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2952,Z7649,Z2952,Z2952⟩⟩,⟨⟨Z906,Z4630,Z906,Z906⟩,⟨(R (R u95 Z1623 95) u96 96),(R Z5569 u124 124),(R (R u95 Z1623 95) u96 96),(R (R u95 Z1623 95) u96 96)⟩,⟨(R u113 Z2506 113),Z6830,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3258,Z7819,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R Z5010 u126 126),Z1070,Z1070⟩,⟨Z1964,(R Z5755 u96 96),Z1964,Z1964⟩,⟨(R u49 Z2700 49),Z7218,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z340,Z3875,Z340,Z340⟩,⟨(R u95 Z1189 95),(R (R Z5242 u26 26) u90 90),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨(R Z2097 u72 72),Z6006,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2841,Z7522,Z2841,Z2841⟩⟩,⟨⟨Z599,(R (R Z4444 u26 26) u90 90),Z599,Z599⟩,⟨Z1422,(R (R Z5380 u96 96) u126 126),Z1422,Z1422⟩,⟨(R u109 Z2315 109),Z6656,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3019 43),Z7674,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z962,Z4708,Z962,Z962⟩,⟨Z1768,(R (R (R Z5598 u26 26) u90 90) u96 96),Z1768,Z1768⟩,⟨Z2522,Z6866,Z2522,Z2522⟩,⟨Z3335,(R Z7847 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1106,Z5031,Z1106,Z1106⟩,⟨(R u70 Z1989 70),(R (R Z5771 u96 96) u124 124),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2752,Z7402,Z2752,Z2752⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z4072 u26 26) u90 90),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1218 8),(R Z5271 u96 96),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2195,Z6334,Z2195,Z2195⟩,⟨Z2870,Z7571,Z2870,Z2870⟩⟩,⟨⟨(R u109 Z659 109),Z4524,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u95 Z1494 95),(R (R Z5438 u26 26) u90 90),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u45 Z2332 45),Z6745,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,Z7734,Z3105,Z3105⟩⟩,⟨⟨Z994,(R Z4934 u124 124),Z994,Z994⟩,⟨(R u107 Z1828 107),(R (R Z5621 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),Z7069,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3491⟩⟩,⟨⟨⟨Z175,Z3800,Z175,Z175⟩,⟨(R u70 Z1137 70),(R Z5048 u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2047,(R (R Z5788 u96 96) u126 126),Z2047,Z2047⟩,⟨(R Z2784 u126 126),Z7429,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4204 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1275 u26 26),(R Z5301 u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2232 107),Z6438,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2886,Z7612,Z2886,Z2886⟩⟩,⟨⟨(R u16 Z787 16),(R Z4568 u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u78 Z1553 78),(R Z5522 u96 96),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6801,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3182 u64 64),Z7779,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1016,Z4968,Z1016,Z1016⟩,⟨Z1866,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2605 113),Z7102,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,(R Z4976 u124 124),Z1021,Z1021⟩,⟨Z1875,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1875,Z1875⟩,⟨Z2628,Z7111,Z2628,Z2628⟩⟩,⟨⟨Z187,Z3817,Z187,Z187⟩,⟨Z1143,Z5053,Z1143,Z1143⟩,⟨(R u8 Z2053 8),Z5802,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2791,Z7444,Z2791,Z2791⟩⟩,⟨⟨(R u78 Z496 78),Z4240,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1304 u90 90),(R Z5311 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2237 107),Z6460,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2891,(R Z7622 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4582 u96 96) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1612 95),(R Z5543 u96 96),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨Z2482,Z6813,Z2482,Z2482⟩,⟨(R (R Z3236 u31 31) u64 64),Z7784,(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,Z4995,Z1037,Z1037⟩,⟨(R u45 Z1899 45),Z5687,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2673,Z7159,Z2673,Z2673⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3854,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1178,(R (R Z5222 u26 26) u90 90),Z1178,Z1178⟩,⟨(R u8 Z2069 8),(R Z5852 u126 126),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2823,Z7483,Z2823,Z2823⟩⟩,⟨⟨Z565,Z4402,Z565,Z565⟩,⟨Z1395,(R Z5353 u96 96),Z1395,Z1395⟩,⟨(R u107 Z2270 107),Z6585,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7655,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z930 u90 90),Z4648,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1647 u31 31) u64 64),(R Z5578 u124 124),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u113 Z2511 113),Z6843,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z7829 u64 64),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3710,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1090,(R Z5015 u96 96),Z1090,Z1090⟩,⟨Z1970,(R Z5760 u96 96),Z1970,Z1970⟩,⟨(R u113 Z2718 113),Z7235,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z345,Z3881,Z345,Z345⟩,⟨(R u95 Z1194 95),Z5249,(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6122,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2850,Z7534,Z2850,Z2850⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4452 u26 26) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1433,Z5392,Z1433,Z1433⟩,⟨(R u109 Z2321 109),Z6694,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3047 u124 124),Z7680,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z979,Z4921,Z979,Z979⟩,⟨Z1779,(R (R (R Z5608 u26 26) u90 90) u96 96),Z1779,Z1779⟩,⟨(R u49 Z2528 49),Z6871,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1122,Z5036,Z1122,Z1122⟩,⟨Z2018,(R (R Z5777 u96 96) u126 126),Z2018,Z2018⟩,⟨Z2759,Z7414,Z2759,Z2759⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4090,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1231,Z5279,Z1231,Z1231⟩,⟨Z2206,Z6380,Z2206,Z2206⟩,⟨Z2875,Z7576,Z2875,Z2875⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4548 u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u95 Z1505 95),(R Z5451 u124 124),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u109 Z2357 109),Z6781,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3143 109),(R Z7740 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z999,(R Z4942 u96 96),Z999,Z999⟩,⟨Z1843,(R (R Z5627 u26 26) u90 90),Z1843,Z1843⟩,⟨Z2575,Z7077,Z2575,Z2575⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R (R Z4980 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1880,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1880,Z1880⟩,⟨Z2646,Z7115,Z2646,Z2646⟩⟩,⟨⟨(R Z192 u72 72),Z3823,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1152,Z5194,Z1152,Z1152⟩,⟨Z2057,Z5818,Z2057,Z2057⟩,⟨Z2802,Z7455,Z2802,Z2802⟩⟩,⟨⟨(R Z509 u90 90),Z4252,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1362,Z5332,Z1362,Z1362⟩,⟨(R u107 Z2241 107),Z6472,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u49 Z2902 49),(R Z7629 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4600,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1616 95),(R Z5547 u96 96),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u49 Z2490 49),Z6820,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u95 Z3241 95),Z7789,(R u95 Z3241 95),(R u95 Z3241 95)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,Z5001,Z1044,Z1044⟩,⟨(R u109 Z1925 109),(R Z5710 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2678 u124 124),Z7163,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3861,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u95 Z1182 95),(R (R Z5235 u26 26) u90 90),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2080,(R Z5863 u124 124),Z2080,Z2080⟩,⟨Z2834,(R Z7488 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z576 16),(R Z4412 u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u95 Z1403 95),(R Z5373 u96 96),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2277 107),Z6590,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7659 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4682 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5588 u26 26) u90 90) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),Z6851,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,(R Z7836 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z1095,(R (R Z5019 u96 96) u126 126),Z1095,Z1095⟩,⟨Z1980,(R Z5764 u96 96),Z1980,Z1980⟩,⟨(R u113 Z2726 113),Z7260,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3885,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u8 Z1204 8),(R Z5258 u96 96),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6300,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,Z7552,Z2859,Z2859⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),Z5403,(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨(R u109 Z2325 109),Z6735,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3067,(R Z7684 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z986,Z4926,Z986,Z986⟩,⟨Z1784,(R (R (R Z5612 u26 26) u90 90) u96 96),Z1784,Z1784⟩,⟨(R u49 Z2532 49),Z6876,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3773,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u70 Z1129 70),Z5041,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2025,(R (R Z5781 u96 96) u126 126),Z2025,Z2025⟩,⟨Z2770,Z7420,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z414 1),Z4108,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1249 u96 96),(R Z5289 u124 124),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R u43 Z2223 43),Z6410,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2879,Z7598,Z2879,Z2879⟩⟩,⟨⟨(R u95 Z764 95),(R Z4555 u96 96),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1510,Z5495,Z1510,Z1510⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6787,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3151 109),Z7761,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1003,(R Z4949 u124 124),Z1003,Z1003⟩,⟨Z1853,(R (R Z5632 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z7086,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1029,(R (R Z4984 u26 26) u90 90),Z1029,Z1029⟩,⟨Z1884,(R Z5663 u96 96),Z1884,Z1884⟩,⟨Z2650,Z7132,Z2650,Z2650⟩⟩,⟨⟨(R u1 Z213 1),Z3828,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1160,Z5201,Z1160,Z1160⟩,⟨Z2061,(R Z5830 u126 126),Z2061,Z2061⟩,⟨Z2809,Z7459,Z2809,Z2809⟩⟩,⟨⟨(R u107 Z545 107),(R Z4275 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1383 u31 31),Z5339,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2245 43),Z6480,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,Z7643,Z2946,Z2946⟩⟩,⟨⟨Z883,(R Z4612 u124 124),Z883,Z883⟩,⟨(R (R u95 Z1620 95) u96 96),Z5554,(R (R u95 Z1620 95) u96 96),(R (R u95 Z1620 95) u96 96)⟩,⟨(R u49 Z2496 49),Z6825,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3248,(R Z7793 u64 64),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,Z5006,Z1065,Z1065⟩,⟨Z1943,Z5726,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z7167,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3868,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1186,(R (R Z5239 u26 26) u90 90),Z1186,Z1186⟩,⟨Z2087,Z5994,Z2087,Z2087⟩,⟨Z2838,Z7503,Z2838,Z2838⟩⟩,⟨⟨Z589,(R (R Z4428 u26 26) u90 90),Z589,Z589⟩,⟨Z1418,(R Z5377 u96 96),Z1418,Z1418⟩,⟨(R u45 Z2312 45),(R Z6600 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3009 43),Z7671,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z958,(R Z4699 u124 124),Z958,Z958⟩,⟨Z1754,(R (R Z5594 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R Z6855 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3327,(R Z7842 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1100,(R Z5026 u124 124),Z1100,Z1100⟩,⟨(R u70 Z1985 70),(R Z5768 u96 96),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2748,Z7398,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z359 8),Z4066,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1213 8),(R Z5268 u96 96),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2176,Z6316,Z2176,Z2176⟩,⟨Z2867,(R Z7566 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4496,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1466,(R (R (R Z5433 u26 26) u90 90) u96 96),Z1466,Z1466⟩,⟨Z2329,Z6741,Z2329,Z2329⟩,⟨Z3076,Z7700,Z3076,Z3076⟩⟩,⟨⟨Z991,Z4930,Z991,Z991⟩,⟨(R u107 Z1818 107),(R (R (R Z5616 u26 26) u90 90) u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R Z6882 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3795,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1134,(R Z5045 u126 126),Z1134,Z1134⟩,⟨Z2043,(R Z5785 u96 96),Z2043,Z2043⟩,⟨(R Z2781 u126 126),Z7425,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,⟨(R (R Z1253 u72 72) u96 96),Z5297,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u107 Z2228 107),Z6426,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2883,Z7602,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z784 16),(R Z4562 u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1523,(R (R Z5517 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6796,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3179 u64 64),Z7776,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1007,(R Z4963 u124 124),Z1007,Z1007⟩,⟨Z1862,(R (R Z5637 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2602 113),Z7097,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1033,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1033,Z1033⟩,⟨Z1888,(R Z5667 u96 96),Z1888,Z1888⟩,⟨Z2654,Z7142,Z2654,Z2654⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3842,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1173 u31 31),(R (R Z5209 u26 26) u90 90),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u8 Z2065 8),Z5843,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2817,Z7474,Z2817,Z2817⟩⟩,⟨⟨(R u107 Z554 107),Z4388,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u95 Z1391 95),(R (R Z5347 u26 26) u90 90),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u43 Z2250 43),(R Z6492 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2958,Z7650,Z2958,Z2958⟩⟩,⟨⟨(R Z907 u26 26),Z4632,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1636,(R Z5570 u126 126),Z1636,Z1636⟩,⟨(R u113 Z2507 113),Z6833,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3298,Z7821,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z5011,Z1076,Z1076⟩,⟨(R Z1965 u6 6),(R Z5756 u96 96),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2708 113),Z7229,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z341,Z3876,Z341,Z341⟩,⟨Z1190,(R (R Z5243 u26 26) u90 90),Z1190,Z1190⟩,⟨(R Z2098 u72 72),Z6007,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2843,Z7525,Z2843,Z2843⟩⟩,⟨⟨Z605,(R (R Z4446 u26 26) u90 90),Z605,Z605⟩,⟨Z1423,(R Z5381 u96 96),Z1423,Z1423⟩,⟨(R u109 Z2316 109),Z6674,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3037 107),Z7675,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z967,(R Z4712 u124 124),Z967,Z967⟩,⟨Z1769,(R (R Z5602 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u49 Z2523 49),Z6867,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3337,(R Z7848 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,Z5032,Z1108,Z1108⟩,⟨Z1990,(R (R Z5772 u96 96) u126 126),Z1990,Z1990⟩,⟨Z2754,Z7405,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z363 8),Z4076,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1220 8),(R Z5273 u96 96),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2201,Z6336,Z2201,Z2201⟩,⟨Z2871,Z7572,Z2871,Z2871⟩⟩,⟨⟨(R u109 Z660 109),Z4532,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u95 Z1496 95),(R (R Z5439 u26 26) u90 90),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u45 Z2334 45),Z6755,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3108 45),Z7735,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z995,(R Z4935 u126 126),Z995,Z995⟩,⟨Z1833,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z7070,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3493⟩⟩,⟨⟨⟨Z176,Z3810,Z176,Z176⟩,⟨(R u70 Z1138 70),(R Z5049 u126 126),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2048,Z5789,Z2048,Z2048⟩,⟨(R Z2785 u126 126),Z7430,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4220,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1278 u26 26),(R Z5304 u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2233 107),Z6442,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2887,Z7613,Z2887,Z2887⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4570 u96 96),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z5526,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6806,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3184 u64 64),Z7780,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1017,(R Z4969 u96 96),Z1017,Z1017⟩,⟨Z1869,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z7103,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1022,(R Z4977 u126 126),Z1022,Z1022⟩,⟨Z1876,(R (R Z5646 u26 26) u90 90),Z1876,Z1876⟩,⟨Z2634,Z7112,Z2634,Z2634⟩⟩,⟨⟨(R Z188 u72 72),Z3818,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1148,(R (R Z5054 u124 124) u126 126),Z1148,Z1148⟩,⟨Z2054,Z5807,Z2054,Z2054⟩,⟨Z2795,Z7448,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z498 78),(R Z4244 u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1305 u90 90),(R (R Z5314 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2238 107),Z6466,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2892,Z7623,Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4584 u96 96) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 Z1613 95),(R Z5544 u96 96),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R Z2483 u80 80),Z6814,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3237 u31 31),(R Z7786 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,Z4996,Z1038,Z1038⟩,⟨(R u45 Z1904 45),(R Z5696 u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2675 u124 124),Z7160,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3858,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u95 Z1179 95),(R Z5225 u96 96),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z2076,(R Z5858 u126 126),Z2076,Z2076⟩,⟨Z2827,Z7484,Z2827,Z2827⟩⟩,⟨⟨(R u16 Z566 16),Z4403,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u95 Z1397 95),Z5358,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2272 107),Z6586,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7656,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z931 u90 90),Z4675,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5579 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),Z6846,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7832 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1091,(R Z5016 u96 96),Z1091,Z1091⟩,⟨(R u70 Z1973 70),(R Z5761 u96 96),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2719 113),Z7236,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z346,Z3882,Z346,Z346⟩,⟨Z1197,Z5252,Z1197,Z1197⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6182,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,Z7535,Z2852,Z2852⟩⟩,⟨⟨Z615,(R (R (R Z4458 u26 26) u90 90) u124 124),Z615,Z615⟩,⟨(R Z1434 u26 26),Z5393,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2322 109),(R Z6698 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3054,(R Z7681 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z983,Z4922,Z983,Z983⟩,⟨Z1780,(R (R (R Z5609 u26 26) u90 90) u96 96),Z1780,Z1780⟩,⟨(R u49 Z2529 49),Z6872,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1124 70),Z5037,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2020,(R Z5778 u96 96),Z2020,Z2020⟩,⟨Z2760,Z7417,Z2760,Z2760⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z4092,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1234,Z5281,Z1234,Z1234⟩,⟨(R u43 Z2212 43),Z6402,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2876,(R Z7577 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4552,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u95 Z1506 95),Z5453,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6783,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3145 109),Z7750,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1000,Z4943,Z1000,Z1000⟩,⟨Z1849,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z7078,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1026,(R (R (R Z4981 u26 26) u90 90) u96 96),Z1026,Z1026⟩,⟨Z1881,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1881,Z1881⟩,⟨Z2647,Z7116,Z2647,Z2647⟩⟩,⟨⟨(R Z193 u72 72),Z3825,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1154,(R (R Z5195 u26 26) u90 90),Z1154,Z1154⟩,⟨(R u8 Z2058 8),Z5819,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2806,Z7456,Z2806,Z2806⟩⟩,⟨⟨(R u43 Z522 43),Z4266,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1368,Z5333,Z1368,Z1368⟩,⟨Z2242,Z6474,Z2242,Z2242⟩,⟨(R u113 Z2921 113),(R Z7632 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 Z1617 95),(R (R Z5548 u96 96) u124 124),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u49 Z2491 49),Z6822,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3242,(R Z7790 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1062,(R Z5002 u96 96),Z1062,Z1062⟩,⟨(R u109 Z1930 109),(R Z5712 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2679 u124 124),Z7164,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3862,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u95 Z1183 95),(R (R Z5236 u26 26) u90 90),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z2081,Z5978,Z2081,Z2081⟩,⟨Z2835,Z7489,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z577 16),(R Z4416 u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u95 Z1404 95),(R Z5374 u96 96),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u45 Z2299 45),(R Z6597 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7667,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z936,(R Z4684 u124 124),Z936,Z936⟩,⟨Z1731,(R (R Z5590 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z6852,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3322,Z7837,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,(R Z5020 u96 96),Z1096,Z1096⟩,⟨Z1981,(R (R Z5765 u96 96) u124 124),Z1981,Z1981⟩,⟨Z2731,Z7261,Z2731,Z2731⟩⟩,⟨⟨(R Z350 u72 72),Z3886,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u8 Z1209 8),Z5260,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2155,Z6302,Z2155,Z2155⟩,⟨(R Z2864 u64 64),Z7553,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u45 Z638 45),Z4472,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),Z5408,(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨(R u109 Z2326 109),Z6736,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3073 u64 64),Z7685,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z988,(R Z4927 u96 96),Z988,Z988⟩,⟨(R u43 Z1789 43),(R (R (R Z5613 u26 26) u90 90) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R Z6877 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3774,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u70 Z1131 70),Z5042,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2026,(R Z5782 u96 96),Z2026,Z2026⟩,⟨Z2773,Z7421,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),(R Z4110 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1250 u72 72),(R Z5290 u126 126),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u43 Z2225 43),Z6414,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2880,Z7599,Z2880,Z2880⟩⟩,⟨⟨(R Z772 u80 80),(R Z4556 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1517,(R (R (R Z5511 u26 26) u90 90) u96 96),Z1517,Z1517⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6788,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3153 u126 126),Z7763,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1004,(R (R Z4953 u26 26) u90 90),Z1004,Z1004⟩,⟨Z1856,(R (R Z5633 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z7089,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1030,(R (R Z4985 u26 26) u90 90),Z1030,Z1030⟩,⟨Z1885,(R Z5664 u96 96),Z1885,Z1885⟩,⟨Z2651,Z7139,Z2651,Z2651⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3829,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1161,Z5203,Z1161,Z1161⟩,⟨(R u8 Z2062 8),(R (R Z5835 u124 124) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2810,(R Z7460 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u107 Z547 107),Z4294,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1385 u31 31),(R (R (R Z5342 u26 26) u90 90) u96 96),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u43 Z2246 43),Z6482,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2947,Z7647,Z2947,Z2947⟩⟩,⟨⟨(R Z904 u26 26),(R Z4616 u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R u95 Z1621 95) u96 96),Z5561,(R (R u95 Z1621 95) u96 96),(R (R u95 Z1621 95) u96 96)⟩,⟨(R u49 Z2499 49),Z6827,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u95 Z3252 95),(R Z7795 u64 64),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,Z5007,Z1067,Z1067⟩,⟨Z1949,(R Z5753 u96 96),Z1949,Z1949⟩,⟨(R u49 Z2688 49),(R Z7169 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3873,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1187,(R (R Z5240 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2089,Z5996,Z2089,Z2089⟩,⟨Z2839,Z7506,Z2839,Z2839⟩⟩,⟨⟨Z593,(R (R (R Z4430 u26 26) u90 90) u96 96),Z593,Z593⟩,⟨Z1419,(R Z5378 u96 96),Z1419,Z1419⟩,⟨(R u109 Z2313 109),Z6646,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3015 43),(R Z7672 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z959,(R Z4700 u124 124),Z959,Z959⟩,⟨Z1755,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2520 113),Z6863,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3328,Z7843,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1102,(R Z5027 u126 126),Z1102,Z1102⟩,⟨(R u70 Z1987 70),(R Z5769 u96 96),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2749,Z7399,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z360 8),Z4068,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u8 Z1215 8),(R Z5269 u96 96),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2177,Z6326,Z2177,Z2177⟩,⟨Z2868,Z7568,Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4516 u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(R (R Z5435 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u45 Z2330 45),Z6742,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3077 u64 64),Z7701,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z992,Z4931,Z992,Z992⟩,⟨(R u107 Z1819 107),(R (R Z5619 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R Z6883 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3797,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u70 Z1135 70),Z5046,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2044,(R (R (R Z5786 u96 96) u124 124) u126 126),Z2044,Z2044⟩,⟨(R Z2782 u126 126),Z7427,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4194,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1266,Z5298,Z1266,Z1266⟩,⟨(R u107 Z2229 107),Z6430,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2884,Z7603,Z2884,Z2884⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4563 u96 96),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1528,(R (R (R Z5518 u26 26) u90 90) u124 124),Z1528,Z1528⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6797,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3180 u64 64),Z7777,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1008,(R (R Z4966 u26 26) u90 90),Z1008,Z1008⟩,⟨Z1863,(R (R Z5638 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z7098,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1034,(R (R (R Z4989 u26 26) u90 90) u126 126),Z1034,Z1034⟩,⟨Z1889,(R (R Z5669 u96 96) u124 124),Z1889,Z1889⟩,⟨Z2661,(R Z7144 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),Z3843,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1175,Z5218,Z1175,Z1175⟩,⟨Z2066,(R Z5845 u126 126),Z2066,Z2066⟩,⟨Z2819,Z7475,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z556 107),Z4392,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u95 Z1392 95),(R (R Z5348 u26 26) u90 90),(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨(R u43 Z2251 43),Z6522,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2970 u26 26),(R Z7651 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z908 u26 26),Z4636,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1637 16),Z5572,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2508 113),Z6835,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7822 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z5012 u96 96),Z1082,Z1082⟩,⟨(R Z1966 u6 6),(R Z5757 u96 96),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2712 113),Z7232,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z342,Z3877,Z342,Z342⟩,⟨(R u95 Z1191 95),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨(R Z2099 u72 72),Z6014,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2844,Z7526,Z2844,Z2844⟩⟩,⟨⟨Z611,(R (R Z4448 u26 26) u90 90),Z611,Z611⟩,⟨Z1430,Z5382,Z1430,Z1430⟩,⟨(R u109 Z2317 109),Z6678,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3042 107),(R Z7677 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z968,(R Z4716 u126 126),Z968,Z968⟩,⟨Z1772,(R (R Z5603 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2524 49),(R Z6868 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,(R Z7850 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1110,(R Z5033 u124 124),Z1110,Z1110⟩,⟨Z1996,(R Z5773 u96 96),Z1996,Z1996⟩,⟨Z2755,Z7406,Z2755,Z2755⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4080,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1221 8),(R (R Z5274 u96 96) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2202,Z6350,Z2202,Z2202⟩,⟨Z2872,Z7573,Z2872,Z2872⟩⟩,⟨⟨(R u109 Z663 109),Z4536,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1501,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1501,Z1501⟩,⟨(R u45 Z2335 45),Z6758,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3115 45),Z7736,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z996,Z4936,Z996,Z996⟩,⟨Z1837,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z7072,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3495⟩⟩,⟨⟨⟨Z177,Z3811,Z177,Z177⟩,⟨Z1139,Z5050,Z1139,Z1139⟩,⟨Z2049,Z5791,Z2049,Z2049⟩,⟨(R Z2786 u126 126),Z7431,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4224,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1279 u26 26),(R Z5305 u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2234 107),(R Z6446 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2888,Z7614,Z2888,Z2888⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4572 u96 96),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u95 Z1609 95),Z5527,(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨Z2435,Z6809,Z2435,Z2435⟩,⟨Z3211,(R Z7781 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1018,Z4972,Z1018,Z1018⟩,⟨Z1870,(R (R Z5642 u26 26) u90 90),Z1870,Z1870⟩,⟨(R u113 Z2614 113),Z7107,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3553⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30269 ok30269)
