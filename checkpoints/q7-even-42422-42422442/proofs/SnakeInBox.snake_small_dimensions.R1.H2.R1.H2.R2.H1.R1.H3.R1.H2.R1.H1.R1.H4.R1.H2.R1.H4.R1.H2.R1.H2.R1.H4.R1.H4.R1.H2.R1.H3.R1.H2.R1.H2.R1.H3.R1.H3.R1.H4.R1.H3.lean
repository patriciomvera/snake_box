import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s32046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 57349) (lf 57349)) (node (lf 10478164998020038606860) (lf 1008918479804039244) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12282405017) (lf 7822239234749645635624) (lf 12282405017) (lf 12282405017)) (node (lf 974937) (lf 1044923083876270092) (lf 974937) (lf 974937))) (node (node (lf 40134926016521) (lf 3178821) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412526040113556504708) (lf 7600959357463881646096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 7527136372163099492404) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 1044923084413141012) (lf 778319) (lf 778319))) (node (node (lf 43431850270731) (lf 3449251) (lf 43431850270731) (lf 43431850270731)) (node (lf 97318390292621) (lf 927825094175735832) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486430125394151096454) (lf 1008918474770874444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032777) (lf 882808891795603516) (lf 8121032777) (lf 8121032777))) (node (node (lf 46731190542357) (lf 864783498371137576) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439284441139) (lf 112158239719452) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 6493893499862860808200) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443547829) (lf 8560226090190170095654) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204359) (lf 3490079) (lf 1204359) (lf 1204359)) (node (lf 855771900802154638) (lf 774698303697944592) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 33539064487979) (lf 900812292504485928) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108004269683425430) (lf 6494019602851450667020) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 110512261243017) (lf 3539277) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241161) (lf 918817891967795224) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564859) (lf 8264979114614571089974) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 6567833605142233874452) (lf 942183) (lf 942183))) (node (node (lf 9346855575561) (lf 89619862323216) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879669927) (lf 837761893560287260) (lf 11879669927) (lf 11879669927)) (node (lf 128107132035269) (lf 950357387305697292) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355992209000575352874) (lf 7010528450110397169700) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 954862087250813074) (lf 1008900880973791267) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8929043885775664726162) (lf 6715425577628246376478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523123217) (lf 8560027915313891016712) (lf 44535523123217) (lf 44535523123217)) (node (lf 16376365244) (lf 7231979454286396899370) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624741008) (lf 7084306408210998558736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015911276699) (lf 7084387488397454164012) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272217) (lf 6936777489418304241676) (lf 15101272217) (lf 15101272217))) (node (node (lf 13624270987) (lf 3539287) (lf 13624270987) (lf 13624270987)) (node (lf 11342749833) (lf 756688308335345688) (lf 11342749833) (lf 11342749833)) (node (lf 106115691323553) (lf 7600923351756606799930) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990819) (lf 8560145015501272629268) (lf 1990819) (lf 1990819))) (node (node (lf 88520417992841) (lf 107212585238552) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819161231) (lf 819754091852234780) (lf 12819161231) (lf 12819161231)) (node (lf 7181295691) (lf 950356289404665892) (lf 7181295691) (lf 7181295691)) (node (lf 16040943823) (lf 7010609514903689986084) (lf 16040943823) (lf 16040943823))) (node (node (lf 6715326495144419672198) (lf 107214464286772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363716799950764785684) (lf 837756400163045406) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 123709085573321) (lf 8781442887394336833544) (lf 123709085573321) (lf 123709085573321)) (node (lf 3252619) (lf 9002857881465015205936) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 2617368583) (lf 2617368583)) (node (lf 55528088969221) (lf 8264952072126085890064) (lf 55528088969221) (lf 55528088969221)) (node (lf 35738221977629) (lf 7822347323339725979692) (lf 35738221977629) (lf 35738221977629)) (node (lf 1663131) (lf 846764700405825550) (lf 1663131) (lf 1663131))) (node (node (lf 81000833945388945089052676) (lf 3342691) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15772115115) (lf 810731503863889944) (lf 15772115115) (lf 15772115115)) (node (lf 112713432342661) (lf 7600977398250670227520) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876133) (lf 846768000148668454) (lf 1876133) (lf 1876133))) (node (node (lf 7674638256168252850316) (lf 10939727900) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4362477609) (lf 1008908577555300380) (lf 4362477609) (lf 4362477609)) (node (lf 13758980293) (lf 1044951123838697520) (lf 13758980293) (lf 13758980293)) (node (lf 1990771) (lf 7010528451209908797478) (lf 1990771) (lf 1990771))) (node (node (lf 7969714099905612644488) (lf 107214866939962) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 6862963506918730334248) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 6051171644292049518604) (lf 1990867) (lf 1990867)) (node (lf 3162383) (lf 9002947954557074407474) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 90119) (lf 3490073) (lf 90119) (lf 90119)) (node (lf 10551960965571011592206) (lf 1008922877850550356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953493657) (lf 7527109343968265453608) (lf 12953493657) (lf 12953493657)) (node (lf 974871) (lf 6493992581253686394892) (lf 974871) (lf 974871))) (node (node (lf 79791760605869319544422404) (lf 3293509) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 7822338300747308433424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148511) (lf 864790092555223092) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709890896033) (lf 6567779561946705330196) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 87420906365067) (lf 3187075) (lf 87420906365067) (lf 87420906365067)) (node (lf 12684992683) (lf 774706000279355420) (lf 12684992683) (lf 12684992683)) (node (lf 57729796874309) (lf 116009215262728) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 1098981673909780540) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 83418980732527781374738436) (lf 1008898686447255592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 92487031319406406334308386) (lf 116556286296092) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071971074416656582) (lf 6051198663690790535176) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023543) (lf 7231916403891613597738) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3227941) (lf 1335435) (lf 1335435)) (node (lf 123705863954585) (lf 864770297587531792) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638576050203) (lf 1008898683561574440) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901717) (lf 7231889365801174908940) (lf 8120901717) (lf 8120901717))) (node (node (lf 7379454317793767399558) (lf 3457359) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727649128457) (lf 6641539518842936737816) (lf 57727649128457) (lf 57727649128457)) (node (lf 12819292319) (lf 7600923349557583544374) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 8781442893991406600212) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898505) (lf 756694357796782104) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819243175) (lf 1008898681950502940) (lf 12819243175) (lf 12819243175)) (node (lf 128107668971721) (lf 116009215311886) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943819) (lf 9002776810074652622884) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 107213927415852) (lf 1237015) (lf 1237015)) (node (lf 33538661834789) (lf 7527082316872943042590) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395977) (lf 7674593206973476683784) (lf 53331750395977) (lf 53331750395977)) (node (lf 1949886) (lf 8560172049193664806954) (lf 1949886) (lf 1949886)))) (node (node (node (lf 10000343173) (lf 3522861) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 756683910288834576) (lf 319523) (lf 319523)) (node (lf 855787295844221082) (lf 837764096744439852) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 761883) (lf 7010609501709550452748) (lf 761883) (lf 761883))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 15637815465) (lf 7379472332187444281368) (lf 15637815465) (lf 15637815465)) (node (lf 869299194305052832) (lf 7822320309438543102010) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852597349) (lf 8781587009179482718228) (lf 7852597349) (lf 7852597349))) (node (node (lf 88520417976457) (lf 107213926793244) (lf 88520417976457) (lf 88520417976457)) (node (lf 855780697633505422) (lf 927840484519739420) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 15772246155) (lf 950356289807319082) (lf 15772246155) (lf 15772246155)) (node (lf 1958095) (lf 8781496945983028166692) (lf 1958095) (lf 1958095))) (node (node (lf 1261056275853262868) (lf 878307492667850806) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12148170901) (lf 7822284265248361283614) (lf 12148170901) (lf 12148170901)) (node (lf 114912724066449) (lf 7231970428395444469768) (lf 114912724066449) (lf 114912724066449)) (node (lf 3350935) (lf 7674728336952530599984) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414891845003001860) (lf 7527091316375616405520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11658630518499585720364) (lf 1008900882584829996) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6510321741) (lf 6936768483318561112078) (lf 6510321741) (lf 6510321741))) (node (node (lf 95117487743115) (lf 3285391) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538393350187) (lf 7084387477402337886232) (lf 33538393350187) (lf 33538393350187)) (node (lf 7822338331541218279556) (lf 7822347334334842257472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 846770199171924010) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 810737553727979550) (lf 1543675923) (lf 1543675923)) (node (lf 11879686313) (lf 927847081589604380) (lf 11879686313) (lf 11879686313)) (node (lf 114912724033677) (lf 1044951124644003900) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880243) (lf 8560081975002093977638) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959676955) (lf 918841539252813888) (lf 3959676955) (lf 3959676955)) (node (lf 11437512784544503578662) (lf 8264916056523206393896) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 64327135043605) (lf 7674485122781442850828) (lf 64327135043605) (lf 64327135043605)) (node (lf 3375377) (lf 9002866895261339729980) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 548883) (lf 3440925) (lf 548883) (lf 548883)) (node (lf 86441664369572064459407374) (lf 123158389522528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105565331554456) (lf 7379562412976084877352) (lf 105565331554456) (lf 105565331554456)) (node (lf 2023641) (lf 7231862344203410636812) (lf 2023641) (lf 2023641))) (node (node (lf 110510650499207) (lf 3424585) (lf 110510650499207) (lf 110510650499207)) (node (lf 12282290311) (lf 954842293893496848) (lf 12282290311) (lf 12282290311)) (node (lf 12953575607) (lf 918833288083767348) (lf 12953575607) (lf 12953575607)) (node (lf 123709823844512) (lf 8560027921910960783380) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 10671497359) (lf 79169333723152) (lf 10671497359) (lf 10671497359)) (node (lf 11879686309) (lf 900806791724777500) (lf 11879686309) (lf 11879686309)) (node (lf 99135754527527676485877828) (lf 950373879711924232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108541542568) (lf 1098992669026058320) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117108257235091) (lf 810742501865848876) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816619602099) (lf 7379454321087469649950) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071970524325265550) (lf 846764700003172360) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023607) (lf 6936777505910978658346) (lf 2023607) (lf 2023607)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677861009) (lf 1008885487810871312) (lf 106113677861009) (lf 106113677861009)) (node (lf 94905178124558541550665754) (lf 810742498980167724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288921) (lf 9002776796880513089548) (lf 6510288921) (lf 6510288921))) (node (node (lf 2885787659) (lf 3424597) (lf 2885787659) (lf 2885787659)) (node (lf 11879653543) (lf 7822131139562495524888) (lf 11879653543) (lf 11879653543)) (node (lf 4362592317) (lf 900819989085880374) (lf 4362592317) (lf 4362592317)) (node (lf 1925351) (lf 8560090972305744085012) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398541) (lf 878301993096364056) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040583345) (lf 837764092583575580) (lf 16040583345) (lf 16040583345)) (node (lf 8560226109437932765320) (lf 950362885400789012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925293) (lf 7674638258362913259556) (lf 1925293) (lf 1925293))) (node (node (lf 10268893331) (lf 900818892459933748) (lf 10268893331) (lf 10268893331)) (node (lf 64324987412517) (lf 6863008537417445982238) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 7231889363602151653384) (lf 53331750395921) (lf 53331750395921)) (node (lf 991297) (lf 7674647272159237783600) (lf 991297) (lf 991297)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 7084324422609508073488) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 7822284272944942678060) (lf 1548349) (lf 1548349)) (node (lf 614427) (lf 8781496932788888633356) (lf 614427) (lf 614427))) (node (node (lf 15944059559941) (lf 3440993) (lf 15944059559941) (lf 15944059559941)) (node (lf 1400875) (lf 8264916047727113371672) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 8265096210403906191418) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 801730904363253796) (lf 7852564517) (lf 7852564517))) (node (node (lf 114909770817677) (lf 102265520603164) (lf 114909770817677) (lf 114909770817677)) (node (lf 1071961176731336846) (lf 864791188308672540) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535388872717) (lf 950367284923760682) (lf 44535388872717) (lf 44535388872717)) (node (lf 909393) (lf 9002866882067200196644) (lf 909393) (lf 909393))) (node (node (lf 10268893333) (lf 1008913531129298998) (lf 10268893333) (lf 10268893333)) (node (lf 12685058197) (lf 7822338308443889827870) (lf 12685058197) (lf 12685058197)) (node (lf 941365585509941392) (lf 9002857859474782650376) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260681) (lf 8781695110963702595632) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3211583) (lf 11208417415) (lf 11208417415)) (node (lf 99517145063557) (lf 837748703581650960) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559227) (lf 7600878312461798129716) (lf 12953559227) (lf 12953559227)) (node (lf 6241755165) (lf 7674692289463813898254) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552868493) (lf 3178869) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124898317) (lf 7527136356769936703512) (lf 33538124898317) (lf 33538124898317)) (node (lf 1630279) (lf 954868682172563520) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 846773497706807344) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403094675) (lf 864780749256523806) (lf 10403094675) (lf 10403094675)) (node (lf 11879653521) (lf 918844280247222300) (lf 11879653521) (lf 11879653521)) (node (lf 13758931085) (lf 5239505895649074839560) (lf 13758931085) (lf 13758931085)) (node (lf 66528306045013) (lf 8560090982201348735014) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12550627475) (lf 954870336271843392) (lf 12550627475) (lf 12550627475)) (node (lf 12282388647) (lf 7084360464600666636328) (lf 12282388647) (lf 12282388647)) (node (lf 134704738771093) (lf 6936642381429482881036) (lf 134704738771093) (lf 134704738771093)) (node (lf 3522833) (lf 9002947960054632546364) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1204357) (lf 1204357)) (node (lf 105014032031887) (lf 7822104113566684741648) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 8265006128515753967656) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 9002749775282748817420) (lf 1728663) (lf 1728663))) (node (node (lf 110512261111941) (lf 3391821) (lf 110512261111941) (lf 110512261111941)) (node (lf 22542605918217) (lf 810731499300290584) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819325111) (lf 1008905280631341108) (lf 12819325111) (lf 12819325111)) (node (lf 876645) (lf 8560036929110215540756) (lf 876645) (lf 876645))) (node (node (lf 10671480967) (lf 878300893047848976) (lf 10671480967) (lf 10671480967)) (node (lf 12684992677) (lf 86869471903772) (lf 12684992677) (lf 12684992677)) (node (lf 99135754527527676485877768) (lf 116009215295500) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108407095464) (lf 8560036937906308562980) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 117110136316053) (lf 878304193461829676) (lf 117110136316053) (lf 117110136316053)) (node (lf 133603213631667) (lf 7084324430306089467934) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 6493992579054663139336) (lf 5436465229) (lf 5436465229)) (node (lf 8255266875) (lf 7674692304856976687146) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745617040) (lf 7084261372214724771856) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 103916399648939) (lf 7600878308063751618604) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272277) (lf 7231916387398939181068) (lf 15101272277) (lf 15101272277))) (node (node (lf 11476770955) (lf 3359063) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402121) (lf 6862945483724127797272) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575613) (lf 954863184614424630) (lf 12953575613) (lf 12953575613)) (node (lf 1990891) (lf 7674692292762348781588) (lf 1990891) (lf 1990891))) (node (node (lf 10035389090457605734408) (lf 1008913529116033048) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16040419495) (lf 927836086473162780) (lf 16040419495) (lf 16040419495)) (node (lf 1663051) (lf 116011094507580) (lf 1663051) (lf 1663051)) (node (lf 1679533) (lf 7010564478907416199204) (lf 1679533) (lf 1679533))) (node (node (lf 10671546515) (lf 1008905283517022260) (lf 10671546515) (lf 10671546515)) (node (lf 64325524299797) (lf 819742001653530654) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510223377) (lf 7010555456314998652936) (lf 6510223377) (lf 6510223377)) (node (lf 3187075) (lf 7231970450385677025328) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 29140078370853) (lf 774698308798349328) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504365) (lf 900814491527741484) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810635) (lf 8560172032700990390284) (lf 1810635) (lf 1810635))) (node (node (lf 24740957888517) (lf 3162467) (lf 24740957888517) (lf 24740957888517)) (node (lf 10994736873683535806474) (lf 7379508360984463310872) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 97926681079912863791333380) (lf 7600959383852160712768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1044925284241702948) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844690577) (lf 107215269134364) (lf 114910844690577) (lf 114910844690577)) (node (lf 3288703017) (lf 864793387331960860) (lf 3288703017) (lf 3288703017)) (node (lf 12248998395249496195084) (lf 1098994318964588586) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 860209) (lf 9002947946860493013028) (lf 860209) (lf 860209))) (node (node (lf 10268876937) (lf 954870335869190202) (lf 10268876937) (lf 10268876937)) (node (lf 16443154581) (lf 954849990474891294) (lf 16443154581) (lf 16443154581)) (node (lf 696403) (lf 8560226073697495678984) (lf 696403) (lf 696403)) (node (lf 3244301) (lf 9002857882564526833714) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134925950983) (lf 3408193) (lf 40134925950983) (lf 40134925950983)) (node (lf 6641602578041397330052) (lf 7822284257551779889168) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559221) (lf 7600896326860307644468) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 792721505279934484) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828891648401546) (lf 3252619) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 33538124849165) (lf 864774699392434200) (lf 33538124849165) (lf 33538124849165)) (node (lf 6912860231) (lf 918844283200045128) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 855781796473192498) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 819747502097350696) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 109959216431132) (lf 106114751766673) (lf 106114751766673)) (node (lf 61028331806735) (lf 7231754255613330292744) (lf 61028331806735) (lf 61028331806735)) (node (lf 13724904574675183108148) (lf 8560136018197622521894) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 33537050976269) (lf 1008913531800387648) (lf 33537050976269) (lf 33537050976269)) (node (lf 12282290327) (lf 810740299956912168) (lf 12282290327) (lf 12282290327)) (node (lf 8117540287063797563540) (lf 792721504743063564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3227925) (lf 8560226106682844512324) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90117) (lf 3408153) (lf 90117) (lf 90117)) (node (lf 85837127663780156267462668) (lf 112161125761100) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953510057) (lf 8264961092519480180776) (lf 12953510057) (lf 12953510057)) (node (lf 729111) (lf 1098966279404814348) (lf 729111) (lf 729111))) (node (node (lf 40134926082057) (lf 3195205) (lf 40134926082057) (lf 40134926082057)) (node (lf 10846928731713944436742) (lf 7822320286348798918672) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 35738356244535) (lf 7600923348458071916596) (lf 35738356244535) (lf 35738356244535)) (node (lf 778271) (lf 1098966279941685268) (lf 778271) (lf 778271))) (node (node (lf 43432789811215) (lf 3473785) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686315) (lf 8265096191712208519192) (lf 11879686315) (lf 11879686315)) (node (lf 1646665) (lf 954876378753957966) (lf 1646665) (lf 1646665)) (node (lf 8121032745) (lf 936852087324147772) (lf 8121032745) (lf 8121032745))) (node (node (lf 46732801155093) (lf 900827139132686376) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439150206995) (lf 1008919572671741980) (lf 32439150206995) (lf 32439150206995)) (node (lf 100949364644900102929432590) (lf 6936615357632695353352) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443416757) (lf 6567833617236861780010) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335431) (lf 3522847) (lf 1335431) (lf 1335431)) (node (lf 855771350710796430) (lf 810727101253779472) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064422427) (lf 918826691014000680) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 6567806579146423091212) (lf 1777753) (lf 1777753))) (node (node (lf 6198790635083801870468) (lf 3359055) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 1008889885857382424) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819325087) (lf 837769594302578742) (lf 12819325087) (lf 12819325087)) (node (lf 942187) (lf 6936768486617095995412) (lf 942187) (lf 942187))) (node (node (lf 26939175854093) (lf 107212048367632) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819243179) (lf 864783491727163420) (lf 12819243179) (lf 12819243179)) (node (lf 114912455598217) (lf 950362884863918092) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958123) (lf 7674611236765148987428) (lf 1958123) (lf 1958123))) (node (node (lf 7822230218758660702340) (lf 1008900885470511148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8929061900174174208146) (lf 6862999530218191224862) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510223439) (lf 6494001586253917896712) (lf 6510223439) (lf 6510223439)) (node (lf 16577847487) (lf 8560145027595900534826) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 4630683653) (lf 3260715) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453030032) (lf 7600815242275805528080) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105015911211163) (lf 7527109346167288709164) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 7010564465713276665868) (lf 14564270233) (lf 14564270233))) (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 15637749925) (lf 6641602569237720039448) (lf 15637749925) (lf 15637749925)) (node (lf 12953559217) (lf 7822284280641524072506) (lf 12953559217) (lf 12953559217)) (node (lf 1597603) (lf 9002866873271107174420) (lf 1597603) (lf 1597603))) (node (node (lf 114908697059465) (lf 92369915805724) (lf 114908697059465) (lf 114908697059465)) (node (lf 16040583335) (lf 837768490630152220) (lf 16040583335) (lf 16040583335)) (node (lf 13893214411) (lf 950362886474530852) (lf 13893214411) (lf 13893214411)) (node (lf 1958123) (lf 7231970443788607258660) (lf 1958123) (lf 1958123))) (node (node (lf 1253401) (lf 837769597188259894) (lf 1253401) (lf 1253401)) (node (lf 11363716799950764670996) (lf 7379562407478526738462) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 114912858284177) (lf 6936777487219280986120) (lf 114912858284177) (lf 114912858284177)) (node (lf 3293443) (lf 7674701315354766327856) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 4764852231) (lf 4764852231)) (node (lf 88253503491431971867082756) (lf 810727105817378832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738221912093) (lf 927836089292013612) (lf 35738221912093) (lf 35738221912093)) (node (lf 120960373571738) (lf 6936714440123032567822) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 7084369463003828371480) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 117111478853765) (lf 7822338327135587500096) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 936839992696242214) (lf 16443547845) (lf 16443547845))) (node (node (lf 7674638256168252850312) (lf 13087211548) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3288670225) (lf 102262634922012) (lf 3288670225) (lf 3288670225)) (node (lf 112713566560397) (lf 950362887414054962) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255348851) (lf 7231889380094826070054) (lf 8255348851) (lf 8255348851))) (node (node (lf 1269787) (lf 900825489529700416) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 7084324435803647606824) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 6272532573176966791180) (lf 1728659) (lf 1728659)) (node (lf 3211535) (lf 7231979464182001549372) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155655) (lf 3522841) (lf 155655) (lf 155655)) (node (lf 10551960982613777399830) (lf 116559172272212) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12148088985) (lf 7822257249148155150376) (lf 12148088985) (lf 12148088985)) (node (lf 103367511432038938879508502) (lf 6567779557548658819084) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 79791760605869320014209030) (lf 3342661) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10847144912192639614982) (lf 918813496874467344) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1432179870104240182) (lf 900818889574252596) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 123709622460577) (lf 6936714443421567451156) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 11611234445) (lf 810734797835190300) (lf 11611234445) (lf 11611234445)) (node (lf 44535120437257) (lf 950352988990685192) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 1044942876427747396) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 83418980840614172431630340) (lf 1008913530189774888) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92487031301390908245950482) (lf 123153356161052) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 936862535504150670) (lf 6567707497755597504520) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147447) (lf 7674638261661448142890) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597579) (lf 3260709) (lf 1597579) (lf 1597579)) (node (lf 106113677910161) (lf 900799095143366672) (lf 106113677910161) (lf 106113677910161)) (node (lf 67623924949035) (lf 6862999537914772619308) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385241) (lf 7674611223571009454092) (lf 5973385241) (lf 5973385241))) (node (node (lf 7379454317793767399556) (lf 3539279) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318121824421) (lf 6715326495137909162008) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564831) (lf 7822284278442500816950) (lf 1564831) (lf 1564831)) (node (lf 1990885) (lf 9002803822876323872788) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398543) (lf 878294296514854936) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879637135) (lf 92367030124572) (lf 11879637135) (lf 11879637135)) (node (lf 128107132035209) (lf 950352989393338382) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 6567833613938326896676) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080579607) (lf 837768497676632116) (lf 2080579607) (lf 2080579607)) (node (lf 33538661834773) (lf 7600869293167915466782) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448841) (lf 8560036922513145774088) (lf 5436448841) (lf 5436448841)) (node (lf 16510730430) (lf 8560226092389193351210) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (node (lf 352291) (lf 6641602564839673528336) (lf 352291) (lf 352291)) (node (lf 855787295844155546) (lf 7379562415175108132908) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 680011) (lf 7231970430594467725324) (lf 680011) (lf 680011))) (node (node (lf 15944059559947) (lf 3318163) (lf 15944059559947) (lf 15944059559947)) (node (lf 128104984289417) (lf 7527046284777389129752) (lf 128104984289417) (lf 128104984289417)) (node (lf 565315) (lf 900822188109135930) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 9002947938064399990804) (lf 7047258181) (lf 7047258181))) (node (node (lf 97316510998665) (lf 98966985670684) (lf 97316510998665) (lf 97316510998665)) (node (lf 1071961176731369638) (lf 1008905279020367900) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8634004080183119200394) (lf 950357389318963242) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 909417) (lf 9002857874867945439268) (lf 909417) (lf 909417))) (node (node (lf 10330573011789929414664) (lf 918841538581725238) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16443154611) (lf 8265006123018195828766) (lf 16443154611) (lf 16443154611)) (node (lf 123709085556881) (lf 7674692286165279014920) (lf 123709085556881) (lf 123709085556881)) (node (lf 3547567) (lf 8560172052492199690288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3178813) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 819734305072136208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658630518499585654812) (lf 7084369478396991160372) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 6510321693) (lf 7674638246268285353998) (lf 6510321693) (lf 6510321693))) (node (node (lf 112709673787531) (lf 3408241) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055131661) (lf 8264979098121896673304) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412634141899923931268) (lf 8265069192104676802624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 855777398426681386) (lf 7449944167) (lf 7449944167))) (node (node (lf 1812111379) (lf 878300893987373086) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 954868679756480540) (lf 12953460909) (lf 12953460909)) (node (lf 14832771277) (lf 1098994320172548156) (lf 14832771277) (lf 14832771277)) (node (lf 1108019665060905138) (lf 6936777503711955402790) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10671579283) (lf 927847087293972544) (lf 10671579283) (lf 10671579283)) (node (lf 11437512784544503578646) (lf 774711502937882664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400632900) (lf 6051198665889813790732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3408145) (lf 7674728343549600366652) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357615247) (lf 684626310076760080) (lf 88521357615247) (lf 88521357615247)) (node (lf 100067639099544) (lf 7527136365566029725736) (lf 100067639099544) (lf 100067639099544)) (node (lf 1777815) (lf 7674584201973245181964) (lf 1777815) (lf 1777815))) (node (node (lf 110512261111943) (lf 3457353) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486322021408760414342) (lf 1008885489422041104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575583) (lf 927840487338524724) (lf 12953575583) (lf 12953575583)) (node (lf 123709823778976) (lf 9002749779680795328532) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 113810124972175) (lf 107212047613968) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685025453) (lf 918821190502694940) (lf 12685025453) (lf 12685025453)) (node (lf 99135164195684672269221896) (lf 936823495659749384) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1049465172316979368) (lf 6272640672762163413028) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136283283) (lf 878300894926897196) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816485367955) (lf 756691606870229022) (lf 102816485367955) (lf 102816485367955)) (node (lf 1712209) (lf 936836692550746120) (lf 1712209) (lf 1712209)) (node (lf 8121147509) (lf 8560090984400371990570) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 123705863905425) (lf 79172890492944) (lf 123705863905425) (lf 123705863905425)) (node (lf 105016045559987) (lf 7084369473998944649260) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120901705) (lf 6567833600744187363340) (lf 8120901705) (lf 8120901705))) (node (node (lf 2885804043) (lf 3473749) (lf 2885804043) (lf 2885804043)) (node (lf 128104984289447) (lf 8264852997332330070040) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362592305) (lf 918834387595395126) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 9002812830075578630164) (lf 1990887) (lf 1990887))) (node (node (lf 44533509398537) (lf 878304192119652376) (lf 44533509398537) (lf 44533509398537)) (node (lf 16040468623) (lf 864785690750451740) (lf 16040468623) (lf 16040468623)) (node (lf 8560262138234951729288) (lf 1098994317488193556) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772262573) (lf 8560081973902582349860) (lf 15772262573) (lf 15772262573))) (node (node (lf 10671562903) (lf 918833290969448500) (lf 10671562903) (lf 10671562903)) (node (lf 64324987412501) (lf 7084369466302363254814) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448785) (lf 7674611221371986198536) (lf 5436448785) (lf 5436448785)) (node (lf 8120967233) (lf 8560090987698906873904) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 7379472327789397770256) (lf 1400995) (lf 1400995)) (node (lf 35738222026805) (lf 8265006130714777223212) (lf 35738222026805) (lf 35738222026805)) (node (lf 1007643) (lf 9002857861673805905932) (lf 1007643) (lf 1007643))) (node (node (lf 24740957921293) (lf 3473761) (lf 24740957921293) (lf 24740957921293)) (node (lf 58827831877675) (lf 774702706844860440) (lf 58827831877675) (lf 58827831877675)) (node (lf 1613893) (lf 954865383637680186) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 846766900637040676) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559501) (lf 107214866432028) (lf 114910844559501) (lf 114910844559501)) (node (lf 1071961176328683662) (lf 918834384642424860) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 51132458639373) (lf 950373881993625642) (lf 51132458639373) (lf 51132458639373)) (node (lf 909361) (lf 7674728330355460833316) (lf 909361) (lf 909361))) (node (node (lf 10805780631) (lf 100066497855542) (lf 10805780631) (lf 10805780631)) (node (lf 16443220149) (lf 918821193455861790) (lf 16443220149) (lf 16443220149)) (node (lf 1008921229322190992) (lf 7674701293364533772296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293449) (lf 9003056039848619868208) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3244351) (lf 13356032135) (lf 13356032135)) (node (lf 125906229469349) (lf 7379562399781945344016) (lf 125906229469349) (lf 125906229469349)) (node (lf 103916399665325) (lf 8264961099116549947444) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101305045) (lf 8560136005003482988558) (lf 15101305045) (lf 15101305045))) (node (node (lf 774698310208405636) (lf 3228021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538393350181) (lf 7600923333064909127704) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302198343) (lf 1008911877701107776) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 855780696961564720) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 878307491057238046) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 927851479636181020) (lf 12953460881) (lf 12953460881)) (node (lf 14832738445) (lf 6272523563778688778248) (lf 14832738445) (lf 14832738445)) (node (lf 66528305913909) (lf 7010609516003201613862) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12550627467) (lf 1008911876090232867) (lf 12550627467) (lf 12550627467)) (node (lf 12282388631) (lf 7379508369780556333096) (lf 12282388631) (lf 12282388631)) (node (lf 121510330671253) (lf 8559955859918876213260) (lf 121510330671253) (lf 121510330671253)) (node (lf 3391763) (lf 8781695117560772362300) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1335429) (lf 1335429)) (node (lf 720663361889681550) (lf 684626316250775568) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 34638710399027) (lf 864783495485456424) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023623) (lf 6494001588452941152268) (lf 2023623) (lf 2023623))) (node (node (lf 92919001391241) (lf 3440973) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241189) (lf 837753097467166744) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911309471) (lf 7084387493895012302902) (lf 105015911309471) (lf 105015911309471)) (node (lf 942181) (lf 6567806583544469602324) (lf 942181) (lf 942181))) (node (node (lf 13892837519) (lf 864780748316999696) (lf 13892837519) (lf 13892837519)) (node (lf 11611185293) (lf 774711497837576220) (lf 11611185293) (lf 11611185293)) (node (lf 99135754527527676485861384) (lf 950349690724188172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 6494019616045590200356) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283269) (lf 900814494413422636) (lf 117110136283269) (lf 117110136283269)) (node (lf 133603213598867) (lf 7822194193255813709854) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523155985) (lf 6936714436824497684488) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007261) (lf 8560136020396645777450) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821472912) (lf 711647914015047696) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 103916399648923) (lf 7822239236948668891180) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 7674638245168773726220) (lf 14564368585) (lf 14564368585))) (node (node (lf 13624254603) (lf 3408215) (lf 13624254603) (lf 13624254603)) (node (lf 11879653541) (lf 7084306412609045069848) (lf 11879653541) (lf 11879653541)) (node (lf 106115691421873) (lf 1008906380142968886) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925315) (lf 8560136008302017871892) (lf 1925315) (lf 1925315))) (node (node (lf 79724190736521) (lf 83570937061400) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819193999) (lf 954857684640038940) (lf 12819193999) (lf 12819193999)) (node (lf 5302231115) (lf 116011631378500) (lf 5302231115) (lf 5302231115)) (node (lf 128658162942124) (lf 7674647265562168016932) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 10671546503) (lf 1008905279020490804) (lf 10671546503) (lf 10671546503)) (node (lf 64324987297813) (lf 7084387480700872769566) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 7231916385199915925512) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195139) (lf 7674692308155511570480) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741763391493) (lf 6715425569931664982032) (lf 24741763391493) (lf 24741763391493)) (node (lf 33539064504349) (lf 7822338316140471222316) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810587) (lf 8781532961585907662860) (lf 1810587) (lf 1810587))) (node (node (lf 42333143932933) (lf 3195235) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884532266470469812234) (lf 7527082313574408159256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681115941660810297348) (lf 7822320312737077985344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1098968479770247204) (lf 15638241445) (lf 15638241445))) (node (node (lf 6493974569610265067656) (lf 112161125400604) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35737416605713) (lf 918836583665713180) (lf 35737416605713) (lf 35737416605713)) (node (lf 12249052440094493458444) (lf 950362887279837232) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7047094321) (lf 9003056033251550101540) (lf 7047094321) (lf 7047094321))) (node (node (lf 14563877013) (lf 1008908582051905594) (lf 14563877013) (lf 14563877013)) (node (lf 134702859460757) (lf 1008893186003435550) (lf 134702859460757) (lf 134702859460757)) (node (lf 679955) (lf 8781587002582412951560) (lf 679955) (lf 679955)) (node (lf 3260685) (lf 7231979458684443410482) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13745036271621) (lf 3440961) (lf 13745036271621) (lf 13745036271621)) (node (lf 8412526040113757855906) (lf 8265006115321614434320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559213) (lf 8264979113515059462196) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 801728704534691860) (lf 1810645) (lf 1810645))) (node (node (lf 918828891447050372) (lf 3375481) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11068316686594672508940) (lf 7822320290746845429784) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5302181895) (lf 954873080219074632) (lf 5302181895) (lf 5302181895)) (node (lf 16577781927) (lf 1044932980823097394) (lf 16577781927) (lf 16577781927))) (node (node (lf 46730922074131) (lf 878301994170105896) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751733905) (lf 927853678659469340) (lf 106114751733905) (lf 106114751733905)) (node (lf 61028197523471) (lf 7674476113383164837896) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662549) (lf 8781496947082539794470) (lf 16443662549) (lf 16443662549))) (node (node (lf 10478020865789331144716) (lf 105564055994432) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076653868811560468630) (lf 6863008542915004121128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 801728703997820940) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3277077) (lf 8781587035567761784900) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 155653) (lf 155653)) (node (lf 10478164998020038557708) (lf 112163273244748) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12282306713) (lf 819747499211669544) (lf 12282306713) (lf 12282306713)) (node (lf 974919) (lf 6125057699778824273932) (lf 974919) (lf 974919))) (node (node (lf 79790579942186610048679940) (lf 3227973) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10847144912192706764834) (lf 900799098364952592) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 35738356244511) (lf 7822284277342989189172) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 6272631656766815633428) (lf 1843297) (lf 1843297))) (node (node (lf 9961593089371192508422) (lf 3506553) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11611234469) (lf 954846691940007960) (lf 11611234469) (lf 11611234469)) (node (lf 44535120453701) (lf 1008919574282502222) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047028777) (lf 1044938478381236284) (lf 7047028777) (lf 7047028777))) (node (node (lf 46732801187861) (lf 954855490918711336) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439284424723) (lf 113257751363612) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405666967695) (lf 7674485120582419595272) (lf 131405666967695) (lf 131405666967695)) (node (lf 134705544077493) (lf 6936768498711723900970) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 88521357598865) (lf 819734300642738192) (lf 88521357598865) (lf 88521357598865)) (node (lf 67624059232299) (lf 8265096200508301541416) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288981) (lf 6936741460621285212172) (lf 6510288981) (lf 6510288981))) (node (node (lf 7379382255801213173892) (lf 3408207) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 83570937004056) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819292319) (lf 7379562420672666271798) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 7674638249566820237332) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44531361898509) (lf 89620398440472) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879669903) (lf 900812289282998300) (lf 11879669903) (lf 11879669903)) (node (lf 128107668906181) (lf 950367282910494732) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925323) (lf 8560054952304818077732) (lf 1925323) (lf 1925323))) (node (node (lf 954862087049461892) (lf 1008913530458210348) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8929061901273685835922) (lf 7084360459103108497438) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412305) (lf 6567788562548890320904) (lf 53331750412305) (lf 53331750412305)) (node (lf 2015470) (lf 9002866885365735079978) (lf 2015470) (lf 2015470)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 7822176171160722800656) (lf 1335331) (lf 1335331)) (node (lf 102816351084699) (lf 7822257251347178405932) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 8560090967907697573900) (lf 761931) (lf 761931))) (node (node (lf 13624500363) (lf 3391835) (lf 13624500363) (lf 13624500363)) (node (lf 128104447385737) (lf 6715389545532692463640) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953559201) (lf 8265006138411358617658) (lf 12953559201) (lf 12953559201)) (node (lf 8929278100447367282850) (lf 8560172037099036901396) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97317584773263) (lf 107213658325020) (lf 97317584773263) (lf 97317584773263)) (node (lf 16040386703) (lf 864790088797028380) (lf 16040386703) (lf 16040386703)) (node (lf 13758980235) (lf 950352991003951142) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 7674692301558441803812) (lf 16040911055) (lf 16040911055))) (node (node (lf 1261021641035644936) (lf 878304194132918326) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12685058227) (lf 7527136360068471586846) (lf 12685058227) (lf 12685058227)) (node (lf 123709085573265) (lf 7674647250169005228040) (lf 123709085573265) (lf 123709085573265)) (node (lf 3318163) (lf 8560145030894435418160) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 3506487) (lf 2617434119) (lf 2617434119)) (node (lf 88255274414894044227608610) (lf 6863008529720864587792) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 33538661785629) (lf 8265096202707324796972) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810525) (lf 6936723447322287325198) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017453136196747268) (lf 3342697) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 8264961083723387158552) (lf 1417261) (lf 1417261)) (node (lf 125907571875973) (lf 8265060184905422045248) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 792727003643379754) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638256168252833928) (lf 878294296917508126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362477585) (lf 900825483422728220) (lf 4362477585) (lf 4362477585)) (node (lf 13758980237) (lf 950367286131720252) (lf 13758980237) (lf 13758980237)) (node (lf 7852679219) (lf 8560054953404329705510) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080612379) (lf 900827140743299136) (lf 2080612379) (lf 2080612379)) (node (lf 30239992635415) (lf 7600833269868454576168) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 6493893502061884063756) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 7674701321951836094524) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 155659) (lf 155659)) (node (lf 10551960982613777399822) (lf 116561319755860) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953395353) (lf 8264979106917989695528) (lf 12953395353) (lf 12953395353)) (node (lf 1777875) (lf 6936714439023520940044) (lf 1777875) (lf 1777875))) (node (node (lf 79791760605869320014209028) (lf 3375433) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11342766215) (lf 927820696129224720) (lf 11342766215) (lf 11342766215)) (node (lf 106115691405471) (lf 7600977391653600460852) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709823844560) (lf 7010501419716539875348) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 87420906365063) (lf 3416479) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915728511141) (lf 837756396002066460) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 950362884595482632) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 1071964474192019524) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83418980840616371454885892) (lf 92369916461096) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 92487031319405306755432466) (lf 6346436652957855711262) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071971074416656526) (lf 6936642379230459625480) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023667) (lf 8560081977201117233194) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 123705863954577) (lf 918813493921284112) (lf 123705863954577) (lf 123705863954577)) (node (lf 94902964506261946789871642) (lf 7084360466799689891884) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288969) (lf 8560054939110678544396) (lf 6510288969) (lf 6510288969))) (node (node (lf 1138699) (lf 3375445) (lf 1138699) (lf 1138699)) (node (lf 11342766245) (lf 6862900447727854010392) (lf 11342766245) (lf 11342766245)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 6936777493816350752788) (lf 1876163) (lf 1876163))) (node (node (lf 26939175837705) (lf 774708756306296856) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040468647) (lf 810742494416699420) (lf 16040468647) (lf 16040468647)) (node (lf 8560262142083443769540) (lf 950362884998135822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 6936768495413189017636) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691192343) (lf 878304193998700596) (lf 3691192343) (lf 3691192343)) (node (lf 64325524299827) (lf 8264952079822667284510) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535388905489) (lf 6494019600652427411464) (lf 44535388905489) (lf 44535388905489)) (node (lf 16510730430) (lf 6936777509209513541680) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 6715389541134645952528) (lf 417827) (lf 417827)) (node (lf 846779546229620890) (lf 7527136367765052981292) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 679963) (lf 7674692288364302270476) (lf 679963) (lf 679963))) (node (node (lf 24740957888523) (lf 3375457) (lf 24740957888523) (lf 24740957888523)) (node (lf 15637749897) (lf 7600833261072361553944) (lf 15637749897) (lf 15637749897)) (node (lf 1614019) (lf 918836586618650682) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 765702107344224292) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697043081) (lf 107214463729692) (lf 114908697043081) (lf 114908697043081)) (node (lf 1071953479747289230) (lf 98964099989532) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1679437) (lf 950362886877184042) (lf 1679437) (lf 1679437)) (node (lf 7449944145) (lf 7674701308757696561188) (lf 7449944145) (lf 7449944145))) (node (node (lf 1261056275853262856) (lf 954870335600754742) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 134702322573477) (lf 864777997927317534) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085524113) (lf 8560136001704948105224) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178761) (lf 8781532981377116962864) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3244349) (lf 11208351879) (lf 11208351879)) (node (lf 99517413531813) (lf 7084387473004291375120) (lf 99517413531813) (lf 99517413531813)) (node (lf 11658617006051033448476) (lf 7379517383576880857140) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6241820749) (lf 7010609502809062080526) (lf 6241820749) (lf 6241820749))) (node (node (lf 95117487743109) (lf 3441009) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538124898341) (lf 837753101628162072) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670170696942895236) (lf 927847084408291392) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 936842191719497770) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 878301993499017246) (lf 3422724115) (lf 3422724115)) (node (lf 11879686289) (lf 1008911876090232860) (lf 11879686289) (lf 11879686289)) (node (lf 14027432077) (lf 1044949469739245648) (lf 14027432077) (lf 14027432077)) (node (lf 2007157) (lf 7010564480006927826982) (lf 2007157) (lf 2007157))) (node (node (lf 10671579275) (lf 927848738507571264) (lf 10671579275) (lf 10671579275)) (node (lf 11437512784544503480342) (lf 6715425583125804515368) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762089264516544363790356) (lf 6493920523659648335884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3440913) (lf 8560172059089269456956) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 1106053) (lf 1106053)) (node (lf 105014166282395) (lf 6346364587667236257808) (lf 105014166282395) (lf 105014166282395)) (node (lf 105565331456152) (lf 7600923341861002149928) (lf 105565331456152) (lf 105565331456152)) (node (lf 1728711) (lf 8560027917512914272268) (lf 1728711) (lf 1728711))) (node (node (lf 84122371432581) (lf 3539273) (lf 84122371432581) (lf 84122371432581)) (node (lf 1384489) (lf 756688302966538264) (lf 1384489) (lf 1384489)) (node (lf 1581247) (lf 8265096207105371308084) (lf 1581247) (lf 1581247)) (node (lf 123709555343520) (lf 6567788569145960087572) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 13892722831) (lf 878294295977984016) (lf 13892722831) (lf 13892722831)) (node (lf 11879686285) (lf 954849988058529820) (lf 11879686285) (lf 11879686285)) (node (lf 99135754491495030974873608) (lf 1044909887320645640) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1049465172316979368) (lf 6494001601647080685604) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516071190661) (lf 819749701120606252) (lf 99516071190661) (lf 99516071190661)) (node (lf 133603213615283) (lf 6641602572536254922782) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523156041) (lf 1044923083607834632) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121131113) (lf 7010609518202224869418) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 872488965) (lf 3227943) (lf 872488965) (lf 872488965)) (node (lf 123708011454617) (lf 6346391609265000529936) (lf 123708011454617) (lf 123708011454617)) (node (lf 105016045559979) (lf 7379517379178834346028) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973286937) (lf 6936768482219049484300) (lf 5973286937) (lf 5973286937))) (node (node (lf 9597722763) (lf 3490133) (lf 9597722763) (lf 9597722763)) (node (lf 11342766217) (lf 711652312061558808) (lf 11342766217) (lf 11342766217)) (node (lf 4362575921) (lf 927841586850152502) (lf 4362575921) (lf 4362575921)) (node (lf 1892547) (lf 7010609506107596963860) (lf 1892547) (lf 1892547))) (node (node (lf 10035389090457605750796) (lf 864780748853870616) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12819194023) (lf 900814488306286620) (lf 12819194023) (lf 12819194023)) (node (lf 8560262142083443769480) (lf 116009886548010) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876173) (lf 9002803831672416895012) (lf 1876173) (lf 1876173))) (node (node (lf 10268893319) (lf 927840490224205876) (lf 10268893319) (lf 10268893319)) (node (lf 33538661720085) (lf 7822239229252087496734) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510223433) (lf 8560054936911655288840) (lf 6510223433) (lf 6510223433)) (node (lf 794689) (lf 9002812845468741419056) (lf 794689) (lf 794689)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 7822194185559232315408) (lf 1466531) (lf 1466531)) (node (lf 35738222026797) (lf 864785694508711980) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608356753915930) (lf 8560145011103226118156) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (node (lf 10994520700901422022666) (lf 6715425574329711493144) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 46734412161093) (lf 1008908579166224442) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908965) (lf 855774099891798052) (lf 1908965) (lf 1908965))) (node (node (lf 97317584773257) (lf 105564055535644) (lf 97317584773257) (lf 97317584773257)) (node (lf 1450033) (lf 1008906378532012060) (lf 1450033) (lf 1450033)) (node (lf 12249052440094493458500) (lf 1044951123436044330) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449747505) (lf 8560172045895129923620) (lf 7449747505) (lf 7449747505))) (node (node (lf 88520954912905) (lf 107214598504502) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148056213) (lf 927828392710619166) (lf 12148056213) (lf 12148056213)) (node (lf 1008921229322158224) (lf 7674728314962298044424) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326217) (lf 7674692309255023198258) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 7527136352371890192400) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685107381) (lf 819754096281436212) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 7674701296663068655630) (lf 15101305037) (lf 15101305037))) (node (node (lf 918813498284261508) (lf 3277173) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055082509) (lf 7822284261949826400280) (lf 26941055082509) (lf 26941055082509)) (node (lf 6912811079) (lf 7600977402648716738632) (lf 6912811079) (lf 6912811079)) (node (lf 15638257863) (lf 1044931881311469616) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 89620801847326) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766697) (lf 954873077803057180) (lf 106114751766697) (lf 106114751766697)) (node (lf 8117504253868195217548) (lf 6493884492663606050824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 64328208916533) (lf 7231970444888118886438) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 837756402512576650) (lf 1008911880586788928) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16577388723) (lf 7822230227550390878248) (lf 16577388723) (lf 16577388723)) (node (lf 134704470204565) (lf 738678309214519308) (lf 134704470204565) (lf 134704470204565)) (node (lf 3522835) (lf 9003056046445689634876) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 1597573) (lf 1597573)) (node (lf 855771900802187414) (lf 711647907975233552) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638710399019) (lf 7822320299542938452008) (lf 34638710399019) (lf 34638710399019)) (node (lf 1630359) (lf 6936723446222775697420) (lf 1630359) (lf 1630359))) (node (node (lf 110511187435657) (lf 3457357) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786663433) (lf 864774695634042904) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819325111) (lf 7527109351664846848054) (lf 12819325111) (lf 12819325111)) (node (lf 827459) (lf 6936741465019331723284) (lf 827459) (lf 827459))) (node (node (lf 7600770206283894702214) (lf 878307490117713936) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12684992653) (lf 810740295393411100) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147973) (lf 950352989259120652) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 6567806592340562624548) (lf 7449960491) (lf 7449960491))) (node (node (lf 810731505810817156) (lf 954857689941966892) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6863008549520194945170) (lf 8264916051025648255006) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412361) (lf 7231862342004387381256) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007229) (lf 8781496949281563050026) (lf 2007229) (lf 2007229)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453079192) (lf 6346436645261274316816) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 103916399583387) (lf 8264961094718503436332) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368537) (lf 8560081960708442816524) (lf 14564368537) (lf 14564368537))) (node (node (lf 10403045515) (lf 3424599) (lf 10403045515) (lf 10403045515)) (node (lf 97318121808009) (lf 7379454317788934766616) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953575601) (lf 7379562422871689527354) (lf 12953575601) (lf 12953575601)) (node (lf 1925283) (lf 9002857866071852417044) (lf 1925283) (lf 1925283))) (node (node (lf 88520417992845) (lf 89620399194136) (lf 88520417992845) (lf 88520417992845)) (node (lf 16040583339) (lf 1008900880973791260) (lf 16040583339) (lf 16040583339)) (node (lf 7181279307) (lf 127557510103144) (lf 7181279307) (lf 7181279307)) (node (lf 1957999) (lf 8560090981101837107236) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 1008913530995081268) (lf 12282224791) (lf 12282224791)) (node (lf 11363464594523139899412) (lf 7822257243650597011486) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 123709085573325) (lf 7674638242969750470664) (lf 123709085573325) (lf 123709085573325)) (node (lf 3219847) (lf 8560136023695180660784) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 1006706695) (lf 1006706695)) (node (lf 55528357437477) (lf 6862999522521609830416) (lf 55528357437477) (lf 55528357437477)) (node (lf 33539064438813) (lf 8265060173910305767468) (lf 33539064438813) (lf 33539064438813)) (node (lf 1728715) (lf 9002893890470824935436) (lf 1728715) (lf 1728715))) (node (node (lf 42334217805837) (lf 3228003) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736881380117200906) (lf 7600869289869380583448) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 97926681115943859833552900) (lf 8265042170506912530496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2007269) (lf 792724804620124198) (lf 2007269) (lf 2007269))) (node (node (lf 7674566190327676371080) (lf 123156241842204) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4362477613) (lf 927843783054671900) (lf 4362477613) (lf 4362477613)) (node (lf 12249052440094493409292) (lf 950367285326413872) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 663601) (lf 6567806593440074252326) (lf 663601) (lf 663601))) (node (node (lf 10805780617) (lf 1008913531397734458) (lf 10805780617) (lf 10805780617)) (node (lf 134702322458773) (lf 6641602578033813061672) (lf 134702322458773) (lf 134702322458773)) (node (lf 1745107) (lf 9002947931467330224136) (lf 1745107) (lf 1745107)) (node (lf 3293453) (lf 8560145031993947045938) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412490009117514285188) (lf 864770301345923088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058221) (lf 837768494790950964) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 846764700808478740) (lf 1810637) (lf 1810637))) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11068316686594672459788) (lf 8265042148516679974936) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13893181639) (lf 8265096220299510841420) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 1098976176351641650) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509587) (lf 837761900606865448) (lf 46731190509587) (lf 46731190509587)) (node (lf 864788446778294416) (lf 954875276826345500) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100949364644900102929465414) (lf 8559919828922833928200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662517) (lf 8560145025396877279270) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478164980977407000588) (lf 107215269593152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953510069) (lf 7379517376979811090472) (lf 12953510069) (lf 12953510069)) (node (lf 9002984002601856041108) (lf 846764700271607820) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293461) (lf 9003056050843736145988) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 548869) (lf 3473689) (lf 548869) (lf 548869)) (node (lf 1302559) (lf 113262784872526) (lf 1302559) (lf 1302559)) (node (lf 12953493673) (lf 7084387486198430908456) (lf 12953493673) (lf 12953493673)) (node (lf 581655) (lf 6272631652368769122316) (lf 581655) (lf 581655))) (node (node (lf 79791760605864921497911300) (lf 3260741) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10847144904496058220550) (lf 7600977371862391160848) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356211743) (lf 8265006135112823734324) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 6493992585651732906004) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9961593097067773902854) (lf 3539321) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103915460059277) (lf 1008889887468552216) (lf 103915460059277) (lf 103915460059277)) (node (lf 40136939708425) (lf 1008922872817385556) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 1071960076145508412) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83417800140907063963435012) (lf 954870334661230632) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 92484965266054652776169490) (lf 1008922871206674460) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405532717199) (lf 720657313366704136) (lf 131405532717199) (lf 131405532717199)) (node (lf 1103514964915290292) (lf 7010555475006696325162) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1204363) (lf 3195173) (lf 1204363) (lf 1204363)) (node (lf 106113677910169) (lf 837748699420655632) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576115755) (lf 954855488033030184) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 7010528436916257636364) (lf 5973385289) (lf 5973385289))) (node (node (lf 7379454313395251101828) (lf 3440975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 6346391613663047041048) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564855) (lf 7527136373262611120182) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 8560081965106489327636) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854089) (lf 107212584484888) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040468651) (lf 954855485616750620) (lf 16040468651) (lf 16040468651)) (node (lf 128106595131529) (lf 1098994316951322636) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925291) (lf 8781415881189735350308) (lf 1925291) (lf 1925291))) (node (node (lf 954862087250813060) (lf 94568939716652) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1482805) (lf 7379508364282998194206) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 6936723444023752441864) (lf 5436465169) (lf 5436465169)) (node (lf 2015422) (lf 7674728333653995716650) (lf 2015422) (lf 2015422)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 8264898028930557345808) (lf 303139) (lf 303139)) (node (lf 855787295844221098) (lf 8264979109117012951084) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1007709) (lf 9002812825677532119052) (lf 1007709) (lf 1007709))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879653513) (lf 7084324427007554584600) (lf 11879653513) (lf 11879653513)) (node (lf 12953460897) (lf 864793391090106426) (lf 12953460897) (lf 12953460897)) (node (lf 1876069) (lf 8560226080294565445652) (lf 1876069) (lf 1876069))) (node (node (lf 114910844559503) (lf 94568939094044) (lf 114910844559503) (lf 114910844559503)) (node (lf 16040583311) (lf 918833285130780700) (lf 16040583311) (lf 16040583311)) (node (lf 15772278987) (lf 950362886608748582) (lf 15772278987) (lf 15772278987)) (node (lf 1958119) (lf 8560136017098110894116) (lf 1958119) (lf 1958119))) (node (node (lf 10330573011789929414664) (lf 864791194952532022) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12148170917) (lf 7600923336363444011038) (lf 12148170917) (lf 12148170917)) (node (lf 123709085556937) (lf 8560090965708674318344) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326211) (lf 9002866888664269963312) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 7084369458605781860368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 95507501207548606221221916) (lf 954857687056285740) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510321749) (lf 6936741461720796839950) (lf 6510321749) (lf 6510321749))) (node (node (lf 81000834017453136398098436) (lf 3391851) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055131685) (lf 819738703118647320) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172896167502018) (lf 918839885153534016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 801734202898137130) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 774708756708950046) (lf 1204243) (lf 1204243)) (node (lf 11215908654132547092496) (lf 918839882200645660) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027432133) (lf 950373883201585212) (lf 14027432133) (lf 14027432133)) (node (lf 16443662515) (lf 6936768496512700645414) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959660571) (lf 918839888039215168) (lf 3959660571) (lf 3959660571)) (node (lf 11437260579116744491030) (lf 7822194198753371848744) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 64327672045589) (lf 6936615359831718608908) (lf 64327672045589) (lf 64327672045589)) (node (lf 3293455) (lf 8560145037491505184828) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548875) (lf 3391773) (lf 548875) (lf 548875)) (node (lf 10551960982613777367054) (lf 123156242038880) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105565331554472) (lf 837761897721184296) (lf 105565331554472) (lf 105565331554472)) (node (lf 1777863) (lf 7010501415318493364236) (lf 1777863) (lf 1777863))) (node (node (lf 84122371432583) (lf 3408201) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503532199) (lf 8265096187314162008080) (lf 15503532199) (lf 15503532199)) (node (lf 12953575611) (lf 8265060178308352278580) (lf 12953575611) (lf 12953575611)) (node (lf 1013430876934635680) (lf 7674584206371291693076) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 9731956871) (lf 3383707) (lf 9731956871) (lf 9731956871)) (node (lf 97318390243469) (lf 864777994168942620) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 936823494854443016) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 1044949473497514064) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980840616371656237060) (lf 107213658980392) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 92487031319406406267060242) (lf 7084306415907579953182) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1071971074416623758) (lf 7674512142180183867400) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023655) (lf 9002803834970951778346) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3326245) (lf 1597587) (lf 1597587)) (node (lf 123708011454623) (lf 927820693310242832) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178124558541550665770) (lf 8264952087519248678956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120967257) (lf 8781415867995595816972) (lf 8120967257) (lf 8120967257))) (node (node (lf 1006739467) (lf 3391829) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402149) (lf 7084261376612771282968) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356260913) (lf 864791192066850870) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876131) (lf 7674647256766074994708) (lf 1876131) (lf 1876131))) (node (node (lf 44531361882121) (lf 878296495538143256) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819243151) (lf 819749693805658140) (lf 12819243151) (lf 12819243151)) (node (lf 7969930299079227113608) (lf 950352989795991572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925325) (lf 7010555471708161441828) (lf 1925325) (lf 1925325))) (node (node (lf 3691241495) (lf 864790095440904244) (lf 3691241495) (lf 3691241495)) (node (lf 29140480991253) (lf 810734802398773278) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223437) (lf 6936741458422261956616) (lf 6510223437) (lf 6510223437)) (node (lf 991329) (lf 7010564485504485965872) (lf 991329) (lf 991329)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 6862963493724590800912) (lf 1351843) (lf 1351843)) (node (lf 855786745484361882) (lf 7600923344060025405484) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007691) (lf 8560136003903971360780) (lf 1007691) (lf 1007691))) (node (node (lf 42333143932939) (lf 3408225) (lf 42333143932939) (lf 42333143932939)) (node (lf 8560081976655523119240) (lf 7822194189957278826520) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630403) (lf 927843785873408058) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 792723705108496420) (lf 7852564549) (lf 7852564549))) (node (node (lf 97317584773261) (lf 107214597963804) (lf 97317584773261) (lf 97317584773261)) (node (lf 1071961176731369614) (lf 837769590141796380) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 42336231399437) (lf 950363986388828202) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944113) (lf 8560145024297365651492) (lf 7449944113) (lf 7449944113))) (node (node (lf 1261056275853246472) (lf 1008906383028650038) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12685058213) (lf 900806794946347038) (lf 12685058213) (lf 12685058213)) (node (lf 1008921229322191048) (lf 8781496930589865377800) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3211529) (lf 8560226095687728234544) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3277117) (lf 13355835527) (lf 13355835527)) (node (lf 95119098552453) (lf 7527109330774125920272) (lf 95119098552453) (lf 95119098552453)) (node (lf 11658630518499183001628) (lf 7527091336166825705524) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 6241820701) (lf 7231970431693979353102) (lf 6241820701) (lf 6241820701))) (node (node (lf 112709673787525) (lf 3482023) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 7379562404179991855128) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 8265096213702441074752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1044928582776586282) (lf 7449927719) (lf 7449927719))) (node (node (lf 82814444134824463330082835) (lf 878304192522305566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953460905) (lf 105561169854492) (lf 12953460905) (lf 12953460905)) (node (lf 14832738501) (lf 1044951125986181200) (lf 14832738501) (lf 14832738501)) (node (lf 66528306159701) (lf 7674647266661679644710) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12550660251) (lf 954868685058244672) (lf 12550660251) (lf 12550660251)) (node (lf 12819292339) (lf 6862999535715749363752) (lf 12819292339) (lf 12819292339)) (node (lf 102762974726248130400632852) (lf 6567707499954620760076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3457297) (lf 8560226102284798001212) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 1138821) (lf 1138821)) (node (lf 105014166282383) (lf 7084234350616960499728) (lf 105014166282383) (lf 105014166282383)) (node (lf 105565197238424) (lf 7822284270745919422504) (lf 105565197238424) (lf 105565197238424)) (node (lf 2023635) (lf 8781388846397831544844) (lf 2023635) (lf 2023635))) (node (node (lf 92918464454789) (lf 3375437) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786663461) (lf 774702701744455704) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575583) (lf 954862085102796852) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 7010510426915794632724) (lf 843877) (lf 843877))) (node (node (lf 10671480971) (lf 810737552788455440) (lf 10671480971) (lf 10671480971)) (node (lf 103915460010125) (lf 1008893184392282140) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135754527523827993837576) (lf 950340894631034892) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108541313192) (lf 6936723459416915230756) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 117108257235077) (lf 837764099630121004) (lf 117108257235077) (lf 117108257235077)) (node (lf 133602810945683) (lf 6715389548831227346974) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750412365) (lf 6125057697579801018376) (lf 53331750412365) (lf 53331750412365)) (node (lf 13872496543863466164312) (lf 7231970447087142141994) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 6641539514444890226704) (lf 123708011454609) (lf 123708011454609)) (node (lf 105016045559963) (lf 7527091331768779194412) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120901657) (lf 7010555458514021908492) (lf 8120901657) (lf 8120901657))) (node (node (lf 10403029131) (lf 3539285) (lf 10403029131) (lf 10403029131)) (node (lf 15637749927) (lf 6346436649659320827928) (lf 15637749927) (lf 15637749927)) (node (lf 1441187619047702576) (lf 8265096208204882935862) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892515) (lf 7231970434992514236436) (lf 1892515) (lf 1892515))) (node (node (lf 10035389090457605750792) (lf 878307490654584856) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11476983951) (lf 918828887084204060) (lf 11476983951) (lf 11476983951)) (node (lf 8560262142083443753096) (lf 116010289201200) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876141) (lf 6936777502612443775012) (lf 1876141) (lf 1876141))) (node (node (lf 12282175639) (lf 927848737702264884) (lf 12282175639) (lf 12282175639)) (node (lf 64325524299813) (lf 8264961087021922041886) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436416017) (lf 6936768480020026228744) (lf 5436416017) (lf 5436416017)) (node (lf 3162371) (lf 7010609521500759752752) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 8264916043329066860560) (lf 1351717) (lf 1351717)) (node (lf 35738222026781) (lf 7822320301741961707564) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810643) (lf 7674728317161321299980) (lf 1810643) (lf 1810643))) (node (node (lf 42334217707533) (lf 3539297) (lf 42334217707533) (lf 42334217707533)) (node (lf 10994736881380184383522) (lf 7084360455804573614104) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 46734412128261) (lf 7527172407557188288576) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 936838893184614436) (lf 16443580645) (lf 16443580645))) (node (node (lf 114909770817673) (lf 105557613084700) (lf 114909770817673) (lf 114909770817673)) (node (lf 26941055115281) (lf 100063611633692) (lf 26941055115281) (lf 26941055115281)) (node (lf 100344237589254090412032012) (lf 1071972721200316458) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 860241) (lf 8560226089090658467876) (lf 860241) (lf 860241))) (node (node (lf 10805780629) (lf 864793393975787578) (lf 10805780629) (lf 10805780629)) (node (lf 16443154597) (lf 8265096195010743402526) (lf 16443154597) (lf 16443154597)) (node (lf 1008921229187940496) (lf 8560172030501967134728) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178765) (lf 8560136024794692288562) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 7600923328666862616592) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685107373) (lf 7084387492795500675124) (lf 12685107373) (lf 12685107373)) (node (lf 1843421) (lf 738678309751390228) (lf 1843421) (lf 1843421))) (node (node (lf 7527046280383705464964) (lf 3309941) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538393350157) (lf 8265006119719660945432) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528711) (lf 7822338331533634011208) (lf 4899528711) (lf 4899528711)) (node (lf 15638257831) (lf 846774597218435122) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013756563) (lf 107212987891742) (lf 12013756563) (lf 12013756563)) (node (lf 97318390276241) (lf 1008916274136809500) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535523106831) (lf 6936606350433440595976) (lf 44535523106831) (lf 44535523106831)) (node (lf 13724918087124272316468) (lf 7674692302657953431590) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 33537051025421) (lf 1008911876090257472) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292327) (lf 8264952085320225423400) (lf 12819292327) (lf 12819292327)) (node (lf 9003002018649834406084) (lf 765699906978791436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178773) (lf 8560172060188781084734) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 1138823) (lf 1138823)) (node (lf 855771900802187406) (lf 756683904920027152) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 67624193466427) (lf 8265042157312772997160) (lf 67624193466427) (lf 67624193466427)) (node (lf 2023575) (lf 7010510422517748121612) (lf 2023575) (lf 2023575))) (node (node (lf 110512261177481) (lf 3490125) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128487) (lf 900803493189877784) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819325087) (lf 7822257256844736544822) (lf 12819325087) (lf 12819325087)) (node (lf 876647) (lf 7010528441314304147476) (lf 876647) (lf 876647))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 819747494782369820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 950356287794053132) (lf 128107132035271) (lf 128107132035271)) (node (lf 7181262891) (lf 6936741473815424745508) (lf 7181262891) (lf 7181262891))) (node (node (lf 954846693886673028) (lf 954870334929666092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8929061901273753084066) (lf 774706005379743774) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465225) (lf 7674584199774221926408) (lf 5436465225) (lf 5436465225)) (node (lf 1810621) (lf 9002857878166480322602) (lf 1810621) (lf 1810621)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079184) (lf 6715371526736136437776) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105015911276715) (lf 819749698234925100) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 9002803818478277361676) (lf 15101272265) (lf 15101272265))) (node (node (lf 11476787339) (lf 3473751) (lf 11476787339) (lf 11476787339)) (node (lf 128104984289445) (lf 7822176175558769311768) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953575585) (lf 7527136375461634375738) (lf 12953575585) (lf 12953575585)) (node (lf 1990851) (lf 7231979442191768993812) (lf 1990851) (lf 1990851))) (node (node (lf 114908697059469) (lf 83570937323544) (lf 114908697059469) (lf 114908697059469)) (node (lf 16040419471) (lf 94566053412892) (lf 16040419471) (lf 16040419471)) (node (lf 5167996939) (lf 950352990869733412) (lf 5167996939) (lf 5167996939)) (node (lf 7449960527) (lf 9002812838871671652388) (lf 7449960527) (lf 7449960527))) (node (node (lf 12282159239) (lf 98966986227764) (lf 12282159239) (lf 12282159239)) (node (lf 11363716799950764785700) (lf 8264979101420431556638) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 114912858316945) (lf 8560081958509419560968) (lf 114912858316945) (lf 114912858316945)) (node (lf 3227907) (lf 8781496952580097933360) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 55528894308389) (lf 7084360451406527102992) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221977645) (lf 918828890037256236) (lf 35738221977645) (lf 35738221977645)) (node (lf 1728667) (lf 8560226075896518934540) (lf 1728667) (lf 1728667))) (node (node (lf 80999653353768227677749252) (lf 3309923) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 8264952076524132401176) (lf 12550774955) (lf 12550774955)) (node (lf 117111747322053) (lf 900825486644019264) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876165) (lf 801732003874881574) (lf 1876165) (lf 1876165))) (node (node (lf 7674638247921714299016) (lf 123158389325852) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288702993) (lf 954865381221548060) (lf 3288702993) (lf 3288702993)) (node (lf 14027432139) (lf 950373882396278832) (lf 14027432139) (lf 14027432139)) (node (lf 1657385142991847472) (lf 6936741474914936373286) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14563942553) (lf 102265521111098) (lf 14563942553) (lf 14563942553)) (node (lf 9002857884217955877012) (lf 6715389554328785485864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728707) (lf 720654015100207116) (lf 1728707) (lf 1728707)) (node (lf 3326221) (lf 8560226096787239862322) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526037914533249156) (lf 7527172381168909221904) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 864795044787683500) (lf 7379562419573154644020) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 794719) (lf 936836693356052500) (lf 794719) (lf 794719))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 97318390292645) (lf 918817894920978456) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512007) (lf 954875279242330188) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 855787294031331388) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 878304193193394216) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 1008918473160097820) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 720654014831771656) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443547861) (lf 8560172046994641551398) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478164998020038606868) (lf 109964249989192) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12282405033) (lf 7527091329569755938856) (lf 12282405033) (lf 12282405033)) (node (lf 9003002017000365523092) (lf 936836692819181580) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326229))))))
set_option maxRecDepth 524288 in
private def p32046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x431c6ec86f7219637148678e11052a434636a8710a19f05a46cf86d10da637746ea8767099a404a865d0c71bb21bdc41281691b3e00f412390cb04d6098c36390cd852a1c42865d0c71bb21bdc0b48d9f0762377415b90c98dae1c42863c82502d2367c01e82470d9a384413582a51b7a0c4c86050c580e60a4a861c057208543061d3825102d2367c6e58a8107520edc6e28ddd07e21d9c7ff400f85b2003c35250bf83e607c401850bd849620c441e828700120b6285dc67d0f41421e8318dd882d3421c0b450b98e3a376a3dbc7b7002542de418890910960d9a85ac7bb002542ce3b38ddca13f12bc234508591f221b2830c4ad082123ce1248285050e0f8c0308dd306763612478c79f017523262f285e91baa221626687638ae213ba2b0c4cb0d9e17a426e4553898a364a2a7c63b0bf511ae2b785610cc505a64788dbd049e05a417286e104fa09ec0288d7b05ee0f3c6e54169a13e372c8308ddd210a006401980511af601646ea805502d2363a0b5c90910a105a62f486cf03f211ac4788dbd049e344c687816908de11b425784191ba605ac858816d1b8a0f1c1f7839c82d7093c3b087651b8a0f1c1f783a082d317a436784cb10da1f043fc888511e606340c784db09ba1de40b4816b0c6a154c2a787630caa2324405c1cd0f971f2c40550b18ef2063447bc7c511ed42168588d8f213e372c8308ddd08d6093c370827d04fe0c141e38db31b8a092c210876502da0e34842885511f22102858c24f07aa1b8413f50af8686374a848d091082d42b61a08d84a157133427750a98de21c42852c4cb09ba1de444390a391d223d284fc3cf0dc2427a18bc24f00a20c5c13c509f849e0c6413d5061a0c20c1483ec6e5049e41f2830c6e5049e418483ec3d704f541866d986e5049e0c646e59061083210846e283cd20d6006413f506187ae0c6c6bd83191b9636cc12586e508d623c46de824f04fe01546c784b520f911ae12783a7213e11ac20c9061214a1b8413f8019214637748358305063237146d984211b95428e1d39061049e1b8413f80551b1e42941dc90a2a14b41841d387b9849e1ee2830d0a5213e11ac20c83a7049e41843728281003201548358d8f1b8a0eac849c79d1b9541868528ddd212637148308dcb077242a46c75093a14a0e9c12783b31b1e015484950a9874e429e02a9096a0c3429484f846b08320e9c83083a7214a427c2358419080611fa830c24f20c1429684f846b049e0c146d990a51b8a428c20c83a7083a374c1f7839f073a1d9c0b98ddd0772363a852c3051b66427c235842121470c646e550a1921220c284fc2491b520ab41258db3074e427612786e1060a09ea235c3a7049e421c23582e50f731b8413d446b874e421c4788dbd049e1b8413d827f06320c6c18280551b9635ec6d98d8f03f2421441e87b910d611aa84dc24f00b21b9c13f5099850e01846c25097849e424a3e4c6a50f92238284ac79d1bb9424e3708280a123075c6c95065a0ca36ca847c7591bb142363928662a10b23c48428dbca11720c4484884a8ffb10e43fe5089849e1b943b3828100320e82843c2c31bb223c43ac8dbc88d712d42355085a10a0c6c6bd508581620bac16a48f1862223c2841c8332103242c41f507f82da0e1a83ec1f901620bc423382d520ee21aa83dc4cd00b21b9c2755079899a016437384ec8ffb1c9c17147c58f8a1ff283bc909107941d6393873aa0e720cc4858852a0e3053c6c9506f91961f72836c7d911f22212835c767074523c615d824f20d23754478803300a201546bd8d8f0dc209ec1d383c707ae0f3c6e28ddd1b9609340b687650bd207e40c6906b0fed23c615d90691baa093c13c827d074e0f541e383d7079e1b1c6c78dc51bba372c0b685e9049a1d943bc88f120d71ee4428838d0842106c6d983231ba541a612780590dce09f2833c8f91051031639680c505c5419621c8dcaa0c71d3c6ed5061873a0e7c00c86ab0501417e33986390d1d41761258061050d416e3f49059921e206282bc6d90e1d33d6305881d120222f2540cd9f1b960ed46c74a7f950216dc2d58a7e950333d453f8599150133d62d985a719e92a1e5318ae100fe322a53fca870b3e29fa82ac05f0dda0a1a829cbeb0e0a3162828c0c50cc52e46824873a8e331c645c88703179d240e481904f91de224a5c9cba70e022eba38cc7050e022e4a38bc7190d4e1c5a826c5dd0c721882825c29f052e3682824c5bd0a86162a823c249048e092c78950458a4a1474310501fa03e088c29bc1ed006114c629b860f0a61410e26685f50dc613ba820c6c90f2a1c2281fc7290cc540f648688aea07719bc2f681fd207322c481bc901102140d633581fd0d0e40ce407890d119d40c629d8556a05f1964346502d89fa150c2dd858aa0570b7c23b844aa053171c813c6750d1940963c887ad067e112a811c819121e2002810c1e708b610c221ec43d01860b8a80fc1b903d6088a80ec6d70e1d406e39790198e6a1b1280bd01716c2115459e501788ae118c62350158d06079480350138e621cdc362501183de0872807c483201b0e041f5500b8c3618440508532a01327044df86c4a00f121c801500583c2026c2075003835e082a05dc0b70176198a800c24b083a0b5a7ffc1730741384612382669af3384401e80371af1384670880351b39) (ReplayFast.packedGroup 6 0xf2c35586b90ed2363c6ee90db00821b44135882d0e2a232c2819045111201ce6ea806f899617a426d40659b7a05a46cf800f052e36a414a83f104aa0a946ec86f7052601b46c2807100e600940108d11083201941d083a707920f2c6c78ddd00821b440378db305c21b54362406f848e0b9c05982d5108223e4414826a80cb1aac3b483950c42104c3218714801f36f412a81691b3e091c03283f100de10644628db305ce076c21187630526372c15b83c50e36376421f86bf0ec20e6c3b38ddd0be62094484883d11b21f0400780b31bb60d146c245f382d2367c1238d1104ca099c1dd8033008a00f46c780311baa35ec05d85f3034910fe0b48d9f05ce09541238fff087e363c6ed8041068a099c6c288250166242441e82d4884705a46cf86b30df21bdc6ed8dd90d9a10fa0edc4191a220054010807300e201b42118d850ed21d9c1ca862103b63772462cdbd00ca1ff619c87bd8ea6376a21fc25502d2367c12382e70e3a0b5c42088f91052099413383a700823ffc6c7442388320fc412a81691b3e005400f802100da0e846c283c51b96108c41288271212242c41e884d087e36cc2b1c0b30f8110fe0b48d9f05e610fc6e984af06ce047c09190d483b705a46cf86d1048e0b9c05982d5108223e441482650776363c0ed819c80df36f403283f104aa1ff43de802100da0a341ce83a51b0a0f143558dcb08462094484883d00de36cc38885628ffb36f403286f90dee421a037c0b300dd1ef66de806507e2095414982b7211d003e38e86eb001d1d8e0b48d9f05ce108c4128909107a01bc0598d85068a0d046ed8dd30e3f1c7480045639bb236f403285258672418a037c1691b3e0bcc12382d90f821c7420e90af1bb501966d48dbd04aa05a46cf82471a22019448488250846372c1e285250e36099c019800100060114020803d1baa363c6bd84cd02e606740d281db03a2075c2f9871f0d561da405d8621006213fc03784eb0ac6198c21d81f5073a0fbc110471f82e609540b48d9f048e3ffc1d183e1083210e41418db31066420416a471b82d2367c2f3c6d12129149612a81691b3e0b9417a82e71af636cc05c87fc884705a46cf845105e6108c6ee82550ece432c1e581691b3e091c68886dd084a098c1338a810da61b347ff8dd51bb20fd426680570bea411427644258dba05a46cf8033008a010401e8dd51b1e35ec26685f50ec5108e12386d1076e0992032cda91b7a0dfc12a81691b3e091c418883d0a4a1c6c1d383c9078a0f2c6c78dcb1bba0bcc84f87bd1b664374212841d084605a46cf82470082098c41588e911ea1b446898d0f21ca0b6434f86a30e3e0a1414387770ef201943c585e707d61954430890d118943960b48d9f0da2091c00480b1050e35ec35086ed0ef237642f486d51baa014c46447bd8e4e05a46cf82471b7a372c179804104c620a447c886d0fb2438c6bd81f921b2361405f87bca1c702e418582e2a1b302bc09180dea13f05a46cf82471b7a0bcc6c7804104c620a447c886d1b52106486e909f1b65149641e883102d2367c12383e10a4a0a0c34f86ef001201846ed8d8521c60b6486c50e382d2367c17390d9867e36ca38dcda91b7a09540b48d9f0e360e741d087671bba43640b48d9f0da2106412390dd1b6610fc21c8dd31b9612bc1db90c704c9437641e883105ae0b5434f90d780120a1a84fc419087e427c6e9471b907a36f412a81691b3e091c0138019005e059c0bb81731b1e010438d90d7073e1aac35c87610ece377436883bb04d220ac47487fb21b6437417190e30612372a871c1691b3e0eec0208d11061635ec0fc818d0bca17a4870cdd521bf11ac27750dd82d2367c020824707761b44134882b11d223d441e8db305b202c46bd88c90ef1436e0b48d9f05ca0b9c1718db2a1af05a46cf90d721b30bcc1739064a1af10640b48d9f1b1e010412382d71b6610fc21c8dd31b962a042578263104e20a448588f9109a21b41b38467023e07e486acd7b061603ca38dc1691b3e05cc6c78041107a20c46d48dbd048e1a6434f8287001201846c2871b08321f046d9843f0872374c6e58a8105e612bc13490c7905223e443684688f83091c17382d48e3705cc6c780271b7a09541cf87690ece37740b48d9f077605a46cf8041048e1a64134882911f221b438d87bd1b661c746ed83470f4d1ef619d82e30616374c17283091af6372c0fc84af08dd14960b48d9f048e0f841f88da9052e0a1228ec0b102d2367c01e8dd3048e209428e82d905aa1a6420c841d084e38441358dcb1b8a0a541d3831304aa36f415282971bb236a437b83f1052600841ce451d904a05a46cf803d1ba6091c68888410f8221548638da90f7a09ac131869b0d8e1b4436686d3052a0a5c6ee8dd91baa36f418987170e22372c28e85250d661adc379841d0c42432c6e283e30711432e1e583f302ea0e823ded0c71b5220fc3de8833104a05a46cf803d2196374a869c6d9081e105c1f983f503b6433e82286210dea1c52865c3a702d2367c12390cb1bba433c7088697050a0f841f18dc504aa1d9c7ff839f08ee2a02867c6dd074e05a46cf8d11052a0a5c14d8dbd1bb20c4c6e58a810e221c5c1d486b30d6e1bd43798dc51ffe1e1c1f9863b0c41432e0b48d9f0da20edc7088dcb052e0c4c6de50c7904a05a46cf803d04a2)) (q (ReplayFast.packedGroup 6 0x2094484883d07971c7c3b182d481cb05a46cf8033008a00f46ea8d7b0ae20c5407d40ad84aa0f2c3b383a080cb0e4c038800f04aa05a46cf8d1100ca153423584671baa35ec3698045118a238c07280ad1b960f1421983a10ed31da43d340ad80e2238c0b48d9f008a1b4c2658393048e1ae4056826b0bca20b426e888991962222471c1691b3e0bbc17c906481cb10640b48d9f048e03943ec87d711f22424414883d04d61ae46e5843905aa36ca462c0b1015e36cc1928d84815b07e46c78d930792075c0d0406580e2106400780ad05ca0c4c1818315089636cc6bd806511891ae612a81691b3e0e9c1db90b307410e6e36a90a880cb05a46cf803d048e210447c882903b6376403283a707960e6a032c00f05920e4c12a8065074102b605687270726003c12a81691b3e091c1908327064a36a46ed8d850dde018439d86ab0d8e1b7c36a83a11baa37641d38045053609a414390a1104902b61c9825502d2367c6d980ad05da238c6e540ad815a00cc6d980710832003c687844b0d722094484883d118b05a46cf8247066242e416b46b9801e076c6ec82c90a931b5439d86b10e210e6e6ee86d104d502b61c9825511c602b20edc1691b3e1b3412388c4815b05a46cf839b1b9636cc176800f00e2112c25e86b91af600f4056802b0726106412a8d111b26344c0a280c70cb2152439d86ab0dba1b7c1d08ddd0792363c2ff81db03f22cea689c1691b3e091c1be82950592376416a86cd1082419c13346b9801e11b683880fc873736cc007839b1af641c407b439b82d2367c01e8d0f1b960bb41c9800f04aa3444236873b0d721aec39283a10cc60f241e5867b1b1e37740ed839b167511b61c980710832003c12a81691b3e091c35586c707420e9c1e4826b1b1e20a41cd88f910da11b2462c26b04ce43044624d0f87260954471c3c507421fe635586b90e750e4e03881691b3e3444013801902ee0e4c17288e31b9610e46d982ef0ff1238e17281691b3e344417c87f99af615ce07d84678aca15cc331439382d2367c0b98d8f008201c41c9817702ce00bc00c80270832003c1238d1111c6372c540839b08ce377436e846d10da23e441487f904d6063436985e521c1119e0b48d9f0082091c368826b105220ac47c88e910da1fec0c38467038641821cdc1f91b260e6c6bd48e382d2367c0b98d8f008201c420c800f0e3610e46d9882707764252462c29b1b51209e0b48d9f048e09ac4128909107a0b5c16a871d0ec702cc6ed83331b09076e68885e50bd2375436f90de80e3003c03881db118a372a180c2b10525076e00788d902d2367c0388255104e0e7c3b38ddd073a05cc6c783bb0602091c368804104d620ac47487fb02ce1d8c20881f9038635ec0ed818a904f01c40078827118b130c189847e904f0fc46d483f507e60f841808071001e09540b48d9f1a22238c6ee876720d605cc6c78a81008223144138dd911b22322413c1691b3e091c36686ed053609ac41389091049232616484170f0e19ec46448e387de374c1808071001e238c6e581691b3e0edc2588c77185a10741818db291eb075c20b48e3801e23662638d92904f05a46cf8247104d232631e90cf0bf123160b48d9f048e1b1c36b826b1bb22094376829b1212209e41882848ec70c04038825502d2367c123839f073a1d9c0b381731bba363c3688041077609ac41588e90ff6061c0e1841088471bb4384430182d2367c12a800f00e201cc6d982ed1b960b94180407385ca01cc6e58301898611fa039c1691b3e0be40398d7a80e3003c12a81691b3e0f146e5807105f20bb46bd8db300e702e4393830080e305a46cf83cb1bba1b441e48d8f00820f146e583a7001e0954123826b104a2424418883d00e201cc21183a507c20fbc1f88dd31b5210fc6d980b906021cac359c3251bb6361437785f380c20a2a21fc41d05ae0b5434f80090515108e01380191b260e6e0a7831501e5076e2f48dd50dbe0064464407380e205a46cf82470796377436883a70792363c020826b105a232c444882b11d21fec41488f90fb22094484883d078a372c12a8d111af607e40ed843f1b52108c14d8dd900e60e9400c802f02ce05d40c685e50bd237541cd86d909da411437986c487371aa41cd854d09dd01ce0b48d9f0796377436883c91b1e010468883f307ea1c5c281904500e510fe007832d06520c846ed8dd30e3e36ca211c3c91b1e0f140b48d9f048e0f2c6ee86d1074e01041358825121220c40078423087e1bbc1938dda887f05a46cf8247064a4262211cd7b107a20c46e581691b3e091c6d980b105b2437434f841d20ba374c1978d848737039405887271b65076e1e48d8f078a372c0fc807102d2367c12383cb1bba1b441d3804104d620ac47487fb001e095414a82c905620ffc6ec8da9074a00640178167031a17a46ea85e50dda07e40b48d9f048e1b44020826b105223e43ec88271216238c41289091062108c072854d09d2140c8204071879637741d383c91b1e003c038839b0592076a211c1691b3e091c86b430186020b8a1cdc3a70792363c1e58ddd00e201940edc7951bb101c63b081691b3e091c368804104d620ac47488f50eed019635986ab0e21003e12a81691b3e091c6888dbd001e0a5414b82a51b5237641f886f70526007c010807100ca0e741d283a70792) (ReplayFast.packedGroup 6 0x96c1f18da9065a0ac46ed86eb2192376212dc6e9000e374c0078dc502d2367c123825b1bb60c9c19683331b6636a46c284270dda01840598dd905ba1b5c42088f9106a4334141425b8d42001c6e9800f1b8a05a46cf82470dde1bac6d48dd906420cac1598db31b0a109c05982dd108220fc47c890b10aa21c41c783890a3a05b41d390911b1d07ce21280071ba6003c6e281691b3e091c3ce8dcb08360ea40f982ed05f236cc6bd8325064236146d4806107c60a2c4188835121223e4412887305ca09a4838851d052a0df20f9c00f1b8a05a46cf83a9000e374c20d824704d620944848831107a0b5c2778db31b520c941f185f31b0901c6145800905b9001e0b48d9f048e01c414a82611b66001c17282e705da0bbc12e8dbd1b9635ec194832f066212ec6d48d851bb60184059871d0dde096c16e884111f220d446e828b07c20fcc0078dc502d2367c1238ddd03e61d94352425b82d2367c1308db3000e0b9c6de8071065236a41988ddb0dde1c741978d85016601841778d7b05da372c12e825b05ca003c6e282470f3a37743b281f30d4a238443a883b0f8e0a2c1c2801283e734442658dd50ae2014c0f9426180e205a46cf8323066a36f414b8da8800f01c40b48d9f048e001c47c88410be236f414b8da906860d041fa400780e20a540078dc502d2367c1238829106a237413085f506520cbc1988da91b0a376c030871d0dde0a2c25e83e1000e377420783a7084a09aa003c24707621d94003826a8beb098442a882900e20a540b48d9f1b7a0a5c6d4800f1b8a05a46cf82471a2217d46ee83b10eca09ac0028045008200f41c68dd51b1e35ec21085711b960e4e18e83928beb0fdc0b48d9f048e109413583a7218212e4207426190aa1efc0388295001e37140b48d9f048e1a6c368825f1bba09846c7816d07160e341f084211b9612e41f9c3d3081d09860b48d9f0da237743698dd500e2098434e8699048e015c2fa90430a9a15c46bd80b105b2211446587dd01c60fcc6de8329065e36a46c2806100260f640b381a487e701c40b48d9f052e048c8568da880e3003c6e281691b3e091c0388da906520cd41a183411b7a36cc6ed8d8505ce0fcc42088f9105221ba462c247105220d41338001050501c603888d91b9501c64628db3001e37140b48d9f07520bb403848d9801e37140b48d9f11b22324038c8c51b6605a46cf86b901ca20946c28909068e01c46ed48d9918a36cc0078dc502d2367c12382e71b7a0cbc1988d851bb61c74377905d106220cc484890b104a236c46c879d1bba1b443b28269000f001c35248d9801e37140b48d9f11930ec484a48c5801e37140b48d9f04a60c8c19e8dbd1bb61bbc47988311212209446282f505e635ec6e584350d6523160078dc502d2367c437c6b9104f0ec41d490931bb91ae60b48d9f048e098c1328033008a010401e86d11baa363c6bd8ddd0ae2410a359c72721c5030e06186628be30cc485c81691b3e091c19782d90166361207ec6dd0f4103e607c801701f91476256848a89df0c841e58db288834214414443f8daa1bdc159871080e31c7403843f59bb636141f9c71d03b50396030824707e60a1c34b869f04ca03940ed43f3848e20c441989091216209441f82650d32076a1ccc6110f490c4e474886e83b702cc16c40718dde42f2032c6730bf5003e00788d9062601941f88da907de374c038839907ea0fcc1c883e1001e05a46cf82471a2211046c78a81008210fc6d9844509de076c17288e31af6119c3938327064a376c6c286ef0e76018436a828b1bb220c414d8909104a09a20edc43f1b6605a46cf824703b620944848831064e1aca277c1691b3e344436886cd09dd076e0b48d9f1b1e010454082471a22076a21fc1691b3e363c0208a811b96091c68882ed087e242441281db84d6076c36884ef9bb21ae46ee44418626372c03283f11b520fbc6e983e1001e05a46cf824708820b9418183151b6635ec21f89090a3911061898dcb00e205a46cf8d110be237542778db305da34440078071062617c46ea84ef1b6601941f88da907de374c6e5839107c205a46cf8247087e2424412844103b6376416490d2888305a46cf803d1af615c422044ef80ae1b7c266844508d613bc82187638cf61e822f8c3131b9601941f88da907de374c038839907220f840b48d9f048e134c36980450ec636cc17685f1104a242421fc831107a10fa2f8cdcb02d2367c123826b04ce076c1db82951bb2377436a85f0879705a46cf82ed048e0f2a3b1c06507e236a4038839107c2003c68884450ec6238c6bd846708811d8e0b48d9f008a1b4c1238327064a376c6c286ef00c20a2c4188909104a099c14a837d20e223d40ae471b8d3e0a2a2f8c7870e221c5c2f8846d8dea14ba220c04f08d90c4e03283f11b5201c420c800f0e3610e421d8db308820c4a38fc67b01751ae636b88c88627130c0b48d9f048e344418986b90e3e35ec01e88c505aa210442288f9119620a43ee82670536376436a8d13023e038c2a6873b0f3e423238fc46707251ae60b48d9f1b1e1e740208ddd0776209a220c071001e10ec68882e511c635ec23388f120e203e21c9c04f03e723c407d40e5a0ee2092032c1691b3e0e4c0568ddd0da201c420c800f048e01940f9843b088a11046e58db31ba61ae417680e504d6))) (q (q (ReplayFast.packedGroup 6 0xe0c401430783ca06ac183820a8dd3408c0e444bb835612ea055c4ff0c4102a6054801501551ae633b87a08d3b1b54389469b8e861d1c36246978f6a2f8a2fac74917c90e262ec83888be70e4422445f1921e23322f3c1ed0212086a1e5c62b0bb20f2a2b1c8d510f9154e2ec862b0356060c0e488011006243c4868819115e082c32485ee8a4b04840fe451d893606f480844ef893a01c225dc683090a07a410544258a360fe645783f5921a223a1f9c90111610f2e2f781c9071f22bc4868802871722bc486881a871317bc4588901102207fa1c3c6f10f490e1646a88208707243440743678cee1a4219ac819121e21da184c1e5202a0c1e0ff82dd9032243c406428383664042133c6310d0d09860f6821c84bf0114133425b8cf2137c2fc4169810e20c448487cc815b1bf437d862080e31e443d34011815a1d9c01786c4801f094437e90c4800f003c6e281691b3e091c68880111b7a01c400382e505ce0bd41798db31af6372c1298727017210f423380731b1e01041d7816d04b6097c1348825121221441c687652129097e0088dbd02d2367c00382f30bce372a12dcd11002236f40b48d9f000e0b9c6d982f31b960b941298727087a0bd46bd8467054a096a039c04f01f5001e03880111b7a003c6e281691b3e091c14182611b52001c6ec82a50d722094484883d10a2097c1c6800d0f8201ca12fc283002236f40b48d9f000e376415286b9104a242441e82611b5201c412386a305ae01ce2928db2800f00446de80730506001c1b186b8800f0a0c0038dd3002236f412f8dcb095e01c4863428591aa202212fc28300e2003c6e281691b3e091c1428ddd0da21d9416e83d11b1e01040b6825e85bb0a0c03880111b7a001c6e984b30aa631dc23b8c2c850b0a0c1308da9056e1bdc8644283801e37140b488271b3d01ce0088dbd000e374c259807284c300446de81691b3e0a5c0078dc5000e374c1f18071048e1ae4412890910622144141800b070d097e135838d02d62092039c071002236f40038dd3001e37140b48d9f00e6361412f8da9068a1ef212fc3e3052e0d9c42788f904be2312039c0111b7a001c6e9800f1b8a05a46cf824700e636a41f1829700c20d9c845828280e701c40088dbd001e37140b48d9f04c20ec46ee80731096242441e85630ffa36ca130c071002236f40078dc502d2367c12387531bb60ce46d980b30f82210441f88f9121620a442a884d00e63774368876504d600141c64073802236f40b48d9f06ce0a5414b82a50ea636a46ec8ddb0df24322038c0071ba6003c6e284271b6601c419b801100e6057c6de81691b3e35ec17a8d850246098414a82a51bb21bdc142428ba0ce1f92142cdd3001e37142138db304a6106c6e584190e4e0c2421e82e3003e0a4c1fc8223146a12142a98a5084c300446de80071ba6003c6e284271b6601c419b8d8500e635ec09181691b3e00f417a815f0836372c123826104ce1b346ec8309056e28f2130c0111b7a001c6e9800f1b8a109c6d98071066e36140398d7b024602bc0b48d9f007a0bd419c8ddb0836372c41488f90fb2038c3a7854d0e4e0c2412dcdd903e71b5439d4073800e374c0078dc5084e36cc12984190d6501c60038dd3001e37142138db304a6106c6e58419002236f40b48d9f048e36a41f1829700e2361419f8ddb0dde0a144188909104a01cc3598d7a80e705a46cf8297001e371417a88c90d7101c60088dbd02d2367c6d48297001e37140038dd307c6106c6e584271b66106412380ff00c20d44141872b106220cc484890b104a1eec03886b9070601cc6bd803d015e099c34e801280e7094c05c830705c501c612981691b3e0bd486d80b91af500460038dd3001e37140b48d9f048e07cc6ee83b10da21d940088419084e106c6d98dcb04a60c9419083271b0a36a46ed806107c61bbc145883110662424485882510a60e2c002816d04d6363c1e880728023003c6e281f31bba1d940b48d9f0da20ec412382611b6601c46d4832d0656096c6ed8d8501660b7442088f910aa23741c680110d4a1bac21f8dd880e309846d9800f1b8a07cc6ee876502d2367c1d880071ba6091c1f1838910ae23a441b8843066a36141998ddb0e3a1bbc03843358166018438d82dc84c3003c6e281f31bba1d940b48d9f0762001c6e98247064a0c841938d851b52376c1f180610dde0e24839828a83e7001c6e9800f1b8a05a46cf824704c207cc36386970da6375419a832506420c0c3938d851b521cec1f180610ae21e741458d7b1b9620c417c841b075212c4484886b08d10cd613081f3000e374c0078dc502d2367c6d98427070a36141958da9066a0f8c42088f904bd0cd60038dd3001e3714213833484bf1a6c34b8247106a2154142825f07110e16003838502d2367c13081f30d9a376407f843f06a50e1613081f30d2e001c6e9800f1b8a05a46cf8247064e0cb41998db31b52361421383e300c202cc145908305b909860038dd3001e37140b48d9f048e1a7c12d8da907c609846ed8327066636cc6c2842700c20a2c419890b107e0cd61e5909284c3003c6e280071ba6098420d909284c305a46cf824704b636a434f800f1b8a001c6e983e30e3a36cc1928d8500c20a2c419890b10a61a8c1c483a92125096e190832d217236ca0f9c0071ba6003c6e281f30dd2) (ReplayFast.packedGroup 6 0x9541ce439f84aa0e7a849c63f21252ade24d8ab6a15b1e343b546b384a61aca062c253018940a631f9028a1530454824509f8cce0f2a84ac2090ca215fa133c6310cfe07344148266870f1e3c1c3506583064192849c6750b8e1a3a6c2c88f1006071c30381ab0a322e642db8d84913f235444f43f587ea2262848c3f90a212f96470879682130424086803091db06cc42948918df60712141c229050520664488819112623b42fa909317ca42543d88c690c7e18e484850958f622b4a5f2c8930bea0d8444888190f622b4c634867706ce1a345f282390b9a055c0ac871718b2414c0418dbe9b531a0c0d5820a97cb20645f2471b8cde060438d48199126206432087b51bb9211612788449033224c84a84570f6a17d41b08ddd06ce08a46d48485096e21dc4878819202a1ec461f90998f22129c3d3509591da224c849c7b1189122463da88929043240444845639042158c25b4b8d971a12da40bc87f102d424662c8c670106423e3378181038a1bac38d508b88a21e82529c08314a5421e0d98225013a078242ac8f910a92f8e40888270389224e2fa8c5517c61ebc629889317322f96840841497c72f945cc8c550bea1ebc62986770e061904348868d0466164c52883632116313c0818be3189640a462686711a1e1fac4868899210d2f8e0408be2a11717d4528836306fa17042de8717189a03e406a8e3c97cb2f946898c528f8313f42e187c0a10f0354842c53b0ab5214631e8850a10312a403845ed8bb217b2839c0d5040141c625087a6a0d705fc33790658ee60f2a6edc66f17d706041e54b8d870621e2476cddb171a23b433b81e50d0617d41b08beb1352269c2778c3f200e121c40c890f10ee12dc22884610f4230c43c09063894240de3d388c90f512fae3d888ec97c72fac09b889112021fb2476cddb171a17d44768c5511272b1c0d581e50d06081c31b8be31002201c48788ef1032224c1058481158e18dc3818677206e410e30887a6a08311440ff5037958e1a4434682390b2617342e28c4b189e020c801c4f30a3123ee45187e891db376c3208c5511da18a462884ef10a2103a476c5f51bb6315438186410cee2e340f2868306ce13bc34682331866164c528878b06c6103c23a87a10eda1e5c47d88ff121e240440c88ed20061d7c812c4810e7a1ea247ec67111f940861b084b6871306141c4501189aa1442800c18503fd3ffe1d983ad03fd376e5f38ddb1bbb1ec463443ed906a0fb26edc7b517cd1f0e00988cb0f8521463c188509bb306ac0e44dd580fa07326e9ca4d01aa30da5f1c1ab17c537161c187ea9b1f413c4034b8d971a363c6d448b591aa22d26d4cb9f0f622e623f8c87f0fe1367e41387ec9147243c4514d8f83de344c6c78415082e364e23a85f29b1f344c24d8414839f011c07941c5839e180c0e24d85845a2942689c67717c308a446c4b8d971a2f825f4c82710f52e365f48b8c9a23176431481850ee619bc2f745f78bba17da687c0d50b3604d212dc5dd04b52fae3838633010213cc2d0851897d3128c0388475081d2e365c68be1973a1ed45cc4b8d971a105425181ef089606cc5f0822297cf314c5f2c7af18a92f8e0e481cd02f205fc0c08083185a3144625854f8bba19ec3c1854e97c30cfc3d44bdf8222090a457c62b115d21462ee867b10a121c60c081fe8beb17d4248887097bb1bac0e44b8d893a07bc8128ab6900b19c406a8805206e07f258dc76d0f41064e0cd819300612ade0de8a8183de088a51ec7010a3128d60f3845b02fe07fa47ec0d503f923d63bf877b0d8923ce0c2866f0ee60e22478c66f030206ac1e548e38cb611222fdc5dd0f0617ea470d03d11f9023e04a808f006112463c884910f4d21861f5843110c221a6486886891bb176426a85ea90bf243c42f48d98c821a42464c743118922e648788b90c1523163c6878f0d8922c63d087230dba1cea454c37f07d51a5e47788a88beb2f7c58d869710e223245c688c5147a22c45f48235156e2fac31b81af03ca1a0c46c81c91002243c40c90030412120408185f50f51236e03f81cc918b2fac11b88c491b305fc0c08bdd17ce11e43b1c7830ec523265f5822f118b1ebc5f4487197c61ec45f5469796362f7c34b8b8d0d0607940d788710c4623145f188b117d2190431c8ab717ce060433781c9079620043b6890f103219dc801884b09122f82462c623035e2fac80a8819121e20043d98be90c8218e455b8be7115f06040e44871916221c2437c78b2019203e247847109911a5e58d886f0c22184c311869717d2190431c8ab717ce19bc0c087fd17be2adc0d681c9100624344078be30e36214c5f046978c221ff434b486f915e125c43788b18f5e2faa421c8430f4d22be34b887186ce2fa2437cbe90d22196c3d388638c3e087242bc3812041214e251901090a306642fd484f8dee1c4a426c0bb0061212e23887a0908b1b6c13d48438c3e21062469010907f045481640658bba0192411c87f104520f633a85cb0d1d20de40e83eb106b24044314831839220a6468882792022012404c60b1002243c45c47fd892e1e9a3f2c1ad09121f922f8c5f110311f96318867f03d21ba4105476b8bc21daa3eec4a30f591f06089858a8f7b17742fd45f789be17da3ddc5dd0bed1d3e39181f28e37079c22b81fe8dfb072437dc1ff0dd7)) (q (ReplayFast.packedGroup 6 0x2b1e5f389090cee439c4848be718aa19dc8758ac707fe29445998c51030243bc625807f0e02109462686930b7a313c2798519112a1f2c86d50ef92122f9c33b8d84a1db0e0c0fe50eb958e18dc62a442589aa19b421285ec906320c433c50e980a613aa873c6390d2143760d58103038e434e413907ea19f13cc08190cf20fd0e3e1c785eea19f208428c4d858c7e1a42620c4d302f217e2485c79109521eb2484cc410b260ffc5288ac712121a2434590dd189a315431b90cf18a21774599867101aa242c8698813070622748428c4f0b82312c03f87011b0943960d586370a76040c104881d103e22fc4138697039216042bf81790c0a1ef43b6874b0f2d433e5638c550c6e43746268c4112121a241ff8a510cda433c30b8b3301aa0604869881107e617b42f784d50eda312c86e8c4d188224242e08c4f0a762b1c599818107fe294406a866d0d12164c3d08451040a438e2ad90e1913a204a867d0cf21bf12ac3d350d3840a07f422881e321a5437662089090d161a242c983ff14a22b1c2e385bd1896313c03f863509e631543808519112a1f2c59990db18a2242c0e250db8302071286bc067014923a608188e8a1ab128c3d340ab8d2e207a035c06b0155434e3d086630dba1c9439d50cf87fe08e2620cac7121219dc62a863707fe2944599823920aa1a3462886110c7e19bc0c08c4b21021e9c03f87011866128c6c281ad18820e0c1e581e70eda422e84581fea19b19442ab50b38c16413c28c43f987f217aa83fc81d114e23a2484c3ff0485224e46287a48b0f40fc2c3854a8a2f06b40e643ff87fe164c5f390b50a2e31345f38b330ce22b1c1168b9903560ffc2c988930b56312c31f809f18aa18dc33b90b318a2242c48481c88a2f2f9c1ff85930cea1a4c5638be7045a2e640d58b330cea0ffc2c98893219a313c2a190cf189618d462a870120fe01dc0a08149012e41242ba860f09e21b7c269851709da225448587cb038d41fe1ff859317ce3154859907ea19f40a45f350cd97ce0ffc2cf9029189542ce563863717ce08b45cc81ab16660ffc2c988930cde42cc0c08909038d432e46690c9a0b2082285cc2dd0411424626a85ed0aaa22ce44e88b2883f19b484843ff87fe2f9c85c85cb189a173462585c5189e2b1c31a8c550e02107c2798b330ce24324848c4d5212217b220fc1790cee2ccc0c0817f18a2107c61650c998a2431e31c8366a18b14441fa8554947b13cc51e50c18cc21642371c6e309d542f62a18588a1730ffc5f390b58cee1a4a629c6510afd058e1b8816287ff0ffc5998ac718aa18dc5f38689045a172c2e685c50d162e646268c4b189e07940d5853b09e61954628890b0392200482c88a3041640942be490b82f205fc3de8783185919563388181121517ee3e186a4883f18e42fd43ff87fe2ccc85a8c5520fe08b45cc81e5158e06ac31b81cd100241641058209100640f41c188270d0619dc08f88930bb219bc0c085ed1a22224448481fd09a600fc0a4809f015e312c26a8c4d01c615d43ed85390626195420f846887ff314c5638b33121e2344413866b216a224c13381c5035a05fc1ff8c32a16b2ccc5f3822d173241fc859cac7035601dc449866f0302242445750af8cee429631f868c92130794400880320b20e0c48443ff87fe30b284ac6d909d50e3e1c781c6a0ff314482ac6730c721a32825c7010a3540ee3db87f6a06b01643738280972314ec2be490f8cd61a1a486c05709d5242e26a85ed116e1f2c4574909841207f407f80c906e2057a480c55f0cc523fe0d688ae91f319bc34388d11183209c45747cf91821f3a449c893166523be2aa857d1146225a474c6812129239e3a08b9091cb1c8c39d43898cde0e22183c683060d237e36790a491ab176481d48cb8cfe40d22a9c6830aa5004612a801084bf1b4c12f41db8492076a180c2510601231e14e904a9187093483f487f85424152106c68304190e36126838c850f092414342d984960b6216ac24b05a90b6e12582da85af092c16b44d98996136226dc4cb09b5137626584dc84cb091c132426b848e09aa2bfc6810afd17be2ec85ee8bd717642f542118d060842104c6830411083e341820e8b071a042c1457d8d0215f22c0c6810b0109a6123826884c7091c131416f90fe05ba424c87f1091217643f885c902b235440a47bf91f21efa460c90b2169220e4858882913b23bc44e484791de211a3f7c8ef0fdd1fd648087f4917f240447f4721921a1c823e3c90d0f8d2266486889890b3243442c48bd921e22f2433c90f10cd21d643a88e4911721d444547e791961f9a3e9c8cb0fa51fee47487fa8f6f24243db47e192121f82390c8e70e411a9646f86a48cab231c32a48bd91861952305c8bf0c1522ee460860a8feb22f430547f39176182a0b7c7f502dd1f1e3f9816e80271f1c00947bf8f7e004a144c6ed04920a22844c1af04171a0c10546878c6219e633f86868bef18ec33c85f6a00f1a0c80350878c86421a2b0c0430ac10f361e690888503093c140427f849e09fa273c4cd09cd13b626684ec887b094c21e427b849e09ea13ec24f04f909e612782788527094414945ff8bba17fa2fcc5dd0bf117f62ee85fc8a9713442a544e9899a13a2275c4cd09d51406267850085c7094c17143a384aa0e8a1d2c25507490e8612a83a0873b) (ReplayFast.packedGroup 6 0x16ac5f351218972087285dc6752175447e0c0862b03ca1ba288ec5c50d25446e314863315f54456420861306cd4446249910782220882821d04306cd3a0633b86910c221ff2431c65b092e218c3fe4d878c5207146c38803059a40f48838e80a1671a0427990b293430d9c30889a0a20f1e542f74be58c522f942f74beb8cde06b45f550dd83ca36a286dc7a109721e9a85dc5cb0d25424631b807f0a2d422e2798cf49c4306bc7105023870a21927c7d11504213c6e33684d5220d3be673e83a91ced38c6206840703413886244886e8dd306bc3749088973713cc5cd48b5916a0f02704ce3f05de3e3a703ccd1070232da6e9c6130d2131866308e071ba63e1417c8e209c0f0b9c17a82f31c49374e17682ef1c6931866308f2d1c120bc478d4c6198c2381c17b8f1e98c30bac1748e0c98bb0b9c17a8e3098b70154372828098ab122477c4c45996e1dcc63946f58c5e1bd261cc1ab0dd236a2616c66d17cf14ec8484b9b80fe43725cbc1af035a2ad237ac6290c6e2c0a28fc5290a3e1882379c6f50de6188257ec5ab08492b365cb8acd0c5e18dc3198afc972f1894315862715f92b3658286311a0d2b0e336855b116617ba220c265088211ba553c6e106360a0252bc1ad0391295626a85ec94a706ac5dc48b5916a216a142c865050a0722497c17f039117c61c18200834f17c451041a1834e00640d0490580fa294a292c90507fe032c2928acf125e124461d492f8cee08bc5cd81ab046e29544978c570c6a01fc33b822f173626744cf88e7188a145c81190e6925f079431f90290d1a316c2e0867101aa444463048e7891e315442548e1897e131445887a70f421cbc36e88c48f27005c052452587fe032c48284910f250e3e0d581e50c560604337838f0bde22b445b9059102e149410448918c4e42423c9c22f0f262a9c0f28ac5035e08dc50a86770cde2b4c314878b11222b2438088e7158634443b988e11665239e2db892f125a19dc2ec84790f421db43be878111ce22b42f584d51596406c3c789a1892a1e9a473c683035e416445188b92112082447484f1090203fc56688e70f5122460f2863f20521a3456585c101aa44445664793830219dc337822f0f262e5c0d68b9f07961db43b987a108f22e523c9c62b030219dc337823703ca06ac52b89a10f2630d403f838f0eda1e842288890934306ac0f281810cde268447f4a57830219bc52689a18796268440148298eda0f2a3c9c1ab03ca18fc34687930b8207f44148c3893431db41c1908a9053040c85c438b84160e2c2f747939ba619d4814868d186a164c2de807f187213cc86e40cb8196436c63240cb87fe12443c9401381aa032c26c888b00251e4e5f389050f262b443d78ad28f270ffc3c9822b030219bc25f84c50f8e30f46348a57035a23fc1e588070eda1dcc3d387ef0f4230bc30f865b0cfa101c1118c5d0bea03fc2d9836300fa04da3e3c7af187e29640d685b910511e4e1ff823b023e30b40c0866f0bb20ffc25f84c503920f2c4008803104e1db482c8383207a23442f684cb21762e74634868303ca08243c9877303fe07f445c80af007e018c3df90e718791efe4d083ff188e11a442588e310da0dfc3e387bea17719e43d785af2176317a526c8ff149944662c285d4a22f106c23451158156160a414c1c910522882889c6dd0ece1e1a885c827038d2c2626886629443199c33c490587fe407411b822f14422c2454b8b3b0c5619dc59f910b166a01fc380890509222cba482c78b0a2e20041429059120a439c3cb8b310eda212a885c677205222c625f84c511621ea286dc7af18cd413630f8222a03b2cf43d78b3e9b2707bc6c94df38e161c343624c558dba40da628c6dd0f0d313e39186c4989b040c86d85809897040c1044c33802a0a4a616c1ad035629341158b9697cf2f9c567863118c92f9e315862515a1240e445882e87ff0ffc5f3864112060d9a3a0c7450e821b125ccc7bd0f76065c275c6df09d52cce3c587969637187c3d34a5188a22c6a481c3ff17ce190433b868d221608cc599881914a2313406a867101f208a45cc81e503a6075c205840518aa30b461981af2222313c2e08c4b0c661c0448184f1222631442fc87bd0efe4134275907b0ef61e3c00c901d074237cc70a83af1c89444e26a818511a9240e1ff8be71666315432086770d1a08cc5288229173207948858c4d0ce2035440c8405186606bc8888c4f0b82312c38086330f16102c61681d70b66444c62885f90f7a134c3b6851112061e5a889c185083d44462d9853b0206443e104881b221b22642ad510b87fe2f9c599881904522e641198a510c8219d434685bd189e040c8148c4b09e6164c0f28683080a315461986330f1606bc83f82090fea207c32586970afd44163d287a70e7a12048828582a213079410551078bd622cc2ae51059156208c1065103901a416445190eba1d60822880d059041943fe05a80f2a1fb186c29a50fb89fa162287cc6110c3e0782274c05309d143de2798b9082331b7c27641178446045c08c803091d313cc47450f58be219e2373c6e7215543ce2d886789dc73c3c771829b1dad43be87785eea1e317b4877d03d119e19e2875c6070afd439e24481e92111436e3288208958f13f42e9490989021e9a1ffcbe712120ffc5288ac70b6e16cc62590931899)))) (q (q (q (ReplayFast.packedGroup 6 0x123410f40cb802626842068aa300262684718840d080e100c0658165170e1dcc0c1847116aa2c5c0d6848d03de0f2c22486652226212a0b2cb870dea1dcc0c181650902125c5db8bbf035a0a14437416583061e9c5aa8b610f1a06b41c0839f079639ec33284c518a1032e4d080130806032c5aa902316c1032e4d08013170e060c0d58773079619944af895d11cd004e4d0840d080e100c00980cb02ca16041de81af20462bac8358cd08b03123c0b280cb002626842068407080611c4628865b0cca1bd40f283bd0b022c0c3b9838908ca40ac5684581835e07940bf81c910060e0c81e81ff1a2211948158c64877b2b9465b8c45035605fc89241658f5e032e00981e5081a100c89180cb0cd605945738cb9035618c454781c9213e328c40188270eda212c1c1903d11a219f40fe85ed121e15446594165881a004c1038b97019619ac89181e51c6205941de86310dd2072424088030eea0e0c82043bd82ca103400980cb0cd6448c0f28b050c4a160440d83bd070640f457f81ff0bde19f45284581881a439c576836f101d059620680130196448c0f28407098a12fc0b28b050c4a314432d867d15fe0ef48738aed20562b4c2d780dd11950ef6312866b103641641c1903d119a07f42f685510cf105964d08013040e103411d84bf098a131c5cb80cb0cd6448c0f28407095a18c43f281c91002200c41390590706234410481ff03fa243c07f84650192164c292815f05820c7c398873704a61e9c62888c50cb640ac4f040cb881a448c00981e5040e268420184ad19762c1c6838a11141e2e5c88f866f0c561204244892f19aa200c3d3836f070611c43c7878d099207fc80984650195004e4d08e31081a101c20181652246160422884c5098612e40098bdb1976341c337847b08e231a466a83810f8e0ef4238847b0f4e1ea430f878d0e4608741cf843d1d420b9c74d47c783ce283c508885b102a080c06e87a70f5234043c7878d03531c8c80c40138b02130c2628013081a05948918e31080618c42288e7917a211c40d48a6b116a29c20d4c7c70352444452947c78c6219ac54781c91782200c413838311a2081448780c90b2604440b04581802610340b291231342100c2c08bdb17b2294c3188a8f115e44945e088270eda2344425890f0cfa16bc5e94581802610340b29123134238c42c081ad0f8e131c11588430c6224bc41388d1121e24ec3ae8ea29277004c4d08165081a448c2c087c70456210c0d68631125e209c468890f095a119429285af0b721ce45454843835a341c549866f115e4494401876d0706226451a8cd5109619f4680865181aa07f432885b30ab51f1e2c08e311342059420691230026125c3ba84c906ea31a42328e7c8eeb06b4318892f1cfa209c23288d10992243c1ba837b0b7229622c0c4031c6226840b2840d2246004c24b8cbb197218942c08465187e0dd4264822b14d6034439c8cb28b0339f4263822b1d462f445354013881a059455a8497002616042628b1b04411606203840d13422c1c58291230b022bfc0688a1b04560dec26445818cfa3142068c6250cde16c406a86791196233c328910c802710344d0811101fe046c5828b070c4a448c3378a1b0b7219e4467903d0bde1dd42f68383119a228c46b85d9127624fc58087a90e7a16042c186510c0e13cc27d8fff02de07f4068801282cb10344d086f5080605943e38497091e210c5eb8bbd176a22d60d68a8e908719bc68888b70f96205c51a88ff17611f1e24b848f15622aac55683c18ee634440c2845b070222d20b2c40d134238c420384030f8e114426284c315121dcc6888185116e21741e08165101e1ebc572838115d505963e38403080e103471889a1098a2a2468888b70f9623fc3e384510806101c2068e31134213142618a89030a1dcc68888b710ba0f0c81e88cf102e1f2c33786f5108628846c38e79040a164c03b813305ea03240b2847b1499210e5db8843146a3282547c17f0cd6218a544c7a708e21e341cf8ab302fe1ebc7038e7a90c72f7451a47c78f8e218c20689a11565218e2018407081a38c44d087c710c6131c5448a8f08b61ebc5eb8cd103de40aa899c5850ba520c62d88830a263011c07a4a8f8dea1ebc5474cfd8a7616025e8c66b17a20714099812d0cf240cc1024bd18cd6200c413838311a20814098890e951f05fc5eb8cb7045606b454781c910060e0c62886650cfa081406a8cfc951312b42928465156605fc7518bd104562a241af8a8e97a305fc23286f517ae2ed43358c51035a19f40e48bd1100603741c18204951344c4628867d01f22a2406e8df0a26319ac069820510220e0c41388cf22660712559c7af1605218e3e389a11c62103420384c906ea218c0bf8e7d08ca1ebc63247c7881a268437a8e31080644c455984c906ea0dec3e34ab3880e38c43b9866f030a131c892860917ca2acc62851338266243a898c40d134238c42038863098e1dcc337818518a21e9c3c48be515671e6c3ac8eaa90c71ebc559886318a11f1e68888b70f9623fc0c28e7d08ca1f1c61e50239c42408c873512f85be111a896c1af0412040c3d4874915b944ae0f883a0a25306b40d58ba09343101c4d084c5097e449e33b8c50a24b19bc1e54a53835a294a628c7a70f1a31443d05123a2462e240c18aa4a24705fc0c28b0497cf) (ReplayFast.packedGroup 6 0xc426685f8812f07343df8407081a025c3d78ae0812f1ba40e687bf080e025c3d78bae812f018c20684070392025c017801d099a125c3d3867b0c2206742fc41c9880e07343df87af137d025e201840700c607343df8831035a18c42068775092e025c53185b9169a19ac4878267119e23445438899104e18ec0e4817904b6324406a863b04b6324433d85f909a6157204bc09700c5212e3bf86df0f7520c63d78c749053014c3f2c0b501e91f8e128824f059d1e5e02a80590bf11ba63748775839a1ebc3df46f5a21a233a374c1cd0f7e101c2068ae1080631d403187970dd205e437a84811b5241644668775121e2d323bac5b50b5e322c33f8c908deb101c03181cd0f7e1034570840318ea1e5c3748179137e27043ba46e98c6226fc4e087e50dd231f424087a90e861d1c37a4797880e07945a641cd80c6103420384030ce618e441884bf045e08dc82a85930f2e2b845a68baf14a6298c0f281cd205217043f18c911926134c08185f9041205e442541cd94c62ebc5708c8b150e18d40e6880120b2228c474885b19251f8e0f28593205217046488c9301aa19c429d85570206432444b479780c620c411784bf0ce618e4203886f02f217e4266879712d21ff23cbc0630ce618e443781790bf2133441884bf1052101c3cb81e903ca245c47a8b428f2f018c339863910de05e43de876d0bf2134c266883120aa08dc11784bf081a101c201893b0f1623843f18a99225a206c40e8899117e24fc56c86330e021e5a49fc5932052170456d893f15b91f8e82a85930ce618e40bc85f909a608dc3de84cd045e24ec47081af0a3612fc4a5896b0b8226d43f1496b897e26c43f1494ba0aa164c339863902f217e426690e50ace12fc4d987fc922f095412984471355238648b84bf0fc71e9c470877b0fc5192e40f8697103a1a0c325493f81aa19c4818493b95aa296c89490550b2618e4339851b18da40a42e08c6f21ca31c228dc6370e0201fc0e68d8f0a3521be031883120aa08dc117840d080e100c4378ad516822e8452d912910860794400880320b20e0c10488fd020631bc2de8c7090df41542c98237045e21bc51b8b0b155206b431b88431006201c1c1904f127623f45d490290b7a2e9c5c98bab00fe400a49dc96912d62c2c0f38ba311eb19cc473486f8ce621bc0f481e5129625344738b4290df415411b84bf0ce621bc48c89170ff921be0d7878b10de082408190e7127e44b44218803070623f447a893a927f216c5a4493b90b6323247ac5bd18f226d44db88e690df20744138843103e1a5c40d8383103a1a0c2c98a9911fa2b6c81485bd15b22b74319864b820613cc3fa864b0afd2196876881a90b71d243d4484b9036035433890ec908718dc0e44831a18e018a02bc7bb00ae1ef2414c4c50d211efe031840d080e100c1b784950f7e20a463984c508e211ec63d8c2f10622eb4244835f1de520c623d8c2f1696034c26289bd137206e43ba819d009e0d7c6fc4829892a0dbc2648063080e19ec24a89bd13721ff63d388e10f1a1f8e3c790128ed31da41cf405780ae06723e3c65b08951efe2038063137226f424a8a61012e2eb42018c730f7e200482c867b21ce239c63d40978456025a3dfc407081a2b7c2018c73035a326431b81c902f2101c24a89bd1372018c3bac67b0f4e18443d487bd0e861dfc46246f58cf623d44254097812e042233fc63b04b5194633d86628c17389c0fc8f948b031ac438744938cf6436c30887bc812f0dec24981112222087c04b86130cb614de02780530bf104260dc810883db1a5c30541bb8daa0b3a084c1090372088410f81bb0a6d025e0dc9111022206ec10f815b03da025c018410b8216043c018450580a22a9a031c01313421034203806315c21ebc56f406380262684203850500c62d2a2bbc1ef043d135e3fe87a90e461b7c46240638cfe101c28289a1002632540c0866f080631cc64c878b081a1bd42bb8c8f11fe200440183831132018c5d685810ca22982031c66f030240f42f684d7070641640d685d9137626f44dc84ad0d06079488f90e7117208240ff81fd090231ec03180af08a2037447387bf0cb640aa2c0c22b0b0119fe20385051342004c64a81810cde100c63981ad105115de20385051342004c64a81810cde100c63981ad105226f44dc867d21b61e3c3c6901a8a0b004c7188407080618c43d78c75192e06b43338b4d030222bc4018827207a23442f68a2109a6164c3ae85af0b72168c2da8c9114c6324c645867d06f640b42a18e79027a15d21e5c1ad0f16199c2ec86310cfe060447f81e51002200c413905911720e0c81e88d1041207f42f68a210aee018c057803f024a14142a88105070b136444187e28197032c77c83af07563b4a065ce7b1dee0ed4768401381961ebc0098b890196004c718840d080e100c8918b57154a06b41e58b630fca2c643ba8b5716c61f9458c8381070a28cc2c0c497163644420dcc1eb037208721c2cb5716c61f9458c81ad0b0239ec5c0839d0cfa07ac0dc912107091dd6333862504560724519882711a216e433c43cb881a2a942018b57035a199c31283cb03921db4413884b11a219f433c85af170116063338625106112361c08bc08197004c4d080cb17150ef648184d8870b0e7c3b387a0850b12240d78e2103d221941c2821082cb)) (q (ReplayFast.packedGroup 6 0x2d1c06b8e2693271e6c7cf494b86fe25340098491129631d44e989d5119222d433d86770cfa32e465d8cb3030a03444b58a6a92970dfc4a680130922252c1c089df13c22d8c464867b0cee19f4669892d199a06140688a7112d70dcc4b4c4c90462018c20948c980261e9c30887a918a2130c464494d80261e9c30887a9088e238c129872b18a2239c02b84cd064e17e40eb880e92970dfc00989c1137e252c47188e692972d3417280130f52124463e845d12960c9c1b98a6301a6135c71284271c91135e00987a70c2e184407c867d09ae31424a5cc7d08ba13244a580970825252e63e81e7044e08c411a848d14c624b487380d30cd617c62f8881a927f1ebc5b048f59686034c52e47978e461b84133828080af184433d84c300ad004e26280128dfb19ac4ea89d30c4a06140ff8383119e19e42d781a91965130e33d884a8927200c1c181fa80af015c0158796837340cc100401388f21e9c308849106ce1bf424988f50986124c0dc86fd0f4e18441b3849100260964238c7af1805004e24887a90f4e11e4238861106ce004c37e849308a21c8c3ce879f0c2221744a488c50dbe1eec49f83c38f5e2d541e18e0692931ebc4e8485d8f5e273a1e1cd11030a22dc42e83c2927f1ebc622493b818a1cac21e86628987124423c87a70c220d9c37e84930f52103403187af139e274449f44939276025c49d81b90dfa1e9c308836708f21ea43a187af09262fdc38183590985251e2448fc48987130c36a8ef49277004c1c081b90f4e18441b3847108f611e4248893b128e3034261841304b221bc1ac8ece928f24ec00983810f4e1ea4238861106ce27744ed8479081a018c49fc72300af19ec462877f00ad24ee3d786fc83731bf43d3861106ce11c423d81b911d10fb61508f1483731bf423d84910f4e18441b387a908f2004c0dc84c307021e2430f8097082621bc2fa893b172a122487381af1de63b5440e829707d924ee1c08221068a24fc888836314951bf6009847108f611e424886fd189230fc1c08c308dfb12443d487a70c3e11e423880130dfa252449d8221068a0ccc888894714e1252649d8221068a0e04199911114c6251e1af893f9de60f8c76e493b9946088419f8333222229ac1af8ef3084e3b9237ec49108f211c400987a70c220d9c496847b091a24ec37e48b5969a2d8c1c08b568dfb12342288413116a025c0d7838116c62bb433581e502fe18c437e48b595ce31d45ab8ca314a622d249dc4c3081a21bc4a3893b18fa24fc607494798ea301449fc35904b23b3a49dc38109122fe41ac8ef2891b2ebc2468bb8925b326466a83811975004e3d3847108f6185c3d48013018a1cac21e89198f3e198a47ac7af18e523ce3d78c7a916b18c4547486f8c3e184413c804b00aa0782418c2970be91e5e308826704c2231401281c88ed3268c4ca892d132e251c31788b489af02ec29b80f284b71ebc65041b98f5e30f2009c49108f211c400987691dcd015e308805680271e7c3ce87a90e4611e43d3861100261034031805780ae1eec36f82608027130c3cf849108f211c43b4847b0f4e1e3c3c686170f521ee40dc8029005602ec0d48012837311e423d87b90922104c26184710ed21e9c12d81b90027004c214c8311c160b9c719401388f61ea4391873b0daa11e43dc84c30f4e18441b3849108e21da42fa8797002630c43d78c2e80271e743cf87a70c2211ec3d487230e761b7c3dd84c306ce124423c84710ed2114400984d710de10a4474c7af188d10a6214848918762cbc470c62911e521be3d78b9c8f2f3ebc79c82a51fb9135e6248c3f18aa2e7a142c5870cc5096e23c847b0f72130c3cf879d0f521c8c24884710ed21e9c3c7878d0c2e187c30887350e22099c130831704b607d4331846b09a21eec0d481a504a21e5c1a4883101fe26444cb8967134e0a144ca425b8f521e9c30f86170f1e11ec23887230e6a099c13083170c220d9c24884790ed21e34110911109ae06a43df825b20121ebc249483185de0bac79547bf93461ebc4d344d789861e7c3ce847b08f2184426687bb034a1e5c3df825b09ad1efe4c9894d01a624623cbce0b1c66391c7228def05ce1e541dd8c30862f119c079911103e90986016802f118906e630f861100e603e407d809503c1004e264847908f6018c3dc87a90e46203c3d3861f04c20b8c11081b9062e004c3bace231f060bd478e4493937a26e44624317837213243ce847b08f2135c18b801b133a269c249894689af00744cf89a91292124e0d28773030a3aca18bc063099211ec2fa87a70c3e088430883670f521c8c3c4861b09ae231436a9111226614b418b8b3d18d231943b9866f030a100e3818be4862f0c5c3d78c67030a2cfa18bc7af18ce317c62c8a590c4a1c140408afc84b7130c168879f0f3a11ec23c86110026096c24987bb0ae201ca009c4c308f611e4009831705de0bac3dc8f2a862f004c2618479080638cc18b8f2b0f3a3ed41dd8ea10dd3013c0d2440388f21244209847b05ce187c30887230dd21b8439a8e0b00e6100c07c46e98c3e184413d8e0b04ce069487f840382760782133c01b003a231212dc2671c4638cc173825b1c15099e13382ef05d6096c79542679f060bd478e825b8dc21e5c14042058ce2037410141fb83f6192410241cd8a5a0b3429741c9833a) (ReplayFast.packedGroup 6 0xa4c012901285ab1a8c210846910da21ac42a9077001b0e3400682d4800b1a8c34c842108d221b4833885504d600141c648b5883611a4366804510df21b4833826a878721ac83b82d6850b09641bf80130f4e1e3c3c683c32026096414283d704b20a1413684910f4e1e3c012829304ee19f433d82752156004c1bf88e30cee0e9c1888305063643441ea886f11e622d4496842708363e147af83e3053e25ea496c6c9125a3dcc7db8eb51fc60a7c2f48986925b1d942108e271f423a7c0fc803b02da17a485848b5916a3e942108fe8916b109c20d8f9e90df27843d789dc850b19ec12c837f00261ea43d387230f361cdc133826105091bf601588c48ae7189487743c38cf61e6c127802d00360a161ef8409033d09661bf801309220a1433b88e304b20f0c4df87af13710f0e2b9838113be1ebc4ed4259850a19ec03183c300260dfc14288e30f4e1e3c24890d10dfa23cc437838104b2116c45a8703163d096649686fd00260f0c3d3878f21a223cc4378381050a09643c68491127e1e543cd8fe8925b1bf400983c30f4e1e3c86888f310de0e0412c878d0922109c20d892d127f27548098c3e925b004c1428795132523ce479842708363e6a479cfe708423e8a437c7a70f1e09643c6886f18622704809486f850a19dc4dd46fd80260dfc14288e30cee21bc4cf86fc90df004c1bf828511c619f433b867b04b2124449688b518fa31244d0837912d11bf63d3878f00260dfc14288e30cee19ec33282590f1a1e2437e886f17ca24fc0c288f290df1dcc61589ad20251bf63d78cd08787004c1bf828511c619f433b867b0f4e1e3c3c687a9092226dc264896900c6104c11381d721a2251c37e8a1b07860e0419c886f07563b041f18e9887870dfc471867d0cee19ec4a489911296095c1d583b30785286e37e899f0e060e046008bff163e28fc0688c028dfb24b424688b503ca26841c0845b0dfa32e24d0cccd14e203446694947928e268447989bb14c63244496848d192e16cc87381a78c4a069a4ddc7031435251e86889bb14c6123463a8c7d128e2fe24ddc9bb14371ebc5fb49bb8f5e31ec5308bad18e6251e1b18946936f0c9c3d449a198ea1c0c5f6499192960eac1d78f4692973b0420d8eba929329945a78c9f193a034465048f391e631f242ec0d502710a1600987a70c221ea46288723050a094c46484cd0bf20c9c26bc0130f4e13240eb8056850b0dfc00984470f4e1ea4391861118a2130c13086170c3e0a1446480570056134433181f5044e13241998220850b0a143d387a900261c8c3088c510986099c12c8029049e135c4c8873910b9135e1bf8013088e096424884d70e72004c62887a70c221ea439184c304ce124412c837f088e135c1278029050a217607a836b063d15ce42e89d289af26541c08996850b0dfc00984470f4e1ea4391861118a2130c13082590c2e100c1bc8739099208c4115805704a200a40fa82850691100e1b987a900261c8c62887a709221324118823700ae269c3b4899084b30dfc00987a70c2e18443d482e5129a100c62884c30e461e5c1338261136e09641b9830185ca1324630822b017607d42b942598f4e1ea4009825905ca100c1bf894d0c221e5c26b8301134226dc7ca8c61129612444a488c904a23d7c1f18a1b10b925263d387a900260964172840306fe2534308879709ae0c044d089b718c2252c24889bb1292286e263836693773e541f1832d1ebd26de3d4872304a60b8c01588c88603106c210830105e60be471b83271c4d0c067078f2105ee0c9c797425988060dfc4a689b71376232412c846512a109661bf82e5129a100c4db8491137623244e187a90f4e004c3cb84d704a63184011878f060209641b7897c939f16f434649bb86fe0b944a68403136e004c3d487a70f2e1c8c26b878f0922009401589c505c631844dd830104b20dbc4bf43019e820c041f18f169377100c1bf894d136e11944a949b78026245c4d688c8936308d41b3499d8e4625ae172873a88070dfc172894d0026124433d867d133a100c4b584d7136e1324031841303ae26cc71a8df113620ebc1d98e0d1ca61b9413d49b3936603740698a6e936f100c4ce86770cf6252c1bf894d00261e9c3c7849100c61ea4868832d136d03460c280d092d719ec009849112d526de437899f8e061ebc606486f9ef23f9c1f1825a8807267433b867b0cca252c1bf894d00261e9c3c4849110de25a41bd88f308ca0eb41d58b5f08062c8247ac18101a121be24887a900260dfc172894d129619ec33b899d09ae19f447a899f0f4e018c19382e50826131c43789b59bee0bb46fa499f8992018c20981d7133d23d647a84651367289c06b8b5a933f267c4d88465127d26c652e835717dd267e6f683ab11e5267633e867b06fe0b944a680130f4e12444ce84c912d2018c20981dd09ae267c22c841b08ba288c5a38b1d01ae0d5c71b499f8cfa19dc172861b0c221ea44cf82530e560b8c00b802b0e9209e446285d30daa14d453f89ab9e8a393417a8fba933f0b943cb8c60933b19f433b82e500261ea43d38491064e0dcc26b899d0e920ccc19685d3133e26847ca83e31ebd268617284271c920bbc3cb8f40933f26842138e491cda267c7f249a19c4a399c7cc899f933e0494512499f81ba034c534499d88b2106c22e84211446))) (q (q (ReplayFast.packedGroup 6 0x17d44b485d30a6a29fc79d8007054e3f7a001c0130f4e1e3c3d4849100061c8c13283e305b6001419c829304b6005400f8735065a03ec63040058f4e000c3d4872307c60b6c00982590ec60dfc002840907be0014245825900261ea41bf83270812094c3d3878f07c64344132800d0ec6238c1ec88e70f421db434c86a317d614944c346a38a4a251234cc92b0a4b0d643818f6889170964009837f0812094c3b1848b0892238c0f783d911ce1e845cb8941141a258c3b68dda8917096400987a906fe000c39184090f4e0f8c16d876307bf0b8c2348017004e1e040cf83de800b1ea43d3878f07c64344001872305b60014132800d04b20dfc009878d0c36184422387490a4a122c38189df13c223140d487050f021b7c34c8cca89171e9c3d4872307c6001400982590ec61e3c3c6849112fe25f446281a90f021e8433b840909151a663d085330a5a19dc2e9814d06e63182292cf791e320bb47b2448b98122fec6058b21181a2ae4238c5af035a23e21f1c40704b100163d48723001a000c12c80130f4e1e3c248841907c60a142348005080e0a4a1f1c4190f521c8c006801304b21d8c00183a706fe1e9c3c784910f021b841ef809708120f8c149800505c6005c013819e87c70054010819e84cb1ea4006801304b21d8c0018441064e0994196800484cb0dfc00987a900061c8c12c876308820c9c22387a70f1e1e3434c8c490e761e043d0867711d100160028f6108363d7a12dc78f05261d0c142400d84b21e9c3c786a304b2101c3d380030f521c8c16d800d07c60dfc00986110922099419384c7088e0d9c23888f304b511c61f18525084e106c78f829b08e23012132c00d07c6124413283d9091614962928bfa89171e9c3d48003001a1c8c16d80130836122c305c29b053e3cb21ecc2590812004c3b1837f0922112422388e303de094c1ec45258e06328a245c013099200341f180030f4e1e3c3c687a9092225e44bd8c05035222c433b847084cb004c12c80030ec6110420487a70f521c8c16d800d07c60dfc24882651e663ef417c82ed1c7a3e3435982530892238c0f783d98f42239c4b6876d139a24c4478894e84cb004c12c80030ec6110426487a70f521c8c16d800d07c60e9c1bf84ad04ca3d1c20d82f705d2122c70a8f2510e61acc42a88e311861e841ec8e9084cb004c248829705e60b9c17a897912f63e6c72787fd11c61aca006c00304b20e9c00987a70f1e1ea41328723001a149404b82db21a23f9c7e282f31e9d1496132800d0f521c8c001825900261e9c3c783270a4a099c305425b84b6328a292c6d50dc21492006c7a9002609643b18003074e12b422083270dfa1b5437086df001a3e8a37ec7a70f521c8c1bf8013088e000c12c878f0f1a1cec34c88f30d47101c8684699932e26640d4460b880e434413e85259f463d3c1768fe688d3094c39586fd05c5110625684c9081214921f2ca4f16620354621426587ca1ea400182650e461e9c1b782db0bea0a6c2638ed487cb004c3d4800304ca1c8c19387a707ca0dbc1b982db1e823c841788e0f0eae3d342b680f887cb099400984c71dd60bb477f43c38dfe009400e84cd131e028c299870113050a160118025118909963d3800304b20e9c009809708121ea439182db0f1e1e34248826505090b6e370826704f90a1600984c905b617d41e188b10f362cac3ca828487871d647978fb70eae0be47e1856d1c6d099613282a1053e0b6c6dc82d780960b56370827c84cb1c8c1bf85f504ca1e8433e88e30e761b8414287591f6e1e5422e8c0e850b3f1c7f482f31ea10996391876d0f021e0c39d8265035224a44c28beb12f109964c3897b12560f946ed400384b20e9c00987a70f1e1e343c487a9092212b417282850f421c8c39b87390eda1e0c13390ab07ae101c868800304a60c0c185901308120f6413282d507c60f9416b82db130e24ac6ed894485b70a6c14f8f2e85af3f147608f4f1fce3fdc72a82970da607e422042d592f627344ea89cb12621c0c3368be50302253a132c4910f4e1e343c78013050a0964203869921a21e841eb87370e721e0c3d4872304ce42ac17283a7095a09947be8f7f1ef23c6402286d310de445a132c013050a1e8412c800306060f643d3878f0f1a0c2c24884070d320f5c17283a7095a09943ac8f1484cb0994415831305aa11bc88b8e1f03f23a5a16ac7591ecd0996366826b04ca010401e82a51bd9000e24887a70f1a1e3c009828504b2101c34c90d10f420f5c39b87390f061ea4391826721560b941d384ad00060b547b28f611ebe3c4c45a8f6285ab0dfc22387a105ca0e9c16a82d71e423e54366829b08820f6474f860b062a1d647c342d787c624b420d8f1f053625e44bd901285ab0dfc2238fa311e624fa001c01309221e9c3c6878f050a096420390d10f420f5c39b87390f061ea4391826721560e9c2568002801b00347a740058842109c7b9400386fe111c34c82e505aa0014479892d001a0f8c7bf80031ef100367f38ff700071b4c00140058d9a000c002882520ee05ac00684271ee60a6c0728e6d06661d647db400d85ae1a8c00640058d9a09ac132804505363dd2001c42108d20014436886b20ce41dc135800305b50b5634c82e5128e108423482d50785251e7a08f17084e24fe1f1892d93862714809469984a2) (ReplayFast.packedGroup 6 0x124404b82450022111c18b41a983520f0c77d424581e608ac0fa8011088d025e009800d000a1e9c3d086bb0d5a000c3c78491012e00441ef423b93aa25045068963172e376a04bc00d000a13443d386170cc6004c3d086bb0d5a1e3c2488011001a00144d4802f0056004c3d38611088e00843d789a480430d9c11781f4801b000c00987a70c220954357801b049e094c35e8021001a08ec04b83df01ee1cec3df85670d1903de33d867d2155025e00d80290ae203da006c253049e006c0148013012e149404b82e50f4e1e3c1ba90d10019025e1298013049e09441bc84c9063e04f41a4402184a6093c12886af0006004c3d3878f0c36184404b823b06f20c7c264823702920544297870f059e00841f6898d0f5e262211dc25300260954223823b048a101c3df8677080509164d3800300261e9c3c790d10bea1c0c010423b84a6004c12a84470d7a093c016801b00521abc00187a70c2e187c1ef823b0e760c040a783168477006c014867d01f5025e3d3878f0476434411d82530026095435e824f048a1abc00187a70f1e0a5432a837307be025c79c8fdb008a1b4c12f882d11121cec2a684d9083b140c38740978026094c12a8447132e12444ca89a70912259c1b784c9045e089c3b480968477094c0098255088e093c001823b0caa122c79e8fd71fba3e4c176841d132d1956129824f003600a400983750a4b0c7c39c80f489171af4357873b04a6093c12a800300260dcc1ef89a70e02266c81487af13450dce00d802901e508ee129824f003600a412a80030026003417280f307bd0036009800300421d64009800304a60954223824f06e608ec7958f37001a0dac4cb437384a6004c12a8447000625f42fa848b06e60dac7d6448b931a095400187a70c223ebc3d784c706ce26221b9c25304aa10741b58f8284770084129801b04a20954011829b04ca3d747b68f6b0146107420481d906e6245a010c25304aa111c12782511e7a3dc47eb8fdd1f260bb420e899712fa0a5c1b58fb2800b000c00987a70f1e1e343d48491000a0084264869900c621ac86890370e6a1d243fe865b0cee1b7c11d83cb0b9e122c3c08969082629fc0ee8fcf1f023fbc7ab8fdf118e0bcc1cf902b0be9122e00990370e6a1ea401084c90ffa19dc3a487a70f1a1e3c34c806321a21b7c1e585cf047621ac00284912026122c53f80f91f9e3e047ab86a31061122e03184c912d208c411584410dfa1a8c0a480b901f6013c2458f691e663f2c7e98ea71b7e3f3c2f482990a163072245cacd0a4a0bcc6d08f191eaa3a447ad829d091514965668f791fda3fd475d88c7091717a424586548797186c30883ca8477004c01084c90ffa19dc3d48749206e1cd43d3878f0d32018c868861b0c2208ec1e5c5330a5a055c2e9423b8026008426487fd0cee40dc363869900c61244437823b046208ac38c87010a4a0f2c3818c1c87971c0c1e545258e062c921e5cbfd183e0f2c55e423b802640dc39a87a9004213243fe86770e92173c32d87a70f1a1e3c34c806321a221ac002861f14fe149411d822320260cfc1f180f907b11496031840903ae07741f68873091614940c287591d4921ce3808bf290df004c01084c90ffa19dc81b87350f4e1ea434c806310d60014248886f12d2104c0ee83ed17f229245958c2318520344613486f802640dc39a87a9004213243fe86770e92173c32d87a70d32018c43580050f1e1e3430f84910812404c1f1886f0456088c07c833f18c121be566823b0caa0fb40a4887311620a6c4378f6691631d5c7984873854a0a7c70282f71e2d0fb61f682a5053e0aa46cb43ed87da0a9c14d8da287db0fb46cc486f85f20a6c70d486d9e6a0be471f46559656308c6028c2718422b045cb865490d71e3c3c6872320260b6a395c6e507ae1e1a37ec6fd1f363d1c1738fbc8dfb1bf417482f31e491bf679982ed1f191a8e3518f471c9e0bd47de46a38d4638f41798e148d470be417b8f328d33004c33d8763119100863d3878f0f1a404c010452596561ebc594448b8f5e30921b9c3b51d29008681b873506e600821f1c5f50e06414a132c265054e0a6c6d242659ee20a646e341a99da23b7c14d8efa8043001481b81a90f4e184400986d50006186c3d4802107c61e043d0867704c90f8e3d386110986004c89386d50006186c3d482658dc21b7c3a4836f0ba617d42968a7f1ede3f7c14d8f3a804326dc00290370352004c3d3878d0922008446487c7073d00863d386110986004c36a878d0c361ea424887810f4219dc3e386e1074a018c01080190bea131c20487490146174c29a8a7f1dc506a681b87a70f1e1e343d482e5035209941b980f887bf0f7c1f18f9105f2388a1f1c2ed05de39021efcf1d1e6e0bc4705426586e609921ecc3d904b20f7c1f182f90eae3e6a1f1c7571c590f7e3ab8f2487b3096c1ec82f105da1d5c70a43d987b21d5c7a343d985de1d5c727425b84b63d141778e4c84cb1e9c00986110dc21b743d086d50dbe26dc33b861b0f521d242e9852d14fe131c12c8f0304b70bc41768e1284b33e6471582f91e45003679c841d1e3900163d487230f4e1e3c3c688c520261ea419687a70c22130c00986d500061e3c3c6861b0f521244264806306720a4c00a801f004201a43a487fd0cee19f43e380fb074a1b840318c610882)) (q (ReplayFast.packedGroup 6 0x11cc89745378a6e03d2512c59521ed288e34d899a8aaf14ec87085569443440443b4a1b820614ec88182009433035487188e28f8f0b7c3e347038e061c0460849db89aa276a4ddc53b1375276e314866d0bd5273e29d89a08e5b1cb433149cd93063fe24e5c7810efa1b124d9c5ab202126662d980d71366268249fc63f13311cb649f844b0e5a152a4e1c4f3218926ee2cd857e9373185c3d240658c7201924d9c1350fe2228209bc7e9026d26c63f48134935b05e4217451b8b66135428d49a3894e1eb24d0c5b301ae156a4cfd05b0269266e3c887a49333170434649978daa1c3a0b4c48b00be05a24cac7d3010d264e675853b0b32156a4c8c7810efa1a6a4c7c7a10ef6404a4c6c09f0a6902b6056829293170944129825b0dfa17d24c4c6af0d6e1c3a4c3c6ad0d6a1c3a379c6f30e1d261655f808114311b9e02c86e693071b7c273497f870e43424bec3d512f7015413f49798dba0c0a35ec6af0d7a1cea371c63900ca1b8c217496d818a198a4b4c72705c515761278253063d15662ac86450ab9259e290909492cb1b8413f494f80ce028a4a6c6dd0dbe17fa4a5c48f0f5125262998ac70a61251e0819104928b16342c884fd0bad24fe828844a9263367c09c436186c20d742fa492f8cda4192496c4cf0bbe188238fc5dd0e3d24ae19683290f59016e161852100b50a460878291125513fe308861f0f224012238c4ff08e124ae27f807487f314d429786d92155023632181e10142103a045c3f90a2100060458001011924a624f8576922f0d9c48ac61121bd087e10f82210cb6374a479c7a7206e184426148ef8f221e341d044a5837a1294110468f8c1e1a3a2c7c1150e92163a474c5c50d1e183c309858b0cc2086a473c66d14a90f964d983e491c719c483948d3835a24ba212c6270849107e313841e8be718dc59943038e4e0c0a2b9c6670ae5127624e85f28bb718dc28b416f8bb605ba464c675139d231e31b911a84bf126c6c94247848e097a461c6250cce43c2113c1b3044d10be31c842e916b19044d848b1845e3a02442c3dd18b521fe23a876290830e548564227844e21022c3c6630182161a439c53b11dd203e2d8855d101e08ea437c1ef0cfa198a435c09f0b9d1ff631c86730f751f5626684cf0d6a1ab431f85cd0a5a14bc04f871087db17243fe42bd857a09f212dc3ed0faa231c78c82a31b55096612d82589063110c33145ad8b5a004a1c5c66f07151da63c887688deb19a42cb853b0dea08ea407c89d11a51ff626684cf013a190c29747e59cba1e5472c47d587da36fc79982991ed11efe33381b904751d9e15f84448e331c643da86c50caa1d9a3b4c1b70c411d9e362865313f9125e22d81e703fd082e24b8002834f069c105438b830a07941c547198d8a195450846c788c21b1a37cc0dd03f50c0e181873a8d8f061433783088d3339ec1d88e768cab1ec43d789f90ca7125400146098ce218d40c08be6885f19cc2fc442d885e194c21645278c820d9a292c6f721a1135e02986df110913262b3907a8917092443f4471851a01d2234c06901450b5602882d4888b1b6c028827c888307a46d44409813608f2162c6db058a0f0e025827c85730ae41e144038d621cea1f4c0690df20a4a1f3c6f705250f7e5e484d517850f2e1e283fa87871bdc0348292871f0f5c3d043798c5a336a180c05f06010dd60a685d286d7047c07a431780c20c06377828684cb01843768286848b079433581fc84771894510423187d218241f3422b91161f520e4c641046620f20d4c61f0f4a0d0c3d341978ece0e8204bc04702761f9204ac5890b22050c2eb40578a4e1b6402684ec804317bc81c88fc8027189c78d401182e202f4018400d8c7a02540cb81e0800b1c9c37083050e75000e008867b00c6004433e800d000a1ab435d873b0f4e196c0108677099a00bc00180130f1e1e343d4849121a21d241b5902b09920e9411883cb0ba60722010c0110cfa003400286bb0d5a1cec008867b001a0014017867d0cee196c00187a70f1e1e34248806321a2008402b902b0749015e02b87af12bd015e017801d033e1ebc49c8a09131606043818eb0804327544a08a0d140a258c2388a108023025c00680050f4e133435d86ad002618440088c510bf2135c1b5873a8023102404b80130f42003400284d10f4e185c33184cd003a1aec017802b0d5a0094001878f0f1a186c30887a9092200441d2802100ae314439d83d7080e0a4c86881f504560de426381a88457132411580a30a66175c3a481c994fe3ec43ac8fde80af003400287a70d76004c3b1805680230034002801d005e00ac01280130f4e18440088763039100460098c51001a001426887a70c2e198c0f780970f421db435d86ad00061e3c248873b07ae101c868823b004a0a4c3b686bb0d5a004422383030992099411b87af0489099600e802501460c041f682651e790c0648a898712ca25141c7892a812f004c3d0876d001a001426887a70c2e198c00e86ad004a1e3c30d86110f52124439c809708d211141938339129a07bc407876308120f5c203844121a208ec3d782450d1a08dc2b680a30d460fb41e1424593a224e44af8beb1411025e39c8013001a00143d0801d0d5a025c1eb8280812f1ce4009800d000a13443d386170cc61e8400e86bb005e00ac356878f0c3e) (ReplayFast.packedGroup 6 0x1ed4634496798f2259c5fc84ab173d259e63c83ff0f622cc42058c7907fe2b4c2508c4912ce323e3b18c8d87a22a8a598cc7916620ffa63dc6711436318a63cc063097e431a598c4ad1662129c2084b31880a19dc5688d13090212846388b3118e71ec45cf4c718f6230fa598cc7116622cb48118b3e98e307943d88c3114b21184621c3651505259e6338c43167d0e7e21983c5073d10de21b846691d31484474484f8ad2259a417c6d921d11dde12580b300ba1eda037c04300dd1c2602a83d504f10ace159884e8d430cc43d241b58da2143415381b5105620bc85188750eee1a8438442bd80960af2637cc6f1d9a0be47744c6f85e20bbc7694c6d87ae0aec3dc4a8b9516034c06b8b8098cb3bbc1788f0495172a2c06e8a3298b7316c6fb82e71be9316e17a82eb1d9931561758ee898a737f41748df698a30b9407c48fb8bd2010c0b68765076642c246fc5e900861d941d988de8fd7040c0f280d306b604d4322c7e90fd623ec1c1864497d32fa425b4929890a07a44944c4d8c7e170481790fa841f229440d820e92071b4c26d8903048d311e121823f03662a02622c487223d310e3378181090a115c1834c3d890a158c873458389e616842c14c3b830217b2617c635187117be33785ee97c705fc5f181fa985b05e45514021830218ac0104c2b8cea16f42ba4c278cde06040fe4c259b8a07ea611d05922111a561198694832f111c22581f1032d308633b868c983f2e341004a1b83ca03542cd8a1a981f221c4064c0d8466149a494c18318711ca6394854a9183044449446e591822042270c6610cb6172427080ef0ae90f7637283dc97271b2c5c9469f83de128c22541dba14241dc82e869f03b523a616487128aff14ec474857e98173e9c2868db2981300e46bc4c0589561eb2061c0c50e4e030c1714c0386fe1daa600c4750d712ffe243848519452ff612a8253089d2fee2f083a286c306cc10d42118f1606bc2448633020607a4325821086b30d841ff835906be290252acecf1dca0bbc6fc41b58da229520d8c1b103692fe63d883fe97ef03e433e80ba97e70afc4224bef89e616840818f8e97db19bc8004be78b4e11c25efc22511d91886114869483bf077c0e98620861b0aec1864165845e0592247c48f00052bee25f8002952311e435c87a50f02239253cca910ca629e2560c1ef15812a463d88a909583127c815486382fe218a541c5632111087610e8bdf0445291622b8ac0929b25342ff87bd0ae218ec8744985930a2914041807d150526164c28afa97bb1b6427646958c821a525ebc3af07663b6a186c30d079e09ea5e8c6570f412efe36d8bbd8dee1c421dcc329065a1ea2053c01f002e029a1dbc3b9177a2efc1db83a91d650ee65e883b91e960ecc79b43b987560ee479f4bd19d123a2c1d68e92977f2ef475683b11d792ef61dd83b5075e3f6226ec04309b92ede5db8041008a3ada5dbce8b00863d0a5dac14b06f914a6294871697631b3413448299052025c2974b7d8b9a4292568c23311b1236e31a88da9363040c23889b091ef08d446c4887914641640f28ad08aaf19c403287fd02f2134c2ab81fa8c3b171430e418b82da17a43b2818b11ee1de226ec18b110e13720c3c16d030d151e2a3859082e305c40fa46678cce19a43358b7c848b079485c82448407156c8708202975b128c0f787a70f52187c19f8222845708ac26c4bab8db609fa4bdc5e30bba06921eec3dd12f52ea602e80350242021a5d3c6cb091613644418832974734440c288b7102e07ea396c4a303de1cb25d0c58720992e760888ab681bf00ec0fc80de973301841434acd82fe0c1a0c4d03b031123ee4519059159923a647d8d0e8c3b044c474822d0cb2196c2c5861d04352e5629d859b020619c406a81e5221d2e4e28684d8970f047c56f85b719b92d560c08c38969306041834b4183d2121410649a38f221d244d144719146416456c4093812611c2474c22d11d1239e31388e6804319bc0104b3d8b3e30b2599c67b1731192e2d0864a963f1ed453e4b1b8f6a33b2585c345059d2c2625087ac9607259418f4a45948a01fc60e4afd9bd204b473541158e920452426c5b51099288e45190590206083e107820d0c0e314a1fdc791094e0fec51141bf8b8606fa575c6e104da1cea572c5df16112b861ad813495bf16d42dc8a728b7f17843c34115822a16fc56ec5430b19221e3fd888695b715b42b2858895b3040c62686070b0516ee3a485430b7643ea56ac66921e52b4629d8acd820643aa563c45d198921362d18cd8836b18640da884c958311741ff45ef830217ba55fccc3091232aa55ec01b005a067255cd09919492ace05d80fa956311745264aad8b6a16bc66b4aab80aa0692554c387132d2a9e23b912e8aa71dcc2a943fb84aa09441fd4aa38f06019224cc39109312a662509042951f07940bf8c3885230a741804163813e058a0dfc4fd0b1d024604881bf05212a2612a8253088d2a1e36f90aa94df118c526451389e6165428949c38a76270a534c4a10f5129960e58d8f20052986027819e94bb1bac6ec4a5b8e7a2892033c0670061295601b8268823304642ba46458c8a0802274c56909d12946024819e949f172c82f4a4d8ce203741004a4b86fe10c24cfc99f04191f1e23987c6946f128451b4a3f81a6080224cc499146f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc6fc851d082a0b1c1648532804b08bc4f6802113c208d42d28923128200740158025212627fc052807f059625dc08e8c48859713442ef886e845f059401089e1046a13442ef823910de08d40b28239124627f44f6802113c216941b285a712c600740158a0501ea0354104863f045e1a24572422f899a007426780251c7614bc29682cb014508264b18923140a035400e802b01ea27b411a85a7128200944ff80a50ba230da0b2c5a5004a00ac0b2811d00422784117911482cb27b401089e1124616943b482351282258c0b2897703560794104881f0d2e2e545029029129627fc39e85828ed303fc081897702cb07bc0b245a58b4a25dc4918a1113da00844f084d10bbe21bc5728963140a19ec06a86f5141916964918235128228444f685a5020606ac4b181e52196243a11acb3913da2cec4bb80250056047411a88d912c6248c00e802b120a281211ac02113c208d439e8a68846b2cec4bb896303ca08d44fe89230c8227b408180250056047401089e10bbe133c2d3857f0ed2128450289d5035e121c5f78e750b8e27fa59dc02113c22fe450888ed845223b23e3cae5094607bc35f802f0f8e0b7c84c83a1089d008635d86bf0d861ad4356871908322cec0104c59835e069a624c1031afd241607a890490e319ac4384c3780fe35ea5f4c20b07c51eee33d84cd003a00bc2fc8be90f7530d67cc8f8b05e63c8a5aac22503662d524d3c103134d2fe63428b3896ab12ac8834021967200845aa87b10832133400e802f12c6250433b83e3210227540d6852917f22832607c4cd003a00bc5fcc42f0ffa2fa63c1819c86c304441b04b93845a42ea50cc53b130f19c450c48858bbe133c31e87688043106435d86bf0d861ad435680210e32087e33b83e28043008448e86bb0d7e1b0c35a86ad022212ac38c822d043d195621788850ff900864fe841913da0074012811f0b4e19545aa89370c6e19dc1f1908113921e2c0d680212052261c4f280a500fe1c0468a90b28043106433b83e3210225644f484d10cee177c33181e3126e1aec3568411191e1cec4f8847d152e00825aac4190cee344c1f146558caa27f20dcc1e70cd6243c069845d03712cde59b8f2f1e420bac7074b49a1ea4422482c1031209236633a88d8967f079437d8dd8940f08a41b349ed940e194c3d889ec95cb07bc5724b3b8cee22c41f14b398d7e1b0c35686bb0d6a1c6259bcb3705ea0bbc7c34b379c6e0b9c7134b3588ba28fa598c1030fd2343a40cc1ab10312cbe00b801903e92b3e06e87be9597054407c46c98d92143403742ff85fe0af2564cc651c0122f6340853b117a276a3e4c1e70c6a135406a818111a9092612486ef0f912b166cd829d1e2d086e10d86610f812a463b68c0094cb40fc4624a5981aa004a510c4a111e528560d6900c8aff040c1b28b950c0e15fa4edc8970ab5193632587f50c9a312a4b3c1e5181e23f2494c0ff133d22b645c88ad13b5236e08185a109e606ac86988da91ef19d447b490581aa377a45ac5c50d29206631a807f219d1c6e33788708be319c406a81e50be2401a045c62709aa1654279808a8ae706142b945298dca1c6a25cc039172511c65f488da866b12dc19a9014884b07943158b54839706b46ea41b5839606d480e44138972000a1f1c02b005e07d457241b5836a194c40c41cb9442259c0da85f5218e11c452c867706ce22d46c286930c46164c2098c3f18ce2b4c62c81ad0302020c0e58803207a239c62f85bd07c629946314413944219dc6c28a59116a11c48638967036a17d420987070f2a30d462b8beb1591104e0da896714b222d42098a2106ce184433b86931b0a109454890c7159e06d42fa90bb0a5202a44824425944219dc3498593036a259c52c88b5082636141b384710bea28545628c35084a020c61b90bb0a5224a250ac47906ce184450a854d152128563c5866f142a06045f28a978eda1ae250ac3670cee1a4c0da8529116a17d456590bb142a410c1b184bd1de9109604181810849296623881b5103111c65108967036a11c42568527082911c623883fe920b24146ca44719442259c0da88b5167e17d433b8d85166a1c1c349859306ce431c59d86290bb22cbc3c58a97035a020c8598b3908e216f40548529166e260c26a8dd69443288457d83ff0f622cfa510c1b515f620624b3c49117f2259a4d3ca21096d259e0da849110322cfa494c0a91b2911c611b911c826f040c2388136836b259c03881b4881b19bc5a441b592ce2cc40da89a7050610341ff892918e631c43d4873d08a219dc56883ff090e06bc3a48c4920521ec459f8a5918b2318c0f28bee98931ec459f8a5918f6317a50dc671143524a659881b512ce102c49449a792ce2cc40da840b081a11fc494c6410cee0d9c35c87a70d1a075c3c687a90e461b743c3873b0ace10ba203c62b125106d64b381b5000610420dac40707fe31c43d88b3112ce1e9c3d48723191e1e3c20383ff074e269c4d488c5139609cc60086b907a21ec44d389a915a6319c59f8c49118a06b40c08ddb0906423c36f86d51d1a3b040da8ebe996f23fc375871a966332dc1ff8ddd166232de4b380029943079461c4c9f980232763b68bea992b18cc32548618c022182431c63510c531e63388acc96631ed41ff496792ce2cc424a8bf896632cc424a83fe9663) (ReplayFast.packedGroup 6 0x12d426dc7551aad12d62378d53096a1d6c6aa44b59a1611bc6a98133006e0a8c131882d0fa61774378893304a2006c6a2805f010e140c2858bdd1aa111be685846f0a06252c25a89531aa912d6685846f1296355428188fb1aad11be68580370546098c41687d3120a34ac2378d1d025a021c02f8d45068a247a237cd0b054600dc131882d0fa62414695806d027e11bc899891e88df00f417284b480db342c368806d1aaa0c4e3ac8d4880db352401b82a304c620b43e98825214225cc4828d2b0626355c1488d45056e1bdc036899b05250c4e151803704c620b43e989051a561b5c444882b062600f41728585068a351402f80870112047c09681c31a3a2374697846f11f212d62a68569077a3542237c03d05ca14846a886d300de136c6ac818103060d3c1e98d4d096a11ba4b9c5031a9223ec6ab89538de2265a47dc0370546098c41290a10522351415b86f70d391b5e32b860d0d191b4668586d70da20a5416482b11aaa351402f803704c620b43e9803d0c2e195c306868d062a34744a588fb010d252e2ee85030a1a35442b389828daf195c30684c70d211b4668586d71295098e01e82e51c22098c36886cd074e35641a78d5486030ccc1958d57060235124a5c03d1256252c4a9896f862a34724a9c61711f723ec3d3494b94821ec452449398de224ca495c617053224ac6a246d78cae183436b44e98bba13a201ec03d0c2e1e94448c3310f4d1de628688908daf1a440ac868c898b1d2c6ab439f898e34d21a7c5e10bba1b5a15cc1dd1a6900f66a48939007a1e746ac403d9a9206d417a8d1d007a0a9414b82a31aaa351468582510dee0ae4033893307ee0d3a01ec939073e00f42628d34896717a4697439f874e0eec0278d2e807b00f4368893904d220ac85185dd09ae35441cf83c507a2352c69787650bd21de21cfc5dd09ae35442f0804f1a5e17a43bc8c850eca352c1cf84b31a9d24e66a682f3036924ce2f085df0daa313a48fc7531aad00f62ee8045007a354426b8d1c921f056469a44e98a0614342878d5109d2354a482c05d024e021a18ec31d0ada2b2a027c04f12f5240e0a48d3491f704840968d2b065e35220eac1d51a69019e02385df0bc602d403348f98ba229fc6a941d58bba178c0ea819e91bb17742f18a608fcf183433143178af20c5c41c87e70209236631388dc91ab186c3d18588919b059411f46d78dae1e1a463c5bd047d0b6638e830121060b62460cc5b14a9089e1af8226915b143426d489180722e9a3e3c24f0f8d0ef602283bc90c318dc52b480f891e2fa2404c6cf11f5022e336808a845f18d411747e3808a240a3eec62b18750e7e1f7839e8fab01dc60445ef8c5617ba037c6cf00dd1d9e187876685ab0c6c16a47c78fc6262a3b4c35f1331016e166805a8cd319a440746f98c4e2cf2344c63d1665184e33688908b4b077416745978cd62d222bfc463147d0ef636983bd048d14b6429861f0fb91476255885a82371d240d984ab02363014111861b2181097e22d8381091207a40d78acd1942191c43042358c52176434084f3115908be2d08b9a843f1ce41ff41658cee00963498c210c8208e2010c235045e087c0108165004a27b44fc89590412078c34084ef13921e2c0d7825f123a30343ea8c0f126e27944f888c709e6126e2ec880911fd097e6258b9513d240a464a89e4845f1ebc012422781a604d210fc48f00430594103802117f2087c4ee4165804208bc5fc822702ca27744a9893309a2177c33b8c0f2102276433189c50cde06040f188ff17d6200c3b6838320821ae20b2cbf9044e059449c822f004a007435f802f0d5a257c1f68a09033e060429689f90afe147424d8ab704be090c0a289bd0f0e1dcc76184b31d5515fe4af893907da28240c084d10bbe21bc500863713a2295c40183831582269423186f88a5b082c117416582ca08ba141c61f21a9089e117852d044e06cc5fc89ed09462f7c1418a81123e27e407f87c7134a0d6c572866509a2177c4378a010a762662296c22f17f2008468989dc89331e2c0d688b887db19ec57242cb988e15da10ec4a303de41c430f821c845f08bc4b982358f620092117c021091e25ba104c4d10bbe19dc33141658cee2b92012c02109a2177c4f08165004a21bc4bb402592c608bc10489410356059401284cd003a134401781e517f228442e5883d0cea293c84986230aea28340cf89ff0192060446a8c271cfe2044285910a845f08244a0820702ca009401089e112c608bc247823c845f079426684d10b9619d411b857513fa032407889a908c608bc4069059202a42644ea422f899a309c50689ad03f5082601089e1004a05940e48a1113da0fb44ff859d0c5a258c3358679119a4164165901509de27520b2cb3902ca3034012416593da009401089e1128205945088209140a165c4b1890f11a2209c4678899119a4164334853b118225dc11789c1046a275480a82cb891e27f211ac963140a12644d480dd0ab508be318822e841300844f0848f041108be0bf8dd8841328144f6802113c200940b28a110b2e08f40f789411422258c5ce8111093e275411181ad0c2623e43dd8a0c82cb258c4a08a050faa27fc3048c0f1419009601089e113da133400e84cf0056248c11a85a512c605944fe85a706ca08bc0128a0501ea08242bf80d50c7e)) (q (ReplayFast.packedGroup 6 0xee2ee800b1a7e35346978d1d03f200f41e38d4b07ae35644048d510dce153483c876502da093401d80090082352417b83a7049e342c09680e70fb21f5c42a838d0836353c02b80491a69015e0208d491a3a342c0968d2b00ba02bc3db89110b92057a024c5df0bc6085c0858238801301046a48d4d1a3a0bdc01e83a7001634fc0e180491a5e00ec0fc83c707ae352c6ac816d030e1d943fb87fb02d61f6c3e8838d21b2106c6958d4f0572342c09680df00120d04042829d1a8901260058d3f07aa00f62f185e10cbe00f4024844c807b02242f1800b1a7e17745558d1d1a9a17842f183a31a9600f46a7841b1a5e07e41d58b42807b17842f183a31a9635340208d49001634fc01e83e10112347417b83f71a8a015c02580551a1634bc14e81f907562cb41378b1c80af34740208d49001634fc4b280a705823554685812d006a015a01ec03d01123472053c2c31755028e2ee86150c1a14cc29a85690dcd022600585051a7d00f60058d3f007a342c037c04b008b0b044b2403d819217842f183a31a963534020800b1a7e00f46a28045055a01bc02a8b030e1101be0058d3f055a01046a48d4d05ee032469781f9165a2c7458182a9002a0f9c6aa406d8bba178c5554045801634fc1568044807b00d40208d49025a35342f085e30746352c0058d3f0bba00f41d6872b1ab100f60208d49053a01dc0058d3f0bba1854306806d007a1b9c83c85670a6900f66aa86ed0082352414e805f1aa21434043803d0f9901b60058d3f0bba1b6c03682c3069e25f46a88bf509663562036c00b1a7e093c2f085df0bba1b9c83c903521361ccc6f940578082352414e805f001634fc2ee828910721f4c04385030a1a41e46a8404987420fbc2254041801634fc1888040808b002c69f83ab075a34bc1ee8d588083002c69f804120fa002c15d8d3e8083002c69f8d5900820aec00587091a7d01060058d3f1a5e0aec8348d510082355436d844517e60c3468e83c71a9a352c0fc8808808334bc0058d3f057641a46a885e90082342c30a86190c1a1bfc2868533008a0784263804905aa3472024c5dd18ae197432b80c9009233dc2ba815906f9012606e8b74808b185430680410dfe14cc6858d510a1a19742ee8657130a34d40a781591a3a354c2ba855119ed01060058d3f00821b8415e404180160c4469f4037809617742f183d503b2068a005c00b009234ba005cd3500da34ac02080451aaa002c01b8d4505361bb40308263104a00f68508286806f01146aa832d0989002e01b81dd00da34ac0058d59008201146aa803d04ae352402b82a5008e05241318825214209946a282b508d101b60228d55062601146aa83330989015e3ce831e8017002c01e82e5008201146aa86cd077609ac4168889006e015c0518d5100de14246a981571a69015e005806d006d002e01e82e5008201146aa86cd077609ac41290a1006e002c6a880571a8a028c1638088814701146aa8037009a17746a486df09da148c3ad8d52811301146aa86ed053602245cc8d2a811300dc026830080af00dc02682b500d20ae4051400b807a0b9402080451aaa1b341dd826b105a222441587fb104a428401b82570bc217742f185e90ac201bc53c850300ae0a5416382b51a8a1bb45cc8d2b0112435c0238d1d01aa0634005816d0512352c1f083a1078a0c7a044c037056a0b1c02282570b4a34d202bc54d0bba029c53c4045806e00f417285dd059a015c6a880450da602240248d2f01c607546ac85e914f20eec135882d11121f142b0806f0a9a140c053c0a9014e070c0c780d5226234720eac3d3069d012601b804903a9038e0448037059a038c6a9852b057202a2071c037059a038c6a4839b09b50c0615c894e81c7164c01e82e5006e177402b8d51008a1b4c6a683b504d620b444480890cba195c18a8d1d0aea07e42a88a2d0b6e1362044c0370112177402b8d511a6a095c01e8037060234bc68e811f008a0b940ab81550282354c18f8d2b0aa21e740578d5901c641b42b043018bba178c0ec8a508113240c01b406d82aa34d201bc4b50daa12d468580370532351437b846f1a920b243884037873e02246a98d0b060234ac094805d0c2a19742c5846f1a9212d4164806d006e098c5218a47105a16744ca439f807a11bc1b68d488603342c2378d490656351414c8037060102262378d491a1600dc044832b1a8a0a64180c263104a4284180408988de35241cf8d0b1a56017425a846f1a9201b401b803d05ca197c32e86150c3216142748d3504c620b43e986d11aa2022428185d70baa16441988223118d022601b865f0cba185430c8089077a070c2a682410ba6088c19885908da3197430a85210db223a42ea86f10b211616237890f1a9113a6685846f1256352225acd0b1aaa12d4287894b1aa512d66aa84b51aa613a426244b5896a342c2378d49007a04bc4b744e99aaa12d408f8d0b006e0a9c131882d0fa611bc6a4806d09d234ac02e80891a6a070c263824289d3355425a811f00da18543068585226617542b38532896b342c01b82a704c620b43e9906f08de3524036803d05ca12d46a9874b1aae13a4043805d00be34ac1958d4489d3342c28184e91a3a1b442a680e3015e34ac0a391188da3140c48785d6896b143c043805d00be34ac6a283450e9a355a237c46f1aa6) (ReplayFast.packedGroup 6 0xe3e23181b4814f029c6c24099859e0f3c1c7405781321a9c28c84af013213843018a0d141612ac48b9037045a29e41b280570dae334a02bc457090612dc43b887910f6217c1c1882700ae139464b4603813214642708bd903ca401c40f8697095e19dc32986e919a62a64250907104721ea43088b7d0c061cf46108cfb1a06172c512846e8dd30794803905910ee207441a8827090e2834505867708ae015c25b8c9706ca0d743ac875314f206d45be847d15521b6635c89911fe51b5e0f7849f17fa19dc572847b0da31cd483146a78f622c1228cc4e1213232e2272c7810d7211f439a81b50b0a11ba270c7b1013112be04c8653012312bc3d88d06808306f402081110122138480f40998ca62bd467890991956194433b84e508de026423d8bc903ca146453c82390da2361466d45198cee06b45be8cdb0e02146440e88a72212120430187a914b633a228cc637117e209c2f988d30a310266272846f0ca633c4328909919562bd431b8cc303ce1a9c53c85b30da2336c04c8c1700fa072c1b188070fde2172368c7012122200c3e58383120e238c2f98451152d1a9e661846f0cee33c45be8cdb0e021a9c364c22d122d1a9e6788bc921ce13b440d881d070622fc2c285f3036a1db423e86b889cb194c6788651213232ac57a902919b62aa4272873907fe17d453c909100fe16dc069835f126117d62e585f48a332a4464244e599e240a466d87010cee32ac31b8cc309ca29e4848807f0b6e20044039059209e439c2ef8519179233a427885bd0a8641243498d6f0426198a272ccc319e232ac3c581ad13e227bc2e590bb184208b43088bc909da1e9455f90e70e8e264440e88352036300c1f540998c7e194c2a6867713e227bc1b382390127437c25590370c3e186c3d4870d04d6084c049901f01321394299465d8e7a0c4a328c65319e21ebc6774603894217143a4858f0c361eb22fad0710c22409a2efc63700fe28f22d4c80b1129169606a86710a76221c4ed459d928a174a2cbc6610891161e32c87a08b0b079c55845758e7206d22b4c10309e61684882452b83f6148e6e2813889db2f24642902319e113a6433885689b7079c59a44d98ca612ba263c591004111ce23984c585be1a7a25acbad0d3d12ce06981fa895f1ed43d78cf085070a0c429446f88de194c671447b83de128c86a826b0f5111be3d88cfe88d31184541416b83ca05fc61740e782d6039c54e4453878a1ba2201c40308a60bcc17a8e5288a721b47e044039e963cd417b8e1887fb30d420182ed07f9100e2018f44888b0eec7da442988521dd2063c6590cb6031a21ecf8d1c7a0bc47de44279f7238e41788f8888370bac17b8f9a880730d41748f3087fb3e641738fba87ef0fdc1fe82ed05e63b921fececf05d23b321fbced31dd20b9c77843ef8cda23621f3c637151d0f7633d877b0f410f4e0f281ab0dca309a1dac505076a425a1e2c027003203ea1dec5dd0ca10ed6025815a875b05fc12f43ab8b5613542ac43a38cf617fa1cfce1905d63ca21cdc027003203ca1c6c8cf0d0d0d1623d81b4868313542d488c2863f0d54099812715f90c6e16f81b486331d1c3c78b0886270e641b3430d835618c42cb430192160d1411042d7897a000a15cc181100a22ba148c0d5102a227c86688e285132e342bf427784ee11842298b6284ef2d3422b8c7c84eb2ffc5dc8483178109be0f288e084db10f44b64073817601ca135c6171741088e2c3822280cb1ff4486806484c71b8418882bd0ace0c4483c9069057e14d212bc2ef05e2350a126c6a708050786058829905de0b620b4c03502d1075636d82bf0e2106ee33e85748347008481b418f8f0a1ef20c3c25104a60d2a0c1c80d0c06308a022c0451b4d05ae0c2817f15e9045e0eb83b681cf060c5b540e39a0e08a45ec4045808a3de206fc17f1d5a109c74e40a796fa08e2044c31f010b31840da40638dc206ea02bc8d30c022852026cdb705423ef2022c2a71e2d01060de8111044500f62f18bfa8077127c08b400b85ae002a01bc5dd0c2a18345438983009a14d2005c3cf1a1900260058d3f006e012c00483cf008900de004800b1a7e00dc0058d3f00120f3c1618319108900de18c8d55001634fc00483cf0c2a183481a85330f3a429c6ac8d2f1a16002c69f8009079e40d46a8850d0082352415485dd0bd21b2460e8881055a42842458d448013002c69f803d07aa00dc6978009007a35340058d3f0cbe177418d82d509ae35441e383d705820b0c6a5844d1ab2342c6aa80a3101217a42868a45199100de004800b1a7e177403182d4801300f46a6800b1a7e177468e803b001200dc1e383d71a5e352c6ac81f91012354402486e6801300242ee8062807701046a48d4d1a3a0bdc01e800b1a7e00ec13681b48077342c0058d3f007a01046a48d4d1a3a0bdc004803b04ee04b425680571aaa0e6c5de8d571a8a0a4414e90b680af353468e800b1a7e00f41ea8d2f03f20f5c6ac80411a920aa43ca8b2a807701046a4800b1a7e17d4154829d1aaa351436d86f707fa30cc13e4009808235246a68d1d05ee00f40058d3f0012005413a804b04e217d41ff8d0b05520a742578d551a8a353c1fb83e6801317742f18009033e353468e8d2f03f200f40058d3f0bba0f1c1eb8d4b1ab220246a886e700760b04024c73920d1))) (q (q (ReplayFast.packedGroup 6 0x6cc11290048a4701c4071825f0c7a2ce4261869b20c513b633d8a6484bf13b427485230f6a01c40718a11141e2c1c5ed8cd5193205fc12f88f3094e32ea291c7b509da13a403880e3160e2f6c66a8457090a12ec82c88770ec611f429481b489db12b403880e309de21fc20844e98f6a283c508807101c6138625588f2893f121c54140ab81562892231c4472256112a01dc1ef093e2ff401d4209890612dc10488770c8e13a2230d0ad0a310f9627185fc85bb016429842b38b160082144c65b0f4109b60f281e71781087626a8e3884233fbc7a2829b1eed082622b82108307148c26d411b8daa0aca038d099023601c43208c210b260874136827705120b740f28bed1026227440686c7041212b45ff8a6b0306288c3b68cb50962158c65942dd841201c408d8d1314760d9484c826d1782079c144821d04ee09d42764289843a0a2484c8c748513046c10e826d0412298c0388d13175e31f40f382770c82401c0d785f1192223248148c9308c6322a136c26d08c20824038811b11da12b427781650b260a240f286c717da29ac4069059114612843d4873d0e922b6465a4289823613bc33b826d08c20614104807111da19bc4ba8a3b06ca0f945e980d503f62034409838320b2227443c82dd096e0a2424087a70f521cdc3c6851887cb01c408d88ed041228ec1b2897712ea09b423081850e722e7c06981fb070621e425b84810e6a40da136c071023623b410e8baf03ca082453189bf138219bc2778c75200e206c1c1857f18621cdc831420980e2303408dc7b50236087464c8bdb0d8e426465d411b8f6a42041368461030a01c42708a930236335410481e706ca13b208dc4ad1526046c1f285a71a0913865aa8070896319f439c847f0f410f961658ac101fe31a40698c25044d09b610e87b519310876038840100e208743208527045208cc1f284b104da328c5dc8a6b03ce13846598a1b11c632d4409889d0ac703543a48c4d075632c2270cc210b26232439c8cb50fd606d2136c21d00e2149c114823307ca09b4258c67707c6114422b838f0d72277c5e08a710e721e043be84af199a0e243a08cce84db0874038852704520f9413a867707c619bc258826d0ac640542f8881b199a280c1c184db09c1158e33b83e30cde25d45e08bd303ce03544718813113a138416ec9a1075614ec5e7893f17a909b639c81b504da079480a82dd0afd09b61b2826d178112c610e80710a4e08a41f282750cee0f8c11986410cde248451d8a7103ca40540d7881b103a207c1c188690d2e08042588a8b09c306d423e86b90f021df428c84ae89631a0c4908c210b26176439a902911922a14546862709e61fd43c487a50e7a14644c8857d215a193c52543e5843a30043c083e513a6275483143e5843a01c4293822907ca12c41c784e1202a06bc40e883520e228dc3c488a887cb08740388527046608a42b1836507ca13864bb897509c1158e490892309c1118e31385690f12192a1f2d015090e158a1e7c777104a2ec210ec7b5043a01c465d8bdb202a416443b83cf19aa115c65d8bdb090e102c8108c28879f284450783e5079e0c6618c901287cb1ed410e83e504ea06d42318cbb17b64054301d05910ee14a61ae84b6884b19f439a87a10e5e264444943e5836a1ed410e8cbb17b6079480a881b070629bc6808a11141e1b421e7c77d10810a2661f9015173d0876038866f0f6a046c01084ab141e40dc39b8b5515260d940da8463043a3354104826d83ce0a2210ec4750969082665d848319a9024e535848314e101c684c84ad08220824573821d15da024c55a80710cee12b40538aa9202a416443b8457090612dc49e89410eb20d743a98ad308fa1b62049c20915ce08745768483127a250403884ad095619dc48b90df0f5240dc11686110c2e1d0c3a4899118421ae418e847d04da1b8439a8ad3166e1744049837c843b0824038893d12821382104c07104120f945298275079e103410e43e580e2327c4ea89d309c10f3e228845719462a5c5f54209841201c425587a720861ea4308878d0f1e08b43a48c210042164c1e789d3194629ac65a81e708ae406c50c8cb2879f01c40c0862b035a2fac52b85290eda200c4ef86b90706114423e901b07ca0f3a104c071094607bc5fe820909c108762948bc080e30874301807109021094372407180e2087436b8603188a1b963da8bda843b420437284ad04391b962c186d7196e180a36bc7b519751a9e73e8f010bd23c2234dc7b5141d0f3e33783ce8ca312ac0d146038f6a2c1a2d2c4a303de113a1e7c1fb079e060457645838f6a33521c4c59b0b49060e0f28bed03060e2228cc74900421a6a276cb8d17d913962e5902688d306ac0f281810cde1b940ff4211971a125a071c6530422015e02b809108d21a14071852688d333c484c8cb9090e07943208a0d14160d9c1198a7906ca139466984e108d2325a272d01520b221dc2438457096d02463298211012233c2108c7b10421138625087a9132230021e7c1e708ae0802108c0570ca619443208527045208cc53c8bc903ca30844f889ef213232ac0d783cf1986439c276881b07061394108846f11c62e545228ce90e9212be39888928423171c4648cdb042233a2165c4a305950f3e25081e50f521cf43a48ce9172a040c625846f103e40a434b858319b5) (ReplayFast.packedGroup 6 0x3c1c3a88f0286a70d4c16b8369036a0dbc255860b0f591ede39d87250b391eb611f869a8c17131c1b487a50f1a1e3c25fc373203603e216bc2d70c160d2c25f8f070ea63bc23c2cd431ab60b9c00442d785ae182a37fcf471c9e0bbc7cd467f8ada19fa34dcc6f1bf9182e274869b12fe0a5e14b8f670c163ef236cc6ff0db23d9a257c737095d1bb60fa83bc85470a8c7968db7054e3ef236bc6d70dda36da258c7ad1b210a7e14f8784824f049c25847b399ce034464446ed8dda3eea3d6cdfd0242398214fc29f1c9a0484738429f825e04a46f3429d85ca03ca026c04d053e0a746e646ff8db21bfc796403580be00d2073c0e715ad1d6e19787a88d371a6c0aac97f09d201140aa875a8d371eb4274897f0d351eb63d684e989d200ec60c87af18351eb64bf80448d371a6c3ad47859b9635dc0928d828eef1ddc7f6850f1b911dde284850b1b991d0e3a18777024a39cc14d8e628eef383414d8e4e8eb73b4c770829b1e0901163ad80448eeb186c2a3475b8eb60a6c1508d9a8eb73d1c6e682991ef11d367f68dc905423dd23a1ce1d024a3992399c33d206d1c4611e8ef08e1b0b0c4bf47098f622d5a0edc1db0f991bfe14c8db6896312c471a46ed825239a2374cb6d0bf31ebc5b744e996562c8c3d98b28854b177431e85f9017613a20efc1df08210a5e1528297053e3d1a152cf17054a3de2372cf05053e3b8236bc6d71b9604ac6c14035806a021a093c1271aee048c6c14127824e04b46f342a985520a747bc46e39ad635942f48d3085470a8c6cd82a91e8d0a8e15282a31b991b6656282a3052e369a36bc133024e39c2365c05d02520412363c34303451a6e0ee82428d2f1b9c3b190348cff054c18a80f8857b1b8418882bc848f076c41282468cb71b7c874464f943e2a5403f8b248c97339467784d519b9191e172837c8bfb16cc53d45f7942e2bbc0408aba8be31464198855c8b3728a40818b6887bf0f7c5e24583807628e406a8bc48aff0bd4769452385ca148a2bec03b01a6037453a45379e9239441778f9c8a473184425907482171774085451f943633b228ac5151482020c539451580fe01f460844a981aa304a1e5c1bd09521e441e5447788ee0a2481544e982e2198a262c40b06f912c66db81211cd112b656081b48933133c2688021125a044c2c887a304410efe00b83be891b147c38744578cde19c42374431954e06d21edc22d05050efe2a2811887274204208438f8f0610420c5c59b12cd010e021818a86c31b2c45643358b36221a148c22506c10a361888c6c84db19bc3ee425f8ca62daa104c053109d062e367818a83c3013c1c941998c6e12620c7c5a1103105ae081899e821702ec29b40938cfe0f6c2fb407183e242fc085828d06a100ee3d8807101c6024c1b281990126097c863816b0452214401d826d04ee063c84c827520aa164c33986390522127c5e9418f807605ac42884ad09621db412f8639119240a401d81990126431c0b5822910a209b413b818f213209d482a859306ca12dc43b887910f6416442f8867114621644109015091a2f3c2748bd5175e0efc118842d08620824323864f02f2307c2be842f03c21d2c2698514831f196c5e0416b8126047c12f90c7095a08e40b5818f0f06431c33986390bba1ae4261847d06131cec472908d042a1ea20b5c25f0be2063a049c1990076097c82a8593218e42640b58233045221445388093147609dc19a8a63035e40543a9881b103a207c43488350d2e215c807864f0f1218143d2857d0e922a320b5c25f218e18e43dd838f02d608b449084e082d700ec12f84ad02d6160c13b416b84be12b42c1825f20aa12b486382390b8a06645cb8673014e00ec84c82750b26115c0b58671098a4054184881b02f215fc44c842f0a76134c2aa44c5956a2f3c4318bae82d72f4c57f8cf902d6324222bcaed199a31f463c8bc0871f097c31c87bb218e415425685cb124213120ccc03b04be431c31c9099095a2754651845703ce130c1c78a6b06ca17f465988e3101a41643258229177206643a485230f49192e4ea89d3098a431a2fed099071e29ac12f86390076328c0f38457218e12b44648cb50bfa08a413a89a7177117f64ea89d3098b138411c438f80764264651845704be431c82a8673095a08b42e58ad104ea160c5dc8cb315ce31e463a42df895640da0ccccb31772286c65a418fa132418201dd09904be00ec228838f218e19cc31c84ad094241c42fe84c505be1ea4544878d023e08e423185190332063a148c67101aa0a4425b403b8c96097c31c9099094241c43d4861f0e921d0c01084c311e6098413389d317fa00ec1b281e3093e25d232dc4871885192e12f85fda18e12843d48749004217f41198921144117f625087a90e9200843a1907120aa18e443f84c311e6099c4908abd0b96173437145f1a0aa1e0c2b387fc852321e443e8383052231040fd45838f061ff4551819b0cee029c275457f960205fc64945238c36401c5a089d314d603fc08188c50a8e32d219aca3b0a460cd22b1c4770369148e5358487147513a65ea84f3179d131e26784d1098d097e291858309d21b94242807101c6097c42887b51932115c0f3869b167223cc25386d7150606bc80a875d0ea6206c40e881f10d220d434b8857201e193c3c486050afa1e943a48d048a53)) (q (ReplayFast.packedGroup 6 0x12fa05ac0b50a4a000205ac2b7000102b605a803500020cb40a9814f06d100d601a80b505aa01a60008653035203244dc899b0f4a13a44bf8611054601a405640c98ca600041a1808f0f4e1b54274879107d20a8a05ac0c9000202d419487a8816b000406480350a4a02d2064c001065a000419c80890dc2023a01ac001056200d2063ce6705de398a059c2851aed010e6cd8d8d075e370a01cc03906c100d602180350001023e12887490d8d010e00082510e920ce41a181a306a61e9c36f87370daa1cd4308861b036a1bf415a85330b9e1d5c1fe4035856e02d2000c0010ca600d416a897f09d20a5c0228315176900d60008653008600d404780b306fa13a43a4897f06661ce42e9809f0e860842059c0430ca6000401a8155011f1c8c18882db11210136154895c806b00043298043011e25fc2748297009a1b84025827d0e7200d404f813f0245023e000865312fe13a402682f50002194c4bf84e9052e1b84026804b04fa0c1413f824f0166010c391826702c223143d384ab0be2264485687a1047a0e5c063808e81670004329804312fe13a414b804d0dc2012c0a1815704fa1ce41828749069212ac2e7809d0dca1c4201ac749068e0cfc1a980888003010c00083330086000401a80b304ce0c54064874706621e9c3c684be81930dc400040b382a615b409f40358002194c021874906e20ccc198809f0f4e184430d82c9053e174c2ea8567058e14ca000c04301ca076c07480350192010c2b880e500020d1c3d389970c22186c0e64001819219f401a8739036a010c391814d0e6a02cc3c280bb08ce0d2425084ab06f6032433e80350e7206d402187230ca6053439a80b30f0a02ec072811f132e0b34281800102c502ce3a4802104a61cca000c571052a411c1fe87850692119c25084ab02e207d411e8bb702ce070c3ae8f671cd23e146db8fb900c202cc1cd800081930324074c0e506950326021874901921c8c3298035029a03943a782e5061603a41a384950f4d03a614a8349095603a404f86d701420904781815d1de103a64178a7f1eee3fac7a28e71048e3e62064c0e50696010c3a487230ca600d407286d50e9e03b4074830b0e52265c16680c9068e04443d381a30c22186c1308a890dda0fe2064c74901920d240b184a109561e8c253823d0816074c0ba85dd0cf64114152417582ea06c601d87b10f6a2e2a0bac17509822db46438cef195a0f0466241758f5e2c6c67386f519e1053612786e10a0a077c33e87a10efa1c62072c03500861c8c2b681df01ca1bc43a28375059d039601a856d0086039409fc7490ba5039601a856d00861c8c0ef814d059e1d3c18580e905ca018c09f82950ca61d241a48729094212ac3d184a702ea00b436081f5077a06c43d086630f0e351c6a18d2d00120e9c07241b1805a095401186570f3612340e0840b03a20edc4df87b1135d05d62b687490b9e140c010874f01da08240a8872303be24e424681750f3626440d8841082eb0b9414a834d02ea0f243538f010fc63b4a0efcaeb0a09076e378834a806b194c0218749006a027c0ed85d306de048c1a3835283b71d2439a81db06a6068c129808883b71ce43a48021068e0cf409380890096093c2129096813f027c3d78b1e813f29ec3d88a92806b010c3a48653006a027c1a9808904a6068c36a834a813f12ac1a381610812057a01ac0430e9200d40448253067a068c39a886b00c500d6021874900421d1c3298723049e1b841a98519118a0d1c19e84a70bc200d447284250b92425c1da80150a02077a01ac11f052a0b9439c85cf0a06027c16182b30eb23de47cd8e4f1b9a39cc0ed8034898333cc01d8b8a8737132c3e7437b873607d21b7c089067e048a1a9c24f0dc2068a0bac17507390d467f78dcb0a1a3faa1a5c34b0eba1d5c7de434d8ed6404a1a5cfbb0eb23fba142cdaf05de366a10ccf9b05de3d1a091c21902460a1213fc297009a012c13f42f582821b9477842d785d63932159c04d1ece38d47de81691b6d0aa601d89f484cf133c26882b2843308646f3404380861ea419d82670086131c39382530f4a231436a80b4850b39a40928fba84cf010c19187a8843338d40958e4c82bb04ac730413b803e1e4a091c131024639c207bc83106a101566a18d5b05ea348a026c04d00aa3d9a046c7a50f1e1e34370824f0e621c62021c043011a02d605a8fbf0e963ef205ac7530eb23fca02ac04d00a90236386808c80ab0aa46d340438eb6023405a82bd0622010c1bd82d520d225fc3d487a50732130430d82db0a66057439785470b9d010e26382bd06221b84127899b20c61e941b886110c360b6c3c6827d20d21ee4274897f0e5e151c00c80550a660e9c3a683a50b9e0a3420a81c306de3fc475c80431fa902d604682bb011a0c44329837c811b02341a9834a812f00b40fa408d812e0d4c04482d7069a04fc09e813b13721e9416780631336184430f861b0de614bc26b857100a603dc3b187a10822430c046409793720d4c044834d016a1ea43d2861b012e1cbc39a846715b60a1410c811c812f0d4c044834d05ae099c04b82ce84cf1b543d2835301120d3405a80f90e62099c07a4495932e186c3088828869712541a5435385ae0dc43ad835286df1d5c3a88ff284af002412b8d22853f0b1c14f40fd8b3a1edc32c80fc86d3) (ReplayFast.packedGroup 6 0x1e343d4826b1276078c0f583a50f622d8c5c28b89090617643368e271c8610ac45e40658c721e0c032425181ca11e45c087b116cd080e33880dd04050816102864f01022a7a123c03b1906286c5d2423180762bbc57484db043f43841d542118a7613cc2ca88b9112e1552081c10314461fa406b8ae0841318d42d48512840b070c03e864e83bf079c0ef40e78bca00ec0c080e683f713540efc18104da40e410241d189e621ca0e2c0d50755060e5d28ba302cd03a62378c8104de2f12032c4c300c90396072803b03a219d407488f715a229f4072803b03a203a432088c911ee33b40728183007619d407486410d1a164c47b845103b6087a0c1c0e50076074433a80e917c223dc5e640e583a203a447b8b6f03a203a433a8ad114660744074864111922e140e281df03a211441b28b63090a039443b9099030507160e8867501d22b4451981d101d219044648b8509de077c0e8867501d21904346859308a207141b288770307060c5ab41df83a203a433a8be1163107460748641119219d447b8ad108a2074401d81fb03ca08441048a5f11c229e426181df123600848314209842207440fd867501d219043468593119223dc22881df00760794010873907fe076c64189eb11c20824071421183a207ec01d867501d219043468593119223dc568902908a211f423a885107fe038c2ec86290422053453b816109e6085c117d09914cd085e34181af0f1633d4873421190a2038c33781e500760d7c06981db01fa330466c880d02ea416404090e7182a101465441fb83a200ec07486411192008433a8be111ee2b4422881fb174a077c01d897114721ce41ff80d317462f24104c4c320c507ee07486410cea40a45f088f702aa074401d8ad114721a342c9847d08ea21441ff8bbb02ce0d7c33781750102102c5c741db820607940698645044d074633a80e90c821a342c988c917c223dc56890290f6228a45878b6516d2166c0e88b510f2213bc2b481e916b1074627986330d0606bc3c5864d20fd0716511902517cd03a607490bb046e07140e88aa500762be20e8c1c501d242ec11682370b96415422881db03a200ec0718aaf04de2b5a0edc1c501d21394311860f217608b411b85cb20aa40a423a81d10076038c5578aef15d21764341909915c642a40d790e70f16422c57941d181d242ec11b81c50f622a720e2c0e909ca188c85d822d046e172c82a845103a207140ed81fb007619bc0c08b3f179907ee2728611217608b411b8b4d16de2c64203907116c5076e2728611217608b411b845108fa11d40da81db007619bc0c08bcd12120c1a0edd0bb045a08dc5b78b63163212ec242860283a3074407490bb046e076c0efc73908fd076e2fa80e883a303a42728611217608b411b85cb20aa114423a81d10076038c33781810f4e12042068bbb03ce07fc408882711fe42645d941d181d211d485d823709ca188c308822d0b96415481487b1011e2d645878b650bb206ac3d384810882208c0e8811516d1074634184f311761e2c0e6d09916a107160718b888383129c81b4183890e12da09bc1e50206312c82d822681d3104c33a80e90b7a232434988cd0c1e184482482170f4d03a68148137007603a40b282390b260d9c3088183142e2bbc5798aaf09e607944a34183826e00ec0748239218e023c8148181030604dc01d80e90472431c047902908a2410c240840d14722f1c5e1909903b503a609b80e9007624d401081438e6a0b7a074c1370076008481480e91236053453e81cd00764204533878b035a29dc27986810c6a126a074c1370076074484080e90286023a074c03b195e11440744143807640a466f807f0b6e11440a18c89038a2f8a0a1c1430c9200ec23a847d0382331a0e8c1370076008484081d103be023c0fd89eb09c107ee2db803b0bbe22543e59091138e13820efc03b08a2076c0748ca883b717642db803b08a21a0427985df111a223c0cc8383207a1c6c68881e718d611d464d41d1a10204dc01d8021205211444f18ca501d20736270808e81d306b401d80e9038b034c10f41c187fe0d7c0ba41438076114423e8aa307fe05e406981c50dd603f209bd029026e2da45b28a9d14522dbc0a185a10bbe01fc44a87cb2102176c5a841378382073481481a902ca164c11c87b116f22e1458c807f06ca197409b41cd838206a422881cd03a21ec45b1836521022d5c0e9c1ad090611c20e8c47507250736814818e83831ec455241a98f6228ca0c7c7b116f1060e53e8cdf19da08bc5e6414396ca2a745148b6f16d2050c587417581a6060a0b8c9e70076256a0b3cbc900762c520b1c03b16190586536803b144d057651c803b143905565e1803b16210536539803b145503f610081fb0cde03f20a1c701031d04fe28884f315e5048e5eb8efd07763b42088c6a90b01040619f857681fb30b407140ed835a03a60c08493115d03962d38a22816b06b42418381201e08c421686010c0a145c0e589bb1722040416c40ad825604c46b84097825e3792047c0e304bd01a62818714806b00a404b400180d200d41958000811b1ddc1a8406980020ee405a80e5011a0b5432984e900d20a8a046c0ad0ca6027c09380e500d3000403486e10786023c04640e580020ad4056800104a2194c04f86d7024e15b42e98749098e12bc07e40c9a026)))) (q (q (q (ReplayFast.packedGroup 6 0x66e2ec818104da22e428381c682f7168c2d7817a8333257c01d89f8831f0d7c03f85b702e9060e5e5803b162d05ee5e2883f178d05863a4894482bb18941bc413f83ca069a081c25504a616944eb40f981f2136207ec1c11346008207cc1e710e103b63168aee81d30f4484340e58df6218205ac0d30b721efa055c19b0c760f92032c1150345003e2098677001e01940728451015619046898ad1184202d4074845101ca003c33b80ab15a203e40768103213203f401d893f027e057450d8a67204605820aeccc1204632a209fc677127e0084228800f01f202ac0818ad103ca19c407280651a26190461080b50986164c01d85630afa2934409889d0ab614ec4f5906281f302ac320800f0cee2b4403280e508a2344c61080b5007604fc07c8bc6827f003c03280ab1a261144072867715a2190461080b50b06040c2c9879d0aad040e22880e5001e01940558d130cee2b443208c21016a426407e84c3007627a40b88ce7194e2f148119063197d03f60558641001e19dc568806501ca11446898c21016a00ec6408a5f048e03e62e080e98f3a1a2205ac03b01c602d40f280ed11c203a452f88e3048e204c2e0889d038a31fa05ac03b179a160c0c140ab81560196007803b01ca114405a867708ea11f40da8ce7198e03e40f38ad116fa2be40328cdf03f6038a07cc475016a003c01d80e508a2339c53e80ed198e16cc5e681e7130e14ec28e8cec81db079401d8ce714fa063c471880d20b2072c4d18cc721ce32ba05ac00f01da003c05a81e500760394228866f01f2190433b847508fa308456881b50b2615f407e880d1026416444e81030756156c29d813f127e32f48738ab8827f42640bd4103997e439c08140f98c52179400780b5040e00ec072845102ba19dc23e80a7036a2aa40cc80dd08d22bbc2d584d50e020eac07c889b0b8a208409f4199807611a4578415d801e19bc05a82070076039422882390cee11d423e90431b0a06d4240857d081a2bc41188a16816b003c05a80ed991a038a05ac0b5181a0394007803b016a1b245e285e508a22abc33b847508fa029c5dd81b507be077a05ac00f0cde00ec07280ed178a057433b847508fa2eec0da84db102622740e289a102aa14ec05a40ed9a26003c01d80e508a211f484081b50afa066450b80ed14cd066628e847d036a066400780e508a2420433b866f0076437c25586110c3e185c3d48c210446164c0f18a4d102622740e689cf15e507365268811104e00ec0c088ff195214ec1014199801e00ec072845115e211f484081b5194e15f407640e9807603a20c7c03b0a3e29f20bdccc121ce32a2081d099194d02d649f8bc6801f194c00740aba1321042007c0ab001e426433b8ad1082102ae0558345020628cc072800f020602ac2b18451016a063c5b78b1902f62d8a0c7c10321322d5a05aca33031e2e045b78b4d1a2619dc5b18aa50b660d9424184b703a621dc43d8b7910be219c4518827127e02d45c2418fa1022d5a081c0ab068a003c08180e50f622d9c5a28b59031e2c3c81181cc831f2d148408b511a262a740d6895512b224bc270825e82f70d9461e41038ac602ae209817b14660b9400780e508fe19dc23d81650b2605ec055818f09de072c5c28b6f16ae121c081418f8cee11ec58c417b882605ec3d88a2882f70b9400780e508fe19dc23d81650b2602ac06b87b1161e0d7c25081cb0f522da439e89b0815703945c080e5001e2d1c3d88b67116212445898b53091e408c5ad400f84a2039400790c70cee11e41898d850d261cf42c980ab0b8a05ec0cc818f17121ec4047419996d21ec45c2418f89aa06620bdc18f16c902ae3a485d0801f0944072867708f2003c1198b7d00ca2aa40558a9d16de097c5b286370cda16ac38084d501f217144e18b6881f31c042d589cc815719dc0078b7d01ca05ec23a823300ca11f412880f90b8a02ac39e87a50f121ec43418b89154a2e145bc85d90cda18ac0d584d5042102ae3d88aa516c62e145bc80ab097503e633b8b7d040e3084306860f0c221e943d383470662163c07c83c5017607d439487e681f3057c03b87b117122a945c28b7903561354104400f88fa06d423a847902f6081c128816504722144200800f0b2628a45ac8b5104be035c1af81e90912439c4cf881b0b3622642e083ab16c9003e23e817b040e11e411c80e502ca214400785c1130613140bd820708f208e423e81b506ba039407c885104a21ec45c48a8b043a2de2007c17b040e11e411c847d098a03940bd820708f2059423e82390d16100423a8677001e102c2a4400f8ba2081c11c885103a226e43d2861b0472077400785330e7642ac597908c83a3081c11c88e5001f1b8436f840b03ba14cc007825b0f622caa0e5c4a110b5066633681d082f705ec23c8917033106a60d6878b046905ee0bd8237045a06620bdc47902f6066658787b1163105ee23e81b508f219dc12883a701ca1144114908103522dbc4ab8a29153a2d440d6826104be05ec5b4893f0a362d920bdc66d0bb20d7c2d981ad01ae18dc340853b0ed2268444b889b114222640cc8827109223ac2bd85db1086072c17d82fd0ebe01ec0bd83ce835311f407280f904c207ac0d442618cee177431c84c3061107ae23e8251210211d4384851d0b6606d406b90810cee039486f84ab0c2e) (ReplayFast.packedGroup 6 0x5f6672803b16fd05ee01d8b7a81fb18f426180fc82eb331c01d8b6282b7260401d89428273119422c845f16b104d66fc8dfd05e637d2089cc6f136a1a6a086c1e510ca4372084c1af106e422207cc67b131d03c646287a681a31aac1d040778b4616e4517400d801a082c09c803b020603440f784a300ee177431e87a921aa130c1f684ec80ef038c312817504161a1409c80d117be0b2c07f803b0cd616e433c88d70fe2089c1ff87af0e7201dc3d940d1801a082c01d81d2801b082c01d81d1001a082c08480d103ce00ec0b0845b01e2072c4718383119e2b5431789fd09c103c61058134801b1a14105810901a2420409c863d022606cc01d8161013e116c11285e709320034294800103220764207803106ee04340ad80f101f1042606888510271034608481750d0a082c089803b01c605840688739039505d63d78175041600ec53e417596aa04e209ac6850e72044e20c80d9148a0002084c7af04161a140208001148a042403bc11f041604e43358685007633c439c8ce701aa044c3128ad50c86235c20587f109d225fc1b1813500ee252426986688227339c678868502ba2e1c33c88cf11320eac66f410984161a140208001148a04e40ba8685013e06cc11290870226065401084ab021105d639c80410d0a0004105803b19e2339c66f85af047605a61a088cf03f222641d541138226086a0b3c34f0f4105863d78c8882871194259413984160e4c105813902861a1401d81a3013e1ce407481cb11ea038a0a1c143041600ec84080e901c6059c64e803b0416050c09c80410e7203a4071818103960d040b081d10b0e1cdc3e0865082cf1ebc65741618f5e337a0a1c20b0076068a09cc041096a00ec10583ff00821a14000845d03a504d62d8885c820314b4080869e822b0abc5df41078c4e26ca07cc04103c103b6329816681d301043b140e58082127206cc04108fd03362b8865a809f010402740b5801e1ae2038c18700e1002e00587b881270a840b4407d84c61b9a03dcc5d073d01964b48c6080830104007806508f201760d88b6c808311e401d8065001e01044288cef0cde11d4662847d07fe01ec53d84db10261fbc44e805d19ca16cc4d082270a7214ec07f816119d5017623c847d00760ffc032800f00f629ec02e804d033211442dd8ceb0b4e076c0a18bca80f7010402e800f08f2019423a803b198a11f41ff80e9179601ec6728585101a41648738401195901ee0328479001e00ec020805d01d22f2c04e864310a233bc67986290cde176423a8cc503ce11f41ff89f313ee11442e4811519d6100465690e7042e206c27884fb09f20e0c81e852f040207fc26980d9019a05f42f587c30ee21dbc05a86a480bb019401d8479001e01044288cef0cde11d4662847d07fe337403e8ce500f6017203ec0dd043e161203dc06508f2003c01d804116aa2f2c6798cdd10a233bc31485d908ea331408a8ceb09e6085c03e405d94f60d7c5c381750102102c60c4041801e019423c803b15ee01045e5805d00f601f684c8cac80f711e423a8065001e00ec662847d07fe114424490e7081a206c677838301261614672405d801e11e4020806500762f2c23a8cc508fa0ffc02e8ce50b0a203482c909921ce32b202ec00f00ca11e401d8af719ba18d40208bcb035611d4662854d0cfa03b453d811519d613cc2cf9099195a1224873881d117e2084413883519e61c043c585f310c2144446f83ea8083003c23c806500762bdc23a8cc508fa0ffc22883a7040e01ec0208ce50ce203742c288130fde211c44e805d14f606fc4c9404180ca00ec23c800f19e612ac57b8475198a079c026819908a2024c677866f0302039465681bd07960104121830080f7019401d8479001e33cc57b8475198a079c026819908a2337409c8ce50cfa03b453d811519d61a048408cad035a1e2c07c84e119dd017606e867106be16cc4d0813510ba0bf42ac853b0a7e0174083807b00fa1b4c1458268827311e423e803b07fe11d4032800f198a1614409889d01ba2bdc0f3845103f616ac67785590f06134c1e883a281f318d438d880d1022209c1f9819a81db00ec23c800f00ca337431a8475198a11f41ff845101a60d7c03f818f170e19bc09c852b19de1fb40bc8783104217fc269904b19e501963da806508f217e205ac73f0f321504169872080cb03b40f3806508f211f41ff800f08a203e442880b481f31ebc032847908fa0ffc007809f03722be2032c06501db11e423a81d280cb079c03280ed10a211e423e83ff08a2038c0e585af159d03b623c81c101da1cd433e847507c60744032885109b2079c3d7811501fa40dc0e28caf09023162076c7af1799019623c8065039607340d140658382003c23c823d0cd6074439a81a3022a019424080f9101a0e0c82c88cf21ba1a1c0bd80ec81f311e40f381c10cd611440ff80f902f21e0c04983a3155221342b3830d1e223c3c3ca8bcc81db213434380ed0cf1070623a847903a6079c0e0885108f211f41ff800f08a2077c05ac0e3016a027a0efcb55038311e423a81c103a71ebc66341c1838211e423e83ff001e074c04f81b98b7206e20e9c47903a207340e58735095601920e8c7af13f50736335847908fa0ffc2c283830b5e0e320e5c7af19cd071e10a87a6838b1ebc2d18cec838311e40d1c7af15f1)) (q (ReplayFast.packedGroup 6 0x14bc0368505007a1b6c10e805b04bd0a061608280829b00240a68d2305d2347a0a6c2f105d6356a03ec5dd0c2a183468c8d3905e20bdc0048d370dc201f417f83251a1234a4090814d057e191a0a6cd091a7618543068d3d0a6614340a6433185da346a18ac31500a90c7e21382eb05ee3e5a18cc42705d238a217ace2d05ea393a18acd1f05e6346a188cfbb05f23cc2187ce031bea0ec46fd42d79f320b5c7dd407b8a6e01ec17882ed1c2d0c361fe87570df90c161828f048617143c2858e5880ef0c2c03b85a717050c2e03b8a30860f3bb478182ed1dad00c630c86150bc600c2063c0c7060d0c166328eef1c020bb416a8ed880571bfc01582f106090c2636e899c860f378c6f082ed1bcd0c161768e1486031b7405a42fd8e0e36fa17dc6770fce308217ac2e91c79084616f8b448413194c642402b805638b2068c2090422006406842e78ada3142172c31b08c50b8e47388b307550b7e01d87b116990b4e32984fe815b0104056407186e201c20e2c041038908160718b5e824b047c092803b040902b605680c4853f0b4c6dd407599be00ec5bc403180ea00c2092c5150bed02b61c88596812f025c0038125015a360204bc29f012d0b6e20b839108290b661798f5485a70bcc6ce42cd85e63d4a09ac2cd026a0bdc2bf42cd826a3bc417c8ece85972dbc0068cf283b3358433140ad863e02b2080c4a3020104e609c82a108ba11545a2407383b201ca163ccad001a2d42136ca7b001a28a20ecc67b04d904ae207841103b20b3a092c12b024a35d214fc129053d025e57e8133012d048e11f8122832306441638ea107623aaa163c3af088907ae2b385d68247048c34c8e8282ef15ac480403d8aea0104011803d0f3a07fc23081c0807b42640208563007a008c1ce802702ee1e7c0e0874903d50b161628f591e760ecc74742c5858a3f841d78eca858b0ec41dd8eae856f16bc2fe42b58b563372159c19b16110abe2d785a302f60aba154c2a919d6169c53d42a98b72168c53b41db81be00ec0ed42a5855e0a942cc82a8855f16bc2d18ce08553003c1518cea854b003c67282a38f6a00ec00787b1171500be020800f0546104c01742a380821ed4209816085432d0c01d8c76853f0c7c57e81211c750a5e662803b16c1085e10b8ac716d9076e0ed8b830b3e2dda0edc5b50b462dca07cc2e501f106d617281da80cb0b94032401d803a06d2145d12f0369073e17281ce850b0b941b9428185ca0f0a13fc2e50e9d09f61728696839b07340da427b88ee06d20e0c1c1036909e623981b484df0b94559426d85ca114a126c2e5049909ae1728bf680e70b94039426785ca1952061c2e50185002e172800a84c70b941ac426185ca25a212fc2e5108909561728aca83e70b940f9425185ca40d2123c2e517e508f617287c684770b9484b423785ca1fe211ac2e50d7908c617282c484530b943cb422785ca1ee2112c2e520d1031617280c484470b941e642218e6206d210fc31103690876172828084370c3c0da421785ca405a108c2e504f5082e172827c84130b9413c420386da06d207dc2e501f5080617282e283ff1cdc0da40d985ca03620cac195036907ee36f877f0ff907be3b688f083d7198c846854a83c300240f082e905ce350a0f0cd5b05da35020efc2e5214d074e0e982f705d235ca0e9c1d31ae9076e38b90290a91074e1788dac81f340a439d401d803a03e2078c01d01e1032600e80c883a3007436841cd803a0c620e5c01d05bd01c600e8070838b007421241c1803a12ba0dec01d206d06e600e89ca836f007483141b3803a26420d2c01d11e5004600e8010833f007485f419d803a1d020c9c01d0325066e00e88c48333007480d4195803a404a08bc01d0d8900c600e803081eb1db45f240f38e96373206fc84d19ba167c67540cb95be2e1c53d407f9d0a0bac6f5407b9e4e0be471740438a1a024a016c07b1c123cd2011c653005a0744011402d8f6a008e011803b0f622582011c6530d82093c357825513ea26bc0078043005a008c0798971022e01fc4eb80cb138e03f43c340cba04627ea03fc00f09422a22016c653001e26bc127802d003609540ce80cb004608e2021c65313ea010c32989f5001e26bc129825501ea01fc06f8481088e275a07ac23301e5037e32989af12aa116c129802d0036095449a819d01be01fe3298935135e25541f389fa808725c4011c653135e00b400d80f3045206744aa800f049e006c12a8023045a08a448d893502fe03d481489e3014a01fc0218d890752362a07ac24f003600a412a817101ea03546f58def075237c2079d0c7001e093c016801b04aa069407983b6810b094c127855d010903ce36086af0f0d00be643803b169500ae17c8f24803b2ce4266801d0c72431c21781d70f75008633b893e803b00bc010801d0d761afc361802b0d6a1ab438c8677033606640ca85bd0e7203cc0d98692833719dc4074199940a1ec44f4402f8d5a1ad436186bf0d761c640108677127e1c3c32981b7007627f44f287010b5600bc07180b5116a1db452c8198805f133400e802f033e066c071818109aa3b120dbc9630f6225620d9c151027a099a0cdc9370076249a0ccc913007624720cac021099a134461541919e563cd41d98e86831f15b481341878486088207ec885036e03f435786c107f5) (ReplayFast.packedGroup 6 0x68c34f816a834705fc0d1823e83571d2456e832f0f55068e2ba9099001e053c0ac8259081e0b243ab802a82ff008c05a872f04d905ce007811281a7034c189416b827200020b0cc0700762c820a1c5a702d505064fd803b12c104de366829b084504d609a8ec90eba3aa209ac7530ea23a92095c00f0db1048e15d86470435045e2bc86ca8203142c2a8822b175103c615d820a81db018418b407f878e01fa072c03b16e1036600790550001034e85d83090169032e2d3813680db01b4628828503a101b600784b5019601b401d823f01b20504069840b04c6191c6fc40d9819608fc06c81d081a7003c065823f0076027c0698dfd08ca058464340d9801e093c1298112819702d436e8073801e128454481b680db01b4039820704722a62039c00f00da00ec27780b5096a1db411c8aaf1766431c0d68ddb01d901b60078243013e040403981830b7219ac01d8aaf01a61a1c467838300da032c0c0887f01d9032e335868711a2209c318803b1196078c0728a57176501ce039803b03462bda039c09f01a6090c01d80cb01e203640bc818102fe33bc643867b0f0601ca078c63719e5036652e80cb009a079404f803b11fa074467240cb8356079404f80d30cd618c406581fd048a232c40881292215032e01d817f02c2060404dc03b01d2023a039c54f0bfe253406581eb1bfd01b601d8ba502fe050a02ec00f1356003c12082f305ee384a027c00f047e04d2020c23f005900f60078f04805f1db4679802f0e6a1e043bf8ce7191233c42d7857316dd00be00789fb00020b2c5e6802f0d622dbc01e8cf10f0600742328c88807b0b2c5e6802f009e010401e404f979a2dbc0f287230f2232bc0d7861b19e61ea424081a70b2616bc2d18ce7217a2c6a017c9fb0336010401e802f19e101060d79099195d00f667986250f4e12043b6803d19120e2c5b7403d8f4a27ec0d9402f93f6066c08b87470f4900b600783f6804f0004007c413007a003c02080270f5208a43d34027807a128406c400f807a009c3cf879d0826013c04d8041004600bc06c84ef082201743c6878f033211ec00787a90866048c169831d02b200b2007c41301b20104011805d0f1a1e3c0cc84ef082204ac0078027133a09fc36f900b0e92173a013c41301b2010402e879100461e3c3c681990c2e1e7c3ce847b09421ea4391827f00da10ec1d08919004e1d242a5406d8f52003c0d8841300821e44208812b0c36013c04d802f089e0b140918661054a0b4c2c5814500d9017683880f0809f104c020802301b201740278073086e1cd40de405d8f3a010406c817309de10440eb805d09de04ac04d837111810176017828b061e034c007805c85170364277828a82570104207409b807a1e74209809b01b103c620980d8813703c4002809a81e3026c21a80f0813713bc17284350082103c20882f5013604ac19c87a8813710e421a87a9175a0ce4091809b059d0bd621a89b685cb010401186d5036d0b8630890fc85bb21bc11c42d182ea117422a8b6e824700bc007812281e31b84127872f01e1045e3bd877f022d03162cb80c485830bd420d843c856b0ad416082f705e23b92160cc551de10ad66298df8830b061407142b38b5e0ad2156c5dd0b7d0aa63d78b6c82e701040b9843311de1e9a151cb5116b2408c587428b805e0a8c02d405780ae2e220c8c4a914810346673803b170101de03b803b055101fe1f882ad01a100b6016819108520ec41d9807e84eb1b740de426d8dba06f40cd86a080bb01740d885f880bb003c02e41438076034c0a181fd03ca2e9212fc07b0e9600aa083c3ab07ea041a125c5ef2072309a120c3111c750736250804115120a2c1ca81cc834b169c2db8cd880b7299c1208a79045e28e453e902314da28a448d81a507ce016c31e84c3036d069648d8481034909061178a3914fa299c8118a6d035e28a40f283a70ee618a4470838b08a2119424087a70f1a0b92117c24104da28a4689822e848309b431c8241140e016a120c2412102299a120c26d03860f841c780b4845f29e404f805b016a1db45f5822e843b08041014189863e0c62025c04b05b905062be814082cf090408941419452035c5b340a384a60b84159408388920c8c226407d80fa09d45e68489195d01e603c856d00f219d432990270d261844320814f21be08e203cc07918a2053c85a407d84ea331a03cc15318a101be18a805505ee0be46a0406d82822c2a02dc653142e00ec509400b80160aec16a400b8576002c019c227043d002e15d85dd009241e432f83a700820f541e383d7043e016c004844d006600ec036806f1aca1b8c6918d631a62002c3678653182e03740b68cdb01061372037c03b0bba0bc422e8d251a2e17a43298cc280b71b8410f820b002e197c1308323089100ce370820b0066197c2ee804920f2092c168844d00b635943718d231ac634c400584cb16ea2c9c058816d00f2020c0c4405b8bba0bc46928d171a4e34842f4842116bd01262ee80490082016c12881668093016c2ee86e700de0b0c024406f80b6194c2ee86e70c2a183410e8251044a102c160806f014614d403e85c70485087602d85dd02cf15d4373406f8c2a18342e4898c80b7016c1eb805b00822f4202dc06f00b501b66998d2703f235aa02dc05b0c1a1854299865702cd016e30686150a66))) (q (q (ReplayFast.packedGroup 6 0x7940d780e3034e1bd4240807d01ba09ea04ac65300261ea44cd84810dd2339c1658caf0b5e0d3c5e681af027e038a009c7af0ca6004c154802713ea426404a8217052e116c64381b30381025632989f5004e06dc2508781032e321c232831a8027194c154830d0cf6038c33280270f5e27d4672809d15ee0604009809f019e090c06a81ff0442066c3d38481021a060c84082c7050606b414b81e70571004e32982a9061a19ec07187af013a33940098bcb0ca6079457b81810c5242646568c3907a6120424480dd04f60a5a009c65305520c3433d80e30f5e027457b80130696199404a8ce513ea420416387c111fe33ac401853b1132156c06e80da813b194c3d78289013a060c148865313ea0aa401380cf01b707fc0e540cf8ca6033a04ec34b0026036c04e84fd0e92164204ec653004e1ebc4fa809d038229a410b409d8ca6004c3d78ce5055233ac1c48a7b013a07943418643061a19ec04a89f501c618a42ec9099195a1e2c0d780f510361fcc84484f1090206f436f86d50a6503d63299099195a1e2c675853b03ca27d418686651132156c06e81ff08c206f41bf84810211036e32982a903ca004c18686650f5e025467289f501fe036c675853b01ea1cf467e88a511562264411855b041a037424081ff037903d629d830d0cca1ea40e0848101ba443410740db8ca60aa43d789f50696004c013874921f607042e180cf80da085a04ac65319ca0adc2cc81bf19d5004e00987af0ca602540d886e901c6004c333815d004e339c66f8aad02d219e204ac67b061a004c0d887af005f194c01740138ca606c401389f50dd207b400980e9068a321c23281c10e8a0652009c653002606c43258cef130607b467286e90ce233cc66e8701056627d401381070c0e181427b84f5012a07e40fb80db01ba033c309853d0382194c6798cdd0c6617b445b870113ee27cc4fa874501ea265c0ca8ffd0ec242b43b885fb06fe05ba04ac65319ca0acc3a48ffb1e1a396c0a885d68027194c0d8864b19de260c0f686e919ca0acc66e89f519e61cf43d487a50c361e3c1a8801305c61db40bc818106962bdc0e0899711aa025487c82550fc90d46329873d03621ba467289f501ba0702083c41f03f2041a0f6c65303623394374867119e633743808633056633ac29d84f303da192c86241ed8ca606c466e8ceb09e61a042e786e919e61c043198ce5056627d401385dd01d219ec6438aa908b611946b68297038213bc198873d195a2f2c512878b035e07b21a7c6530cf600bc186405d8eae0172062c00318a1003e00780c4811b003c046425f801e097a15ac00f0569031e00780c6829b003c0a6407b801e01ea160c00f05810116007804480df003c03742d7801e0b5a0c4c00f0311020e00780828057003c01540b3801e02ca182c00f06090d360078ac881e7003c0794085801e0212032c00f00c90076007801c832f003c0cb434b801e161a10cc00f043101560078054824f003c0934349801e12c213ec00f04f90d1e00785228513003c1444345801e0f721a1c00f08050d060078c64867b003c6374331801e1cb211ec00f04790c7e00786a284b3003c12c4089801e022218ec00f1c390c660078f16862f003c6914315801e393a188c00f1ad10c3e0078e52861b003c3d04309801e392a183c00f1cdd0bfe0078dc885f3003c7cb42f5801e3ee2176c00f1e010b960078f7485a7003c6b242c5801e39c2152c00f1b9d0a6e0078e508517003c7834285801e3dea131c00f1c19095e0078f42848b003c6ad4241801e359a115c00f1b1908a60078dc28437003c6864207801e112a0fec00f1fdd07ae0078fbc83c7003c6e841e1801e3eea0ebc00f1eed07460078e4c838f003c6bb41ab801e37f20d1c00f1e8906760078dca8333003c7324187801e3b820bfc00f1b4d05de0078d9082e7003c71a416b801e36da0b3c00f1ce505960078e6281bf003c6f34079801e111a03bc00f1ebd01ce0078dae809b003c6c1402d801e19f40cc877d0f41000e01a80030aea013425e802c809b2bec01a4041801e3fbc7d582ed1ead00d600787350e5e00042ba867d0f421df401a83871552066407c8073028100d60078575006a01dc1864035806a15d4020814100f2003c06f802b0f5e1d5c02685cb04b1037e0a790bb00e501e602081410e6a1cbc2ba898901f201ce3d7804c8083003c39780010cfa1e840dc877d006a1cd42ba819b0f4a0e1c0ce80410ada15c40a5814f00f214c40d880df060d010600780010e5e19f43d081b9070e15d40b9800f0aea00d40ac83d8806b00d40008575050a071201ac00f006a00042ba80890c8e102c0b390df0956187c3d48333030d00d639a80010aea05ac0bf804102ca01cc0e2803502ed05960b5816482ff05ac2b6816482d705ac48a8c2082d7003c81487350aea15b40e58aa9028200ac3d8870113c5044e0078f0280ef003c2b680888083003c004825705e20cc2000c001000612f4000857515f600b2000c00f0aea01dc044856d0e6a42640208113001e0004039813882271a542084041801e044c03b80890ada15d40b280408227003c2ba807703c20224233869f02721cbc0118735033615b433e81c70d26009a03bd09900ee0dc42074077801e05ac0bf80230aea044c39787350ada066c18381ab00ed05ae007817f0aea) (ReplayFast.packedGroup 6 0x46031815f00aa02240a68085011a016412880fd20f61b9c170863b00d6153c008819301820ef207ec08d00aa0224031856f004e04c482a907880ab018c393811d02e602340af86df066e02fc087896b04c2060c07e805483070214235810b00b2067a0bac21b05a614341884173823a1c9c03180270b9a172c03a896b000a1b7c18f8759026505ae33e813196fa009a08ec6d50e4e018c08e815f025b25ac093c5cb004d047605f82610daa02f619f80a280c7016c09380630e4e02fc19f8a690401018e02d812702d604b403181310ad6157c01385bd01120ad40b98663017a084c08e801507ae08ea0b9c0b5004d018e02d812702e60224393833702560084031896a825b0914096831682e708dc013827d016a099c395416b86be05aa0a1c67f021500f60bb803d0a1a0bb2099c16b028607aa098c131026607840978172826704cc09681d0826305ac0ce8131038d05561b1836502e9052e0268199053205920a1c50d05e90236298808d00e903d620581ca8153087c0ed82250152054c0a5814f0a6201d407a81430a163c2a0a1c21f03b602a40a9814f1e1d03d610f81db0152052c0a78d948153087c11282bd1afa03d472f8531015103d610f81db02b23802054c30b00e901b6286807480b7426411c815500b601b407a405b8472016c0a1819500260554107818303d2064487380b5103607141c181b30152061211fc63f00e908e63d88056845f0cfc199808882e32a8401d817084430aec0ed41238ca6048a036c65300d9013e329804e842f194c16e42118ca60a8a0d2c6530349016e329805a841f194c117420d8ca60842103c65305b504e6329813883ff194c15741f98ca60a820bec65302f9039e32980e683ef194c11f41f18ca627aa0f6c65312a907a6329891a83cb194c4b841db8ca6191a0e6c6530485072e3298238837f194c49a41b18ca633820d4c6531901069e3298ca6832f194c4f341958ca6299a0c8c65314d906163298a748307194c51c41818ca6320a0bcc65319d505d63298bf082e3194c578416f8ca62d620b4c653193505863298cbe82bb194c574415b8ca6275a0aac6531451050e3298a5e8283194c635413f8ca62eca092c653177504363298ba4804b194c012410b84b60b3c010410983a614340c440b7816e0a72083c1d302d61d5415240fd8bba012483c40d18ca62d7401d8cc0819719bc2f28185092d0256814807480af194c04a810900ae29f407e817516de079c00981410cee42640458caf090212ac5e68025035e442440d838311c603442ba85bd0196041a084c653012a2dbc00980fd02ea0504168845b016a07040d98c8880af194c04a8109094e32bc24080130d922f345b780fd02ea19dc5688af9081a0eb402b80e9191104263298141014f022c00940958ca600ec0848aa5002603f40ba81410cee02d484c876d0dba072c58c80a70976206c81e810b012a0342085c65300ea0fbc02b80e90821042632980fd02ea00ec08481070a3a2c6424281e90e92004c3208141119222d40688a33016a1e942d983650dba070430d819b151624a42a341098ca600ec00980fd02ea344c58c8677213207a42428ad116ae28cc1b28143021209dc24f41098ca6004c05a8141038a06cc54581c0820f194c5c2803b19d9034632980d082070cd459840fd8ca6050407f40f589420c6c10381f1086241c40e688ee812b00ec814800d163201d404a85cb0b7a28cc46d8b84812b194c33a9029001a009404a82df007625840e240958ca607241d390bb0822072401d8aa50b9608b458c8653007613bc82a8175080e2e22006c0130d92194c04a8d1301ea023c05a86dd001a01d411781cb0ca624d44aa80350f9205c207ac0b50dba03a401181ca801b003404ac7b101290036329807501fa08bc07a8b59001a0a5c116861d210202d40ba8527218e42ec6608c9b0eda2ba404781a9197d03f6329810300ea03f407fc09f002503f63298b59001a0a5c33b9081016a05d464d876d17c22ba484887cb0e02241c2f940958ca600ec04a81411716033e05a86dd039501d632980750f62033a07ac3db002503963b680b4819f194c0098b6513c6027c84c80b500ea32f465286dd039605548739023103631fc1c181c50366335c054c5850381027e250808b84ea02d2010c0130ca6033c010809f0076306c38187170152022c33980e915a2105a045c6531822304c2d58c1709aa02d44c1876d1ff2022c2e28c148153194c04f803b004230440678c13032229040548c17016a1db42d640a98ca602a407480fd081d02a632986390ce6027c01d8a41019e0644010871718361c0c09280a9021635f2010c02101b718fc2e68c208043194c04f803b01b62fc40678c130ce2064452085b30cee02d401086dd182a0ab429d83890ab62e3c4508d130662205c55d8a3502c1036e067809f0ca618fc01d8c13183619dc05a80e9004230845be876d01c630542c98191148218a429d838915862e3c0c08d131575033e329815b0ca642640e2840e813f2cac32987b1164502760f0816b0a160bd204ac685002501f63298aad0b5e16d4072402f8ca6076a009c0130e6a00d40db8653002619f41868575004e06c401787af042d00d6329824f04a600d2009c1b10ca6004c67986530026025484c87490dd2339c165802f179a32bc67682af069e)) (q (ReplayFast.packedGroup 6 0x4a017c05f00d6164c01781c905f61514146806280d7010c18640638e5e000c10e8371040e020a030cb7d0025017e0098593215d01562c9899d00c643ec022c07500fa16ac0be40438cee004a01fce571af6397c298806c807b04e400040398b8201d2018c23300b50056380805680233f442868fcc801f3f242868fce800300440078001002a1d9c04681530245009e0b4803b169d00560088015065a004400a8327004e1b5401e4027801e00040a1808c802b003c0088027002a01ac0a7828a802b000400780150021009e0008011004e0234035800f0022053c3a88112804f003c33f8010802b19fc046400f800200c40078015004e00fc0b28121015e010c01c808d04b21b540228319007a01ec076829500e501160008039011a10fc0084039807e003c02180150062009c0b2812100b600e40084043802a00c4013800f007e0594090805b0022015400a8031004e003c01f81650242016c00082570346142c07e813100e900fe0218027002a00c40008011007e016c0ed80610242035c16482b103321de40b3403f8086004402a803f0002004404682c9004100fe0218727004e00540188001001e1f540088295053209740ed8321064e01140a582e5050a07cc057854d024e00fc0eb4043802a003c018801100860a9c14c8219087e01da021c0150062009c00780c70242016c177800105f21b4c3ea80110202096401cc1590679009e00a80310002003c00883250656009c0a3805b03b6035c02182ef00ee00e417c404381ae095c18c80398ef20b2410c4027801e00441928015006200040468259025e009c02d40158022005406f832b0022005406f8039062a0ccc3a5829a807300c40078263063a0a6402f8011002a037c00083090faa08bc14d86ef050e20e43e9806b023e051c043850b03a1005600083090062004400a811f03b600e403a850d05920c5201ec003133900e60088015023e076c28182c90022005408f81db00620c5401c803d110100e600880310002003c3ea830904c6005408f81db062a00e418786dd097215344bc807080730a54369803904d2209401ed0a109160ac418e4039852a0ac418e8265106620ec441887500721dcc09b40158022016c00a805b00020044046802786e201ca00ac1590355003e0008011013a003c03c808c801f003c01880010612024418a850d018201d2007c011000200c400a800f007a0afc0ed804d004d00f60008011011a088408f8147060e059c0218198801f00c400a80010022048402d800f00fe02340ac803d030e0484049834c807b004402d8001007a0232048c0110dc20afc0608127023901fe0088079857e01ce0da8026801f1b840008011060603f41918371213a049c0dd800f015a088c186406180b604841928306807b056401e404d857e1c5c0ea85cd0c7e11b201fc50b070a045a00ac07f000201340088321065201e415586e10416006400b80150656076c005815900c209344b580fd052600fc846406183b6056401085c900ea046c3828304807f12940fa40318002004401880b3014600fc0bf817702b2013608a808c807f028c01880730166071c0308229012200fc11583d503bd00fe0f1876500020bfc36786e1099600fc0b683b3009a17a42a680dd031a26743ff82a50e3a0922048c03101660a340084061806202cc051801106e20f1c113404d80020bfc0f185e9023e02c4370803f00221584440888b0fc21f7c070817702b20514046819d009a0afc1238061020a082c2cf857900ea0a94055899d20520242051c03101660276110801080d70b240ed4031802200c410d80fd064e1b5405180c280ab05640088027217625e405a403180220c9c07982a4800302ec36f806b12d6027402a80310002138c03a811100ae1c040154001800201ac07e813109d502ee13e806b8ace036402a4001802202ec02d805500620d2400088510f0602d40e6400180b6027401886df04a2000405980c7133a0934035825f0a42415a05dc3330eb5027602a80310dbe004419283030ace137c03a80bb013a016a05dc0550dbe004418184df00220c841b882250175015601886df0022015403a907909ce159c00183250642027402d83710177008438b8044813b16dc0ce806b0b6e0b1203bc07705de0c7202ac0310dbe01542b385210dce00441818071933a097a035c12902420742018c571019a093411b823501fa04c40644011802200c4029857109ae1c7c07d40318062009a031c1ff02fa16640bc803b170500c605d808d013a018c00880fd00d61adc12686f10dee03bc0758565000604ac3598021006204f419d883d00e21f9a018c03101ed01ae03580bb80c600440a880d2813b018c00880510dc202742b685cd12d603ec03a80fd022205d405d409d80220b54046806b0e162aa2035c08d184218fc4cb4063804e00440318c5100d6027404a406b86be016a031c2e7002101568578026802301540448011021e1324087807500aa018c160813302be143408340638022018c03580c18b9a009a035c06300aa004404486e1022204b2008c055011200440358063018201540b9816b00e905ce16b809d02be142c083c1c705d601ca060c01104fe015416b80c1021e01d404e81070a16057e18482eb05f104761268712821f018c09880fd8cee009a060c01100aa0224035c2c30449) (q (ReplayFast.packedGroup 6 0x16ac76386d50de21072005c007002600ec00580330df20602004c45b0006004c0038023013d001e0098007002e00440048024800f001c04a40118022004c01d801b0031004600e8013007600440f280188023004c003823f002200e4610401186aa005c0818013007607c400c4007800e004200dc035032d0046009803b0022004c32083670816005c0ee802500ae0084383808100761abc35b8029003600d4034836b032e03546be4017804e004c0188019002e001e009801d007603a4003802b213204fa015c01301c607bc05a4027802600ec0158033004e07c418981b30169009e009803b004e149c008c0b5037e0042013c0130056002c0138609218e038a013c013005600dc01d8197004b0044035401d8026009c000809b000a003484080130bca0074012800702e1007600e80d5002609e400181e701ca092a00ec03b001a06fc00ac0cf00250026014801b06d60212001c0130012005400e87470005007600a800e8013002400a8019802202d2004c01d040a002402b801503f2022c24080270aa60062013c02f122d002600a80cf002a022c00e81c3007e00640238481094e4374013881d104e431c004401d803a034400a801f8e92003a00ec01d008a0064002801f00860e24023c23902dd0116006801c8087004c020c0310a4d00fe08f81ca807b080c02d40378b96016a019c5c500b500be116805a805b00042564025834e00ec5a9401f82c200ec5ad401d82ba00ec54d401982c6049200bc1bf0076249200ac15b00762542008c1b3001f00040e0400d9a26004a005c0750b9a016a004c03b11fe023a003c1ad007602d43b68ddb011d0016000857480070074000c013000e0004006800f0e4e08040088017003e002400580031842005405285c701f2001436e831f06861e5402b40158086001c000800d001e1c9c100801103ba1a42008c63f0c8204ea007c00300160224370828100010036001800b010a03fa004c00300161b5404281b70006002c0008231011201bc02180c28007000400380030172073a001c001008e001c02d800b0086004401a80030ada15c42b2800904d60a72004c2310c2a012400480670b1601d4006835b05d20694120400d8cbe35746af850903b100060068001000e003c35980c4801f004c0068007008631442b68565031e1a4c01286210c1a085a006c013001600040448727001a0c044b5400d80160004044806f0086030c0058001001a157c0378085000e21bc04f804e801b002c0008089000e016c04b8735017e02f403240018002001400990290002004c127800d0476005c04f8260801b01d4009800700b6002c00681b5001d00361278273005a1ac4000800b00860e1c0cd809906721e92000c0010026003402c8267008608dc395830c801b002c00c80130dc205341278007008608ec105800112d642340068d850116085407a400d807e0052000c00b0032004c00081d30e5e40a403a800d005e06242868aa9058100360099029000e010c00680248033004c028800718a215b42b280b705f500460038c50801f008402b835701020bf2003c00700860184554400780be00440a880070ae2014c01b804304dd001e02f8011029200040a8800b0a6201d400782e9003200cc12980068067302c284850f1b610066000800b001e0ba42988075047a001c7d58fa90a1636d2003c00b00861c9c003830d05aa14140dc828f0131003e2988075003200cc0078dbc806714242878dba803314c40198074800f14c403a8001000e006401e850b1b7e0bcc6d0403d85b23f2a003c53100ea0004003803d0a1e0b34007403d853e0002003c5090a1a001a008c011002500be36f856712d50046017800b007a0c7c021805f00ba01d418f808902ae172c345810b068e0ce44c187590e9600446e0403d8026036c0208013001600f42e58005007e0b0201ec0750016415402b90790e0200f2020c6e1050100fe000807520f60014084403d800200f417b80339f9e00cc6df403d807e0c2c6be40338a163f2a017c04300c100ae0218693002500667ab82f31f9d0056370800512d60444160400b8056002c01a81c48017018c0158003057a000400580350032091c282813904a200bc03a80450abe21bc00a8159013e07da00ac0630056000c2828247005e01d40318015069900be031802b0006091c11d804b0b8e004a015c02b005e0aec019402f808600ac005824d00aa0af40318019005e016413881db004200f403a869d0e0a01140548159068100f6015802f04e2076c02c82bd002617340268530805f00ac37080f08057018c0218019046a0934015802f03b500ae009837116fa008403a869d0e0a0104015402f80c600bc00c804306e2314412c85d30ba23614045809f095600f40e5406384a60c8c053403d8142102c01e405f81a6004a02ac05104dd01160008045007e0bc46054045808a07f2017c013005e08d43a4808b016a1e94197877504d9011672f82f11f55010633f82d5008100be01785bd002500be01780128033017c03a80190b6e016a017c7490732308200cc01900be01d4021802f06020112017c96b0e4a26742c980550b56167c017858d0b120514347402f82f606c200cc735006a017c2c98043005e198400990bb172641540a78119077e06ec00c805903ea000c22181bc805f164c017854305f6) (ReplayFast.packedGroup 3 0x11c9099000a00540098057000a000c00c8001000d000e04f8002800310640008210800f0004106400583da00060028013000207ec1a280070046146400740018002038c009800700ae344445b88170046027c06580028003004c00380230012022c01d81a90002002c255818114360432004c457000e00ec0048209035200042d9800d01ce004406a80070076062c086802d0006079c47e8813113a4212006c007001200ec0d48001001a00460058180801b001c01d800d021a040c5ca8155035e10140a0400b800e008c00f40018026010401d8007041206a402b8001007a004c0d080e70016308409a823f0e02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32046 : (runProg 6 (evenMask 217) (s32046,get4 s32046 0) p32046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h92 h118 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z695 u16 16),Z4632,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1442 92),Z5357,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2213 43),(R Z6927 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z160,Z3632,Z160,Z160⟩,⟨Z934,Z4869,Z934,Z934⟩,⟨Z1572,Z5609,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7183 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z304,Z3861,Z304,Z304⟩,⟨Z1124,(R Z5039 u124 124),Z1124,Z1124⟩,⟨Z1833,(R Z5829 u124 124),Z1833,Z1833⟩,⟨(R u56 Z2645 56),(R Z7363 u16 16),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z472,Z4274,Z472,Z472⟩,⟨Z1255,(R (R Z5169 u78 78) u124 124),Z1255,Z1255⟩,⟨Z2020,Z6736,Z2020,Z2020⟩,⟨(R u126 Z2990 126),Z7552,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3465,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z775 u111 111),(R Z4753 u78 78),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1471,(R Z5387 u124 124),Z1471,Z1471⟩,⟨(R (R u107 Z2241 107) u111 111),Z6959,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z187,Z3679,Z187,Z187⟩,⟨Z999,(R Z4913 u78 78),Z999,Z999⟩,⟨(R u127 (R u87 Z1613 87) 127),Z5658,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u49 Z2496 49),Z7227,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z354,(R Z4038 u124 124),Z354,Z354⟩,⟨(R u87 Z1175 87),(R Z5077 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1875,Z6058,Z1875,Z1875⟩,⟨(R Z2705 u54 54),Z7415,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R Z508 u78 78),Z4349,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1304,Z5235,Z1304,Z1304⟩,⟨Z2056,Z6788,Z2056,Z2056⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7605,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z828,Z4789,Z828,Z828⟩,⟨Z1504,Z5454,Z1504,Z1504⟩,⟨(R u107 Z2275 107),Z6983,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3724,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1029 92),(R Z4949 u124 124),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1659,Z5710,Z1659,Z1659⟩,⟨(R u113 Z2519 113),Z7267,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z384,(R Z4112 u124 124),Z384,Z384⟩,⟨(R u87 Z1191 87),(R Z5115 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 Z1904 45),Z6302,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u127 Z2827 127),Z7453,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z559,(R Z4460 u124 124),Z559,Z559⟩,⟨(R Z1330 u28 28),(R Z5265 u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2080,Z6826,Z2080,Z2080⟩,⟨Z3322,Z7658,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z899,Z4833,Z899,Z899⟩,⟨Z1531,Z5488,Z1531,Z1531⟩,⟨(R u109 Z2326 109),(R Z7059 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z269,Z3774,Z269,Z269⟩,⟨(R u87 Z1083 87),(R Z4988 u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1770,Z5761,Z1770,Z1770⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7311 u16 16),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z403,(R (R Z4178 u78 78) u124 124),Z403,Z403⟩,⟨(R u56 Z1219 56),(R Z5143 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u118 Z1975 118),Z6474,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2893,Z7493,Z2893,Z2893⟩⟩,⟨⟨Z613,(R Z4544 u124 124),Z613,Z613⟩,⟨Z1360,Z5316,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6886,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3382,Z7721,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3437,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),Z4676,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1451 92),Z5365,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u43 Z2224 43),Z6934,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z165,Z3639,Z165,Z165⟩,⟨Z960,Z4877,Z960,Z960⟩,⟨Z1584,(R Z5614 u124 124),Z1584,Z1584⟩,⟨Z2476,Z7191,Z2476,Z2476⟩⟩,⟨⟨Z328,Z3866,Z328,Z328⟩,⟨(R u118 Z1130 118),(R Z5058 u78 78),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1849,(R Z5966 u16 16),Z1849,Z1849⟩,⟨Z2652,(R Z7368 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z481,Z4294,Z481,Z481⟩,⟨Z1276,(R (R Z5180 u78 78) u124 124),Z1276,Z1276⟩,⟨(R Z2043 u111 111),Z6749,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2999,Z7571,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z810,(R Z4758 u78 78),Z810,Z810⟩,⟨Z1480,(R Z5409 u124 124),Z1480,Z1480⟩,⟨(R u43 Z2245 43),Z6964,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z192,Z3684,Z192,Z192⟩,⟨Z1008,Z4924,Z1008,Z1008⟩,⟨(R u127 Z1617 127),Z5665,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2507 113),Z7235,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z360,Z4058,Z360,Z360⟩,⟨(R u87 Z1179 87),(R Z5083 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1880,(R Z6106 u16 16),Z1880,Z1880⟩,⟨(R u113 Z2719 113),Z7421,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,(R Z4360 u124 124),Z512,Z512⟩,⟨Z1312,Z5239,Z1312,Z1312⟩,⟨Z2060,Z6800,Z2060,Z2060⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7613,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4796 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1515 u125 125),(R Z5461 u124 124),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u45 Z2301 45),Z7001,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z247,Z3741,Z247,Z247⟩,⟨(R u92 Z1033 92),Z4957,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1675 u128 128),Z5719,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2524 49),Z7280,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z390,(R Z4132 u78 78),Z390,Z390⟩,⟨(R u87 Z1195 87),(R Z5120 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z1936 109),Z6402,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u127 (R u87 Z2833 87) 127),Z7458,(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4476,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1336 92),Z5271,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2088,Z6849,Z2088,Z2088⟩,⟨Z3328,Z7667,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z907,Z4841,Z907,Z907⟩,⟨(R Z1541 u62 62),(R Z5500 u124 124),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2331 45),Z7109,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z276,Z3823,Z276,Z276⟩,⟨Z1097,Z5002,Z1097,Z1097⟩,⟨Z1779,Z5768,Z1779,Z1779⟩,⟨Z2575,(R Z7323 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z4202,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u87 Z1228 87),(R Z5150 u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z1982,Z6582,Z1982,Z1982⟩,⟨(R u113 Z2934 113),Z7507,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4560,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1382 u28 28),Z5322,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2175,Z6895,Z2175,Z2175⟩,⟨Z3392,Z7774,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3454,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z750,(R Z4700 u124 124),Z750,Z750⟩,⟨(R (R u92 Z1462 92) u124 124),Z5373,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u107 Z2229 107),Z6939,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z174,Z3654,Z174,Z174⟩,⟨(R u87 Z979 87),(R Z4891 u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u127 Z1605 127),(R Z5629 u124 124),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R (R Z2484 u111 111) u128 128),Z7197,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨(R u87 Z334 87),(R Z3979 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u118 Z1134 118),(R Z5064 u78 78),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1858,Z6006,Z1858,Z1858⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7386 u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z489,Z4318,Z489,Z489⟩,⟨Z1281,Z5199,Z1281,Z1281⟩,⟨(R Z2048 u111 111),(R Z6770 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7579,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z820,(R Z4763 u78 78),Z820,Z820⟩,⟨Z1489,(R Z5440 u124 124),Z1489,Z1489⟩,⟨(R u43 Z2249 43),Z6969,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3710,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1020 92),Z4931,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u64 Z1629 64),(R Z5677 u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2511 113),Z7243,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z369,Z4076,Z369,Z369⟩,⟨(R u87 Z1183 87),(R Z5091 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1886,Z6198,Z1886,Z1886⟩,⟨(R u126 (R u118 Z2769 118) 126),Z7428,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4434,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1316,Z5247,Z1316,Z1316⟩,⟨Z2064,Z6811,Z2064,Z2064⟩,⟨(R u64 (R u56 Z3282 56) 64),Z7637,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4803,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1519,Z5467,Z1519,Z1519⟩,⟨(R u45 Z2310 45),Z7006,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z258,Z3760,Z258,Z258⟩,⟨Z1042,Z4961,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5738,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7296 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z394,(R Z4146 u78 78),Z394,Z394⟩,⟨(R u87 Z1199 87),(R Z5128 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1956,Z6422,Z1956,Z1956⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7466,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u92 Z594 92),Z4496,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1345 92),Z5286,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2098 u120 120),Z6854,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3355,Z7679,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3608,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z923,(R Z4856 u124 124),Z923,Z923⟩,⟨(R u126 Z1549 126),Z5591,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 Z2338 45),Z7139,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z289,Z3842,Z289,Z289⟩,⟨Z1103,Z5013,Z1103,Z1103⟩,⟨Z1784,(R Z5776 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R Z7334 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4214,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1233 87),(R Z5157 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u118 Z1988 118),Z6713,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2960,Z7517,Z2960,Z2960⟩⟩,⟨⟨(R u109 Z663 109),Z4568,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1388 92),Z5342,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2197,Z6908,Z2197,Z2197⟩,⟨Z3399,Z7785,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z764,Z4745,Z764,Z764⟩,⟨Z1466,Z5377,Z1466,Z1466⟩,⟨(R u107 Z2234 107),Z6944,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z183,Z3672,Z183,Z183⟩,⟨Z992,(R Z4908 u78 78),Z992,Z992⟩,⟨(R u87 Z1609 87),(R Z5644 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2491 49),Z7210,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u87 Z343 87),Z4000,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u118 Z1139 118),(R (R Z5070 u78 78) u124 124),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1862,(R Z6038 u16 16),Z1862,Z1862⟩,⟨(R (R Z2680 u120 120) u124 124),Z7406,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z501,Z4328,Z501,Z501⟩,⟨Z1293,Z5212,Z1293,Z1293⟩,⟨(R u56 Z2052 56),Z6781,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u45 Z3125 45),Z7599,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z824 u78 78),Z4774,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1497,Z5447,Z1497,Z1497⟩,⟨(R u107 Z2269 107),Z6975,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1025,Z4941,Z1025,Z1025⟩,⟨(R u92 Z1652 92),(R Z5695 u124 124),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2515 113),Z7259,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4104,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1187 87),(R Z5095 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1890,(R Z6258 u16 16),Z1890,Z1890⟩,⟨(R u126 (R u118 Z2780 118) 126),Z7436,(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4450,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1326,(R Z5255 u124 124),Z1326,Z1326⟩,⟨(R u56 Z2069 56),Z6821,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3318,Z7653,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z894,(R Z4810 u124 124),Z894,Z894⟩,⟨Z1524,(R Z5478 u124 124),Z1524,Z1524⟩,⟨(R u109 Z2315 109),Z7017,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z264,Z3765,Z264,Z264⟩,⟨(R Z1065 u23 23),Z4982,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1754,Z5754,Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R Z7302 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z399,(R Z4152 u78 78),Z399,Z399⟩,⟨(R u56 Z1214 56),(R Z5138 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z1966 u54 54),Z6442,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7477,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u92 Z605 92),Z4532,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1349 92),(R Z5300 u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6869,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3375,Z7703,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z151,Z3615,Z151,Z151⟩,⟨Z930,Z4862,Z930,Z930⟩,⟨(R u126 Z1558 126),Z5601,(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨(R u109 Z2360 109),(R Z7176 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3854,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1112,(R Z5018 u124 124),Z1112,Z1112⟩,⟨(R u43 Z1801 43),(R Z5793 u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2614 113),(R Z7345 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z4266,Z459,Z459⟩,⟨Z1241,(R (R Z5162 u78 78) u124 124),Z1241,Z1241⟩,⟨Z2006,Z6724,Z2006,Z2006⟩,⟨(R Z2971 u62 62),Z7534,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z688,Z4572,Z688,Z688⟩,⟨(R u92 Z1394 92),(R Z5349 u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2203,(R Z6920 u16 16),Z2203,Z2203⟩,⟨Z3415,Z7818,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3433,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z696,(R Z4638 u124 124),Z696,Z696⟩,⟨(R u92 Z1444 92),Z5358,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2214 43),(R Z6930 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z161,Z3633,Z161,Z161⟩,⟨(R Z957 u23 23),Z4870,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1573,Z5610,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7186 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z309,Z3862,Z309,Z309⟩,⟨(R u118 Z1125 118),Z5042,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1837,(R Z5840 u124 124),Z1837,Z1837⟩,⟨(R u56 Z2646 56),(R Z7364 u16 16),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z475,Z4280,Z475,Z475⟩,⟨Z1260,(R Z5173 u78 78),Z1260,Z1260⟩,⟨Z2021,Z6739,Z2021,Z2021⟩,⟨(R u126 Z2991 126),Z7567,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3467,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z776 u111 111),(R Z4755 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1474,(R Z5394 u124 124),Z1474,Z1474⟩,⟨Z2242,Z6960,Z2242,Z2242⟩⟩,⟨⟨Z188,Z3680,Z188,Z188⟩,⟨Z1001,(R Z4916 u78 78),Z1001,Z1001⟩,⟨(R u127 Z1614 127),(R Z5660 u124 124),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2499 49),Z7229,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z356,(R Z4040 u124 124),Z356,Z356⟩,⟨(R u87 Z1176 87),(R Z5078 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1876,Z6066,Z1876,Z1876⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7417,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z509,Z4350,Z509,Z509⟩,⟨Z1305,Z5236,Z1305,Z1305⟩,⟨(R u56 Z2057 56),Z6794,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u127 Z3255 127),Z7607,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z829 u78 78),Z4792,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1506,Z5456,Z1506,Z1506⟩,⟨(R u107 Z2277 107),Z6984,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1030 92),Z4953,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u92 Z1662 92),Z5711,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2520 113),Z7270,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z386,(R Z4126 u78 78),Z386,Z386⟩,⟨(R u87 Z1192 87),(R Z5116 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z1918 109),Z6314,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u127 (R u87 Z2828 87) 127),Z7454,(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨Z565,Z4470,Z565,Z565⟩,⟨(R Z1333 u28 28),Z5268,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2082,Z6830,Z2082,Z2082⟩,⟨Z3325,Z7661,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z904,(R Z4835 u124 124),Z904,Z904⟩,⟨Z1533,(R Z5491 u124 124),Z1533,Z1533⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7073,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z270,Z3794,Z270,Z270⟩,⟨Z1093,Z4992,Z1093,Z1093⟩,⟨Z1772,Z5762,Z1772,Z1772⟩,⟨(R u113 Z2556 113),(R Z7314 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z404,(R (R Z4180 u78 78) u124 124),Z404,Z404⟩,⟨(R u56 Z1220 56),(R (R Z5145 u78 78) u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1976,Z6498,Z1976,Z1976⟩,⟨(R u49 Z2898 49),Z7494,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z618,Z4554,Z618,Z618⟩,⟨Z1371,Z5317,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6888,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3384,Z7769,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3439,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z747 u16 16),(R Z4682 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1453 92),Z5367,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u43 Z2225 43),Z6935,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z166,Z3641,Z166,Z166⟩,⟨(R Z962 u23 23),(R Z4880 u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1594 u23 23) u63 63),(R Z5622 u124 124),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨Z2479,Z7193,Z2479,Z2479⟩⟩,⟨⟨(R u87 Z329 87),Z3868,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u118 Z1131 118),(R Z5060 u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1850,Z5978,Z1850,Z1850⟩,⟨Z2664,(R Z7378 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z483,Z4296,Z483,Z483⟩,⟨Z1278,(R (R Z5184 u78 78) u124 124),Z1278,Z1278⟩,⟨(R Z2044 u111 111),Z6753,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u43 Z3009 43),Z7572,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z4759 u78 78),Z811,Z811⟩,⟨Z1484,Z5432,Z1484,Z1484⟩,⟨(R u43 Z2246 43),Z6965,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z193,Z3688,Z193,Z193⟩,⟨Z1016,Z4925,Z1016,Z1016⟩,⟨(R u127 (R u87 Z1618 87) 127),Z5666,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u113 Z2508 113),Z7236,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z363,Z4060,Z363,Z363⟩,⟨(R u87 Z1180 87),(R (R Z5085 u78 78) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1882,Z6118,Z1882,Z1882⟩,⟨(R u113 Z2720 113),Z7423,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4426,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1313,Z5240,Z1313,Z1313⟩,⟨(R u56 Z2061 56),Z6801,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7618,(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4800,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1516 u125 125),Z5464,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u45 Z2306 45),Z7002,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z249,Z3756,Z249,Z249⟩,⟨Z1034,Z4958,Z1034,Z1034⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5722 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),Z7281,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z391,(R Z4138 u78 78),Z391,Z391⟩,⟨(R u87 Z1196 87),(R Z5122 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1939,Z6406,Z1939,Z1939⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7459,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z589 u28 28),Z4484,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1337 92),Z5272,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2090,Z6850,Z2090,Z2090⟩,⟨Z3339,Z7668,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3598,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z908,(R Z4846 u124 124),Z908,Z908⟩,⟨(R Z1543 u62 62),Z5588,(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨(R u45 Z2333 45),Z7112,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z277,Z3827,Z277,Z277⟩,⟨Z1098,Z5007,Z1098,Z1098⟩,⟨Z1780,Z5769,Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z7324 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4204,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u87 Z1229 87),(R Z5151 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u118 Z1983 118),Z6594,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R Z2942 u125 125),Z7513,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u109 Z657 109),Z4562,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1383 u28 28),(R Z5324 u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2176,Z6902,Z2176,Z2176⟩,⟨Z3393,Z7776,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z752,(R Z4733 u78 78),Z752,Z752⟩,⟨(R (R u92 Z1463 92) u124 124),Z5374,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u107 Z2230 107),Z6940,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z177,Z3656,Z177,Z177⟩,⟨Z986,(R Z4895 u124 124),Z986,Z986⟩,⟨(R u87 Z1606 87),(R Z5635 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2485 u111 111) u128 128),Z7200,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z335,(R Z3980 u78 78),Z335,Z335⟩,⟨(R u118 Z1136 118),(R Z5065 u78 78),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1859,Z6007,Z1859,Z1859⟩,⟨(R Z2677 u120 120),Z7398,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z495,Z4320,Z495,Z495⟩,⟨Z1286,(R Z5205 u124 124),Z1286,Z1286⟩,⟨Z2049,(R Z6773 u16 16),Z2049,Z2049⟩,⟨(R u64 Z3053 64),Z7583,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨Z821,(R (R Z4765 u78 78) u124 124),Z821,Z821⟩,⟨Z1493,Z5444,Z1493,Z1493⟩,⟨(R u43 Z2250 43),Z6971,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3712,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1022,Z4932,Z1022,Z1022⟩,⟨(R u64 Z1634 64),(R Z5684 u124 124),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2512 113),Z7246,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z372,Z4080,Z372,Z372⟩,⟨(R u87 Z1184 87),(R Z5092 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1887,Z6226,Z1887,Z1887⟩,⟨(R u118 Z2770 118),Z7429,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u107 Z545 107),Z4438,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1317,Z5248,Z1317,Z1317⟩,⟨(R u56 Z2065 56),Z6812,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u64 Z3283 64),Z7638,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4804,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1520,Z5468,Z1520,Z1520⟩,⟨(R u45 Z2311 45),Z7007,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z261,Z3761,Z261,Z261⟩,⟨Z1051,(R Z4963 u124 124),Z1051,Z1051⟩,⟨Z1731,(R Z5740 u124 124),Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z7298 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z395,(R Z4148 u78 78),Z395,Z395⟩,⟨(R u87 Z1200 87),(R Z5130 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1961,Z6426,Z1961,Z1961⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7468,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4502 u124 124),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1346 92),(R Z5289 u124 124),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R Z2099 u120 120),Z6857,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3357,Z7680,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3609,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z924,Z4859,Z924,Z924⟩,⟨Z1550,Z5593,Z1550,Z1550⟩,⟨(R u109 Z2356 109),Z7140,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3845,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1106,Z5014,Z1106,Z1106⟩,⟨(R u43 Z1789 43),(R Z5780 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z7335 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4216,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1235 87),(R Z5158 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u118 Z1989 118),Z6718,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2962,Z7531,Z2962,Z2962⟩⟩,⟨⟨(R u109 Z664 109),Z4569,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1389 92),Z5343,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2199,Z6912,Z2199,Z2199⟩,⟨Z3403,Z7788,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z772 u111 111),(R Z4748 u124 124),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1467,(R Z5379 u124 124),Z1467,Z1467⟩,⟨(R u107 Z2238 107),Z6947,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z184,Z3674,Z184,Z184⟩,⟨Z993,(R Z4910 u78 78),Z993,Z993⟩,⟨Z1610,Z5653,Z1610,Z1610⟩,⟨(R u49 Z2492 49),Z7216,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u87 Z346 87),Z4010,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u118 Z1140 118),(R Z5073 u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1863,Z6042,Z1863,Z1863⟩,⟨Z2681,Z7411,Z2681,Z2681⟩⟩,⟨⟨Z505,Z4334,Z505,Z505⟩,⟨Z1299,Z5216,Z1299,Z1299⟩,⟨Z2053,Z6784,Z2053,Z2053⟩,⟨(R u126 (R u118 Z3201 118) 126),Z7600,(R u126 (R u118 Z3201 118) 126),(R u126 (R u118 Z3201 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z825 u78 78),(R Z4781 u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1498,Z5448,Z1498,Z1498⟩,⟨(R u107 Z2270 107),Z6976,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1026 92),Z4942,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1653,(R Z5699 u124 124),Z1653,Z1653⟩,⟨(R u113 Z2516 113),Z7260,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z380,(R Z4109 u124 124),Z380,Z380⟩,⟨(R u87 Z1188 87),(R Z5096 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z1892 45),(R Z6266 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R u118 Z2783 118) u120 120),Z7438,(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4451,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1327,Z5258,Z1327,Z1327⟩,⟨Z2076,Z6822,Z2076,Z2076⟩,⟨Z3319,Z7654,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3569,Z87,Z87⟩,⟨Z895,Z4826,Z895,Z895⟩,⟨Z1525,Z5482,Z1525,Z1525⟩,⟨(R u109 Z2317 109),Z7019,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z265,Z3767,Z265,Z265⟩,⟨Z1067,Z4983,Z1067,Z1067⟩,⟨Z1755,Z5755,Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z7305 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z400,(R Z4158 u78 78),Z400,Z400⟩,⟨Z1215,(R Z5140 u78 78),Z1215,Z1215⟩,⟨(R Z1967 u54 54),Z6458,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u56 Z2859 56),Z7481,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u92 Z607 92),Z4534,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1352,(R Z5304 u124 124),Z1352,Z1352⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6871,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3376,Z7705,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z152,Z3616,Z152,Z152⟩,⟨Z931,Z4863,Z931,Z931⟩,⟨(R u126 Z1560 126),Z5603,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7177 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z298 u78 78),Z3858,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1119 u54 54),Z5023,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u43 Z1802 43),(R Z5804 u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2616 113),(R Z7348 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z463,Z4268,Z463,Z463⟩,⟨Z1244,(R Z5165 u78 78),Z1244,Z1244⟩,⟨Z2015,Z6725,Z2015,Z2015⟩,⟨(R u126 Z2978 126),Z7536,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4578 u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1412,Z5352,Z1412,Z1412⟩,⟨Z2204,(R Z6921 u16 16),Z2204,Z2204⟩,⟨Z3417,Z7820,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z697 u16 16),(R Z4640 u124 124),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1447 92),(R Z5360 u124 124),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2222 43),Z6932,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z162,Z3635,Z162,Z162⟩,⟨(R Z958 u23 23),(R Z4873 u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1575,Z5611,Z1575,Z1575⟩,⟨Z2435,Z7189,Z2435,Z2435⟩⟩,⟨⟨(R Z323 u23 23),Z3863,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u118 Z1128 118),(R Z5044 u124 124),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1838,(R Z5844 u124 124),Z1838,Z1838⟩,⟨(R u56 Z2647 56),(R Z7365 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z478,Z4290,Z478,Z478⟩,⟨Z1266,(R (R Z5175 u78 78) u124 124),Z1266,Z1266⟩,⟨Z2032,Z6742,Z2032,Z2032⟩,⟨Z2992,Z7569,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,(R Z4756 u78 78),Z808,Z808⟩,⟨Z1475,Z5403,Z1475,Z1475⟩,⟨(R u43 Z2243 43),Z6962,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z189,Z3682,Z189,Z189⟩,⟨Z1002,(R (R Z4918 u78 78) u124 124),Z1002,Z1002⟩,⟨(R u87 Z1615 87),Z5663,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2505 49),Z7232,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z357,(R Z4050 u78 78),Z357,Z357⟩,⟨(R u87 Z1177 87),(R Z5079 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1877,Z6074,Z1877,Z1877⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7418,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z510 u78 78),Z4352,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1306,Z5237,Z1306,Z1306⟩,⟨Z2058,Z6795,Z2058,Z2058⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7610,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z830,Z4793,Z830,Z830⟩,⟨Z1509,Z5458,Z1509,Z1509⟩,⟨(R u45 Z2299 45),Z6987,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1031,Z4954,Z1031,Z1031⟩,⟨(R u92 Z1663 92),Z5712,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2521 113),Z7273,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z387,(R Z4128 u78 78),Z387,Z387⟩,⟨(R u87 Z1193 87),(R Z5117 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z1925 109),Z6350,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u127 Z2830 127),Z7455,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4472,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1334 92),Z5269,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2084,Z6833,Z2084,Z2084⟩,⟨Z3326,Z7662,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3578,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z905,Z4838,Z905,Z905⟩,⟨Z1536,Z5494,Z1536,Z1536⟩,⟨Z2329,Z7086,Z2329,Z2329⟩⟩,⟨⟨Z272,Z3800,Z272,Z272⟩,⟨Z1095,Z4997,Z1095,Z1095⟩,⟨Z1773,Z5763,Z1773,Z1773⟩,⟨(R u113 Z2557 113),(R Z7320 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z405,Z4192,Z405,Z405⟩,⟨(R u56 Z1221 56),(R Z5148 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u118 Z1979 118),Z6574,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u49 Z2902 49),Z7496,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z622 45),Z4556,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1374,Z5320,Z1374,Z1374⟩,⟨Z2155,Z6889,Z2155,Z2155⟩,⟨Z3385,Z7770,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z748 u16 16),(R Z4684 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1456 92),Z5368,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2226 107),Z6937,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z167,Z3652,Z167,Z167⟩,⟨(R u87 Z968 87),(R Z4886 u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1601,Z5625,Z1601,Z1601⟩,⟨(R (R Z2482 u111 111) u128 128),Z7194,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z331,Z3875,Z331,Z331⟩,⟨Z1132,(R Z5062 u78 78),Z1132,Z1132⟩,⟨Z1853,Z5994,Z1853,Z1853⟩,⟨Z2670,(R Z7380 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z484,(R Z4302 u124 124),Z484,Z484⟩,⟨Z1279,Z5193,Z1279,Z1279⟩,⟨(R Z2046 u111 111),Z6755,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7573,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z812,(R Z4760 u78 78),Z812,Z812⟩,⟨Z1487,Z5433,Z1487,Z1487⟩,⟨(R u43 Z2247 43),Z6966,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z194,Z3707,Z194,Z194⟩,⟨(R u92 Z1017 92),Z4926,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1625,Z5667,Z1625,Z1625⟩,⟨(R u113 Z2509 113),Z7239,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z365,Z4062,Z365,Z365⟩,⟨(R u87 Z1181 87),(R Z5089 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1884,Z6134,Z1884,Z1884⟩,⟨(R u113 Z2726 113),Z7425,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4428,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1314,Z5242,Z1314,Z1314⟩,⟨Z2062,Z6806,Z2062,Z2062⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7634,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4801,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1517 u125 125),Z5465,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u45 Z2308 45),Z7003,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z255,Z3758,Z255,Z255⟩,⟨(R u92 Z1035 92),Z4959,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5729 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7294 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z392,(R Z4140 u78 78),Z392,Z392⟩,⟨(R u87 Z1197 87),(R (R Z5124 u78 78) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1943,Z6414,Z1943,Z1943⟩,⟨(R u56 Z2846 56),Z7462,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4492,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1342,(R Z5274 u124 124),Z1342,Z1342⟩,⟨Z2093,Z6851,Z2093,Z2093⟩,⟨Z3351,Z7670,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3601,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z920,Z4849,Z920,Z920⟩,⟨(R Z1544 u62 62),Z5589,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u45 Z2334 45),Z7137,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z285,Z3828,Z285,Z285⟩,⟨Z1100,(R Z5009 u124 124),Z1100,Z1100⟩,⟨Z1781,(R Z5771 u124 124),Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R Z7326 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4208,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1230 87),(R Z5152 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u118 Z1985 118),Z6653,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2946,Z7514,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z659 109),Z4564,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1385 u28 28),Z5340,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2177,Z6905,Z2177,Z2177⟩,⟨Z3394,Z7777,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z753,Z4736,Z753,Z753⟩,⟨(R (R u92 Z1464 92) u124 124),Z5375,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u107 Z2232 107),Z6941,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z178,Z3660,Z178,Z178⟩,⟨Z989,(R Z4905 u78 78),Z989,Z989⟩,⟨(R u127 (R u87 Z1607 87) 127),Z5638,(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R (R Z2486 u111 111) u128 128),Z7204,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨(R u87 Z336 87),Z3988,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u118 Z1137 118),(R Z5067 u78 78),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1860,Z6009,Z1860,Z1860⟩,⟨(R Z2678 u124 124),Z7399,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z499,Z4322,Z499,Z499⟩,⟨Z1287,Z5209,Z1287,Z1287⟩,⟨Z2050,(R Z6774 u16 16),Z2050,Z2050⟩,⟨(R u64 Z3063 64),Z7597,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z822,Z4769,Z822,Z822⟩,⟨Z1494,Z5445,Z1494,Z1494⟩,⟨(R u43 Z2251 43),Z6973,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3713,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1023 92),(R Z4934 u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u64 Z1640 64),(R Z5690 u124 124),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2513 113),Z7257,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4082,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1185 87),(R Z5093 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1888,(R Z6242 u16 16),Z1888,Z1888⟩,⟨(R u126 (R u118 Z2777 118) 126),Z7432,(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4442,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1324,Z5252,Z1324,Z1324⟩,⟨(R u56 Z2066 56),Z6813,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7641,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4807,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1521,(R Z5470 u124 124),Z1521,Z1521⟩,⟨(R u45 Z2312 45),Z7011,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z262,Z3763,Z262,Z262⟩,⟨(R Z1063 u23 23),Z4979,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1742,(R Z5744 u124 124),Z1742,Z1742⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7299 u16 16),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z396,(R Z4150 u78 78),Z396,Z396⟩,⟨Z1201,(R Z5133 u78 78),Z1201,Z1201⟩,⟨(R Z1964 u54 54),Z6430,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u56 Z2850 56),Z7469,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z602,(R Z4504 u124 124),Z602,Z602⟩,⟨(R u92 Z1347 92),(R Z5295 u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2100 u120 120),Z6863,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3359,Z7699,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z139,Z139⟩,⟨Z926,Z4860,Z926,Z926⟩,⟨(R u126 Z1552 126),(R Z5595 u124 124),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u109 Z2357 109),Z7146,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3847,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1107,Z5015,Z1107,Z1107⟩,⟨(R u43 Z1792 43),Z5789,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2604 113),(R Z7338 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4242 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1238,(R Z5159 u78 78),Z1238,Z1238⟩,⟨Z1991,Z6719,Z1991,Z1991⟩,⟨Z2966,Z7532,Z2966,Z2966⟩⟩,⟨⟨(R Z665 u78 78),Z4570,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1390 92),Z5346,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2201,(R Z6917 u16 16),Z2201,Z2201⟩,⟨Z3410,Z7789,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z773 u111 111),(R Z4751 u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1468,Z5384,Z1468,Z1468⟩,⟨(R u107 Z2239 107),Z6950,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z185,Z3675,Z185,Z185⟩,⟨Z995,(R Z4911 u78 78),Z995,Z995⟩,⟨(R u127 Z1611 127),Z5655,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2493 49),Z7218,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z348,Z4012,Z348,Z348⟩,⟨(R u118 Z1141 118),(R Z5075 u78 78),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1866,Z6050,Z1866,Z1866⟩,⟨(R u49 Z2694 49),Z7412,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4346,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1301,Z5217,Z1301,Z1301⟩,⟨Z2054,Z6786,Z2054,Z2054⟩,⟨(R u126 (R u118 Z3202 118) 126),Z7602,(R u126 (R u118 Z3202 118) 126),(R u126 (R u118 Z3202 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z826 u78 78),Z4784,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1500,Z5449,Z1500,Z1500⟩,⟨(R u107 Z2272 107),Z6977,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3719,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1027,Z4943,Z1027,Z1027⟩,⟨(R u92 Z1656 92),Z5708,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2517 113),Z7263,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z381,(R Z4110 u124 124),Z381,Z381⟩,⟨(R u87 Z1189 87),(R Z5097 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 Z1898 45),(R Z6274 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2787,Z7439,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),Z4452,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1328 u28 28),Z5262,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2077,Z6823,Z2077,Z2077⟩,⟨Z3320,Z7655,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z896,Z4827,Z896,Z896⟩,⟨Z1527,Z5483,Z1527,Z1527⟩,⟨(R u109 Z2322 109),Z7020,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z267,Z3769,Z267,Z267⟩,⟨(R Z1068 u23 23),Z4984,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1756,Z5756,Z1756,Z1756⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7308 u16 16),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z401,(R Z4170 u78 78),Z401,Z401⟩,⟨(R u56 Z1216 56),(R Z5141 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1969 u54 54),Z6466,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7490,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u92 Z608 92),Z4536,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1353,Z5314,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6872,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3378,Z7707,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z158,Z3618,Z158,Z158⟩,⟨Z932,(R Z4865 u124 124),Z932,Z932⟩,⟨(R u126 Z1563 126),(R Z5605 u124 124),(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7179 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z299 u78 78),Z3859,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1121 u54 54),Z5024,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u107 Z1815 107),Z5823,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R Z7351 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z466,Z4270,Z466,Z466⟩,⟨(R Z1253 u120 120),(R Z5166 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2017,Z6726,Z2017,Z2017⟩,⟨(R u126 Z2979 126),Z7541,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4580 u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1440 92),Z5354,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2205,(R Z6923 u16 16),Z2205,Z2205⟩,⟨Z3418,Z7825,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3436,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z724,(R Z4664 u124 124),Z724,Z724⟩,⟨(R u92 Z1450 92),Z5363,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u43 Z2223 43),Z6933,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z164,Z3637,Z164,Z164⟩,⟨(R Z959 u23 23),Z4876,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1578,Z5612,Z1578,Z1578⟩,⟨(R Z2457 u16 16),Z7190,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z326 u23 23),Z3864,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1129,(R Z5048 u124 124),Z1129,Z1129⟩,⟨Z1841,(R Z5854 u124 124),Z1841,Z1841⟩,⟨Z2648,(R Z7367 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z480,Z4292,Z480,Z480⟩,⟨Z1275,(R Z5178 u78 78),Z1275,Z1275⟩,⟨Z2038,(R Z6748 u16 16),Z2038,Z2038⟩,⟨(R Z2996 u124 124),Z7570,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z809,(R Z4757 u78 78),Z809,Z809⟩,⟨Z1477,(R Z5405 u124 124),Z1477,Z1477⟩,⟨(R u43 Z2244 43),Z6963,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z190,Z3683,Z190,Z190⟩,⟨Z1005,Z4922,Z1005,Z1005⟩,⟨(R u127 (R u87 Z1616 87) 127),Z5664,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u113 Z2506 113),Z7233,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z359,(R Z4052 u78 78),Z359,Z359⟩,⟨(R u87 Z1178 87),(R Z5082 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1879,Z6094,Z1879,Z1879⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7420,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4358 u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1307,Z5238,Z1307,Z1307⟩,⟨(R u56 Z2059 56),Z6797,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7612,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4794,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1514 u125 125),Z5459,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u45 Z2300 45),Z6990,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z244,Z3737,Z244,Z244⟩,⟨(R u92 Z1032 92),Z4956,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u92 Z1668 92),(R Z5714 u124 124),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨Z2522,Z7278,Z2522,Z2522⟩⟩,⟨⟨Z389,(R Z4130 u78 78),Z389,Z389⟩,⟨(R u87 Z1194 87),(R Z5119 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 Z1930 109),Z6366,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u127 (R u87 Z2831 87) 127),Z7456,(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R Z587 u16 16),Z4474,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1335 92),Z5270,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2086,Z6834,Z2086,Z2086⟩,⟨Z3327,Z7665,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z906,Z4839,Z906,Z906⟩,⟨Z1540,(R Z5496 u124 124),Z1540,Z1540⟩,⟨(R u45 Z2330 45),Z7098,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z273,Z3803,Z273,Z273⟩,⟨Z1096,(R Z4999 u124 124),Z1096,Z1096⟩,⟨Z1778,(R Z5765 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2558 113),(R Z7321 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z406,Z4194,Z406,Z406⟩,⟨(R Z1222 u23 23),(R Z5149 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u118 Z1981 118),Z6578,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u113 Z2928 113),Z7503,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z628 45),Z4558,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1381 u28 28),Z5321,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2174,Z6892,Z2174,Z2174⟩,⟨Z3388,Z7771,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3452,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z749 u16 16),(R Z4698 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u92 Z1461 92) u124 124),(R Z5370 u124 124),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u107 Z2228 107),Z6938,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z172,Z3653,Z172,Z172⟩,⟨(R u87 Z969 87),Z4889,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u127 Z1602 127),Z5627,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R Z2483 u111 111),Z7196,(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨(R u87 Z332 87),Z3881,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1133,(R Z5063 u78 78),Z1133,Z1133⟩,⟨Z1856,Z6005,Z1856,Z1856⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7383 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z485,(R Z4304 u124 124),Z485,Z485⟩,⟨Z1280,Z5198,Z1280,Z1280⟩,⟨(R Z2047 u111 111),Z6758,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7576,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z813,(R Z4761 u78 78),Z813,Z813⟩,⟨Z1488,Z5438,Z1488,Z1488⟩,⟨(R u43 Z2248 43),Z6968,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3708,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1019,Z4927,Z1019,Z1019⟩,⟨Z1627,(R Z5669 u124 124),Z1627,Z1627⟩,⟨(R u113 Z2510 113),Z7242,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z366,Z4064,Z366,Z366⟩,⟨(R u87 Z1182 87),(R Z5090 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1885,Z6182,Z1885,Z1885⟩,⟨(R u126 (R u118 Z2768 118) 126),Z7426,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4430,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1315,(R Z5244 u124 124),Z1315,Z1315⟩,⟨(R u56 Z2063 56),Z6809,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7635,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4802,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1518 u125 125),Z5466,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u45 Z2309 45),Z7004,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z256,Z3759,Z256,Z256⟩,⟨Z1038,Z4960,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5735 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7295 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z393,(R Z4144 u78 78),Z393,Z393⟩,⟨(R u87 Z1198 87),(R Z5127 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1950,Z6418,Z1950,Z1950⟩,⟨(R u56 Z2847 56),Z7463,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4494,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1344 92),(R Z5282 u124 124),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2096 u120 120),Z6853,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3352,Z7673,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z921,Z4851,Z921,Z921⟩,⟨(R Z1545 u62 62),Z5590,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u45 Z2336 45),Z7138,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z286,Z3830,Z286,Z286⟩,⟨Z1101,Z5012,Z1101,Z1101⟩,⟨Z1782,Z5774,Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z7327 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z429,Z4212,Z429,Z429⟩,⟨(R u87 Z1232 87),(R (R Z5154 u78 78) u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u118 Z1986 118),Z6654,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2949,Z7516,Z2949,Z2949⟩⟩,⟨⟨(R u109 Z660 109),Z4566,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1387 92),Z5341,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2178,Z6906,Z2178,Z2178⟩,⟨Z3395,Z7782,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,Z4741,Z758,Z758⟩,⟨(R (R u92 Z1465 92) u124 124),Z5376,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u107 Z2233 107),Z6943,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z179,Z3671,Z179,Z179⟩,⟨Z990,(R Z4906 u78 78),Z990,Z990⟩,⟨(R u127 Z1608 127),(R Z5640 u124 124),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2490 49),Z7207,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3998,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1138,(R Z5068 u78 78),Z1138,Z1138⟩,⟨Z1861,Z6034,Z1861,Z1861⟩,⟨(R (R Z2679 u120 120) u124 124),Z7402,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z500,Z4326,Z500,Z500⟩,⟨Z1290,Z5210,Z1290,Z1290⟩,⟨Z2051,Z6779,Z2051,Z2051⟩,⟨(R Z3076 u28 28),Z7598,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z823,Z4771,Z823,Z823⟩,⟨Z1495,Z5446,Z1495,Z1495⟩,⟨(R u43 Z2252 43),Z6974,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3715,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1024 92),Z4937,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R (R Z1646 u16 16) u28 28),Z5693,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2514 113),Z7258,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4084,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1186 87),(R Z5094 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1889,(R Z6246 u16 16),Z1889,Z1889⟩,⟨(R u126 (R u118 Z2778 118) 126),Z7435,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4444,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1325,Z5253,Z1325,Z1325⟩,⟨(R u56 Z2068 56),Z6820,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3317,Z7652,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z4808,Z883,Z883⟩,⟨Z1522,Z5475,Z1522,Z1522⟩,⟨(R u109 Z2314 109),Z7016,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z263,Z3764,Z263,Z263⟩,⟨(R Z1064 u23 23),Z4981,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1749,Z5753,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z7301 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z397,(R Z4151 u78 78),Z397,Z397⟩,⟨Z1213,(R (R Z5135 u78 78) u124 124),Z1213,Z1213⟩,⟨Z1965,Z6438,Z1965,Z1965⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7474,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u92 Z603 92),Z4514,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1348 92),Z5298,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2101 u120 120),Z6864,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3372,Z7700,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨Z927,Z4861,Z927,Z927⟩,⟨(R u126 Z1554 126),Z5598,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7173 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z296,Z3848,Z296,Z296⟩,⟨Z1109,Z5016,Z1109,Z1109⟩,⟨(R u43 Z1793 43),Z5790,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2605 113),(R Z7344 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4244 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1239,(R Z5160 u78 78),Z1239,Z1239⟩,⟨Z2003,Z6722,Z2003,Z2003⟩,⟨(R Z2968 u62 62),Z7533,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z679,Z4571,Z679,Z679⟩,⟨(R u92 Z1391 92),Z5347,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2202,(R Z6919 u16 16),Z2202,Z2202⟩,⟨Z3412,Z7798,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z774 u111 111),(R Z4752 u78 78),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1470,Z5385,Z1470,Z1470⟩,⟨(R u107 Z2240 107),Z6951,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z186,Z3677,Z186,Z186⟩,⟨Z996,(R Z4912 u78 78),Z996,Z996⟩,⟨(R u87 Z1612 87),Z5657,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2495 49),Z7219,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,⟨Z1142,(R Z5076 u78 78),Z1142,Z1142⟩,⟨Z1869,Z6054,Z1869,Z1869⟩,⟨(R u49 Z2700 49),Z7414,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4348,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1302,(R Z5219 u124 124),Z1302,Z1302⟩,⟨(R u56 Z2055 56),Z6787,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 (R u118 Z3204 118) 126),Z7603,(R u126 (R u118 Z3204 118) 126),(R u126 (R u118 Z3204 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z827 u78 78),Z4787,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1503,(R Z5451 u124 124),Z1503,Z1503⟩,⟨(R u107 Z2273 107),Z6980,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1028,Z4946,Z1028,Z1028⟩,⟨(R u92 Z1657 92),Z5709,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2518 113),Z7265,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z383,(R Z4111 u124 124),Z383,Z383⟩,⟨(R u87 Z1190 87),(R (R Z5099 u78 78) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 Z1899 45),Z6298,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u56 Z2790 56),Z7442,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4458 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1329 u28 28),Z5263,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2079,Z6824,Z2079,Z2079⟩,⟨Z3321,Z7657,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z898,Z4828,Z898,Z898⟩,⟨Z1530,(R Z5485 u124 124),Z1530,Z1530⟩,⟨(R u109 Z2324 109),Z7022,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z268,Z3773,Z268,Z268⟩,⟨(R u87 Z1070 87),Z4986,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1768,(R Z5758 u124 124),Z1768,Z1768⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7309 u16 16),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z402,(R Z4172 u78 78),Z402,Z402⟩,⟨(R u56 Z1217 56),(R Z5142 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u118 Z1972 118),Z6470,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u56 (R Z2863 u54 54) 56),Z7492,(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4542 u124 124),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1358,Z5315,Z1358,Z1358⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3380,Z7718,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z159,Z3620,Z159,Z159⟩,⟨Z933,Z4868,Z933,Z933⟩,⟨(R Z1566 u78 78),Z5608,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7182 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨Z1122,(R Z5033 u124 124),Z1122,Z1122⟩,⟨(R u107 Z1819 107),(R Z5825 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,(R Z7362 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z471,Z4272,Z471,Z471⟩,⟨Z1254,(R Z5167 u78 78),Z1254,Z1254⟩,⟨Z2018,(R Z6732 u16 16),Z2018,Z2018⟩,⟨(R u126 Z2989 126),Z7547,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4612 u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1441 92),Z5355,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2206,(R Z6926 u16 16),Z2206,Z2206⟩,Z3420⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32046 ok32046)
