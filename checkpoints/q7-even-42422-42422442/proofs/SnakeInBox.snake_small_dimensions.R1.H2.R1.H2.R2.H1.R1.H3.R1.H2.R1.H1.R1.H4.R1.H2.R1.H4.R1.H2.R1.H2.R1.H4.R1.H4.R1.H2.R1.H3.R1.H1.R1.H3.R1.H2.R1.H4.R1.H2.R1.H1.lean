import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s31605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939269144) (lf 1153055660998295662) (lf 57349)) (node (lf 1892519) (lf 1008900880973791256) (lf 1892519) (lf 1892519)) (node (lf 12322920488879339946054) (lf 1144024264971190324) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980549861) (lf 103364831641620) (lf 16980549861) (lf 16980549861))) (node (node (lf 109960357789828) (lf 1135014319085289502) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040468651) (lf 123151745089564) (lf 16040468651) (lf 16040468651)) (node (lf 1843417) (lf 9298167936022699835476) (lf 1843417) (lf 1843417)) (node (lf 17249067261) (lf 103365234393126) (lf 17249067261) (lf 17249067261))) (node (node (lf 1187857) (lf 1135020368882270286) (lf 1187857) (lf 1187857)) (node (lf 105016045559979) (lf 774706000816341022) (lf 105016045559979) (lf 105016045559979)) (node (lf 942181) (lf 846766899026231304) (lf 942181) (lf 942181)) (node (lf 3260715) (lf 9002803831672416895012) (lf 3260715) (lf 3260715))) (node (node (lf 1946378259) (lf 7600896307069098344464) (lf 1946378259) (lf 1946378259)) (node (lf 7822338331541218279556) (lf 116553870213160) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846266603) (lf 6272631652368769122316) (lf 16846266603) (lf 16846266603)) (node (lf 3309923) (lf 8707664940288851722288) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1335435) (lf 10939170844) (lf 1335435) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 1008908577555300376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728707) (lf 927843783054721082) (lf 1728707) (lf 1728707)) (node (lf 8389615731) (lf 6494019607249497178132) (lf 8389615731) (lf 8389615731))) (node (node (lf 1155085) (lf 10939269172) (lf 1155085) (lf 1155085)) (node (lf 855780697633505422) (lf 112155286732828) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1826971) (lf 1728672) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 11812470832) (lf 3547567) (lf 3547567))) (node (node (lf 6493974569610265067656) (lf 79169132363792) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 138551150198956) (lf 7822257243650597011486) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990851) (lf 96766150443016) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 130852890460196) (lf 3375425) (lf 3375425))) (node (node (lf 10478164980977407000588) (lf 9371864802941729341456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12101460469257547055112) (lf 1144052852273938472) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 110016824868412175078228012) (lf 8707628891700623392780) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3252619) (lf 9002893910262034235440) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 113262784528412) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1135019264605519896) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406036) (lf 918844280247222336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436586065756252) (lf 1153019371074240532) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 95117487743109) (lf 107214866481210) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686289) (lf 116553870213148) (lf 11879686289) (lf 11879686289)) (node (lf 8389369933) (lf 122608164421682) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 17181409440) (lf 3522833) (lf 3522833))) (node (node (lf 15944596496389) (lf 1008885487810871312) (lf 15944596496389) (lf 15944596496389)) (node (lf 140200551866527) (lf 9298086841542593069086) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638241477) (lf 129751499767816) (lf 15638241477) (lf 15638241477)) (node (lf 3539273) (lf 855787294433984550) (lf 3539273) (lf 3539273))) (node (node (lf 123156108132496) (lf 109955994845208) (lf 123156108132496) (lf 123156108132496)) (node (lf 1044953874296242312) (lf 1144008871808335916) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960527) (lf 8707745985290935238668) (lf 7449960527) (lf 7449960527)) (node (lf 3539327) (lf 8707746006181656166450) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13355786375) (lf 107212987432990) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511117) (lf 86865713807388) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728711) (lf 1144030862041055296) (lf 1728711) (lf 1728711)) (node (lf 9445872513899808129212) (lf 1153051256911921172) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 9961593097067841052682) (lf 116559171977280) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1387172460461703188) (lf 1135020364117164060) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2089183) (lf 6493920521460625080328) (lf 2089183) (lf 2089183)) (node (lf 3473695) (lf 140753327358060) (lf 3473695) (lf 3473695))) (node (node (lf 2080579607) (lf 954842291477217296) (lf 2080579607) (lf 2080579607)) (node (lf 1663171) (lf 1144008871808172072) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 8559955859918876213260) (lf 16040911047) (lf 16040911047)) (node (lf 3473749) (lf 12617859114) (lf 3473749) (lf 3473749))) (node (node (lf 88253503491431971867082756) (lf 1008893184392282136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344827939107644646129676) (lf 102258876825652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 202317388120112) (lf 90169483231246) (lf 202317388120112) (lf 202317388120112)) (node (lf 878304191582781456) (lf 140753327587436) (lf 878304191582781456) (lf 878304191582781456))))) (node (node (node (node (lf 90119) (lf 116561319460888) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 4295393304) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644899552838074382) (lf 954876376337989684) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135041812513980628) (lf 1062937482922655764) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2885787659) (lf 94568939094056) (lf 2885787659) (lf 2885787659)) (node (lf 12819243151) (lf 837764092583575580) (lf 12819243151) (lf 12819243151)) (node (lf 761883) (lf 14161084424) (lf 761883) (lf 761883)) (node (lf 141304291885280) (lf 140748629737510) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 26939175837705) (lf 1135023667417153620) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916399648923) (lf 8264916051025648255006) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 1153011673687425032) (lf 1892581) (lf 1892581)) (node (lf 3195187) (lf 8707664933691781955620) (lf 3195187) (lf 3195187))) (node (node (lf 2080595979) (lf 9371783738148436525072) (lf 2080595979) (lf 2080595979)) (node (lf 1630279) (lf 954873077803057192) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 90169349013516) (lf 16040943819) (lf 16040943819)) (node (lf 3178861) (lf 882808892869345328) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7158066364012550996100) (lf 102259078152220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 112155286831128) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610133) (lf 1144016568389730362) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980599027) (lf 6567833605142233874452) (lf 16980599027) (lf 16980599027))) (node (node (lf 42333143965709) (lf 113262784528436) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176731336846) (lf 138546787024924) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 2056395) (lf 950356289404665892) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 140749300826160) (lf 3178765) (lf 3178765))) (node (node (lf 792721505079361672) (lf 1134986279256260624) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16912982188) (lf 900806791725056030) (lf 16912982188) (lf 16912982188)) (node (lf 7315726437) (lf 1153018270757289992) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 9003074047650059616292) (lf 3506497) (lf 3506497))) (node (node (lf 10551960982613777399830) (lf 8265096187314162008080) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595147973) (lf 1144008871808237612) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590605) (lf 7231916387398939181068) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375485) (lf 130853695766576) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074117765) (lf 123158389325852) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 1135020364117164056) (lf 103915728511147) (lf 103915728511147)) (node (lf 729159) (lf 1135017065582231616) (lf 729159) (lf 729159)) (node (lf 141304224768189) (lf 1044938477575929876) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 774698310208405636) (lf 954865381221548067) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11289668610479358230546) (lf 927851479636181020) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 15101305037) (lf 15570985064) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 140750240350270) (lf 3424537) (lf 3424537))) (node (node (lf 29139004465157) (lf 6346391609265000529936) (lf 29139004465157) (lf 29139004465157)) (node (lf 17114325151) (lf 9298167906335885885470) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 8781695088973470040072) (lf 15906676901) (lf 15906676901)) (node (lf 3391821) (lf 17181229094) (lf 3391821) (lf 3391821))) (node (node (lf 15033704592) (lf 123151744991256) (lf 15033704592) (lf 15033704592)) (node (lf 13893214411) (lf 9371846803936382615596) (lf 13893214411) (lf 13893214411)) (node (lf 17114718443) (lf 8707908114877520871436) (lf 17114718443) (lf 17114718443)) (node (lf 79167186239504) (lf 1153055656971763762) (lf 79167186239504) (lf 79167186239504)))) (node (node (node (lf 7305658333200028598407) (lf 918841536971112478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 954849988058529820) (lf 130304812884133) (lf 130304812884133)) (node (lf 999917878626533526) (lf 8265096218100487585864) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 14093884496544902529118) (lf 765702107344224292) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9731956871) (lf 138549404860480) (lf 9731956871) (lf 9731956871)) (node (lf 1564839) (lf 1135030259721961500) (lf 1564839) (lf 1564839)) (node (lf 1585320401457348696) (lf 8707529810309797806088) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227941) (lf 91270471270436) (lf 3227941) (lf 3227941))) (node (node (lf 10671546515) (lf 774698305040252944) (lf 10671546515) (lf 10671546515)) (node (lf 46734143692805) (lf 113254932578344) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908841) (lf 747685508469276684) (lf 1908841) (lf 1908841)) (node (lf 3391835) (lf 8707746001783609655338) (lf 3391835) (lf 3391835))) (node (node (lf 88255274414894044026257412) (lf 102258474024984) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130306960629957) (lf 1135009369000722484) (lf 130306960629957) (lf 130306960629957)) (node (lf 1126034063570387122) (lf 1153018271159943182) (lf 1126034063570387122) (lf 1126034063570387122)) (node (lf 1135014318145765392) (lf 17181474884) (lf 1135014318145765392) (lf 1135014318145765392))))) (node (node (node (node (lf 1204357) (lf 138551552344088) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 123151745187864) (lf 57727649128485) (lf 57727649128485)) (node (lf 999912930287337614) (lf 1008922871206674484) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2105589) (lf 6493992585651732906004) (lf 2105589) (lf 2105589))) (node (node (lf 9597722763) (lf 139651063988264) (lf 9597722763) (lf 9597722763)) (node (lf 11476983951) (lf 927836086473162780) (lf 11476983951) (lf 11476983951)) (node (lf 104576584825608356753915930) (lf 1004392886252634124) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3219847) (lf 11409817642) (lf 3219847) (lf 3219847))) (node (node (lf 79724190736521) (lf 1144037463741677664) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010609527555859234970) (lf 86865713987614) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 8707610875103090622472) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 1044938478649671716) (lf 3424565) (lf 3424565))) (node (node (lf 12550660251) (lf 954842291477413904) (lf 12550660251) (lf 12550660251)) (node (lf 15503794375) (lf 1144026463994478632) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 6494001588452941152268) (lf 1941613) (lf 1941613)) (node (lf 3375473) (lf 1071960077219250224) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630585349) (lf 4496818204) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 138546787123224) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102762974726248130400632852) (lf 9371864826031473524794) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114816747) (lf 8560081965106489327636) (lf 17114816747) (lf 17114816747))) (node (node (lf 80999653353768227677749252) (lf 123158389325876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703017) (lf 918836583665713180) (lf 3288703017) (lf 3288703017)) (node (lf 1810525) (lf 14966620196) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 140749435043890) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 774698303697944592) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956063) (lf 1008893184392560670) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852630117) (lf 12617580552) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 8707628905994274553894) (lf 3195205) (lf 3195205))) (node (node (lf 105014032031887) (lf 9371954874934276915216) (lf 105014032031887) (lf 105014032031887)) (node (lf 119310502109321) (lf 8264979109117012951084) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135037413930598604) (lf 9002803818478277361676) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3473789) (lf 9003074054247129382960) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221798021) (lf 138551552344092) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1144030862041055256) (lf 95119232770189) (lf 95119232770189)) (node (lf 679959) (lf 1008918473160097856) (lf 679959) (lf 679959)) (node (lf 141304224653501) (lf 8707745989688981749780) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 918828891648401540) (lf 1135014320964337722) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 1144024264971190300) (lf 12550824083) (lf 12550824083)) (node (lf 16980353229) (lf 720652915320127496) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 15570567272) (lf 3391773) (lf 3391773))) (node (node (lf 83418980840616371454885892) (lf 7526983229984559317008) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 175926223028272) (lf 837764092583575592) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041038983332) (lf 1153055654153191432) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408207) (lf 846773498377797674) (lf 3408207) (lf 3408207))) (node (node (lf 417827) (lf 774706000279355416) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 9371864818334892130348) (lf 13893197963) (lf 13893197963)) (node (lf 1144045712696983758) (lf 1153051256375050252) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 711647908310794256) (lf 140750240579646) (lf 711647908310794256) (lf 711647908310794256)))) (node (node (node (lf 40133852274697) (lf 954870333990141982) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709976289488486564) (lf 94560953106460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973385241) (lf 8265096220299510841420) (lf 5973385241) (lf 5973385241)) (node (lf 115457101795695841518534718) (lf 855774099891798052) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 13892722831) (lf 954873085252239432) (lf 13892722831) (lf 13892722831)) (node (lf 104465551376534) (lf 86864908582942) (lf 104465551376534) (lf 104465551376534)) (node (lf 141302345441441) (lf 792721504474628104) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227943) (lf 6494019616045590200356) (lf 3227943) (lf 3227943))) (node (node (lf 1237127) (lf 79169132593168) (lf 1237127) (lf 1237127)) (node (lf 117111747322053) (lf 139646432870440) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257865) (lf 103364831576076) (lf 15638257865) (lf 15638257865)) (node (lf 3408225) (lf 1153049059365027882) (lf 3408225) (lf 3408225))) (node (node (lf 125355399856260) (lf 123151745089560) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097464516) (lf 113254932676660) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 64329148440629) (lf 129751902421006) (lf 64329148440629) (lf 64329148440629)) (node (lf 13086457880) (lf 129757942218856) (lf 13086457880) (lf 13086457880))))) (node (node (node (node (lf 1204359) (lf 139651063988248) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 900822184887795736) (lf 1400875) (lf 1400875)) (node (lf 696403) (lf 1144037459110920244) (lf 696403) (lf 696403)) (node (lf 2105561) (lf 1153011674492731412) (lf 2105561) (lf 2105561))) (node (node (lf 11476787339) (lf 1144021519279570988) (lf 11476787339) (lf 11476787339)) (node (lf 12819161231) (lf 1144008871808172060) (lf 12819161231) (lf 12819161231)) (node (lf 2056413) (lf 12617777235) (lf 2056413) (lf 2056413)) (node (lf 3318163) (lf 140748898172970) (lf 3318163) (lf 3318163))) (node (node (lf 88520417976457) (lf 711647907975200784) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224218816401005428890) (lf 1144001175226843166) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892515) (lf 93467615510536) (lf 1892515) (lf 1892515)) (node (lf 3162431) (lf 107763145932836) (lf 3162431) (lf 3162431))) (node (node (lf 1279038238836817932) (lf 7822320286348798918672) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8486430125394151096454) (lf 1008922871206674472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501005) (lf 6567806579146423091212) (lf 8389501005) (lf 8389501005)) (node (lf 3506545) (lf 8707718983484380266544) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2483200005) (lf 109964249595932) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416811) (lf 1135017065582231576) (lf 59926672416811) (lf 59926672416811)) (node (lf 134705007206549) (lf 9371900854828492554298) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372081034555501134010) (lf 1153018271562596372) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 81000834017453136398098436) (lf 139651063988276) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 35737416572945) (lf 1144016568389681180) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510321693) (lf 14161362986) (lf 6510321693) (lf 6510321693)) (node (lf 3375377) (lf 127555966599272) (lf 3375377) (lf 3375377))) (node (node (lf 1220629) (lf 900799095143366672) (lf 1220629) (lf 1220629)) (node (lf 12819325087) (lf 9298059819944828796958) (lf 12819325087) (lf 12819325087)) (node (lf 7852564517) (lf 104462731952136) (lf 7852564517) (lf 7852564517)) (node (lf 3375433) (lf 8560081975002093977638) (lf 3375433) (lf 3375433))) (node (node (lf 8191210140627843072142) (lf 94560953008152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 972888033719779464) (lf 927836086473326636) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9298226494919463764140) (lf 855787292689154060) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3383707) (lf 12617924658) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617368583) (lf 878296495940796446) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 86864103194652) (lf 130303739125901) (lf 130303739125901)) (node (lf 974871) (lf 1008919572671742016) (lf 974871) (lf 974871)) (node (lf 139104127525053) (lf 134150351650836) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 43432789794827) (lf 112155286831139) (lf 43432789794827) (lf 43432789794827)) (node (lf 29140480991253) (lf 1135019264605519900) (lf 29140480991253) (lf 29140480991253)) (node (lf 1040479) (lf 8707493781512778776584) (lf 1040479) (lf 1040479)) (node (lf 3522845) (lf 2097312) (lf 3522845) (lf 3522845))) (node (node (lf 116558232961156) (lf 774698303698042896) (lf 116558232961156) (lf 116558232961156)) (node (lf 565315) (lf 927836086473162792) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 6051198665889813790732) (lf 7449927719) (lf 7449927719)) (node (lf 3539279) (lf 9002803834970951778346) (lf 3539279) (lf 3539279))) (node (node (lf 1466531) (lf 900806791724777496) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 9371900847131911159852) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315726385) (lf 738678309348737038) (lf 7315726385) (lf 7315726385)) (node (lf 89619861766160) (lf 15973449838) (lf 89619861766160) (lf 89619861766160)))) (node (node (node (lf 110510650499207) (lf 1008913529518686238) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709976289488437388) (lf 109955994943516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101272277) (lf 9371954907919625748556) (lf 15101272277) (lf 15101272277)) (node (lf 1153061709118554334) (lf 1071946882005975076) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 113810124955783) (lf 1135019269370642508) (lf 113810124955783) (lf 113810124955783)) (node (lf 11585104751532957843482) (lf 954849988058611742) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214564941984) (lf 1062937482117349384) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424553) (lf 846773497975144484) (lf 3424553) (lf 3424553))) (node (node (lf 1261056275853262856) (lf 1008885487811067920) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 117111478853765) (lf 1135009369000722472) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449976939) (lf 1062937482385784844) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 1153055656434892842) (lf 3514795) (lf 3514795))) (node (node (lf 10847144904496058220550) (lf 837764092583575576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854107422429315212) (lf 139646432968756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724904574675183108148) (lf 738678309751390228) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 4496719896) (lf 17181802604) (lf 4496719896) (lf 4496719896)))))) (node (node (node (node (node (lf 90117) (lf 13086752792) (lf 90117) (lf 90117)) (node (lf 26940786663461) (lf 1135001672419213336) (lf 26940786663461) (lf 26940786663461)) (node (lf 12322848423038629232654) (lf 954875276826345524) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980549845) (lf 855771900063236116) (lf 16980549845) (lf 16980549845))) (node (node (lf 109960827576454) (lf 1144001175226703902) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819243175) (lf 138546786926620) (lf 12819243175) (lf 12819243175)) (node (lf 1777865) (lf 9371954912317672259668) (lf 1777865) (lf 1777865)) (node (lf 141304359002337) (lf 11141382182) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 9346855575561) (lf 1144027568137027662) (lf 9346855575561) (lf 9346855575561)) (node (lf 105016045559963) (lf 6862963501421172195358) (lf 105016045559963) (lf 105016045559963)) (node (lf 827459) (lf 90169080578056) (lf 827459) (lf 827459)) (node (lf 3309867) (lf 1153018272636338212) (lf 3309867) (lf 3309867))) (node (node (lf 1946378251) (lf 7822257235954015617040) (lf 1946378251) (lf 1946378251)) (node (lf 8412634141899923931268) (lf 123151745286184) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 6493992581253686394892) (lf 15906726091) (lf 15906726091)) (node (lf 3342691) (lf 8781451916583824146480) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1597579) (lf 13086654492) (lf 1597579) (lf 1597579)) (node (lf 10994736881380117200906) (lf 1135009369000722456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1990867) (lf 954865381221597242) (lf 1990867) (lf 1990867)) (node (lf 8389615675) (lf 846770198366470164) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944059559947) (lf 4496818228) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176731369638) (lf 113254932578332) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728715) (lf 1826976) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 1044931881311469616) (lf 3178761) (lf 3178761))) (node (node (lf 792713258540826760) (lf 918813493921251344) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16912982202) (lf 8264979101420431556638) (lf 16912982202) (lf 16912982202)) (node (lf 1990819) (lf 8560081958509419560968) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 134151425392676) (lf 3408193) (lf 3408193))) (node (node (lf 1279072873654419468) (lf 7822347307946563190800) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12101532526851584983048) (lf 94562295382060) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 139104127639757) (lf 9002776796880513089548) (lf 139104127639757) (lf 139104127639757)) (node (lf 3449251) (lf 1153029268558086192) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 116559171977244) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 1144026463994478616) (lf 59926672416805) (lf 59926672416805)) (node (lf 9002984002601856041108) (lf 927851479636181056) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436586065690716) (lf 855787293226024980) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 112709673787525) (lf 900827140340645946) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879678096) (lf 123151745286172) (lf 11879678096) (lf 11879678096)) (node (lf 6241755165) (lf 14161428530) (lf 6241755165) (lf 6241755165)) (node (lf 3293461) (lf 12751994942) (lf 3293461) (lf 3293461))) (node (node (lf 29139004497941) (lf 1134986279256293392) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564831) (lf 8265096195010743402526) (lf 1564831) (lf 1564831)) (node (lf 15638241445) (lf 130851011411976) (lf 15638241445) (lf 15638241445)) (node (lf 3244363) (lf 12617826342) (lf 3244363) (lf 3244363))) (node (node (lf 15033704606) (lf 112155286536216) (lf 15033704606) (lf 15033704606)) (node (lf 1663051) (lf 7527172396562072010796) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 1153029266142167052) (lf 8523735143) (lf 8523735143)) (node (lf 107214866432035) (lf 134152364916786) (lf 107214866432035) (lf 107214866432035)))) (node (node (node (lf 10134610055) (lf 900827138461597726) (lf 10134610055) (lf 10134610055)) (node (lf 130304812916909) (lf 900806791724777500) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728663) (lf 1135030259721961536) (lf 1728663) (lf 1728663)) (node (lf 9335178535360133824700) (lf 1153052356423565332) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 87420906365067) (lf 116561319460928) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564851) (lf 1008922871206674460) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 846758102933078024) (lf 1826975) (lf 1826975)) (node (lf 3490079) (lf 140753864228980) (lf 3490079) (lf 3490079))) (node (node (lf 1677910023) (lf 1008885487810969616) (lf 1677910023) (lf 1677910023)) (node (lf 1613893) (lf 102258474123304) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 8707529812508821061644) (lf 16040911015) (lf 16040911015)) (node (lf 3490133) (lf 1062952877561839658) (lf 3490133) (lf 3490133))) (node (node (lf 88255274414894044227608610) (lf 1134993975837704216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 130305886871749) (lf 918836583665713204) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679219) (lf 1153011674090078222) (lf 7852679219) (lf 7852679219)) (node (lf 89619861864464) (lf 140753461805166) (lf 89619861864464) (lf 89619861864464))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745048600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 112155286732824) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532717199) (lf 1008919572671742004) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523800691) (lf 1071944682177413140) (lf 8523800691) (lf 8523800691))) (node (node (lf 5033271307) (lf 107213926793256) (lf 5033271307) (lf 5033271307)) (node (lf 16040583345) (lf 94562295316508) (lf 16040583345) (lf 16040583345)) (node (lf 1007691) (lf 14966390792) (lf 1007691) (lf 1007691)) (node (lf 3162371) (lf 801734202898137130) (lf 3162371) (lf 3162371))) (node (node (lf 1225005488064806924) (lf 1144030866671910996) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 138001394393267) (lf 9297933719155262193694) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 6494001586253917896712) (lf 1925349) (lf 1925349)) (node (lf 3227955) (lf 1153019372147982372) (lf 3227955) (lf 3227955))) (node (node (lf 3959676955) (lf 900799095143661584) (lf 3959676955) (lf 3959676955)) (node (lf 5302198343) (lf 1144024264971190312) (lf 5302198343) (lf 5302198343)) (node (lf 16040943787) (lf 8707601870102859120652) (lf 16040943787) (lf 16040943787)) (node (lf 3244397) (lf 12617908272) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1089541) (lf 107214866432028) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 113254932676632) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135043605) (lf 8265042167208377647162) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 846773496901402644) (lf 16980599019) (lf 16980599019))) (node (node (lf 42334217707533) (lf 116553870114851) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176328683662) (lf 139646432870428) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1663131) (lf 116011094540324) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 103366039699506) (lf 3195149) (lf 3195149))) (node (node (lf 3422724115) (lf 1143993478645219344) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 918821190502973470) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 97865662087176) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 1153051257985663012) (lf 3522881) (lf 3522881))) (node (node (lf 10551960982613777399822) (lf 9298113855443775946768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 110514274869385) (lf 837764092986343468) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 96766418878476) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391869) (lf 17181311024) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221601413) (lf 138546786885660) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1144027563506122776) (lf 97318390292621) (lf 97318390292621)) (node (lf 974937) (lf 1144024264971190336) (lf 974937) (lf 974937)) (node (lf 139105067180221) (lf 1062952876085444628) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 918813498284261508) (lf 954865381221621818) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11289920815357093109794) (lf 954873077803057180) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 16980386013) (lf 15571083368) (lf 16980386013) (lf 16980386013)) (node (lf 3490073) (lf 13154648132) (lf 3490073) (lf 3490073))) (node (node (lf 46731190509573) (lf 711647909451644944) (lf 46731190509573) (lf 46731190509573)) (node (lf 175926223028272) (lf 9371954882630858309662) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547845) (lf 1153049057083326472) (lf 16443547845) (lf 16443547845)) (node (lf 3457357) (lf 8781695105466144456742) (lf 3457357) (lf 3457357))) (node (node (lf 303139) (lf 138546786828312) (lf 303139) (lf 303139)) (node (lf 15772262603) (lf 7822338316140471222316) (lf 15772262603) (lf 15772262603)) (node (lf 16040943823) (lf 9003056020057410568204) (lf 16040943823) (lf 16040943823)) (node (lf 89619861569552) (lf 12752224318) (lf 89619861569552) (lf 89619861569552)))) (node (node (node (lf 1122313) (lf 927848736225869854) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1008893184392282140) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 9371954905720602493000) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 792723705108496420) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 113809185431687) (lf 138551552344128) (lf 113809185431687) (lf 113809185431687)) (node (lf 1564823) (lf 1144037459110920220) (lf 1564823) (lf 1564823)) (node (lf 193520556818524) (lf 1153002877594271752) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309861) (lf 8560036937906308562980) (lf 3309861) (lf 3309861))) (node (node (lf 1237139) (lf 9297933711458680799248) (lf 1237139) (lf 1237139)) (node (lf 97926681079912863791333380) (lf 116553870114856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258185) (lf 765699906978791436) (lf 7047258185) (lf 7047258185)) (node (lf 3490139) (lf 1153029268155433002) (lf 3490139) (lf 3490139))) (node (node (lf 94569074278532) (lf 4295295000) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793800333) (lf 1144016568389681204) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 12617629710) (lf 2007157) (lf 2007157)) (node (lf 1144003925214478352) (lf 9003074065242245660740) (lf 1144003925214478352) (lf 1144003925214478352))))) (node (node (node (node (lf 1335429) (lf 139646432731160) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 138546787024920) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998050958) (lf 1135023662652096564) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007273) (lf 846766899831537684) (lf 2007273) (lf 2007273))) (node (node (lf 10403029131) (lf 94568939257900) (lf 10403029131) (lf 10403029131)) (node (lf 16040419495) (lf 954857684640038940) (lf 16040419495) (lf 16040419495)) (node (lf 1827037) (lf 14161182740) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 1044928582776586282) (lf 3227907) (lf 3227907))) (node (node (lf 88520417992845) (lf 1144052854756982908) (lf 88520417992845) (lf 88520417992845)) (node (lf 9224227824150620029098) (lf 954849988058710046) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 8781397851398063046664) (lf 1925351) (lf 1925351)) (node (lf 3522869) (lf 1062952877159186468) (lf 3522869) (lf 3522869))) (node (node (lf 12550627475) (lf 1008885487811166224) (lf 12550627475) (lf 12550627475)) (node (lf 13490512007) (lf 954876376337989672) (lf 13490512007) (lf 13490512007)) (node (lf 8389501035) (lf 91268860657676) (lf 8389501035) (lf 8389501035)) (node (lf 3408241) (lf 1098981674983522352) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409392645) (lf 13086752796) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 139646432968728) (lf 1417261) (lf 1417261)) (node (lf 102762974726246480931749908) (lf 8265069188806141919290) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114816699) (lf 8707655917696434176020) (lf 17114816699) (lf 17114816699))) (node (node (lf 81000834017446539126980612) (lf 139646432870435) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 954865381221548060) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510321749) (lf 1062965521542905892) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 104466222415934) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 79168327090192) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705567) (lf 1134993975837982750) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693637) (lf 1044938476770623496) (lf 7315693637) (lf 7315693637)) (node (lf 3227973) (lf 6567833615037838524454) (lf 3227973) (lf 3227973))) (node (node (lf 8191075032088930599054) (lf 9372080975723843518480) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595131529) (lf 9297996777246626889772) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598572) (lf 1153018271025725452) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3506557) (lf 1153051258790969392) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7231862348606289805445) (lf 139648916504604) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 1135030259721961496) (lf 130303739125925) (lf 130303739125925)) (node (lf 778263) (lf 1135019264605519936) (lf 778263) (lf 778263)) (node (lf 141304224522429) (lf 1153029266679037972) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1171471) (lf 1144021520219095098) (lf 1171471) (lf 1171471)) (node (lf 16308986035) (lf 927853678659469340) (lf 16308986035) (lf 16308986035)) (node (lf 1135030266232471756) (lf 6272523563778688778248) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3440925) (lf 15839002732) (lf 3440925) (lf 3440925))) (node (node (lf 10000416900) (lf 7822131135164449013776) (lf 10000416900) (lf 10000416900)) (node (lf 175926223028272) (lf 94562295316520) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 720654015100207116) (lf 1892455) (lf 1892455)) (node (lf 3440975) (lf 7231916403891613597738) (lf 3440975) (lf 3440975))) (node (node (lf 1351843) (lf 86864908501016) (lf 1351843) (lf 1351843)) (node (lf 8634004080183119200394) (lf 9298086849239174463532) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976937) (lf 1153052355886694412) (lf 7449976937) (lf 7449976937)) (node (lf 711647910458277904) (lf 13154877508) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 40134926016521) (lf 1008893184392323102) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707655931444491223180) (lf 3489988636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510288969) (lf 9298113888429124780108) (lf 6510288969) (lf 6510288969)) (node (lf 141304358985967) (lf 11007164452) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10671480971) (lf 1144024269602144328) (lf 10671480971) (lf 10671480971)) (node (lf 1531963) (lf 837756396002148382) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942040) (lf 103364831543304) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260711) (lf 846770199440212004) (lf 3260711) (lf 3260711))) (node (node (lf 1261021641035644936) (lf 918813493921480720) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 125907840344261) (lf 102258876825640) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241481) (lf 882793497290637324) (lf 15638241481) (lf 15638241481)) (node (lf 3440993) (lf 9003074050948594499626) (lf 3440993) (lf 3440993))) (node (node (lf 1368103) (lf 138546786926616) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 116553870213172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727329300565) (lf 130851414065166) (lf 68727329300565) (lf 68727329300565)) (node (lf 89620801110040) (lf 130857453863016) (lf 89620801110040) (lf 89620801110040))))) (node (node (node (node (lf 1335431) (lf 89620801110044) (lf 1335431) (lf 1335431)) (node (lf 10994520700901422022666) (lf 918836583665713176) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 942163) (lf 1144052852273938484) (lf 942163) (lf 942163)) (node (lf 140753864818904) (lf 6494001592850987663380) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 13624270987) (lf 102265520603188) (lf 13624270987) (lf 13624270987)) (node (lf 16040583335) (lf 102258474123292) (lf 16040583335) (lf 16040583335)) (node (lf 1810587) (lf 14161510560) (lf 1810587) (lf 1810587)) (node (lf 3326211) (lf 801737501433020464) (lf 3326211) (lf 3326211))) (node (node (lf 97316510998665) (lf 79167521751056) (lf 97316510998665) (lf 97316510998665)) (node (lf 9224227823600260169882) (lf 837756396404949022) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 8707628889501600137224) (lf 1990891) (lf 1990891)) (node (lf 3211583) (lf 1153029267752779812) (lf 3211583) (lf 3211583))) (node (node (lf 10478164980977407000588) (lf 9298059812248247402512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1646665) (lf 1144030862041055272) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 846770197829599244) (lf 8389500973) (lf 8389500973)) (node (lf 3539313) (lf 8781505959779352690736) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4630683653) (lf 112155286593564) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 1144024264971190296) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470204565) (lf 9298167921729048674362) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 846774596413046804) (lf 2072701) (lf 2072701))) (node (node (lf 95117487743115) (lf 102258876825635) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477609) (lf 109955995140124) (lf 4362477609) (lf 4362477609)) (node (lf 6241820749) (lf 116011094638640) (lf 6241820749) (lf 6241820749)) (node (lf 3408145) (lf 129754989854828) (lf 3408145) (lf 3408145))) (node (node (lf 15944596496403) (lf 918813493921284112) (lf 15944596496403) (lf 15944596496403)) (node (lf 17114325179) (lf 7822338308443889827870) (lf 17114325179) (lf 17114325179)) (node (lf 6778560549) (lf 107761266884616) (lf 6778560549) (lf 6778560549)) (node (lf 3408201) (lf 8707655927592038826022) (lf 3408201) (lf 3408201))) (node (node (lf 8191210140077751713934) (lf 3489890328) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1044945627757707400) (lf 954857684640202796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413527748780) (lf 12617613324) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3408255) (lf 1044938479589195826) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9597689991) (lf 107212987334686) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511141) (lf 774706000279355420) (lf 103915728511141) (lf 103915728511141)) (node (lf 1777875) (lf 1135020364117164096) (lf 1777875) (lf 1777875)) (node (lf 9445872513900345131228) (lf 17181081620) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 43432789794823) (lf 112155286855744) (lf 43432789794823) (lf 43432789794823)) (node (lf 64324987412517) (lf 1144026463994478620) (lf 64324987412517) (lf 64324987412517)) (node (lf 778271) (lf 720654014831771656) (lf 778271) (lf 778271)) (node (lf 3359007) (lf 1062977066146562152) (lf 3359007) (lf 3359007))) (node (node (lf 14228299908) (lf 79168327188496) (lf 14228299908) (lf 14228299908)) (node (lf 614467) (lf 954857684640038952) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 6272559594774731063308) (lf 16040927463) (lf 16040927463)) (node (lf 3375445) (lf 1153018273038991402) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 918821190502694936) (lf 1351717) (lf 1351717)) (node (lf 12249124504285601153092) (lf 9298167914032467279916) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 202317522370664) (lf 792721504877281294) (lf 202317522370664) (lf 202317522370664)) (node (lf 107212047810576) (lf 2097340) (lf 107212047810576) (lf 107212047810576)))) (node (node (node (lf 110510650499205) (lf 1134993975837745182) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879669927) (lf 112155286634524) (lf 11879669927) (lf 11879669927)) (node (lf 14564368585) (lf 9372081008709192351820) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118423230) (lf 1098968479770247204) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 13892706439) (lf 1144026468625399884) (lf 13892706439) (lf 13892706439)) (node (lf 11585104749883086422042) (lf 1008893184392364062) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1153045214564909216) (lf 140748226887688) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162411) (lf 96768029491236) (lf 3162411) (lf 3162411))) (node (node (lf 1261056275853246472) (lf 1134986279256490000) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 125908377247941) (lf 1144016568389681192) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315742763) (lf 1071944681640542220) (lf 7315742763) (lf 7315742763)) (node (lf 3539297) (lf 846774598292095024) (lf 3539297) (lf 3539297))) (node (node (lf 10847144904496058220550) (lf 94562295316504) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062970472097415308) (lf 918844280247222324) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 112434676543674628493180980) (lf 765699907515662356) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 13086654488) (lf 17181818990) (lf 13086654488) (lf 13086654488)))))) (node (node (node (node (node (lf 155653) (lf 112163272884248) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 1144008871808172056) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920488879339945998) (lf 1008918473160097844) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443547861) (lf 10738630676) (lf 16443547861) (lf 16443547861))) (node (node (lf 109960827576452) (lf 1144001175226966046) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879637135) (lf 139646432772124) (lf 11879637135) (lf 11879637135)) (node (lf 761931) (lf 9372081013107238862932) (lf 761931) (lf 761931)) (node (lf 17249067233) (lf 1044926383753330726) (lf 17249067233) (lf 17249067233))) (node (node (lf 26939175854093) (lf 1008922875703066708) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001528627387) (lf 774706001621647390) (lf 138001528627387) (lf 138001528627387)) (node (lf 876647) (lf 8560027915313891016712) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 846774597486788644) (lf 3326251) (lf 3326251))) (node (node (lf 3959660571) (lf 8264979093723850162192) (lf 3959660571) (lf 3959660571)) (node (lf 8412670170696942895236) (lf 138546787123240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726059) (lf 6567779557548658819084) (lf 15906726059) (lf 15906726059)) (node (lf 3211625) (lf 9002812845468741419056) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1335443) (lf 102258473984028) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 1144016568389681176) (lf 12550774955) (lf 12550774955)) (node (lf 1728659) (lf 1008908577555349562) (lf 1728659) (lf 1728659)) (node (lf 8523833403) (lf 8707628896098669903892) (lf 8523833403) (lf 8523833403))) (node (node (lf 15944059559941) (lf 13086752820) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071953479747289230) (lf 116553870114844) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 2056403) (lf 134155385176180) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 1062946279820984368) (lf 3293449) (lf 3293449))) (node (node (lf 792721505079378060) (lf 954842291477086224) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 138551150198956) (lf 9297996769550045495326) (lf 138551150198956) (lf 138551150198956)) (node (lf 8929278100447367282850) (lf 8707655911099364409352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 17181212708) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 9298086833846011674640) (lf 1302559) (lf 1302559)) (node (lf 12101532535098123534344) (lf 1008900880973856812) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 139104127639725) (lf 6567833600744187363340) (lf 139104127639725) (lf 139104127639725)) (node (lf 3187075) (lf 127555160834096) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 116561319460892) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 954876376337989656) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002017000365523092) (lf 954873077803057216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585663037532) (lf 882808890990297108) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 112711552868493) (lf 918841538850160698) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 138546787123228) (lf 1466419) (lf 1466419)) (node (lf 8389369885) (lf 134155385405556) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 1062953976402378814) (lf 3375385) (lf 3375385))) (node (node (lf 46731190542357) (lf 1143993478645252112) (lf 46731190542357) (lf 46731190542357)) (node (lf 2089151) (lf 9298113863140357341214) (lf 2089151) (lf 2089151)) (node (lf 16443613413) (lf 134149546344456) (lf 16443613413) (lf 16443613413)) (node (lf 3342667) (lf 1098981674312433702) (lf 3342667) (lf 3342667))) (node (node (lf 123156108132496) (lf 113254932381720) (lf 123156108132496) (lf 123156108132496)) (node (lf 5302231115) (lf 8265042159511796252716) (lf 5302231115) (lf 5302231115)) (node (lf 7449927759) (lf 127552744914956) (lf 7449927759) (lf 7449927759)) (node (lf 89619861536784) (lf 17181327410) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 13355835527) (lf 918821190502735902) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 918821190502694940) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827015) (lf 1144037459110920256) (lf 1827015) (lf 1827015)) (node (lf 9445872510601273245884) (lf 1153055654958497812) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 113809185431691) (lf 123156241842240) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466535) (lf 1135023662652096540) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 81372987424776) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 6494001601647080685604) (lf 3522847) (lf 3522847))) (node (node (lf 2080563219) (lf 1134986279256391696) (lf 2080563219) (lf 2080563219)) (node (lf 46734412161093) (lf 4295393320) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 1153002877862707212) (lf 15503777959) (lf 15503777959)) (node (lf 3539285) (lf 1098981674580869162) (lf 3539285) (lf 3539285))) (node (node (lf 88255274378863047984037892) (lf 1144001175226662936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713566560397) (lf 954865381221548084) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 91268994875406) (lf 16443662515) (lf 16443662515)) (node (lf 107212047908880) (lf 140753864458356) (lf 107212047908880) (lf 107212047908880))))) (node (node (node (node (lf 1106053) (lf 123151745310744) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 113254932578328) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 1135020364117164084) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523800679) (lf 1098966279941685268) (lf 8523800679) (lf 8523800679))) (node (node (lf 2885804043) (lf 13086752808) (lf 2885804043) (lf 2885804043)) (node (lf 16040468623) (lf 900814488306286620) (lf 16040468623) (lf 16040468623)) (node (lf 614427) (lf 87970326142988) (lf 614427) (lf 614427)) (node (lf 3187075) (lf 103365502828586) (lf 3187075) (lf 3187075))) (node (node (lf 1225005488064806920) (lf 1135030262339436640) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 103916399583387) (lf 9371720695450234617886) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 91268592222216) (lf 1990885) (lf 1990885)) (node (lf 3277107) (lf 855787294299766820) (lf 3277107) (lf 3277107))) (node (node (lf 10671579283) (lf 918813493921579024) (lf 10671579283) (lf 10671579283)) (node (lf 6912860231) (lf 954875276826345512) (lf 6912860231) (lf 6912860231)) (node (lf 16846250155) (lf 9002749775282748817420) (lf 16846250155) (lf 16846250155)) (node (lf 3342701) (lf 1044938479454978096) (lf 3342701) (lf 3342701)))) (node (node (node (lf 872488965) (lf 4295254044) (lf 872488965) (lf 872488965)) (node (lf 12550758539) (lf 116553870213144) (lf 12550758539) (lf 12550758539)) (node (lf 102762974726248130400632900) (lf 7822338323837052616762) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980598971) (lf 7231916391796985692180) (lf 16980598971) (lf 16980598971))) (node (node (lf 24740957888517) (lf 116553870237748) (lf 24740957888517) (lf 24740957888517)) (node (lf 1450033) (lf 102258876825628) (lf 1450033) (lf 1450033)) (node (lf 2056347) (lf 122608164306980) (lf 2056347) (lf 2056347)) (node (lf 3244301) (lf 1062947379332612146) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 711647907975233552) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244511) (lf 927828389891932190) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047258181) (lf 8707664918298619166728) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 1153055656032239652) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777367054) (lf 9371900831738748370960) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595147913) (lf 7379535393577343860780) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307497500845) (lf 8560081960708442816524) (lf 130307497500845) (lf 130307497500845)) (node (lf 3416479) (lf 8707908134668730171440) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 138549404860444) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 1008922871206674456) (lf 130304007577771) (lf 130304007577771)) (node (lf 729111) (lf 927853678659469376) (lf 729111) (lf 729111)) (node (lf 141304224719085) (lf 1098981673104474132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 918828891648401546) (lf 954870335869190202) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11289920812058490978322) (lf 1008916274136809500) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14832804045) (lf 16376291444) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 1062957274937262148) (lf 3522841) (lf 3522841))) (node (node (lf 46732801187861) (lf 6862900443329807499280) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926223028272) (lf 9372080983420424912926) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547813) (lf 9003074032256896827400) (lf 16443547813) (lf 16443547813)) (node (lf 3490125) (lf 1153051258119880742) (lf 3490125) (lf 3490125))) (node (node (lf 319523) (lf 139646432673816) (lf 319523) (lf 319523)) (node (lf 13758980235) (lf 8265060173910305767468) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 1153049057351761932) (lf 17114718439) (lf 17114718439)) (node (lf 79169333723152) (lf 1044939579771912254) (lf 79169333723152) (lf 79169333723152)))) (node (node (node (lf 22541666164743) (lf 954849988058570782) (lf 22541666164743) (lf 22541666164743)) (node (lf 130304812884109) (lf 1134993975837704220) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510288981) (lf 9372081006510169096264) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544365527102) (lf 801730904363253796) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671497359) (lf 139648916504640) (lf 10671497359) (lf 10671497359)) (node (lf 1368215) (lf 1144052852273938460) (lf 1368215) (lf 1368215)) (node (lf 193520556818520) (lf 738678308946083848) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162407) (lf 8781397866791225835556) (lf 3162407) (lf 3162407))) (node (node (lf 10671546503) (lf 9371720687753653223440) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115941660810297348) (lf 123151745187880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047028777) (lf 792721504743063564) (lf 7047028777) (lf 7047028777)) (node (lf 3318163) (lf 17181261866) (lf 3318163) (lf 3318163))) (node (node (lf 125355869642914) (lf 112155286634520) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886822541) (lf 109955995140148) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329415253) (lf 140750105985038) (lf 68727329415253) (lf 68727329415253)) (node (lf 1144021517400522768) (lf 1153051260133146692) (lf 1144021517400522768) (lf 1144021517400522768))))) (node (node (node (node (lf 1597573) (lf 139648916504600) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 139646432870424) (lf 57727649128457) (lf 57727649128457)) (node (lf 1071978770998018190) (lf 1144030862041055284) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007257) (lf 90169885884436) (lf 2007257) (lf 2007257))) (node (node (lf 11476770955) (lf 107213926957100) (lf 11476770955) (lf 11476770955)) (node (lf 16040583339) (lf 1008900880973791260) (lf 16040583339) (lf 16040583339)) (node (lf 1810643) (lf 122606553661476) (lf 1810643) (lf 1810643)) (node (lf 3252619) (lf 1062942981286101034) (lf 3252619) (lf 3252619))) (node (node (lf 88520417992841) (lf 1144052856904466556) (lf 88520417992841) (lf 88520417992841)) (node (lf 9224227824150620029082) (lf 1008893184392462366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 1153012773199069192) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 1098981674178215972) (lf 3359035) (lf 3359035))) (node (node (lf 12550627467) (lf 1134986279256588304) (lf 12550627467) (lf 12550627467)) (node (lf 15503843527) (lf 1008919572671741992) (lf 15503843527) (lf 15503843527)) (node (lf 8389501029) (lf 8707610877302113878028) (lf 8389501029) (lf 8389501029)) (node (lf 3457393) (lf 140750106263600) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483134469) (lf 109955994902556) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 954873077803057176) (lf 26941055131685) (lf 26941055131685)) (node (lf 134704738771141) (lf 8265096210403906191418) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315707) (lf 8781442893991406600212) (lf 16846315707) (lf 16846315707))) (node (node (lf 81000834017453136398098442) (lf 139648916504628) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362477613) (lf 1008908577555300380) (lf 4362477613) (lf 4362477613)) (node (lf 6510321741) (lf 14161330214) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 107764757299268) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 837748699420655632) (lf 12013756563) (lf 12013756563)) (node (lf 1432213954964701214) (lf 1144001175226941470) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 7315693605) (lf 1071960074534895624) (lf 7315693605) (lf 7315693605)) (node (lf 3260741) (lf 846773498109362214) (lf 3260741) (lf 3260741))) (node (node (lf 8191210140627843104918) (lf 86863432089624) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906121) (lf 900814488306450476) (lf 128107668906121) (lf 128107668906121)) (node (lf 1067481769849749676) (lf 8560090967907697573900) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3539325) (lf 9003083061446384140336) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1006706695) (lf 139651063988252) (lf 1006706695) (lf 1006706695)) (node (lf 103915460059277) (lf 1144037459110920216) (lf 103915460059277) (lf 103915460059277)) (node (lf 974919) (lf 1144026463994478656) (lf 974919) (lf 974919)) (node (lf 139104664527037) (lf 129752305074196) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 43431850270727) (lf 109962102112320) (lf 43431850270727) (lf 43431850270727)) (node (lf 16308920467) (lf 954875276826345500) (lf 16308920467) (lf 16308920467)) (node (lf 794719) (lf 6493884492663606050824) (lf 794719) (lf 794719)) (node (lf 3473693) (lf 15973220462) (lf 3473693) (lf 3473693))) (node (node (lf 116558232961156) (lf 8264852992934283558928) (lf 116558232961156) (lf 116558232961156)) (node (lf 21475369008) (lf 900814488306286632) (lf 21475369008) (lf 21475369008)) (node (lf 7449944167) (lf 78074720927756) (lf 7449944167) (lf 7449944167)) (node (lf 3457359) (lf 8560081977201117233194) (lf 3457359) (lf 3457359))) (node (node (lf 1368227) (lf 837756396002066456) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 8265096202707324796972) (lf 1679437) (lf 1679437)) (node (lf 7449976881) (lf 1153055654421626892) (lf 7449976881) (lf 7449976881)) (node (lf 878288798419763216) (lf 15570796648) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 40134926082057) (lf 1008895937332641822) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486540) (lf 102258474024988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510288921) (lf 9371900864724097204300) (lf 6510288921) (lf 6510288921)) (node (lf 141304358985919) (lf 1044925284241702948) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 113810124955787) (lf 954875284275494988) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638576115755) (lf 86865713889310) (lf 34638576115755) (lf 34638576115755)) (node (lf 1013431976714764448) (lf 10738532360) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309863) (lf 8707628904894762926116) (lf 3309863) (lf 3309863))) (node (node (lf 10330573011789929414664) (lf 927820693310439440) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 112713432342661) (lf 954865381221548072) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108541542600) (lf 10738565132) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473761) (lf 1153051258388316202) (lf 3473761) (lf 3473761))) (node (node (lf 1324080283297005574) (lf 139646432772120) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1062962225558880396) (lf 123151745286196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727329300533) (lf 17181032462) (lf 68727329300533) (lf 68727329300533)) (node (lf 107212987154456) (lf 17181769832) (lf 107212987154456) (lf 107212987154456))))) (node (node (node (node (lf 1597575) (lf 107212987154460) (lf 1597575) (lf 1597575)) (node (lf 10994736881380184383522) (lf 927843783054671896) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 679955) (lf 900822184887844922) (lf 679955) (lf 679955)) (node (lf 2056315) (lf 846767999343181844) (lf 2056315) (lf 2056315))) (node (node (lf 11476885643) (lf 107214866432052) (lf 11476885643) (lf 11476885643)) (node (lf 16040386703) (lf 4295393308) (lf 16040386703) (lf 16040386703)) (node (lf 1827019) (lf 12617777247) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 103365905481776) (lf 3350935) (lf 3350935))) (node (node (lf 97317584773261) (lf 79168327057424) (lf 97317584773261) (lf 97317584773261)) (node (lf 139100906021037) (lf 7379535385880762466334) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925315) (lf 6567833598545164107784) (lf 1925315) (lf 1925315)) (node (lf 3244351) (lf 127554355527716) (lf 3244351) (lf 3244351))) (node (node (lf 1279072873654468628) (lf 9371846788543219826704) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 57729259970569) (lf 1135030259721961512) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 7231889365801174908940) (lf 7315497005) (lf 7315497005)) (node (lf 3277173) (lf 1153025970023153712) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4630814725) (lf 112155286855708) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 954875276826345496) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002018649834406084) (lf 9371954898024021098554) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14020088513050675347548) (lf 97866467393556) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 112709673787531) (lf 102265520652346) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288670225) (lf 112155286831132) (lf 3288670225) (lf 3288670225)) (node (lf 8389369941) (lf 122608164405296) (lf 8389369941) (lf 8389369941)) (node (lf 3440913) (lf 130854501482606) (lf 3440913) (lf 3440913))) (node (node (lf 29139004465171) (lf 927820693310242832) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819325087) (lf 8265060166213724373022) (lf 12819325087) (lf 12819325087)) (node (lf 15906709733) (lf 1153029265873731592) (lf 15906709733) (lf 15906709733)) (node (lf 3424585) (lf 9002803832771928522790) (lf 3424585) (lf 3424585))) (node (node (lf 123705863954577) (lf 102258473926680) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560262138234951729288) (lf 1008900880973955116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 1062952875548573708) (lf 1957999) (lf 1957999)) (node (lf 3473791) (lf 1098981675117740082) (lf 3473791) (lf 3473791)))) (node (node (node (lf 10134560903) (lf 878304192522305566) (lf 10134560903) (lf 10134560903)) (node (lf 97318390243469) (lf 86864908501020) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777863) (lf 1008922871206674496) (lf 1777863) (lf 1777863)) (node (lf 9445872513900345131196) (lf 1153049057888632852) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9961376916589078724614) (lf 112163272884288) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64324987412501) (lf 954876376337989660) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843423) (lf 78074452492296) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 140753058922600) (lf 3408159) (lf 3408159))) (node (node (lf 1237015) (lf 837748699420753936) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 1008900880973791272) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 6493920523659648335884) (lf 15638257863) (lf 15638257863)) (node (lf 3391829) (lf 8707664936990316838954) (lf 3391829) (lf 3391829))) (node (node (lf 29140078370853) (lf 927828389891653656) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249052438445024641036) (lf 9371954890327439704108) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 202317522370608) (lf 10738581518) (lf 202317522370608) (lf 202317522370608)) (node (lf 837748699420712976) (lf 1099005865044639848) (lf 837748699420712976) (lf 837748699420712976)))) (node (node (node (lf 79174032212100) (lf 1134996726899245086) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819243179) (lf 113254932480028) (lf 12819243179) (lf 12819243179)) (node (lf 1777877) (lf 8265096221399022469198) (lf 1777877) (lf 1777877)) (node (lf 1153061708313116862) (lf 140748495519780) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 13892837519) (lf 954876383787122766) (lf 13892837519) (lf 13892837519)) (node (lf 94905178124557991190806554) (lf 1134993975837786142) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843877) (lf 6125057697579801018376) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 8560081973902582349860) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 1143993478645448720) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 109955995140136) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960491) (lf 1098966279404814348) (lf 7449960491) (lf 7449960491)) (node (lf 3195235) (lf 7231925414389403238448) (lf 3195235) (lf 3195235))) (node (node (lf 1324114368157466630) (lf 918828887084204056) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1695823) (lf 954873077803057204) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 792721505279934484) (lf 16980549875) (lf 16980549875)) (node (lf 102265520603160) (lf 17181868148) (lf 102265520603160) (lf 102265520603160)))))) (node (node (node (node (node (lf 548869) (lf 113262784528408) (lf 548869) (lf 548869)) (node (lf 57727112241189) (lf 102258474123288) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879339913230) (lf 1144026463994478644) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664461525) (lf 1044923084413141012) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1006739467) (lf 1144021518340046878) (lf 1006739467) (lf 1006739467)) (node (lf 16040468647) (lf 94561490010140) (lf 16040468647) (lf 16040468647)) (node (lf 1007709) (lf 9372081019704308629600) (lf 1007709) (lf 1007709)) (node (lf 17249050849) (lf 1062940782262845478) (lf 17249050849) (lf 17249050849))) (node (node (lf 26939175854089) (lf 1008922877850550356) (lf 26939175854089) (lf 26939175854089)) (node (lf 103916399648939) (lf 7527046288075924013086) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 8781388844198808289288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162419) (lf 97867541135396) (lf 3162419) (lf 3162419))) (node (node (lf 2080595987) (lf 9297996761853464100880) (lf 2080595987) (lf 2080595987)) (node (lf 8412670172895966150788) (lf 139646432968744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846282987) (lf 846766899294666764) (lf 16846282987) (lf 16846282987)) (node (lf 3309929) (lf 855787295105073200) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597587) (lf 102265520603164) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 109955995140120) (lf 11611234443) (lf 11611234443)) (node (lf 1744981) (lf 1135009369000771642) (lf 1744981) (lf 1744981)) (node (lf 17114833147) (lf 1153014973027663892) (lf 17114833147) (lf 17114833147))) (node (node (lf 24740957921293) (lf 112163272884276) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176731369614) (lf 123151745187868) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728667) (lf 17181696160) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 1098975076840013872) (lf 3326217) (lf 3326217))) (node (node (lf 792721505079378056) (lf 1008885487810838544) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 138551150198956) (lf 9371783745845017919518) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876069) (lf 9002803816279254106120) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 8781695104366632828964) (lf 3473729) (lf 3473729))) (node (node (lf 10551960965571011592206) (lf 9371873810140984098832) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12101532535098123517960) (lf 1135001672419278892) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 130307900154029) (lf 846773496364531724) (lf 130307900154029) (lf 130307900154029)) (node (lf 3219847) (lf 129754184122416) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 123156241842204) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 1008919572671741976) (lf 59926403915789) (lf 59926403915789)) (node (lf 729171) (lf 1008916274136809536) (lf 729171) (lf 729171)) (node (lf 141304224768237) (lf 12617678868) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 112711552835717) (lf 927848738104918074) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439150206995) (lf 139646432968732) (lf 32439150206995) (lf 32439150206995)) (node (lf 15101305045) (lf 17181409363) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 1071961175657136190) (lf 3408153) (lf 3408153))) (node (node (lf 46732801155093) (lf 711647908646338576) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325151) (lf 9371900839435329765406) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 17180983304) (lf 15906676933) (lf 15906676933)) (node (lf 3375437) (lf 127554489745446) (lf 3375437) (lf 3375437))) (node (node (lf 123156108132496) (lf 116553869918232) (lf 123156108132496) (lf 123156108132496)) (node (lf 99740291179273090748661770) (lf 9298059827641410191404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523735119) (lf 17181016076) (lf 8523735119) (lf 8523735119)) (node (lf 107212047581200) (lf 9003074055346641010738) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 11208417415) (lf 918821190502998046) (lf 11208417415) (lf 11208417415)) (node (lf 103915460010125) (lf 927828389891653660) (lf 103915460010125) (lf 103915460010125)) (node (lf 1630359) (lf 1144052852273938496) (lf 1630359) (lf 1630359)) (node (lf 2089087) (lf 747687708834709540) (lf 2089087) (lf 2089087))) (node (node (lf 87420906365063) (lf 123158389325888) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466519) (lf 1144030862041055260) (lf 1466519) (lf 1466519)) (node (lf 1585320401457348696) (lf 8559955857719852957704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 846768000416923684) (lf 3178789) (lf 3178789))) (node (node (lf 2080563207) (lf 1143993478645350416) (lf 2080563207) (lf 2080563207)) (node (lf 55530505183301) (lf 112155286732840) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071984270166769830) (lf 738678309214519308) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3359067) (lf 140750106214442) (lf 3359067) (lf 3359067))) (node (node (lf 88255274414891845003001860) (lf 94560953106456) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130305886871693) (lf 1008908577555300404) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315699) (lf 96766553096206) (lf 16846315699) (lf 16846315699)) (node (lf 918841536031588368) (lf 129755526299716) (lf 918841536031588368) (lf 918841536031588368))))) (node (node (node (node (lf 1138821) (lf 123158389325848) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 116553870114840) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978770998051014) (lf 1144027563506122804) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248985321) (lf 140748226986004) (lf 17248985321) (lf 17248985321))) (node (node (lf 5033517067) (lf 138551552344104) (lf 5033517067) (lf 5033517067)) (node (lf 12819194023) (lf 918828887084204060) (lf 12819194023) (lf 12819194023)) (node (lf 1007643) (lf 950349690724188172) (lf 1007643) (lf 1007643)) (node (lf 3195139) (lf 882798996190953514) (lf 3195139) (lf 3195139))) (node (node (lf 1225005488064790536) (lf 1135030264486920288) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 138001394393259) (lf 837756396002246686) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 8560036922513145774088) (lf 1876163) (lf 1876163)) (node (lf 3309875) (lf 12617809956) (lf 3309875) (lf 3309875))) (node (node (lf 10671579275) (lf 927820693310537744) (lf 10671579275) (lf 10671579275)) (node (lf 13893181639) (lf 1008918473160097832) (lf 13893181639) (lf 13893181639)) (node (lf 15772246187) (lf 6272640659568023879692) (lf 15772246187) (lf 15772246187)) (node (lf 3285391) (lf 1062952877964492848) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 10939269148) (lf 1409359877) (lf 1409359877)) (node (lf 15772115115) (lf 123151745286168) (lf 15772115115) (lf 15772115115)) (node (lf 102762089264516544363790356) (lf 8265060181606887161914) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114816755) (lf 96766955749396) (lf 17114816755) (lf 17114816755))) (node (node (lf 42334217805837) (lf 116561319460916) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416605737) (lf 900822184887795740) (lf 35737416605737) (lf 35737416605737)) (node (lf 9224371956932425629850) (lf 14161313828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293453) (lf 1098976176351641650) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 79167521783824) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956091) (lf 954849988058808350) (lf 69823350956091) (lf 69823350956091)) (node (lf 7047258149) (lf 855787292420718600) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 6494019617145101828134) (lf 3178821) (lf 3178821))) (node (node (lf 87421577519247) (lf 9298167898639304491024) (lf 87421577519247) (lf 87421577519247)) (node (lf 128107668906181) (lf 7822257251347178405932) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127393965) (lf 8707655913298387664908) (lf 139104127393965) (lf 139104127393965)) (node (lf 3441021) (lf 9003056039848619868208) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221666949) (lf 138546787147804) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 1135023662652096536) (lf 103915460059301) (lf 103915460059301)) (node (lf 680007) (lf 954875276826345536) (lf 680007) (lf 680007)) (node (lf 141304224719037) (lf 140750106034196) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 918828891447050372) (lf 1008913531397734458) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031319405306755432466) (lf 1135017065582231580) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980353237) (lf 2097375) (lf 16980353237) (lf 16980353237)) (node (lf 3375389) (lf 140750643003460) (lf 3375389) (lf 3375389))) (node (node (lf 83418980840614172431630340) (lf 711647910256951312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 21475369022) (lf 94561490010152) (lf 21475369022) (lf 21475369022)) (node (lf 15369543845) (lf 1153051256106614792) (lf 15369543845) (lf 15369543845)) (node (lf 3359055) (lf 6567833617236861780010) (lf 3359055) (lf 3359055))) (node (node (lf 352291) (lf 86864103194648) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 9298077842039919706156) (lf 15772278987) (lf 15772278987)) (node (lf 17114718415) (lf 9003074034455920082956) (lf 17114718415) (lf 17114718415)) (node (lf 107212047613968) (lf 1062953978281427006) (lf 107212047613968) (lf 107212047613968)))) (node (node (node (lf 22541666230281) (lf 954849988058832926) (lf 22541666230281) (lf 22541666230281)) (node (lf 6936768500368374268044) (lf 1144001175226662940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973385289) (lf 7822347340931912024140) (lf 5973385289) (lf 5973385289)) (node (lf 14093884494345342271550) (lf 103365100175396) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 113810124972175) (lf 139651063988288) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819161239) (lf 774706000279437342) (lf 12819161239) (lf 12819161239)) (node (lf 141302345474209) (lf 765699906710355976) (lf 141302345474209) (lf 141302345474209)) (node (lf 3211559) (lf 1153012775078117412) (lf 3211559) (lf 3211559))) (node (node (lf 1302679) (lf 837748699420852240) (lf 1302679) (lf 1302679)) (node (lf 97926681115943859833552900) (lf 138546787024936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282128667113555558440) (lf 801728703997820940) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375457) (lf 8707908131370195288106) (lf 3375457) (lf 3375457))) (node (node (lf 1026915284114751620) (lf 116553870016536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306960629901) (lf 112155286831156) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727329415221) (lf 127552879132686) (lf 68727329415221) (lf 68727329415221)) (node (lf 10938974232) (lf 1153052359644790852) (lf 10938974232) (lf 10938974232))))) (node (node (node (node (lf 1138823) (lf 139646432993304) (lf 1138823) (lf 1138823)) (node (lf 10920940892388331929608) (lf 102258876825624) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8781650092016033906830) (lf 1135030259721961524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105577) (lf 8707601874500905631764) (lf 2105577) (lf 2105577))) (node (node (lf 13624254603) (lf 927848737165393964) (lf 13624254603) (lf 13624254603)) (node (lf 16040419471) (lf 1135001672419213340) (lf 16040419471) (lf 16040419471)) (node (lf 1810635) (lf 122607493185586) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 1098971778305130538) (lf 3293443) (lf 3293443))) (node (node (lf 97317584773263) (lf 79166716444688) (lf 97317584773263) (lf 97317584773263)) (node (lf 9224227824150619963546) (lf 1134993975837884446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 6494019600652427411464) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 140750106165284) (lf 3391803) (lf 3391803))) (node (node (lf 837756402512576650) (lf 1143993478645547024) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13893165191) (lf 1135020364117164072) (lf 13893165191) (lf 13893165191)) (node (lf 7315693645) (lf 6494019602851450667020) (lf 7315693645) (lf 7315693645)) (node (lf 3482023) (lf 8560145030894435418160) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 109955995164700) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1008916274136809496) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 9298113878533520130106) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250171) (lf 9002803822876323872788) (lf 16846250171) (lf 16846250171))) (node (node (lf 81000834017453136196747268) (lf 139646432993332) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288702993) (lf 1135009369000722460) (lf 3288702993) (lf 3288702993)) (node (lf 8389402717) (lf 122608164356138) (lf 8389402717) (lf 8389402717)) (node (lf 3293455) (lf 1540256) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 79169132396560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 8265042151815214858270) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 140750105935880) (lf 7852564549) (lf 7852564549)) (node (lf 3342661) (lf 96768163708966) (lf 3342661) (lf 3342661))) (node (node (lf 8191210140627843104910) (lf 2684583960) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1044953874296258756) (lf 918828887084367916) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1135037413930401964) (lf 8707664920497642422284) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3359103) (lf 1153052358302613552) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2617319431) (lf 107212987236382) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884139) (lf 1144052852273938456) (lf 130304812884139) (lf 130304812884139)) (node (lf 581655) (lf 954876376337989696) (lf 581655) (lf 581655)) (node (lf 139104664395965) (lf 130851816718356) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 43432789811215) (lf 109964249595968) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376418857106) (lf 1008918473160097820) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778319) (lf 76974940848136) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 16375873652) (lf 3490077) (lf 3490077))) (node (node (lf 14228299922) (lf 9297870661063897497616) (lf 14228299922) (lf 14228299922)) (node (lf 1597507) (lf 918828887084204072) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 720657313635139596) (lf 7047274535) (lf 7047274535)) (node (lf 3490127) (lf 8707655929791062081578) (lf 3490127) (lf 3490127))) (node (node (lf 1400995) (lf 86865713807384) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 9298113870836938735660) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944113) (lf 720657313769357326) (lf 7449944113) (lf 7449944113)) (node (lf 878296495001272336) (lf 15839232108) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 79791760605864921497911300) (lf 1008893184392585246) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 4295295004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973286937) (lf 9298167931624653324364) (lf 5973286937) (lf 5973286937)) (node (lf 141304358887615) (lf 1062939682751217700) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10671480967) (lf 1008918479804039244) (lf 10671480967) (lf 10671480967)) (node (lf 11585104751532957909018) (lf 918821190502776862) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9445746397716005191840) (lf 1044923083607834632) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326247) (lf 6567833613938326896676) (lf 3326247) (lf 3326247))) (node (node (lf 1261056275853262868) (lf 954842291477315600) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 125908377215173) (lf 1008908577555300392) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925227) (lf 1044923083876270092) (lf 1925227) (lf 1925227)) (node (lf 3490145) (lf 1153052357899960362) (lf 3490145) (lf 3490145))) (node (node (lf 1324114368224616482) (lf 94561490010136) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1062970472097464460) (lf 138546787123252) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727329169461) (lf 1153051256509267982) (lf 68727329169461) (lf 68727329169461)) (node (lf 3489947672) (lf 130857722298476) (lf 3489947672) (lf 3489947672))))) (node (node (node (node (lf 1204363) (lf 13086556188) (lf 1204363) (lf 1204363)) (node (lf 10994736873683535806474) (lf 954865381221548056) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1745107) (lf 918836583665762362) (lf 1745107) (lf 1745107)) (node (lf 8523849851) (lf 1153012774004375572) (lf 8523849851) (lf 8523849851))) (node (node (lf 13624500363) (lf 4295393315) (lf 13624500363) (lf 13624500363)) (node (lf 16040583311) (lf 109955995041820) (lf 16040583311) (lf 16040583311)) (node (lf 2056415) (lf 14966816928) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 855780696961564720) (lf 3514795) (lf 3514795))) (node (node (lf 97317584773257) (lf 837748699420622864) (lf 97317584773257) (lf 97317584773257)) (node (lf 12685099180) (lf 7600896314765679738910) (lf 12685099180) (lf 12685099180)) (node (lf 1925283) (lf 846773496096096264) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 129753378816036) (lf 3350935) (lf 3350935))) (node (node (lf 1279072873654468620) (lf 9298077826646756917264) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12101532535098123534404) (lf 1144037459110920232) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 68726792233005) (lf 8560054939110678544396) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309941) (lf 8707746005082144538672) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9463472261) (lf 112163272884252) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 1008918473160097816) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117540287063797563540) (lf 9372080998813587701818) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711436586065756268) (lf 8707664924895688933396) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 112711552835723) (lf 102259078201402) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477585) (lf 113254932676636) (lf 4362477585) (lf 4362477585)) (node (lf 6241820701) (lf 14161412144) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 134153036365940) (lf 3457297) (lf 3457297))) (node (node (lf 46731190509587) (lf 954842291477118992) (lf 46731190509587) (lf 46731190509587)) (node (lf 17114325179) (lf 9371864810638310735902) (lf 17114325179) (lf 17114325179)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645)) (node (lf 3490121) (lf 1153018272770555942) (lf 3490121) (lf 3490121))) (node (node (lf 10805821584) (lf 4295196696) (lf 10805821584) (lf 10805821584)) (node (lf 1044953874296258696) (lf 1135001672419377196) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523735147) (lf 140750105968652) (lf 8523735147) (lf 8523735147)) (node (lf 3506559) (lf 140750106279986) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11208302727) (lf 89620801388574) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 837756396002066460) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777815) (lf 1135023662652096576) (lf 1777815) (lf 1777815)) (node (lf 9445872513900345000124) (lf 9003074038853966594068) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 9961593089371192508422) (lf 113262784528448) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64324987297813) (lf 1008919572671741980) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827023) (lf 720657313366704136) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 1099008062188847212) (lf 3440927) (lf 3440927))) (node (node (lf 1677910035) (lf 79169132494864) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 1135001672419213352) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 846758103201513484) (lf 15638257831) (lf 15638257831)) (node (lf 3424597) (lf 855787294702420010) (lf 3424597) (lf 3424597))) (node (node (lf 55528357437477) (lf 954849988058529816) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124504285601153036) (lf 9372080991117006307372) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 202317522337840) (lf 140748226936846) (lf 202317522337840) (lf 202317522337840)) (node (lf 837748700024881168) (lf 140753059151976) (lf 837748700024881168) (lf 837748700024881168)))) (node (node (node (lf 900799099506311300) (lf 1134993975838007326) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879669903) (lf 116553870016540) (lf 11879669903) (lf 11879669903)) (node (lf 15101272265) (lf 9298167932724164952142) (lf 15101272265) (lf 15101272265)) (node (lf 1148555359906676926) (lf 765703206855852070) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7600770206283894702214) (lf 1008919579315667022) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105016045559987) (lf 1144001175226744862) (lf 105016045559987) (lf 105016045559987)) (node (lf 876645) (lf 6493992579054663139336) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 8707655926492527198244) (lf 3244331) (lf 3244331))) (node (node (lf 2080612379) (lf 837748699823554576) (lf 2080612379) (lf 2080612379)) (node (lf 8412670172896167502018) (lf 112155286831144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960235) (lf 140748226920460) (lf 16040960235) (lf 16040960235)) (node (lf 3228003) (lf 8560090987698906873904) (lf 3228003) (lf 3228003))) (node (node (lf 1368199) (lf 954857684640038936) (lf 1368199) (lf 1368199)) (node (lf 61028197556239) (lf 1008916274136809524) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662549) (lf 801728704534691860) (lf 16443662549) (lf 16443662549)) (node (lf 107214866432024) (lf 1153052362329145452) (lf 107214866432024) (lf 107214866432024)))))))
set_option maxRecDepth 524288 in
private def p31605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc37f87a10e661ba437d87a50af6322464580350112140410e81e5215a081c6a28d3f05be42546728d3b05860d7402790470a8204041c183d50165416e1938d0303963224645826320b642fc66b80352182086c37f87030f421db437486af03ca081c69f853d0586040405983d5065216d432c9084a17f0f9c863505b864e340c67290bf0072351416f821c87f71a341838d190d220c2418583271a063224645823320b608f466b8d4107ce43141fd80cca18f011c06790c58f3e0ca21f2c4af012e0f9406750c3a0e61b9a82dc3271a0608ec82d50c18112021c68c827f19b90fbe84c86e687cf0f9c1f784aea17f098c32a8328843b0c9c68181cb03d21b9c3d286fb043a086c2be808d1a860a3466e468da1761a441938d0303960b8c698831f04c209241318cd71a3235042bd80890d1a140285ec131008e054a85dc233063e34c234ac57b0b411a461938d031a421a4434a50a586b210ac1b6469585ca1a5283bc08d21491a5669083271a06072c34a87a50dce34c483b90b903ca00ac01c8ce50262054a85cc3271a0614e485c8d44a0ef07641938d030466090411a824319ae34646a0809520ed42e61938d03216f14bc84043878a8a0c9c681802b007a00e401a8d3b19ca335c1ae843b070d1a5668686951a4142866a185590afa428285ac087020a02c234ac6fb0dda0c9c68181cb0d2a07d42828559001201646a18cdd216e087c85a50b7864e340c11a90b5852e3462859c6fb0dda087410d8505001207e2858c3271a0608cc11a82311a3142960e5823504351a561938d0303960b94686820303ed140604483271a0600d469c81cb0dce140410f821b09fe15ec17a90051a8234c469582631a421a4610182e51a19140637f86950e16140468686fd0d221bbc37383271a0600d48528d410a6a401410390af9a7e185c6a350ad9a1a0c9c68186e7006a14d480290ab840e4202852c3271a06072c852900509fa07da852c327214a340a854c47b08d14296698820304c63482280cd390a024292853d0470ae9140637383271a0600d40e582f5214e07a428082caa14f429c69f83271a060b6c3098d44a14f1b9c1938d03006a14bc80282111a4234c41318d410ba60a1c6a150a585ca34aa851c57f0b6506560ca8193005142860e786ed0df607e4004821e8d571e9c35545cb8b96149284fc6ff211e415a84ec57d1a851a2e345800aa137064c18a50938d1e002a848c5490b651e7e32c864b012d0e1e1f6838687d30fa41f184ae864f074c193823321250c9e1938d308d9b1e9438346a182f21a6635086cc8bf712a41fb41518bf6054434c879e8ccb1c2c3d086fe8cbb197424c8664a1070194234479d86ba0e1a39ac7350f1e1e72193c3271a42420c2a18549213507ae0e9804904ce07aa841d0831a8a425c69d853706b2074c0f681f1049e099c134802b009a346466b8d4119ca073c044857b07b210ac10f836f0df61e9439750838a9a074c0f690832121426e69f85d91a81424e0f6854921251a3634686fb043d1a7634e878ca1331e94376509783a601442a781f0a12b14c41ac803707b20dbc2fb85a0a12735041938d2103a607b42a185d91a7d42461938d411a421764840d0811a7d423e34a86f0a11b141c34e8782881b0d7c032840d0ac20e6282dd05b1a31422e2bd821ca11316c4843c581210b160c2575077860e41da841c2691a6142063078d46a0df022411b821a864f41bc193507f8f4e1bf283ed0730d5141ee1ae80510a9e0e0a83cc35d00a2153c1c250778b0a08c283ac47d08851b0e0e681f6829f053c34cc6990d8541ce3d286faa0e31bbc3d3870887f7047467a43f587f6125c1fa506f84b634c2836c76d0d5d41ae356878b8f421cca2aac5e505ad0c9e0e990651a76419c0f6804d19ca012466b802b06b2149c2a185490a9a34fc6a08d4507b210ac1b7872f0e661a3434a86ed0df61e2c2aa8d19039e15ec044823f04421684179863b064e34c22aac28104fe09ec6a18cdd1a1a155402c9069839a07f2833c1d303d541960e980510a9e07ba831c7a10dd1418629a803903d1417e2c7809f0461417609885e5060e0b5a82dc3071a611dfe34a877f0a0d4166263847909e916de2db850b0b75415e0e7805903f141563dc86daa0a7151c32d5051891a1002827cf1105be39221e0c0570781413626e847f09e9412e26e841f08f211a2682c20b04063412819c4dd206540b626f902ca093025412580c8a08f0ebc1d48468a08b161c2e850438c6e18d42925041a02e06ec81fc18f00510f062ab81fa87770f0422e83ba8b130d7421d854b070d161e2c48587095d40f63b8903b8f5a1d7281cc75f0f461b4a81bc6d10eaf1eb43b8469f8d3e1d5a229c45908a619aa81ac4df071e40ce1e48410a06318b4112831d062d40be26e902d871e1052815c38f09ba1042814c4dd099213ca813c62d0cc540961e483f0a0471384319867f20430a5c18b45e78c66179c16b501f8db61ee4362501d8cd6406e37187790f7d40660c282f68627163c257430d861a02741184311862612b4188501782d206340dd45a38b4616a42925015857e02a408550138b4a16ac2925011832206d2807c4d508da12cc274500d836a06340a9500b896a0f72804cd431a821754690500789aa11d427640978126025c257500583960792801c0470195) (ReplayFast.packedGroup 6 0x5144f342c789020b1a1f7c431070f1d7c3d186d303390c3e32084e9060b1d5c3d54303883e18142c38524860317f43008524859f1de437142cba06e0672164c7ad0da10b1e265868709ed0a7e1a782558db6088e3dc872083fb187c32041f9833a07de36d81e98f721b3a0f2c4dd20b100f601e81e483cf13341b8843e83bf01dc37687a50d4502362b28468807318cc33d40078a36147c09a82d6800b087469583271a06072c6448c8b000a3484003808d046608d412182411a32350466b8d3103ae161437d8095061a0c3c1f381e919ca00e416c812b03be42e40f386e70f4a1c1c16785e30d5e35120f4c047019d07863bc86ca811b351c04680051a420c9c68181e11a1a080c10e8d2b000e072c297855703ee1bb437787a50f4e1b9c38485d903f207946a082db070e35120f0cd47043a34ac1938d030c22185c6a28d3f05b607a43d081e083d3001c0028d21064e340c37f85d71a860a4c14e8d1920ee33720efc0051a42351c19381df1a05078e16d86111a8907860028d21064e340c37481e103bf0844046c6171a7d001e1938d03000a34840038211215d001e0028d21000e34e410e8d2b05ea3464046829119ba077c66b8105064e340c01a8241024634c40e581e303ca14d46a0825712b1078e0028d21000e34e410e8d2b05ea3464046829119ba077c66b8105010e0c9c681803504820a4c6a18d310dd21e8435680b32012175c1ea858504ae34fc29e85b483bf001c69c821d1a560bd468c82f31a62095418f408d800e34e410e8d2b05ea34640eb82f3000a34841938d0303963434101808d19ba0a5c6a1855903ee1bb43d286e703be335c37d8d410a6a090c0f141df864e340c101821d1a56072c120803503c2079416d852f21023512046c0051a420c9c6818d0d0406087469580071a7234c417a8d1905e6072c0698059055207d42c586ed0dde1e943d386e70d1e02340f082c701a2335c01a808703ca140c00540d183ae025412a8230811b075c1938d03048242c404a8cd6800b001c69c821d1a560c9c68181cb03be351416d85390bc6023417982f51a3209fc13d828119ba34346a180590ab207f437686ef0f4a1e9c3738709059a001485d81e8811b087469581df1a8a178c1938d0305b6072c1648d1901a23434142829f19ba023411186ff0f421c2c16540d18592346410e8d2b03be35142f183271a060b6c0e582cb0e1a1e3c3798701060233741468d430afa15640684301811a016428082228593087469581df1a8a178c1938d0305b6072c13f827b050233746868d4300b21564165907103f90a7e13d8287213a34620fcc1cb059200140f441df8c22351a068c1fd0012088a003c3271a06072c14f8d1901a208d4690828305120a2c6868cdd1a860164046857d0ab2001c11186ff0f421bc40fe4007864e340c14f8d1901a208f46a082351a42001c1418d0d040e34fc1458d430ab215f41448cdd00b208ec66b8d3103be08cc10e8d2b03960bcc0fc8d450bc60c0428387830e3e1bdc0fe43018a7a322464583591a760fb402585bb0f3e033a14fc007064e340c13e828f1a42080c68640d1800e0c9c68181cb053e1e8437f80d11a42080c686829b053213fa14fc3271a06072c378829f05060a241458d0d19ba350c02c855903f90a7e00383271a06348410182e91a1907e632a82630641001e10e8d2b064e340c0e580071a1a0a0c147829b0532348468c8d4319ba08d427e86ff0f421ba40f082db1a8a42dc0f1c21d1a560c9c68181e105b635140e581e5070e4022003c3271a06072c1808d19000e350429a857b047a078c3d086ff043e000c00481e507de07d20f1c1cb0dd21bc40f2800103e9001e69883011a320c9c68181cb000e0bcc0f182351a420a241458cdd1a8602342be8559213e088a0f1cd31000e0c1418182f30602346410e8d2b064e340c0e581e321660b6416d87a519ca35143738691070e0792003c21d1a560c9c681800703c60b6c6a286550645078e1808d19064e340c0f081f90dce33743d2829f2141001e1808d19043a34ac1938d03039608cc11a8d2105120a2c66e8d430afa156482b86ed0dde1e943d386e70efa16240f18d450a72178c0f380070a0d162610e8d2b064e340c16d83210caa3512180c3271a06075c13e82951a42350c2ac86c30dda1e9437385890482090c66b8d311a820c0437d4589843a34ac1938d0303c20b6c6a28d310602402412b81e38caa0c820f0c3271a06072c0f081e3005600f401c80350a6a14e469d8ce519ae35046a283ed0b111bee2c2809504b208c2357c6550a8a16e2348c3271a06322464586ae813b027425740d1851642741938d0303960a2434840cd819a003c06846af8a7614d469d8d41009e0fa42c446918d1a337227fcd4319ba13f62be868c83f301640e584ff03f213f428281e321861a3227fc1cb0dda1bbc3d287a70dce1bf40f184ff0d1b023410f45a1898e110210ec21d1a61140628281fc87f70d641ec836e843b0b9468682e30d1a0b4417382f30d220c9c68181cb1912322c85c830706160c2468c83fb20b635042bd908b0dfe1c143d0871f0dd21e3410e8cd704c214042d080470652033c0ac84cf012d16861938d030396339401c906105be07948558d448a0309841ea85a10c760ca210ec3271a06072c686908b0e0a1c7c3c687030eda)) (q (ReplayFast.packedGroup 6 0x5bc83a8b5121630cbc5ad507589c641d269cc4e30eae34e283ac33d202134e65388b5309fe2d845a8832f13ce2d6c5ae82c7064a3b025adc4d9097242c227fc4ff16a52d6669c86da96af11d426a818b203e06a25aac6310c5e14923afc04702a6033e00f80ce8a03108c31785e889ff14043af86810d0a2d7c5ae84d5096e29c427f8b570b3213ac3b887ad0da21d243d586430c8a123c245819d07b604e41b1842b16b62d3e20f907489ff29c4280875f0d0a2d743408b5f096e2d3c27f8b55038613544f3870b0ee21eb4368870116a206140ce8139028a42cc5ad470189c21c025aac75f0d022d7c5388b4f0d0a2d7425b84d509c211ac23e84e913ce070c5ad8771028a1eb4368819d030a2d44380c633068219fa27fc75f0d022d7c5388b4f0d0a2d7425b84d50e0213842de84eb0ede1dc43dc87ad0e9e1b4427f845d16aa070c5ac83c90cef03bc20844ff8ebe1a145ae84d50d022d7c25b84eb0ee21eb43688a710a0219dc5a88185033a04e485984ff16b542ce20f90b68cef1d7c33b870109c242cc577819102de42e607681baa16f133422050b38ebe1a145a781a50385414620f8440969f1d7c3408b4f20a142761b8843ca0a313848288b510c660cfc33f505185e60c9475b4b5588fa120c4f38b5b16aa05141c5905103392d3e3af85bd0d022d7c3428b5d096e1354380861713ce11d4274876f0ee21ddc3b987b90f5a1de43d1874f0da21eac39486c914e20d5415685cf16b22d3c321848f0916067c20284010142034c22b8121211701ac0bc4b4f8bb20ca475c488b883e10f2444c7790eed1d7e44588890a02427430d8a710ebe2bbc8458b5b068a2d3a845c4ff097e05fc0ce86d10f5a279c363816108e205da3afc9e714e21d7c8458b5aa16311d4857cc8909d1422e44588890a02427430d8349169f107c270867b0cfa1264318862f0ab610f42a085248ebf138420c8471097e051484586d30f461d7c21883470cf62d3c31385f716bd422e25f908aa15b06140ce509d88fa12044f38b5b213a2d72855c19d21430b24363509f82fe05840fc81a8a03f407c0bb509d8966403c3b887ad0da2422c538509582c21bca845c4e1028a06740bf818515de2d4431983410cf5420615f84d521011c06380868116be256415f868516ba421626a84b7210313ac83bc7770ef21ca41aa408582da0e4c2344083810600340424701858625643808aef057e3e5483886330c4e0c92838c4e1069219ea380c95913ce0584380863316a20cb437986db0f721c84804c2bf06a11c064f3816112b2136c27090710d0a2d74803876f0f721b6c3a786f320122d4419587010cfe069c2de85cf091a10145ac507192b2279c0b084e10cf60cac15f900920b71b6c3dc90598e420d42804c4db0de606b43808b509fc30d147e84cdd889a13a2280c50113cd1c0627080d716b20cfc2e7867e8b9317fc30285038b92173429245018a022d842708cdd16ba1a1428185fd868a19ea281c5030a022d8466e8b5d0d0a41642fe8b5b0c0a222c44485ff09c2131c3098fdf1fc212b43804fe189c219e47f186310ba616cc7f045fd88e241645af84bd083217ac80485fd0861402682c8b5f0ec61de43d99008a0b314045b08cdd16ba40f6342848109c2132c2794cdda07a12cc25b8cdca07b11d426a85eb09d21dc43d6875d0f5640245af860316b62d3c20c8147086140262f5850116c240242708d3b16a20cfc308867aa01318743204d45828a0fbe20c83ee9a83034c811840702fa115c0d34d3b8c461902686c4d91a1934e63dc876e8a73136429c4d1982de06d2686c4e90ede1ee429cc6db0f6e14e2280ca711a1a14045a94d0d897e131466ecb5b0c062d7a280ca7113ce14045a881850bd633745af860316b62d3c20c814d08e20fba66ec50116a20cbc2f581fd0f561eb4399c723069d156626285588bfb0514538458988e210642fe45018a022bbc5a9873316b616245384c8ba01e32261a7879f8eee1de4394478d89661e323c7c76f0d5f1ee43db450189c61ccc5ad84190bd614045ae89e714e211c425f814508621d8c3bc87b303fa2d7c26586870d5d1406399850116b51e360a386908eaf0ce427187568f071dbc80747338c062d7c2f5873302fa06445778a71098a15645a9477d845e1492399c60316be2d3c30285030bd629c43998b528eaf05bc8084733898a07f43d787a30e221ecc3bc86d70f561eb4391873313cd156619885588e6722244458143033a0b841a7817f058a0cac577831502de410c386c20105e1140e2818b5b0c060ca2385c47509d11c2633587078f6e1ee4390834e8e03173418146fd89ba0b1a37dc38f077d1bde3d687aa8de7136c196818b03511bc63d7865708611bb63b187790f661902374c75d0f5a1cea371c6410d970c1480746578f461d7a281c50316c229c45a9858915de138c1948a710bd6193c32b86af8d5e2d3a2c4c3310b111abe0a684bf0d222d74351c48109e51a4620c846d086240f4807468f89b2187c0fe866b0f561eb43dd45fd886205dc2ddc75d0f5a1b1a2c4c4d9097e10642f5817f169e05340ce86d10da61eb43d186dd0ebe06a422684308ab3136430f81fd0f561eb436e87bb0a7306a422c866a8a07138418f86330a022d74342833b0cf51406538846d097e10642f5900f0ee21eb43ae843109ff) (ReplayFast.packedGroup 6 0x1c2e5dd834b177e2ef44fd814508da135420c84c50e161dc43d6875d086217dc5d1442f97760d2c5df84c5058e2ed4217848113f62ef40a280750e7713548a346d1898a42b2217cbbb176a11bc20c834b177e1314163914913f6051403a856d20721cec3d686d10eba1da4217836306ca2edc26490290d0a2f0426c861f22a205fc58281bd12d20b0c04182bd1a414546248819b078602841f9473b8e761b1c0ba914f88ae0e9281cc2c7176a15b426e8bbb177e225481c8aef176d4536363817287df17dc1f7503987aa16641b285b71db640e4766514b8f661d363bc874c8de3106426286f0a2932ed45de89fb058e01d40a284d506962efc2629147a27e1c2a8a2c17f0339450e2a18574a283187c2628640861f135418746f18c82053437846e98dd20e7a66ec4d519b9039e4b482c3057a4502071c0e301ce00a28a0c969177e2edc2db80cd0b3202a46d750398a820dfa1f7c4c507dd13a626a84e8976342ac0b94baf87922eb626483f08f571eb43d586408a73136c0b081a889e712fc0a290ac8883074c29c434ba26a2eac22082c7069611f42408483175a2eba1a5cbab058e11045d89039069613cc5ee434b8c4a0cbc279834aa18304e40b946c992b205e21a5ca0105760d2c384872508b2112c3d186c921812ec681c8bb109e71374265868709e540e68a084d5227640e4502514189aa27e481cc2bb20ee33725eac13920a118a631586290a492f2624d84ad0cc51cf63d1873c978b10640a290ad207210ba5d7cbc517622f5489c8a00975b13545e489f9175a2ebc03a814519ba44fe4f38172979344ec5e4513d88ee05e289dc32f0c4a42bc225870897b31dec85686d98e5a1b625e4ca0517922f6489cc075226f12fc0a28173214242b2899c31f0cbd1ede3dc84d90f6e19aa857c4b909aa0cbc8574bab975605ec5de4bab888244cc5d551358c4e0d1487a513393f6135466e84b90ee21eb436890d9174544c625c8625030a0ccc686cd0d225f1134896c44b2039441e8838968a25713842de83450cfd17f631384e10bf919de271838f0ced449e2719126a253189c8385127869206d2892c0c30051448e20c842ea243050c88fd0ff06a94476234911b8aba15d2869c4db21a543ce0ce8bcd85921c8a5d4c5bd205911060bd84408eef12fc87446db87160e92220c77702fe43cc5d48a0102c2446c36d87b90d8a1b3c860846b08ee11c45e28bd5083e180c267909d179a130c220511b82fe136c0d4833121ee2f72860d0c102ee2f5488cc139217311f485c4ba98eee43cc88c90f717524464198910f13ed4466889911908ea43dc5025119a22612e40bf90f7140a0584871511785760d4a88ac55d08d1444e25c817f09b60cc45ae834ea1e71ddc26d8bbd097227ec0b084750e161dcc3d186c921e544460a6819c87df05341f7469780161db434b510f897205fc5a8c4db16a144360b08176a2170cc41a7510980de05e2220c4cf033a04e4220403989c200e2883cbb7019a44160548d748eef05ec3bb46bb85921aea689c0f120551d8e3bc87628d831cb43604d07890225224e8cd491a0e081c689494989ba13ca3a7c7b90e9d1a8e2c3855b0ba105ee26e868709961a8a0b9c17b089a05ca3bbc2c721da2c145848b0109aa12e44e881c308ea050c38587710eee1dcc3d687790f461b4439486c903460d540bd80a1055a0ae403581291291440e24784870339440616e819ca1ff05dc87ec9590e4942e620f90b8a13b107c84e41e7883e079a87dc37307e91e563cb8794a1f3134432d50f78c5a0cec87ac4e10d0219ea879c17702862e8a878c17d033942e630190b8a1df11c486050ed867a436c5b08756a1d7134433050e9828a067214fc4db053d09561968161069e095437950e78dee1c8a872c4c521c7050c85f90e1a14205da86fc33b0322408c86d50dd8666407626c901c8e13136438450db89c605bc0c881baa1b3061485f50d7879212ba86ac6d70ef21eca80ed01d035100e619d8038a1a7416c0d4422384460d4268cc1390339124e24d84931a31434631186ec8e2f1eb438b442d88320d9421650cf8f3e0d4a866c4dd08fe13ca395c72d0e55432e3de87558f2e1d52864c48d033d431e0388178a18b0afc1aa50c1828a05da3bed043066e0c5418b82d30ef942fe0a1819ca17701c40ba45398a8607b20f4c17f0c3e0ccc0ce81e90a71139e23984e6a173133c22050b781e240d266ec4b90e152d8607681c896bf16f41534b5d8e421ca43dc87790db61ddc66e81a896a712042d0c41f0b412d4638581610ef606a4372c72d0dc92bbe26484f494e312e423a870b02ee279e3b989598f461b2227fc34f0c4a062c39087b90a710b1e5a984ff16c2136453882c715de0cc45af42c7858e2d4c4f38b5d037a25645a8868720230ca416182bf1f152d6e3d687ab0c852d464ac8b5305860afc7d549e789c629c41638b5309fe2d84272816f13ce07245ad832b065e2d440c890b89a731c8439487b90ef21b6c3bb81a9091213a2163cb5309fe2d841638aef066213645388b5f82fe279c0b0829f853e06a2163c4ff16c2138c85b8b5d058e34e430b8b5316be05bc808832916a20cbc759422384461eda5afcb5f16a629c4262861f09b20cac1a787210e461ee43d687b70f560ce43368643064a174c75c50b796a629c427f8b6113ce))) (q (q (ReplayFast.packedGroup 6 0x19ea8c2c7550dc1460e30f8668a303011401f83f4a2ff011c064517d879614928bdc48b0cd145e6247866a845b08b418b4a7188f229c28bbc19103751e9e00f81528ea71b7c3a987a6a2eb11f485c86030272222c0ba836308ae0e822c3c5eb17a9102e2c3840b07a545ce1c78410a2e30e2c201516f879612ba6a0c1711a8145b62408aeea2d703c4209516982c205fc0d351678c9612ba8b2c4b909d205fc3b79055034d1d861b2912307b61d243b05163a24640ec3b884e88dd312ec1b286e922451a7e34f8798a2c305a4014515f8c3e19aa8aed1030c81456e2cc85dca2a70d2487a51078a960e0a84fc0d321270e2c203506f891a100a830c6970a0d1a0e3418038a083174c200503988f64142811c4c51a7516ee2dd81749a8b41543b784ec9a0b189c33c4ccb878a10025dfc2c90ed52ef63a78400976f0f6c2458642885f10bc0594bab81da436a545c3c9082127ee342803892d3171c200443d865643d2217c6930d59039e07382c713f610f44b4806f15162eac5df84c5085e079467a8bbd0106427488389e71a89039e21e81c9151610bc26382c713f610f44b4806f08fa29c40738005010634141b881e7076e0104030807c976b04e48594893a2a60fca21eca8b175610f41948fda887b2a2c44982c713f62ed403a8005085e11f45d58bb70c1e10f40408041008a110a21ec41f08fa0174030843d08d213843444bb7858e224c5da856d15162eac5df842f199613345db85b70b323fc2665c2c711262ed42b68a8b13f601d40028ccb085e107c23e8ee7010240360208045087d3b9e0b8806108d12d761bd888a9127224c54589fb085e07945de8bab177e131466e87710ee61d144ac8b5d177e3b9c5db85b71e3f16647694ee780d6351623e90c103cd2d765ae8ed897830e3c1dc4b5d88fa2d725dcc139088522562a2861a91272a2c217847d112629c45d58bbf112a04645e08bb70b6e446a538c4c7129122564498a8b17562efc262842f08fa0b1c4fd8bbd19ba351c3b887750e8a1e5453885690ae622542f08fab0b3204745e08bb6912b083c0f68f2491272a2c2178bab177e0b1c5dc81150232047c03c807b17822edc2db85991126131c68288949a8305ac01448959f4e22547f84d0588fa183c1d9888a912b08448338f1e91272a2c5d58893112a070c344834902de1de25e0c4cd06e2340c1fa83f30a8a0f2c2d94bb99a0a2a2c5d58bbf098a10bc20f847d09ba131c3428bc11772183c828888b06f2411c0b5815297730efc1dd86fb07120d8c1b88bb9176e0f142e38d398b320f6c200874f0e8d34165458bab177e1314217847d13f62ef466e87710e8a2d7630b8a7187761bec1b183711dcd1ee619b8d408f5b013c0ac43038bfe0c0a3d3c4d720711b8e25b86e283d313140f447a589aa29c23d1c4d51a711e8626d909e8f2f12fc6a2478189aa2d723bcc4e320811db6271900c8d2312cc348476b898a42fa29dc337204500f629d803c810b138c042468d839a1a321fdc53307f51da61048d04878308341e04767839e41ba396c1cb20c106ae26d81aa83eb07340fa44ed89aa13b2166c1d10599087e0e7821e8437073c10d4221839e08821b5c35906d50db61ac836c86df0d641b7440389ae100a218c419086110ce20c843289d71354275466b89b219aa0d3c4db034d06b626d81ac8cdb1364336466989b219a2338c4d90ce1102626b8408880f135c203440189ae1002202c4d708091c4e396871289231de424846d78ef21b5a39fc7790e7d1a4e3d086928e971e9c84947318f4e1cc23a4c7970e951afe3cb86be8df31e8c37c47118f461c423a1c7ad0e851d163d687488e3f1ee43a247158f721c5234dc71f0d351cde38f87368d6f1db435b46a58eda1a92345c7a50d151c663d287188d671e9435945078f02141a248c76b09211d163b384908e871da424843c78e860f1a34dc745078d002e34d800a8d271a4c00550dd8c4a062c86e41fb8aae07340fd44e789aa139a0d4c4db0351427623a84e89a57007c16b4d0388f6133484e466f89b219ba27ec1cf09f915560ec85548bcf07642f341f183a607c21bfc35d06fd0e161ae83848bd3108c2f4430d83ae0c3209bc425026d07b60e981ec83df074c0f744f989ba13e227bc4dd09ed13d626e84f4888b107c222443f883e10fa221c41f08850f4e1b083d287030d741c0438386ba0e0a208c4df08210e661af83988463075c118441389be104a207c4df081d105626f8414882f137c20b467f89c219fa33cc4e10cf10c9e1938d02843b087469542d783b20b5a0dcc4e3037106ce27181b2836b138c0da41b789c606da33dc4e10cf519f6270867ca2b311fc57750db8672436a87ac62721e9417e0eb905ea2af11fc814501789c6405a8aac37507e5454e0228080a2a3011403e514982de0d0c0ddc4e30375451e1c88468a23716647fc5039834e12342014ee7976e2ee42cc83c507b534861e483f696af05845ab4bbb807e01f25d1c34709252c1626f838f08d11d76109820d1dcd1c2e38b86dc887b131c23e841f0c1e10f48258541223510be1a58bbf17761c2c4fd8471085e1a145e0861f0de22e8a217cbbb13f611c41a5842f0e16120c5df90290eba039c0de8b0502c205fc8728ba28de317dc37840e78696039c1634aef89ba2bba3aec42f0e1613ee26e848309f5) (ReplayFast.packedGroup 6 0x3bb631291aa9dd711d423889068ddb17dc3764d4988f2131c4454cfd86c20d7c0788410975b0d741b08bac912f225c2e3889893a333f44e8820d04263bb231cc639095d348e7f88fa50baa3fca687c4ad0cc133f66a48f4b040a3c9a3b4ccfd1a461da4775820f1a1d4a269448f609e730ccc77ec66b1bff11640d44d2399fa348c77e82051e7137e623e843e91e7051c0a188448ec337fc16d8df88eb723ec47983651215039607283d10821160695085b10b0219e2374c38b098611dc1b2814522461ba43ad874f0ec11e5e263843e8c8b11c43cb463f8c7e121c3224cbd8b36177265bc17f1a192d46243848f16a132b665e8cad196d0f0613d8566839b07341e04cad846a32b295cd077201d1b0e36186fea56f062c29c52b5808607ba959c5130b694ac615085630ba14abe1e2861f235547ae11391eaa55b178c09582cc8dcf15ec10f46c3a11e1b0a2bec57d043d07d6373909903e94aae2d3852483f701640fd52a982fe12e40cd52a789ba138c0e252a5a186087a39bc03520091a9e03b87370d4d4a8e07e90daa4f700fc088927aa54315fc2d8519b88fa133c8cd529f876615040228384912b14f444a529d88e613b25acc44908ae13a45ac81a8a357171c94e86690896115427491ab08014a763de87bf0eaa2224200844909d14a6e64484e8a533369c77c82471f1d4a5e022854107660e0a94ac25325014a4e3ca87749dcb133c268879c9a17004c01080c899ff151c2a5865c99fb33fc108820b042a33f267fccff0426081c6854dbf9b7e3e5267fcee519fd36fe78b82411b7d3a1667b8e85040a39d2948c04101014a26787823b1b753f3e7e792891b3608f46c35289847e4a227e7cdbd1e2608ec7b14f5f840e082c77c4db99f9e3d7c11f8db8a51f0bd47b3528d8152043a945c54d03d94a261238ef2a50f012483350538b16034204bc09722fd181e267860720a6222a732c2db1cc93b961068ee4a3fb47f486c528583ba39aa870c47521c14a0e04b903f01914a062a481ec8347131c23c84f68333066424481a2a4ff101424284e8a4fb12d4274527b8122032a93cc5eb1a0549de04a80caa4eb01342225273809a014421f52718656443a937c7950bb93afe75f8770a4db12dc274526b88f2131c933c88b24ce4142934d051111604c4933c04f02a5499624c849b062d498e1128270a4c3405c92f81bb0ef212ac1cb8410a4bf119c0b6841107a200a292ec4150826119c92dc4ab0375079e23d81e6a4b3160c1e9503f808e012c21f40e3a4a2038c0dbd251037206dc0b6903ea44b0124912525789520fc292ac191036d03ae1cb80eb0821494e7558e0105b239ba385c70b05ed49460c681690369493e2fb8690a1c705fc871524d82c24862925c4d1249316bc33052478ee23372870c1430972438486c5245807e032a921c3c50809432686483de8b13051c2c45241844a0c428b0c1431c0141060b6916092d30f141c589688ec30f14820876089f3132427c523f828a383a91dc599247548f605484c3033d48ee3118642a473146c2da523787a612ba248c4910f65162625e85888ddb1bb42184fc59ffa3f1416d8f24a1a311c425e85f721a2467291ac59f0c8548be9179237246a3d4291bc2350482366a91ac23b1b4d48be77c922f1de548ce11a82431ec548c611e8f8ea45f08dc6c3522d809a48ae2a681ee96af0ccc5ab501f82c2407c29c5229809e1e72913c48709d128de236847108de28da75fc74507bd33166628ebea44b152413581eea4470d948914cc59d560b6c7374cc1998a32b416d8cc0a03b1224243901ca443089418b521f844a09ba6edc225063108ae11585249aa70614262819e99b7354c66d81091bb5487625c9144a4371e8c1a7521982861e9290bc185033d48564ac90ee82b701bc0b9415782b600440ab471388621d9438982e0a42705143d2521181fa40d2907c06f176147e625f91f9201d483637b86dca4171ecc36b876aa413003c03f52078e3e1b3a902c0490191026604c8028878f1dfc1e347058e0a087a901c61f0de142462c29090a403051425f91f6a3ff1b448fed03719b947ee0a284bf19ba47e63b882c9228947de1658cdca3eb0d8425751f380e60432360c77b0d8204328f8c5f71a7547be2b485dea3db156c5aa51eb83fe00a28f4cb550cf1479e0c583330c4a34328f2c04903dd469e06b91a7080908be1178316a3c7035c0d351a1831646828f0c599151d477e2a38382a3bb1cfc3d951db82fe06a28ecc39908d1475e0a68e4ea35346a40d340fb872e03ec81951d58a960dfa8e9d14523a340dc27451cf911213a28e6c0d71bb9472e04880c8a39318cc33f440f871e103a8e3c77122bb0b2437b915ca38b122c1ef51c38f66470644484eaa37f0f1438f51bd80960e028ddc04b0a960e128dcc4b308da0d948b151b7837646d607980f7005134163408d04a36703f487881baa3630b4c2f451af81fa06ea7f3c3651fcd46b62a7879ca3571d543ba51a988ae100a8d3c48d034d4696357874f0c3e171c3348455080d468e2bf85b4a3430ccc29c519f8802432c334475392b21d4a34cc6990f6916ee0a385bb233b12f40a385f70861466e301888aa333115c0bc519789520fe28cac47b0c0a0ddc4455193868e19fa8c8c7490da9463e02d807ea31b01fc8c5c01902a546261a491878c66)) (q (ReplayFast.packedGroup 6 0x503e19887210e521e8c3578889244f489c229540d84ea4c341374d87848a361a5c4c96100e22e22a05c9e702e9502611282c104e9501e0388b8a9bcf187c3214d559aaa04246f345078b9e4fe21b4d0f5149d0d661ac836925761a5c2e285c10a0d4f8e81a828d27c5501623e90b2a5c711d497145078bda17cc283506f8e9e415406b81ad0356115c837540382c206b2a00c47524d94ffe1a293a723214ff60ff82a0a3eb10848fa53fb896e07f29fcc0f127d54fde2d78662a7eb188c9f9c4b724da0c1432153f18c464fbe2cd8642a7db0acc15c82c6a7d70f2420950d789be435a8d4c74f20aa123c24591a8887f0df421f45cb85420a9c10085caa7d3035c8d3d1a727cf115c20353e580e60e929f1c3c9081d4f860d391a709121d3c3b7909ca4ff1b8482a87550ede49fa09bc2d1026d34fe69f8f1d040a3d1a954c4b923a24aa2356c6ad0165498e1609262a7bf034c9eec2c125e94f6e1ca8468a3a712e48e9422d832a08b401453d98b8e2afa9ebc3370e1910c60a28430a7ab051490e53d3828a2fca9e8c013004a054a9e7d2690a0146e60a291b8a79b4144222847b20f54f2e4ac910ca793151c3ce53c7847a3a329e2c9eb03ba28229e1c709274b4e941a753c18ab60a8a9dfc31d24814ef615a8350a777091c75253b98f020d42970d01f221a122497053b787164a749dac76f0e9e332a9d9c5bd25eb0cdc97a53b1a39e1ca29d7c32d06622ae29d6c4d1018a16bc69053ab809a419a9d4c2c1044a0a823cfc79f201d487e160921e9a33346482853a783b2075417853a58e464e8e1649102a25744ac66553a1851a4cea9cfcc8909d94e760bf829ea73717ac5a95399866e3aca500c2b514014c5615d8a8082e305c498a5397a0aa1bca961c38f258503a603c817101d14e56555814715cd4e4e0ec81d7062133fe67f879ca723126433d538f81d606529c6c5470a8a222a3acc7590dca069a9c5c2ad02514e26262859f26fa4354321538781a604929c2c37d07e54cd625e9334a5c712dc971538386a22f340cf499f95ca2b3c1b28ad8933726ac4cd8365133d4e065e6834ea6ff2f349bec4c3015e067a0a7c12b029d4dee15d8a7ea5b70afc96d414f829e1c3a9bcc0a7033d4dde15a835496b72d6c391537587b64cdc31e405386f2403481f927300a547162cc84c50152067c36a86d90e921ed48e251918a064cea1eec3c523220f729b9c0d920c14dc606283f4a6df12f469d536d8c464b6c320536b86463aca9b4c2bf01ae4afa9b3cc8924d90dee1bd8d488d3f177c34f8406997b0ad465e53658b9e4cea9b1c3231d814d869ab8c18a6bf05840d34bb789822eda9aec22504e54d6e5e68354a6b30cb41a28eb2a6af0cc419b8ec8a6ab0aec1aa530b86764c2a9a9c33b23914d462a3837ea5bb4b741a6534f898248d2847d08f0d591d0e15a8742a68741ec9a183828b1f163c1e9534d8b7a47229a5c7930bc10f868a583e0a6934cdc1f0534785ce11a25e0c47f17814d1637b863ea687151c13853418d72043299fc479207e168299ecd4116094cee1a2867ea67302ac2ce83de99af01c466b533786c617ac6a45335828e1bb2999c3450cf94cc611a8f16a65f0f1425d41df839a015c0ef532d9d420a346ee532b855e0d52994c34f053e4c9e391848f16b5113e1e2874f0e3e113c6655325a64a30941988c3ca64b0cb41998c64a60f128c20b46398a124c1a290c5210a3a0d8431c51ad93de01cc4924d4b80a246b217ec0751a95074602681f0839f073c0e882fca64704c416b53218a22147c2da45a188f216848838796a63f167415b80ab1b5d48e62869238a63b417c257531b8b0a08c298cc1d303ae09ba95ed2bd0f614c5e9878547095e18dc2d8531583fe0bc2989c13106294c4617282a0a61f151c2c185b0a61b15240f8530b8b9e4722984c5850b614c1e28985b0a60b035c201530380b601f2980c26b0b6d4bfe2a6825d23c94bf613285b6a5f7143428d85b0a5f303c481652f78a9a07c297ac225054d4bce26f838f21514bc611282a2a5df12ac208525385c6494a976c3051a7547ae15491eb054d4bae0d380d3082d03961c780e4a5d303946a052e786224b9617282a2a5c74434970c9e721394b7e15d82bf12c94b763ca8726a5b7439c1a852d988fe1bea96bc2bb057e246a96ac2bb056a0b1a969d0e706a9376e3168ddaa5a30cc414f848f0e114716321848723894b3e2cc863ea59b0d7c21084688e8716742ee40e981d207fc3a14f539ea6091411b8f689ea73e7c11f8f5290874a040f6854d0cb51d0e1c980688977106425d87428b2f210c422802886cf165c1b383daa59721f44408028a5930cf492a52c781e245ca962c16f068606e2961c0f10b9e1052960c4f508ba117c20884ab0365488e25d92228a3314640ea81d70a3e174415145898bee162291dc4c1247516ee23885ba8dc717dc3715231846a48c234dc35b0d3515660bf8558a33b010c833512782de449a0e5c471233900f60e5803c87f700dc1fd505d83b241728b1c46d0966458a3cbc4790f2d47e60a691f89a1b187c1988d0ca57f416c0d552bd8f2a1782854c41f21514aee1c584008817415426d86230de6062c228871e813712bc04d840a9fe701841d583989a730f142608d389fe30fbc24786f09e970644271862d09a212ba793c3c522e1) (q (ReplayFast.packedGroup 6 0x434aa55c6250cd951f6a3e900ea57705fc869835108b21c8439186af0592440c3355235898a48d28bdd17b257551e626885af28f152a60a29122a6930cc4887514b8d0a461a3a4d14b0c85122e36a86d90e921ed4321863f09164d229a7d37d091e4d3a218c4bf0861529e1aa90fda1fa05ca345c36307410dbe051868b0e5e0dbaa52c07f0009066e25f814503351aee35d8198a9470ae408651898d0a4622a50c1450972527e23a8bd909d134360bf8d0ca93b43548a0549b8d9e0b2435787710cd6112c274549982120d523cfc79f1305525e07692c8a92b150430d549389062c12a48d48f285a079aa47c4ab09360dd406183f2a85315340e85391a72213da82bc52d28511a360c8863306820c5a282d09920e6415c282868c9a7f523c774820d1a7d523e0ed82131a7d4a9629e85b087e313341b883f0a27f44fc274409da0be161404e82308e6f322466e457b8af61cdc04492a4a91b07640eb831aa917108c16b4f9b87b6174c1cf4f999ada040c6784f979f2e3e6c2e98f98a91341ac05b4ef1847e3bc2a43c1d503ae0a92a41c33102fe187c384947788b20a7a9d8d115208e48ce23e8384a4633f647ea85d31fad3bce779923324623d42779cef91e2608e4779539782fe0fbc888844d272e1b3a888c4bf222147fe33b84a3160947de12d919c8e6f14d41238736a19313140548de70f661b5c3a690c8a39f171c30f915b0f2245be3a786af199611543345019898a4fba182c30524f926460a191fe924b24944c849a9898a50da4d1c14323ed2586311901892a706444d1493f86623aca492c961127e254c4d484e908ea249249fc953135212e449f49ada7620d424d5c44b239d260e197834e92c31dec395935512c125de1968c8892a7260c4bb895304aa24924c1d16f1356260c4d6897712a624fc3db82bb12c1260e4fd8982a2df1bf44bb947712a540c68b7852493470cf48184977a90226b4a418983290e26ac492893f12ee4a8c4d189610b8e0aec9aa87210d5e460c22c844b2241521ea4189830d0e25dc0ab893f124a050c727831d05864b5471c5483a90605ec4d55485865e1ccaa41c977290226b4197834f124a1c8c164893f098a4362a40c4810d0a41c4a3fc499129151f6a24876ea81f1c84a0787810d5e45e62259178a8f70cf418a47058e0a3ce43b7539f88ea4e7aa3cc62d063a1982a3bc1a5037d51d61988dff20b146b6263900d0b412e2605f80c700512d860b78999836a2d840dd47358e6a2e2403a806f13311cd68d68a348bf310ac85287350bf139ee16c82dd1cf5482675982f51d193ef612d81ec844302242bd8220802f005c9044f059cde3a741018e809c9b39347098f1505ba3c12726cfbd1c760b6c7264fbd85be0b647de5473802e003c03e4e1f9c3e080c71c54718bc60b32a37c16f0cfe51b625681baa4bb0d242e780fd24b951ae19887a0a18f11dc86341b3831a06caa34c0fd03924b121eec4c316a6352409c836307ba0662a33c23d0d295196102820f1e7d518e70782d91d61518678b8e4f05b23efaa2fc5c72891517625984b509722b52a2dcafd0b322bda63bc4c3098a31daa2cc2c928af1dc42754ebf878a166475f84eaa8ab06f482646c38d86086aa29d30d04ea419aa28d0370da1513e021944d8a8607c2a25c425083e05628b3c65922cd4a667d585d71fe9474626080a923a2354a377c52d039a0dac39886ee9b0f4a646c3514f889a453a810c1910c664084380405388f6014a2c6c58d0461328e06b8df29943328465184ae8f6f187c198817f21a60d4422c87b6a8931d3c3578758a88f0cc430f866d203614e29cdc4c505921bdc368939b1a75511636787a90da2408c9cdc1392735510e6fc8608a8830204a1fc6191dcd50f61279066a877084439b543980be020294cd439253209046de5439848e090c6d34d879e26361c94c51d9811a4762a1bc1430f4150d618e9408a86712d427547998f221e643a7888909d613b42428449080150c626b84b5237d50be26786270cb550b60978152a833031c07352c1883e108c3044759880e101422a917a8ce303bc96081bd092e126c2088467036510269f4876f28321d620d5c1ad0356115c22c848d091e10248658670a85700440078307049e08c428d82d68a5300b429483d928530e741b55427829a357a27bc4810d0a13da347c44b0d1d509625c84e8a84705143d044538662114a975c15d08ce4baaa10cb55232144be2b9857116a91c160c58625225e13b234dc69b0e09114e357905508a5507e2e38c28a7d31d3c82a93e8a4ff1b8493f87550892101a3acc4eb09da12143ac541d896e13aaa0dc331230b41bc3b79184a61f1dc437b92b7896e4fc25aec60508fa2d726a2cd45256d4b060de92c087c70f8c987522388de488a3dcc4d70f7145d62679174a507107c9414d0d896e343292fc16924bd0c0e1818d02a5db12dc976926ca82f180c68145e58bca182279cc18b0d5e41543128f38a60b0cc42e38dfea03b13ac80e84eca30b035ca0b84ed0912121422481ab230a4c123acc44d0eb1506624484ea8eb3035c3ac8404a34f035ca0b84eb06561dbc33f90550e9e16f48d3501d889a112c80e4453835606b42478452a82f13ac837876ea82b15c4a09c391076d50462de93528f571eac39147b78f6e1c826ffd0550d5e19b4337848f1bfd) (ReplayFast.packedGroup 6 0x23fe47f88a8a27b11f496648ffa2be240c89e890111be201c47f847524da1dec39587712076072c88588fd10d6463623e90baa27b457c481880711be23fc4208cdd26921dc443582c9227a43b4463513d900e0d74279913ca2bf23fc403915f10d6463448090f524e221028c6c86b1082201c23a926d0ee20b240bf876b1151457e47f915f118e06441a08b60a2bf201c23a915f10d64634480926d0ee20b2485d847d11fa13cc420518da2be454c435515f900e237c196910f108144f68cd88fca26f137424092cca1934f1c73750c190d642ee271816f259942be252849f08d1343e24d8d0e8e3b1a4c38e50a580ea2ec284cc4b923f91ade267888a800341b435b80b300020372295c52b073a4292834c4810d0a186a69ccd39157641a45134d3987160d9469c5069883213041e284d7028a1ba45948c1d02fe481c368501199ba050c8e345e58a9a1792801c4b70d9647c2668c10519a12f7e444941c97b71dc41648d5297a749b4225915e97a3171c8b74bb388ea0d3c39087250e521abc4ac8889244e05da361c5570d85197e301865e974f050ca534b0b82f6033a54bcee7201a01f2258c5c709624312501c625044525a619490de819f25a40678bda92d7050c90e4969952e280c4b48b0b221e058466e876f20aa039c9a486f320062f7c5d985bd0b9e2f4c5e8840912d525a65d38bb31406039c19490df12d12e9e5018a9719ba1dc416484b921b22e9a801c32d06622ecc9a98bde97af400ca194bcf815250cc81b81988f071f043c1496997be033c5ed8475152e4d248578b0b21da2eca067ca9701ce280c24090110d0a2f7c5eb8b0b20d21b144ac874f0e4a033c862896a819f06f43388aef019e2f4c4b48bcea02340445858bd784aa05845d98bd7273940461948ec12022120483481bd0d8e25ac1648199015240a45e75069a02205cc83481bd12d601bc1635069a02205cc0678075058d40460a18ba69e3f03f49624bd78656452c5ef80e706622c2c5d5901112d52f465d58b0b02c22e9c90c8a9697974fb41a94bc78516103a0d5c33103552f0e2cc861f1bce171c370d16f0f511246248923a8357171c37080d703552c1e2cc90c893fb120427a46e58b8e12c6a248720819f033c258916d178512c606786fd178e16641ea85b71da5033e06784b109964132258d15913fa16dc78f8a028447088c33640cf88fe13d48ac84cb20d212c42638bd7028a1b947028047019e0552372c4cb20d212c427d868522b2131c24a847f17ae05145e785b71da635d470283d91d9648a402785090a1615cc0aa86e5025a2c142e844b1899612c41948ec0896341a48ac84cb0b6e3c7c07384c709622f2c0a2868517a251aca5f8b06a0d3456426585b7152e3c7c5475057828e443280fc47721751d4e06b838b02c21d4c86341f7a4e648aa0d4c17f243a07dc0d45003a06e48f2189c313063505d685081749d6b01048c640918122400a74bc4f31d2742848774e8f8062415a745c1a70ede11342744e7f8cfa47b433d4e7980ea44f2734c95921821e5a733c06f226d376603793409af7008c013819723e91db623d888b20a20de43b64d7785da47626b9d28b24ea419a6b4c4bf284533be0bf816121c914a60bf901e87cb012c1f2402b805614a411f94e1046633bc73790651d6933be73981eb20ca35ca015c529047e53841198cef005639cc22081eb1aed00ae6778529047e08e4a70823300560e6c1ce8d6903d6419c0218cd09ad339ac6b38ced1ad200fca724d69823633d2015ccef0a5208fc11c94e1005639ac0f58d6c805733bc01581eb0a5233bc0158533047e08cca68906723ee35f40268cd11aae42943979099039a35a414385d31af500aea70802b1cce0a1c2e98e78805753840158d6b19d900ae015855729c214a411f8d670a6608cc08d8e691bb203341ea805906d61cbc84c906880575384294823f1ace08cc015803119da046ca3980c89cd300fc08d91ca9ad70e74018859d0ddd33be2c894e11cde532c366c0490a8708cc83345299d1a53a4747852929c239a411994d11d2e14cc1cd906703d607b402680431ad6150c6fd8cef07b23a4c21590a50e5e42643668e8b1d2e53ac1068e7f05ca4ab2a75cb671a062daa852c03b214953a6a708e6917f708cc8324529a9c239a4119852908823a4a294d4e11cd208cc9d594e919de5384734823320ca3a3c1ce8dfb250e35ac1ec85290e5e4264833928b1d2e10ac5fd8e8b85ba3a2c17281cd1cfd2fee5fe8bfb099a49d2a74d4e11cd2539e119919ca9cb005c06454e380ba01f2a70c23d1d214ab69568e8aa997532c6b854df88563b3a9e3d3c71d75537602291dea9b73a3411d8e6ea9b308cc94054d78a3618227dec54d1f79535684c81cca9a708cc9d554d18a9a533e11981ec9d9b3b6c1ce8ecca99b08cc19454cb9d7608fc74654c99ae208dc74650398f3a40e483d45e3873601fa0a8c42b007604ac2f182dd02a147660ff91d8a98f06f4a5954c58e4a1cf44ac914f218d530e8da8778a98341b405954bf8686124aa5ec1bd0ead52ee9cd87228f830cc46ff46e59da63b442e98ed48dc31b943e086e10eaa035c2e387588cdf4fac2de866ea9731164a5bc44b02f149d60289274a96b449c2569192a96703b496254b1897e051419687a0a95f4104234505986623ce482c54ad8316))))) (q (q (q (ReplayFast.packedGroup 6 0x47323e3c01d004603fc40383590a42147428785b10fce1f1c3eb8df10ff64614204832b26991fee434859911011f5e06b8869110221849a982bf0b7a1e648ad47c78a1e14742d884e50f8e1f5c3f4c68922351f9e287851d0b622314468885d01ae16646f847e183924b223edd03719bd1f5e48a8689118d1f1e34488c711f50d663f384e50a3a143c1ac87e90b6216640e48ed28d2312d49574359900e1f9c29087e106ba466c49290f70fda1f9480785c70eea1e543a187830fae254c3ea41c1900e0d74348835903821f6c3ea87c70fd2466c49284b308da1f94274876f260a43dc3f647c78d221f6c3ea84b70f8e42743b882c9115e1f3a3edc3590d220d842108f4b0fd21f1c23a926d0ee240ec3ed81cb27c224920e0c35906c2108442293e10fe2202423681c11e9620447f887fa8383201c9f08809002a009c0aa87f10d221394011801d01fe1fd40e080d71bae05343fd48458d220d64422903789ca240e0e48756908b0d6434884e5100e005401393e10382055481b881d10e2051470789030d02211281bc47509ca23c4274876f20aa49fc0b0906f23c616f4195817f0b8e472442a482390c6207443880711045337e29088070fc2337c46187ff08ea3b5442e80d702c245944154ed5890642ea66fc5210ffe0e6c3f08015003a01c4a524823828a337a348c82306b314843ff880710564f8446692131056058442e90bb0906230c66e877105921dbc357874f028a458c348815f02c611643e18ed511a60d1c87a88d121d212340c183589dab171c8bd482389ca2eac0e180151046009c9f08155100e147428b85d1206e381476a85c71172206281bc8550b8e3b52481c887100e147428b85d1120524262b686da90a305347314823975600e43408823108b220440e87f527c211d44388ff110b5208e01c868109ca23c49f08851104621142759037115d208e9f08851201e1dc416488af1045214627288f110a22044484817f251613aa9f0c35d002a009c0a993c6915f05fc1ae921d02724f1c457846d1fe205143fd48af90121dac457482389ca23c41ae8015004e21443f884eb0ee240ec4118153039621149e3c4cd1bf14d0608990da9173050c45c52cd86ba0d8426483f2a5972efc3b852ad80de528a93fc16101ae49fc9f04e8b897205fc06b927f27d23a2a945c771059243a625c90e8a4eb04e42f5922aa4e303142d9522d979a4312915c4c50da21b643da8d3aa3fb189419785c704452ece1978bb29f37403c3b9873d0ee21d14259847307160f141b28f9b276d124631184d7078a124227cc1bd09f13c9e2de91fd1e4d48a60398004a44f06f40f252078f2e48b46a451fd81a647de1a3946ea3eb0d1c838816f28d9231e403851d0a2e171c2e88ffa8a43231c401852111ce20cc47891fd1149471e1ae8015004e008c00e887123364b2a478c8f11092131425f88fe91e312dc478518d895a196a290c8c70a42120485d88609a7306f45774521918e201c290817b11d6135c0c583c51006188c8c686dd034a0bcc8d0853911de0cac342867b0cfa12642de8841219a34e4471518d8c4612ec860c84111c51486463817b11ba069424084dd05e61084013802309921482463c8c7231a471c8604521832e14844a451c7865a062c89b815d053d237e31184c51aa61b443218033011202cc83e86e6918f237c463880ea31b237c463918c991b040426b83d5078a130c91e80a901961b3c646871ea31b47b440745218d0a1482860c8c70fe9400e19790aa91bf237c46387f5200642c625b909f92ee13aa801c8c711be1fd419688110e0a44d440c48df918e237c80191531021400e271816f227a202480187fa930750c43b7941c91bf231c46f8819065e42ec235936691bf231c46f881091e312e425988fc91bf231c403835d23362064404832f201e1dbc35790aa918f231c403825511e2260c84f88fd10aa0cbc85587bf23da237a855c6250b8e19b2479c8f31045427e4c188f1213e242c8f690b111fd242e1ae890b2336245247fc35d11fd427e27982c90ee2337474b91ed12213a5e27982c92909260e478835d002a009c011801d103a221c965832f233621c49c084f291e3260c74b881d11e221c43b8884119ba21e274bc4e323da05bc85d913d08d6241c485926d1af70cbc64449839306207442a91ed065e322c42449838c46457c27982c90e461dc466e885b23da260c48849038b8e382a463c2f3118e095440e8903110223c43b88cdd10f244dc420815d1d2e21c2478c35d05921bdc27986d1204623c44384903903a13841ae8015004e189c8cd86811af621c40aa84cb028a24060e18e0e91ff243c8cd890691fb0d7400a8027004600742cb919b10a123c609c85eb169d231e40388c723da23c447e84f305921dc41a3900f21ea243a47ed15310a123c68f68807118e188c8af8471104613cc164877124da22c246fc8890dae13cc8078848918f47b4463918d11be44a448448df920e3bac936876f02de42ec83883470e9e120c256867d11e206ec2de909e918f186485d484186ba005401381530f2d201e47f84812182210448188ff0d0a00e4463880704aa237a454c17f10d742ac8864841a3ea21ac8e38901100e237c1ae919b11fa2104454814d097e51aa8fac8ff23db120485d51c791fe237c2408841290643028afc4712669) (ReplayFast.packedGroup 6 0x166495e923a91630afc3db48af8baa2072453c33d236d2266312832f069e1c244d5872886432c2c31d842723121a1419089b902ae475a0fdc20b03f5225e105908f03f52246021807c911f04549814887808a4f22438c39b010500c61ce803090d30cf418d4863899a0fda42ecf8f1b4e08fc7a8485b90b6090412282371de9216e42c8d8b046a368242cc2390486360242bc241048a32ca428d07b2852222a216c46f0859211617590ae86ff0dfc8ea949490570cc4a074823897e50da377c341204100c601886ee8e0b0cb4382481d898a379a0a8c53702a1206623894a8901f11e48d645358a6a519a404c2412875201e1299090886311c42184805808650e23fdc4b918ed05c61a281708fdb33f4011458f80864bda04fc09f0b1d1fa62668b5c8fcf521c8f547db88ee45d2227c4d7089d1f5619b92e68f8711d4970475b897a47c23a1c47522191bc6263933e8ddb19a486590928dd3062c25b93b88dbf00fc8e5421984322d7a31aca15028a2aaa0fac63523610026004800303ea40122aac309026a1552355c243048a359a349c2d905ba3cb221fc4cd087d1a4634886931df6082c78e4693840e080c7d246919e8e3cdc1088ee88bf3142ca6b45db9cca38620f6c1ed20ce142c00782308b8b17142ea85d71db5171675285d31d45148607682a88a3b48ec46f44bb810e036c21743bd8f3232f21b6c46d0de1066e09d869282b3147428784ba81b340047f7842b1cc5008e0cd85210046217406c88070a3a145c1de85d1110e20742e3835d002a009c1b685c51102471c8cd868710b6056442845c58faa0054013801d160e21a43fa81bf108245640aa807f10450db62e3851d0a1e0db43438881098a2f0c43484bb975a49c4966436d802a009c3fa88410fb621c2011c02306da12ec1de88ee8977199c01180d9100e147428b85d10b8e43044018833084e0054013814502aa395a1b6c36d0047036429084bb0046234c34287ff226e05742408841105623342e291db065651fc33d45c5a42a1b7a011c4bb01b2066c4038023003a0ef42e280ff0fda035c0df8ddc8b8b147428785c511f62eb4966817b24e117161ea8819002a1474013850f02f624542d88855108205542cc88b91ca9170682a841c8977201c210d305083b1c8488543bd93f6036606c8521119e0ef4488833f01b2148446783bd1222066c43c835d002a009c87a9187121e22c4407815302c21624483847d0c22110a1dec0d911ce201c2e383bd01b2066c43c83310a42233c19b86670a3a145c2e88ec6877b070c0cdc0d9033647b42908903119d0d5e1ab8354871b1a141a493908383171c72b419b81b21484403819b03820ef41c686fd292e234420dc4c117850ef60de838d81b214845d588ce83830d8421081c1037a233c47b880f27c223c44248f4b1dd6241c48781450c3e1bb445841c1a3da525c467419b81b2066c0e0891111f60d662408d38838303642908bab03810d5e90a87248383233c46284c9037a13da0cdc0d90a42201c0cd8bab119e1ffc34281bd108213ec41588cd0dd2230a0cdc0d90a422444a5e88d281b307041ac80d903360d5c5d58521100e234c1c68ed511850e363ff8475096a13a43b7874f1e4e4eda1abc80703820d6406c819b0a420d5c2e390bb09064edc461436d8a4223021abc359175603620cdc5211756231206cc3590382201c34880d9033623ec46e85c706ba4c143c1876f11ea50748cd88f88337148446290f711f250743b882c9107e05fc402876b114d03660e083590d221484403819b06da040406c913511a103662cc84b5078a13ac75f87710e8a0f6c01b88c101b216f42e085c506ae05fc4154357878a12d427587710e8a0f6c37b876f20aa1f0c1ab933b0ffe18740b089830c7a069c20d841d0a6e036c9b9436d83820d640cd88070d2243dc9a985bd0e86166425a810106ba0d7c27593b70f321dbc3b985db0e9e25642b48ccb08ae112406c880311ae120c84583bc81b316643cc85db078a12d427587710e8a0f6c2968ebf006e1dbc3a78ccb071a112492180d90dee0b242ee93b709ae32f415d856f0f0a1aac39880b106da05fc25d83ef220618fc31085f88e8712d447584eb0ef61cac9aa888e8337147428b85d1100e1a44290875b0fce12d427587990ede1dc416487e9260a1d0c46988991fee166448a819b12151fa625a84eb0ede1d3c92180d311823fdc2ce93dd01cd1f9e287851d096a0f141ae85910b6216d48cd87e723561fa446088e327be51f23f4c3310f062d4440447e791de1e643fd85dc8eb7143c28e8807096a0f141ae835f0b8e23bc27587710eea1d143ca87e70b2216c41ed919b0eb6120c1db85690ff617823f3c8070b8e13943f387e912291fee15d88908fcf201c25a84eb0ee21d1416485210b8e234c1e2863b1216066c44b859d07be02bc42a419ba86a028442a817f033620623edc155028a398a348c51d0a2e201c434852110ba218434885bd0ba243dc3fd87990bba0aec42b4691a6a6221c34885c7238e51f480780d30eea1e543a193dd10b11f5e0bf876a8f8f4a743e0876e86b307043ed880706b214841ae835f0f8e18ec3eb80d710d2217443091c721ee0afc7cd900f110e218c3ba85c709060edc3ca91ee8faf1f1c272801d004603fc40383590a3a145c6fa86810ba237cc2e38887038a)) (q (ReplayFast.packedGroup 6 0x28b23d3c00f0f4d22f604682f08feb11f43fa4675826618cc5f08133064213dc33a8633142e05fc31989a90ed60cac36982c90cae1dc40e58c23117a1a1466e8c24917b11f431988c1117a18bc24c867d0fea140a33ac675026618cc46b8c248feb14fc302861a8ceb04cc31988f7163513de09989bf09ee126433a8d070e8712b40e1834716c119d627b8743064204cc30e84990cea184430c86851586070c23a87f5266a49a456044f78e860c8409984ad093213dc561912714c205842c48ac108fa23143088bd525c52316319862726c522469d885748f0311f4933474382662a722f3c14715810c86313832102662b1229fc5410a7e222a190c3210266189c31987810bce1d0c099862718c61a1499947438e861e0609986271461113e0c284c3089e1d7636790d88e871d0c33981330932341c3138c628e8704cc19086270c66179e84c8c26864304cc3138bf6853b0284a06415d8972139a099c62702660574554829d12f60c842f38b170c4e18cc5f4832d182e12e40c2878106a20aec5b745e7895a0d24467432182660574313829d12f60c840de88c4864304cc0ae86270c662fa45548b170d0a0cb45098a711ad2304a14ec62702660574554829d0d0a053c60b429d8c4e04cc0ae8aa90c4e12640a78d07182d053e25c9080825704ac019814f28e10576319862706460a740ae83210bcb070c7604321853a1264683415d82ba0a7425684991a0e0cac5b0429d8d0a19cc319813302ba0cac3138323095a187430b8b6103863af475c8321065a281c14e8be68643274c58a829d88ea174c9f9415d8c66189c1918fe10c4e18cc19186751d661a1433a84ad053904ce256815d026619d4342829d96c2070a099c13302ba0d143fa875c8267189c319832302660b8c7e8415d8266189c319832311223aca099c15d0c4e18cc191862f095a126409991270642179409c932327a213dc483829d098a179c3a186d105921c8c3b888c709d62782463c99126aa2bea3a1c4c508fa2c8c4ea90110bd6243c66245e7898a126427b8139065618cc196817f033a0b243b885e709d628822f3c4c5027205fc0ce86d312b2126427b863319de1d0c23b8c2b0bce46543f9c1d119890a7614e87f3065a4b8c55a47f394d6296423a926d0e271dec371c72b26a9179609983210c4e18cc19185e48bcf1724308867c8bcb126423e90510c223b02190c4ad0266449c0ae86270c660c8c30e849902ae0c8427b8e010dc6053425ec14713910c86463916113be0cb450f429d937a0cb44da41338656126409987f5053904ce24c8133053b234c0e1413382ba0a7425e85f7058a1c4c2f38133004e004400f81d90c66189c213832b064612b480b8b61119e120434290af0cfa0a3414b840d225e455c83480cb0bca503491783208e27051c2388712853b0cac319862f095a1fcc46681d90bce4c8c013813311ba2d8446685e700220cac3f981d90c6618bc99180270266237480b888f037a0cac2f380270c6618bc99181d90c4e0c8c342867d053a140c14687fd124a29fc15c88d091bb0cac31786310c66070c4638b530f2e412c2a585250d0a158433e48cd8fe60cac313863306461fd40e188f5118e1e5c84b868528c1231e559832d14d11ff63028b528feb12b40b781bb119a2d823f9c6270c660c8c3f981a5065a070c47a832b0c66237c0a187fd0ffe231c50f47f38fe61fd446e88f583860cac24c815727a211e434288fb1082172433e48dd8386189c319832311bd1fd619586270c660c8c31784ad02de06ec3fa88cd2646237a3fac32b11e91fce19584ad0272050c46e832b0fe6070c4ef87f5118f2d4c2e488c6921f425c445490b830a482c8114907804e00541ae81531bf123ee3429051111641a41ae854127a239fa3d5c7ab2189237e3428e4e8b0f131430e849905921bdc0ce85870c81057646f815d0ebb235c0e1415d8eba18cc3138323093213dc1a2815d1d660cb4511924d1875153684b854d288523e6026944c82bb237c3138afd0c4e237c3ae86330c5e126415d88d313c6050c592832303862d2470090e1264605741788eab1d3a09ec90448f789ca0d1c47ac4ad16c123361a3816f1199237e256834711bb05bc46b899891a3179c00886330c5e4c8c7158d1f1e6a0834468944d1f19235e24c88d389021a144a448cd85e20a74463c6850cf923162569126912319d4760475d8c4e2a0c1a2862f0c6623143138ab7064612b4463894305722334536816f03760bc407b85e7264600443ae8f351c562344448944d1a3e08347c648d19df23d7c16f8f8d0c263e4a3aec3450c4e18cc1918ab712860ae44668a6d02de0bc42f38011095a06ec07980d3051a09fc1aa87270d7e1e5446888d30b2204343ae85e091a7250c46980cf01923f3a469c2770142042a468d44d261a48c2466c1a5065a06fc75948c7956e0c8c4678a6d065a231c16080cf03ba3c340f688cc919f05bc07681ba918f3d047c38203041608247868fcd289e34ba462c3450c4e18cc55b8323095a2a0c17682e5118a29b419688c7119e0aec7c348cf858209ec06781dd1e1a23368339281009236e2463c6270c662adc256834505da0b944628a6d03160cb454184a912860ae47c392bf050e0a1406b841315c1231654181bb050a03b4148894305723e1c7bd82f51ea1230e212948a9173) (ReplayFast.packedGroup 6 0xc7451b471d8bd623da356d35523821ca22b5c1c51d810da620b802282832f7c3d940db81b6271c5598ac10282057e572847524da1dec395935514fd050627290f721da2b9c4e38ac108ea29a40b083310f460d3c56040db86d211d406d8c23028230dc936877b0e561dcc4ac87710dee0b2446588c909722f940a1910303320d54321824500da2dd20a0c141164205bc0af8be483374d545ba415f99ba1dc41648c23097213940a18737065615ac0ce414198464d2421e8c3881b7139487684e503860da462784750972055c59d8c710c664d4c19d85bd19ba1dc43ba82c90f2a1f5c0af88ad182622ac589816102fe45942e7921d033e021c6048141234e036c65e819b0d59057e66e877312b21dc416484750972050c701819902ee44fc886819d066a00b40af816310de21b40c1871c8faf317c5f987d7165d31c65a38c1519de321259dc4e50cce2cec9a48b1302861a247074c4f89ca43b487b84750972313c5a38c1502c2438a627ccdd0ef61cac59d9349171b4d5457c4b3b97e649345974ad58b4e08a413a419b8282066a51ecc85168e1f5c60a4369943e0da45278a2d283a1dec395935513dd0da627290ed0c7628b44ef833722260da452846c181a61b0205ec0bd224923d623391768beb4de424790188ad705f44cc436f989e2b542fa8c7106de337451e436f8ef61cac1aa82bb1719043e86287270d7e1c944ac82bf00e237cc8638173021e23d42b5815f02c605041b745f58bea2cec6278e0b147917d62fa8c4e985b0afc83b443d887a443a2fac5f5185a31d22fac17b0bea31ca616cad5147a381c195832d229630b2703c17f18df058414f4c03820206fa4b0d3a106463a72095c18512c2131481186d11aa6440409545f58bea300c63845f5947a382c59d948315a915e60b083310c3e442c2f785f50e421c8c3928709053e41543e086f712b2112c30681870312500c6f38179221a15e402a802f20c1300e6018b3b1a1a2b52601c34302de300c61692a322ee31bc069941d234a1dba601c32f147a39544928e07180539567218c71298e095459d4c0398062b52705ce0b15a9390e23a93669c17382c71dd4c712491b2615c806f06a21c24392845908961b22705ce0718072e34601806f174d381e15c8b8c9be701c4a6283549be309e4137938d26111d1e2e3861f098216641e2916f0e8e1ea49ba4dd7866642aa484c47700ea2422428d27310a24bdc9e64dcf8992435a6dcc049289936b654e8a0917de2fd45f691b917e523069e98a088bcf23042f389be9b531fec42d8c9d029a050c44c8a4c9b47357c725823f1c45366e03a8ba69b2f34dc78b82131fbd3646a2e84e890d318b44344d8b9f2608d47b24d5d9aba3c3a6c1c2df1f09360677182df1c1d335666a8d911b5235ac6d64d6d9b9e0b746db43198c5a0c6267ec36119f9359e1ce81de9abb3d8411a8f8a9a7339bc74682351d3934ae7b393311f2910b650d8a1f085a286267ec35f0822008a007c7a7003e003c2679267088a11ec8ef485d89ae4cba291c85d0a4633f411b8dbc99fb3d8c291c2450472366a16ac52300520b542f44cdf83d6419c021812090b705340a18a1e836f46d40db46ab80563a52120c85b0d5639dc1208d7890b739ac9dd8d6c8477216c11d4cb382ae48fa0fbc4cf20ca07dc35b4445899e111264ec14d0286294263bcf591b4609147b94231846208dc11f8e328463357411c8d6283df08c4a1581ee826b04d40cb423b84762f665ec82471de12f666c1823d1b2d1c2e312818b06661c2c8d040c9803e00440644bd5a30201f2286c04102a508c6285850d1a5608c25d6c2ad020e35525afc7a7285a48da5aec5cd26a51b06360900696a3382470585d31c0d2a1e256849b24911b0e5c885991741002600486c2946f18b44d5c4d127ed26463d986d70331260e099867a9117133423e888a922b16bc1fa474b896e470c91d43df8b320f7a35ac74b0d69198631386810cc12446319831a8477216c77f8f57047636ba217d27320cd01b60cc819d02e600b40c1818100de01b4217490f89722f64807430d861a4c72483c34b150d23ee0b78343236d23de262915c91eb11dc39e895923320e8246fc533006e0daa46ec5092565077e10681de91af13441fb41df805a077a469c02b1af23a5411d8e7691a311f42344749897251640cc43df891a123c3a483de919b06148e2467da4ce055a317c62f0a0619f2463c47924cd1d0e9048eaa8ceb3f449478fbe87df28dc1f74631801a462a2a6c143241d0c16182923a89ef17ac23992ec864350a42a642f5a56e1472099c49911a604cc17a8a090c4e18cc19184f70642055c5f981450e863802190c2f502662fd450484f7064219d40c288c685eb13dc1908675030a04cc46b82f5145e0ffc516847d098a161ca2b43ff88da0fba17ac8d709ee0c8433a8185098a04cc3b582f50da61b6432b87b50396264430e8c5d0fd231442cc864285eb04cc27b86750642189c319832311ae050c17a8499030a23344688743030a1dac36790550c5e18c42928143098a18cc25684a90c3a326464e8e01224e1c7c9918b31135205840d3832b0a06080475e82f107fe4bac62c48d1864213dc4c88674919b239c483847507de238a17ac1d903ae4f447118e011c760bd40e183471c85231e23e88c58b0e491a460c14d0286))) (q (q (ReplayFast.packedGroup 6 0xacc74f816502ce052c051832504c6096c34b8ec51ce21bac396438d82fe4d4c2de85cf1422291c88893e90d9d0cd60fc808b066a11b40e484bf09d21dc43bd82c90e56449c0be9111218a247219ac1c9124e0afc10dc429296a19cc1a390f502de06e43ab896083f3022c74a838d043612fc0fc8cdd23f61dc416484f3210225320fcc6811cc6051423884bf03f252c444041f9964626140fc8c3284370e3410d41f982fe05840fc91e284374d4c2e785bd05e60d1434081450392199c25f842702ae380c2b98cdd23f61dc419a82c91c021c6c0ce832920fe060c1198225043637ea2b9c14508e212fc32b888102fe067436786d327d2256482b8978871b0e34214c34913050e360e48681028a109c3ab815706463802045c429011606f41c642cd8b5e43e2045c08b085104fe07793ea813703bc545408b868e43d404d8bab0c8a1c642b9846d097e13a43ba8795068e43d40b793a70116204407680e923ee27cc5058a38811711b425f84e90ee21bdc164876f0e2a135408084191fe21fdc09f814b0ffe061490b936f0c464adc2f682f50e3e0bec04588cb05991ffe23684bf09d21dd43ca87ff068e05bc9d380ed01d247dc4f48a19141716f415d856d0bbd1fde23684bf09d21dc437b903b0592448c881819906c61fda2b9c34721ea026c5d58a53144215cc0a68a108ae715cc9154719947e29042368ff1141519165d5809b0c8a11b425f84e90ee20d1c87a8719029a3994509471988da12fc274877120760b2485691231b22288a322cbab01360d1c87a84bf0832294c510818509224974523409b81362eac32287188fef190c050859107e919161a388cf02fa48041a3816f274e141c01180e9119e05f40a2847121ea12fc61584f30da60b24322873d0e46195c5ff85f70fed2ffe5ff890916d930ae5bb90a518551c661a388cf02fa48046178b8f09e6134e15d935a813705141a390f5084e0f54269809b028a11c41a390f50e3233743b8877b22c60b2439584f31b224d545bc4719828a0d1c87a84bf01da233c8fb817d0b7a1c6427982c90db21c8c3da923b0fef4d545ce471998762ddc2cc819d057649bc36a409b87aa0d1c0b784e1032218cc8bb870102ae324c04d4429a26a3aac0e184290e321fdc4f189e108da1fe67f889d28fef109c0ab87f7064638040a69359140d1fde9a98e7f0b7a11b4a1287750f2a1dc4164876f0e9e05fc08084bf23f248740cf8a130fee1fe4505813f0296141c5068cbd09764f9c8b24e7f884e055c0bf8a53147e28440a685f71fe2380447b844d06521b740d380c505824e1a605c2f505f12d06196817f2702067238cceab038621ac0a284710202199c25f842702ae220466e8771059240ec27988191c022d0419186a906761c6419a8e02968338040ce81990652060c01b8233016522065a48ff1162921f6749819c8caf31fc7f88c0a885344d42148b410cae220443e89fb13c122064fd8b4890fb11c47f889fb1629195e2148b4110d6195c4fd8a528caf05fc32b911113f6284233cc5eb259d195e36c87b513f64b3c2b9c5f7142110a65a084bf083210a42b989d513c627840c28685092219e44ee457388e2051474686d30db2195c3da8431244617ac75e8b49167221f4440868520d20d142b98e7e9d7b3fc491d8b0e9d1b11c42798b251fe22c3a214c86b08521b643da8e8d14a63aae3428e95868a260a746d23b259e17dc503442990d605fc2148e9502fe44440bf84bf08321244503442d8f52190a214c17f097e21ac755819d1d1a113421483d5084e399496786dd0f661bcc3b18a1d258610b2755ca531d562922746c17f097e06744358e8c9d571a1433cc5cf22d612a433c4e8d9fe239943918a07065a0d3a435c17f097e11c40a2886a96b34f2c3694b4196822d626c8d10303320f649f94b41884e0f542368d910ee625643b7874f16823a3475594111996115c8774eab884e0f542368d910ee20b244f185991cca3af2746c42707aa11b46c88771059205fc9ea8e8d1d2b44445094e8d884e0f542368d910ee20b2490e8e658dee1d142cc8e95259d2d0621383d508da36443b882c926a6173c73289dd1d7e2d02732c42707aa11b46c8877105924f545248ff114192d6621383d508da36443b882c90ede1d3c25f8e651d5613cc0c28e8d10ba0cb430e8b5922553aae21383d508da36443b882c91d5627545928ebf828a166475ed10327e53aae21383d508da36443b882c902fe43a421383d508da36443b886f70e8a0b245118599259e487474ac42b176d399621383d508da36443b882c9097e3994279909f1d1b1d2c4f14e65884e0f542368d910ee20b247318a1d27aa2c7a731c5cf1cab04cc99d4e4380e20432705d3a11d39381e0bf832d270537ce9bf93768e2f03f492d902a81d305bc46780ed01d2523c3bc45f5898a17d2095c71702551d0687393768d43242403a86a10e81225693b82708b0322542c04c75895212ac18a4c738dee0b249a74c71830a4df2627c4c5203243549bc4c379e721dbc276844d089643725bac32f1c852dae25c84ea8567029c1599382946f126425483f281b7036c51b909919ba1dec3958bf316774d545b54a37945a12e435689ee9197530438746c180de0af436092c491931dbc3b88715059204ae37b812a8faf305484c8a508f470afc86784ea8e6f) (ReplayFast.packedGroup 6 0xc741608e9c86af109c1ad81c902ae0d5c0a6814512390d6e15a84271756070c19b815706ae05340a289f713a60c7449f43579c020c9618e92d4839f073c87682b3856629544f291f914290ace0a2847106aa1c9439489591112443466e8b4a839f0aec15a81cf12a62eac4b641cf93ea2bfc26991fb1831058e0e783ef02c6022c25f8419064a0afc1ab818506b61364197862514064e0c1a882b30b7e171c05480a30e421c5438f869b05f10d6e52b8e6717410d5e0458325144605144088b78864b24a44d9898709e60cbc164872325be0d420e7c3ef064a0d5c29b8b07057e187c26c84bf083206141978a0326da4e0c1a885bf0b86171c2f685f301461c8438a871f039e0d6c1e3453790321a5c503887f16c510c630f86cf0db210c21abc32507de058c1ab832f097e14dc435d2d706690d5e25f891f028a51ac4a6816f0686257415d835706aa171c3918981059246ca192c86b07de022c19243738cee0dca192c325110248ac2fb8a1510222dc21b9c3f507ee0dcc8be4881944a2dec43fc145102121ae0b1808b07de262449584f305921c8c9aa896690bb0cc40a692ba8e5b0aec4ad43ef8116058c1f7872d084e217452b81571426053419b886b037e278c1988e0290d7436c95180d313e62924372c6e526a92176045816307de1cb425f814510ba21ac43d946b10222bf243dc81121b6034c95184b1172d21ae238814512f6134c4ab92a325be269489083550b8e116439087230d5e0b24881866890bb05144d9881117411cb6396885d10d62c1c15f87b710f606fc4e989db1fe2456423789d890f7187c25f90db2546034c43d85f70f5521ee50691a50e424312435c91d0d2e1c8c9aa891a90bb187c25f8427028a51ac8af885d057e20440ab8af121b64a8c5b485c71c5e0a3472b485d8c3e457c25f814528d6252c951895b12ea0aec2e383568e5b1cb44958a150d2e206639190c48e5b11c47f8897d057e05143968b70902301bc406d0fd2189202e05f80c7208246da3ffc0a7132240621abc35506ae1c8422c86af23051cb603794a68d2f053434b471b83220cf491043ef82c60724045868907de4d8a32bc9e11162249a1f7c1c90d120fbc32b468f83923b0232bc42702ae383c0a6814514250fbe0e487570d120fbc21381571c1e05340a2871b1a1a28421f7c1c90d12109c0ab8e0f064b053431a41838e4640220b1c3ef030612040b183250cae288c0c2832f0d1e13fc4f1468f8c4a19c40de8a4915de400c3968a408caf0fbc74b814502c6060c1f78325097e531ca358b24864b195c192868e8e5b21743dd4325865e0c94a4194c713a51a3e24084bf0d1e520c4ea468f8ce206f450e8aef1786286a32bc1010a6e531c25f814528d6187c8af8b0e87df060c0b1808b07de30fc52b94b1298e2d321f7c1630306022c25f83ef144a531c4f28b41272e18d21f7c4bf08e20fbca58862309e62f1436c83630f6a4fc491d86430b22531c5869371167d0fbe2388ff117d5060e045868902c60fbc0c1865714a61e7c51146578cae403c8fd8771059213cc59281f921d1195e61d84f3065e0b24391835105762e720fcc17d0be1060e08081830cae07e4807876f0ee21c5416486f7140e187c0c2832f1815195e0c18a21065e0c9450841838c3e040425f814508e24cd4a35853717ce403c3b882c920761bdc87481991032207480c817d091a060c01b8599235602cc35486b301c217c40e18b1f01e2377a2f8c34316c114de30f84bf09e60cbc36786d9066a10c635787b5115e19b21f7c08b02c60fbc61f8c872942295a1f7c08b02c61a241f781c326c50fbe344842702de0d0c46793a702fa0fbc24190bb01d2055c1918e4f1b5218d21f7c4bf07de10c48078771059218d40ce4431987a29546359139173d0c9625f85f70d1e480a0b1c3250e5a52f4045865702c60cc46b489f305764aec0a68a1282c7022c39694bd064a195ca5e89e315fa0aec0a2887f10f612fc1aa87210e461c9435782c920762564881819d0332206421890ef0306060401b853708b2058c3348b170b7e170c2f890608caf295c5a68c1b09a705fc2388656870f0e1c91143258e5a134ca4194bd0ffe273c19289d28fff187ca5e8427028a11c499a815715e20aec3a08b01058238ba269c08b09a61cb23fcc59900d9134ea5e87f902fe21ac50a89f509a644423fcc9e508e23fc458c47418e824062396c08b0d121cb40a684270fef2eac0ab89008e5b1cb45d58689084e0cdc0e181571d92383c19886348e5b2eac34481c30e37109c65989d28e33064419e89988dd71344166c2cd22651aee05486bb20291a5e2fb88f68cef16b4955467388da26b232bd057214244422fac2c90dee17d2322c4c91a4115ce02783f48a3b03bc92d86768a07173c011850287ff17dc91542fb857e0aec4b142f5830a0bd431182fa866b188c0c283510e421c8c38a82c90dee0be49f8851c864b05342fb935511ee1c8a0fcc14d249d022e755808a82cf01cc51c414b8bd61eaa045c08b03f20cd40a5846d097e13a41a290f502ce0c941c6c4bf21010c9648c8977123d059e23693530b7a173c0b3832502fe102452483ff14190c963fc89e282cf2464494817f07fe24720a5c08b03f20cd41a290f5039212fc49389e110162034529817f057e0e34510832d272e52b45a08e071d66)) (q (ReplayFast.packedGroup 6 0x258c50f4635839218d423e84cf0c06499c1a192508c6b30d46088a4d02ae0cbc0a183431c05124e4ec84d50256022c31a847d03924d8c1a1925109261a6a31ac9250c6a036c0fc8bd68c6b072461a832f06864daa27fd1a50e424d5226ac12b0116276426a885d09fd14de46586ea89ff24948a98537190630e40c28bd689ab04ac4ec89e913ee18d44fc81c90e92135452b9099183513563a48185130a25d426687e9064632649b1847d09c6188c26a8a150c2242cc93487f289ab12e426a8cdd09fe1dbc3b885eb0e3e0b244c889608e9312e45128beb08ea33740a1877b0e9244fc395949893f32624495909912f918d64ec89e913ee321c262847d0c6927de09584e302de0d1c89e93a708fa0d1c0e494b5174649442e4926693d32764095808b124a27a429b8c83190a30e40548bdb283927a6045812b124a0afc0e4821a93b304ac48149ad883e1fa426690432061261605484c308fa50cc5e7877102720b243a286f7247a1234247900b06c6110c2f586411836050c52b4961883e12341e18587095d1586822856108d10f7e86b93db20850c0e2668302833702a41ef91c48257531c0cd808b12c2261442e812a91930cbc25c8625293642b2095cbab0cce04ac4648a22825726b45d586670c3e04ac19189e90d121d0415d89f905823e524d6cbab0cce2884464c32f06460d0c3448fd08257187c25c832f1192526c5e9812b0f752616045819b1756258423e8985097233743b882c913b2180c4d649d9930a337425c896108fa1dc437b82c90be235ec0be8991033a17ac0a1914117d126b62f88991893605f468c498592c221744b089851876305c312832f127d2616191847d0cce03b41a185f1202e126c0be868924ce3f442f5832f2282482c5f34981a74a1f5a4bbc60324cd25865d58961149a44ec50f49619756258425c8cdd12c71dec395877105920d3c1978be50be2050c8784961975630d4312832f182224fe0a187d78e120d3c22c844b21fd13de20f938d2111066ea63808b033613dc42e8bab0fad217685c919b009e21fa27fccdd0ee21bdc27f463582de306461e8a5521b218d416485eb0e460d3c19589990936063493347d799061f5c61c44f789ee1fec0cd808b127e11f44b08bab12ea258c66e877105921bdc07683430be2405c24d817d24ce06742f5885c92eb301c61890991485258e52b895b92b613aa4b0c7fb190e306463c8bab187a295491d90d521b1256e3b8891d85921d1437b891c929b31cc3919376927f14dc6428c830b3213ac3b882c90dee190c8818c9d1829066e8a9819b068e04cc33f816f274e138c89e847d01da17c42e490170936499a33cc6791235247696785eb121716644858642923716649f9890b976e440c1b18bb8920b0ddc221419b89ee1fec045836f175624144808cdd0ef61cac59d90990335216e42d8be4920b30446408c3524761ecc36b90d914992406527874b143d13de1ac84f6919742e4301847d083e499c9e8812d0c52445430d48b183ce49d468148af8c2249a2440c1d503ae0a8227bc08b110213da166c60309a21a0431382cc91030f548a985372172466c1be887fa85a17c227fc4ff02862fac69d8c1a89ff0b2485688f7187d13de5d583d5011613fc29b847d27c2133443f8a55144a295c40a85f1068603a40c68a3b09ee499a43fc08b07aa2eac27f8537099a11f42f8817d031a499c2f58635097233743b882c90dee067442ec1430d772fac8118c1a8c6b30f4643890b183113fe1ea808b09fe18d40768429099a11f41a490170d37184493344ff81da0d2480b8507004613fc283802306920f5404580db120a31f40748b9918d24d54392873d121113fe23e84cd02de47dc9d384ff0b92054c8284673a10e16ca31ac0db149914de06d8c8289ff0df42e4888a870f12fc1c344f388b2407a26bc61f22bd0e3626b91be8567091c6b841cf894e06ea0b1c5612089022e0b1817b039e0afc2798537071a022c4f082b310ba2842279c1cf057e022c25f84f309fe11b48078771059214dc4d685f102fa4444503832f142914de0e7842702ae04040e481451c0913fe0458163039e13cc21381570202072415f83430be24b14a3484930956034c27f8a55144247f452344ff857e04040a28e0f1bfa380440886bb0586194413083f7171d13ce080890289b34d545bd44d3a6aa2bfa1a5c2bb28e9073e0b1817b039d08663919354839f073c04584bf04320d2c26984d9113227548fc8a0689b312fc512909f13c9134e51089e114aa0cbc27f434b8696403c8fd87710ef60b2439584f306af4d54579434b828a022c25f834b28d63a5c591434b969652c461e4219839e022c10c85f102fa12fc1a5900f0ee20b240ce91110c6a35ec503434b8be212ac510892714aa27c419780ed0576280c2de85c70826291a10cc4bf028a08642f8817d033a0b24391877126aa403c4b14219828a022c25f80ed068617c40be819d0d9e0b2438a86af0e461dc48079355173e2ddc197862506a219b417c82ad0431073e0b1808b02f6109c0e7835706960724481815709a6249c48c91f91239134e0a28dfd1c020fbe18e82c2869712fc5d5834b07de05344e98a11066219ca1f7c35b13c2273c1e3c713201d0d6e19892ba8697070c1ad8427028a0d2c0ab8dfd1c02383c3288e0900560a0430b8b5086b7) (q (ReplayFast.packedGroup 6 0x27744e785990f32100e15d85dc8433070c10c840309aa294c12a8c3a89ab0c8c0bf935917ce28843b582c90e464d545bb44038432100c47f8a53182e050c486817f26a617240fa8b9d05fa4d543fd90f28807100c10c449381a60ab4093440380721844201440788ee33ba201c1f526a616f4262817f08fa173c01182fd0732100c15d8355123a1c8a201c17f13e22db45ca876b19de0f14367844917790e666028a3f07322f343b54399a6aa2e3a17ec1330fd250149e8919084332c545a489e1098a0bf459190d90592086457d42fd90f221d49a985c903ea4d4c2de8b4910ea052457d87e926aa0aec59e87270b3249ba170c5ff0c0a0522162c4eb0ee20b243a286f712150a76050938a830712e423e847519ba1dc43bd82c90e8a1bdc395899112364d54a4689ad15ed05262819352825729449268c148147022c005812b01b60524051890102c2443c90c832d17c9052625c814909d61dc40c182c9149e25ac60941839a1a060c3448c15193a1fda0c1d3530b7a036c25c859909d61dc43bd877505921cac3ca921d0bba0aec4f781431675052606d8b451626277c2cc847519ba050c9f993a30ee104ae045800b01ef32045a1817f182229343b582c90e464d545cc40a3968a1d2c590400b892605ec00540658c061fa429b400b811604ac249800b00ca028ca4084c70902138c07b8343064605240e08183144627cc19782bf1a5e280c7e880730b8e185c51c86fb1491060e1918183065e3f2a0e0c41f152d060e5bc818317d1052652b8ba10306306a07bd4811366261c4948625065e24fc4bd40a389260194045812b001603dca40800b09020c8c0e080a30292187c1a1816f098a131c20f84e3160e286c3d585eb118e49a4681901705e203f48ec40a3944a028c4fa41c183820d0c0b784c7057e0d5439182c90dee17d48a085eb16a6352446392690272013c80b82f1102206641428291053a0b1a0e0c1c1297643120e0cb7b17d6060e0a1881082930cbc9cd818281ef124ca4084c5025603dc495891f065e21aa07bc0f702920cbc0a5d39b0e65052630f84c512ba1f743ef896f26aa050c3a087230e4a0b2437b89590ff2207207bc98912ce028ea5d935480cb022c095849300160c8c045812b124a124ca40834300ca055c7e58e47065e216a032ca51182a327426a400b8146002c03280f6827b210438e40f789c60644951833d02de4e9c86d80d3027a03cc42084c7083e462424080f709ee05248ca91470ac21df48218329095e08941e9831b0ace146c16282d10bd60c84453903f201a014c1398139050a184c0a540f789c60644951833d02de4e9c86d80d3027a03dc8258841098e107c8c484810d3615848ec808307320bc428a9115058a0b4493488a70bd60c8421f81390297052c86282e10e221c920a5cc0d16de171c4e8413d934a1b944b240658016028c09e92a321b605bc825806506724e9c30f84c51082131c20f81910902138c0e091950d36451c82184af013e052c2b341c1898a0e649eb814b24d104f60b78339274e436c42084c7083e064424084e3254603cc09e84f7029246548a390430efa12bc194809f07a6159c18d851b0bd60b44190914111f61ed481f872b04e6060615683548293131c20f848123b20bc44578948827b4a8c0b78339274e2104263841f03221204271869b23b20bc416282d124d223ec2f5843f228204e43d787b50e221cac170872d06a9035630f840728921d44362896102ee11648cf40a3924a002c051836f160e0352051c9250016028c06aca4f1826050c43d40a3924a002c051921102ae035452290db13de034c27f40d5a1b6034c06a814318122cec8d2872081ab0afc4088e2f17260a340e040a3814602961e4833d01fa23d420840a387aa249415f80a3146a2ff40a18735294d028e15f80a3148a171c1c590db01a627bc2b6869e814701c44068143115a22ac087400b8c6a0bf48c486eb14ae13148c48a15102a204c40b84c71082107c0c8848109c60afc0cd8a430d3628ec1aa87210e4602943a782c90dee258409c813d02922d4c2f585ff0c7e19044d685950b26123c30e86210aa6067c6e7908d0146292c00580d522e102964208815098a066c521869b083e131c3f48a151026205c24087210e461d3c16486f711ee25840cc9103033a190c2f585310bde029405181810b262d4c4638019025a11a41ef83890732292c201855301aa4182375c63505fa21040c8918909c61bac4898c1b057e050c1aa8ba70e4601c41648c6d03321a6c0548c7a8dd74624375874902861314408819b17211bae27191890322210438e83d50dd60afc4089407294d1d26262819b180d1c760f393d10d351bae0a188b71166043c60042fda31224ac4be814313661fac20f848109c60bf44d0894d12da05bc86d846901a60e24375899d25e6269c1e282250806159c38e87508dd7259c15d8d9a8acf131c8ca833d1082107c0c891890902138c5a988c724d204b418d87170ac2410c88a8391011a159a17ed18912561fac2638841083e064424084e30fd21a6c4ce816f0672436c1ef846923b201941cc82f1222a49a44b380830c2215b417e469b8902455c1b88d030bfe183ca0989ac8c6b462460a8c9d14a2249426ac8111735124e095808b09aa2764249885d0c6a12e449280db015250cc3b882c9242e) (ReplayFast.packedGroup 6 0x2d4c09c82fd00da05fc2628b530272067416487230256352402782eb0c762104263848109ba231c93493d1285a04b426c909703ea4f5c4d684f706aa0ab415d92d517221b0c9ae80a109150bf62628b4085d7131c20f848109ba1a1483490cd0fea260c175911c80db01b4538861114e22d4c26388c7025e04b49e88139090249a4420841f09ba1a143438b4d13c62c5c57e898105760cac1978ba705e22c9403a820103ea2ce48ca80f7a0860c4c292406d94e2131c03680250c22231a036c685066a184430f863b1082131c24084dd16a6352446392690272013ca16812d212e03dc036832305fa06fc0e08cc519e6274c578806f12950bf631d83230c3e040418a8b0f15e627541aa8ba70e821c8c03a8b0305922c7416081991a0602846f8406d898a18ec0fa93d7135a1d041aa87230e4a0b2437b89590c861664a2d89db10ca219c03640f796a604e46a484c50c76131c20f84dd055a0aec96a82fd15e6089419b80f7262e09cc57b945b0142122c0cc43358d0a279458c8143110622142628aff09a61c8c39282c90dee2564881864327de1fe218ac4c5065e0cd217ec32f08621b4217dc0d7098a4d543d591a90e410b1607d81951b9d0a76a48869a82570cc421887b681ef131c20f848109ba1fa468183df23b21584978408b814605ec045800b014603dc0bf8eab02560a746378a4e853b05fc637948314a104ae1988a51147a0b243919355173503de5a2886d10de277c2628eab168e187c58981430e8203dc1aa87230e4a0b2437b8959103a16640368af881ef0aec57c40a38146002c045812b01ee0a720d4d047112103de0e180f7217212e40a78139058a487416487230ee24d54274844d03520cc44fa42c582c21e9207bd0b927a2466c1ae804f0f4e3504a168603099e11f4934814f02720b1417d80f71192275466e877b0e560d5a17dd0b92336013c301862d066e0c6c18a943d063a0bc418d827b25aa0b3674d8ea705b639aa162c9d319ba1dec395935515e10a7609590b92336013ca168603099e11f4934829d02fe053c09c82cd058a4c94637810f14a90b360bf90b902720b3417d833106b631bc50042fb82fe29545ee8161056a44846f9847718f2505c63542cd98322e9415a835a858b0c746ed414fa1724f440a7429da17221d40a78b4b2336180c23e8139162a21d4027835d099e070c3d39269285a27846a0898106560cbc1788b230c5a0c6c9df8afb212e09ec58492d52509053e85c919b009e0d7430184cf08fa107c27090f71a0a189c340942f059a181c8d185a523be003c99e8b5e82570a740a791350972070c095833123ce20ac9a493bd143e27fc18e9398853b053c25c84eb0ef61cac5c64183a0b614e20a7cb4302fe44d4641833118de2932087c17f28ee4f0a07bc4b913ca527c59340a38016028c04580f7038a043c344818326c612e40a782c5053a295c19887a2853b4d5c4d9414f829e34341f0924d1255060e25c82fb021e140c0a781c50d123b04194823308fa252c0c189190fa61f4425c8cdd02861dc43b982c912b201b44a3410f821e05fc14e82fd029e25ec926892885fb053c099933b08fa060c2e78023073249343e282fd12450e662e7802312e61f6417ec5c905f9043e25c8503021e0bee8408956821f053c23e818312a2252c25c8919202217ac17e40f78016028c0e2808b05f61a249b180f726c2043c9ab8c86821f043c0bf94830a6e2952087d357136103de07b8b1512aa2d245a5810f0cad0bee099808b0016028c0e2851b05f60e6415f933b0b9e31fc06b932c8733022c00580a30a360bec07b81c502fe1354262819b073114de916876a873300e430882fd07310bee045800b0146146c4d7897902fe249c3b582c90e460bec1aa451b81ee2c544aa8b4913c2043e262819b167a0afc439887702860d540878723166e49e447b429d853a2492281cb45097224940cd80da89ff17ac5da43e192fa34344bd429d97ae036a10cc59f015e4e2491a848d07c1060e25c895a8147002c0e180a30d124d8c10c8183053a0b149ab8a56858b4d240b0921918350a766868ec106520a741608ea9057627d214ecd0d02c2337490c877b0e564d545b841839d820ca414e82c10306273a14eccdd0ef61cac3b882c908ea12e49aa8af1028644fc0cc835500d60a7210cc1c3043213fc0b082c5190e0cc49ce42c58d120b1227fc68926c64d5c52a42c582fe4d8c9b089a90ed60cc4164872326aa2e7a10cc68903863b0419482c115f6060e15d8ea88147002c0e180a3011608640c184ff058a0c8c28193591445140e0b0910f24320cb45f442c58016028c0458219030613fc0e193630c22028c045800b0432060c27f85030646070c23e82c5068a0bf4759832d1435140e099847d08ea058466e910f24321dc4195832d113a226c16487450dee19fc2e482fd0cf22f8a27fc4ff0a0612e435689f28a07058466e92190ef61cac9aa8b6e89ff13fc308803889ff13fc23e82c505fa140a162c4b90589140e25c86ad13d913fe23e847502c2337488792190ee21dec19582c90e8a1bdc3959187243a19e49aa813916ce1844a0241838432060c4f18cdd0ef61cac9aa8afc8307060c19181c31d6d0bf6099933b0b9e008c23e84cd279e0bf20c1c0390c224d4c2e7802316ba16f419d813309c207d417e818313b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3542ac816f11d223ac0ab8143090213242c983c902da2c1481a842501ea03e4014941922a905b600584c902de040447488eb0902137462480710ac2339464983231dce05b22c9c00b099205bc24084dd18b6171c2c9800b18b6171c0808c4900e2158419190db01a6512439c8909170903562ac861f22be38ec2ac861f22be050c00580d506de02a40cc86d3170225640ad40d58ab2187c8af81570286120426480d52422002c0b784dd18ae171c2c9ce471926395c19191470322411206ac61f22be002c264810102de238447181570286311403885610646436c06a8c5701f23394649816d80fe17bc2d6918081ab0e2c2c940cb8016039c06a80cb298e2652065c16f20960e242ac8143001605b462980a903321b3c3a780cb25e6316c1f8c5c71995032e0058c530152040462484570196335a0b6c16f001623a4420841f090213743f483f100161fa4080816f11d22104263841f0ab2050c62480710ac20c8c2f7816d0b8e316a2caccf31d6a38020b6c19102d9035626385590016039c0b785950b960354a2a92f3131a1d1c4c740d58ab2187c24080d5298e1314005898d131e166432187b30dae4364951897e81ab531c06a45cb82de210420f848109ba002c91387e90fc6167c1f8d1471a0617fc1f8459f8016489c3f187e902de2104263841f0286120406a898f0bde25fc91585eb24ce06341a191ae81ab002c4c5847702de412c1c484c7028613742e3858701aa11642cf897e8b2b05bc82584c5098e120426e800b01ce16540cd85cb25e631342e385f5183e06142a68b7e8beb0e242c3844b028603522e5c4c5033604040b7904b0712002c22b8c4100e2164c62692a3064634c22cac16f1082107c24084dd0fd216548a38d0303ce17fc9e883f18cee14941e583f08b2b1fa40b784c51082131c20f84810016165446a85cb188617bc60e81850a9a2df22f7c48109ba06441ef45cb82de412c1c484c70286137400585c70b0e116422580d5183a167e0c290e481ab064486d80d301a91656080814300e2159e2b383230ac1164e0a185c70b0e116480f810f8d8a1b1c3a782c9021e10022c3c61f233e19a42468bbf0f75159e0b7884106724e9c2b345619c8e3ad4698416d898e107c24084dd0b0e0014806856102da01fa2c3ce571d6a350a2acc00b18ce1564630857b88e23fc22acc00b18ce002c2ac94c7132d15660b7904b0712131400588ef11da050c0cd8c550ab2312c23b80710ace30a486c922b0da617ac39e868b1a91159e19c83150bd623dc8a64559801623bc47684dd116230a42a9c1910d350cd619a817b07fd0cd619a83ff801628ba19ac3350016275c191800b142e28c45048553145a179c1ff4553a98e002c490816f083e002c4f5848109ba233451487e91162289c2b6911d1fa90cd600589d70902002ca5e90db254642ec5188a091466034c515861f066a28b4901869708961eec2e38668866b002c51589211002154c3d491410bd60b1419a8a288aa7002c8d28a2a8a6f17dc8a0452f8b3228a228dc2b5223d140e6a092f289b305a40c6899889ab064445344d3819a1334941421f8dfe087a1c3c145070d122e33b83f488af3ad440740cb88f2131c81f80cb0f4e1bc2226c32d0dd110c60628914880f08f42bd43e197b2091442c43dd87b2237a1cfc1110dbd0e661a188ce86f7097c94043778a5e20221b4c8810b950d86260848a86bf14249d8422da72608b21adc06b1a7d0d5e66d8f99020e334219ac0a907b90c56263847909ba107c93488c703ea0dec0c9816b01ef22f407b42c5898e231c0c9816b05890bf6832920680db0d2403642c5898e11e420f84dd06f649a416242fb9a7e0012175c1f50291060e80d8dd681d7131c20f83c91b9e03ac0c980bd270a0652095d03f24e609ca087c48d0ed5028e15f905881170d7c1b0836880db18bc33d4053a66e4b3a005c00b0146022c095810f0c0601b40c1833102fe131c17582bb06b651d495f835121a604e42de85c701a61c84392844d08ae11640b0879714921abc39e836300a619bc817910680a7014c51c856d073d0bae63789f283073aac3018c1b14ae050c0368161098e2e8415d911f08ee31b40a5c6112199043e051808b16a604e400582eb025601b40a58331021d052e5a984c7118e04b46a4804f285a4f442409269108205fc20f84dd02960b140bd8a57174230fc15d832d03050b160fa833727ae03da0a5c4c70fea0ddc3438c6d14ae306c5d0847702c20aec890412b8016028c045812b1d5601b42f5855902fe0b140a5832d17d628943b582c90e4613620a5c55905f6052c51242fb8c7605fc29c89a90dba1bdc35d42c59d5601b42f5855902fe12041628815116a050c308902905f90b16755806d0bd615642ff84c50c7621040bf84c7083e12041908315066a0f540f3843f06ae1c84391905505921bdc47b8587033e18fc16280a10b22166c1cc89f5140a292c9ae82fb058224aa1ccc033028604ec8b488b3116e3004607875309750d5e1ab935516e2101c5c5433585fa0e6439182c90dee4b3c19a439986ae4d540a18b7086af4d544fa433594861dac60342fd898a18ec0ce88f70db21c8c3da82fd0c7d0c5631d8eab00da17ac2ac84c502fe120409c819d11ee1b6439187b50c7e0bf4189c61120510bf69aa86c28257022c051800b00da) (ReplayFast.packedGroup 6 0xcd40a5c31d264903de0b0817f0016131430f89a90ed64c9436790550d5e45a40698b830a9a43944c9844b05824ecc33440d58016035407b817b17ed03de00580d502c205fc26280f717e6051443e40f78c3e131400580d5114222940bf813d17c20cdc07b8139033a1b643da91410c8617ac2cc831517dd03de06a800b027a2f8419b8225098a18ec452817f16a61ff43cb85eb0bfe425c8a087a90f66415436b9169033e034c05080f705824ea497a836926ba08042e885a7254103de0d281bf03c9035606a80f702f605840bf800b18be3a4c88840f7828605840bf800b098a187c2bd876b03d21b3c61190550d5e45a406980f7124a0b0497a85bd0cd2112c87240f7801615345c040d5828605fc00580f901aa03dc6138333066903de07c800b11d22104263841f0286120426e8337029641444639269062a07d40b5812f18a603dc2618b85232a2ec403a8c48829703e400584c709022e140a584c30626314a0a5c14300162ec403a814b18910cd60b0817f0f4214a4243912c81ab21042638143090213740b0817f0016131430f89a90ed607a419586cf0db2415435787b522d2450406985eb20a2231c93493d102d604bc8728bb1089611dc33485bd066a307481780d4866b107c0fa80f725ea465416080f485ab0684032800b18ca0b540bd8c6685ab002c5fc817f034a1dac367905522d2034c3b586d312b2002c2bd8c61028605cc03582d503c90c8685c8bf285ab002c0df82c1024602840628c550b320d820d0c3ff02f601940058a090016039c0b6817f09b6002c51884c50c3e0b545388a2d0bce106490185f708de450451387a90f66455c38f86d70ec628a40d083d708650b560b6800b1462187c262848102fe136c0bb892105aa28b420c92030bee112c2379141144e1ea4357871f23060f0c2e38d1314550b560058a3105aa04f450b42d58016120451881771242187c262880302fe0b5451485990e8e190c51587b30dae067419b8225058203c409c8b530ffa17fc1b440eb8fd2131c20f848109ba03ac1e484ad20860fcc1ef839506fa4ba216ac0c5098e002c400880305820b1430785ff064227ac348935d040219da0bbc4c5034a002c080819b037e2bbc514416d801628ca09ecf392889043e2e39242813717dca4e911080cb026c005806502f62fd2032c00b01ce026c19a814302f62cc4632806502de217462e810f18a2254c612813d18b205b4623848323fd05b625f814324461d9436c90d8827b18940c284bf08320e343ae410f80162e0c0b784e311ce23942d784d1018a043c6128185027a311c24183f7086243ec25184a907960f341ba9147010a0c0416a8524827b002c62e84bf2149043ea3c86110e6d01960058335013605ec0a180e713260724032815718ba380425f831d184a06142a68b8280cb0cd404d817b0392002c4c98c65166205bc3ab8c25030a18940328c472172466ca0b92f30f4e013c6288c8d18b1019600581c90eae30940c284cf1326138c473814300e22ec42618c5108fa019430b81c1170615b467b40f98d0e29c207ac0f512be01d44c540f580e201bc5be40d5a83e3082065c60302ad026e19a800b01ce032c59880d50016026c6288bf518c6319430f915f18ba050c262816f25e6316407a8993175630940c286d10d9e0e34228844721c903d60058c63098a040405481c903321d5c3678c250646061464c838c81ab002c04d8c5117ea03544c9800b188e318c632861f22be317423e841f01f230943ab90db01de045c07a40f98016318c0a184c5030a42945c140f582de138c0058c5923b22eac612844f0b7a0d0c290409b80162fd46318c650c3e457c62e847d11ce239404d8d0306e217fc07a8993018a505424540f5801604040e488b10eae309204dc00b17ea318c06a89930016311c04d80c518ca187c8af8c5d099a11f420f84e311ce23940b7846901ea0f241cb83f306fa0d0c26c94c281eb002c6238477028631642e380f481370e241c5809b18b103560058c4717ea050c0808071039216543ab83228197002c07380cb16222ccc59a84c50c3e457c59780d51656166432187b30dae1d343b5848d14e2166426283db06c618446a440d580162c4406a894f0c3e457c59784dd01f22ca44589491027a2c6a07cc00b0c3e457c59780d5129e1fa406284c7083e131442f88610902137407c8b2d079234841f9859106fa190c3d986d721b21dac58d817d07be119c97440f988ee050c2e3838b01eb161c22c810f02ed035600584c5090204040df819b15de2caa065c4810016039c0658bf717f2131430f80d512e219c40de8aef17e22fbc2e3859922de10b206ac00b17ee131406a819b17dd0356080800b17f22fdc30f848101aa055c5f9814501ea2d9415e806f1c8e324c7178ce5010a098c5ea40f580162fdc30f80d517e605140ab816f0992040445088a5090213745f680710ac20c8c0c890db01a603d45f880f919ca324c03f91810b5a0f7a07ac61f0b8e469437686c509e5035600588a1114a2fdc26e80d502de412c1c4800b02022fdc2628bed08ee01c407a81390acd03d65a987970bd60d8c32091dd07410356458855317c1032e00580e70286032c0ab80d501ea265472394bd064503d6065800b01ce03540a180f518a602a40cc86d50d7e2e1415e806f251903d600580e70196)) (q (ReplayFast.packedGroup 6 0x5e619881610016213c42592d1053e0d3c225860b0c1a1224246848f030e062439087230e4a1f5c82a93050f821d144ac940315c216f42df817901a60154017902f27d64184567836715b1156634389ca8aa7058419883510e4a2564a5b92d08827104c20a454d805633e2209c41308ba125c27a45379bc2040c6c444db82c211d48b240cda02603320cbc4db108d032606481968a533f54698839d1fa5148631485e9202513166dd84c51f1513ce02181f089b7002c47241b382d206ca262c1051bd5033668585a30199130ea6d8d7087ff0ffc77c8d1f04263e3225fc6150cb9122e08c924488df189c92544519dce0202227c061017100b602b802c88830a246f64433893217ea216c499232d1096682828b21e9059e4cd806f02cd106620f88d0848f3f5c78782471b7503fe23c88508173138ca5740b5a08206ea001c0b5000602e2031c0ff00c6420a016c02d00ed018e03180fe87ff0ffc68082151e210ffe108820f1a650e0e1cd8382829700fc08d94e2816f02240a580b687cb08cc220436b806e52241b543dd806e09141ec83dd20d602e21edc55b22850f5e49789b700e229e21e5c2ed08d10e862389056872f15e40fe90e722150e361a787c10e410d8601f9302866b4f64563433384660b0a189c921144e01cc4f542fd8d32431a003c007095d0b5691d920d21290ace0df8ec0843313046f341e983d22c2c2ce8ad883d3166c8f0417795d2166456b414ba0fa15f209ec2451bf902b60158e08813748ec79c87a880cb002c05680650136055c5388bf48137019405680f702da026c72781452172002c5f9406580ca05b405681e9013502b605680f700161a1c5fa40ad81ee05b40328233027a02b40ab87a7083e133c0bb919b0c0611f4832804f24d250b4660814b0466409c331858d1de507de0a9942d262507d60158eba82ef055c267841f0f4e08cc8cd860308fa41940279269285a33040bb81f50297191c2a3814a83eb08cc81386630b1a3f3a0bbc11d198902b6032809b02da03dc3438143001602b471582b1170502b60058065013605b407b8143027a1a1c85c823318ba02b494081771c2502b60808143015a047470040ad8466509c16a8da3015a02bc8328441233a09ec7228e4919c638741ce8e8f00ae0834353413d8136050c07b816d00ca1a1c09e41e79d760acc737414b87d2052a07bc1f501ee05b404d800b17ea002c0f38e4f028a29c45f941f580ca026c0b680f703d3050c72781e70016050c7278233170607749d58f1683cf29c40ab40f7813601940b680f70d1105de0ee8b82827b08cc00589930392029c70081771ae103de0fb800b17f22fdc262861f01ee04f40ab8bf3028a07d480c90d503cd04f607b800b03ee2fe45fb861f098a08cc2cd90190f661b5c09e81e717de16dc0fa875f015e36f20f3c00b06b24514588413d80162fdc30f90190f661cfc36b84c502721e5c1b1813d04322fba09ec4c500162284452835903ce2c445f6817f027a067c5f080a101d62d944848bf081ef002c0fb8bf917ee187c4b880f717e605143ff40f783ee002c4b88bf917ee187c26e8233083e131c0f480f683ef050c0fb81571c8d07de11982fd0286002c0fb819b0b6e07d43af8dbd1e2602bc0ee8b7e83ef07dc19983130c224f443d3847915de1fa4420823305fa131c20f84dd1a92231c934812f0ce60cd408e83e51de60b142c643358466361c7e783f720be09f463a433381ee06fc8ac8143001603d42ca41f78ab2531c0a183130f4e08cc00580f703ee45fc1998995056e029c1618da68667002c30f83330b3e22c44bf433382861ffa189c61116a507d6119819b03e90b567098e4b048e357a0fbc841032208cc17e8479098e107c26e80f70fd219cc0fb87a727a245fc6c38fcf04fe0cf48bb8573208107de7098e4b087e090c123823d1c56357c8248e2282db026c005816d03ee2fd43438a7102ae2fcc0a28e5a83ef533403241a1a71a19ca0ccc2091ddd05de3d3917e82db026c0a180650466002c18f816d21da2cc40bf817718ba11c45ac911082ef01940b68233063e0ca400590ed038618b423e90b90c06133c0fb926724d204b4097833717060c6c17881dd056209ec735416d846605ec194409fa546027a04dc09b07fd05661e4938f21ad026e0b68065033205ec119800b0652026c2db819b02b2002c50481570bce392a0acc233065216dc005819b05fa4f1478940f78466002c0d0409b890208cc194817f001605dc0ac90291412200451884c50c3e406404d87a90f6628b479c86d705fa285c0ce82c5027217ac4f581e701ee289a0bbc481001628c40bb8920833305b40cc8064834303340d085b71b7a066e2cd859d18a50666119800b13ae28240cd8a2d02ae179c0cc86fd14620ca4901846f144e45642cd81f58b6e392a0ccc00b1412066436c87b50a6e05ec518419b82f607940de800b124208cc5188329098a187c0fa819b145107d60058a31098e107c26e823303d31fa42cd8c4f02fa19cc7eb41a18016029c057898c8333002c0de8199014e24820a5d0870b6903de0ee856d1e2a183c788406580ca035600580e680cb01940d081a500160b5406a81c317ea050c07b8c6303d231740ab8823029638020f4c06503420b5406a800b17ea03dc6318143034a070c267847d2336180c9349097198a) (ReplayFast.packedGroup 6 0x5fc0b0817480ff15b4673407188f2403402e807e80c34ac4153405d80ba018482540178d0e1a1410c801703c601c414f8329064652f424087ed00161374537881b14ba26d426b8a69083e131c80681e5023e0454112833725ea3b9c1508563032a164c040429f80162bb4536867106b22b8456c829f297a2ada14fc5c700160cbc312916f0e42445c54142198d0a1a1c19180170016078c038806b043229b44a190db057e034c086d0c50e4e1afc086421980e2005c191821900160b1418a894515560afc30590c5053e2b6a18ac01700160c542cf841b0ace4a8c3da86e314f90b160df8396853f165439142198646005c00581e3139626d44e683150b46270a00bc0170bf60a7a00bc63b03c601c42fd882f106626fc5308685158e086454e832309ae2b0400b8abd08ae1d1c55f816f25e5005e2638481201a107c0c884dd0d36005c227807e843329841ac821883c71a140f183270c820c9c31a816103c611443f6800b034a01c403584dd0c760ca4240834b09de047c08a85591556214c2dd8ae7083e4034162858d0b321304994822506560a9c150805f0402195c0ca859381ca4112162c7ed0589156697a85bd083b1f0420e434b82c2002c0d2806b15de16341a58aab0b760794573434b898216640b0833126510c9e22881e3001601c42ac89cd0c760cc4240832906460c9c08f811525ea16f41a589b6864f002c4e6861f15de270c20d8567138a1ea435789fd0cda125c193445183c606940df84510b2619063438179801605e457646358d0e0c8a2c9c1e3034a06fc0388397872e456404144518016156431d848105fb002c4e5859315de270a0f1c68700e2137419186350c8220bc4198a9d137e1a142408ac709ae2b0420f84c7201a0bf40f18abd0e8e2afc77380e50101078e2408833105e078c263900d083e137422842fd937e1a1456384d7158206940df82fc82eb11c43bb814502e9195e0058adb150a2b442cc82bb0ada16549a5463589ca18d4562464189ca18d634280648c5f2cbc0058a688c43002c52f461d92fe002c49a4607929e14be005892c88ef2ca40058a6286f3262c0058938864f16f48b540bd817a0fd214fc68715890a7673d8eaf05be39b210eccf11d46084c73541a18a5e28c2075c41f034101c634285fb053e26fc54e882f10662b1c303868706520c8c562861f22be2b0403881bd14c203ac0f18abd0e8e2afc5e0837901c9078e26e829c81d72aec23b80eb157a159c3a387b3157e078488682c101e204e4378812281d720bc41980c503c603ac55f41e388ee05843508a7680e31a1c56289bf105e20cc26e8937037e06440388abb0d362af43a38abf0c2e4b62038c071064e078c10e4607853e17ec56389bf153a1a1c562861f22be079456042fd926e131c24089bf02c22bbc8268abd15760bf42b345fb89ca1a140b64503852e4952072c0e50a0515ce1a181b7a4a206da0c1c183234108665308abd158e19c42cc82190c3e2afc19a86e0853f0a7c31d800b0d0a15cc2fd87ed06b2181c4e68a6f02c20c8c555858915ce0b16005868510a6184416245f58b360ad49de85f521a5181e31d832906b203140058607136a0b044db8123057603c4a3a860f8b8e2712303c0c50582048c06980f10c0e0cc42e094028c1b4d54539460786b2002c52c86e514cd17ee24085730c0e17ec14f863b064615cc00586851556251415f860b8322002c42a885309ba436c4e680d306aa1c8c393903b0d7e072c573869b1c862b422fdc5fb0ae61204303c1bf15dd17ee14f8573062b187c31d83230902002c85d816f06724e9c18a89171266457c2fd8924862b18ec19190db01a6002c18a80a5136e1b944e243158c760c8c86d80d3067205bc9d384812176002c0528611218a0c54390872328be40ec55181cb15b917ee30883148beb122499345ef80160ad415f89308b97002c15d82bf125d15ce342829f0c76002c2b98323297a16d45558a6f15b6172c4e645958dee014c2ca45cb801605842c48ae70016014c39185bfa6aa2a122dac00b0af2161e2c689c28af3159c3da872b00164d548858a588ae71a1414f863b064615e42b98587001627342d1c00b08364a8c4e24573853e1a1431d83230af2002c2cf85a30b2a1ecc3da87630e5643142b989328b470a7c342863b064615e42cf80530e464d5400590c5125d167e0058adb1276431439090db2546034ca2f8ad28b2b002c2b392cf155617dc5734579872e002c2c385931369014e2cc86f700a615e22c9c00b139a245c2b3833125b5161e00589c2872f002c0df858d098216642ca81610b260e5c2c381e50b122b9a2cac00b14de24b42b390e721890e5e00589450f9a1f241cb459380162aac2c389328b1b002c56d883d107629942478aa08b0f187c15f833102c2434c804848916b515f61b185798e8a1bdc5db457383962492247c331091d159e2cc82188927166424945618b321eec249c6f70431123e1cb848918dd0d9e19f8910853f1a1c00585590d0a2bb40bc8a6d053e002c1b394bd12850d9e005868515da0afc1aa872121b6034ca2f80fd15c10a7e0058aed02f229b455b8625065e002c14f89430ce206f41ac8ae115b2171c80183c522de1ef43908755069a124c202429f8c4a0cbc00582bf20121c24111872508b2171c4ac816f0686431c5708717159d))) (q (q (ReplayFast.packedGroup 6 0x296c0738657071a164435085bd1bfe1e4496a85dc8d430f248b582c2871b039c2f78a95058619c452d8b0b0c7612040f486851532195c577864502260e349f54657961618ec32b41e9a05216dc0f48ff8871b16f41c6469fa8ea16f497c45ef81ce4e7c4dc42c381ce1a7c54c86a114b60cc41618a95091217bc1a8469f8d42296c1618a950d3e24c42e7930b01ce341454480cf27da1132350c2c328d21a7a161c2c301cd195e2db81e90cad1a7e073869f058724c49f682c30b751a7e0738931152a1a7c3bd872b0d4e2a643508a89065e2f2a350ca9112622a5435090ed14b51a7e807941d253a50cc34f80cf151a505c54746a7952224c454a86a114b61a9c0e494b48d4f1a9c18f816f069217bc0e48503051a3a72353d0f712d11a86204941b230a16f454c832d26a62a22281c1c903710d061a085028d3f039c0058a928cf30ab433c8d228d3731440058ad68d33002c56946979142002c410422b83ae08aa346c2c1063d1a2e57a800b14b119ee94c8ffa828b3e940a28fa68cf3175c7fb4673a7f22b82337c13d1aad190e23a8473138107f606284cd03f90e9603a83a489bf0dc426f459f897232da2becaab021a30622b9d15b14f513ee0a3873a843b0434032420f89ca0192101c21d041e33b410a8e748333080c27d9465033113fe6a88d3d085633aa101c4fb1a12080c68a44fb9a52519478144ef95b61664576446b808207da107c21d0422083c67b4447a4d2426c933437f88ea0584a05909c86e71664a0e877105921bdc90e836d8c7e17ac09c857d08850c8625c91c327f50bd623a82f4860b4bb427f84fa858b15fc2e841fd86e2340c26f85ff06e507e69658cdc83430af48f941858c2e1da20adc89504f105162e98fa8821b0514272810d03921d5c8a9832309ca072475b414589ca04340e48757028a06140a1800b19ba42643b9897f12b2056c5b94185801628cc086800b16d61dc416488031002051427281c909721d5c50b81f9215a189451681390346068423e843f0ae50516272810d03921d5c0a2800b1412454c1bf414580162fe4005810d12e213940e4875700162f840c28a0919ba1dc416484b9028a002c5f08cdd0ee21bdc164847509722fdc0fe84fb23a20c8416241418282159a17ac5eb061d07e60a6890e821b2eac08682f509ca002c8a9830519ba42643b88c27059207e2182c10d0016285c92e84e302de043400582f522a628c4311836d145a106423e8185026641c48c98347097228ac1828a29283a22c43b8840d059206ec308899085eb2eac0058a0905ea0dfe0058be119ba1dc437b82c917ee408c368923b06fe0c862f58139280a2fba182c219088e0c1217accdd0ee20b240058be1030a12e40a2c145033907e60fc876a828b002c09c8145064104362358bab021a002c321410d89ca17c40be8bab01da11ac66e8771059204040d284b9021a42fc5d5800b17c213942f884ab19ba1dcc4ac873d0ee20b243b7859f120e2d9417a8bf1258e4eb46d68bed00ea1f6a17acbab17c2189445088a50b8e45bc4848bef01d22fb2086ccdd0ee20b24272800b0d12043484c876b184d04361918cdd0ee21bdc164876f0e2a11d40058bf717c2187c0868305061e13ec6a982f51bda000409d84ee8c872fe484c8c2888d7002c2728bab0be2285c24d818d0c86002c50484b9034642b4164877109d2403c23589771459190e5d584e50d120c8c7ed41a98a8206a20d0ca3103420504321466985260a448fb45038e02140c346445182021142064c093019102de11b80b68caf005c7eb464199fa497a31bccfd24c103fe26380fe8c6b002c9d744df890650521b0c11106c10f7e26f83de8977512c5af40d781ae12ea305c4dd0d35022e04587e681d30d0c0744001810e00022fdc0171f9516ee00b8f8a845f18dc11745b5a45e4c6c6c345a388da11d44e34579866215e22cfc185097231c40ce91190589122619884888b2b212400588e68b2729bc0058b348b1b002c55c45879662002c535457986a21226390882b20aa1abc24484871df91566633800b15d913eea28926c89df1c3ca3842178ada01d410b44919c663e7c2158fb088af1b2c95b430f896e0c3a1cbc47d0c350dfe23a8cdd0ee20b2418282c581b606148744219898212420b3c47b120904369878cdc802f3aac00b405388a20f5c03989c0802f08640bd801700a6043457694c714e227345378ae702c21624555410d802e059c562861f137e2a748af810c82cf0b141bf839702ce16d44e541678af2059a1cbc58715b10dfea63805285fb04e485c9394834704e485c85e682f30cbc31281470fad014e0bd8053139a014c1cb8481139605e44df81bf05fa26d20bcc9bf0b460c8a029c39700a625145638aed0b2a2062029c01700a62b1454e84d7021b29c45604053858a005c02981bf0219059e0bc8a6c821b068c24084fb01060dfc22b8cfb1d9e059c39a806f09ae24ca029c3970646436c0698053128624bc2b390e726a9014e0868a8300a6115a086c2b900de043222bca731506135c53f445180de0f5a227c61f0c4a2ada1cbc17b002e0b141cb8a7106dd0e5e1cb82c513850e5e1628ad915b6135c550434b9c1e537c771405380a62062194cae10016316a193cb33001629b218ac20127810b1600b829f8992341a10cc4e502d9078e1978a0282eb) (ReplayFast.packedGroup 6 0x14ca05bc0c509c60f541fc84a30956141405b8f5b1eea17642ea8f710d463dda05bc00b0202000c3549073011202dc3738fec8a0b12ac2518db31ba217642ea8dcd0d46374a05bc4ab094604042718003006e1aa4358869d0a663ecc05b8fff208a158c0768f4d0a0a37da299c5330d291bae2688732885b16bc06286eb212e10b2291c523043a2b0a19cc339062d148e268800d0a460434268800d0b5e031436f86dd212e0fe41e1919b0e5d150e26885430e6700342914543801a16bc1278d0f07310d6654f856d14e502f656885c7159100462f0929309d900361ac854300a2004400681d30862536405e467995d6171c56f45438a860d661ac86888a8719e426885430b5e03141fc84ab07311cbe38e8aad15862b1c55f84b31dd91cb632184ec8e3f31dc7d8823f1b610f667a783d9047e369238ecac1021a317233cc54f03e105160a286790bb2348a38dc00b021a318a119c47d09ed07b611981ec8a4708cc29141ef846607ba388c2332145012611980488b6b08cc6b940cf846616d200ac015019d07f60fe80ce885f08cc217470fa482033a356c6ad019d056e0ad80ce81d708cc07545218a42033a384c2332569032611980c888df11bc0674701846645fa269c23309a51bee9d480ce8de34d74067412b8256033a33bc677019d1a4e34980ce8ddb1c6c06746eba496033a374cad5019d1b961198cde8dc708cc46e40978466025a370c23324090e7e119839e8dbf4eb406744318862033a186c23306190276119809c8dbb51e406746d98466479236bd409019d1b5693180ce8da7487c06746d1a5ea033a367d343019d1b2e11992388d8f08cc990408b8116033a362c23320bd169e2d380ce8b4b1694067426984d2033a135c26b019d097e12f80ce84c7098c067425b84b6033a136c26d019d099e13380ce863b0c74067425184a2033a12ec25d019d098613080ce84cb0994067425984b2033a063c0c7019d095e12b80ce84a7094c067424f849e033a126c24d019d092e12580ce845308a406742498492033a113c227019d02fe05f80ce8b6f08cc2db45b9846616e213cc279019d09ce13980ce8b5b16b406745ab8b56033a137c26f019d16ce11985b2863f08cc18f40bb8176033a060c0c1019d1b0e4d580ce8b5f16bc06740c5818a033a35dc953019d17ee19b85fa846b32e465d823519551adea6a872e897b12f45534523a0ca4a049438522845718c49484015802a08aa0fec01503f91ab600a8b888d4f0054a104303802a0c0a0dbc015036d039600a80e48a43005429040cd802a03320acc01502b102e600a80b8816b005405a46a1802a47a2036c01500d91a5e00a94c28cef005433b4693802a202a305c0150c150f7e00a83de81d3005407444d5802a13522e4c0150b91197e00a9040845b00541164657802a4642314c01527fd0da600a83688bdf00546a04195802a0652071c01501c5176e00a8628860300541804597802a2d522cac015208515d600a87788a4b00542924029802a00a2291c42d108502f600a80bc83db07b4024451982a6055c02786b68a2f005c3288688844b0894067450f9656002c5324499873615d2215cdd51b8610ac6b244019ef2389c2158f6a800f230c00343d99f0236dc11b8f5c874332bc65884ae871b32a442b8c8e85833cbc1228d8e83b33d4c6ce41979e763e7c0188fac8027065c009880108ea076447488a1105e0434677885e83b3004c4508197100211d441781a3021a12e4454885e804b11d494d4021a01e279c1d040138042065c25b80130016209c3f7847509d242043b7877b0f9641543958355069e0ab419588810582034c0768025103605f49af402583ae07641b340138026002c4268025032e12dc44c83d9071900960cb840121620086009800b1099006e73e8eb105b63b8a009c013226a002c0cb88530332206a009c00b03ae07640098827032221a2009d135071a002c0cb80250026008400d815321721e7c2cb448d985a13b2200c00b10350f660ea81d9068e05bc178437f950e033a0cbc1970d2e005c0e98025002607640a9837e871b002c429438b8d26176a1bfd4610c2239321aec1d703a64c6491780ce84e309c477980ce8583075c0ea851901e20a820aac737019d050e39289590e421abc82a853922f2443204cc49924ad01fe00a81d7013101269409067009209d2013cbf500162a9a011c2c1019d00761ec836e802b1fb400a880300161fc200ac01d002a008c09c88f306ba109c23e884127c2110c47e838b107e17ac3b885992689008e0058143114900763e7800b0fc90056011835d002a009c28b850f003a01f41bf881f00de05cc4ac8773071621045e08155107215d403f438b8b2a23c484e437f803a005403e800b111a01bc1c5859511e204341bf886087170054013884102aa339213ac52304ea033a163cef71e020b74708427784ee3f3c06742c38c4e1a0432f41e98c0633120ccc48922150616a318e7c81cf0cc430f85c7071619b4a2387bd091a1d5420040d5830a0662067c0d503d2039c1618a5b06622a6419590f51d56033c54a92d521090b0e4dc82c3071a06f454a847501ce13b438982c6871b52cc16141e98bde2a5424081e91522039c161838d06b240a452d868508422a621c6c5ef0cae2a520f4c5ef152a0b0c585863b090207a43428a990ce2)) (q (ReplayFast.packedGroup 6 0x9c004806d0c2e184c7e2406d80da00241348263031a145c09f8fab1fea151495085d71ff50636134800900da06340cc8619004e09a4004806d031a059c97d825700260c8c0ab814906ce126c9c641999f8a009a0c6c6110c2a160209fc0270a2e3f1206bc0d7054d04161c58f0b020a3f22036c00904d2009c32a86511f89002603680090646194476c406d80da04ea004c06d002e070c18e82ff05e601b412b826904c6005c17282a30afe4a849528527027e1a447418e9100123b420bbcd811cf9059e0b38f231e0e0b7470a416782ee3f0c16c8e58820b0b7c72040f39d4235d40828ddc80db138c12b826904c6004c2838655063a16ac32885a500da066407e80f307a6059c0d8818d035e067416b85150ba24b920cec5ab0e1a14820ccc5070b56004c328806d0b4a192c32a825704c60d0c03082a106d20b942f441678cb2192c32a802722ce230c0b3417785b60b7c71e4167895e0e8466182db1999057e34c8c4c8283005c57d80a7170504ee00b81c2814f029c12a8141027644d40af41658016245a0afc0a705e60c8a0a0c017014e002c12a89c881af0ba415240a781ae029c0a0800b004e057c18e8165201e00843bd872b265626da0b2c15f001605040cc90f715cd057e0a0800b02ca057c4e341658282002c013900f00421dec3959355136d05060058027002e27245718161028216240acc31d15d105060138161028e11c428d40a781ae005c05381a50016070c4e4814126aa2a020a0c7270f2a05049a985bd002e002c00990f702ba1fa40bb840315010506005801715d60cc41a78143066e04e476490b90d11029e005814103320564a00877b0e5616fc0a0815925c6029c19581a52392005c0e1847d0272009c009815d0b921fa40b3844320f63b5c16f813e82b305640a0819900162bb423a800b002605743f48ad924fa1c4c54141598282029c19590f5063a05040cc816108ea002c17e851a8283002c0ac89cd21ee050400589ca82bb4d4c2e482ea82b30504005833109120d4419289ca8283002c4db935517be1ca209dc00b0332273206bc32301ae0cac87a863481af002c00b8ab5137a029e23a8161243500ce00589cc804f00cc00b802680670f6c17c83db153a0f6c0538bf7096e035c5fc803312e20c840bf85eb17ae07f45f78bf31a0650145f6813905960572053c3db006625c40b28a9d063a043425c80a703da05fc0fe8bd7033e2fcc5f782c9282e1dc40ae8bec81af0f6c17c816507b600cc4b89353261616f45f88e8b05ed00ce17b810d03da05fc1ed82f5028211f420f81650c660bdc08681ed02fe12e41ed889f1146004c87b8bf7299a282426d8cdd0ee20b2490e819f027200cc09d819d17de035c266843f02b22fc20cec6f70b320db20a0c2f7021a07b40bf84b907b6050418790b902720674164877119ba2822187c3db17e60bdc0fec10d03da05fc1ed81fc82830f6c17b810d03da05fc0a082f597e607f69008a0882830f6c5fb8bf90c3e059423e81410936064c50482f524cd050623e816505ee53341ed8bf9021a07b45fb82250c3e167c195817f002605045f781fd099a2fb42398a09061e23142f5926906350bde1ed8a9c82cb0f6c17b816508da2fe48988a9c88db44d4191440b88ea351217bc1ed07b60bda17cc1ed05ef043454e416587b62f82047c62303160cb425b846d201e4fd4976876f20aa1c5420586f305ee0be4047816528e2199437343db87b613e4283c39906450f6e27c81a50a0e0f6c26790b90c0613e40d283db08fa005c33e81690e31141e00584f9034a005c283857d07b642e409c8a9b065e18943eb89ba8a0f454c27cc00b03da13e454d83230e0a44d455544f9801613e4555819903d913e600584f90a0b43dc55444f980164214273c2bb14e50ff68078aa487b707b41ed83fc885b11b423a8a0e87fb043400b8a9b154a0c8c54e91530f3e15f21fccbab03910f6e0f683998322005c2f841ed9622002c52e413f838639ca070ca9b00162f8205bcbad1aaa040c6d5400d984a002c55a4003801a000c000834901da141c0e984e302de47d45d580e90732126c25384ab016e425c0f680c507f2201c150861923b102de0f69097018a16bc1fc400d80462feca6c86cd07e9000e0018bab063d000e06282690732126c255909707f10006000800d021a05b47ed40018006003427c80010b7a04fc33c84b701da0cd405b83d507b602f46fa850508e6139c06280230ee63eac39e82bb01c229f21edc1d301d103762a487108003003405b850503a6003407480ed07aa03140118101034a3fec6fa8dc71f56048c00083db0dea03747fa41fb85762a12070c02301da04040d28fab1b8e048c000806b0dea1b6c06ec80503f63d22043c4b709ce50044e0926d277a07f42d140038006126c1cc4003801a13e405b871b15da03b404380030b7a171c3394087a1b60c8a001c523004610b4076800d09f202dc38d8ac5020206941ea86e900060aec5414059868618da001cdb31f6e37a400180870d521acc07080dd07fa01642e885631e7d148e00680b70a0b53347ed442d801a02dc06294cd085a3f8c36c85090a16153c81285d0885b15243888fe2816f003427c854309a218ec006810109c60f54291800b0dd616bc06286df085a096c84b83f9016e141415d80031eb63ecc7d186b10d3a) (q (ReplayFast.packedGroup 6 0x75e0e981d704e10bde17b899312e2059417a8937249a253a17ac2f51d56095a17bc20f126d0bd64cb89370cce0872175cd3701eb014c07a816506f2002c03a83d685cf0b8c17282aa85ab084c1038d10816b09f413f80b4859f0c1c18f405780ae2e0a165c4b309f50b1e003830c83cf35b46b140ab83ce265c0058944805b155c2b7839d0f0a1e1c39886a51d1e02ac016409d819e08d404e42c38b1615fc13842a7909a002c4744219843209be297825502c90866005801702de3aac4978945065e3f4430b85cb1f9a0d342b6872106f21abc38b9003127905960b2892083cf079c10c801703921d5c30380a7124207b449b42198c3a079c00b8219126e095c898894e84330c8c312800b065e086449290b902721f5c48b42198f3e079e00b866702da25020dcc16f0a05060e3cf89248267425c099818283174dec560418388b611841dc413388c2116ca2783b681cf28b400589c68193183c4e6409d81920f9a034c45d08be01a2047c4c3013a079a043c0111539018600880651539004600581b914ba021c070818b065a0184499801102664cec2e793691545021e0058087154e27ec008408780160184499801103722974043813326764c2c2de84091545021e00580611266004409981b914ba0384196918526ca2a8a030c0110016021c5538061207a2aa2030c00b00c200442e78aa3010e2a9c0dc8a5d004e120434289fb20520384550818b198e0862043c0610022138400580870ef61cac0738aa503062a840478a9b0a0a002c00884e100c2021c3bd872b01ce2a940c18aa1011e2a6c2de85cf04de0ef4551426f818a004400980270b9a089419f86d706220b4c33b408f837200440058a5d004e0cb49de81ad011e2aa20d6c68108dd060e005801109c201840dc80870ede415452e818301c242544dd4183801600442708061010e1dd43ca85bd0306456c28241838016139a073c00b0022138403080870eea1e542de802704de2aa40738aa109ce456a073c00b0022009c1378aa90372297400987e92162057454d40878026403c94e9433154a2a7c550949109be0c0a030ce550023002c0dc8a5d155601840438a9f08e64a743e387050ede16f42e38a9b08a62a8c06980e727f22a8416082b50b3a0d6400840e7801606e40308a5d1556122419890091265021e0dc806100162aac52e8027010e24cca0d8c3715462a6c1c780e70ede1dc422987c10e8a034c2de9035082e0cdc55083c3095212ac18b84b526720892073c3312039021e030800b01ce1dbc1fe800b00c206e4073876f28662a8452e8aab09120cc40099417010e2aa2073c1b900162aac52e8453260a1f040698ba915450186073800b154e2aac0dc8a5d00c206ac55182bf02020cc40df89fd092e3a845e38ec280c3002c0738aab054e2aa430f81b914ba0cc401389331376058416185f51546060c2e38a9b0cda511c3df817d00460cdc11282cf045e06b406980608587002c55581b914ba29cc15d869e81cf039c005893300162a9c55581b914ba0afc82c8a9b066217ea073c00b054e2aa40dc8a5d15560cc407385bd0b8e2a8c07893f9154226ec0b082d50bea2a6c160c0230da1039e0058a9f1376002c55582a71552187c0dc8a5d066219b43df82cf0f761bdc553801302c2511c8d094030bea05f454d80d30ace2a8406282c101ce2a8a160c4c9090240cc322846708c216b41ef42a7801605ec55342a3855a0ad406281228373002c0dc8aab054e0a8c49982bf1376436c06992a3154629cca2f8dd8854f0a9c0dcc4290d0a0a8c0e481b8854f002c4dd80e11556189419782a312660afc1a1816f054e06ec253822306a6171c390872515461abc4ac94930cd61144a5c42a781c2002c55582a312660afc07e91fd154506e6005834302de1d5c0dc80e101a603f455182a715560cbc85585c728be1ef43b78755080a424c9218485153e2a842759159154d0a9e0b78343036a12b40dc800b054624cc15f80271c150a8e00589bb298e002c553847509da1dec395860c853b2b8c85c8ae880e3131c0384279a8a609b2048c113012107be0f7824e84df133c161423b847609ca136d22f04dd09a69a88d4b237a07366c38278820f310c0058ac880a7040407a800b00a503d607a831280ff016c03f40b79d4237740838cf480ef02dc0024057821a29da018c1cd0dea1a9402b839d00624c7c03b41979a4a3e7c79d8fad032e02ac6b342639c5a386c6b58e3083b308e416081d91b3e35ac66942579326043449b41fd802e07220f6c17f0972268c01340158b2a005418d412b8012004c0ab87a70c6241740988439025600a20d8cf830ba63dfa040c39b010106be2cb867e81b7036c4a3419f858e067c71482db1c6d067e16c8d82833b0b9c2aa82e30369052614e87611c1904fe52c80a714ed036e053895e807b036c62e4009807a00242d685af04ae09a4136826300260c8c179813f033e00e409981490c2217a209fc03d04d2185c01c8613027d00f600485ad0b5e0f5412b826904da098c009832305e60c2417f830b033a185c18a86770846333c7928dc71eda3eac1f4803501121d9c7f486ff0e06418c836803d057a02ca0cec32305e606740cfc5171e4a371c7b68fab1fea0ddc8618766833b0c8c00982d30291066617282e30545063616f8e0480db0614013400984d2) (ReplayFast.packedGroup 6 0x1abc55f80d30eb102ae003831d155a193c01380170386298401d8e7b0e1500c6013821d213200c201eca33185242645634003800e0c7431d800b0d02000c055802d007a02b44e6403d8c76001c18e8681002e00b405581c9001600f419780ae807b18ec003831d005a002c01e80af937a02b623a848c807b194430b8625057e1714111402d8016009c00b800d15d62724312832f02f21f5c09c829c800700043408007063a19440098617017603042f78003014e004c2e2802d015a164c01e832b01c502b6053800b002602b4195832f01c6297a056c00b0e0e02b2001c00b0026005c0e18113028a000c2de802d0e0e00f4056c66d2956121c01289bc807b002c9cf89cc805b002c00b800d15d64c540f1400386564ff42ba40018002000c340802d0016001c00b8aeb063a0034312832f0fae2722016c68100060004328800704e6001c18e803d02ae002c01680ad15ce07ec95c402d801600b495c82bb14e902b65d9879f01cd000e0008651000e09cc0018681000e00ec01e80170e3a05bc4df8ac3004e0b2c53b9097063a005c03a806f157602ac099949308622afc39783c5157900f684b919a8077001c4df831d155a005c5618a610d022d5c5634003800e0c7400b8003001a285c086803183da2c6a001c02700064264340816c8007005c18589d7145e44c43408a32800319440038273004e000c0d18007063a194430b8027002e002c0538001097a051c4da89bd0d022734312832f201e1dbc357866d0b7a17541a18f968003002c09c80012172271a000c007063a04e4016800b0c76005c34090b900560bf414e85a3065e123401280ab00025172016c00b21722aca015c00702720c7401386812172068c17f80a714de18bc52f81791369000e0018139217219440168ea48007194400382730056193c09c8653002e070c0e4803100064f32018c651004e193c09c80170bce002c1aa8729111218ec34080011a961244073836f053a11d493e402b8c9e04e4328800704e600ac222802d804e179c005818b0576051c4db402b8ca6193c00b80510a9e070c0e480032071001e01d802b0ca200b4003823b063e005c0e19341039100b6a6986170c9e1944015803b0d9a2fec0ec80310e3e539c172803d19aa14c411f8f531e5e3d5468b820d005900f60cb8dae8077001c01d831f0ca6193c00b813b007a1c6201dc0ad004e193c328802b02a202bca738bfb088a185c00b80d100760ad4158830300ae2e0453b91f90d15034601380d102563ebc7d08d270ba63ed46b582931e7904ae013813d05ba04ac0d8413d804e38c42e98e3502570a4c09540d1848a17646da8d6105ba372a057c6cd015b00ac328864f0c2e009c18f8307033e02b412185d91e3900f622f81688057001c1998117063e436c09d8007863e0344328813d000e534c12040078c9e1924328803d01a204f40158307015e194c0138007033e09140a64007800e04f4068803d0c9e009c5fd84450cde077e2f3800b0619076601380310e3e0f6416e81d8800f525c003413d84fa077a068c0af0d9a39ca003c03d0c9e009c09e80070056025438086e10291001e09e80af007a1924329802b02a20c1c0688c950d8a001a09ec3330279077e015803c827b193c32986490ca200f4057813d29a61944120413d83be090412280270056054409e8ea705ba3a6a0efc14d0056009c0a88d7d1ade0b746ab4151860e07ba0a6c0271b1a32441c683e11ab20b741638d8481b7329416d8c96815f00f4121823d004e076c328864f015e1aac13e82cc815f0c7c18386aa815b02b40578fc705b2397a057c2df05b638fa056cf291c2e0b74784403d807a194432780271dbe39dc16f82db1c123ab416790bd11a500f63288617015a00f476d40ad8d9a539c08083331d4a35e40848cf8807b0c7c36694e70ca2185c01e830705ca077a01ec31f0d9a539ca698bfb0ca2193c01381e7061e0c4c6b38e8705da41d401e803b0062085414886e501b500f63288e8704f6534c32880270c9e2fec18986cd03ce194c2da863b002e02b40a8800b015e053401e40ada9a6194405641519dbe054475643139fd6394416e8fc0861f353467482dd1a59077e01588d30a9a3b6c6bc8e8717f63b340ef427d8ca218643088617002e092413d827d04fe0a0418f90db060e070c178830f02d61462187d0b9004e2d4417f81a3061b029c4da81470c5d0b1e18386c5058d0c2e4df810d145d0a3e147901684c71504853416982d219f211cd323060e42f411d4237881a140a118c16d1585084e00b8a8100ae322c53f41d9846238820e0c4cd085d04ae09582dd04c63382095cf7d1e6634746b58f7e80773ec471982dd1f0100c65fd94d1004e04ac0e08231047235b46e0803b29ce33641728d95041200c41f28dc8838353440958bfb004e368463b8d5b05ba3664a7383e505ca0762095c027046e0914095402d873a00b2095cf730256534c712412b97f63da416e8f5d29ce346c1f28f6f05ca14ac35b8f30808f051c0b240158c26184430a801706465334004822528520054011826102ae072421c8ca71cfa3b846bf8edd1d320704203821319f5005619194cd285200243788323299a18540238013066e055c3d3812b285a17fc30285ef27ae0052184c5ef05e10c0e5c1800b15010bfe00581a311810be615b82b505ed))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd20a6c00124a505260008c9a827f055430886dc825f064419c4059800216bc13b8059018e054a02cc001025e16bc098812d04e209dc0628059037e0d0c8a4828505e1016637e8001035a016209ec087002204345fa413b81ea33ca02cc001003216bc13b80c504e204ec0e28bbb027e0a2c141814100b204f418141418002184c30b865c827f0004097813106321d0c07081e902ad04f609c82ad06560a2c14180590d161f0c4f5857913e904ee0e481b305124942095ceab05ed045e11385ee822700047eb410580023ada073c0010dde1f82071c00121bd03760fc897081a305940e48001126e2504068860726a616f419d84750c664d9449e84ed0ede1dec82a874f0e561ee40c0800126ee0894988870e81b7000434740d180020d02059c0011b7d025e0008528812b00046568235012d024e0008095012632b411a83e6815f071400d40ab8002186425f404780023ae2013c00103e9006e0008d38802f0004760401580023f6a004c047124900060008008800704c42864001800210a400484e3000611f400a83232172180c2678169015500561cc80088007006c00b8157002a000470781c90012087400180e715ce2b8c5d98bab1565000e00080031c72002410e8027002e02bc57589c9150205e426b82af02b20032057c001002e383c0e48009043a12cc1e38a8511322eac53a401b802a002410e81570002009c00b830b15822b0c3c685eb00ae000c71c82cb015e085472e4015804e179c004821d0002005c00a8147272a05bc001871906862acc197818b1f39005600b80270bce002410e89c9138e0f1c4db40098002009c00b81c30012055c0ef8e0e801302cc000800911f250a41cb4009802e070c06894cd00120c8c00a801703860004013801b05a6000c11c40d188fa00040138603099e466c9349097003502ce85c94cd0012005c0e180011dc2000c75480b30c26176476e40b38002009c0bb9097169d02c62728eab00c902be56081571c9e26fc0578e1907ca425c6dc944f0012096c53b8e5309fe35947308e3900ea01bc1ee40af83b6041453b82e50006387a056c3c90992425c5d7922507e501b6288851f0b62075a01aca7b14fa2a0c20d8a84805b15142c285b2803b524c251917280070004001806d015a00e43ab8035299a18b4a668001004e00b40ee8e7d03d6425ca698fbd06f635fc1a58ecf233643e400e8ee0806b0bcc080800100120c74130824904b639f47708e991afe00d404482210e0641b405980b10b32002c0328a3103da0c9a056c31f0046000a036c003002e045c03640ab8002055c20f847d2336180c30d804f035101b60e190db0d19000e057831f00120c8c0fe8001015a05bc00182e3033a02ac0da4003815e00040fe8323063e002412d806d0026000401381570f4e107c23e919b0c06133c027861b24d2000c32d853f0bde44542ed40ad815e0c7c12d832303fa000401380ad02ae11f430184cf01a102be0fe8001004e0bcc1f78757299a0024130824904b602bc7708e991afe02b411081570dfe109c3c583fb1d9e10ec21b80d1a4d2006a056c1fd0002009c05681851cfa00b430982e51dba081c74440af8002009c23e861502ae05da056c001004e005c0e281768157126c8c640a7846e11a201ecfd50bb23e2a01dc1571a0608aa015d4c91d39001e16f8e2a8007036c64a40018076000c30b803d005604ec0038001014e080c01640a7a9a601340564001800e00ac01e803b0002010405380ab29a602b61278153285a04c41b340aba99a0894378942d217a0d9a053c001299a0022015c001064600f419f802b0002472405380dd0011029e01d80030c2e005c0e18ed31d421764768402b800600b4001802b027600f401d8617004e080c308834506c2052417282a105520c1c829402b805600ec00480010de20c8a01ec001002e1a2201dc03d0c2200ec0ab84370056096c30b80090aa20004191801700260574344402d828204fc016868a8077029c00b803a814f00ac011403d8056008c01e40599d0a27442e982d51ced00f63088619007a016401e8001002e18643088689005609241918367032619f202cc1310cf900f600b86110077000c0e3802b04b6009c018ced7031a39ca016c0a703da27aa015c0012999001e0008322800705bc00b80010e320c8a000c007000200ac0018681043a005c5618a7700460c2c12b81c90d81000e0038003063a18ec340802c8007002c00082ad06aa000c39484750b46190c44494172866270a001c2ad000500ae00082ad002e00c400580a714d626d423a800386aa1ca444484ec80031a040008003000e0c7431d803b014e00b452f89b514de00ac5d9403b800200c60018027034600ea000c3430ca2000401882930c2e0512018c0310d02000c0b78007063a194c327861905e229dc5428a7524d20cbc1094031800e000412786170d21000e001800b000e0c74013868100ca00c402c803c80071a0410e40018d02000c00b82310006001c18e8027002e00f4000830b137e016650b913113ad00060138007063a000c01e800104ce004c00b847500622ab405580ad0392044c06080c5157a12d4274876f0c4a2f4402c8abe815b001c00082670006009c18e803d006202aca5980070002099c0018027063a00f401880ab0ca2185c00b85c5200e1dbca3492c50e9e) (ReplayFast.packedGroup 6 0x16413f8297017a077a031c0631d5613940328aba80c7289c07d847500c611dc55d815d17da068c8e9415d98922aec031847702fe289c07d81f917d9042e3ab847681ff43b423b4025896e002c01289c081f7311c0058acc8143002c08380ff0ede03ec56880a122a62b3a07fc00b159a002c39640fb80161abca2f900301a6436c55740a18106002c4e080a1298e2b32050d40100af1dec3959355006b015c00589b701422a1407d815d065e322401a9007060503ee02b800b01422a1401a833721da1a2c0e180ad866206b2050c057001600d418189b708ea02843458345015a4d4c98585bd14fa49fc49784ed0ede41543a790f704262a0c1de829b0df502b61a280350142070c345805702ba0cb40d640a180ae002c01a80a121da29d2050c349006a13641818057001626dc23a915315064bb42f585f1093629cc868878114fd015e01a80570137070c08240358136199c1078034813700d40058eab170d00d60bd8eab006a028453b8a85015a0574338868b01364162056ceab014200d404d8a77150a03ec1988a8301fe29ec4db81610bea0314056823a81ff2a0c1ea859901fe16dc08940ff9506166416985dd0b7a03c416040fb94b23aaca5e80a0813729dc54280a1006a19c434583311506187c15a80f101f629ec04d902d0b7a1584336409b94ee028401a82b501f603c4156809b01fe042a04dca8314ee028401a82b501f629ec338868b150a026c0ae40ff94ee0ad405080c1006a03ec53d8a791506166415684dd044a08dc07f823d047e29fc26384790b4250b427b423f86ca07b207fca7914f603fc9128fe714fd042e1128123047e08ec402854925420a9207dc0f1099242dc06280fb0792224c151403581422a1453b8a7d006a13244fe81bd08421a2a050ca770b96028419985ba8143028416c82ce81430b5453d8a770b9624bc5428a7d0356171c52c82df21b6034ca2f86b90f22042c2ee80a10b2210cc14442df94ee2a1453e91fd02b90b6616a8a7b099227f407e81be85ab29dc2e58a851506473c53e82cf01fa1a2c19890590bf629d2167ca851506020c81a82cf14f60b4e54184930f25020e04180f500090b3e53b85cb205e40d42de8572859b1c6c56242cb83620b7c055429b85360b9413b42c78526071a059cabd021a1a6a016c0b304420734326802c82ab05540894027a44a009a0aac0af0ba6055201ecdd11bee040c6a74001800200f2015c001005501b6000806c858700042f242b3800251ea157c00119fd0a8600082c2811f00040474269800209a214ec00121d50a2600086ec84fb000436142478002091a024c001009109e6000835c819f0004067427780021c3a13ac00108d509ce0008f0484e30004223415b8002056a117c001045d09b600084c484cf00041ff41f7800207da130c0011791096e0008d9684af000413c424f800219d2124c00104e909160008742845b00041164243800248c2120c00128c1073600081cc847f000436b423d80021b5211dc0010da508e60009392846f0004367423580021f52118c001251108ae000926484430004136421580023302109c0010f71080e000904e83fb000429d41fb80023c420fac0011e8907be0008f8883db00047e941eb8002198a0f4c0010cb9079e0008dea83c700047ec41df80023e420eec0011a69076e0008f1683b3000413b41d7800239ba0e3c00104e106de0008fba836b000471541b380023ee20d8c0011c9d06b60008eb28353000464f419f80020c5a0cec0011ef5065e0008d2e831b00047c6418580023f720c0c0011f2505de0008f1482db000479a416980023e2a0acc0011e8505460008dba828300046b8413f80023c3a09ec0011d0104ee0008e9c826b0004679412f8002347a08ec0010621030e0008f60815f00047ef40ab80023f9204ec59b022502560008f94812700047ea4063988e043455d4059800204ba003c00100b24a2400080591aba001c030c11d0209001e055800101260184031805909a2027432686470156025417c80011df2001c6c540ab8666016204ac001012a09b204ec00100b20ccc138406180b2018419980011aba0162030c00100b23574008800100c22fd402c813d1622027408e90c90142021c00a864d07da222c21682ff255102760008061027a01640e184c280c3018c2728060812734ac02c4063a2a61094031800104da016413886270126138404e8683015d018e0008013084a09b402c82710c4e024c06185ef22a616a411a84e107ce43dc00082710c4e04d4695864d0a0218a202cc001035a000409f80590b5e09dc06380bf018a13440ac86c31792129424f801302a206dc09d90b90156050403185ef08d2058c5a882e705fe3934043413b800216bc13b827127c603140a880830275054600085af04ee054434380c5039105765b9800b14e905663088151800216bc13b80c501b600042d7813f06fe09dc06380c522ae05440b781bb231e0baa0a8c001056505360008fd0827f00042d7813f029a09dc32e915714e246ec1ea800104e20a2c31d815102aa056408985350f1241cc27e844082b318ec78d8f2b0a661e2483984fd0512378a0aac0011fc505460008f66829b00042d7813f04ee03141a180010ad504fe000813f00b216bc13b80c5068600042d784d10d0e19840e2814d002203845888bf9186e)) (q (ReplayFast.packedGroup 6 0x21c80380210ef62b94395847d0b924ddc05e827080732b1401c89ca810700bca5940559cc6156402a8009005e2b1478f832706620284078802f22da12040f284f50826125c963899f1d963b0c145826880ab028c2ac802f1e3e0c9c562808300a9028e0518eab15d1028e0518559139613940808ac528d24c2c1938039156d028e2728ac5057e04042bc9469064d0286344801680ab028c55b402f9396036c0508327037e00bc7558558805f2b14080884f10960cc407494030a72061c0c4807128ea154c1a985c700aa050c06f802f0d6903a62e08ac48143036c0508ac5037a436c0c8800901a64a8c0fe83290962156206dc0a107f2070a050cac5156e036c0e180a10ab20cbc1a186890299028606d81c3039205bc1a380a10a3a0ca427189cb15d211d415385f101da03a424184a723ee2b6423485bd24fa0e249da40db9d562b1455b8559089e272c06d8255064d036e19781bd02ba0022066c2290199035e16581da819b0a8411081c7019a035c93d839f0b4d033606682a101ae066411a8221038e00d406a80db0532093c7e280e0819b184c0904061801626d2024c049066603340308048819b033409f803502560014024820504f60562095c0cd046103d60808332819b03d402480cd066503ce00280f303cd0336024806117f6091c09580cd17f608c2095c04904f62fec01a812582120bea079c10302a103361f680490b6e1b8c36586c700c20332024c04902d20adc00440d18616275a024c04901a20052024c049039a03cc07ac3e5012d03ce0cb804981e6012411040f381ea03cc04b812305222fec0d1412184ce00d2079c53d01ea048c14894cf01e5042630b801481eb039c00440f381aa00d2075c2fb0069029609780a50319039e002816902120542071c12501e60022013c12106ae002200dc0270035037606e816881a3034408281190c2e425c04b40dd8baa078a068c10500c200d408c80d081b74894068c61704cd02b6106816c814b0e740f7409f83ae08440234063839a4c24110405984be0fd2016c38f0049002602c812b00c61874137800b00c6187402c802d124a0594008815721a2002404f406380160cdc0318945014a181c0df80ac814b002c02c802d124a05940088157028e135c04fc1b10d0e250a031ceab00b3016417b800b1282251403186070b9615e2031c90300c50216a49802480c718740b2805905ee002c4a2894100c6060a02cc0590c0e0594042800b01a2095430e4085810a24dc4c9816500b210f43034085926e265402c860702fe264c06e816480b30164073861c80b3016434080da80b30bd400589410f9602844a1848302ca07240fc84750e96052449293f5127602141a381b9296a115c2c89251052e0a343568248805b00b430e806302c900b604f819108f2131c271800b0f960cf4052893d01c625142e3802d0c5a03ac13b816f21b60b4426a8693033e403421f804d035a03d40ee402d832211e426384e305660a2402c84d324d2436c0e0827f005903ae23c84c70016250c075809c813f027c005893b032211e426384e3128613dc029419f8322131c271800b042624ec07c823300a6250a04fc33d0322131c271841f0c5a12bc04f819e8427064400587cb0c1507e6031861d00163aac06840638016095430381f901b60724308816f042625140318ba3068e1db2109c1f9001625045ba8bb32232250a0fcc2550c0e0d0c10c41df88fe00920e2d0cd004906b614b828d0441069e4e1800b1451046e0e3811b03b1068e3b48034832f2fec0e6417988761822099c4832465041e20f813320f1025e04b80ff8776009207dd159004902f6112822a814f103c01240a1804a00d4214856d0c2e024a038c2bb0069018e1a3816f1d5613840e480db296a052430c80a680a716640894039865a102a012c02500c6002c56880a100e200e41bc80a101f6018c15f802500162b440298acf096e11345578633234e4c2c08340a180c600940058eab15a100e6012806300162b4475580fb00a62b3c4e094010ede4154050863309c200e4985833f26a6041c2de83bd0512089423b819f02c205f425381a70c32034c6bb86fa8143018c0058053159e00945688eab01f62abc4e094010ede415484a807188ee49740504053804a018c005913515a10096012805300e21bf407d407180c603fc05e800b00e22aba085d0030f1e401a07fc0630016270205ec053004a1bf4031800b010e00944e0810b00c603ec029800b066200843e191191595014e0318053004a1d5c23b808386620cdc0d6405380c6002c5678aaf1382018c197800b106a20dc01281ad0686021c2478476804b018c0058053155e009404181c525460282041c063004a002c0298aaf1756070a012c0630016014c5578025010624e40de847706621a1c07f408380c6002c0298aaf004a04040418477066202f407fc337029902f634380248107018c0058053017a2aba012c08300c6002c0298aaf004a17ec07d408380c6002c0298aaf004a03ec1988477037a020a012c06300162b3c2728025066203fa012c02500c5014e02980630016270407d807180c60cbc312800b010e05e45ba87d715964464567405380c6002c4e0832f010e09540bc8477159606f4038834306f2014c0cb415d8d9200d205ec06306f20afc31681910cce018c00591492546) (ReplayFast.packedGroup 6 0x4f1a01fc03f021a026a01fc035007e0104094806f026901060548587001617c424d81210686136401a816f004200fc02488e5004603b4020869717ea01940ff817100d215ec06a92f724d23172020c00b0242008401f8049004602a42c385f1093603040208051009a2fd46fc857b18b9010601a822101aa19a4032403f8152161c2718041068643b42f884d90936129c256818f026e00fc02180cf011e03d408f40418082048c09381190152161c00580ed11ca0d0c0b785f109b2028c03c849b02fa12ac09b80451bf20fcc62e8387016504de0b7800b0686138c472869700ca50fc4c140418152161c020887e824f048c0118026824704a408241218152161c8a980a9043a161a054c05500160484035817518ba06940e181490352048c01181b102863b9c03e803f201a050426680a918a1048e0d281c3004d04860d281c3009204d401a801b00de008a08ec45f08ce064207ec55b0931038e8b6868881c3071c1f68220817704dc7738024816f3b9c0808022804f00d400dc01b026a009c09e82090275006e00d802704e5027e77380808037513c00d4047807e17bc03e80ba804f009c17280fc804f0a440718291004e07fc01f801b010205340ad80e0804f02dc093401b8276027c08e8047024248942a4812300360a4438480268247094c07e41218246011c08e812104a203f2090c04702420922091c047003604861498144808f011c09d411d82760b94023c13d0416011a08dc337001903f617480f9848a047400640e1835205241e540bd82ba070203ac191001e009202bc075253a15b43b9873d12b2453c73c400d817a0384090800d00ae401a074c02d01bd01e603d80790ae9038605e8121001a2ab4086811b02c2486407040df837a03f497740bd817a037c07c81b10009037e0bd80bd01be0afc07c812101d2048c0e9835503921c940c48e6881d305ec01080bd01be0afc75580e925a6159a06fc0df01ef05ec01040df9d562ab427280f6817b3aac272817b004202f407b8aac817b04842408eab01d205ec01081d70392131c27a8163023602f406f848f01c1075e0bd81d39d5603a409081d301c103e675580e9024203e40e480e102f6074e26b802081f3048407c806f006903e675580f9004203a427280bd01be048407081e501ee058c556848f0235073e7738469020205b20e4cab30016308a0e0c12d03210026008800901da070a0dfc12b005a00920dec0fd229106e60168410820304042f1407d820201f20d8c10110e104a608081c8801304a40044127824e002203dc07b001101e603c8008818b031400440238046002208fc11f001103c6078800881db03b40044163837a0022077c0ef001102ee05d80088183030400441198232002208ac1150011020e041835a805711940b1401b803600aa07bc63b01ed028608680a08357066446b41a380aa1aea0cfc1990539066e02a827c833301542d7419787360e120cac39b070100961df802483230edc012418986e200920c3c3750049060e1d7802480f701ec012416d875600920b2c3a9004905762b8802482b70eb4012414d876a00920a3c3b3004901e603c8024828711ec012413787260092096c391004904ae241802480c301844eb4123983e002c5584121942e002c4de411b8c422c6a088ca2b00162712083cc5500162b6a019c033146503a62c68c2881cb2364005883a81bf22ec005882481b7236c005883c817b22fc0058828817302f46a340a1817213940508049066e002c06d8337047211f420f81c3058606a43448ee70c66065413a822d02d604da06dc47d201a0114020849b099a2d3c11786050b72066c08940a181721394112833704ee0b4423e822b24ce08e417081c3014102e619b80b58c5a466c85c804f03ed0076230930680030004089401182460022007d297008a015406d800f01be1e7415783810a12142c2a583b102ae0044a398227023500460088013016a073408881450bde1a0400e85d0816b0154011401180260154004815b248a076405a81c90062021c00880b8816b098426584f5016a06fa06fc00f00aa037c07280bb0c06133c20f8013008a07a40f5849f28820ec41d583cb108a4d1c18440e581b6003c06f80550046073206fd1510c6242e205cd10517dd003ea6e83ab008a01542d58ee5110e4a5c301801308f6107c82880df01ca03a430d8647001e50b405c925903863282074c0550b4a137486686470975037e00980df2152003c2f740df893a127c25092a71941036e02a80db04a609ac12f804504ad036e83d80450a9e3b946a581070c0611ec0e981eb279a127c2ed8153025a451a052c3bb014a009202ac055006a0ac40b440bd9fea0e747f440a388c6073a02ac0550665020e04186171e49020e10286171e910156024811f020900e62b68034805f0a041e040218042002c5fb8021001600e402a802e80730b341938c63001600e202aceab0042002c6318bf7059a0c9c01cd24d146100be1078021805e00e4004802129660c9a010c055065200842ac85c7083a2b1201cc05506522b14010855903560c9c15f85c7005e1d5c55b832f06864b14763828d1d3d00865628039064e008400482bf005e086a01cc055065200840048ac51d562ba48c28409065a16f49a98ab680432b147558ae901060c9c153834500722adc31993531396))) (q (q (ReplayFast.packedGroup 6 0x64c006402981c6002200dd09700b1002602a800907aa0314018801b212e094c0f68093018605442968089007202fa00dc02300760884149869100690026028803500aa0314011804b0442089c0228279007e14f4004801b01da197c02d804f00be0a3c014405b81da0a5407e8078809f01540118045006a006c076804e80a300d4022803f00aa008c062853d0012006c03d80ed093203f42af804f86860aa2025c05500460314022804b00860022025c055007e008c062825304ad011e24a84a307e5011630b829e807f0144018c0c5004600fa013c119004d009609580bc803b3b9c0804005808e00940118005003a012c26481c50c2e00940228031000a00740118047009603ec84b888f01d5012e0698363006a068435e80730ada1cf406e4047803a0094002827f008a425c0238383032a151c2a581e503b202445a94047804a001401880450046425c01a804705f6016c03e4047806a051c092401d804a048c01140199e4a3d241038ff4800b00940118123006201140128023212e1374002801d082a0e5422e846704c6073c07540058062009400c800504960d0c1554005804a00d40188023008e01740258de5040a081c002804f1bdd01766c98205040e00146e2804f8362051a025c047004a00c40228023020600140d8807d03be051c01a84dd00b9011e01284dd008a008c84b8de11b12040c00281b100fa077c0254019806200940119097008e0aac126824b006a090c00c8005009e081429b404f9bca040c6c940198a82051c94b80190931011e023802500463aac05b80c11946013a023c0350656011a02ec05d19923b9a02ec207196a3b9a025ccaf1dcd011e84b813f004a008c02290970062020c0028047055a090c2c8804b040e0562025d2dd0bc1011e0a3929f00ba0402018c025008e099412185410abe12640128283008e0994121818303aa08040d78047008a00940ea8265006204c44a48617048500c600a868900623b942ed879d0c0607aa023c025008e011401280c90045011e14280f3004501160128023008e012c022828501e5011e84b8035008a0492012d097006a02040128045025a1da2012c081028a01fc033802509ba1384344867a804b00d404090970d220804093813300fe425c06681d5008e14942118469026a0092023c46708c21594023407f810200d484b826680cf0664007404788d2073c0b68ff3070603c49f54025824e1e741c18143212e0754040846700ce0094177804702d6088403f808a8103045c84b8035026e04ec04080d5024e04dc0998147253e107c04f8617199d020684b80e10522035c02f8081028d035e00f80d7018904ee09b81270f3a0e0c20f815d0276185c1768ccf04c504ee94b8035212e035209bc035212e04da08bc035212e045c09bc045025a035208bd097024e004c26e81170706065c070841f044e12642f7835e822f12040bd9097019a049c00984dd02ca0574292842308d204dc97d8117038d04de0b28481212e0334093801309ba0574292842308d204d608b80e082630fac263879c825b012c02282210522007a093c5470a820512090c287058d047e05080b7239e0232086c6fd0346300a057c0af0bb2025200dc1c3003503d6773807c81c7035c01a40dd874611241d340d78252006a064c05f00f9002e00580c8810f002c04340d1801619e2067c00b0315032e00584ee8183002c19a40bf80160daa05cc00b216902de0058abe8167002c56e40b180162b0a054c00b15cd02860058abc8133002c560408f801626fa046c00b158d01de0058aea80df002c4184069801620b2027c00b14c100ee0b480930bae078a017c0b901fd007e03b80108033002c00c83f5007e425c0ec8087006a023c00f803b00d215b4096802e8077023c01a8007003201441fa909703b200fc28a85092582182421a84cd06fa06241fb849d04f602dc17d401f80320fd428a8509000e05e4005801907ea013ca2585090266007c0478035010e425c037803b02a604c410a808d05f5023e00c83f50a12004c0ae808f003e013c0998197289613341fb849d0bde4452047c00b0aba021c00c83f5212e1454284800701320fdc24e83cd011e18241be806f0831026628a8509000e1334304808f8c2e035a028c00700a10066003801900a302740104019803201442ad80008033005430b800b018e005401a8007010e14240f88515011e04b409580bd004a0624304814b215e055c0b380c7018a1454284800700260d8403e80190cae0b5c07190db1805023e2b6809280cb04ac0c8401f87ea007c1e688630f5900fe1fa9097039900c602a8064800f0664018808f007e00c4047819900aa02840cd8099212e001c1258617000102860188611011f066406581e88063066402a8013217200c40cf81e90c5610cc04c8601060202fc063813300de065c0474031833200fc02a80c50016021c0bd81990c22066c04c9097025200c201fc1ab0c2200fa047c12d215d01be00985ee802f04a400b406984060612005c0b100150196125825d000d014606e811280831bf4010403f892e12a40f5400b808200fc0058a2f01a2403c0bf8771059244445044041807e002c5168a2f01a20144010847d00820dcc5144051801600fc51780d1145a02840069131029e28ca026c1a300190106050800d060a11cc0c4888b24ea) (ReplayFast.packedGroup 6 0x3ce43c184530b7a034c0118050800718ec000c00100aa006400240018006008401780010c2e001e0388094800b000c01840018006008400d8021000600cc00040038042004c02a800d000e000c2a4825f000a074484b8b4f006a033c00482e509e604bc056818c8013033c04381b505ba0672002c5f7010d000e00180550a8e016c0024003810e004c010800d0006002c2fb8099002a2d3a001c017002600840068007001e015412c80630a8e021c2fb80030012002c04c8d490245000e101809703f6000c16d81b6801f001c11080370016003c0038027012d00de0438021001a17dc0038013013211f40078443002b001c0068097027e000c16d81b2801f151c02d803a800f015403f800700ca01cc066400780fe160c2bf851f0a7a01f402a80210932185c350800f055a008c00580a7000d003e03e807f0b0a15fc28f853d0c2e1a8401a8577001a0154010801300c623e484b8b4f012a0aec067806900de02342f985ed01b2100421585c30efe022410f400d806a004c00680290576060400a8016801b004c00686170155003601084c1001e1644009800d055a0af415d80371d56023430f863d0f521ecc5e881e1016e03c4008806b011e05cc09c808716a6179a01bc00d001e004c01b8185055a01b415e807900fa002411085490d4d00de3448ffc801b004c0068055030206140fa825f040e05da006c021002600dc0f984c100aa164475580390016001c047808d0c3e18f43d787b10df21e5410b802d001900e600b8180806f015401b8039049a04a402f403980aa008c01bc0130301003e0398065002602ac0c081770c2e003c0c24033813a008a018c021005f014c014401b80a6005200bc0550045004e009801b0c26184400b92ff04b600d200bc0130036184c308802f0bf2005c0aa804900620082017c0130092008400d86130c221814017805b0063008c14680150b3200f2017c049000a00ba00cc00b0045004e30880130b1e184c043803504820b9400c401380aa004c30281568027184430994290026016c01a81210031004e30886130026011c0aa40138036004c30885eb0a261a8401182ad004200d400a800b0b32130404680070c3e0f3c31e87b10f2a17842b680a68037006c30886130a8a016c33d401b8c2618440578112802f15140234015801600a2004c0150012003e108803480131614004800f002a175c02a8259252a3c846c48f1905263ba400d80171bc1006e00481150209002600a85d7252a00247904017806e225c05c401580aa09340b4400980aa0934004400f801e151c023400d8b32456c2f085bd0ad20014033400b8246005c0058569003601840198031004200d42b68015022247f40064031801600e4091800b00360184019863b0086166400b91cf022215a401680670226151c1f1805b014d006e00d80210246021c86287230e4e40ec37b86bf039600c430f8567013e024c2478035003e4ab4364816f0686034c19780588063008475584dd010202a401281130c7e131c91d808b0bd600c4935401583be01d2005c12301460084050800b002e3aac00a85df0bc202042cc85c7013e024c015804f010e123c00f4015802a1e6a051c00b0145028600580a10147003409140a18086005c01085990bc21e4c37b80610ace00ca030ceab0245002e0058123002e3aac01288b901ed002e01a832f0c4a199c00b835304461c8439286af1e721cf44ac866b08b2112c22a910927ca002c074806080eb00b403a4007800e047a04fc00701b5024e00380e480eb001c03a400f800e003a031c00700c501b6003806c8123001c245408b800e08ca041c0070d35020600380ca80ff001c952407d800e18e203cc00725f501ce003930080cb001c97e405b800e4a82023c0070b610116003836e8087001c0d3402b800e057a014c007014100960038106803f001c287401d8042006e0bd8122802f0ae401a40158e564312004c259003d001e0398009024601540039097000a006c01a8287002e0bec003801522da015400d80350052061c2789097004a00140d6828b0146138c07a80088037009402a8007000a425c0d6826d0011001e0328055004a28dc00b84c907e612ac00e801b006a00a408e8007069219fc0d681ba805300240d89228800f01540128015000e007401a82ad09920fcc1e484ab22da13c40108a3700b6011c2718017001203fc0228ee7005601f48068029010e4d5439186f70eb602cc8fe80a8805303040f1401d803a0094004826d004a005c0d6803a803b3aac012801522da13c402384e3001200a40738043003900a601284c907e60f242558047002e0114015803a804b005c03c802507da0002012c0291d5600d403c807f005213244fe84dd00aa031c00b8009057a029404084f1010632fc773810100ce009401682c4810701e400b8000810301e47d5402980f200a203fc017007601e602a8265002e090c039828b00f101ce039800880f3015403c825d002e028c143803505f6019426e8055018e005c004807d0362077c05d4079850a015412e8017006a0d8417d406582460022022c065002f185c0048045002d01ce6018104803f0a5c00f406783be064202fc287050a0a0c17380f8801b0434006405d816a003202dc289001901668bb800c80a31b44006404fa5460032025d0f7001900fe86d800c8063)) (q (ReplayFast.packedGroup 3 0x840bd809a801b002415d856d1f490016a19800480130004004808d0d0200242fe808c8013023c0028105001204a405881c308ea49f43b7874f001a003c01f862517a2037c05b400f800a034c077810f016d00360028009016211d493e87730e7a1dbc3a7838907e202dc01680350ada0e92002c02900060074021800d004a000c010915300090036002800f001a020c0018021009a03b4085802b037a12ac0dc400f801a020c02b8034801b00340018040801b0014001801d02c5001600280830013000c07b40058086007c12a801f00060084002804b004900160018021000a011408d805c800b403c3b780550016) (q (ReplayFast.packedGroup 2 0xd400386250016003c03b800d00060342008c00b0069003e000868122520b0a004c35500110036111800880170aec0044007865e0022001c0090016000c00b8109001a00d2001c1050006005c00380088007000c07881b90946005c0078279002201ec3208084801f03c40dc83d10122185c0df40038006) (ReplayFast.packedGroup 0 0x102f6004400180050ef61cac00440038002026c026800f00ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31605 : (runProg 6 (evenMask 217) (s31605,get4 s31605 0) p31605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h40 h56 h64 h78 h87 h91 h92 h104 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u90 := (R u124 (R u92 (R u91 Z1443 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1446 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1448 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1449 91) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4082 u76 76) u96 96),(R Z7852 u64 64),(R u1 Z3 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z4961 u76 76),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R Z2017 u40 40),(R Z5624 u90 90),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u124 Z2983 124),(R (R Z7179 u16 16) u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4248,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u87 Z1178 87),(R (R Z5083 u78 78) u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5855,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3291 124),(R (R Z7311 u16 16) u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z353,Z4668,Z353,Z353⟩,⟨Z1494,(R Z5209 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2492 49),(R Z6784 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3522,Z7432,Z3522,Z3522⟩⟩,⟨⟨(R u45 Z625 45),Z4852,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1779,(R (R Z5376 u84 84) u96 96),Z1779,Z1779⟩,⟨(R u113 Z2712 113),Z6933,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3773,Z7639,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4138 u78 78) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1067,(R Z5007 u76 76),Z1067,Z1067⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5710 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3111 45),Z7215,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z247,(R (R Z4430 u90 90) u96 96),Z247,Z247⟩,⟨(R u87 Z1195 87),(R (R Z5119 u78 78) u90 90),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z2321 109),(R (R (R Z6270 u16 16) u40 40) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,(R (R (R Z7337 u16 16) u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z400,(R (R Z4741 u76 76) u96 96),Z400,Z400⟩,⟨(R (R Z1567 u90 90) u96 96),Z5262,(R (R Z1567 u90 90) u96 96),(R (R Z1567 u90 90) u96 96)⟩,⟨(R u113 Z2518 113),(R (R Z6823 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,(R (R Z7476 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R Z696 u30 30),Z4882,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1859 u40 40),(R Z5417 u84 84),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2759,Z6967,Z2759,Z2759⟩,⟨Z3854,Z7671,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4164 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,(R Z5034 u76 76),Z1107,Z1107⟩,⟨Z2204,(R Z5753 u96 96),Z2204,Z2204⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7247 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z285,(R Z4516 u96 96),Z285,Z285⟩,⟨(R u87 Z1230 87),(R (R Z5151 u78 78) u96 96),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u45 Z2337 45),(R Z6500 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3399,(R (R (R Z7369 u16 16) u30 30) u64 64),Z3399,Z3399⟩⟩,⟨⟨Z470,(R Z4763 u78 78),Z470,Z470⟩,⟨Z1614,Z5296,Z1614,Z1614⟩,⟨(R u113 Z2551 113),(R (R Z6870 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3660,(R Z7531 u30 30),Z3660,Z3660⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4912 u76 76) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R Z1889 u104 104),(R Z5472 u96 96),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u56 Z2790 56),Z7018,(R u56 Z2790 56),(R u56 Z2790 56)⟩,⟨Z3886,Z7714,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4216 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1135,(R (R Z5063 u78 78) u96 96),Z1135,Z1135⟩,⟨(R u107 Z2232 107),(R Z5778 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3208,(R Z7289 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z324 u23 23),(R Z4566 u96 96),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5176 u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6752,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3464,(R (R Z7394 u16 16) u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u43 Z519 43),(R Z4793 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5326 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),Z6912,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3712,(R (R (R Z7599 u30 30) u40 40) u104 104),Z3712,Z3712⟩⟩,⟨⟨Z904,(R Z4932 u76 76),Z904,Z904⟩,⟨Z1968,(R (R Z5598 u90 90) u96 96),Z1968,Z1968⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R Z7076 u40 40) u104 104),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩,⟨Z4008,(R (R Z7793 u30 30) u64 64),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4100 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,(R (R (R Z4981 u76 76) u90 90) u96 96),Z995,Z995⟩,⟨Z2022,(R Z5632 u90 90),Z2022,Z2022⟩,⟨(R Z2997 u90 90),(R Z7184 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4254 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1182 87),(R Z5091 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 Z2301 45),(R (R Z6006 u40 40) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7319 u16 16) u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z365,Z4688,Z365,Z365⟩,⟨Z1498,Z5217,Z1498,Z1498⟩,⟨(R u113 Z2506 113),(R Z6792 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3555,Z7440,Z3555,Z3555⟩⟩,⟨⟨(R u45 Z633 45),Z4858,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1784,(R Z5384 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2719 113),(R (R Z6940 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3810,(R Z7653 u30 30),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4147 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1072 87),(R (R Z5013 u76 76) u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2171,(R Z5716 u96 96),Z2171,Z2171⟩,⟨(R u109 Z3137 109),Z7227,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z262,(R Z4444 u90 90),Z262,Z262⟩,⟨(R u87 Z1199 87),(R (R Z5125 u78 78) u90 90),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z2325 109),Z6302,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,(R (R Z7342 u16 16) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z405 u104 104),(R Z4749 u76 76),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R Z5268 u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2523 49),(R Z6828 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,Z7484,Z3618,Z3618⟩⟩,⟨⟨(R Z747 u16 16),Z4889,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1866,(R Z5442 u90 90),Z1866,Z1866⟩,⟨Z2777,Z6975,Z2777,Z2777⟩,⟨Z3873,(R (R Z7675 u40 40) u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4172 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1123,(R Z5040 u76 76),Z1123,Z1123⟩,⟨(R u43 Z2212 43),(R Z5759 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3188,(R Z7260 u30 30),Z3188,Z3188⟩⟩,⟨⟨(R Z294 u78 78),Z4529,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1275 u27 27),(R Z5158 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u109 Z2357 109),(R (R Z6654 u40 40) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3434,(R (R Z7376 u16 16) u64 64),Z3434,Z3434⟩⟩,⟨⟨Z476,Z4769,Z476,Z476⟩,⟨(R u87 Z1618 87),Z5305,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2555 113),Z6875,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3672,(R (R (R Z7556 u40 40) u64 64) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R (R Z4916 u76 76) u78 78),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨(R u109 Z1918 109),Z5480,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u87 Z2828 87),Z7027,(R u87 Z2828 87),(R u87 Z2828 87)⟩,⟨(R Z3977 u78 78),(R Z7732 u64 64),(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩,⟨⟨⟨Z139,Z4224,Z139,Z139⟩,⟨Z1139,(R Z5067 u78 78),Z1139,Z1139⟩,⟨(R (R u107 Z2241 107) u123 123),Z5802,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R Z3232 u64 64),(R Z7294 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4582 u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u92 (R u91 Z1391 91) 92),(R Z5185 u78 78),(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6760,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3491,(R (R Z7405 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u107 Z551 107),(R Z4803 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1746,(R (R Z5345 u84 84) u90 90),Z1746,Z1746⟩,⟨Z2628,(R Z6918 u16 16),Z2628,Z2628⟩,⟨Z3735,Z7614,Z3735,Z3735⟩⟩,⟨⟨Z908,(R (R Z4941 u76 76) u84 84),Z908,Z908⟩,⟨Z1986,(R Z5606 u90 90),Z1986,Z1986⟩,⟨(R Z2942 u123 123),(R Z7117 u64 64),(R Z2942 u123 123),(R Z2942 u123 123)⟩,⟨Z4044,(R (R (R Z7822 u40 40) u64 64) u104 104),Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4116 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R (R Z4986 u76 76) u90 90),Z1002,Z1002⟩,⟨(R Z2044 u104 104),(R Z5638 u90 90),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7190,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4312 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1186 87),(R Z5095 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 Z2312 45),Z6044,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3320,(R (R (R Z7326 u16 16) u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z380,Z4708,Z380,Z380⟩,⟨Z1513,(R (R Z5237 u90 90) u96 96),Z1513,Z1513⟩,⟨(R u113 Z2510 113),Z6802,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3566,(R Z7456 u30 30),Z3566,Z3566⟩⟩,⟨⟨(R u109 Z660 109),(R Z4862 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u107 Z1818 107),(R Z5396 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2734,Z6947,Z2734,Z2734⟩,⟨Z3826,(R Z7657 u30 30),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4151 u78 78) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1093,(R (R Z5019 u76 76) u96 96),Z1093,Z1093⟩,⟨Z2178,Z5731,Z2178,Z2178⟩,⟨(R u109 Z3145 109),Z7233,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z268,(R Z4452 u90 90),Z268,Z268⟩,⟨(R u56 Z1214 56),(R Z5140 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2329,(R (R Z6328 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3380,(R (R Z7352 u16 16) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z440 65),(R Z4753 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1582,(R Z5272 u96 96),Z1582,Z1582⟩,⟨(R u49 Z2527 49),(R (R (R Z6850 u30 30) u40 40) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3633,Z7497,Z3633,Z3633⟩⟩,⟨⟨Z764,Z4897,Z764,Z764⟩,⟨Z1878,Z5459,Z1878,Z1878⟩,⟨(R Z2781 u120 120),Z6980,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3877,Z7683,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4184 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,(R Z5046 u76 76),Z1127,Z1127⟩,⟨(R u43 Z2218 43),(R Z5763 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3199,Z7274,Z3199,Z3199⟩⟩,⟨⟨(R Z299 u78 78),Z4548,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u91 Z1292 91),(R Z5164 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u109 Z2363 109),(R Z6715 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3452,(R (R (R Z7383 u16 16) u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z484,Z4776,Z484,Z484⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5316 u84 84),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2574,(R Z6883 u64 64),Z2574,Z2574⟩,⟨Z3682,(R Z7569 u30 30),Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4922 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1931 109),Z5487,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2834 u120 120),(R Z7033 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩,⟨Z3981,(R (R Z7775 u30 30) u64 64),Z3981,Z3981⟩⟩⟩,⟨⟨⟨Z159,Z4232,Z159,Z159⟩,⟨Z1143,(R (R Z5073 u78 78) u84 84),Z1143,Z1143⟩,⟨(R u43 Z2246 43),Z5823,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3237,(R Z7299 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u87 Z336 87),Z4600,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u91 Z1412 91) u123 123),(R (R Z5195 u84 84) u90 90),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨Z2480,(R Z6767 u16 16),Z2480,Z2480⟩,⟨Z3501,Z7411,Z3501,Z3501⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4828 u90 90) u96 96),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1768,(R (R Z5351 u84 84) u90 90),Z1768,Z1768⟩,⟨(R u124 Z2662 124),(R (R Z6923 u16 16) u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3759,(R Z7626 u64 64),Z3759,Z3759⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z4947 u76 76) u84 84),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R Z1990 u104 104),(R (R Z5610 u90 90) u96 96),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2956,(R (R Z7159 u40 40) u104 104),Z2956,Z2956⟩,⟨(R (R Z4052 u76 76) u78 78),(R (R Z7833 u40 40) u104 104),(R (R Z4052 u76 76) u78 78),(R (R Z4052 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4120 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R Z5003 u76 76),Z1042,Z1042⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5646 u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u92 Z3097 92) 124),(R Z7201 u64 64),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4368,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1191 87),(R Z5101 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 Z2316 109),(R (R Z6257 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3326,(R (R Z7331 u16 16) u64 64),Z3326,Z3326⟩⟩,⟨⟨Z390,(R Z4734 u76 76),Z390,Z390⟩,⟨Z1517,(R Z5246 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2514 113),(R (R Z6812 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3606,(R (R Z7468 u40 40) u104 104),Z3606,Z3606⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4870,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1833,(R Z5403 u84 84),Z1833,Z1833⟩,⟨(R u56 Z2748 56),Z6960,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3831,Z7663,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4156 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1099,(R Z5027 u76 76),Z1099,Z1099⟩,⟨Z2200,Z5742,Z2200,Z2200⟩,⟨Z3153,(R Z7237 u64 64),Z3153,Z3153⟩⟩,⟨⟨Z273,(R Z4468 u90 90),Z273,Z273⟩,⟨Z1218,(R Z5147 u78 78),Z1218,Z1218⟩,⟨(R u45 Z2333 45),(R (R Z6426 u40 40) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3392,(R (R Z7365 u16 16) u30 30),Z3392,Z3392⟩⟩,⟨⟨Z459,(R Z4759 u78 78),Z459,Z459⟩,⟨(R u91 Z1610 91),Z5283,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u49 Z2531 49),(R (R Z6857 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3652,Z7507,Z3652,Z3652⟩⟩,⟨⟨Z775,(R (R Z4906 u76 76) u78 78),Z775,Z775⟩,⟨(R Z1885 u104 104),(R Z5466 u96 96),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2785,(R Z7001 u30 30),Z2785,Z2785⟩,⟨Z3881,(R (R (R Z7699 u30 30) u40 40) u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4196,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,(R (R Z5057 u78 78) u84 84),Z1131,Z1131⟩,⟨(R u43 Z2224 43),(R Z5769 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3204,(R (R Z7281 u40 40) u104 104),Z3204,Z3204⟩⟩,⟨⟨Z315,(R Z4557 u96 96),Z315,Z315⟩,⟨Z1315,(R Z5170 u78 78),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6727,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3458,(R (R (R (R Z7387 u16 16) u40 40) u64 64) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4784 u84 84),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5320 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),Z6902,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3688,Z7576,Z3688,Z3688⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4928 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1962,Z5498,Z1962,Z1962⟩,⟨(R u56 Z2853 56),(R Z7053 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩,⟨(R Z3998 u90 90),(R (R (R Z7784 u30 30) u40 40) u104 104),(R Z3998 u90 90),(R Z3998 u90 90)⟩⟩⟩,⟨⟨⟨Z174,Z4236,Z174,Z174⟩,⟨Z1147,(R (R Z5079 u78 78) u84 84),Z1147,Z1147⟩,⟨(R u107 Z2269 107),Z5831,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3258 u123 123),(R Z7304 u16 16),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z344,Z4644,Z344,Z344⟩,⟨(R Z1490 u30 30),(R Z5202 u84 84),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R Z2485 u104 104),(R Z6775 u16 16),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3510,(R Z7425 u30 30),Z3510,Z3510⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4833 u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1772,(R Z5371 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2682 49),(R Z6928 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3763,(R Z7632 u64 64),Z3763,Z3763⟩⟩,⟨⟨(R Z959 u23 23),(R Z4955 u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1994,(R (R Z5616 u90 90) u96 96),Z1994,Z1994⟩,⟨(R Z2970 u60 60),(R Z7173 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨(R (R Z4071 u76 76) u90 90),(R (R (R Z7839 u40 40) u64 64) u104 104),(R (R Z4071 u76 76) u90 90),(R (R Z4071 u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4084 u76 76) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z990,(R Z4964 u76 76),Z990,Z990⟩,⟨(R Z2018 u40 40),(R Z5626 u90 90),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u124 Z2984 124),(R Z7180 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4249,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u87 Z1179 87),(R (R Z5086 u78 78) u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5856,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3293,(R (R (R Z7314 u16 16) u40 40) u104 104),Z3293,Z3293⟩⟩,⟨⟨Z354,Z4672,Z354,Z354⟩,⟨Z1495,Z5211,Z1495,Z1495⟩,⟨(R u49 Z2493 49),(R (R Z6787 u40 40) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3524,(R Z7433 u64 64),Z3524,Z3524⟩⟩,⟨⟨(R u45 Z627 45),Z4853,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1780,(R (R Z5377 u84 84) u96 96),Z1780,Z1780⟩,⟨(R u113 Z2713 113),Z6934,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3774,Z7640,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4140 u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1068 u23 23),(R Z5010 u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5711 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3115 45),(R Z7218 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z249,(R (R Z4431 u90 90) u96 96),Z249,Z249⟩,⟨(R u87 Z1196 87),(R (R Z5120 u78 78) u90 90),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 Z2322 109),(R (R (R Z6272 u16 16) u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,(R Z7338 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R Z402 u104 104),(R Z4743 u76 76),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),Z5263,(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2519 113),Z6824,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3615,(R (R Z7477 u40 40) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4883,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1860 u40 40),(R (R Z5433 u90 90) u96 96),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2768,Z6969,Z2768,Z2768⟩,⟨Z3861,(R Z7672 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4166 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z5035 u76 76),Z1108,Z1108⟩,⟨Z2205,(R Z5754 u96 96),Z2205,Z2205⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7257 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z286,Z4520,Z286,Z286⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R Z5152 u78 78) u96 96),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R u45 Z2338 45),(R (R Z6510 u40 40) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3418,(R (R (R Z7371 u16 16) u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z471,(R Z4766 u78 78),Z471,Z471⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5298,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2552 113),(R (R Z6871 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3665,(R (R (R Z7533 u30 30) u40 40) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R (R Z4913 u76 76) u78 78),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1890,Z5473,Z1890,Z1890⟩,⟨(R u56 Z2792 56),(R Z7021 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3930,(R (R Z7721 u40 40) u104 104),Z3930,Z3930⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4220,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1136,(R Z5064 u78 78),Z1136,Z1136⟩,⟨(R u107 Z2234 107),(R Z5781 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3209,(R Z7291 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z328,(R Z4568 u96 96),Z328,Z328⟩,⟨(R u92 (R u91 Z1387 91) 92),(R Z5178 u78 78),(R u92 (R u91 Z1387 91) 92),(R u92 (R u91 Z1387 91) 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6755 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3465,(R (R Z7397 u16 16) u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u43 Z521 43),(R Z4794 u84 84),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1731,(R (R Z5341 u84 84) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2614 113),Z6913,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3713,(R Z7601 u30 30),Z3713,Z3713⟩⟩,⟨⟨Z905,(R Z4935 u76 76),Z905,Z905⟩,⟨Z1975,(R Z5600 u90 90),Z1975,Z1975⟩,⟨(R u49 Z2902 49),(R Z7081 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨(R Z4010 u96 96),(R (R Z7795 u30 30) u64 64),(R Z4010 u96 96),(R Z4010 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4101 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z996,(R (R Z4983 u76 76) u90 90),Z996,Z996⟩,⟨Z2038,(R Z5633 u90 90),Z2038,Z2038⟩,⟨(R u43 Z3011 43),(R Z7185 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4256 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1183 87),(R (R Z5092 u78 78) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 Z2309 45),(R (R Z6008 u40 40) u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3317,(R Z7321 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4692,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1499,Z5220,Z1499,Z1499⟩,⟨(R u113 Z2507 113),Z6794,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3557,(R Z7443 u64 64),Z3557,Z3557⟩⟩,⟨⟨(R u45 Z634 45),(R Z4859 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u43 Z1789 43),(R Z5389 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2720 113),Z6942,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3813,(R (R (R Z7654 u30 30) u40 40) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z35,(R Z4148 u78 78),Z35,Z35⟩,⟨Z1077,(R (R Z5014 u76 76) u96 96),Z1077,Z1077⟩,⟨Z2175,Z5720,Z2175,Z2175⟩,⟨(R u109 Z3139 109),(R Z7229 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z263,(R Z4445 u90 90),Z263,Z263⟩,⟨(R u87 Z1200 87),(R (R Z5126 u78 78) u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 Z2326 109),(R Z6314 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3373,(R (R Z7344 u16 16) u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z414 1),(R Z4750 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1572,(R Z5269 u96 96),Z1572,Z1572⟩,⟨(R u49 Z2524 49),(R (R Z6833 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,(R Z7485 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R Z748 u16 16),Z4892,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1867,(R Z5454 u96 96),Z1867,Z1867⟩,⟨Z2778,(R (R Z6976 u40 40) u104 104),Z2778,Z2778⟩,⟨Z3874,(R (R (R Z7677 u40 40) u64 64) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4181 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1124,(R Z5041 u76 76),Z1124,Z1124⟩,⟨(R u43 Z2213 43),(R Z5760 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3193,(R Z7261 u30 30),Z3193,Z3193⟩⟩,⟨⟨(R Z295 u78 78),Z4531,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1276 u27 27),(R Z5159 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u109 Z2358 109),(R (R Z6656 u40 40) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3437,(R (R (R Z7377 u16 16) u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z477,(R Z4771 u90 90),Z477,Z477⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5306,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2556 113),(R Z6877 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3675,Z7558,Z3675,Z3675⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4919 u76 76) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1924 109),Z5482,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u87 Z2829 87),Z7029,(R u87 Z2829 87),(R u87 Z2829 87)⟩,⟨(R Z3978 u78 78),(R (R (R Z7770 u30 30) u40 40) u104 104),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨Z141,Z4228,Z141,Z141⟩,⟨Z1140,(R Z5068 u78 78),Z1140,Z1140⟩,⟨Z2242,Z5810,Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R Z7295 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z333,(R Z4584 u96 96),Z333,Z333⟩,⟨(R u92 (R u91 Z1392 91) 92),(R Z5186 u78 78),(R u92 (R u91 Z1392 91) 92),(R u92 (R u91 Z1392 91) 92)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6763 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3495,Z7406,Z3495,Z3495⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4811,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1754,(R (R Z5346 u84 84) u90 90),Z1754,Z1754⟩,⟨(R u56 Z2640 56),(R Z6919 u16 16),(R u56 Z2640 56),(R u56 Z2640 56)⟩,⟨Z3739,(R Z7617 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R (R Z4942 u76 76) u84 84) u96 96),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1987,(R Z5607 u90 90),Z1987,Z1987⟩,⟨Z2946,(R (R (R Z7139 u30 30) u40 40) u104 104),Z2946,Z2946⟩,⟨Z4046,Z7828,Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4117 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,(R (R Z4989 u76 76) u90 90),Z1005,Z1005⟩,⟨(R Z2046 u104 104),(R Z5641 u90 90),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7193 u30 30),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4330 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1187 87),(R Z5096 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z2313 109),(R (R Z6210 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,(R Z7327 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z381,Z4730,Z381,Z381⟩,⟨Z1514,(R Z5241 u90 90),Z1514,Z1514⟩,⟨(R u113 Z2511 113),Z6803,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3570,(R Z7457 u30 30),Z3570,Z3570⟩⟩,⟨⟨(R u109 Z663 109),(R Z4863 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1819 107),(R Z5397 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2736 56),(R (R Z6953 u40 40) u104 104),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3827,(R Z7658 u30 30),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4152 u78 78) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z5020 u76 76) u96 96),Z1095,Z1095⟩,⟨Z2180,Z5733,Z2180,Z2180⟩,⟨(R u109 Z3147 109),Z7234,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z270,(R Z4465 u90 90),Z270,Z270⟩,⟨Z1215,(R Z5142 u78 78),Z1215,Z1215⟩,⟨(R u45 Z2330 45),Z6334,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3382,(R (R Z7362 u16 16) u30 30),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4755 u78 78) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1588,(R Z5275 u96 96),Z1588,Z1588⟩,⟨(R u49 Z2528 49),(R Z6851 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3635,Z7501,Z3635,Z3635⟩⟩,⟨⟨Z772,Z4903,Z772,Z772⟩,⟨Z1879,Z5462,Z1879,Z1879⟩,⟨(R Z2782 u120 120),(R Z6981 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3878,(R Z7684 u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z87,(R Z4186 u78 78),Z87,Z87⟩,⟨Z1128,(R Z5049 u76 76),Z1128,Z1128⟩,⟨(R u43 Z2221 43),(R Z5766 u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3200,(R Z7277 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z300,Z4552,Z300,Z300⟩,⟨(R u91 Z1293 91),(R Z5165 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R Z2381 u78 78),Z6718,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3454,(R (R (R Z7384 u16 16) u40 40) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4778,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5317 u84 84) u96 96),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2575,(R Z6885 u16 16),Z2575,Z2575⟩,⟨Z3683,Z7571,Z3683,Z3683⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4924 u76 76) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1939,Z5492,Z1939,Z1939⟩,⟨(R u56 Z2841 56),(R Z7035 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3983,(R (R (R Z7776 u30 30) u40 40) u104 104),Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z160,Z4233,Z160,Z160⟩,⟨Z1144,(R (R (R Z5075 u78 78) u84 84) u90 90),Z1144,Z1144⟩,⟨(R u43 Z2247 43),Z5826,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3239,(R (R (R Z7301 u16 16) u40 40) u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u87 Z340 87),Z4620,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1466,(R Z5197 u84 84),Z1466,Z1466⟩,⟨(R Z2482 u104 104),(R (R Z6770 u16 16) u30 30),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3503,(R Z7414 u30 30),Z3503,Z3503⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4830 u90 90),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1769,(R (R Z5363 u84 84) u96 96),Z1769,Z1769⟩,⟨(R u124 Z2668 124),(R Z6925 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3760,Z7628,Z3760,Z3760⟩⟩,⟨⟨Z936,(R (R Z4950 u76 76) u84 84),Z936,Z936⟩,⟨(R Z1991 u104 104),(R (R Z5611 u90 90) u96 96),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2963,(R (R Z7160 u40 40) u104 104),Z2963,Z2963⟩,⟨(R Z4054 u76 76),(R (R Z7834 u40 40) u104 104),(R Z4054 u76 76),(R Z4054 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4122 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1063 u23 23),(R Z5004 u76 76),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5652 u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7203,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4426 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1192 87),(R (R Z5116 u78 78) u90 90),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z2317 109),(R (R Z6258 u16 16) u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3327,(R Z7332 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z391,(R (R Z4735 u76 76) u84 84),Z391,Z391⟩,⟨Z1518,(R Z5258 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2515 113),Z6814,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3608,(R Z7473 u64 64),Z3608,Z3608⟩⟩,⟨⟨(R Z693 u16 16),Z4874,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1837,(R Z5407 u84 84),Z1837,Z1837⟩,⟨(R u56 Z2749 56),(R Z6962 u30 30),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3832,Z7664,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4157 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,(R Z5028 u76 76),Z1101,Z1101⟩,⟨Z2201,Z5745,Z2201,Z2201⟩,⟨Z3158,(R Z7239 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z276,(R Z4513 u96 96),Z276,Z276⟩,⟨(R u56 Z1219 56),(R (R Z5148 u78 78) u96 96),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 Z2334 45),(R Z6458 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3393,(R (R Z7366 u16 16) u30 30),Z3393,Z3393⟩⟩,⟨⟨Z460,(R Z4760 u78 78),Z460,Z460⟩,⟨(R u91 Z1611 91),Z5286,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u49 Z2532 49),(R (R Z6863 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3653,Z7508,Z3653,Z3653⟩⟩,⟨⟨Z776,(R (R (R Z4908 u76 76) u78 78) u90 90),Z776,Z776⟩,⟨(R Z1886 u104 104),(R Z5467 u96 96),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R Z2786 u120 120),(R (R (R Z7003 u30 30) u40 40) u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3882,(R Z7700 u30 30),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4204 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1132,(R Z5058 u78 78),Z1132,Z1132⟩,⟨(R u107 Z2226 107),(R Z5772 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3205,(R (R (R Z7282 u40 40) u64 64) u104 104),Z3205,Z3205⟩⟩,⟨⟨Z318,(R Z4559 u96 96),Z318,Z318⟩,⟨Z1316,(R Z5171 u78 78),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3460,(R Z7388 u16 16),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4786 u84 84) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5321 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2602 113),Z6904,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3707,(R Z7577 u64 64),Z3707,Z3707⟩⟩,⟨⟨Z883,(R Z4929 u76 76),Z883,Z883⟩,⟨(R Z1964 u40 40),Z5501,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7056 u16 16),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨(R Z4000 u90 90),(R (R (R (R Z7786 u30 30) u40 40) u64 64) u104 104),(R Z4000 u90 90),(R Z4000 u90 90)⟩⟩⟩,⟨⟨⟨Z180,Z4245,Z180,Z180⟩,⟨(R u87 Z1175 87),(R (R Z5080 u78 78) u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u107 Z2270 107),Z5837,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3260 u123 123),(R Z7305 u16 16),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u87 Z345 87),Z4648,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1491 u30 30),(R Z5203 u84 84),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R Z2486 u104 104),(R (R Z6778 u16 16) u64 64),(R Z2486 u104 104),(R Z2486 u104 104)⟩,⟨Z3517,(R (R Z7428 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4836 u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1774,(R Z5372 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2688 49),(R Z6929 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3764,(R Z7634 u30 30),Z3764,Z3764⟩⟩,⟨⟨(R Z960 u27 27),(R (R Z4956 u76 76) u96 96),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1995 u104 104),(R Z5617 u90 90),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2971,(R Z7175 u16 16),Z2971,Z2971⟩,⟨(R (R Z4072 u76 76) u90 90),(R (R (R Z7841 u40 40) u64 64) u104 104),(R (R Z4072 u76 76) u90 90),(R (R Z4072 u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4092 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z992,(R Z4965 u76 76),Z992,Z992⟩,⟨(R Z2020 u40 40),(R Z5627 u90 90),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u124 Z2986 124),(R (R (R Z7182 u16 16) u40 40) u104 104),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4251,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u87 Z1180 87),(R (R Z5087 u78 78) u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z2299 45),Z5862,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3296 124),(R Z7315 u16 16),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z356,Z4674,Z356,Z356⟩,⟨Z1496,(R Z5212 u96 96),Z1496,Z1496⟩,⟨(R u49 Z2495 49),Z6788,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3525,(R Z7435 u30 30),Z3525,Z3525⟩⟩,⟨⟨(R u45 Z628 45),Z4854,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1781,(R (R Z5380 u84 84) u96 96),Z1781,Z1781⟩,⟨(R u113 Z2714 113),Z6935,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3794,Z7641,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4145 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1070 87),(R Z5011 u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5712 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u45 Z3121 45),Z7223,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z258,(R (R Z4432 u90 90) u96 96),Z258,Z258⟩,⟨(R u87 Z1197 87),(R (R Z5121 u78 78) u90 90),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z2323 109),(R Z6288 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,(R Z7339 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R Z403 u104 104),(R Z4745 u76 76),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R (R Z1569 u78 78) u96 96),Z5266,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2521 113),Z6825,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3616,(R (R (R Z7478 u40 40) u64 64) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z724,Z4887,Z724,Z724⟩,⟨(R Z1862 u40 40),(R Z5438 u90 90),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2769,Z6971,Z2769,Z2769⟩,⟨Z3866,(R (R Z7673 u40 40) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4168 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,(R Z5036 u76 76),Z1111,Z1111⟩,⟨Z2206,(R Z5755 u96 96),Z2206,Z2206⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7258 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z289,Z4524,Z289,Z289⟩,⟨Z1254,(R (R Z5155 u78 78) u96 96),Z1254,Z1254⟩,⟨(R u45 Z2339 45),(R Z6596 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3432,(R Z7373 u16 16),Z3432,Z3432⟩⟩,⟨⟨Z472,(R Z4767 u78 78),Z472,Z472⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5301,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2553 113),(R (R Z6872 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3670,(R Z7537 u30 30),Z3670,Z3670⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z4914 u76 76) u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u45 Z1892 45),Z5476,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2793 56),(R (R Z7022 u40 40) u104 104),(R u56 Z2793 56),(R u56 Z2793 56)⟩,⟨(R Z3974 u76 76),(R (R (R Z7722 u40 40) u64 64) u104 104),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4221,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,(R Z5065 u78 78),Z1137,Z1137⟩,⟨(R u107 Z2235 107),(R Z5782 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3210,(R Z7292 u64 64),Z3210,Z3210⟩⟩,⟨⟨Z330,(R Z4570 u96 96),Z330,Z330⟩,⟨(R u92 (R u91 Z1388 91) 92),(R Z5181 u78 78),(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,⟨Z2435,(R (R Z6758 u40 40) u104 104),Z2435,Z2435⟩,⟨Z3467,Z7399,Z3467,Z3467⟩⟩,⟨⟨(R u43 Z525 43),(R Z4797 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1742,(R (R (R Z5342 u84 84) u90 90) u96 96),Z1742,Z1742⟩,⟨(R u113 Z2617 113),(R Z6916 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3715,(R Z7603 u30 30),Z3715,Z3715⟩⟩,⟨⟨Z906,(R Z4936 u76 76),Z906,Z906⟩,⟨Z1976,(R Z5602 u90 90),Z1976,Z1976⟩,⟨(R u113 Z2928 113),(R (R Z7089 u40 40) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨(R Z4012 u96 96),(R (R Z7796 u30 30) u64 64),(R Z4012 u96 96),(R Z4012 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4103 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R (R Z4984 u76 76) u90 90),Z999,Z999⟩,⟨Z2041,(R Z5636 u90 90),Z2041,Z2041⟩,⟨(R u43 Z3016 43),(R Z7186 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4276 u84 84) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1184 87),(R Z5093 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 Z2310 45),(R Z6037 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3318,(R (R Z7323 u16 16) u30 30),Z3318,Z3318⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4702,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1500,Z5221,Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R (R Z6800 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3559,(R Z7453 u30 30),Z3559,Z3559⟩⟩,⟨⟨(R u109 Z657 109),(R Z4860 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1801 43),(R Z5391 u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2725 113),Z6944,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3817,(R Z7655 u30 30),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4149 u78 78) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1082 87),(R (R Z5015 u76 76) u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2176,Z5726,Z2176,Z2176⟩,⟨(R u109 Z3141 109),Z7231,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z264,(R Z4447 u90 90),Z264,Z264⟩,⟨Z1201,(R (R Z5138 u78 78) u96 96),Z1201,Z1201⟩,⟨(R u109 Z2327 109),(R Z6316 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3375,(R Z7349 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z434 65),(R Z4751 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1575,(R Z5270 u96 96),Z1575,Z1575⟩,⟨(R u49 Z2525 49),Z6835,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,(R Z7488 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z749 u16 16),Z4893,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1873,Z5455,Z1873,Z1873⟩,⟨Z2779,Z6977,Z2779,Z2779⟩,⟨Z3875,Z7678,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1125,(R Z5042 u76 76),Z1125,Z1125⟩,⟨(R u43 Z2214 43),(R Z5761 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3195,(R Z7263 u30 30),Z3195,Z3195⟩⟩,⟨⟨(R Z297 u78 78),Z4532,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1278 u27 27),(R Z5160 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2360 109),(R (R Z6666 u40 40) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3439,(R Z7379 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z478,Z4773,Z478,Z478⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5312,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),Z6879,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3677,(R Z7563 u64 64),Z3677,Z3677⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4920 u76 76) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1925 109),Z5483,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u87 Z2831 87),(R Z7030 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩,⟨(R Z3979 u78 78),(R Z7771 u30 30),(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩,⟨⟨⟨Z149,Z4229,Z149,Z149⟩,⟨Z1141,(R Z5071 u78 78),Z1141,Z1141⟩,⟨(R u43 Z2243 43),Z5816,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3235 u64 64),(R Z7296 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4586 u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u92 (R u91 Z1394 91) 92),(R Z5192 u78 78),(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6764 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3498,Z7408,Z3498,Z3498⟩⟩,⟨⟨(R u107 Z556 107),Z4812,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1755,(R (R Z5347 u84 84) u90 90),Z1755,Z1755⟩,⟨(R u56 Z2647 56),(R Z6920 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3756,(R (R (R Z7622 u40 40) u64 64) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z4944 u76 76) u84 84),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1988,(R (R Z5608 u90 90) u96 96),Z1988,Z1988⟩,⟨Z2952,(R (R Z7144 u30 30) u64 64),Z2952,Z2952⟩,⟨Z4048,(R Z7829 u64 64),Z4048,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4118 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,(R (R Z4990 u76 76) u90 90),Z1008,Z1008⟩,⟨(R Z2047 u104 104),(R Z5642 u90 90),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R (R Z7196 u40 40) u104 104),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4332 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1189 87),(R Z5097 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 Z2314 109),(R Z6236 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3322,(R Z7328 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z384,Z4732,Z384,Z384⟩,⟨Z1515,(R Z5242 u90 90),Z1515,Z1515⟩,⟨(R u113 Z2512 113),(R Z6805 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R Z7459 u30 30),Z3589,Z3589⟩⟩,⟨⟨(R u109 Z664 109),(R Z4866 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1827 107),(R Z5398 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2745 56),Z6955,(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3829,(R (R Z7659 u30 30) u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4153 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,(R Z5023 u76 76),Z1096,Z1096⟩,⟨Z2195,Z5738,Z2195,Z2195⟩,⟨(R u109 Z3150 109),Z7235,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z271,(R Z4466 u90 90),Z271,Z271⟩,⟨(R u56 Z1216 56),(R Z5143 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z2331 45),(R (R Z6378 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3384,(R (R Z7363 u16 16) u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z449 65),(R Z4757 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5276 u96 96),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u49 Z2529 49),(R Z6853 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3637,(R Z7503 u30 30),Z3637,Z3637⟩⟩,⟨⟨Z773,(R (R Z4904 u76 76) u78 78),Z773,Z773⟩,⟨Z1883,(R Z5464 u96 96),Z1883,Z1883⟩,⟨(R Z2783 u120 120),Z6987,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3879,Z7685,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4188 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1129,(R Z5050 u76 76),Z1129,Z1129⟩,⟨(R u43 Z2222 43),(R Z5767 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3202,(R (R Z7279 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z307,(R Z4554 u96 96),Z307,Z307⟩,⟨(R u91 Z1296 91),(R Z5166 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6719,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3455,(R (R (R Z7385 u16 16) u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4779,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5318 u84 84),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z6895 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3684,Z7573,Z3684,Z3684⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4926 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1943,Z5494,Z1943,Z1943⟩,⟨(R u56 Z2844 56),(R Z7036 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩,⟨Z3984,(R (R (R Z7782 u30 30) u40 40) u104 104),Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z161,Z4234,Z161,Z161⟩,⟨Z1145,(R (R Z5077 u78 78) u84 84),Z1145,Z1145⟩,⟨(R u43 Z2249 43),Z5827,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3241,(R Z7302 u16 16),Z3241,Z3241⟩⟩,⟨⟨Z341,Z4628,Z341,Z341⟩,⟨Z1477,(R (R Z5198 u84 84) u96 96),Z1477,Z1477⟩,⟨(R Z2483 u104 104),(R (R (R Z6773 u16 16) u40 40) u104 104),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3505,Z7419,Z3505,Z3505⟩⟩,⟨⟨(R Z587 u16 16),(R Z4831 u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1770,(R Z5367 u84 84),Z1770,Z1770⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z6926 u16 16) u40 40) u104 104),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3761,(R Z7629 u64 64),Z3761,Z3761⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z4951 u76 76) u84 84),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R Z1992 u104 104),(R (R Z5612 u90 90) u96 96),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2964,(R (R (R Z7162 u40 40) u64 64) u104 104),Z2964,Z2964⟩,⟨(R Z4056 u76 76),(R (R (R Z7836 u40 40) u64 64) u104 104),(R Z4056 u76 76),(R Z4056 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4124 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1064 u23 23),(R Z5005 u76 76),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5708 u96 96),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3105,(R Z7206 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z237 65),(R Z4428 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1193 87),(R (R (R Z5117 u78 78) u90 90) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z2319 109),(R (R Z6259 u16 16) u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,(R (R Z7334 u16 16) u30 30),Z3328,Z3328⟩⟩,⟨⟨Z393,(R (R Z4738 u76 76) u90 90),Z393,Z393⟩,⟨Z1554,Z5259,Z1554,Z1554⟩,⟨(R u113 Z2516 113),Z6818,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3609,(R (R Z7474 u40 40) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4875,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1853,(R Z5410 u84 84),Z1853,Z1853⟩,⟨(R u56 Z2750 56),Z6964,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3847,(R Z7666 u64 64),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4159 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,(R Z5030 u76 76),Z1102,Z1102⟩,⟨Z2202,Z5746,Z2202,Z2202⟩,⟨(R Z3179 u64 64),(R (R Z7242 u40 40) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z277,(R Z4514 u96 96),Z277,Z277⟩,⟨(R u56 Z1220 56),(R (R Z5149 u78 78) u96 96),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u45 Z2335 45),(R Z6460 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3394,(R (R Z7367 u16 16) u30 30),Z3394,Z3394⟩⟩,⟨⟨Z465,(R Z4761 u78 78),Z465,Z465⟩,⟨(R u87 Z1612 87),Z5287,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2549 113),(R Z6868 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3654,Z7510,Z3654,Z3654⟩⟩,⟨⟨Z812,(R (R Z4910 u76 76) u78 78),Z812,Z812⟩,⟨Z1887,(R Z5468 u96 96),Z1887,Z1887⟩,⟨Z2787,(R Z7005 u30 30),Z2787,Z2787⟩,⟨Z3884,(R Z7703 u30 30),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4212,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1133,(R (R Z5060 u78 78) u90 90),Z1133,Z1133⟩,⟨(R u107 Z2228 107),(R Z5774 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3206,(R Z7286 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z321 u23 23),(R Z4560 u96 96),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1317,(R Z5172 u78 78),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6742 u40 40) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3462,(R (R Z7391 u16 16) u64 64),Z3462,Z3462⟩⟩,⟨⟨Z512,(R Z4788 u84 84),Z512,Z512⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5322 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2604 113),Z6905,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3708,Z7584,Z3708,Z3708⟩⟩,⟨⟨Z894,(R Z4930 u76 76),Z894,Z894⟩,⟨(R Z1965 u40 40),Z5502,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R (R Z7062 u16 16) u40 40) u104 104),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩,⟨Z4005,(R Z7789 u30 30),Z4005,Z4005⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4246,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u87 Z1176 87),(R (R Z5081 u78 78) u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5838,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z3262 u123 123),(R (R Z7306 u16 16) u64 64),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u87 Z346 87),Z4652,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1492,(R Z5206 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2490 49),Z6779,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3519,Z7429,Z3519,Z3519⟩⟩,⟨⟨Z618,(R Z4837 u90 90),Z618,Z618⟩,⟨Z1775,(R (R Z5373 u84 84) u96 96),Z1775,Z1775⟩,⟨(R u49 Z2694 49),(R Z6930 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3767,Z7636,Z3767,Z3767⟩⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z4958 u76 76),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1996,(R Z5619 u90 90),Z1996,Z1996⟩,⟨(R u124 Z2973 124),(R Z7176 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨(R Z4078 u76 76),(R (R (R Z7842 u40 40) u64 64) u104 104),(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4096 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z993,(R (R Z4980 u76 76) u90 90),Z993,Z993⟩,⟨(R Z2021 u40 40),(R Z5631 u90 90),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2989,(R Z7183 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z195 1),Z4252,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1181 87),(R (R Z5089 u78 78) u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 Z2300 45),Z5868,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3302 124),(R Z7316 u16 16),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z359,Z4676,Z359,Z359⟩,⟨Z1497,Z5214,Z1497,Z1497⟩,⟨(R u49 Z2505 49),Z6790,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3553,(R (R Z7438 u40 40) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u45 Z631 45),Z4857,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1782,(R (R Z5381 u84 84) u96 96),Z1782,Z1782⟩,⟨(R u113 Z2718 113),(R Z6937 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3799,(R Z7652 u30 30),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4146 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1071 87),(R (R Z5012 u76 76) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2155,(R Z5715 u96 96),Z2155,Z2155⟩,⟨(R u109 Z3134 109),(R Z7226 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z261,(R Z4440 u90 90),Z261,Z261⟩,⟨(R u87 Z1198 87),(R (R Z5122 u78 78) u90 90),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z2324 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,(R Z7341 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R Z404 u104 104),(R Z4746 u76 76),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R Z1570 u78 78) u90 90),Z5267,(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨Z2522,Z6827,Z2522,Z2522⟩,⟨Z3617,Z7480,Z3617,Z3617⟩⟩,⟨⟨(R Z746 u16 16),Z4888,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1863 u40 40),(R Z5441 u90 90),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2770,(R Z6973 u30 30),Z2770,Z2770⟩,⟨Z3868,(R (R Z7674 u40 40) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4170 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5037 u76 76),Z1114,Z1114⟩,⟨(R u43 Z2210 43),(R Z5756 u96 96),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3186,(R (R (R Z7259 u30 30) u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z292,Z4528,Z292,Z292⟩,⟨Z1260,(R (R Z5156 u78 78) u96 96),Z1260,Z1260⟩,⟨(R u109 Z2356 109),(R (R Z6597 u30 30) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3433,(R Z7374 u16 16),Z3433,Z3433⟩⟩,⟨⟨Z475,(R Z4768 u84 84),Z475,Z475⟩,⟨(R u91 Z1617 91),Z5302,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2554 113),(R (R (R Z6873 u40 40) u64 64) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3671,(R (R Z7552 u40 40) u104 104),Z3671,Z3671⟩⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R (R Z4915 u76 76) u78 78),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z1913,Z5479,Z1913,Z1913⟩,⟨(R u56 Z2795 56),(R (R (R Z7026 u40 40) u64 64) u104 104),(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨(R Z3976 u76 76),Z7728,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4223,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1138,(R Z5066 u78 78),Z1138,Z1138⟩,⟨(R u107 Z2239 107),(R Z5788 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3211,(R Z7293 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z331,(R Z4572 u96 96),Z331,Z331⟩,⟨(R u92 (R u91 Z1389 91) 92),(R Z5182 u78 78),(R u92 (R u91 Z1389 91) 92),(R u92 (R u91 Z1389 91) 92)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6759,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3488,(R Z7402 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R u43 Z530 43),(R Z4798 u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1743,(R (R Z5344 u84 84) u90 90),Z1743,Z1743⟩,⟨(R Z2626 u123 123),(R Z6917 u16 16),(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3733,(R (R Z7604 u30 30) u64 64),Z3733,Z3733⟩⟩,⟨⟨Z907,(R (R Z4937 u76 76) u84 84),Z907,Z907⟩,⟨Z1979,(R Z5603 u90 90),Z1979,Z1979⟩,⟨(R u113 Z2937 113),(R (R Z7112 u40 40) u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z4020,(R (R Z7819 u40 40) u104 104),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4104 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1001,(R (R Z4985 u76 76) u90 90),Z1001,Z1001⟩,⟨(R Z2043 u104 104),(R Z5637 u90 90),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u124 Z3089 124),(R (R Z7187 u16 16) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4308 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1185 87),(R Z5094 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 Z2311 45),Z6042,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3319,(R Z7325 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4704,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1501,(R Z5236 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2509 113),Z6801,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3560,(R (R (R Z7455 u30 30) u40 40) u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u109 Z659 109),(R Z4861 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1815 107),(R Z5392 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2726 113),Z6946,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3823,(R Z7656 u30 30),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4150 u78 78) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1083 87),(R (R Z5016 u76 76) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2177,Z5727,Z2177,Z2177⟩,⟨(R u109 Z3143 109),(R (R Z7232 u40 40) u104 104),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z267,(R Z4448 u90 90),Z267,Z267⟩,⟨Z1212,(R Z5139 u78 78),Z1212,Z1212⟩,⟨(R u109 Z2328 109),(R (R Z6326 u40 40) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3378,(R Z7351 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4752 u78 78) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1576,(R Z5271 u96 96),Z1576,Z1576⟩,⟨(R u49 Z2526 49),(R Z6848 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3632,Z7489,Z3632,Z3632⟩⟩,⟨⟨Z761,Z4896,Z761,Z761⟩,⟨Z1877,Z5458,Z1877,Z1877⟩,⟨Z2780,Z6978,Z2780,Z2780⟩,⟨Z3876,Z7680,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4183 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,(R Z5045 u76 76),Z1126,Z1126⟩,⟨(R u43 Z2216 43),(R Z5762 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3197,(R (R Z7264 u30 30) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z298 u78 78),Z4536,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1279,(R Z5163 u78 78),Z1279,Z1279⟩,⟨(R u109 Z2361 109),(R (R (R Z6672 u40 40) u64 64) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3451,(R (R Z7382 u16 16) u64 64),Z3451,Z3451⟩⟩,⟨⟨Z483,(R Z4774 u96 96),Z483,Z483⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5314 u84 84) u90 90),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R Z6880 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3680,Z7567,Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4921 u76 76) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1930 109),Z5486,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u87 Z2833 87),Z7032,(R u87 Z2833 87),(R u87 Z2833 87)⟩,⟨(R Z3980 u78 78),(R Z7772 u30 30),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨Z158,Z4231,Z158,Z158⟩,⟨Z1142,(R Z5072 u78 78),Z1142,Z1142⟩,⟨(R u43 Z2244 43),Z5817,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3236 u64 64),(R (R Z7298 u16 16) u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z335,(R Z4588 u96 96),Z335,Z335⟩,⟨(R u91 Z1403 91),(R Z5193 u84 84),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2477,(R Z6766 u16 16),Z2477,Z2477⟩,⟨Z3500,(R Z7410 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4827 u90 90),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1756,(R (R Z5350 u84 84) u90 90),Z1756,Z1756⟩,⟨(R Z2652 u60 60),(R Z6921 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3758,Z7623,Z3758,Z3758⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4946 u76 76) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1989,(R (R Z5609 u90 90) u96 96),Z1989,Z1989⟩,⟨Z2953,(R (R Z7158 u40 40) u104 104),Z2953,Z2953⟩,⟨(R (R Z4050 u76 76) u78 78),(R Z7831 u64 64),(R (R Z4050 u76 76) u78 78),(R (R Z4050 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4119 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1014 u28 28),(R (R Z5002 u76 76) u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z2048,(R Z5645 u90 90),Z2048,Z2048⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7198,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4344,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1190 87),(R Z5100 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z2315 109),(R Z6252 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z7330 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z387,(R (R Z4733 u76 76) u78 78),Z387,Z387⟩,⟨Z1516,(R Z5245 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2513 113),Z6806,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,(R (R Z7460 u30 30) u64 64),Z3591,Z3591⟩⟩,⟨⟨(R Z665 u78 78),(R Z4867 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1828 107),(R Z5401 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2746 56),Z6959,(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3830,Z7662,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4155 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1098,(R Z5024 u76 76),Z1098,Z1098⟩,⟨Z2199,Z5741,Z2199,Z2199⟩,⟨(R u109 Z3151 109),Z7236,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z272,(R Z4467 u90 90),Z272,Z272⟩,⟨(R u56 Z1217 56),(R Z5146 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 Z2332 45),(R Z6416 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3388,(R (R (R (R Z7364 u16 16) u30 30) u40 40) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z455,(R (R Z4758 u78 78) u96 96),Z455,Z455⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5280,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u49 Z2530 49),(R (R Z6855 u30 30) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3641,(R (R Z7506 u40 40) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z774,(R (R (R Z4905 u76 76) u78 78) u84 84),Z774,Z774⟩,⟨(R Z1884 u104 104),(R Z5465 u96 96),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R Z2784 u120 120),Z6988,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3880,(R Z7686 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4192 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,(R Z5056 u76 76),Z1130,Z1130⟩,⟨(R u43 Z2223 43),(R Z5768 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3203,(R (R Z7280 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z309,(R Z4556 u96 96),Z309,Z309⟩,⟨(R Z1305 u90 90),(R Z5167 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6725 u40 40) u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3456,(R (R (R Z7386 u16 16) u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4782,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1678,(R Z5319 u84 84),Z1678,Z1678⟩,⟨(R u49 Z2579 49),(R Z6901 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3686,Z7574,Z3686,Z3686⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4927 u76 76) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1950,Z5497,Z1950,Z1950⟩,⟨(R u56 Z2847 56),(R Z7037 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩,⟨Z3992,(R (R (R Z7783 u30 30) u40 40) u104 104),Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z164,Z4235,Z164,Z164⟩,⟨Z1146,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1146,Z1146⟩,⟨(R u43 Z2251 43),Z5830,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3246,(R Z7303 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z343 87),Z4632,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1489 u30 30),(R Z5200 u84 84),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2484,(R Z6774 u16 16),Z2484,Z2484⟩,⟨Z3506,Z7423,Z3506,Z3506⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4832 u90 90),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1771,(R Z5368 u84 84),Z1771,Z1771⟩,⟨Z2681,(R Z6927 u16 16),Z2681,Z2681⟩,⟨Z3762,(R Z7631 u64 64),Z3762,Z3762⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z4953 u76 76) u90 90),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R Z1993 u104 104),(R (R Z5615 u90 90) u96 96),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2965,(R Z7169 u64 64),Z2965,Z2965⟩,⟨(R (R Z4069 u76 76) u90 90),(R (R Z7837 u40 40) u104 104),(R (R Z4069 u76 76) u90 90),(R (R Z4069 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4128 u78 78) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1065 u23 23),(R Z5006 u76 76),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5709 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3108 45),(R Z7214 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4429 u90 90) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1194 87),(R (R Z5118 u78 78) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 Z2320 109),(R (R Z6260 u16 16) u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,(R Z7335 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z396,(R Z4740 u76 76),Z396,Z396⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),Z5261,(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2517 113),(R Z6820 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,(R (R Z7475 u40 40) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4881,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1858 u40 40),(R Z5411 u84 84),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2754,Z6966,Z2754,Z2754⟩,⟨Z3848,Z7669,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4160 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R Z5031 u76 76),Z1105,Z1105⟩,⟨Z2203,Z5752,Z2203,Z2203⟩,⟨(R (R Z3180 u30 30) u64 64),Z7244,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z283,(R Z4515 u96 96),Z283,Z283⟩,⟨(R u56 Z1221 56),(R (R Z5150 u78 78) u96 96),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u45 Z2336 45),(R (R Z6470 u40 40) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3395,(R (R Z7368 u16 16) u30 30),Z3395,Z3395⟩⟩,⟨⟨Z466,(R Z4762 u78 78),Z466,Z466⟩,⟨(R u87 Z1613 87),Z5291,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2550 113),(R (R Z6869 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3658,(R Z7511 u64 64),Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z4911 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨(R Z1888 u104 104),(R Z5471 u96 96),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u56 Z2789 56),(R (R Z7008 u30 30) u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3885,(R (R Z7704 u30 30) u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4214 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,(R Z5062 u78 78),Z1134,Z1134⟩,⟨(R u107 Z2230 107),(R Z5777 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3207,Z7288,Z3207,Z3207⟩⟩,⟨⟨(R Z323 u23 23),(R Z4564 u96 96),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1327,(R Z5173 u78 78),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6748 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3463,(R Z7393 u16 16),Z3463,Z3463⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4789 u84 84) u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5325 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6908 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3710,(R Z7597 u30 30),Z3710,Z3710⟩⟩,⟨⟨Z896,(R Z4931 u76 76),Z896,Z896⟩,⟨(R Z1967 u40 40),Z5508,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R Z7067 u16 16) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,⟨Z4007,(R (R Z7790 u30 30) u64 64),Z4007,Z4007⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4247,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u87 Z1177 87),(R (R Z5082 u78 78) u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2273 107),Z5845,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3263 u123 123),(R Z7307 u16 16),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z348,Z4656,Z348,Z348⟩,⟨Z1493,(R Z5207 u84 84),Z1493,Z1493⟩,⟨(R u49 Z2491 49),Z6781,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3521,Z7430,Z3521,Z3521⟩⟩,⟨⟨(R u45 Z622 45),(R Z4849 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1778,(R (R Z5374 u84 84) u96 96),Z1778,Z1778⟩,⟨(R u113 Z2708 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3769,Z7638,Z3769,Z3769⟩⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z4960 u76 76),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z2012,(R Z5620 u90 90),Z2012,Z2012⟩,⟨(R u124 Z2975 124),(R Z7177 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨(R Z4080 u76 76),(R Z7850 u64 64),(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31605 ok31605)
