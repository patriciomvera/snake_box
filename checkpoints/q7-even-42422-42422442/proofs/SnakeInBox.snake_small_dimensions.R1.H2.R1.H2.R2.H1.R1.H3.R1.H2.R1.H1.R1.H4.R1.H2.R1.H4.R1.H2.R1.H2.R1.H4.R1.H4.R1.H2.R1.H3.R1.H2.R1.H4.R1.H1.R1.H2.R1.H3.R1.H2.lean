import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s35599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389599297) (lf 828759099197292592) (lf 57349)) (node (lf 8191210140627843072142) (lf 900827140743299136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064487979) (lf 7600959378354602573878) (lf 33539064487979) (lf 33539064487979)) (node (lf 761939) (lf 1071979318806954034) (lf 761939) (lf 761939))) (node (node (lf 9740205143287027277830) (lf 3244337) (lf 7010555472807673069606) (lf 9740205143287027277830)) (node (lf 15637815461) (lf 9150404794865009737744) (lf 15637815461) (lf 15637815461)) (node (lf 35738222010417) (lf 8265069198701746569292) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693637) (lf 6272631650169745866760) (lf 7315693637) (lf 7315693637))) (node (node (lf 113809185431691) (lf 3309923) (lf 1098975073886765104) (lf 113809185431691)) (node (lf 1062946280693907596) (lf 9298059816646293913624) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8560262138234951729288) (lf 1044951121422778380) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 6272631652368769122316) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295408773) (lf 107212987285534) (lf 14295408773) (lf 14295408773)) (node (lf 16443138213) (lf 9150404810258172526636) (lf 16443138213) (lf 16443138213)) (node (lf 1728595) (lf 1062972118612672548) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 738668408241160206) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1335431) (lf 3211529) (lf 134151156957244) (lf 1335431)) (node (lf 15101075617) (lf 1117002671837872200) (lf 15101075617) (lf 15101075617)) (node (lf 855786745484361882) (lf 9150449853951027707962) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1663131) (lf 129756532932668) (lf 1663131) (lf 1663131))) (node (node (lf 1138699) (lf 3178813) (lf 7010555475006696325162) (lf 1138699)) (node (lf 58827831877675) (lf 8265060158517142978576) (lf 58827831877675) (lf 58827831877675)) (node (lf 1614019) (lf 9298276029010826690656) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 8707628889501600137224) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 3178869) (lf 855785088431390776) (lf 26939175854089)) (node (lf 34637770743823) (lf 8264916051025648255006) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388872717) (lf 116008006680590) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 6789167508031340363788) (lf 15906676941) (lf 15906676941))) (node (node (lf 31337759285257) (lf 1116999920575774750) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307680295) (lf 7600977387255553949740) (lf 34638307680295) (lf 34638307680295)) (node (lf 972894631594852500) (lf 1062965521677123622) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577781943) (lf 792711603769704462) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 3195157) (lf 9002776810074652622884) (lf 4630683653)) (node (lf 1315106069256880132) (lf 1117009266760155220) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 35738356244511) (lf 7600959383852160712768) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709958062240) (lf 1062972120760156228) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 42334217707533) (lf 3457353) (lf 93463857561642) (lf 42334217707533)) (node (lf 33538393350187) (lf 9297870665461944008728) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412670172895966150788) (lf 1004407179635572744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621353597059760200) (lf 1062924286098374664) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 88520417992841) (lf 3506559) (lf 1071964470836232252) (lf 88520417992841)) (node (lf 1369121227842879504) (lf 7084387480700872769566) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 129756131049612) (lf 122605479264276) (lf 129756131049612) (lf 129756131049612)) (node (lf 16040960233) (lf 8707655913298387664908) (lf 16040960233) (lf 16040960233))) (node (node (lf 1302683) (lf 1116987273641484332) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651826838) (lf 1008908577555300398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 1044957720505810986) (lf 1728711) (lf 1728711)) (node (lf 8389615675) (lf 8560145012202737745934) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617434119) (lf 3227941) (lf 1044925280483246116) (lf 2617434119)) (node (lf 15503646887) (lf 9150296708473952649232) (lf 15503646887) (lf 15503646887)) (node (lf 4228243487) (lf 9298113881832055013440) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 6493884492663606050824) (lf 1925351) (lf 1925351))) (node (node (lf 13758472325) (lf 3359063) (lf 9003074050948594499626) (lf 13758472325)) (node (lf 59927477723173) (lf 7379535382582227583000) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 950350790235832332) (lf 57729796874311) (lf 57729796874311)) (node (lf 2040041) (lf 6051171644292049518604) (lf 2040041) (lf 2040041))) (node (node (lf 1220629) (lf 1008913528579162128) (lf 1062977062656868432) (lf 1220629)) (node (lf 11289668611578869858322) (lf 9298086841542593069086) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1071978770998050958) (lf 127558315409512) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 1098955282677465100) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10335977612) (lf 900827140072210486) (lf 10335977612) (lf 10335977612)) (node (lf 136902151184567) (lf 1117004865827602478) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967257) (lf 1004410480854859824) (lf 8120967257) (lf 8120967257)) (node (lf 139105000128748) (lf 90170691387428) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 1062946279820984368) (lf 155655)) (node (lf 12953329823) (lf 927848738507571264) (lf 12953329823) (lf 12953329823)) (node (lf 67624059232299) (lf 9150503894947532996662) (lf 67624059232299) (lf 67624059232299)) (node (lf 679963) (lf 1004407182856798264) (lf 679963) (lf 679963))) (node (node (lf 10268778631) (lf 3277107) (lf 828753594928267302) (lf 10268778631)) (node (lf 12416589961) (lf 9150422809263519252496) (lf 12416589961) (lf 12416589961)) (node (lf 106115691389105) (lf 9298113888429124780108) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778560549) (lf 8707601867903835865096) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955787) (lf 3228009) (lf 8707718983484380266544) (lf 113810124955787)) (node (lf 34637904994347) (lf 9150503878454858579992) (lf 34637904994347) (lf 34637904994347)) (node (lf 5302231115) (lf 1071979316256817164) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 7010501415318493364236) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691192343) (lf 864780749256523806) (lf 3691192343) (lf 3691192343)) (node (lf 16443187349) (lf 9150422824656682041388) (lf 16443187349) (lf 16443187349)) (node (lf 1990867) (lf 1004396186532397094) (lf 1990867) (lf 1990867)) (node (lf 139104664461525) (lf 747675607495917582) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1597579) (lf 3178765) (lf 1062957274937262148) (lf 1597579)) (node (lf 303139) (lf 954875282128011340) (lf 303139) (lf 303139)) (node (lf 1126002723126591642) (lf 9298059835337991585850) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321741) (lf 134155384815676) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885804043) (lf 3326269) (lf 8707655929791062081578) (lf 2885804043)) (node (lf 90068884532267570048622626) (lf 9150512881256066826256) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 46734412161093) (lf 122606285029384) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 792708306576998408) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3342709) (lf 1071957873766400056) (lf 44531361882121)) (node (lf 61027123585063) (lf 837756396002197534) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947140) (lf 122605076611086) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 765688907835981836) (lf 15906480301) (lf 15906480301))) (node (node (lf 10330573028832560988168) (lf 107213926809644) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107957927) (lf 9150512896649229615148) (lf 101717107957927) (lf 101717107957927)) (node (lf 729159) (lf 1004399485335765034) (lf 729159) (lf 729159)) (node (lf 8121131065) (lf 8560081961807954444302) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 792723699739787300) (lf 11074084997)) (node (lf 15369347237) (lf 1117015863829921888) (lf 15369347237) (lf 15369347237)) (node (lf 35738356146207) (lf 9298059838636526469184) (lf 35738356146207) (lf 35738356146207)) (node (lf 876645) (lf 130856849883216) (lf 876645) (lf 876645))) (node (node (lf 9887797121270128132100) (lf 3359055) (lf 1098971775351881770) (lf 9887797121270128132100)) (node (lf 24741897609229) (lf 9150359763266782461976) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899528711) (lf 1044951121154342920) (lf 4899528711) (lf 4899528711)) (node (lf 16712016103) (lf 855758701360300040) (lf 16712016103) (lf 16712016103))) (node (node (lf 97316510998665) (lf 734173610343907344) (lf 1062977062656868412) (lf 97316510998665)) (node (lf 12953460909) (lf 7600923336363444011038) (lf 12953460909) (lf 12953460909)) (node (lf 44535523139655) (lf 116009483894820) (lf 44535523139655) (lf 44535523139655)) (node (lf 15973843176) (lf 801717704855011340) (lf 15973843176) (lf 15973843176))) (node (node (lf 10671579283) (lf 107215269134382) (lf 10671579283) (lf 10671579283)) (node (lf 66524816023607) (lf 918839882200645678) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023647) (lf 1071979318270083114) (lf 2023647) (lf 2023647)) (node (lf 16980598971) (lf 8781713106670514438158) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 8707718976887310499876) (lf 13355786375)) (node (lf 11879637157) (lf 8264916043329066860560) (lf 11879637157) (lf 11879637157)) (node (lf 105015911309471) (lf 7822338331533634011208) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990891) (lf 720654014831771656) (lf 1990891) (lf 1990891))) (node (node (lf 17043571204107) (lf 3539287) (lf 828759092486406192) (lf 17043571204107)) (node (lf 97318390292621) (lf 9150422813661565763608) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 950356287794053132) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 639588116927201292) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981044251920580612) (lf 1135014318145765392) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550856883) (lf 9298167906335885885470) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412365) (lf 1004393987374891044) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727597867093) (lf 1062926485121794060) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1288063580369010710) (lf 1116999922186387510) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12953526425) (lf 1117009263874179118) (lf 12953526425) (lf 12953526425)) (node (lf 8120901657) (lf 1062965522348212272) (lf 8120901657) (lf 8120901657)) (node (lf 16980541676) (lf 1071947981517602854) (lf 16980541676) (lf 16980541676))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 855785095008075832) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 1116998271643877440) (lf 106113677910161) (lf 106113677910161)) (node (lf 94905178124557991190806554) (lf 9150593966940080570422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388744587329562) (lf 1062965522885083192) (lf 12765696388744587329562) (lf 12765696388744587329562))) (node (node (lf 10268778629) (lf 3424567) (lf 1044926379994873894) (lf 10268778629)) (node (lf 828759099600830600) (lf 7600923328666862616592) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 869299194036617376) (lf 9150539936938691559502) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638241445) (lf 7010510420318724866056) (lf 15638241445) (lf 15638241445))) (node (node (lf 927820697673220230) (lf 3195245) (lf 9003056039848619868208) (lf 927820697673220230)) (node (lf 26941189316623) (lf 9298086838244058185752) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 1004392886386851854) (lf 15772262603) (lf 15772262603)) (node (lf 110016824868412175078228012) (lf 8781388846397831544844) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893319) (lf 918823944785068062) (lf 10268893319) (lf 10268893319)) (node (lf 134152768077972) (lf 7600923344060025405484) (lf 134152768077972) (lf 134152768077972)) (node (lf 64327135043605) (lf 116009617293350) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 765690006005432334) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3326221) (lf 6567806592340562624548) (lf 872488965)) (node (lf 1351843) (lf 1117004870861127756) (lf 1351843) (lf 1351843)) (node (lf 68723570860077) (lf 9150512904345811009594) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389369933) (lf 1062972120357503038) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624254603) (lf 3227973) (lf 8707664936990316838954) (lf 13624254603)) (node (lf 129205167022219) (lf 9298113855443775946768) (lf 129205167022219) (lf 129205167022219)) (node (lf 117111747322053) (lf 950352988990685192) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 7010591485112017682440) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389073414974177288) (lf 3187075) (lf 882809985133166652) (lf 10035389073414974177288)) (node (lf 91277957943850287122169870) (lf 1008893184392413214) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 1071979316391034894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298226494919463764140) (lf 9002776796880513089548) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7969714099905612644488) (lf 864785690951942188) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 135802505322675) (lf 9150593961442522431532) (lf 135802505322675) (lf 135802505322675)) (node (lf 581655) (lf 122606955495466) (lf 581655) (lf 581655)) (node (lf 1121531563521933528) (lf 855761998687207438) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221601413) (lf 3359007) (lf 828752495416639524) (lf 13221601413)) (node (lf 15369347237) (lf 1135043456478969976) (lf 15369347237) (lf 15369347237)) (node (lf 34638576148511) (lf 9150503900445091135552) (lf 34638576148511) (lf 34638576148511)) (node (lf 942187) (lf 1099005866588143720) (lf 942187) (lf 942187))) (node (node (lf 11610988683) (lf 3539279) (lf 8707718980185845383210) (lf 11610988683)) (node (lf 59926403964941) (lf 927825091356901400) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512007) (lf 1071979315988381704) (lf 13490512007) (lf 13490512007)) (node (lf 16712016103) (lf 8707745983091911983112) (lf 16712016103) (lf 16712016103))) (node (node (lf 792713258540826760) (lf 878304191582781456) (lf 1099008059235991612) (lf 792713258540826760)) (node (lf 12953460909) (lf 9298023791147809767454) (lf 12953460909) (lf 12953460909)) (node (lf 12322785372643846045710) (lf 122606956314666) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 15973810352) (lf 8707691942095406694412) (lf 15973810352) (lf 15973810352))) (node (node (lf 12550627467) (lf 123156241842222) (lf 12550627467) (lf 12550627467)) (node (lf 1405189058732695606) (lf 1116998268757737518) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2023575) (lf 1004400585250062384) (lf 2023575) (lf 2023575)) (node (lf 2072701) (lf 1062937482922655764) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 8707908128071660404772) (lf 7305658333200028598407)) (node (lf 12416589991) (lf 864770297587679248) (lf 12416589991) (lf 12416589991)) (node (lf 105565935550622) (lf 8265069196502723313736) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990819) (lf 639585919246123016) (lf 1990819) (lf 1990819))) (node (node (lf 43433863553039) (lf 3375457) (lf 8707691961886615994416) (lf 43433863553039)) (node (lf 130303739125901) (lf 7600923333064909127704) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485877768) (lf 116007872462860) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7181262891) (lf 6272559594774731063308) (lf 7181262891) (lf 7181262891))) (node (node (lf 1220755) (lf 878304192119652376) (lf 1220755) (lf 1220755)) (node (lf 16308986035) (lf 864785690750468140) (lf 16308986035) (lf 16308986035)) (node (lf 53331750412305) (lf 1004399484933111844) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936103172250566740) (lf 6272559595874242691086) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88521357615247) (lf 918841538850160698) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622809) (lf 1135043453861691438) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 1098994319367241776) (lf 14564368537) (lf 14564368537)) (node (lf 1720442135784570942) (lf 93469226270762) (lf 1720442135784570942) (lf 1720442135784570942))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 10738073660) (lf 1335429)) (node (lf 12953329817) (lf 918844288233209928) (lf 12953329817) (lf 12953329817)) (node (lf 105015911211163) (lf 7527136375461634375738) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 116011630624828) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3277113) (lf 8781713119864653971494) (lf 110511187435657)) (node (lf 1044936280432230536) (lf 9298023783451228373008) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 869299194036617376) (lf 9298276019115222040654) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443547845) (lf 7010528434717234380808) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3342701) (lf 97861904072754) (lf 1187857)) (node (lf 61026184060943) (lf 9150593950447406153752) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634004080183119200394) (lf 950356287928270862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726061) (lf 747674507984289804) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671546503) (lf 954852741804097566) (lf 10671546503) (lf 10671546503)) (node (lf 1499191) (lf 9298023798844391161900) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 1004410480183771174) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130803) (lf 8707628892800135020558) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1409392645) (lf 3440913) (lf 765702101975515172) (lf 1409392645)) (node (lf 1351717) (lf 1117005970372755534) (lf 1351717) (lf 1351717)) (node (lf 1423205656265465914) (lf 9150593969139103825978) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1843297) (lf 116011630723140) (lf 1843297) (lf 1843297))) (node (node (lf 11476885643) (lf 3293511) (lf 8707691958588081111082) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 711652307095502872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670172896167502018) (lf 950360685572194312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266164902) (lf 855758700152324104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389090457605734408) (lf 3383707) (lf 1071961172301299772) (lf 10035389090457605734408)) (node (lf 35737416622097) (lf 7084369466302363254814) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886871693) (lf 1004399483859370004) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503516619794991923246) (lf 7010555458514021908492) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7969822190145161560200) (lf 1008900885470511148) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7010591510958326464662) (lf 864791188308672558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827033) (lf 1004410480452206634) (lf 1827033) (lf 1827033)) (node (lf 1121531562716496056) (lf 1062927584633257998) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1105927) (lf 3490079) (lf 9002839860469435924516) (lf 1105927)) (node (lf 10847144907794593103878) (lf 9150269686876188377104) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228341791) (lf 9150512907644345892928) (lf 4228341791) (lf 4228341791)) (node (lf 1925349) (lf 1099008066416705644) (lf 1925349) (lf 1925349))) (node (node (lf 11611021453) (lf 3375445) (lf 1062942977796210730) (lf 11611021453)) (node (lf 33538393350157) (lf 7379517368183718068248) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 1004384090159480844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 1071931485487497224) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3422724115) (lf 927848735286345744) (lf 1071961172301447230) (lf 3422724115)) (node (lf 1450129) (lf 7822338308443889827870) (lf 1450129) (lf 1450129)) (node (lf 131405532717199) (lf 14161281084) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 76971183144972) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805747853) (lf 138551552344110) (lf 10805747853) (lf 10805747853)) (node (lf 12416639129) (lf 1117002666804314158) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 116010288382000) (lf 5973385289) (lf 5973385289)) (node (lf 8389500989) (lf 855765297222090772) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 40133852274697) (lf 3244331) (lf 6494019617145101828134) (lf 40133852274697)) (node (lf 15637880999) (lf 1008885487811018768) (lf 15637880999) (lf 15637880999)) (node (lf 35738356260913) (lf 9298113886230101524552) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852597349) (lf 828750301493657608) (lf 7852597349) (lf 7852597349))) (node (node (lf 81604190059559036492267526) (lf 3514795) (lf 96762392444976) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 9298023787849274884120) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 950367282910494732) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 765699906978791436) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295441557) (lf 1116982327987077144) (lf 14295441557) (lf 14295441557)) (node (lf 12416606373) (lf 1135001672419229740) (lf 12416606373) (lf 12416606373)) (node (lf 53331750363153) (lf 1004407181514620964) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576213) (lf 87970460336142) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 105014031999119) (lf 1116994973108994106) (lf 105014031999119) (lf 105014031999119)) (node (lf 16711622809) (lf 8265006136212335362102) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 950367285460631602) (lf 16711885001) (lf 16711885001)) (node (lf 991329) (lf 1062942981286101034) (lf 991329) (lf 991329)))))) (node (node (node (node (node (lf 90117) (lf 8389402689) (lf 96767761154096) (lf 90117)) (node (lf 8191210140077751713934) (lf 918841539252813888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064487963) (lf 8265042165009354391606) (lf 33539064487963) (lf 33539064487963)) (node (lf 761931) (lf 1098994319501459506) (lf 761931) (lf 761931))) (node (node (lf 9740205143287027277828) (lf 3162419) (lf 792724799251415078) (lf 9740205143287027277828)) (node (lf 12416491657) (lf 9297978747454954586128) (lf 12416491657) (lf 12416491657)) (node (lf 4362575929) (lf 9150512914241415659596) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 6493992579054663139336) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365063) (lf 3342691) (lf 7231979457584931782704) (lf 87420906365063)) (node (lf 1062944631225090188) (lf 7600977376260437671960) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874296258696) (lf 1044957718492545036) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15772246187) (lf 6493992581253686394892) (lf 15772246187) (lf 15772246187))) (node (node (lf 1745045) (lf 819744752982736926) (lf 1745045) (lf 1745045)) (node (lf 16443138197) (lf 7084387488397454164012) (lf 16443138197) (lf 16443138197)) (node (lf 696403) (lf 1071979317867429924) (lf 696403) (lf 696403)) (node (lf 16980582645) (lf 8707601871202370748430) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597575) (lf 3227913) (lf 1062953976402378814) (lf 1597575)) (node (lf 106113677861009) (lf 1135017068199903304) (lf 106113677861009) (lf 106113677861009)) (node (lf 1126004372998078634) (lf 9298023806540972556346) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056347) (lf 129757338239036) (lf 2056347) (lf 2056347))) (node (node (lf 1006739467) (lf 3195197) (lf 7231916403891613597738) (lf 1006739467)) (node (lf 58827831894059) (lf 9150503874056812068880) (lf 58827831894059) (lf 58827831894059)) (node (lf 1630403) (lf 1004379691844468744) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 8781415865796572561416) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898505) (lf 3195253) (lf 101160438956088) (lf 44531361898505)) (node (lf 61027123585067) (lf 9150359766565317345310) (lf 61027123585067) (lf 61027123585067)) (node (lf 51132727140365) (lf 122605076447246) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676909) (lf 765688906493804556) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330428896601853558792) (lf 1134996726899245086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 8265060173910305767468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109332) (lf 1062972118746890278) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2039929) (lf 7010555459613533536270) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 6789194542823244169252) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 1117009268907638868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592315) (lf 7822320312737077985344) (lf 4362592315) (lf 4362592315)) (node (lf 123709958062240) (lf 1098994320709419076) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 9887652990688889487364) (lf 3375437) (lf 1044928579018129450) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 7084324427007554584600) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 74772361379848) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 1071931485487333384) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 97316511015049) (lf 3539327) (lf 127550328799292) (lf 97316511015049)) (node (lf 11215908654132681342992) (lf 8264979101420431556638) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1062962225558880396) (lf 1044957719029415956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040960177) (lf 8781442889593360089100) (lf 16040960177) (lf 16040960177))) (node (node (lf 1269907) (lf 1116999921515298860) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 1116994970222805038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 1062965521945559082) (lf 2023635) (lf 2023635)) (node (lf 1007675) (lf 8781505941087655018510) (lf 1007675) (lf 1007675)))) (node (node (node (lf 9597689991) (lf 3260709) (lf 1062939679261163556) (lf 9597689991)) (node (lf 15503515783) (lf 9297870661063897497616) (lf 15503515783) (lf 15503515783)) (node (lf 106115691405495) (lf 9150593972437638709312) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990887) (lf 630578718649188360) (lf 1990887) (lf 1990887))) (node (node (lf 13758734477) (lf 3408215) (lf 6789203556619568693296) (lf 13758734477)) (node (lf 59926403915789) (lf 7600896311467144855576) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 1004393985764278284) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908937) (lf 6124958620587021942796) (lf 1908937) (lf 1908937))) (node (node (lf 46730922074131) (lf 1116982327450206224) (lf 46730922074131) (lf 46730922074131)) (node (lf 11289920815357227327522) (lf 9150539910550412492830) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1071978770998018190) (lf 129756533358700) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 8707718963693170966540) (lf 2007157) (lf 2007157))) (node (node (lf 10738630796) (lf 918841538581725238) (lf 10738630796) (lf 10738630796)) (node (lf 16711622839) (lf 1008919572671741998) (lf 16711622839) (lf 16711622839)) (node (lf 6510288921) (lf 122607358312496) (lf 6510288921) (lf 6510288921)) (node (lf 16980590836) (lf 1062939682751217700) (lf 16980590836) (lf 16980590836))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 1098975076840013872) (lf 548871)) (node (lf 15100813471) (lf 954870336271843392) (lf 15100813471) (lf 15100813471)) (node (lf 34638576115755) (lf 9298077847537477845046) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 950367285863284792) (lf 1007691) (lf 1007691))) (node (node (lf 13490004103) (lf 3326259) (lf 855775192826740774) (lf 13490004103)) (node (lf 15637881009) (lf 9297996761853464100880) (lf 15637881009) (lf 15637881009)) (node (lf 106115691389089) (lf 9150593979034708475980) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906709733) (lf 6272640657369000624136) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124955783) (lf 3260777) (lf 9002866888664269963312) (lf 113810124955783)) (node (lf 26941189349391) (lf 9298077831044803428376) (lf 26941189349391) (lf 26941189349391)) (node (lf 7181279307) (lf 1098994316951322636) (lf 7181279307) (lf 7181279307)) (node (lf 13429788191944845590604) (lf 738667310071709708) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3691241495) (lf 878307491057238046) (lf 3691241495) (lf 3691241495)) (node (lf 16443023509) (lf 9297996777246626889772) (lf 16443023509) (lf 16443023509)) (node (lf 1728659) (lf 1004399485067329574) (lf 1728659) (lf 1728659)) (node (lf 16980549861) (lf 8707610878401625505806) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597587) (lf 3195149) (lf 6272640672762163413028) (lf 1597587)) (node (lf 319523) (lf 954875284275494988) (lf 319523) (lf 319523)) (node (lf 9224227823600260169882) (lf 7600977394952135344186) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402717) (lf 1004410481794383934) (lf 8389402717) (lf 8389402717))) (node (node (lf 9597722763) (lf 3350935) (lf 8781442906086034505770) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 9298086833846011674640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681079912863791333380) (lf 1004392885984198664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 8781442887394336833544) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398541) (lf 3252619) (lf 1098979471933276216) (lf 44533509398541)) (node (lf 61026049777679) (lf 864777994169073694) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 1044957718626762766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 8560054939110678544396) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10330573028832560971784) (lf 878304193461829676) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015777091751) (lf 8265096202707324796972) (lf 105015777091751) (lf 105015777091751)) (node (lf 729111) (lf 950357389318963242) (lf 729111) (lf 729111)) (node (lf 66528306077753) (lf 8707655914397899292686) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 8560081973902582349860) (lf 13221568645)) (node (lf 1351813) (lf 1117015865977405536) (lf 1351813) (lf 1351813)) (node (lf 4362592303) (lf 7600977398250670227520) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 1062977069569114216) (lf 942181) (lf 942181))) (node (node (lf 9887797121270329483268) (lf 3408207) (lf 7231979454286396899370) (lf 9887797121270329483268)) (node (lf 59926403964965) (lf 9297933715856727310360) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217785703672605851654) (lf 1044957718224109576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 8560145008904202862600) (lf 15638257865) (lf 15638257865))) (node (node (lf 97317584773261) (lf 878288798419763216) (lf 1071984262045827132) (lf 97317584773261)) (node (lf 11879686289) (lf 7822284265248361283614) (lf 11879686289) (lf 11879686289)) (node (lf 61028331806735) (lf 122606553661476) (lf 61028331806735) (lf 61028331806735)) (node (lf 130857723297968) (lf 828739301277106188) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10671579275) (lf 109964249595950) (lf 10671579275) (lf 10671579275)) (node (lf 66524279136281) (lf 927847081589604398) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826967) (lf 1098994318964588586) (lf 1826967) (lf 1826967)) (node (lf 16846315707) (lf 765699907515662356) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134610055) (lf 3211559) (lf 882795692287361060) (lf 10134610055)) (node (lf 12416508069) (lf 9150359758868735950864) (lf 12416508069) (lf 12416508069)) (node (lf 105565935583414) (lf 8265060189303468556360) (lf 105565935583414) (lf 105565935583414)) (node (lf 1925315) (lf 6493893499862860808200) (lf 1925315) (lf 1925315))) (node (node (lf 25839664226311) (lf 3359067) (lf 7010591507102250238000) (lf 25839664226311)) (node (lf 130304007577771) (lf 9297996766251510611992) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874249) (lf 1004399483322499084) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742795) (lf 639588118269378572) (lf 7315742795) (lf 7315742795))) (node (node (lf 1243039678052057092) (lf 734173610880778264) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12282388627) (lf 9298275992726942973982) (lf 12282388627) (lf 12282388627)) (node (lf 44535523155985) (lf 950352990869733412) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329300565) (lf 8707908114877520871436) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1288063580369010702) (lf 864793393975787578) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 16711688377) (lf 1135023662652096558) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 1062972119417978928) (lf 15101272277) (lf 15101272277)) (node (lf 1007727) (lf 792727003643379754) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 101165807829048) (lf 1106053)) (node (lf 123705863954577) (lf 1116999922857476160) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911276715) (lf 9298167919530025418806) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827019) (lf 1071972722139840568) (lf 1827019) (lf 1827019))) (node (node (lf 110511187370117) (lf 3178809) (lf 1062940778772791334) (lf 110511187370117)) (node (lf 1044936280432230564) (lf 7822284257551779889168) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 106115624272048) (lf 9298113889528636407886) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443613413) (lf 747672310303211528) (lf 16443613413) (lf 16443613413))) (node (node (lf 927828394321764490) (lf 3244397) (lf 8781713125362212110384) (lf 927828394321764490)) (node (lf 61026184060967) (lf 8265096191712208519192) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 1004393985898496014) (lf 13758980235) (lf 13758980235)) (node (lf 13429788191944442740780) (lf 9002749775282748817420) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 12282175639) (lf 918841536971112478) (lf 12282175639) (lf 12282175639)) (node (lf 1098979476094877844) (lf 7822284272944942678060) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 102762974726248130400632900) (lf 122606687060006) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991351) (lf 7010528438015769264142) (lf 991351) (lf 991351)))) (node (node (node (lf 1409359877) (lf 3162383) (lf 6789167521225479897124) (lf 1409359877)) (node (lf 1368227) (lf 1135019269370642508) (lf 1368227) (lf 1368227)) (node (lf 68723839311917) (lf 9298086856935755857978) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843423) (lf 1071979319612260414) (lf 1843423) (lf 1843423))) (node (node (lf 10403045515) (lf 3260741) (lf 828755793951522858) (lf 10403045515)) (node (lf 837764100167843978) (lf 9150593946049359642640) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125907840344261) (lf 1004396184519131144) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 7231952413996934955016) (lf 16577847527) (lf 16577847527))) (node (node (lf 82209907429028706310520840) (lf 3219847) (lf 104458973855804) (lf 82209907429028706310520840)) (node (lf 1450033) (lf 1116979577059917854) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 1098994317085540366) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 6567833600744187363340) (lf 1957999) (lf 1957999))) (node (node (lf 7969822190145161576596) (lf 878307491996762156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 100617327796375) (lf 9298167914032467279916) (lf 100617327796375) (lf 100617327796375)) (node (lf 974871) (lf 950363986388828202) (lf 974871) (lf 974871)) (node (lf 1121531563521933496) (lf 882783596854083598) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 7010591500505180471332) (lf 11074183301)) (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 4228341815) (lf 9298077853035035983936) (lf 4228341815) (lf 4228341815)) (node (lf 942147) (lf 1099005867393450088) (lf 942147) (lf 942147))) (node (node (lf 13758472331) (lf 3211601) (lf 882798990822244394) (lf 13758472331)) (node (lf 33538393350181) (lf 1008889885857529880) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503843527) (lf 1098994316682887176) (lf 15503843527) (lf 15503843527)) (node (lf 15638257865) (lf 8781532959386884407304) (lf 15638257865) (lf 15638257865))) (node (node (lf 792721505079378056) (lf 864780748316999696) (lf 882809985938522174) (lf 792721505079378056)) (node (lf 11879686289) (lf 9150485867354883948574) (lf 11879686289) (lf 11879686289)) (node (lf 12322920481182758551566) (lf 116010289201200) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15839592624) (lf 9002839847275296391180) (lf 15839592624) (lf 15839592624))) (node (node (lf 10805797013) (lf 123158389325870) (lf 10805797013) (lf 10805797013)) (node (lf 1405189058732695576) (lf 1135012667535654958) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9076798002143725928598) (lf 950360688256548912) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615677) (lf 6494019607249497178132) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 1122313) (lf 3326247) (lf 9003056033251550101540) (lf 1122313)) (node (lf 11879637129) (lf 900799095143514128) (lf 11879637129) (lf 11879637129)) (node (lf 105015844192414) (lf 9150512912042392404040) (lf 105015844192414) (lf 105015844192414)) (node (lf 8929278100447367282850) (lf 8781289765007005958152) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43432789794827) (lf 3408225) (lf 9002839867066505691184) (lf 43432789794827)) (node (lf 97318390243469) (lf 7822284261949826400280) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485861384) (lf 122604942229516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 6493920523659648335884) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408787) (lf 878307490654584856) (lf 14295408787) (lf 14295408787)) (node (lf 16308920467) (lf 918828887084220460) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 1004400584444756004) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104933028083) (lf 6493920524759159963662) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88521357582479) (lf 927848738104918074) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526425) (lf 7084387493895012302902) (lf 12953526425) (lf 12953526425)) (node (lf 15101272265) (lf 1099000916437008432) (lf 15101272265) (lf 15101272265)) (node (lf 1024121) (lf 882798996190953514) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 127554087092284) (lf 1597573)) (node (lf 15100813465) (lf 927851487487967304) (lf 15100813465) (lf 15100813465)) (node (lf 138001528610987) (lf 7600923351756606799930) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 122608700391484) (lf 2056403) (lf 2056403))) (node (node (lf 13490069641) (lf 3309881) (lf 6567833617236861780010) (lf 13490069641)) (node (lf 1044936280432214152) (lf 8265042144118633463824) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 106115221553312) (lf 9150593983432754987092) (lf 106115221553312) (lf 106115221553312)) (node (lf 16443547813) (lf 7231889363602151653384) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3285391) (lf 1062947375842558002) (lf 9346855575561)) (node (lf 34637770743847) (lf 9298167903037351002136) (lf 34637770743847) (lf 34637770743847)) (node (lf 1679437) (lf 1004399483456716814) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 8781397853597086302220) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282224791) (lf 954870333990141982) (lf 12282224791) (lf 12282224791)) (node (lf 31339772796967) (lf 8265042159511796252716) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307415701) (lf 122606687223846) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 9002776797980024717326) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483134469) (lf 3457297) (lf 8560054952304818077732) (lf 2483134469)) (node (lf 1315075282931302404) (lf 1135020366734786638) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1423205656064114732) (lf 9298167921729048674362) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6510321745) (lf 122608700489796) (lf 6510321745) (lf 6510321745))) (node (node (lf 13624500363) (lf 3375433) (lf 9002839863767970807850) (lf 13624500363)) (node (lf 1053944578863022218) (lf 7084261376612771282968) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7822338331541218279556) (lf 1004403881100640264) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 882780298319200264) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 3408255) (lf 107757508788284) (lf 79724190736521)) (node (lf 35737416605713) (lf 7379517371482252951582) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 116008409333780) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943823) (lf 7231916387398939181068) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269787) (lf 1008913530458210348) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1008906378532012078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 116009885892650) (lf 1777863) (lf 1777863)) (node (lf 1121530463204868280) (lf 1071934784022216718) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 855774093315112996) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 9297843639466133225488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 34638307647519) (lf 9298086860234290741312) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990885) (lf 1099009165123027054) (lf 1990885) (lf 1990885))) (node (node (lf 13758505101) (lf 3391829) (lf 8707908131370195288106) (lf 13758505101)) (node (lf 59927477755949) (lf 8264961083723387158552) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646665) (lf 122606285062156) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 1098953083654373384) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013707411) (lf 954852740864573456) (lf 8707908142365311565886) (lf 12013707411)) (node (lf 12953460881) (lf 9150503881753393463326) (lf 12953460881) (lf 12953460881)) (node (lf 131405532684431) (lf 14966587452) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 1044912086343712780) (lf 16443662515) (lf 16443662515))) (node (node (lf 87971266199692) (lf 878304194132918326) (lf 87971266199692) (lf 87971266199692)) (node (lf 16711622839) (lf 927853678659469358) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 122607358148656) (lf 8120901717) (lf 8120901717)) (node (lf 8389369917) (lf 1062930883168141332) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 9739988966106397196292) (lf 3457327) (lf 765703200144965670) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 1116971880478523408) (lf 15637733513) (lf 15637733513)) (node (lf 4362592317) (lf 9150593976835685220424) (lf 4362592317) (lf 4362592317)) (node (lf 7047258181) (lf 87970057519112) (lf 7047258181) (lf 7047258181))) (node (node (lf 81605370723237347941498886) (lf 3539297) (lf 1044931877553012784) (lf 81605370723237347941498886)) (node (lf 792728653582860428) (lf 7822320290746845429784) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1044953874296258756) (lf 1004410478438940684) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16846282987) (lf 792721504743063564) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876933) (lf 1116999920173121560) (lf 10268876933) (lf 10268876933)) (node (lf 12416606357) (lf 7084369473998944649260) (lf 12416606357) (lf 12416606357)) (node (lf 12396644407632502292552) (lf 122606553006116) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980549875) (lf 1062937482520002574) (lf 16980549875) (lf 16980549875))) (node (node (lf 8191075032088930599054) (lf 1116999922454822970) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1531963) (lf 9150449851752004452406) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1004410480989077554) (lf 14564270233) (lf 14564270233)) (node (lf 991297) (lf 1071950180540858410) (lf 991297) (lf 991297)))))) (node (node (node (node (node (lf 155653) (lf 8120967233) (lf 855780696961564720) (lf 155653)) (node (lf 10805829785) (lf 927847081589604387) (lf 10805829785) (lf 10805829785)) (node (lf 67624059232307) (lf 9150485880549023481910) (lf 67624059232307) (lf 67624059232307)) (node (lf 761883) (lf 116010825252920) (lf 761883) (lf 761883))) (node (node (lf 84122371432583) (lf 3195187) (lf 8707655927592038826022) (lf 84122371432583)) (node (lf 15637880997) (lf 7084387473004291375120) (lf 15637880997) (lf 15637880997)) (node (lf 4362575921) (lf 8265096220299510841420) (lf 4362575921) (lf 4362575921)) (node (lf 7852564549) (lf 738665109706276872) (lf 7852564549) (lf 7852564549))) (node (node (lf 113809185431687) (lf 3178857) (lf 855780691592855600) (lf 113809185431687)) (node (lf 1062946280693858444) (lf 7822338305145354944536) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1044953874296242312) (lf 1062965519932293132) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9224444023324234301610) (lf 6789140486433576091660) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080579607) (lf 878301993499017246) (lf 2080579607) (lf 2080579607)) (node (lf 12416491669) (lf 7822257251347178405932) (lf 12416491669) (lf 12416491669)) (node (lf 1745107) (lf 1099000915631702052) (lf 1745107) (lf 1745107)) (node (lf 16712114405) (lf 6272640660667535507470) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1071961175657136190) (lf 1204363)) (node (lf 123708011454609) (lf 1135017070347386952) (lf 123708011454609) (lf 123708011454609)) (node (lf 1126004372998078618) (lf 8265042167208377647162) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126021966727823514) (lf 130856849883196) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 2885787659) (lf 3244349) (lf 792726998274670634) (lf 2885787659)) (node (lf 58827026554891) (lf 9298077826646756917264) (lf 58827026554891) (lf 58827026554891)) (node (lf 1663171) (lf 1004380791356112904) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 792708305234821128) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398543) (lf 3277173) (lf 1044936275599523896) (lf 44533509398543)) (node (lf 61026049810447) (lf 9297933719155262193694) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 1004407180038225934) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484301) (lf 7010528436916257636364) (lf 16980484301) (lf 16980484301))) (node (node (lf 10330573011789929414664) (lf 1135014319085289502) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730989123407757334) (lf 9150503889449974857772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098995421161226388) (lf 1071979318001647654) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147497) (lf 7231916388498450808846) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 9463472261) (lf 3293461) (lf 792723698397610020) (lf 9463472261)) (node (lf 1417381) (lf 1135023665269669972) (lf 1417381) (lf 1417381)) (node (lf 35738356211743) (lf 8265042170506912530496) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101313184) (lf 1099000917779185732) (lf 15101313184) (lf 15101313184))) (node (node (lf 9887797105876965343236) (lf 3391821) (lf 1062942977796046890) (lf 9887797105876965343236)) (node (lf 59926672416811) (lf 7822194189957278826520) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302198343) (lf 116007604191240) (lf 5302198343) (lf 5302198343)) (node (lf 1621361843598311496) (lf 1098953083654209544) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 97317584773263) (lf 3211649) (lf 129749620490300) (lf 97317584773263)) (node (lf 1369129474381430800) (lf 7379562407478526738462) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 129756131000460) (lf 1062965520469164052) (lf 129756131000460) (lf 129756131000460)) (node (lf 16040927409) (lf 9002803818478277361676) (lf 16040927409) (lf 16040927409))) (node (node (lf 1269899) (lf 107214866432046) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 1135009369000722478) (lf 1515577) (lf 1515577)) (node (lf 1728663) (lf 1062972119015325738) (lf 1728663) (lf 1728663)) (node (lf 16980599027) (lf 882783597659455502) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 1071946878650122276) (lf 10134560903)) (node (lf 127005875298439) (lf 774698303832293392) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691405471) (lf 9298167925027583557696) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892547) (lf 7231754255613330292744) (lf 1892547) (lf 1892547))) (node (node (lf 7527046280383705464964) (lf 3424599) (lf 801737494722134064) (lf 7527046280383705464964)) (node (lf 59927477723149) (lf 7822257240352062128152) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729796874309) (lf 950352989259120652) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 6272532573176966791180) (lf 16712016073) (lf 16712016073))) (node (node (lf 46730922074117) (lf 1116999919636250640) (lf 46730922074117) (lf 46730922074117)) (node (lf 11289920813158002606098) (lf 9298113863140357341214) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092016033906830) (lf 129757338665068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306159701) (lf 882782498147827724) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1302559) (lf 927848737836482614) (lf 1302559) (lf 1302559)) (node (lf 136901614297241) (lf 1117005965339246638) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901705) (lf 1044951123838697520) (lf 8120901705) (lf 8120901705)) (node (lf 16980590828) (lf 765703206855852070) (lf 16980590828) (lf 16980590828))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 97867272781874) (lf 155659)) (node (lf 106113677910169) (lf 1008911880586788928) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550665754) (lf 9298086854736732602422) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 614427) (lf 122607895183416) (lf 614427) (lf 614427))) (node (node (lf 84122371432581) (lf 3359031) (lf 882796790993616934) (lf 84122371432581)) (node (lf 15637815433) (lf 7379562399781945344016) (lf 15637815433) (lf 15637815433)) (node (lf 106115691323553) (lf 9298167931624653324364) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443580645) (lf 6494001586253917896712) (lf 16443580645) (lf 16443580645))) (node (node (lf 711647915559436422) (lf 3309929) (lf 882802289357127728) (lf 711647915559436422)) (node (lf 61026184060971) (lf 8265069170114444247064) (lf 61026184060971) (lf 61026184060971)) (node (lf 5167996939) (lf 1099000914021089292) (lf 5167996939) (lf 5167996939)) (node (lf 13429788191944845590572) (lf 8560027917512914272268) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893331) (lf 900809546275553310) (lf 10268893331) (lf 10268893331)) (node (lf 101167016476820) (lf 7379562415175108132908) (lf 101167016476820) (lf 101167016476820)) (node (lf 1744981) (lf 1004400584578973734) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 6494019603950962294798) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 747687702123823140) (lf 7158066364012550996100)) (node (lf 352291) (lf 1008918479804039244) (lf 352291) (lf 352291)) (node (lf 35738222026797) (lf 9150503897146556252218) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241820749) (lf 122608297836606) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403029131) (lf 3547567) (lf 9002803834970951778346) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 8265096187314162008080) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681115941660810297348) (lf 950350789967396872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 801715505831755784) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398537) (lf 3424633) (lf 8707718987882426777656) (lf 44533509398537)) (node (lf 61027123585039) (lf 900806791724908574) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827885064449117683724) (lf 1062965520066510862) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 8707628891700623392780) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101715631349897) (lf 864785690750451747) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015642841255) (lf 9150539918246993887276) (lf 105015642841255) (lf 105015642841255)) (node (lf 680007) (lf 950360687853895722) (lf 680007) (lf 680007)) (node (lf 8121032761) (lf 9002803819577788989454) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 10000375941) (lf 3473689) (lf 8707655926492527198244) (lf 10000375941)) (node (lf 1876133) (lf 1135030262339436640) (lf 1876133) (lf 1876133)) (node (lf 4362592287) (lf 7822338327135587500096) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 1062977070374420584) (lf 876647) (lf 876647))) (node (node (lf 9731940491) (lf 3440975) (lf 855777393057972266) (lf 9731940491)) (node (lf 33538124898317) (lf 864774695634190360) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893181639) (lf 1062965519663857672) (lf 13893181639) (lf 13893181639)) (node (lf 1908967) (lf 8781505937789120135176) (lf 1908967) (lf 1908967))) (node (node (lf 97317584773257) (lf 107212047761424) (lf 1099005860212703292) (lf 97317584773257)) (node (lf 1450157) (lf 8265006123018195828766) (lf 1450157) (lf 1450157)) (node (lf 61028197556295) (lf 122606687879206) (lf 61028197556295) (lf 61028197556295)) (node (lf 130857723297968) (lf 828739302619283468) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 12550660251) (lf 112163272884270) (lf 12550660251) (lf 12550660251)) (node (lf 66524816023577) (lf 954868679756480558) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023623) (lf 1099000916034355242) (lf 2023623) (lf 2023623)) (node (lf 16846250171) (lf 87970862825492) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 1044925280483409956) (lf 11208351879)) (node (lf 11208532105) (lf 9297933711458680799248) (lf 11208532105) (lf 11208532105)) (node (lf 864796144299327646) (lf 9150503904843137646664) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925283) (lf 6789041405042750504968) (lf 1925283) (lf 1925283))) (node (node (lf 25840603766799) (lf 3391835) (lf 7231952435987167510576) (lf 25840603766799)) (node (lf 95119232770189) (lf 7379562404179991855128) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877828) (lf 950357387305697292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742763) (lf 8707502790911056789516) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876947) (lf 878288798956634136) (lf 10268876947) (lf 10268876947)) (node (lf 16308953267) (lf 819749693805674540) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412361) (lf 1004396186398179364) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724936103172250681444) (lf 9003056020057410568204) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1288063580368977934) (lf 878307492936286266) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1515673) (lf 1117015860944044078) (lf 1515673) (lf 1515673)) (node (lf 14564368585) (lf 1071972721602969648) (lf 14564368585) (lf 14564368585)) (node (lf 974959) (lf 801734202898137130) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1062950677867495480) (lf 1138821)) (node (lf 123708011454623) (lf 1135012670153392192) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911276699) (lf 9298276005921082507318) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056415) (lf 1071979319209607224) (lf 2056415) (lf 2056415))) (node (node (lf 13490004101) (lf 3211577) (lf 1071947978161750054) (lf 13490004101)) (node (lf 1044931881714614408) (lf 8265006115321614434320) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 106115624272032) (lf 9150593980134220103758) (lf 106115624272032) (lf 106115624272032)) (node (lf 15906676933) (lf 6494019600652427411464) (lf 15906676933) (lf 15906676933))) (node (node (lf 927828394321764486) (lf 3260781) (lf 9003074054247129382960) (lf 927828394321764486)) (node (lf 34637904994319) (lf 9150539907251877609496) (lf 34637904994319) (lf 34637904994319)) (node (lf 15772278987) (lf 950352989393338382) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 6272640659568023879692) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671546515) (lf 927828389891956766) (lf 10671546515) (lf 10671546515)) (node (lf 134152365310100) (lf 8265006130714777223212) (lf 134152365310100) (lf 134152365310100)) (node (lf 102762089264516544363790356) (lf 1004407181648838694) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147447) (lf 7231889366900686536718) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 765702100633337892) (lf 2483101701)) (node (lf 1400995) (lf 954876383787122766) (lf 1400995) (lf 1400995)) (node (lf 1423172670715281452) (lf 9150539925943575281722) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1827023) (lf 1098982770468347966) (lf 1827023) (lf 1827023))) (node (node (lf 11476787339) (lf 3293509) (lf 7010591503803715354666) (lf 11476787339)) (node (lf 1053944578930204834) (lf 9298167898639304491024) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117111478853765) (lf 1004399483054063624) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 828737103596027912) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750796) (lf 3416479) (lf 1044939574134423612) (lf 10035389090457605750796)) (node (lf 35737416622125) (lf 1134993975837835294) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871749) (lf 950352989795991572) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 6789194529629104635916) (lf 7449960495) (lf 7449960495))) (node (node (lf 7969822186296669536392) (lf 918828887084204067) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642742935) (lf 9298276000423524368428) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419557378146326) (lf 1004407181917274154) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1121531563521802424) (lf 78070694772750) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 8560118002699601379364) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 7084234350616960499728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 34638576082975) (lf 7822347334334842257472) (lf 34638576082975) (lf 34638576082975)) (node (lf 106994141370981130044981282) (lf 1071986467847127148) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731940485) (lf 3244369) (lf 8560172049193664806954) (lf 9731940485)) (node (lf 26941055082509) (lf 1116976278525034520) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893165191) (lf 1099000913752653832) (lf 13893165191) (lf 13893165191)) (node (lf 16712016101) (lf 1044909887320621064) (lf 16712016101) (lf 16712016101))) (node (node (lf 792721505079361672) (lf 878307490117713936) (lf 8560172060188781084734) (lf 792721505079361672)) (node (lf 12953460881) (lf 9298059819944828796958) (lf 12953460881) (lf 12953460881)) (node (lf 12322920481182758518798) (lf 122607358967856) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1990771) (lf 855760899175579660) (lf 1990771) (lf 1990771))) (node (node (lf 10805797005) (lf 136352529055790) (lf 10805797005) (lf 10805797005)) (node (lf 12953526455) (lf 927851479636181038) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 1004403883784994864) (lf 1777753) (lf 1777753)) (node (lf 8389566573) (lf 765693304540315668) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 40133852209159) (lf 3162411) (lf 8781713118765142343716) (lf 40133852209159)) (node (lf 15637815463) (lf 918813493921431568) (lf 15637815463) (lf 15637815463)) (node (lf 1581121) (lf 9298086864632337252424) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 666607517010395144) (lf 1876069) (lf 1876069))) (node (node (lf 43432789794823) (lf 3440993) (lf 855780690384879664) (lf 43432789794823)) (node (lf 130304007577765) (lf 8265006119719660945432) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 950363984375562252) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 666609714691473420) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876933) (lf 927848735823216664) (lf 10268876933) (lf 10268876933)) (node (lf 133603213631667) (lf 1008900880973807660) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535388905489) (lf 116009483075620) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641320661) (lf 765699907113009166) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 105014166282391) (lf 954870335869190202) (lf 105014166282391) (lf 105014166282391)) (node (lf 16711688377) (lf 9297996782744185028662) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 116010422599730) (lf 16711950553) (lf 16711950553)) (node (lf 1024097) (lf 93469226434602) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 129753110380604) (lf 1138823)) (node (lf 12953329809) (lf 1008916280780783688) (lf 12953329809) (lf 12953329809)) (node (lf 102816351084699) (lf 7822284280641524072506) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728667) (lf 14965932092) (lf 1728667) (lf 1728667))) (node (node (lf 13490135177) (lf 3326265) (lf 6789194546121779052586) (lf 13490135177)) (node (lf 1400875) (lf 9150485859658302554128) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 9298167936022699835476) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 765686708812726280) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3342703) (lf 8707718984583891894322) (lf 26939175854093)) (node (lf 25841409253391) (lf 9298275989428408090648) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921869) (lf 1004400582968360974) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639725) (lf 6494019602851450667020) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12282159239) (lf 1008895937332641822) (lf 12282159239) (lf 12282159239)) (node (lf 34638441930791) (lf 9150485875051465343020) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470204565) (lf 1044951123167608870) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 6567833601843698991118) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630618117) (lf 3522833) (lf 8707628904894762926116) (lf 4630618117)) (node (lf 1315106069726666786) (lf 1135020368882270286) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1423205656265465900) (lf 9298276008120105762874) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1585320401323098192) (lf 1044951125180874820) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1155085) (lf 3408201) (lf 855777391849996330) (lf 1155085)) (node (lf 1417261) (lf 7600770210677578252312) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 116007604027400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 74772159889416) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 88520417992845) (lf 3441023) (lf 1044942872669356092) (lf 88520417992845)) (node (lf 11215908654132681342992) (lf 7600878300367170224158) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 129756131049668) (lf 1004407180440879124) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040911055) (lf 792710505600253964) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080595979) (lf 1116987273641295907) (lf 2080595979) (lf 2080595979)) (node (lf 9076653869361651925142) (lf 864793387331960878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 122606955659306) (lf 2023641) (lf 2023641)) (node (lf 2056315) (lf 7231979438893234110478) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 882795691481989156) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 7084261372214724771856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 8265096213702441074752) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 5239505895649074839560) (lf 1876163) (lf 1876163))) (node (node (lf 112711552868493) (lf 3473749) (lf 9003056036550084984874) (lf 112711552868493)) (node (lf 59926672416781) (lf 9297978751853001097240) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453701) (lf 950349690724188172) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241481) (lf 8707908112678497615880) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013756563) (lf 954870333050617872) (lf 1062957271447371844) (lf 12013756563)) (node (lf 1466419) (lf 8265069173412979130398) (lf 1466419) (lf 1466419)) (node (lf 1071978770998051014) (lf 122608298491966) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 1062926485121630220) (lf 16577880243) (lf 16577880243))) (node (node (lf 10738679956) (lf 864791194952532022) (lf 10738679956) (lf 10738679956)) (node (lf 12953526455) (lf 954875276826345518) (lf 12953526455) (lf 12953526455)) (node (lf 5973385241) (lf 1004407182319927344) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366077) (lf 765702107344224292) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9740205138888510980100) (lf 3178801) (lf 8707628905994274553894) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 1134986279256440848) (lf 12416589989) (lf 12416589989)) (node (lf 35738356228145) (lf 9298167929425630068808) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 87970057682952) (lf 7047258149) (lf 7047258149))) (node (node (lf 81605370723245044522893318) (lf 3162467) (lf 1062946276330930224) (lf 81605370723245044522893318)) (node (lf 1062946280693907620) (lf 8265042148516679974936) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 972888033719779464) (lf 116007872626700) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 87970325954572) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295441557) (lf 1134996726496591896) (lf 14295441557) (lf 14295441557)) (node (lf 16443187379) (lf 7527091331768779194412) (lf 16443187379) (lf 16443187379)) (node (lf 12396644407632502259728) (lf 1044957720103157796) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16443662549) (lf 1071944681774759950) (lf 16443662549) (lf 16443662549))) (node (node (lf 8191210140627843104918) (lf 1135009371618508858) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638710399027) (lf 9298023804341949300790) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711884953) (lf 1044951123972915250) (lf 16711884953) (lf 16711884953)) (node (lf 794689) (lf 1098971778305130538) (lf 794689) (lf 794689)))))) (node (node (node (node (node (lf 90119) (lf 1729450434685042752) (lf 882802294725836848) (lf 90119)) (node (lf 10805829777) (lf 927847081589628992) (lf 10805829777) (lf 10805829777)) (node (lf 33539064422427) (lf 9298059833138968330294) (lf 33539064422427) (lf 33539064422427)) (node (lf 680011) (lf 122607895019576) (lf 680011) (lf 680011))) (node (node (lf 9731907719) (lf 3227955) (lf 8781442903887011250214) (lf 9731907719)) (node (lf 15637717129) (lf 8264979093723850162192) (lf 15637717129) (lf 15637717129)) (node (lf 4362543153) (lf 9150539935839179931724) (lf 4362543153) (lf 4362543153)) (node (lf 7852564517) (lf 738665111048454152) (lf 7852564517) (lf 7852564517))) (node (node (lf 113810124972175) (lf 3211625) (lf 8560145030894435418160) (lf 113810124972175)) (node (lf 26941189349415) (lf 8265060162915189489688) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 1062972117002059788) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 738667308729532428) (lf 1941613) (lf 1941613))) (node (node (lf 1677910023) (lf 878304192522305566) (lf 1677910023) (lf 1677910023)) (node (lf 16443187365) (lf 8264979109117012951084) (lf 16443187365) (lf 16443187365)) (node (lf 1728707) (lf 950352991003951142) (lf 1728707) (lf 1728707)) (node (lf 16712114389) (lf 6494001589552452780046) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1335435) (lf 3326217) (lf 107762877595716) (lf 1335435)) (node (lf 8265006124671624741008) (lf 927853686511222860) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1126004372998013082) (lf 9150485882748046737466) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321749) (lf 134154579509308) (lf 6510321749) (lf 6510321749))) (node (node (lf 5033271307) (lf 3277117) (lf 8560081977201117233194) (lf 5033271307)) (node (lf 90067113590792198824411146) (lf 8265069165716397735952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1613893) (lf 1004384089891045384) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 7010555456314998652936) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175837705) (lf 3309941) (lf 1062950674377441336) (lf 26939175837705)) (node (lf 34637770711055) (lf 819741997224280094) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 1004410478573158414) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484269) (lf 7231889365801174908940) (lf 16980484269) (lf 16980484269))) (node (node (lf 10330573028832560988180) (lf 94568939110444) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015777091763) (lf 8265069181109560524844) (lf 105015777091763) (lf 105015777091763)) (node (lf 729171) (lf 950356289807319082) (lf 729171) (lf 729171)) (node (lf 8121131113) (lf 792711605111881742) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 7010555471708161441828) (lf 10000343173)) (node (lf 11611185285) (lf 1135023667417153620) (lf 11611185285) (lf 11611185285)) (node (lf 4362592311) (lf 9150485886046581620800) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 129756532932688) (lf 843877) (lf 843877))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 1071950177185005610) (lf 81000834017446539126980612)) (node (lf 33538124898341) (lf 8264916047727113371672) (lf 33538124898341) (lf 33538124898341)) (node (lf 6912811079) (lf 122604673957896) (lf 6912811079) (lf 6912811079)) (node (lf 1621361843598295112) (lf 7231979435594699227144) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 88520417976457) (lf 878285499884830736) (lf 130849266335804) (lf 88520417976457)) (node (lf 1369129474381414416) (lf 7527136360068471586846) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1695823) (lf 1062972117538930708) (lf 1695823) (lf 1695823)) (node (lf 15906709681) (lf 801717703512834060) (lf 15906709681) (lf 15906709681))) (node (node (lf 1532059) (lf 105564055535662) (lf 1532059) (lf 1532059)) (node (lf 35737953558553) (lf 900825483422728238) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 1071972721200316458) (lf 1827015) (lf 1827015)) (node (lf 16980599019) (lf 1062927584633421838) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 1098968476816998436) (lf 11208302727)) (node (lf 1035927981061849222) (lf 7084324422609508073488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691372703) (lf 9298276011418640646208) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 630578719991365640) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3490135) (lf 8707664940288851722288) (lf 1171471)) (node (lf 97318390292645) (lf 8264979098121896673304) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 1004396184787566604) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 6493893502061884063756) (lf 1925227) (lf 1925227))) (node (node (lf 1243006692703223812) (lf 1134996725959720976) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11289920815357025861650) (lf 9150593953745941037086) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523156041) (lf 130856850292846) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329415253) (lf 1044912086343876620) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1288046537603203086) (lf 1008913531129298998) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1581241) (lf 1135020364117164078) (lf 1581241) (lf 1581241)) (node (lf 5973286937) (lf 1044957720908464176) (lf 5973286937) (lf 5973286937)) (node (lf 139105000128748) (lf 91270203015206) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 101165807665208) (lf 548875)) (node (lf 123705863954585) (lf 1008913531800387648) (lf 123705863954585) (lf 123705863954585)) (node (lf 94905178124558541550600218) (lf 9298113876334496874550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007643) (lf 1044951124375568440) (lf 1007643) (lf 1007643))) (node (node (lf 9731907717) (lf 3408183) (lf 91264834306086) (lf 9731907717)) (node (lf 15637880969) (lf 7527136352371890192400) (lf 15637880969) (lf 15637880969)) (node (lf 106115288670369) (lf 9298276018015710412876) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638241477) (lf 747672308961034248) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600770206283894702214) (lf 3342697) (lf 8707908134668730171440) (lf 7600770206283894702214)) (node (lf 34637904994343) (lf 9150512885654113337368) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893214411) (lf 122606285078542) (lf 13893214411) (lf 13893214411)) (node (lf 13429720636300764741676) (lf 8707601870102859120652) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671562903) (lf 900827138461597726) (lf 10671562903) (lf 10671562903)) (node (lf 134152768077988) (lf 7527136367765052981292) (lf 134152768077988) (lf 134152768077988)) (node (lf 64327672045589) (lf 1004403883113906214) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513108) (lf 6789167509130851991566) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1089541) (lf 3293453) (lf 6494019616045590200356) (lf 1089541)) (node (lf 417827) (lf 1117004868713644108) (lf 417827) (lf 417827)) (node (lf 68723839311931) (lf 9298077849736501100602) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369941) (lf 1044957721847988286) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476770955) (lf 3195205) (lf 801734196187250730) (lf 11476770955)) (node (lf 102815948431499) (lf 9150539902853831098384) (lf 102815948431499) (lf 102815948431499)) (node (lf 97926681115943859833552900) (lf 1004393985495842824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 828737102253850632) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035244958226898321416) (lf 3449251) (lf 882806687403638840) (lf 10035244958226898321416)) (node (lf 91276186993368266130636814) (lf 918821190502826014) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 1062972117136277518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 8781415867995595816972) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6789122479188201341064) (lf 864785697394393132) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015642841239) (lf 9298113870836938735660) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 116009885728810) (lf 974919) (lf 974919)) (node (lf 113643491687329514818043960) (lf 828740400788733966) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 11074117765) (lf 3522841) (lf 9002803831672416895012) (lf 11074117765)) (node (lf 11611185285) (lf 1135030264486920288) (lf 11611185285) (lf 11611185285)) (node (lf 34638576148527) (lf 8265060184905422045248) (lf 34638576148527) (lf 34638576148527)) (node (lf 942183) (lf 1071984269629177960) (lf 942183) (lf 942183))) (node (node (lf 95117487743115) (lf 3457359) (lf 8560145027595900534826) (lf 95117487743115)) (node (lf 59927477723179) (lf 918817891967942680) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503794375) (lf 1062972116733624328) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 882780299124572168) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 720655664502898824) (lf 878301992559493136) (lf 1071986461069115452) (lf 720655664502898824)) (node (lf 106114751766673) (lf 9150449838557864919070) (lf 106114751766673) (lf 106114751766673)) (node (lf 12322920481182758551622) (lf 116009886548010) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15973843120) (lf 8560117989505461846028) (lf 15973843120) (lf 15973843120))) (node (node (lf 12550627475) (lf 116561319460910) (lf 12550627475) (lf 12550627475)) (node (lf 1405158271937331224) (lf 1008911876090232878) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1630359) (lf 950357389721616432) (lf 1630359) (lf 1630359)) (node (lf 1135045111048913082) (lf 87970862989332) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 13355835527) (lf 3260711) (lf 1062939679261327396) (lf 13355835527)) (node (lf 15637733541) (lf 837748699420803088) (lf 15637733541) (lf 15637733541)) (node (lf 105565935583390) (lf 9298077857433082495048) (lf 105565935583390) (lf 105565935583390)) (node (lf 1990851) (lf 639585917903945736) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 3318163) (lf 8560118009296671146032) (lf 43432789811215)) (node (lf 130303739125925) (lf 7527136356769936703512) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135164195684672269221896) (lf 950360685840629772) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449960491) (lf 8781289767206029213708) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876947) (lf 837759151089598488) (lf 10268876947) (lf 10268876947)) (node (lf 12550824083) (lf 837764092583591980) (lf 12550824083) (lf 12550824083)) (node (lf 44535523123217) (lf 950356289404665892) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724936101522781798484) (lf 9003074034455920082956) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10551816850382935736334) (lf 900827140340645946) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2039993) (lf 1135030259721961518) (lf 2039993) (lf 2039993)) (node (lf 16711885013) (lf 1071979318672736304) (lf 16711885013) (lf 16711885013)) (node (lf 909375) (lf 828755800662409258) (lf 909375) (lf 909375))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 107762877497404) (lf 1204357)) (node (lf 10805780625) (lf 1135014321366990912) (lf 10805780625) (lf 10805780625)) (node (lf 138001528610995) (lf 7379562422871689527354) (lf 138001528610995) (lf 138001528610995)) (node (lf 1826971) (lf 122608297689148) (lf 1826971) (lf 1826971))) (node (node (lf 10268844169) (lf 3227961) (lf 855775194034716710) (lf 10268844169)) (node (lf 1044936279761125512) (lf 9150449830861283524624) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 106115624206496) (lf 9298167932724164952142) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906676901) (lf 765686707470549000) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394254614662) (lf 3309933) (lf 828760191998033970) (lf 927828394254614662)) (node (lf 61027123601455) (lf 9298113859841822457880) (lf 61027123601455) (lf 61027123601455)) (node (lf 13893197963) (lf 1004396184921784334) (lf 13893197963) (lf 13893197963)) (node (lf 15906726093) (lf 6494001588452941152268) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282159251) (lf 927848736225869854) (lf 12282159251) (lf 12282159251)) (node (lf 134152767963284) (lf 9150449846254446313516) (lf 134152767963284) (lf 134152767963284)) (node (lf 102762974726248130400632852) (lf 950367284655325222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974903) (lf 8560054940210190172174) (lf 974903) (lf 974903)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 7010528450110397169700) (lf 4630585349)) (node (lf 1466531) (lf 1008919579315667022) (lf 1466531) (lf 1466531)) (node (lf 11658900736126696767532) (lf 9298113878533520130106) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1826975) (lf 1099000917376532542) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 3342661) (lf 8560118005998136262698) (lf 13624270987)) (node (lf 1053936882281627786) (lf 9298275985030361579536) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125908377247941) (lf 950357387037261832) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 9002839845076273135624) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750792) (lf 3359103) (lf 1062953972912341052) (lf 10035389090457605750792)) (node (lf 26941189365777) (lf 6863008537417445982238) (lf 26941189365777) (lf 26941189365777)) (node (lf 112713566560397) (lf 1004396185324437524) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 792710504258076684) (lf 7449731119) (lf 7449731119))) (node (node (lf 7969822190145161576584) (lf 918828892922937388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135802505322663) (lf 837769590141796398) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 950367284923760682) (lf 1777875) (lf 1777875)) (node (lf 9187586568371679461560) (lf 1044913185855340558) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 8707691955289546227748) (lf 13221798021)) (node (lf 10847144912193109418018) (lf 8264825971336519286800) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228341807) (lf 8265069192104676802624) (lf 4228341807) (lf 4228341807)) (node (lf 1892581) (lf 1099008065611399276) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 3293521) (lf 1044928579018293290) (lf 95117487743109)) (node (lf 59926672416805) (lf 1134990677302951960) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503777927) (lf 1004380791624548364) (lf 15503777927) (lf 15503777927)) (node (lf 1908965) (lf 1062924286098538504) (lf 1908965) (lf 1908965))) (node (node (lf 1204243) (lf 918841536031588368) (lf 1044939574134571070) (lf 1204243)) (node (lf 1581233) (lf 7600977379558972555294) (lf 1581233) (lf 1581233)) (node (lf 12322920480632667160590) (lf 122607895838776) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7852679219) (lf 882782497342455820) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094669) (lf 138549404860462) (lf 10403094669) (lf 10403094669)) (node (lf 1515703) (lf 1008916274136809518) (lf 1515703) (lf 1515703)) (node (lf 6510288981) (lf 96762593771568) (lf 6510288981) (lf 6510288981)) (node (lf 8389566525) (lf 792714902304587796) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 40133852209157) (lf 3195179) (lf 9003074047650059616292) (lf 40133852209157)) (node (lf 12416508041) (lf 927820693310390288) (lf 12416508041) (lf 12416508041)) (node (lf 35738356260921) (lf 9150539933640156676168) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315726437) (lf 765699906710355976) (lf 7315726437) (lf 7315726437))) (node (node (lf 43433863667727) (lf 3473761) (lf 882802288551755824) (lf 43433863667727)) (node (lf 130304007577741) (lf 9150449835259330035736) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502109321) (lf 1004407179904008204) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 738678309214519308) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253525) (lf 1008913529116033048) (lf 1253525) (lf 1253525)) (node (lf 8929061901273685835922) (lf 1116987273641312300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395921) (lf 122606552842276) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712114419) (lf 828750301896310798) (lf 16712114419) (lf 16712114419))) (node (node (lf 105014166282383) (lf 1008913531397734458) (lf 105014166282383) (lf 105014166282383)) (node (lf 136902151184537) (lf 7600923349557583544374) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101272217) (lf 122607492366386) (lf 15101272217) (lf 15101272217)) (node (lf 1024065) (lf 1044928582776586282) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 130852622024764) (lf 1204359)) (node (lf 15100813457) (lf 1117002669690388552) (lf 15100813457) (lf 15100813457)) (node (lf 138001260109995) (lf 8265006138411358617658) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 127557509644348) (lf 2056395) (lf 2056395))) (node (node (lf 7379382255801213173892) (lf 3391803) (lf 792726996932493354) (lf 7379382255801213173892)) (node (lf 32438747504683) (lf 9298059812248247402512) (lf 32438747504683) (lf 32438747504683)) (node (lf 581699) (lf 9298276022413756923988) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 8560054936911655288840) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 3482023) (lf 1062947375842721842) (lf 44531361898509)) (node (lf 61026049810471) (lf 7084324430306089467934) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 1004403881503293454) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484325) (lf 6567806579146423091212) (lf 16980484325) (lf 16980484325))) (node (node (lf 1253401) (lf 1008913529518686238) (lf 1253401) (lf 1253401)) (node (lf 34638441930775) (lf 9298059827641410191404) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098997070630109380) (lf 1044957720237375526) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577880247) (lf 6789194530728616263694) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483200005) (lf 3178773) (lf 8781415881189735350308) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 1008922877850550356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564735) (lf 7527172407557188288576) (lf 1564735) (lf 1564735)) (node (lf 15101313240) (lf 1062965523690389572) (lf 15101313240) (lf 15101313240))) (node (node (lf 42332338626571) (lf 3424585) (lf 882798990016872490) (lf 42332338626571)) (node (lf 26941055131685) (lf 9150296712871999160344) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 122604673794056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621361843598311524) (lf 1044909887320457224) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 97316511015053) (lf 3473791) (lf 1062957271447273532) (lf 97316511015053)) (node (lf 1369129474381430828) (lf 9150404802561591132190) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 112713499443340) (lf 1004410478975811604) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407344877774) (lf 8560081960708442816524) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3959676955) (lf 1116987276527599660) (lf 3959676955) (lf 3959676955)) (node (lf 9076626847213796245654) (lf 927843783054671918) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 1044951123436044330) (lf 1777815) (lf 1777815)) (node (lf 1024123) (lf 855761999895183374) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 90165322678308) (lf 2617368583)) (node (lf 12282290311) (lf 8264852992934283558928) (lf 12282290311) (lf 12282290311)) (node (lf 4228309023) (lf 9150539929242110165056) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 6272523563778688778248) (lf 1876131) (lf 1876131))) (node (node (lf 11610988677) (lf 3539285) (lf 8781713122063677227050) (lf 11610988677)) (node (lf 33538124849165) (lf 7084387477402337886232) (lf 33538124849165) (lf 33538124849165)) (node (lf 40136939708425) (lf 1004392886252634124) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016073) (lf 9003074032256896827400) (lf 16712016073) (lf 16712016073))) (node (node (lf 7748434236364146507923) (lf 1008895936393117712) (lf 8707908145663846449220) (lf 7748434236364146507923)) (node (lf 63225878437907) (lf 9150512888952648220702) (lf 63225878437907) (lf 63225878437907)) (node (lf 999912930287337614) (lf 14966587472) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 1071933684510588940) (lf 16846315699) (lf 16846315699))) (node (node (lf 10738679948) (lf 878307492667850806) (lf 10738679948) (lf 10738679948)) (node (lf 106115288719513) (lf 1008918473160097838) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288969) (lf 950367285326413872) (lf 6510288969) (lf 6510288969)) (node (lf 139105067245805) (lf 792723705108496420) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9740205143286557491204) (lf 3211569) (lf 792724797909237798) (lf 9740205143286557491204)) (node (lf 11879620745) (lf 8264961079325340647440) (lf 11879620745) (lf 11879620745)) (node (lf 4362592313) (lf 9298276015816687157320) (lf 4362592313) (lf 4362592313)) (node (lf 7852630117) (lf 1062937482117349384) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365067) (lf 3260771) (lf 1071953475719888944) (lf 87420906365067)) (node (lf 8707655931444491223180) (lf 9150485864056349065240) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044945627757707400) (lf 122604942393356) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 1062937482385784844) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220741) (lf 1135014318682636312) (lf 1220741) (lf 1220741)) (node (lf 12013838485) (lf 8264961094718503436332) (lf 12013838485) (lf 12013838485)) (node (lf 12396644407632368042000) (lf 1062965521542905892) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104933028069) (lf 6272631653468280750094) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8191210140627843104910) (lf 1135014320964337722) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638710399019) (lf 7527172402059630149686) (lf 34638710399019) (lf 34638710399019)) (node (lf 9150593986187708924056) (lf 1062965522482430002) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8389599329) (lf 801737501433020464) (lf 8389599329) (lf 8389599329)))))))
set_option maxRecDepth 524288 in
private def p35599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3af2282c15906c10bd618d91bb1d3907e60fc8ec9108a3b6c17a83fd07023ab217ac2f503f23a6474e88451db6476c749827d1d6a07e4764839d108a3b6c11591c31cea02d473882810702017c76a8ead0a0a05644da51dd902a22228edc2310566467c1c091d9838e10928ddc329064e46ea8e7c2b70dfe3b6274cc27d1d6a07e47648e93073a211476d822b238639d418d83ff05020e0476a8ead0d4e056412b89b5a39a0d82329c0a5059a10d415382a5a3a222820fcc8451db63a6475e8ed703f23a7416786ed1d2608ac8e18e7504fa3ad414083811daa3ab4353867702b20e6c2008361110a221c407881310d621e412b82a5055907e64228edb1d323af4749822b238639d417a827d1d6a08c44da828107023b547568159073607e405080b5015e39c4733805f00721414435880f101a2214008865306c907e673a8ead02b21a9c1158cc5198e0adc159866b0e061bfc1fd84191db20d84442880f10d6095c282832b00b239c4016815f0b9e07e42ae8116936b3b5c1188015009e015c15b8e671d9e151437f852705ca26d476c4e999d7a0bd413e8eb50462331466387471daa3a643d691cf1d3a1be415a82b70832106c8da51cf908a3b6c749822b238639d413e8eb507023ab40ac839b08020d841e888831262224a422ce93108a473c1408ed4a39f3af43eb827d1d6a1eac33c86a7239e1afa8ebc4a100ae1a7425e51d38942015c34e84bea39f0bd413e8eb50f5619e48e78ead238639d41188907101e228c48889230ee21db42c685910ca21d5476784a100ae1a74260851b23a61c2c76b51d5882645ea8e9cebd073214ec7338e99087210f41fd82cd06ee3a7401286f90571211674991c31cea09f475a82811daa19e43d586a7108a16342c88ecf0942015c34e84bf09b61b0c485881511323a641e8484585023b5413e8eb50f5619e475e8e9907a2225440789230fae1dc240cc819108947464988874a39f09f475a839b04561d5c8e18e7502b20d94441880b120a0a0476a86790f561a9c35f51c385020dfc1c58ed51d7a3ab476d86790fae470a8e6c86b238f24cc44251c38eae08bc13e91c31d6947160a58e7ca38709a41408e931daa0e6c3d5876d1242202c43488830a0a46f6004836496fb007415b49178a261502257d18f03c10bd62578ecf0d3a0bd476b8ebd05e6399c1738e9d049e029437682bd16fa39d48de8ead07023b6c33f8edb0fba39d401c80a50dda0af466291c30e22032448b882f91de20ba8e1c4a10a3612f426091bf8bda168a8dec03909420294116840102b20ab443a880b105220fc064816b0a3616342604b7d8dda08b41c2837f07163ad47568edb080219fc3ee8757055a21d443c880b102622844908887086e1db41e48362895f0bcc73382e71d3a029417a8ed70dda08b475e82bd0d02149c01e84af1d5a10041568b7d10e912be01e849d06fe0e0473a8edb0b2203242578ba1905a22c649588b096fb202c8df4b73814a0b4406442a5815239c40528e67027e0bcc050804f01ca146c353831f054a3b643a18ed70e1e244440789070d7e1eb43d38eb5136f0e1c76d49b596e626dc18f832b1d3a39c44da80b5056526d637f8ed90df23b5c38186e7198e0ac45b991c3238e3a4c8de83291d523b242098ead136a2df48e2806f0e6e15745d049b5936a0e6c75a827d1d0e1a0c387823d2397244c8e4c92b10c1471623491c50219471e37f870316e6470c1588ed90cc226dc0368267238e3b2418b8ea906ae112c5c751c780da0eac23184691d7a3ad45c7810d09023aa48e2c1451cf9470e76c8cc70ac21cdc5d051c18e0602ec15c51bf905203228dece93136e0ccc5b991a706220c4c8ddce711db202d48dcc6ff056d19062f586409d9b08b402f831d04b13aae41b8ea39272214208ac5b510aa24bc47241138226007408a4e999d7a120c75a4e9180ba1a9c12c4e8d9d1a3a4475383231d553a4618683091d993a3674a8ea3062e3a62745ce8d1d163a541878e989d1b46e474883091d1946e618d83071d4d46de2dc85b7038a46d605d8624a3671d6c346878e9d6f1eb43d38eb6a3631cf433951af8b7216dc05980b70c4946b605a86f9057546ae35b86f30e7d46a6160840116dd230648f88c0a34f3a4c75483071d39469631985f30c81040e081917ea34718cc2fa8642a30318cc8c0517f838207ea6f0c63522fd377e6f08ddf0ba533d667a8cf70ba5468620983770cd20aea8cfc701056d46762388d78a33710a48ccc7cd0f9619ca8cbd1710406072c0165195899e134413345058d4e096a27fc5050b7613fa8c9c4a10b3a1a6426051918cf21e9c3614abd81da2af237ec6fd0df6189255ecab901e22af28c7c1c3038a00b28c6c8f30d8f24d446d46c58d8e191c362518b8a1214aa8c4c5170ac9461e1188233052d46162f9863ea30718d426691818a1e157a8bfc4cd0ac518fe319863ea2fb143c29e517b8dfe0aea8bcc5e9030a0f340f69177835245d64288939108d234e42c88f9128106e615982b7038e1c043818624835f06e42df81ae8847139c255857f115e24cc46944218846188c21051738dda1c328b8c1950392080a396c71b0e5619ca38ec71d0e5a19ca8b7c1cd03f945b604e8500888b11148b4516b87da06d28b4c18b03d1459e05680b10c494596116832307fe0aa28b1c229047d) (ReplayFast.packedGroup 6 0x464c37f86f9241a3ab28c9c00b1d0e08a47548ebd05a600fc11d8861125620b48c98e6714ca39c405a82baa32702bc15d4ead9dae3b64374870c94cb028c08e80c2936b002c74382291d520b4c73a803f0476218449588a51d260fec49489091d3924a643a886905520a9c326800704b124261fd84131d9211e421a48ff80163a1c15e82bf05723a7240dc8611256229421a481584520afc15347bb85763a723aec5ed0ba5194e01d83b7845208ea151c2290cfa090a0fcc0552325002e122875d0ca609ac75a800b1d3a07e475487bb05460c2440a8ec923d23af424083b68f771eec75e4813903624a23ddc1f91d52194c1358eb50902194c3ae864d0c9209bc76a826b1d6a483c0fc8ea9067e220440987ad12121afa3aec65304de3b5475686a11db23af453289b507023b243ae83ad07f6205447f47b38f6616f43dd4ead9d7a194c1378ed504d63ad490781f91d52120453283811db619e43d589b51d920eb440a833f0d7e220474cc92b12111d7632983ad102a09ac75a826f1daa3b6c3d5920f04621adc5bb8267003e0ddc3ae87b2902b194c0058e9d03f23aa41188814936b002c74e81f91d520c244da88fe94cb07e4754865304d63ad4240800b1d3a3ab420088ff06120edc76448ff83f23aa4329826b1d6a12040058e9d045a483c15491bd10e90ede126824b0ca609bc0058e9d241e07e47548231061a0c2c76c8e710d6e01b413383b711fe1d4c90789ab0ca61adc126826f1daa09ac75a82310de619cc3d68b890eee1eca47fc4631366466c442c1d1039e00b240ac30d06163b64407ce710d6e202e03682668ca7194c1bc8ead048a202c43c8813110e194c00581f9234e205447f480b9d26194c1428ed50d4e002c0fc91a71d3a483c74c822d05520a9c3288007001a09648e683668ca7002c0fc91a71d263a74116920f1d6a194c4058ead0736095c435880f10ee221475e8401109e1944154480b83f23ad47548a650ca6002c0fc91a71d263a749078ebd07023b6c8d48ed70dda1f748f3880b114210f28d4c1f905321d0476c81f91d52002c8d38eb52352483c74e8e930ca61bbc8de91e7845a21a443a8259000e0aaa8d4c1f9090e3aa2415c9331055194e122824b1d7a194c0fc8e930c9a3ad400591a71d3a08b49078ea9090246a4155800723ce09528dec80b10fa0cfa8d4c1f91d523ad424086531d26002c8d38e9d045a21d443b880b101e224c43583d104aa001c8de8ead07021ea476d4653846207e414c86911d261aa476c869f0c9a191c75a800b234e483c754839b1d5a0e0475e8edb0902194c01583730ce61bcc76b87dd23e9194e00581f9234e3ad414c86910c8e19343278e93046246a473a839b1d5a3af41c08edb0ca60fec1cc920f06ee1d7c3eb87e316f1194e0fc8ea90902002c74e822d241e194c1548e6710ea202c4508921086e483490387d70edd20561fd8814a37b002c0fc91a71d263a74116920f0c9a193c35382ab1daa21dc43c8285101e204c75a886b110e0e6c8de8254a41b1f7476b51a986fe0e14756839b1d692026404801091ff002c74e81f91d520de475e91a91d59002e0fc8ea900163ad447f8a6589023af247fc245241e07e4754823111fe3b249068e93242a007405780b51cce0544738811d14ca299c18c8ed90dfe1adc15a846304cd48569068e9304de09140fc8231056e484e37c92118dfe1d32906c8ff1d9209140058eb5046248341cd8ead08260acc47f8ec900163ad4906839b1d5a104c1cc8245046200941bb866905694836122920f03f23aa490680af016a399c0a88e71023a0c44532520d91fe3b24122920f03f23aa411882b3056e1bfc76c831316e2118c5b651cf908a3b5a4dbc06d056e198413348ff848a483c0fc8ea911fe02bc05a8e6702a239c408e831514c923fe47f880b10d226dc122920c936f002c75a81f91d521be437f8ed90e9a0c5c1378e9304560e74354825691ff091490781f91d5208c443e88ff067e0c5c8e748ffa41e07e475480af016a399c73883151113047419e484f84560e6c1b1400b909e1bfc005484f850a07e400586f90e99002e005824507f608c415a480d901a0042005c84f00162052441c1f71cf920561358e9304560e1c1c28edb1cea1d5c0ac8366801709ac74981f91d5208c40058311062639c476c80b50dfe091415b400b936e09ac7498885101e21ac11582851daa1a9c12c805f1ce202d40058889102a23fc441880b1142483c11886790eae195437382b705de3af476b87dd0875483e15e81f91d5208c475e82d905820b6c7338e9d1dae02bc422520d84620ada905c7010c4948264918933120d0d168f28344a40f16342c88ecf240b1284901c53b098114d629a8624a40324c4441484f86f23ab240ec81d109d47fe30f8540924f1dbc0b58819124d47f625084c0a3f71ea43b648b3916647e648d8924a3ef204c452843ca3eb1c3419f891123e724cc43f51f19db239c405a917a9233206c48c51ef926221a2436c81310d9240e32a881b12051366251806f0ab61ad426c51ed8dea47ae37b8624a3d33a7475491a706120eb476451e7867e4796434893110f9478e339802d04ca19cc01687a123c306741e051df90fa0d028edc485067d470e26d86c4a37724cc43b41f984d207e274cc4011d7926d61ff8ebc908b1be415b41f983f2)) (q (ReplayFast.packedGroup 6 0x4fc49480e496fb0c9447f42438486002c7438ebd058e3a7412191c51cce0d3411b800b1d0e02bc75e82e1239d090e5be847504860fec75e881b9036163a5bec2431d920d340078eb51d7a11dc1b48b7b08ba2dc21d9c6b70dfe2df413342439d920d340078eb5046e002c6638243052e3af423b815d06ae2e0c4d983ff1d3a0ad41598b7122ca007400a80b508aa0ecc8cb8b1ea4170e6490651f78dea473217ac6f90569090e13a8e931d7a08dc1a682f5001e3ad41ce800b1d0e08a40ae858f10ba24c4434824304ae3a743548ed90dfe0ad20aec00b02ba3a1a75bc6ef064a02a41554755801e002c11b83770eb60e5c75b87549107099c036858f10ba24c443a866304c21adc76c86ef1d5a3b248fb8025110547de11b800b1d0e08a41bb83fb055a02844414edb8dda1bbc47f8ed68b1f002c74382290b1d21de02f831d045221dc12c86470c9a08f4203920a90ef08a4434886b126224cc42e8877047a1924905458f847a102411d86831db6163c76b4925a3ee2182453c91b114d1d560ad823700163a1c1bb87550eb63b6c75e8687124a1022906c2290cfa1eb411e83d110be24cc44a520b81520c74155520783ee11c28f3c31f0d52479a901c7d9086d47d6421891b10c547562fc86e50f6d1c463ec87109ceb08dc1d683772342198c00e82668de308a41948256898302d415b424390d221d4260400f80163a1c1218ed7001e0b8475e400f84863b5c0058e8706fa3b6c343800f07f608a475e87dd0de24752494c0131107220c08646f1801647d47434407a3a22172121c00f0486071c3784243801e101c0058e870452107c20b8ebd1d3a3b241bd837d058e39d476d803f0d0e090c42e893110ea3ab447fc7431db11bc6203823700163a1c6628cc711fe146c29a91cd1d9e399c34480431252471437848b591de22d28e2c00b1d0e0b7c75e46f180163a1c11480c90de220b2494c0a1014a3a74175884491ff003c1fd840712520bac74e82f71cce02940058e8700760af447f4929801e101c49484131d921d0c3f78ed8a35347bc42e492980163a1c74e8929058e3af2494d1a9005e3a7400783fb080e002c74382290e8e1d0c76a8ed9238a1bbc42e893110ea0aa418f8928a35346a40508e9d001e0fec203800b1d0e08a475e82c70e8e1d0c76a8ed90dde0ab443c892b10c247148fac03f06f639d28e2c00b05463a1a8d4ce9d080e46a473391c501c946a600783fb2352101a8eac24310c224ac452843aa35302940058e8700763af416388ff84521d0c76c91a90dde23fc15651cd8a7218928d4c00b1d0e19f43a38ed4a327133c281492984e23a4a1d4c5370c490e9e35386c2801f101c11b800b1d0e3af4007815d85be0b1c1708e671d3a3b5c05786f92379003e0058e8706fa3b6c343837b1cea00fc75e8407046e08a4121885d126221a443a8929001e05741bb8399074e0ea47648e9309823a748c8c2e90f7702bc15944c186360ffc15482a70c9a001c12e415d80163a1c1148687007e090c431891b108608dc0ab815d02d600946628cc70f76130474e47bb85d246f48e0920a89831644767800b1d0e08a4343803f04862184495891309821a548c944c18b223b3c2c6802b002e002c74386870982481c28d8ed70fba1d963768710801f399c1bd8e751252002c743822906fa3b6c343803f0486218c48d884310c224ac416885f1266241c42e893111fa101c11b828b04e20f5c76a8e9306ee1a9c00b802b02ae05ac2c685911d9e1eec32c86e7098212fc28d84db01921b0c00787650ca91eee2c88ecf0b1a1a9c0058e8704521a1c01f824310c224ac416885f1266241c3dd80c90a3612ec26d919092530df476d837b1cea3af42038929051646a23ddc0a1014a1eea8dec2e9057146a63d38ed49987134401649298eaa002c74382290d0e00fc121892590c6246c49287d70ed9242624e8591095923fe43c86f19256218412144079d52101c47f83fb075208dc0058e870de2099c13c86b71daa3b6433e89091d3a104c75e8ec905a60c5c661490980163a1c11482bf061a1bbc49482a88de30fec0058e8700da39c475e86f110ba2184498892b10ea22944848e9d102b0c2c05488149213002c74382d3121124a643c892b10c208f247fc4071d5224a411b83a922ca23fc3b78ebd07ce330c2358ec8a2cb08dc330866904ce007c1bb4ead8dde4592661c6f108f226d642f91f3067d24a61d4888f846e223a3b7c2370ede223e00e802504ce198c1bb476f846e1dbc133801f00da0ddc738866906161eea3b7c6610d6e0aec76c830d1d39101e75482371d26101c18891a706260c3c7388ed91d9202d48ea44079d52101c498885d1d7a1bc60058e8705a610241be8eda8b1f1a4c0058e87005e010c01f803b1d9e39d473384a10b3a480a204c2290d0e08f2203ce931d520f141ae823700163a1c114886910ea0dec1be8e751d7a3b6c01f82d3047621844958913136a3ab474e892908120ffc20391a90fae002c7438229007e08ec431891b124a1a1c66191bd0556193432886f104ae09643b6876f00c21e542c783a30c22223c49a88eca37b002c74386870452001c05282591cce193c353876f1daa16443458ecf00a2481a8d4c00b1d0e1a1c75482d323273b5c3ee91729d5b002c74382291d523af4169803f0476218449589130d0e) (q (ReplayFast.packedGroup 6 0x4a3e2fc86df0f6103fe07f802ca51b1e0c92c87e3250a49e2945cb9525131fe45cb528783120e92929c5850306494a942c71f0f161fa2941c1dd03be05c40bf80cd00594a0644f885281ff18dc07f527f8ec61eca45ec4c5231613bc45e88c4a4fb06140f4527b909606a293cc7c70f8a19ca93bc6230fcd22fe49788bea4bf497c3d952758e3e1c5433952738ff61ff45d848879256221a938c79d0f060f6c3da526f8f3a0f943dc526d87e21eca5b8c0f716e149ae38387e4a4c317c49305269919222ea2cac5830b29499e26284f0a4cb232441b52578bde495a931c231071d205e00888ef102d49863c69230a4bf1d043f4525d8b0605842cb48ad88b645a241ec8ad1079232649c88c8a4b71f243c187e2908b1f248f941ab846a21120d1c1ab0b56068a321c633041e190a92bc58524ad21862c28860a4b31e6c36487b09bdb34646f683251b4d421e83c8f87064a421a92bc7810b4521ee48f887aa463161491842038c6e066c0e682028777143c31243b9877217441dd525582f2064c2f881b2a4a71e342d14eb58c6e3ad2928c19307b205dc0d9524f8c66190a926c6330c89023604680850059492e1ad849aa37f16148df489f926a227a924c5830952164a923c04501c9223649c888c8c8717dc3215245838e47a4921c38903b949060bb83e9246748cc0d7814903c548fe0e381dca47b1314470c93911c216d291dc93f119f247c467523980f206a291bc78d0fc548d61f481aea4670fa424d523182fa168a0e5c1c1039548be2c48624a45b1b243f0922b8f8a1f8a3f0c6d50fc219ca914c0790349489e25490268fc31c543e387e0a2df18dc8b752258bbe15e431e516f88ca45ba42dc8ad10b5488e31187e2912324bc448522191ea212e497884aa43f1e6c3cc8672a3d31f243f141fd837e18f44788939030a11540fe4851a3d2214290ec32521fd486e2c285a2a433036c287853e8b3f16142cf5217843e190a90ad175034d2df60c28b7ca41f01e4277520d8eee1e1433951f386d210928f8c5fd036547a649c88f083fb21440f441cb8c6e119c0cd81fc8207066408140ff839603fc0fd51e78f3a473e2fc91c58dbe1ee28dcc18d032200b2754c6330bea3aa249bc939126d469e36f8752a32f0da41de51658f923efe39287e49db71e740cd836907b60ef276cc17703b93ad6234819b22dd3aa6110864282eb1b7c3a8416d82ea05b40164e938c66190a5c1c4cd0a052df622081bf03d1236e46d88bd926a22f24dac8db126a2122494c8db126a214a3b9c7730efe19ca42cc8f910b11906319864091ff1e1c2f787b490eb178c31e423f808608fa434c5ed0b41218625885a090370f342f481a88edf0c2c7df4755815e46e211dc07d10d224c440f415d8cf21e9c35f400f8476003c005815d0521090e026802c847708ec40d858f10be24cc483885d126221d40ae8ea9001e08dc0058e8704521d5476483ad0ede45944478861057639c474e80a91d6e0aac1218ed890c31c4414d481b82ba3aa40058e8705a63af2407c6f9015e0bc415c4755801e3ad40ae8ea908fa002c74387551d3a0afc184880e8eab003c75a815d1d5211f40058e870eaa2184738881b015e399c16a811d0b1e202c19e481b8476057475482371035218611d815d1d5208dc05a881b85660af4407c9b50b1d202e8f9885e8eab08ec0ae8ea9046e0c5c18a91f08477003c75a800b1d0e057475483fb04763b2423e8ebd05a6206a378c39d0d521bc2388c6b1101508ee1fd800b1d0e0574754822908263a7415f858f10ba24c443a823b1db20c3437782a88477002c743815d1d523a7415f858f10be24cc483885d126221d411d82438c9219343768ed7001e3ad43a088831da908ee0ae8ea900163a1c74e82bf046e08a415682a90152469c8f4880e82bb002c74387111cce00ec121822902ba0fec20991c51d3a08ec052885d126221d476d82ac82bb08dc75e815d0b1e2174498885f1266241c43488611d3a23fc76c87450eaa003c00582968eab08dc75e815d0b1e2174498885f1266241c43488611d3a23fc76c8243075a09d43aa48ff848621d40078eb5046e002c74382290dde479c75b8e931ce20eb413a806d04ce3b5434f867d11071eb435f486184860d3411b800b1d0e08a415982b5004a02d433486ff06ee39d47388ed907323a4c195805f04a91eee05c86248e2308dc494871102ba3af2388c237069a24a43dd8e9d1d7a1c4476b858f10ba24c4121823710c204fc3a18ed90dde479c74983ad00da220a430c7111dae163c42e893110ea002c74382291ce23adc47f47118b1e21744988875048608dc0058e8704521bb4388801d014202ac5c182aa8e230d343888243232e1bb4494858f10ba24c443a8243046e002c7438229015221dc1558e93064a0eb413a8ed90eab3b5435b8267003e1d52388c6ed00163a1c341858f10c224ac48987109253090c1a6800b1d0e08a41fd84131d3a3af4163858f10ba2184498892b10ea244c5be8ed70d061bb415680a1015239c449487118a361c425bec24308263a740058e871d7a0b1c1fd858f10ba24c443a8415082e0d341148cc5198e47345be82a7014202a48cbc9291ce12df66638cc50486105c20a91cd08263a741a6823716fa00740558b839ce20c9418e8ed91d261adc1d6826696fb24a45be8e709253) (ReplayFast.packedGroup 6 0x4a6c39289b317264a2494ac7810fd126ce0078a670af22b0c03c9289135f189c4d789b3252a48b295cc5ef24ae1e040b0859f034a129c95bc5b109dd4ad602280e5003a027a958c5ed24a54a2e958928aa5671bf42ac8518a5634a6c4d789b30bf24a32957d2790fc54aa6289853ea53f06241e581a8a52b2b0c1e283e325294a6e94f8b94a48313142a8521780160a6a8f0c5110c49003e322800e925b067449651bd928221640f651b18bea18fa809c5bb0c7d003e5ca800f25113f3e8fe86950d321f9a73ec7250ea5003e5ca800f0dc20d647e78b990ea61c945c785730ad22e3473e8b909f9f1fd45ca4e7d81362dee2fc8b828a9f48ec2a749398952165429488e7918e237226fc1830f1d076e2fa8910832b065401640758b7e45fa007c00f249a076c0078fcf00ea404a0edc07517262b0c473800f135e26cc0b081a11cfa021c047809b12720f2c5bd918f09be076c2df80cd005a44be1b5815e9273003c56188e70342058473e809b011e021c03a8b93135e26cc5cb85ef09bd163e47486be89bf463c2d0921b2536053e34c84bc80eb2e5456185e3225e01d447386270c7a23cc363893880eb2e545cb8075225e189c56185e311ce0f140078e7d0c7a026c47988f5171a1b1c45f884b0b2e06943b185b10b1d01d65cb8b950c4e2b0c2f1863d00e644bc47986c70b2a137c5c788f111923a8c007814f00ea2c7a897c58d11ce003c56189af136605840d08e7d010e023c04d918f171a4a6c89751a18a1e15728cec4c50aa944be5c784bb244d239e007924d11cd404e0c18b929e9b458c40583469ceb14242a848e7972a239c9444821832a057a0dec6b704cd053e47888f311921b1c2ca84a709be06f45c78b8d01b6486429f8821029e2e4428380e70aa1239e00783ef202503d607a85a4880b10143084817902e239a4dac9b503492dc612f91e0936f17ac31f49398f52165a49ac5090a9d003e0078b97043e1fe45ca49338b9a1ee2410c4c3098a2e44083850f0abd20360d289b50b29163e95484f089bf129c2548b8d037b1b9427f414d8d1e12e2079c24d049647f2007c0f30b462b0c10f8b950bc6081c58f8185136226b45c9862710ea488447a83c5117e212c0d2816102c605940de8b8f001e05040a3808f0136053425d8b8d095213bc8868f651f8a132453280a3002220b2007c00f00160e320dec119135e26cc28d80db037a021c04784ae837b163c7338865105e032a079c21f172a081c58f85a31586178c5c9862710ea23c44798ea311921b1c0798b8d00ea2e3c25485950b2605840d0876307de44bc07ad1d7072d01d656180f3171a01dc03a81850232146c06d80f50b2a129c26f921917222dc494c40f5958606144d889ad0342058c1f78f4d019620b400881bd0146079a079c0731586061408c89b1135a136c2fc86e51706140c27f8b910986129c94c859501e603d4019816300fa20344104931899a13ea497c6930d2a1ec42e684fa925b065c016492b8a52153c491c8c911851f8636487e0923f1bcc8d84423893a108a0dcc2350371088e111924083fb178c0fe491d846e468248dc637233908fe344823e922318cc90b490f882639d217ac23305e9240611a89b691fb08d417a48f9846a46f21d9c23507651416117850484ab08ac12a4365845e0d921b1c22f06c50d9e117836686c308bc1b042598456096212ec22b04b9095e1158256855708b415542a7845a0a9a156c22d05590aa611682a88957127425544ad893a12b211ec2290479165e2c185968b27160c2c942418452090245cc8f9117100464958010904724ac41148979256225a406c933101923be4998922915f24cc45748a39266228a420c9331081217e499885e91db24cc48848c7923e231a41dc91f1075238e49788e291d724bc49648e5926a2392462c9351189184649c8610915722ac48e48e99156243a45bc8ab116d132e47784ca91af23bc46b483591de20d2412c8ef1049226648d88989087246c421465592621952404c931101120ce49888328cab23f432a48e792021952308c8eb0c21239647686108b6b23a42da48e391ca16d245cc8e70b69204647185b4899722e4265401190220042956c6a704b708ac12d526f8bfa49ba112c225249921a62c288688e2308cc3884eb7845a3ada260c23509811d5611a8754820718dc081517f8c6e45fa8d6c235235946561199194a33f08d48cf51898c6a46228bdc23522f512e625084b8897f128425f47618b121d820afc58b02bd099e1198266856708d415945a58b0a16922d0c5850b41146625285188977128425d44bd894212f22afc6350abd0aee11a82ba856b08d415a42b9846a0ae215bc235056d158631a85608abb18d42ae45638c6a158a2b2c6350ac93a1e0058e8686ef08dc1bb42018c6e08020fdc63703f507fe31b81fe840711a410141cb8412072a407c235101d470611a91c0a2e318dc8b841b1805a05b40c681b08c8b18cc10f8644a557012c29f52a98d761eca953c7b50f6649643cc87e0a54b05840ed52a381b6077a950c0bd027148b63c1922d0f65168e2f785a28db317e43c187b50f661f8c3cd86d924f1168e2c281830b454a7e3fa8b98a53b12a4277529b81b6076a94cc1e7252f18342a845a38f0e168a94acb7b031248862f181a9244221d2949c50f0a814a464d789b32519)))) (q (q (ReplayFast.packedGroup 6 0x1aec039825305314d264dc89bb268f0fac9164b8997122ebc99cc7f915912e265c48baf26471fe45d64b89975e47dc99193390c4e4cfc7df87250c3e1fa429e8763094e164c5c488d8a67323c45c4cea30ff22e22991d3390ff24c8a99cc7c91f7e47a43f28715267e23c47519335087e4ce299fd3450aee1fe45d25339830a07b407687f916ed4cd60e38425084e0e0c0f0932f815e0ada8fbc7f923ed465e3a387b2975f1e0c5c5c3eb135d2dbe02591fc96db12943124a6d94da2db2565c69b0f1d029e0538acb16db2ecc592c7f317612b2e0538a6d8fea1fe45da44dd87ce0a621f0c3dd16d9029e0538ac70fea2b2a053c00f04122c945d78185001e2b145c584dd07c2160c53689bb137229a45d98b9b0c5e1efc03c8b6f170e4b640df885310aa215c47286c7109620ec0d281a902ca029c2b78ba716da123437087b30ea21d4c379873d24192e7e253853e814f003c1f083990f462dd40768131014e0f4437088950f6620ac3b1924901912dbe3ce83e12672465c0b087b50ec626d2536c3e1043a189c9978a6d173e15e403c922511e223ec751883d267e4b64249833316de04da997c3e108c62db61ab849289bb003c1048b25175e0614007821d0b064d1c5b68bb316fe2e6c31787bf0f2e117c26e8b8725b206fc429885510b2239447189410a0e130c26287f1174e1ccc2ae44dd9766061403c83eb0f2e18bc2c18b7501da4cdc429885510ae1b1c42588e3107606940b086e10f661d8c99784dd0b254cbe0e38131017a07825b6c00f0c4e2e7c2bc8079244a0fd447888fb1d4620f40c2800f266a2db4249843f265d2db61998b6d026d4cd60c293370fea2de28f3c3e123cd4aa623093349717003c1048b8b164b2c843fa8b2497172e2c5d7cbaf0fea2eaa5c5c5f9001e2b145c58bb30dbe18bc9a483eb170e473c3d992d90b9a1d8c9548852a6932ecc3178185158a4d225c5c1850bf2003c31386df26920fac8e787b30b9a1d8c27d84a70b26236475192d917154d2636f85f9038e0fac8e787b30b9a1d8c27d85030d32012c03991fd136a05840f0853b06ae1d4a954c6c72552164a5c5c7f517154d1e5348a6d8fea29b29a2c6270c794d0e75188f124494d062dd855c8db71b6c3d9533f830a10fc93e81ed037e2dbe0768b6ea67b12a489d4b9f8fea2e7a99dc6ab0d1a19ca99cc3e1038e118c1b4842507720e443e6826124194cde22d933581da07b28cbc5bf0b7a118c8cb533388aa07aa5c4d32317022e240df845124f921162318844a6634c8c96c8b88908b071c42246dd8da61b74339532f83da2db60768b6ca65b1a4c995c6f30ce54ca636e84b309f54c9e00a80d3095d4b7e07792df0aa54c9609881e7017a06ec0f0532384122c8a990c0ef02614c7e07781e6a5b306fc96c51f7843a29aa5cac5110a7e14f40ea91f6958b2e5456285e317552e562ee85d7158d29a610e8a68916f22dc433400f972a003c2fb8e93001e086c5ca531d8d2a12f298dc0ef24814c662c988e70a654c5e316918b11ce164a308c61111854c563e08610a5c34b840f353138d3212e2988c8f10c794c3e96b81e0a61b1734281529b899a1572944c5090c212e565ca928925354c2e02884baa52317f41fc93010ba206ca944d289001e17f494853098c421502953c5fd07f24a9a983c051260b1a6425f530381de07aa49ac4c512694c062fe86e107f21ee297fc10500594bf6370926ca433036c90c850f25f712fc34a8540a5f301b413352f7a31e077297ac809120a1afa90bc4e50d7613a490b52f390a218f2978c50f0ac94bbe2fe83f903694bb62bb863c922f1c940698916a5d7034c08652e9871a46cc1cb52e78e661d22972c8cf11ed4b8e2cb86c711e618f2970c5b10aa149ae935852ea2d311440df9168836306440d852df8c1a079a96ec06705254b6e3e487e4935f1b843d9400f801e49344d752d988b249f296bc05109794a9605e92a4a57b4af449f52d5830a03bc0d289b3909626ca969c10b22fd4b4605580e4a4bb1b1c2cb49ad8dc226b2278c4c501de13c44d949b5936a165a278c8bf09e12e6645f84ee972f16c40d44b9384c21e8435c4b918096027a2c7c58f11392e3e3c187b2971b018c04f4b1f8f0e0fbc3da4ac3919e215a533d2790c4926c63728783135b0fbc3d9480d8ec6497205fc9330a0100461f787b8801f26bc5cc89b717264b445c7862d230a2e34254800f17222b0c533807923622e5c2f4820b163e06144068b8d17262e3c2548ac3001e299c03c87d1136226b40b18165250a12e4767913b256a10f47b288a5017e472400883b700b241ac125809ea5a326bc5cc92cf936e4b368c292cb8e4a3efc942861f0a824b2629e8051097d2e464db9185171a299c2ba856f171e2e44392850f0a8214f402884bf258f1a643f452c58f3e0db43b052c3a2ce0392960c673257f145439d855ca57b233c2a94b99935e46c45cb87f317314aee2c1850309fe130c25388110d8e164a95cc047013d4aa625384faa25f011429f48db91b6164a0cbc197225d4a2e06992a8936721544669298935f003c5338ac3172a178c94d928b171a01e42bc89b3171e18a491288f5117e212c4d78b9325724a224d7c00f14ce18a491288f5109622fc47986c70af22b0c03c85e3095226bc27984ef0b262e5c2d887ab035126ce5ca928b171a) (ReplayFast.packedGroup 6 0x4f5419e800701522204688886d022e01b46b491db8d52096248dcd79123635f69f5846e854b09145ea8cdf054a35b431a863701b247946bb8113177e34449f5846f1af20ffc1908a6e854b18cc31b82a523b6352a5dfc6170c2a18dc48d8471084e0a9e31b86ae854b352c0ec8d7708ea35b415e86350c6e03640898d1101520f9c1c683491ae22efc18583fb086a0a941534bbf8c6e18d40898d111ae20c2c53783ff1af249741d68d7c94df18d431b8b29177e03bc53751e582ee08649f14bd5848a2f5466f51db81b2089a5eac2e91ae235dc05782bd0c6a18dc9fd93f91b062f546b483130d52476c6888113022e046402c91e4a3b7017c12c91ef10fa476a5ead3f91b060ba46b893e11a220c64319827b195604845ea8a790dc21fe453d4bd5a7f2360c1748d71063218d431980dd1af6152c5ed8be30ae61b8c5ea53fb85d20bc49fd93e90e994ff60928d7aa7d318d49f453fb85d20af431a86371afa3444089813d1a9535f66b48d7d1ae218cc31b93d30232352c14983e707da089a9f4c6ff27d14fe631a86ff0d561cfa9fbc0b522f54fd61c581e0a7e7044c66b53f18c2e07829f7c8f126894fae30b861527d54fb63dc87b50d9248329a2c5d726894fae1b48428a7d31adc39f53e791d221ca9f2c063021d4f8e30b81dca7ab4f5419e53e18c6a18dc05a93df80da045a9eec4610e6e38ca9edc5fd0f71031601e84ab174203128e5c6f905d61302387c68327b2472c38753d98076458a9ebd1d7097a012c14d53d5896a0aaa9e9c05f0d4e0c448f2c34123ca09629e8c21903c54f3e262856d0aa14f362f787810b3d4f2e39e84d30ab912de2878721096e14f29e4c4f90d1e012c25f53218ad64c8298cc5d926314f1e2d485b10c7a21440f453c581c607829e1cf37208a0b8c87e53c1856a0aec0578304909f1d5c42753bf80961a3c27c84bca77b05e42d052c78d2a4b1a9ddd04f05be3d12825d04b2186418415f90faa097412c16082d32075412e82582c7214d4ee69dc90611eb60b5487d53b9a7723cfc1698f0ca7730b7c16c904aa76f4edc82f82c91eb14ede16682c71e154ed68608f2905be40e29d2c39702b60dda88fd11f274a3c8c1658f06a74b0b449d2511f9eba418c16490c4a233446416682df2079446679682c71e1d3d2688c8f4905ca447a0f8c2d1228902ce0f880b30219411e8509047058e43d29d9c3e727630d24249470b8cee1c2a971c5d725c54ebe1ab93ad87ce124a9d5c7ad1e954ea641e88fa9747175c5d153a7a0be3d6416a90f8a74b0b8c81a53a38dfe0ad29d0c091273f022401652f98d6e4be29cec20927054e6e2a993998c0618f29cbc209092d4e567b087a71eb5132e3718b82893f127c35284cb121a1b029c9c1c703c14cc699888f28c0f215c467885501de131447186070aa14e460e381dea71f1c743f2538d8dc6140a9c5c517005921862f68860a71317b4281538782be00b29c2c2b70dfe1be43a7454f8e6e1314284854f0fe14e0e0e081dea703023c043802ca6ff02ac08852218af248829bec6c126f723a443353798422119424b53778dc61d429bac61f0a794dce0e681fea6d70d549b5535781364d5a9b8c0d903c54dbe4288874881b4a04206536d84124db245bc0df0059208645b84aa83930724410536d838207729b5c21d092d4da639787e49e9b19f47a653678d8201f49b2c82512194d8e2848552a6c30cdc79b4b3f8e4e1f920ccc189167d06560cc8194a6bf1cdc7be535d860a46b417d535b917e1e9c276535980e613f23d7c7af03dd4c6631684a926314ce62629338905b472441653578dc613fa9aac7f30ff230ea9a9c72706094d463fc8bc0a6974d2c9a99351213e0b7c78e5353857e0b541698f22a6a30b1c1648f36a6974d2c8228f03059a40ba9a5d34b1e020b6481a534f857e0b5c16990c4a69b0b1c16590fca6970b0c1608f06a69344047a282cd21591abe357934908c2115c59b5349964e11645db46af88ba114c22f8b288bc31784357533f80aa47f2910c07924414ce603c92d48d5f176c2f48b128d5b1abc35685d2a66b2c542f18c9aa663231429748eb8d1a23aa492c92504794c8e392872701c9497631b8472a42b12a42ca51f78ff22ad28ddc425233e108259fc185167d465e17881aa9757062490a933697530d2418248698442493225ad1bb10fd060625a818110d12dbe5b784fa974f1c948be4ba390a24d125cdc7250a792e2623183e0970f17e436f84fa96ff1ac41334b2190a61f5c92e4ac7802a027a49cc5d912712b1605a802c920302d44804a6988c6124a475c68b0fd1216637f82b6814f003c11080a68f5f2b0c2aa40a7801e1ebc0534845a32e1fa23d7cac504121ebc5d788eb158e2eac5908bb10b0606143c98845170e4b640df84590f86214c42a885911c6250426187f10e660d5c5ba8737174e29a43168ba30e4a1d3a534c58311ca141c2ae48eba6724c8c8fb88450c4e4a144758ea311e24d1499f92250ae21fe47df8b9d1752270c4df861f24f2133439e855c91d71fe499847af84122b145c48ac714d22c845bf81850f2e117c9a48bb107961ebc5c392d910aa212c448929f074a01cc03c825306ae0f9c5cd86e305311ebe1e582091642117c3cb81850f9247a43f287630e2a4cd4245848d16ea4cdc42a88eb109622443d7929f074a)) (q (ReplayFast.packedGroup 6 0x101a653cca71ab532061ec822694df18cc31b8d5d1982329c7044407857a033c1b5891b199e000c17880070c9218cc31b8c8106ce101c19f84751a1a1204204885d23de3ab46634409845208fc1db823d081200fc33e868314dd34367118d230d063ab467dd1a9047932ee65d8d23024a387265dc4750c6618dc2408cbb024a331e6878ca71a3d32ee31986371abe3834653c1ad044d101e15e836b019e246c667800305e2001c3248c810c6e101c19f8d9308ea11e42408d9510f2363a640c637197e0cfc23a84790902330465d887987ae11c2203c2bd019e0dac48d8ccf00060bc40038649067e0d04122836b1236000c31b8475080e049413b847d1c3a12047048d5708de104c0ec838c88fb11e423e8e06880f348c23c84068c930c4c18c86491a5e348c34186e9047a219c48c870c8c9318d431b811327c204ec657400785e2333c15e86350c6e001c1898319062e101c324811302320d1a324c035076e219c48c8d2f1bc6348a203c63708ea101c6918d131a4a120423883ab1a3d101e31a8637022604f49f08d4c800f0af4667800586ce18d431b833f0682048424281131a45000e067836b1236333c1998245057a0bf4002885d10ca47bc8e888b50006001c5ea86350c6e0d0408c8121025a34a4055810f00b201b48ed8d9a86cf04641a04007857a001c0218689199e0d9c15e840709560af42038bd50c6a18cc1a081190c9215bc2bc87291901192631a86370c91101e5ea86350c6e0d0408c84070c9336f466386ef1d6e0aac69480a127c9101e31a86330aee15ac2ba8c7086cf171c2dc802f8dc613ea003c8790dde36e2001c00500a214ec34a9205097a136c0038cd9000500161db80050479000e5ea869500a214ec25e802f0dde481442e886323a2210c15580030c92060c653400797aa136c66c802f0dde00d40038407076d00be017836699b319f4350937d0479001e5ea8035076e218c4328843104a001a66ac6a10d812f5631a8637061a0c4c18c8d891a2e221e03680ab022d001e003802f9b7a04b41a0400789b61634155802f000e01f409681831a8121e631a86371b720c3475b82ab1a4e028400391db27be3662324c0510a76481425e858d06ce0c340174367996613e46e0402f855600340b540058d0e19f4344864b0c9219d40178003000a00d401f8bd5061a0aac43c888719aa386c69f8e45070637ec200836699ab14ec25e8ca703f2394c9df8cd4994f329c27c8d42999f08a415e888110fa47248e8823f076e08f40018035007e19d4324867d0d0e1a0c53782f117aa0c341554bd59b7234dc6e6853b0b3a4cfa537cbd51c99246e1b580cf057a33cc6678a6f076e217c43f8485123529be3438d0d0cfa340c3448cfb006a00fc6518a6f19b1246e31a86371235333e67986350c6e08f442f887f090a246e19f8347063204649f9436b819e0af42e385c90b9616e41b58d391236217443391ef123237cc17582e919e6341c67a8683199e338c9f48d7d1a11333e1748637199e335c02f8ead1a124fe46818351255a0e642384ead80be0cac8ed4ccf8c6a18dc6674df3819e34e448d886712320dac15e8df319ee36d470b82f71c621a0c3ec91729be70d446a34de38d0635f6374870c9a8f18dc6be84709a73033c12282bd0c6a18dc6758d3905fa36a46a3885d10ce47bc8e888e91bc637bc75b8d1b0156045c03680591b160c7c8ed4de38c6a18dc3a086f323561cfc6f38d8b0d3e19f43608de310ee13ac68d8cb51bbf04ec0894d3986d633ac0678245057a0bc46f58683047a21749008ddd1bb618dc6ef847508e211bc1cc8d389bbf37ac341823d10c6229c6ed8b3d1bd61a0c11e88671232376c9e086e70e1b1f643864d3987f6104c6e8850506c634e43ab8df30712120c6ea4b3d87f6480a1b5c0cf048a0af430b86150c6e10fc1b583fb084e10941b48ddf19d6376c1788deb0d0608f443188a7167a3ab4593844d08693ab66ed844724052cf622e86350c6e118459e8737089637bc59c93f927d239061f382929bbf0bac1748ddf08c2117431b8ba908962ce26efc6371bbe117c2238e409bbf18dc5938ba9089a2ee21b5c2451bbe0dac17582e923ca3ab4226846117522ef28f2cead0c6e2ca42258ba916813ab631b845908ae110c720cba916550dae6ef80cf057a33ac6ed82f11bd61a0c11e885d10c647bc44c80af046a0aec8bd86610cd637bc7208d8b06d6097c153436b887e17242e5826707320f5c1de8dd506d611dc1e7802d008a013465a81a11a71390631a86370d520ca412c805900be045c68d4ddf819e091415e86350c660d346758ddb05fa36a41ff8d4710ba219c8e888e91d5a37bc3a086f31bce19f48d5873f1b161a7c35f831b26a1351e11485c70b92172c2dc823f076e10246ef803f1be614ec0fc8d38999f0d2c089491b84520af411f83b7047a00d401f867d0d0e1a0c48d8bd505ee33ec6518cd914de34325eacccf1a8e39647208a6f8b3a4f2248dce4d05ee340a152c13f0225033e1228cdf17aa0a9431b91e514de35c46bb80cf08f2246a5dfc7f517a529be8f280d914de1d146c14a6f9aee35b431a8637022634445df832527d611bc53783ff1af1479623a8349019f35b415e86350c6e35c417e87411b061bbc18680cf0226344405493fd27a9033e18686ef057a18d431b8119019e) (q (ReplayFast.packedGroup 6 0x47bc01d8475101622247568dd51bb6362c157827b1bce10d41fd920b24b9208e6b88d831a220c644114833a7c202d448d82909047360c6b884750146222408e888110fa21fc4368823106620ac7568d69167a32ac018805b00fa031c07d85671af52cf613d875094df4ecc006480b901637ba532c11b00b601ea405cd831a62194c4058888921f16e4443c37f0702486a157c2af1a363294093833c855f028c53280878186046c65a400d801a000c05e8245055e0bec1a58087087629bc23ec47d1bb611dc6ea434b8c6e104c23742af810e000c05e82af1a8e0d2c3868d5b1aba221c447c4771aad0abe00180bd055e0d2c38642af85d6021c1228003057a18d46a58d650ca61a0c43388e9055e359c37f93f90e7e358434f87fb0d7d0abe3298867123235943418d7d1ab5021e1a68003017a091418282fb0df2003411b861703be07840bf81710e1a29bc003808705220a6c48793e10d161ac400289c90ce60db41b8888f0575021e31a86330c6e050404d8087167a00b4157846f000a2f3c5e58367178e15b47164005800a329a003c74127d20a4a002c005062e001a002c0051bb9329e6988e33062a37ba59ec6350c6619945008a09141e272439f856d0e6e3922537c61706f60782202c61703bd00360068245000602f43198a6f0e1a0d2c18282fb0df208d46538cb3080a319459e87f318c52cf631a863318ae283c1f7838f241a1b4414982610d6e2f3c59e93dc880b000c05e8a6f0e1a09141a593528807100c2024cb38fea000c05e8a6f0e1a0d2c00682450ff232cc9a98c66996717242dc83ef195f1b843dc4ca7800602f41228a6f0e1a0d2c00686330c6e2d343fa935316a122863fa8b4c801b000c05e86170c2a29bc386800d167a10941a588a108752cde3ab876c914318dc23cc44d088e110c59b443b88f23772006c3d714de10ec2e485cb001a0ef221dc2bd000609146b9865310ca20bc01d80bd08761c3630b8c8103c110ee08c8df70186028c68e8145090a3742006c63708de0fec1cc8a6f048a000c05e82bd0c2e18cc38683d9044e078408c8389194e00346c2875706c6480445087d70875003601d865310ba2194900882f06c200340614ca79aee38a4329875710ba48041b1470d9a8e29bc1228003057a17242e5838d077e4f846408119194e35dc691803b0ca6028c3868864994f32041a58ca3890612146ea4c818c6618dc0bb8226967b18dc2384a6f8006185c05e81de910f356c31b83d708f611c46ae48779ab6120c6ab48158c2e18542e485cb0c6e10941df84708e1b20bc061436b9c0e121c6ed43678c6e2ef422c8b2a855318dc23740cf80ba476a003c32d0652346c9f08d8a800b0c641898d2527c23652001c0cf048a0af431a836b0666000c0038035076e2174433885f23de4744474887f055200141828d090df21d04681867d0e7e1a7c2038cfe800b0914067836b0006001c15e8035076e21748f791d110be21fc1548863114e18d431b82f1015e00141b38119067204840898d2f1a62348c59e917a86cf0af41b58003000e033c01a83b710ba47bc42f887f048a4744154807306660d9c9f493f90529193602e825a88f3121470b440789d61b021b3c2bd06d6000c00380cf006a0edc42f887f1c4a0d1c31b847508f21204719847101b2101a154c073066608a415e82fd05f60d9c3868815055219263a08294855318dc7128da500ba095412c83990c9a0aa41fd83ff0c9238ca40ac6350c6e221c1a08121025a34a2386c6351b921d046e08e91235636221b3c6350c6e1c340558117022601b409e8d4d060e3542003c00306d60ccc06782450c6a18dc00382fd05f60d9c38680ab0812045c659806d060e32ba386c6350ca246ac3868d17060e344a386c30b06223622328cdc9061634c21b3c2bd06ce37247128cd1057a102469888771b4a18dc13d8e4f0cfa08f442e885f23a221fc40a83fb08020ffc7008e33075a19262368475067d102631a86371bbd0d9e31a86370e820d9c6e08ccb0812377c69544098e8218d443b91ab1b3d0d9e31a867d047a217c43f8367196610246528877235632ba204c6350c6e0d0408c811286cf18d431b8ddf0cfa08f442f887f067e19f411e885f10fe0d0408c8cba800f000c1b580cf057a001c1788d0919461d04681867d047a21748f7836708124fa467144098c6a18dc353825900b2017c66b80b5022d0d9e31a86372356338c1888cd7016a0d9a003c00306d60ccc0678245057a0c14057840910ba218c433885f23de4804453891910fe001c324865119a2246c69883111b4a0ccc13d874a8ca302bc31a863727d219446578311194a044c09e8ca88ca345ec1fd86ff0c6a1cfc34f93e9123629bc6898da3062a1a0c6ca84131b1a32041b186510e19320631b839908e211d49014a6f87f60c441878d2508263474537825b00120d82537c63707320e6c23883e71a3d246e31a863706cd192631a86371c4a32fc9f48d930622348c1b3c063022d001e15e8367057a0cfc15e86350c6e11d400386491c46389470b86830dfe4fa439f8471047a364c34f839910ba47bc12b46498c6e11d42e485cb090229bc23784710826101c9f483d7077d101e31986371c2a32046b3400788ea18cc31b847908fa329c65f400386d6033c15e86350c6e246c667800305e2001c32483670226) (ReplayFast.packedGroup 6 0x172430a837f07161d8412682310c2e18dc21283670df21c140148673102a098423843678c2a1f9c2e485b906cd1c1600181aa8757000c075800f010e35546ad83ab05820b6c6a8836b1ac91a3600180eb001e021c30b86150852351c2e485cb077a0a9c6ee8d111c2d101662e87f918bd0eae6aa8d5b05b2336a1b3c7b5000e20ca1aac7f518b50d2e1668cf6854b307c3fc8c20810f185c30a82a5010e10fc21383571011021e04382a50696351c24686350c6e343c1aa8112869718d431b8d25022605146ae4087854a0d9c043834b1b6a385c163827d1af10d2e15284891a8d021e1b382a5010e0eac1a583251b6a22246a343ab810e0d9c15286150b9216e43a187451a721f943dc83ab1b6236d46e287d91a8e2c9c1ad8b3c87570c741d582cf1b2609a46bb43ab8e86368c1348d8086973724712831d058e0d2a043c367054a0eac07586150c26172431985b9080a1ed43dc86c90d1a1e0c3bb87471a721c1439a80870fea08c44e986728e6b275c4ec8672880b18cc202835b14e1101631a86330c6e10143fc8b3114f21c360778be2880b18d431b8be5166603bc53d43ab8c2a17242dc87430e8a1f943dc873514dd0d9e00180eb06ae003a152c35705490d2e6c182691b490cb637f84c0854b0d2c00183ab080a1d5415280eb1aba359c687832d06cd10161d5834b0c2a185c20284250e1a1d0c00186f9056e00a41b882350b8e17246538697050219cc13486b88e1b000c075800f0c2a17242dc84df06f20e0400387e70f6a20ca202c00301d6003c40482b519ee385c37c82e51c610eae1ac8235000618cc2e586370b721c341138c81015e0fb40da82b3056e01140448d2f1a3d0d2e31b8405091a11bc1a583ab19ea20521d5c405091a0d2c31b846f04d20eac1c6835919012c9e31a863701da21de0788b6089bf332c6798cdf05c2341a152c6350c6e0a92202c40504fa0d5c68644058c6e3424202847107ae2c9a202cd09046a000c31a85c70b92172c31b85b909120d5408984052322137c20987b9071a0a3403888769a1317242dc827104ea1ee420284df846a000c30a80af2322465c15b84130fca1964334838d09be0e3a653c00301d634240074877846a02bc02682b70cd605c401640eb994e03ac43b4d3d8c2e185431b8471084e0dae057919681d7329c075836a911f171c2e5863700e2097c238443b846e08d421440eb8876329c23a80eb029632042dc85cb0c6618dc11381b504fe0e341b482371a5e000c30b861508e2109c05782b70cd6223a69ccd391b620b2c7114d39858e0b846e24d3784563a42697c6170b960dbc0af4ca788760f5c1f780eb08ea185c30a863708e21094213837d015e465c3f38ca69a570da423843ab8c2e185431b83ab0849349e9bd86be9a3f19ac0164d17857e35da21dc63708ea11bc21d488f81d611d431985cb0c6e16e46408227036a01149cf447d9c46376c16b8d76887711d421d88091c2d10ee21d847d111e357223ec43b1a2e357221dc0eb08ea18cc31b847d1a2e0fb4113814b0875344616d82c11a21345e1eb82a688fb03ac23a85c90c66172c31b85b908fa052c1138c81033e06d468b82a71a3b09cc1e04d1788fa17242e58273051a0f04717827f1a7a35e41cb838d007e1d6c1bb867d02ae09048fa81669a2702bc1594d119c62203c6da4d0d8c6e09a459384709a13336c6a582df1ab5340e0a2811287570eac2384cf58c6e21e2671cce319d633cc1698cde99c734246b882d91aed03ae67186170c2a33d40758d029a130b5416f8dda9a0711d431b8ca707b611c267ac61703c211d400186170c2a171c2e486330b9616e41c4837b070a1f8c2128ca707b60a9c67a8e171c6e35e43eb82df19ff1ff45d940eb81d61f8a671c36b080a11d41ac870c99af06fc93e4ccb99960b8c16f8e2299a31afc9bd824088fb11f46ee84871c11333e432882500f5332e6bb82e51b01331e9aa8c3c99831fe45274cbb8fea318a651c6330b7232ea1b5cca306d532ee50787f90fea284c9388a16996b18cc659ca1719571fd45074ca78fee20ca652c63713da11644c54bd581de343a5e5c45917e5192e325836485571bb41554b3d8c6647dc55b4b278b92172c1e083bf0696351a538cbcf0ff22f42419c63310661fec3fe8ca0906718cc63287f918cd2026404883308ae0d9a537c63317de26563fc8bf0923703640ef4889891a354243ec379084920ce419880988962022419c63706ce11845a0480b8fea2a521b3c63706ce19444054823979603bc538480b90162cac2238b269017113422f8bb8901318dc221844d16511cd631987f50fe62fb2328c6170c2a47ca1afc7f317a10abe3fa8bce81d70e240f040879aee1f646c0400d97aa1942003c0071c521f5471140078fb21f5c72c400394de003423a8003017a0af41228ba906920f9c17d80071066208c329886710be23a443f80871a62347c68d82af1a560d7c19e831301d609ec689435f825634a2157c67d0d42220a075cd1b08ea32940938346810f208c329885f10fe11d4043811d068d021e15780a31046194c432882f10c6229c42e91ef007637bc6ed8ead1b16021c6f780a3007608a423a86350c6e09ec6f3867d0d4210d406183fb01da03c4075925d132a0eb439a88091ba20d7c32a42af9046194c42f887f10ca20bc43188a710ba))))) (q (q (q (ReplayFast.packedGroup 6 0x26c28152b3919e237294fc62303c138de0a78e370b414a0e35b82989a4b19bc33584a51a49497614887110535494e00980e4a49f12a47d2524b815648d6031810ca4670f9c8f95231a58e12e290ac2210935482e9d2838ea37f02ac08650b18b4a46fc858930ea40b38ac045829aa40702ec15d51f78df20ae2301c231046a0bea299c3dd053514b629686030a6547d62de85bf077d47ce1a8849aa3cb16f42df83bc9c6f16fc2de83bf1b7a38da8edc7590f9d46a607785509fa33f4480a51a58cb219a43c74fd19fa2068473f519785d23d128c8c69900a247f28b9c185263d45b61d883af0ba544762dc8624a1631a4c34a85a49faf10c457344d189a2140a7a2c0af01c9040608092fe9d6f11642308bc09c2f46fc70b4e919d46362a72cc6930f1d394e17e87c72781393e31a84cd0eb9392638393189c8b20ec0974e3784be00b2715ce2b053538ce22a8cd69c63301c03c8a829c5f1c643394e2d90660914715d2dd013d38a60e181969c4b03b419b81349c3b1c24060852e9c374ac415484fe9a3b08640bb92348923347424840f5a43617b407a4e17a3ae169270ac231071938362f892309c13463c9414e07830a05840d09324881f0a7c2074e01838e246a6fdc013002a04326fbc5f3170537ce28480ef03ce2b0c2a8481b8882061466b91751035357e2f58d5e9bdf17ac9294deba09a363c8544de7a1c2454416390769bc7037c6efc17f03c537767dc8f83058e3e626eac1c501a2077a6e8c3d70817091414843ff87fe434488e8401226d0ffe1ff90c507fa42c21ffc40b07fe446a6e6c4a30b0e174a6e4cb710be2053c91841b18b7e06c26e0c36f1b8137167a285911de537060c6815e9b7b08dc11983be9b7343dc88085911fad36d626880709b4b140c27e868f23f9236e0e1823706ee19bc8c744ed8b0618b4472408391b613b2040c0810002020a6d1c1bf262926161cb838d0eb60dda4c1c983130a00b26cfc9a3134a00b26cdc3ed035d090e0ee81710486077a6ccc18303b9365631692148e1f0b8c387492f8d1624ba687c3f51a1d20ce1f388329b27189c9714d8f857e4d326c6c5e12669362e0c593369b1317a494f459d8d32167211fc0b5056508a6114823e85eb0bac17a4d79831e35e26c2c5eb0b41360e10d924e8207081c0814d818f9248da6bec5630ac213549c54d7b838208140ee4d79841a45ba3aec5850eb935de2c28d738c4a35c605b92b29adb087c8d2492b8a1224aa6b4c397071a1d6c3c74b278aee14cc59393449acf073431b8ca29acb07340fd4d618942357e0c185a09abb14249e74d579aae200c3ff8a129aaf285c4028a529a9b03641804d4b8f061fa26a3c21d2495350e2f185dd147d350610e8177246534fe25084a501b614fa69ec219249d34be2f5859e9a4b1f3c3124d1f8c6a329a68bc6230fc934469db93b49a1f0d5c37082989a1b0f9c684c3570935341e31181dc99ef08e488f82e1223133d620c862499bf15d498c4cdba7820bf2665c5fb0942128c371916c996b29a41334ca7894a161c4444ca38f921892640c45926052ece87b8fb3061642fa5d1cb25170e286650c85690ae6286a50cca270ada28625c3c4a1094a2e6a5b8c5f127792d860e08624967b18a42b4850926624d12593c8c711ed026625084a3013217ec27e468d8ffa1a32592c4a109462e1a58fc49b14df0a041c7490f8bde168247cc5fd0b0e128c3ce81930ba5223e0c783f723e107a65d181e891131f240e38624906709141a4829a902b280c2548a0a90130b5c16582e321d242cc7a580af11f1172e08085170abd16762ce84be88fb1aac37d86728757172c002808709360eac04385cb000a086424d400d801a36a46f783251a350eae001880901d618542e485b9014e2c7c91b847d075520260438ce306960dac328c651101236c41698d6c90130b0468b46519bb635c41638da88b970f9c002447d8c661fd459243ab8c662ed43fc8bb286cf004c00e80e4869711f41a582d305c237aa1a5cd7105b63602154c0510d2a4812002c087000603ac007800519c60aa46ed8d71058e0b846d4836b1bd50aa6043800301d6003c0028ce3055235dc16082db1ada0dac6c042a9810e000c075800f000a338c16982bf08fa0dac6d842a7952a313c003c5751889001607586170b8e18cc2e586370462092c1d5800507da0fbc1bc838504d60a0c113815f03c204f406680711011001630b86150c6e001400393eb08e2109a003c00507560d2c9f8800301d6003c04382a9000e0a9c70b8db505823772003c24b046203ac30b85c90c66172c31b85b907822dc40cb8ca304da00b40da80cd044d001600280030696344c9f8400587560d2c9f880af04960934118808701d6185c30a85c70c66172c31b85b91a5e0d9c21286510702243c40a81b5044e04f406d91fd09fa20cc016807127d234f400287e7000e2f4a419c6371316277c5058a031402117c2548e2a902b092c11880eb0b9218cc31b85b9050e051c3db8227011220260168705941e1a363fc8a1286cf0eac1a593f1049608c420983911a5e03ac31980af06ce00b45078cb50ff21e0c50943678c66172c31b85b906ce089c04481b486cf051c09e888e86970dfc1b3800301d6003c30b86150b92172c214868d05520ef41538e17069636d21b3c38b00061c1447e83668e0b) (ReplayFast.packedGroup 6 0x309c70389f8926716ec49954578bde1b7c25884fb0b9a0fd43dc52958e4a4a524fcc9f9283e30c2a29d3e525b22c3aa26c6350b0a188c69283d51c52060c70a81e101a6038401684d5257e512e8ed87cf0ebe0e429f5c3d51c2a4faaa24c0ef01da2f922cad1650b29495e238842482f305e492b542d98be4f84623526d82ee4e4a90cc4c5273116563fa8595043250b4a2492190ffa285c9368c5aa8931fd42ca82190ff23c1aa16c7f50b2a086410b87f91e0e1ff454c942d273e2ff2a18c7ef0aa950b62b880ef0ffa062c3cb845f03da4b7c478934518c24f848bb85df0c0d504e3948542a73f1e74980526d838e143ca24942d28361b5434c926ca73715c4a2252d58e6650c294cc7290a8148860e393c4a4331ff450a51778ffa3122783c7fd18cd381e262856d0bc6061403c80ef25be3c1c96a9399106e381a783c5e3030a01e491080ef0c0a45da775c57101de177c91284c511e24e6446492989d230b747834c0f94b615e458046cf8d9e1ee25f5d1b5084d259e77581271f4d16563fe8967043a45942ca8be78fea2be22cac0db272605848b29409043a1fd450a8c6117a62f9c2ca8c5a97cf036c9c9817f281234fc0e394132431165623086270bc6061407b873703da214ca0686c70ada16546248b9f894e4d5a5c4c7f518cd25f6748934492cf079431c8227038e1fe48b2896713ae0fac2d181e50fea296c56b8b1712fa11842eb8627289a2c442b894452621275e3fa8b1c92cf079431c82271712079431c822722ca4e6c3fa85a307d6178c0c281c713ae259c53e8ab11506513423085830f2e512c07b873703da503442a885b0ada238c4a18a9f09861fc436f91cf0bf21ef42e185c909f60d5c29a875293af168c1f585e3030a45940e381e5115a275c954885310aa3a8c36388f1273e12345f3850f289a291470a8627173d2f9e1f585e3147628f46068c930f2e160c31388e3244a130c3708c750f661d4c3a891cf0bf24ca43bb87170d6619ca4ebcbe713ae5132456c57101de4b7c478863d268a18146078beb115a1cdca0652df8ae23a8c46494450fde4b7aa20c4a728654e7e1ab9440a737071c3fc94530fea178c0c28bf114a6294407692a910ae3a8c46788f1273651549cf941328a2489463f539b8e6e15c49cd54558fea3262a29c7f5156d51463158627193d05962f7921a80ef01dc0b281a4a89f130c2b2544d8c6a143c9e59449288e48bc36a87210f661a6429e544b8fea2aaaa24c7cd0e764f7aa23c0230052128c086855ea88b232475180ef252f07b40f585b1252d510e0c281eca8830fac24953df8c6a143c9ef91a09f9f01447e753d5809e4f52a1fc245071950f61eb829aa87711545f9472f8e5e0c0a5b6c58716d950e619d813495972b2c1c654378ae23102a1ad15121920b148804e15846e3852a19c6270b2550c6073942f8a1e15829cfc5850c6a143c9e5939e877718d41dd542d8c6a143c9e5917d0e421c5c91753258ae203bc992542b81ee2aaaa14c5390ab92e7e0b081d9173e1652a13c8af120d4b7e2b892dea84b03bca124e2982e238a2a12d2df0b621552955d2ab03c14cce0df9332a847143c94d542180f204daa0fc7250a1e45f49e58fbf258e49e2a0ed3cb24f14e6642b8ea3119e23c49cc8550a6ef0d5c9bb541b8c6a4f2c9174e919d2223c2a0cd393070610a2a0bc38327250cc622a8330a82b1ccc3a752e18ae218a431e88f11d46232497052ed8c524bb29cfc4b7273d504e28793cb0c6a133495f922f0e4212cc8be522f8ce6466491754118c0a18f2970c50901de4b82a07c4b110c2076429f4331866e0a7c19841e783ce4b7c30288c911e221d2a06c8571d46233c478939aa8172bac52d8b17162206fc2b881e8a66703b4999540983064e4a971c14b0ea515262a488e2a1634b8c29f48d38f1a060c91b87e90c4642c21f6c6cb09fd05ee1f6817a83df234c0f754078d2a47f256dc1c708750f361658ff087930f241e68ada8b3b01542ce54058b76157a455c8ab10e5073e2d0814f243505be0b781cea8070fb414b540182ee078a66cc2d319b138267048ddf81aa377a6dac25f1b694ffe0739182a7fb08dc11a8420a7f71ca41a98304a7f313142b384eea7e711845e353f182ee4f42955c6212556463a8bbc18522ee079a9f5c6730efa4b12998c063005937060c2818b15b930be6149331185d073e0e78dc0a5f74bec29f417b812205ec0d74eab9d5604da9f4cbe701de29f29f2c1bf190114668b38518a7c701b408645db8952176c49ac56712694f862588b70a7bf17043124b99973223d2959c72901c615025e5c45f1795176e95985db0c5a164a9eec09d09954d46077850926a14f561768f44a79f0af496153bd8d2a12e29dbc4c311c52b460768ad0a76b1e2c3bd867295a303bc568535183da2b0c9a853b38e0614629d2c56b23154e7e8cc8624a71744ec2938f58a6a705840f053518ad6154298dc5750a124c6a700c21f1c014d362f5921aa66f17cc26684fc9987128c66148e78aea04e2298c8e70a614cd62538d848e3b49e438e4b6f899a17cc5b78df6a66312a461b53198a1203bc2b58df303ce16b498ac8e510a546d68da81b8a61f142427653039a6e017411d52ff95864d8a695c4291a56109a971c62103c1353606c87548ef30d4c6a6471d8fca1f8c3bc871ca5bb)) (q (ReplayFast.packedGroup 6 0x19cc3b986da986b1be437a842689ab15742b084d5021930a62fe87b4981f028c0634c0d80be0c4412c4bf797ee303416982d51eb930365fb8f4105be4f0a5fbc2e105c60b5c79b4beb97d62fdc78182e527852fde16d8e9097d7413478782d920c50e963cb83a497971c0415a491b8382081c48d4bbfa53e1f925cdc6292511183e2bc94208b5b15dc9798d8a8a9b16b42a688e48b6707b40f585b10b661834307855724761fc2588c8f10b552b9627484aa95c7104c8bd4acb87ea3422511c3f727b51c0e38182b693f31f245f549b595960e42220d2231db10cc60e380d301c646ea0bcc1bf088207aa0b9c09302321fe40f2817313f20cc40bc850f17161c949e5865f003219b48be84bf136a1fa2198c1730ff2024c4fc939f012605cc10c859514461fe419889f90bfa2b948b488530d8e2b8c52093e10dbe29444988b83094e06b493f862a95c715e49a285a314a1288e4f587f51716308a4fcc21913f10cc60b98219144623c47518ae322d20cc40498b1117172e1ca0f433193ba064c3ce833096234ccc5df4ae58fea2ff2571c59502e608644f589ed01261fd4a0f8c22944705cc10c88f11d4616543fc8c2126662f424fcca111426507c511409393f205cc04985710af21ff410c85951836310436f926f17ee45a442d894308a21f0c3fa879718b61fc43998b1086630f946de409382e608644fc809315c64d143fe8c5502f24f8462d833118812b8e0b98219012627e44788ae30ffa3a8c8b4939f17ed2b8e2ca81730432024c3fe8c1a947711642268c1a812705cc10c89f90b2a03bc51d817901264d1457184590b560eec2d4873315ca2c4636f87250e912b963fe8c4295c71ff460e4a3b81de05cc10c8093268a28ec22c85ab077629049f08a518ffa1fd46304a3b81264d140778173043227e42ca8a3b14a216ac1dd926f0dbe2902528c5a3089a307251dd34501de08642ca8a3b0b560eec52093e1183a1fdc61b4a418fea45da2d5c1ed03d616aca08409391e23a8c9f288f1288a10fc47d883d11ea22fc75180ef13f205cc2fe82190b2a28ec0c9879d07ca36f41de83c124de1ed435d8383036a0e04039806707564c9409888f90b5602f493384af01262902522c8c91d465092520c44d182d28ee2268bca8b53215ca0688cf0b5215524fcc173043216543fc8a3b148215c44fc4a418ff205cc10c87fd18b127e63fc821913f24f94478934507761ff4a164a3b8ffa3082511cb8910063c1a4fccea327c926d62879183288e1dcc497c021004e043246dc1c711b522f63108d70915b17e4497462b8bae50ca303c5d91b29180638192028bdb15bc303454f8ace153a25bc5dd1369117e2b388bc884700dc21143318c5648920c0c459037e03bc2b8833082e70604a2d8172866332049e39398830305cc3fa845f08b21f0c0f286390232089c2ca8181096e2c5c19891e715ba37048b487972816216ca1189430e661fc2198c62708b21f0c0df81191602303c198922503d22c4447885b31d4624dc3f892d503d512de2d181728663177c0df89f91901060622f92d910b6250c0b984590f86079431c8119044e168c0c0833128461ccc3f8879109630fd48e74331964a479c36f92d910b6250c2f181850fea11643e183310ae228ec60687970fe20fac39991cf0f661d243cd871724190cc675188f10fea4d144568c928303079431c8119044e117c0b985a325b23a8c47888551096178c0c287f50302143c9e58331096215e403c93450352291c52283c5241a26ba258c1e50232178c96c81810662143c9e58b8b1446289490641819d4623c40c0857913f24d14649418198ea060463c43318a1e1c5c39d92bf0a8250bc26a92ea82e7117c3fc8173066225ec4bc941f1f7e1c94a298b0f1d4615c48ff88f1268a076458a886115fe0eee2ef89f88663117c96c88530d8e178c0c2817308b206fc3fc8fbf0e4a187c3e387c50fd21d8c8ff80e10f1a0cc45cd8b87094e12cca198a41283e19cc64886cb01de15c4973940c86631c94198917d258e12fa198cea311e20cc42bc89f903d23242198cc7718e606062b8934482e71fd422f84590f8606fc0f286390232089c23a87f913ae29440c285e325b2214c42a88571d46212c43d88f1077631fc0b98c9f28a2160c9a288e50ae2141ca2a918328462fc4073873306624acc05341738962060443085ed251605840b98cc326b206921ddc85b12863a8c4788855109622fc2f181850ff21fd42ca857900f248940d2860128a205844fc94550776486c2d285bb094e468427787330b5e1fc21ddc4b70a1e4f2c0b08a5314a21df41dd8673182a4afc3cb93b6877712dc28793cb0b0a51349f583bb0e2e07542a049f98af203bc90c496fa53e1f8a22fc5950ff21fd422f8ae912e225bc575941f252a2b8c57280ef0ae24d1447888c925be4e6c2d8943088bf165408c81e50c72089c61481850bc627e4a2b86df08be30ce1ab8e7c88bf479c59286df0bf21fd461b89fd17ea117c61a88f1268a15c4619850f2796508c498873b096619cc1fa8799239d30d63fa8ea325be07b49ff8c3293f31fd42ca87f913f630f47df872513f2187c3f492df281e2e6c3b188d9288230d2614c5951c0e51643fa8c2928b71c946a54c29830a30a461b8579268a23c475192a9178951662d18e078fea16543fc89fb187a) (q (ReplayFast.packedGroup 6 0x23a47f882db1fd60a047fb87ab074d2fde0ac8d70966f19fc1e68fdd02ca136c1bf8ff11fda0b6c1cd8feb05023fdc3d586a717ee4ab20b2c3cd1fba3bec73b8f75050209a413e8ff71fca3fbc33b86a7166e3fcc34e8057097e16347ff8ffd0f5605941bf8ff11fda1f741cd87710c9a24868f7892082cb015c34e8fff1ffa1eac25f8e0d1f9605940d08aff09d63fd27ffc0570d3a12fc2c6859d07023f2c7f680330342056496a8d71107d2cde7ba83cd1fba0a047fb82691fca1a9c77d8e7700ba09f47f7803709d23fc459b8ffd07160e047e58fed034205647fcc07f1ae2207a59bc4e90cee1eac3ee84ad0d863f2c483837f11de2cdc7f64efb9df63dd67f582db1fe13bee1e6827f1fb93be67ee8fe3059e3f8270bce17079b0b841e64e179ff20b1c80e4d998d4e50926adc04b263935563c387b29aa719f435084eb0d82241c42f92a49aa31b0c9b2807e97ef4f9c361490b8306385a116c22d12162fdc16c82c31fe12fde77e82c11df1242e1168feb1df60b348014655a84e1b12150c6690e6108b611682a128460b045fb42a1845a3fac7ee82d31fe108b615e9459009e1a5c07281c5045a0a847f98d9923f90a8615e804f01ca0714150838b03b90a861168ffd057a013c07280ab1eea3faca2c91bb22ee0a847f6837f06f23f2c70b8fef0b22256c19b81211cee0a1c7fb87b30f5a2fa2150cffd0d0a353c6a880b1038a1a5c15e875705421cc437a86248543353c6a881c50d2e1f440ee9167070a49e47f7869f0d9a47ec7fb91f912160572116c2bd009e0394a2c8697237645dca2e818306fe0e2c1c2933f202e08b41608d551aa6402c7ff900122ce100437a87310f9248b424d87a909063082116c49d045a1a5c15e90031ab2356c807900d2042459c3ab86850dea1cc43e887c9245a49e424d869f090e1ea48fd8c2112420a8432a545d857a013ca2e80e4a02f401c1609016a8bb07140ee5459a8b251747fc82c12039517616d82c51fe151667f59009059e400a376c59100821bb2a2bc20b24994a5e4658853252d02fe2fc80bea38b17e43ce83e32389515603c856f026106560ca85d2874b1e5c44888e3074a130c12986b8a8a713142b785549c3b142470e545181564c8a469c7c5258916963c681830b4a48dc46987e90a764a7a9f0c177280206bc022808927c14ffe3c38164a5e71b94a1952818e6e1fc28f8c0ed03d711840f551eba66615dc97951b9838e47ac96d502980f248e42438136881f08149ff41b189521c2481440d583b20c12066d281081d02362df91b8810b17f406680d503620214046816d031a47c20d8c1b1036d51363ac8624a883115c39b87c30fe150ce2fc8502877308dc11983b895cb19ec57254318c9e096aa17d0c321220c747db542d840a45faa12c25927ce1afa9a8c44d030a4d4274ed0d309d23a72835c4e920d5508e7f59003058e3f7aa10c72725b5507e2b99344a8231fd455952d381c647fa0c8c19125a5503e8e086f90f760ae290dc7831359124610c8490885708dc11a842a9db7063c90d4d9b82ee366a5dcc66906ed2e865d080c896f313a406249898382262c4c4918e96ef0b448174b75977a2cac2288bb8934f269c5ba49a9838e106c8da49a7a81e269c5bc87f7001d269e9728b770bea26a44d3928c88d311a476d540fa5ca3aa45bb52e5a49a0884928c7fb001d206e03c881a9b1f24d42ef862925c9347668e934f1b1e427a68ed04520c60b1481a449183260fa49288d1d0b7a12429f0d18f1db14536232846706ed35963d687a92299340e8e587e895631cec94d47af898a15bc07787ae955f07dc68144ad806619e42748591095a509c361420f831e083c6b24aad840e040c7044a9388ca082424a495d842a49324add3e11526256c4348aac92b74f84549895d12b61fd43fc8ab1268e2aba3e0c2451ad24ba432b8d94881f1f04218840ea7c34f843fe8aaca5cb4b9431e540d8e4e352a9f0d40d0ff64f84557540d8fee2ac2a05d1e10ce54fae2fa91b984163a4a6f1c21927e24fac6f180d123714ffe0c793eb82ee0fc48f841a783120f2c0d353e192ba256c2fa928ca2d717142db916aa78f45f495f93cb27871c843394b998bbe13142b68b990c794ede3c2868b0f650cfe19f888110da3ab2459c68511654ea634784be924f147c27384aa9167164448488b30ee11bb63ab8159124d0ab637682aca7331ca42a25359a6b24e645f68801179d4e6640187ff17a14d665f88bef100a2f4a003c00715294c96622856f18ad4bae5b392e78fe62da296fcb1b0fe62c624ebc7f913ad447e3fc87f31569446688f911905ca0b3c78052d582b205a2959c687007e0902952c67d048135c61cd8d70a48b08749228d46a52b062c0f652398bce48e293fc6290aee21d2099c33702654956031937ea4772314363852aa437081c8bf521982fe037c0f0520382b2059a280c4cf0a0146ee014801b01c945de013801901c945a634c92d69e0f007c01281109d231fd45b54e07816a0aea6e0d3a90269365614d829300ce099a6b8d1ef2402193432783649987383c3d48e508a5712a430392a50a55324e28792b29923016c018811b00f9101e33b86a7080d2fde7f082bf1fe12fae5fb8bea990308240e08d9898f31c0415c48458f0621125b6c63703822db263ac21907be495261bc79b0f32) (ReplayFast.packedGroup 6 0x76e0c29318810746c44d8891b0ffa076c4ac8977010628da51cc6310b0612a42ec8da3088b230c46c85290faa164a041c0830fee265a041c7c30a1206fc31684ed10a611149f289e712c20f943ce926f013230a435d8a1d0ec6020a51bc7fd145a1fdc5c38a4e93631ff40ed840f136128d6a0680e8944f1fdc52749b1a7d625da48dc7fd133e076c6c1896c83b71ff40ed44998b4628fa0edc1db27d61fdc52789b1143a067c00d80230932258404f807912c2256433580290cca008c4e9873f02221cdc0788e7289330fec4ac866b00521994103891b09320ae44e9873f053e1cdc7fd4a1b91824fe20edc1db12b127ce25093cd13e62e8c51549f393e634fc504c4a1279a2e8c4ad49f392b200a401181190ae203bc049810f1ef111b62b48efa83b71ff43fb84430f860fec0ed8b7d037e214c8d88a4f132e1e0c3f48725261e28b20edc19f08ea128400d8023134a267c9e685f503b62e1c8c2899b1296027c4c9898f00f212a4763927108d9265e2508a4f279a28fa4bac4a1094a14f24acc997141225643fe8a3692b32c7c4ba89971412128400d80230c661fec3fb8a39147a19148c291a3170e329c9e689591436027c1058a2713e628d403c844309523b1c4dc846c9ccb01e47324b1f963e265c3fe8a089ffb18cc6534997932e21a451b4997932e1fe451c4b1f9b0628da4f2c1112859265e9288a350cde00ac1f58ea9146e48b451e878324b627cc7fe89e506ee0e440bb89750312494c4cb8209163d494e22981bf17453ff69168a3d0f061f8c30a925b13e60fac6a389591d5228dc9288a35039623e4938899712ea17e40df8459030a3ff450d4e179c2e3be2916cea924592e8e5d181e896470844591525189424f3451e87871a5e48b63fa8a369b9b1e7431b819b1b9948a630d86150ba5444637c84c09b83370431e4f8f9f2e1eb47c74b11830a2c42877d0ef0f5244427a9cf530f5a3db2879c7ad21e538be3918e2ea41f124c24d814123f307dc91a50298156494c9bf4551898a12a428493f924d21542805c2091a193f2e4ca8bed0fe62fba681c3e709352ed6370874a975b0f9c6a349958fea26525d2c7f513b108ae11586a912052e76394874e963f1e0c58f87b296ff0a445bf829a964707343e4846503fe125421284271a064de2469c77b11a526e63ce83e313712b263ce86e107c61ee2535c207254505f60be93fe93830fbc14c49bd8952483a4dcc5f5195d269e3c3934c8883063ca1640e988824b9407444f180f217940c284f10f5a26ca074c44101d2082c92684408427084c8d1454f8f2e11742a740e99372110459180e9136e2eb2279c5e7245103a6220900b176a46142c68d83159203a49658ba481d311048059185173a3f2c5358079030a17644de89c10c7218b42548575134e214c42a88570d8e22fc425883b0c0e164c27980772052058c33c80e909de132426392f4934f4aa44d35167898a4d42805c44110d2003a7e5c645088126ce077856f098a06144d992389f8345d491c43159f820c2c18a90ce9f833f041848f969623179c03c84f094db08cc1188292937f160c2da49b9a36211022e6c1f70225111e2e687992581020e2ec84a90ace131404144418932111c10c8440888f402c4dc444194da12644dc844708821e0c4df8fcb27c111065368441093126e64dd89b90932111c9f08b11088e003c93989bb137248b45364b11843212621ddc0ef07764e6c58850218f361b243dc4cff8f361e6480d4a6d893229b467f800f04322b2a80dc753265a1d4280bc6df017d40361ab9301135e1b843cd838b1b293ffe10e849a8933126467f8a6d001e168c0538aca8933403424c800f137626e47ff500d8932402e3fe800e9fff49cc223922c893311d47ff84471a110d6e1ad821109313ffe2d280a69ffb15e40f445ad8c5216b27fcd35b11992b9601b8ae49fef17bc3dc4ff580f21314078856f026e49942aa4ff382ee38527f7d07f1f420c7484f4fed8952117a7e6c0550975340e1be8d029f971fe44e14f75a47e4db423949bf9f9a26fa6afc04d03b9111e1eb8446976b1fdc3fd8bb4888f3dd46c184468e1f1494387444787de111c1f39250970313bc2538d5e888f111c1f3800f0fee2ed2223c3e7001e1fec7ba83e7001e3f2c5c08ac9088e3fb43f28623230a2e746f78bad1592191453587e9259a01e41c49313174a078425492b51d8d3fb67ba9185173a37bc5d683e7001e3f2c39293bd174a12a43228a6b226201e42428ec70512440a7bac3e71ee93f2e1f38fca9f9b1fe44dc4fcb9eea0f5ca2b84709eeb0fbc939800e99ff1fdc67f4efb8c5218f273bc05b09d201f49b286c48727476c3e7875f0725383626a8112879b157c39f4165879a05943838ef8966f1a3c96b48ef8d4e017c18e942482cb23bc0b282c5059e400c807827f050209a473d901b1fce1a9c02e901909d6101c482890d23de209412d839b201a0dfc7e68909834200cc03f48ef82ca0b1416783cd0e0e3be413e9002875301441d492c2904f23bc8fd43a7808224220b2c3cd1fba059473b827f1ee905964138fef079a3f740b284db074e3ff41c583811f963fc47f6803303420b6c0ac8feb04d23f9402e8ff8904f0f347ee827d1ee90e9e1e68fdd074e3f941348f74874f19fc1e68fdd02ca136c02e8b371f9600cc0d0807f104e)))) (q (q (ReplayFast.packedGroup 6 0x14ac4d582b90ffa27b40c78971013e01e40498637038208240b28d250e4a39fa049c02b12a225640148023021e261c07780931cd1063e4ac802b12a215c4250802900460fdc0c78b710432043c4c389f517aa03bc1dd862711f23ddc775839f13b506c607b81ea83031ff43d74099830234fc04c4181946200ac4fd80990362292c0c0821d1aae0014653418192b215a401589fb030226844ac80290046275408b80f71ef106c651884a10cd619743198ca71c02087c6b68a530c86270c3988a210362290a04cc099041e08844b289590cd600a4332802313aa044439f80f126bd083e04c8633005627ec6538a530fee284a0c0c637041d026604c89a10c6e292c015820f13f5026604c8959005627ec014802303ca043c4b2897b1496079c399818083cf061407785710b52079a0c0c96501de0604698820f994e27ca04cc96512b2128404c89a11b06292c2b88b7114864d144788a4503031cdc4ea4099805627ec01480230132292c088820e813300ac4fd8d790ffa284a015c223005625642aa8b1f137e02644bd89bb1496178c96c8ea311e211b45c38a308133128469e8a4b013211444f483df16e2350452189650c4e175c0c044519a7a292c0df84a108a2062c0f48b71148526fe111802b137e268258fc223005626ec52589f38fea294a4ddc8690aa902662b8856d12ca026451042238aaa1fe411189bb10d225da4ddc55510d227cc3fc89590f264b6442d89432882274a111c5551a7a27cc0f289590052008c111810f163e1fe407784590f8634f410c84a116e206fc1fd866b005228fc5cc8a2d0a560ae44dd8b9b17471fcc5274b9b8e4a05947bd4b9981de14242b584ed252d088e1118554963f1fe44b049f3937e15544f98a3d148f1fe44cf4a3d87ce4852504c7f3134927ce1ab855493cb1fcc66049bfa01615524c4d0c1214a0b4c81c487581e226022aac989005621d48c2855492ff0f1c91c45558aaa25fc4df86450c660fec25084a50b0e27945c3853f249a075469249e5805627946c187fb12f52796015895928ae1fec2628a3112ca26842b3849893c31c9c07449bf805628844c4c7fb0aa9260e06e939892ff155401587fb10eb1a3452545558aaa2554015868d0c8a283a321c5eb1ac115560158a1307f6256400d858700461c14319802f140217942b78643131626242aa820b1a4a14ac3938e9314061fa40ef85eb0ec602f45058815262d190e2b784f11b0625ca2aac00f140218cc08c84a10036161c0148023131626241058d251d262e1c32185eb140603944b9809f102a0304732452b894212940719412805f128425185f3005d12660df81851be5020e0788552805714ac01589590932020c2aa887491cb05cc4d2487587f62ebc4bf85e310ea168c4d28a470c4e060243ac66b0cde1f3c5b645558fea1262041c499010615543d7c7f5142d1556041855528b6280a2aac9590a56126404184a10aaa1fd450b93cd14161e0ca0687e9001e1c1c0608b3c8aab0fac4ac852b093200ac5d787af0f661aec36f88110c5215c42f1887511ea22fc3fa8a250aaa499a3d7c02b0a56256424c8baf0c521e1c3d787f5144a155452384a9173120463fa897e8f5f25642958499175e1ebc33586650dbe0d5c39f874a8f5f0fac28d87c30cd6197439883510936124c21f85a7041228da2aac97f00f2289224cc0832362283c1f58499149e15363c189ae893346c424c8083141e00ac4bb85a31a86402c01591b112ee020c507852b12b2267c0df8459030a4f942a689e723ce28743d787ed0bd9126631784988a5700ac8d8808312b214ac507897312aa178c472898b0aaa277c0c487971316283c4ac801b0046081c4c48a6b14062c9450c84a10a1218a43fa8a17279a282c2c18b251402131491d88108aab283c2f1819b1b9a17e450084c50ada081c8bf80e713921cdc2aa8d3f1192280c4a7c8f108d9239601580830a5625cc8d888e5141d14ae295888f1299251e318862d132d15363cb818508b206fc3e192d910a6216c4a187f10a9a168c6a189bf147d23960c28459037e07944ac85e30fea49f475188f108da27cc4b48d3f146514ae295888f87d6351a295c52b111e252a295d1b112c200ac4a38457037e0614295488f84122b2a295ca0909231fd44b4420d81d2080667b9118831f063c248402b841a08040bb821907ee0fec015866f07320ddc0d7838d04fe126a248c02900462792106c2010a5646c404189590052008c4aa820d1316063c4f2420d941e15c425081bf031611440f48b711415080629585fd2362020c1fd89590052008c1008a0f12aa277c47c8dcd194a262c08787c317aa169c0b98a02840314ac8d88201273e279c4a789590ae210fc1fb801b005600a40118ccb13c20eec4c1820d201a223a100c52b2362256400d802b0052008c24889e7129e15c4665820113c2260c22c83ba840300a4011820d031e044410045a78c5214242b881bf01de4a5c97085a711c914ae8d8808312b2246c295499b8942006c01580290046266c9e68d9e946f006c015802900461fd46cf491b87ee3502295c52b123526c6507856d27de282a295ca0f0ada12846558a17279a282c31382171a7e280c40a85091362230c46c85290c5614ac383876324ed26c625093cd1416160c4648d5d01ce3b6c4c587c3037e2e6a48dc0991401) (ReplayFast.packedGroup 6 0x26866c981612725266e8f48b88932731143fc8c46931f15d42b98ab2930f31fc4018c7a90f305140fb85b3091a2abc237847110f2261c113863f0b7616f42df8dbd06d20efc9f180ab016a02dc8d7855d0d6e09a48cc838f0d260d34106498783ee1234238846f06d207dc246846f08e225ec10d896924de26063fe87fb0fee32824bdc1c70f924b6c8e5842890f312340fb887892d307dc246827512d211bc238863f0b7a16fc1b4828b077d25b63fb8ab692d307dc0a28aaf091a1d1c3a289691bf625b430f862108de089c93691971a5525c62bb859f026925b60fb848d028a089c3a28aaf09aa02ac936846e92d3143c26a80ab0a81259662484a918c1253600f80250219009e00e8027005202ac257473590be00d41db466fa7ee199620d8cf48cbb371479d4223a7d203b4a154215842a274c111821513a62e9432e894d09422e1c4e6866513aa4f3459289cf139612a410e90268ccb08543fc89d28cbb08544e9866b0cde199432e89650e6a2e1c4e6857313962c943fc89d492cb08543fa89d2929b2534112821513a61284335866f0cca19743fa87f90e6a27545c393cd164a27344e789cb0aee489a112c2090b6508568d8924d13aa08543fd89c8842b089410a85b292b313a476b48b3808222ca4abc47916e90fde02183f692a300c453241a78bd2069a109c6310425253e05a91f88ddb1a1437640998bce02624a5c465272d249e34089268c8700a432142ab858a0aaa4a3c629128d0fa61f48ff2832308140c849398276492a28ac51515610e9e34283a68b6712942d945ab833a16aa45ec619117923de05d93b28e0702ec38148e586720cdc0074875869238b21dcc3b923c52086009920490130b8440448118c522c9a3d7c5a5259501de2ee80768ed3161c69247058c5a24e2321c027264d037606e93fa8b67511c01545ab811636d22d4c79b0d624f6a066c4550199167e41b883b1d4623dc2d5456997d6155618280e88a574df41db4491834201fa228c0a517410fde344882104510f7e235900b08e50eee02882a90a764e2498e42ab861602a4155439fa0aa1e9c82c435b8cb2005415c42138ad63872108c21121320c647c5421186260c447e4420f85ba083c18983111ddd083e78d83191dc507fe78b8f4306563b9a0c7d08522260cac7d540eb81d63fa41868fe481d70c4c1838ffa81272d445a58769169d023604b92ee8057023404987f910d200ac5d18092813315bc99c408d8056024c0ff820e805f5084074402b805e07fc015808d03ca024c4ac80290046026408780eb22ca1fe451640eb8132329c3fc896101de15ac69440998f464914382402f9ffa00ae049802b005e1fe44fb402f8c8a00bc0468093005625646c189ef12a215bc2788970811b024c015808d01321fec4f64099813200ac0c7808d12ba27da046c18f013218dc049808d194e2e8a046c099011a02640e680eb012607fc105916f041f1fcc50b41ff8ff6024a0f5c59f071616820c7c7f9012502660498a470c6600ac4c38093194e2822049c09323620262075c633094a161c651409383fe024c0758a0f005627dc0f587bf031e267c4ac820f087e118c4e989e701ee062c3cb91bd0fe1083e04980eb141e07fc0c7899f12b219ac014866500464dac087896101de274c39f84611f8507fe04989590e6e274a0f5c0990126293c015925b13ed03ae049802b13ee289c0758ca6831f063c04c93eb0126283c1048093005627dc23281cd03d600a4011811103fd07ae04980990056063c10989f706b6283a0c7c09927d600ac049863713ee329c513409392b2026404981eb031e0844015839f164a27bc107873713890e7e04c809303d6063c108895907761fd43fe8737073d0eee3fe895907760d6e23283f506b50eee31c84a103024f345928a01126a23244d8439f93922c8c4ec4211805627c44ac866b0cca1ff4501873f139a1cdc10884651d6a40944e6845d13c5063e0f58093013200ac4ac8b2514320e7c0c787371301063e4ac8099012607ac5928a19111e1ff40c789c8873f2c941cf83bb07be0fdc6c787f5248a28ca1fbcb25031e272a1efc3df0ffa28021efcd8f0ffa280a1ddcb251326363c4c7439f93e227bc107c5df126a23244a741eb812602644ac81eb041e0e7c2b8866b0cde199432e87f5134a063c39a439f804600a408781eb0056256425093cd0ae22c941cf80ef1f8a34a465389f113ea12a44f7439f8fa212844c989871336263c2548e3b194d083e04c83bb041e0e7a1ddc099073e18dc6538180873f1fd401589ff0ffa2ebc4f6420f8052008c232820902224dca0f5c02b12a207ac31b8ca7092107ae4ab89590ad2252c4a6818f81ee1cdc23085a90b65024e04c8d3f0126063c3fa916512d1063e04c8093031e083c2ca809303d6459451b420f92b207ac10780231a7e00a40878665012619ac39f8f7d0fea1cdc8b289d884471ff44e4420f81de21d20f5c093094a161c6b38d790301063e04c818f012634fc4ac84a50b0e00a401188111ace329c087896d0b2a2f520c7c099012612942c3818f1ace06041f58a92831f008c69f8029021e2564049801b164a027c0c781eb01de2f547348ca700f21fd451241eb931e01e46548ca7146d063e69f80930c72089c23a91650fea2392049cd3f0056254400d866b0b0e00a40118b2513de)) (q (ReplayFast.packedGroup 6 0x17403e84db09ce4ea46db42ff996236ec01a821b10ca22d419980c7047216142e085b71b860bfc4938db70d1e014425f80e31b49061e35386c081030c4c067405b825a00d433e84eb00b61b04362857d00fa02042bf86a10d4a1a8c2f48509030e238c46685568437031c15e83b68197167c10d40c79b5e03a419e80cb0ec6031c0538dad0fae2724341861b0fc6170c2db83fd13020a2c3d843fd8b3e170c2db8c670e8e1ec219ec0cb0ec6031c0538dad0c3a186c2db848f091236cc21387e31d2636bc3eb85890b160f541f583771b560ff466340cb818e029c6d684350c3618740538dad1b960cf41be84291b5e031c2c485870b0a17042e185b70d0636ec3a387431b7e03a416f8ce5055236dc27d84e501961a1c392917724ea09c435c4687948231f4622842f18491a0e2db863e886b123c6a7433d81d227246d740cb8296353a063cda71b5e0b4c07440a78472032c6c382331b5e1a1c6d3848105a6031c358868310c6217c44c887f086a0cf40538d150632371c4a887118b12161c345932a814f36bc6d384810b0a1c441cc827b079e32c40cf81a11a6a353c0ec82fb014d10d66a78da7105e34540368daf090210d2417c12104f632c221ac6b104ce09ec1cc8cb1079e049c0d0843519c91a0e3438da71b5e0b4c1db823d105e1a0c6e140c78d0e369c6d782d30472031c4a8c2fd01d1031e41780c71a9d20be2c28043007636dc1548ce4818f032c6c389511962019c3438da71b5e0b4c6df867d047a219441782330b0e16142c589bf0096501c154802d1b76146c67280a10256031a4dfc95119621a1c6d38daf05a636fc11c8db7137e0bec07449bf8196361c03386871b4e36bc169867d047a218c44c8045028e076469a89bf09b6027c0cf8362937f1a1c6d38daf05a619f411e8865116a032c6c382330b12161c66c83a71b8e372c35b932c92a31a1c1e2823900e60a6a343c6871b8e36bc3a189c911070d3407446878196361c1398275196236fc01a867d0d42220a329c4eb1b75016e02d812100f910d60ec8d3487a70bfc07443638f5a121c1e940cb86c616143298865104a032c34486830d0e19f46db8dc31b9636fc15493c919ca32c401d805d13c601f403d84db0342167469a40cb86c6032c21a81451a9d10d632989cd073636ac2c483990b160ddc6d783fb10c6229c21a40cb8ca627341cd8dab0b120e642c583771b5e0fec43188a7019610d66d3848105a610d2065c9510ca6032c6db8043139d254668a805f12a2339465889bf024636ea4dfc9bf13b127366d78d4f12a233943298863113221748f78483079e076469a89cd034232c44e98d1500be4ab412a8dbf06220a346d349518ca6218c44c8daf13b6372c4a8839909061ea41e8495192a20d8c329885d23de218c6d782390b16162416f89d51b560ddc1fd88a713dd276e11c83630ca621748f789511b5e0b7c4ea8dab017a276a4f7c4830869276e30e838303c127561cd89d51a6a02f430e858503be05dc4ed82fb1b4e120405349db828a345402f828d255a36fa4eac0bd0c3a4d4a4a8c653019636dc0218865104a0d8c658805d13c601f465884e71b75032e43388e910ca209441783630b0a2754672803b12a236bc16f89db196201744f1807d09b612ec28d80ca93b716149e48dbf0d4e276c4f4c4db0d81276e30c858513b5278e08d89e292a30d8c0258055196234d402e81a1137e25444f1c1271a2a353c0a28da693b74bec25d49d590ce23a443288250b0a01444ea8dbf27924ea465884db006a017424889d98c8e34d24eac58500a21a9c36086bf09b61eac9828dca8ca727542c2865286c716141b1886b10be2764329c6890d0636dc6e182a919ca194c16f8dae93b30d8c435885f13ab090401f803b1a6a3394323c1d91a9d0d8e6d9839d0b0a0d8c900885d13aa4ab412d8dbf0c8e090402180351b6e4f2465849d58b0a000402e8241254a32c43448dbf279236da1b1cdaf1b660e742e183c50b8a094c1e0861d0c3616242c5842706ee36ac1fe836106c60024a1849d3808a161c2c580ab2661273e1468dbf0cfa1a9c441d2a510ce23a444149cd878a38524e5c9c91afe0b3c6b549c985c20b1c6e149c59a76068465e49c38b6e44724dfc0350342333c12048ab8d523ab439cc8ab0e7126ee5fb881e81f7152c7568871106a03ea4d8c2c11eb926ae4d589b11e3a0b3c79b49b185ca0b4484f49ab9e8242a416690fc9343268416a82dd058640f24d0c9a11e1e0afc79649a1858a0b5c780452b8d4200d4275852a8193241448391ef10564ab400080c89337149c71c497b8a4a38fa4b8c5850c4925a601180290219167e3d189810ff2167a43cc5d92491086e4c0821a8be302d49f1421b9976319a0a2c48d028a0ccc0fb843f01ce21e410d8227236218fc2f985f1169e2a5c57b8c4700f206140f6885510ae212c41d84f3025e058405e939308dd17c60fb848d10f211bc23885f112d207dc246846f028a086c113863f0be621e419980e70fe62a645e98af91892061403c92a910aa215c425883b09e604bc0b080bd272525a63f98b508b3f1fcc632421b843621e424680e7087e07dc1998145155e37ec4b4846f08e249bc2cf87f90fe631942f8c36912f5167e5a78a970436318c2ca8c51133625c42bb8763017a167c09b80731342317c6e485f11705) (q (ReplayFast.packedGroup 6 0x40dc1688f0892270b8c1658f24915f3d8c83482c921a1229e85d87a7216d22669da92ae912f170c37e921e912b26bc1ab8cff0f71224e2f388bf10962e5c27748658d0200f4255482f816a044240fc7450a051dc6225844d16591c4e13f91d30502140a388c2c9059a35d2376c03126051a9609f937e8d4717bc25f44b58fea2cd21a0c5f909f90aae162812106160aac25a83408d0f187c9a08e928bc336342f085d70bba2c6233fcec50faa3b02329c5ed263d0f0613083c08c9f0d4c074464780be1a9c18894248b3f0c7419290948b0f41fc19590fe8b030bec2bfd34b01d115f617e8d1d01d1155e68f802a8973143c964929286b712ec1ad84b886cb0d944cd8e4682cf0c4c0b344ad85ba3882244c4891c9512466a28e570b2238fa244ce570f56384210dc3130435120617780e8886f1f7472844358c3216142a080f2885f08d42c485870df21a5c33943fd878a1eb466143cf8b12161c99d43a78b0a17042db9407277a012c28143658a4225ea0dec3ad0379086e1cd81678d52095a02dc25101d100663ee8cbc801f003c32383fc801f0ff46d7805b1b4e00646b5861d0c36161469a8167001e1204219842f1b5a0de41c384291b961f746e182f905522e142c88db6801f059c1b28d3507fa36bc02d8da7003235ac30e861b0b0a091400782db0862370c1548db704360de41c384291b96164460e421b9b5e059c1b280191ad6091400784311a6a187430d85c50b6e36b410d8dbf050e32c40da81a109120f3c56f421b87fa161402d8da71b5e0d9400c8d6b048a003c16d8dc3055236dc118867b0436274c1368d151b0e1a9c19e887311d227a402d8da7003235ac11883fd13a634541368d87067a21ac45785851b5e0d94122800f05b6370c1548db7074e13946dd43a787fa161402d8da71b5e0d9400c8d6b048a003c16d8dc3055236dc0b384311a6a187430d8c17074e0f3e21483811b95086e35d8dad1a6a17142db8cb1036a050c0d0865315d9059e1b28daf00b6369c00c8d6b02ce370c16d821b1a6a059c6e1805b1b4e36bc16d80191ad60de46d583871b9603a41fe8019086a35aa0b3cd3507fa00646b58585055236dc0b38379070e36ac3768dca82cf00646b583651b5e016c6d385c30b8a36b424083cf070236ac0b3828704da36fc6c383bf07362ff43c187ad17f5059e69a80191ad60f3c1c08dab02b20d941fe8daf00b6369c6d684810b0a0aa46db80410b8a16dc65881b503422be43c1816715ee20fc3d68bf71b7e09bc6c343cf9b5e016c6d38dad09020ff42c282a91b6e0d9469a85c50b6e372c25685910d0a2bcc21b81b486cb34d400c8d6b0c3616142e285b708ea0f9c6d683650702372c24884ad079e36dc2c88685086e06d43f18b16886f0ff402d8da7003235ac11889d3050e09b468a8dbf1b0e1eac19e89210ee10f3e00c8d6b0702372c1fe8daf00b6369c2c485850b1603cc154851b1b860b6c33f87131226245444b88a7086e0fec1bb8399079d12b66e58dad07fa016c6d380191ad608c430d85850b8616dc0d08cb11a9e274c0a38d15095a36dc15493c90fce36fc3db8dbb0f56049455b44ad9b96016c6d380191ad608c41fe81a11962274c68a8d4f028e16142c8895b024a36ea248cdcb09131f5c6d743659a6a36ac1b283e71b5a11d41fe805b1b4e00646b58231034232c44e9826d050e34546c38dbf07360cf443788990f5a0f421b2cd351b5605641f38dad08ea12246c3839b079e224c44a91ef240221041b292030c9e000412d44899b5634d41f38dad00b6369c00c8d6b04da09bc6588dbf0066480c40c889b06c510d62c286ed1b6e038c07943fd80b6369c6d78ce505b200646b582ff848a03a210dcdad0902091400741b78b8a16dc0da81d9036d050e2e085b70a05031e05e80a680b7016c65880191ad6031c1c58d35006609a413e82811b0e36b46df805d0d4e050c6db84e90922207c8f7825b07360e046d5414380ba00646b5838b1a6a00cc2c291d309b60e0424889bb1b55031e02d80191ad616142e085b71b96031c134827d0502361c6d68dbf0cf21eac0a1850323a5050e6df86a71962017400c8d6b1b6e13a4361890523de096c1cd837f1b55031e00c8d6b018e09f46d640c780b632c469a8033003235ac2c281a104d20a046c38dbf00ba1a9c33c87ab095a36dc8e984db1aa1029e30e81e080b7006413f8d6a8033029c6d680190512016c69a80c70472191c17d405b8032029c6d68289014e36b400c81431a2a00fc02d8dbf1b4e086c42e91ef05fe0cf63538c0c828700fc02d8dbf0032031c0538dad0472050c6a781ad067a086c43388e905f601144e98b8d0466136c03e8d86867b029c6d6828900310bfe13b8d868287050c09d82fa830f012ca03407d8cfa061a02dc019014e0a3c6d6401980b600646d380a7051636b202dcdbf1b7601f465880350436219c47480191b4e031c0538dad0252339417b8dc3080e016a03eccb1006a086c43288250032369c0538dad1b7613ac03e805d00b709c46c34019996200d40538dad0436217443391ef11d236ec00c8dc70102361c13c8dbf0cfa13ac66a4019996236ec09680350436217c43f886711d2219446b8825018e0af42c080191b7e13ac02d86c5100a0d1a00cccb11b7604b401a821b10ca20942c286ab05fe1c4411980191b0e) (ReplayFast.packedGroup 6 0x36ee11a919918f136de0d092029b6b49e43f24db3815e06e26d8cfdb03b24072233c467092536be37f8dad85d24cba6d5c1f71271217e91b80f2800319f4353807d120a241c8f7885f04b200048b143f78a3e0fda6d4d2db13e9324664893650d81369e17380b50371368e173832c974300f45d084aa818b1394290867b01892de633b852716f1367e34a92d69b1f0e7495640d5882611c41eb824501aa50fa6c6d3f316892cb61e38b2c9b0f01140f04d7d8d8e21e262ecc4f18ba12a46224d79a3de477a6b6c2bd01c9208e6b6882301da03dc5484d6d94ba2d240788b2a9ad71be430087bb0575359e02292c2976330e45d88bec9ac3113422c8c189abb06fc98a4d3580f2179c45f884b1a69355e0b2901c9aa3144415b4d4f9e96414416490b2994b40746528fe09a87011471542a18cb60a826a0d0651ebe0b248634d3d80f23b5269ad2b709e534c6078895c9a5343a416a905087831e841e04d27a03e0c7c7f84bf798fa131464b424984922fda692c381146d347e861913506364242083c02b020e273268ecea502363e8268ad3ab1eb50cd619a833b14f1176e2ed8ff9126933fe3b18e48845708ac4394ba7974e03a2673cce710ad33de39492d299eb18a48f5494f941235f2013c015004d219629388648ec31f2c3b049278282253a45ec037124d190e00e86428c27184c45e4cf38a1e4f1a4fcc1c713f121d61f3887499d702d490744478f36111a042c21701090cfe188833e893315ac24c4b118f9a46e2455c56f1621152e2a5832b115507460e88513245d339e467895c99b30c1417d871905752d7ea248b3301e22d7a0e4c36f039127563fb8b1c8f3f1cdc3cf495d8a12336243ec22d01d110ae215887d0dae2752251c4a3094a25725d8c29f1761097e89490b3064a3eba0cec19d04be0efa672c5ef0f6133662b39240994f1ff46534ccfa41a26b2665cf0722e1331e8cc940a99871e6c90f919923c129463fb8a51193923fe3ce83db11fd330639480e88aa317642b3855099771c9c59f834d1ca532c628a93cb27692036406838e995717ec9ee4ca9a43e4fb23ccc79b0f3238ba653c7f716d132961718efc99471fdc55a4ba5869a2e92644c7f70ffa32324c1c98301d1321e3b183c5135d32163b189ac98d317e44984c6187c626ba614c7f7185131362258443178130ce3fb87fd182530a63fe8b1a901b20341c64c0d84c20a4a5fdc4c50ace232473a4bf78cae1b5c6ca480390062aca5d3c34d174d11b6479846c97cf3e8490e909e8b0f161c7d046478cf6191a4ffcbe7201d244e17e89fe87a7244c1e94be7890e400a5eec69f1a4e08f25ead3c10af92ebe88b9089074244825d3c7230dae1d4a202c4050ff61ff464d479f81e2514a1dec79f07792e9637082451b292e8e98d8ac327c92e6e267873e9733215c41d8130972f187c31084249713187c3f14b858dc630ca5accba7258e26ea4a8c7530a7a25442a0440d86ba103229fc61f0a7d2c169a191f094571c5c9e14a298dfe1ad439f495d8aca00aa3f0c7e10f6521f614c887d052911264ae8449190a1fe43fa8c87191228ac514934692bb2c1462648958dc22252278c56f09e111264ae8b59089221a4626495d970a25743fd8c4c960b2c145ac87fb0ffa321c9f58c84960b11243fe8c84889311248d88c86889311246c18b0488932f74224880519091126224864512b603b48bc8079230a31a25c2d3eb190d2dde5bb8b8520c20b947864b8585c20b8c7ad4b779ed641c416f914896eb475c0f54b438fc6032a596c7f716351dce3b987e8964f42cc18e8fae96472f9c57a4b1f94a23172558c7fd0ff62fb2512ca150fea2832510c7fd0ff629224c4c98914420b4c16a8f6094434eec8804989a0ce413c16c8f12868b26241a282c714410d16512905e867b0c441a2833c955f00d402e86a726cd2a4e75282c71d2929962dd85bd0d71291e86383191f21290e7798e6103423cd251bc7c9085128ce01b8e76939b12944e64a31a1ee3cec16690a2822f1cf408b4a278f5a42ca512c98905824122510d0c1057e43e250cca1314320b1c1698fea94333f7c1608fdc94273f847f882bf2005282625184a50aba00aa4ffc0e913f734744fd89ff05820b6c81e49ffa09a0b3c81749fb9a3a4d3c1708dea935726ac07442dd85ba27ec79a82db1ea127ee17282d921e10b768748f4b05ba449a4fac0af101e27ce63c87e493e30a0c24d49ef815e0ae24f4c55d13c70cb4381855e93b70fac5c749d9856e02e40ef49d58d9a19ca43cc62d10f1274e47e8bcb0fc9273e3a786ab0ea52736251855f005525ee4bd8eb708ae2cc24e4d34913923d8416190c893930b641608f30937f1b3493c49bb8c3e50724d8c9b11bb633ac1668da8936326c46d882d919cd26c616182c119e526ae4d589bb137e0b0c4d849bf9376431416c8f2c93770b6c16e82c51e452686188907a93371a4434b87529303059480a497b9d6e2d0a489c9a1122625ec1718b7692f73c0c1658f1c881b1f0c0df8459081a4b624abc1851f81254602893a892430ccc096812112cd236e1c6898503ba007c46d4915821246223b0c3710ec10fce2ae855f0e66039c0f787f0835f0fcc9d081ae9227268482690a905923d0223cc2b70e060ad40e88624889f11e44ab8913089e116c5a04913a8762ce2457c8af1226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f62be90929df7418416590c28e134c2c3844eef84462cd273eca9f0fea2a6a728cdc31f712b8e0298ae30e91376e8108266921f243c3844da9828a0772384c3190e124524760913f09d23cb44d0c7f713411c264b687091b51370e7c082cb1f2136d674b8ec3064a39ba157c2af0fee1ff45f74da99a3a2682693cd271fcd0ca66d48329212a0c6c8634da9a17a44e418f908a86530ca4191907a9a3b3cb42548a5098d70fbc14b4be59e320b8c81643039ebe0cac774420d860608325ead14520be0b8c7ac4525a716149428f8f568fff39945ea87fe8b3f167c84a907b064a3e22571c6e11179167e571859f063e3eea571d0c706563e4253acbdb14ea15c45ef496da0ba0b2c85f48d5a1820b2c82f48bd86ae032a458d14706563ed22bed02d059641ea211c7c511d611f2029c053044a1d3c3f28be50ea619143e288eb08fa515c2d9437383aa1bf428c40538ea608943a7805306e50f3e57187fb12d90dce8c294570c8a26dc87c863921fa0dcc14391d31d4a43dc45e86810a3e139c458842311aa048c2bd8fa10a8e044a1b9d1b10afa15a43aa80e31dde0f3c1b94b798146046c5bc4225844a1d4a5d0c527174126865208c7c8daf017c6cc42258dc20892346c9a1238a35ca2acd0f509260c6c135907e897b347479b43f782463e82112c0530e9e1a341fb87e5175a08921fbc7531bb2376c5f286ab0dae1b8c87c83f7050a0a1c7ff849b1d4a39941048123025216cc7d08f37022615640ea81d90e7636f4917944a87ef43f42be8569208a1bfc3aa8efb057a037c0718e65097a43dc28f83f717ab15e464587f319191ffe6358c6d0ffe31ba346c05321fa2f943a780cb0fd24b6c5ea87e50d361d4c06587c508fa43e42508b870d1a370c5164be5846208d42be4bd58afa1bfc5ea433585563942029c74f066a014a4b0c299092647e424d43358fca1fa468b833512c239245e1c69b04621f141c581dd25c604f44e6847c92c34b6c2be856901b227d219ac7e50f8a1fa419a91ff170e33dc6d4857d04621a6c23e8e7c866b1fa43c183351c9215a219ac3350fca089637d92db17aa1fa434d87c5044a1d4a2d3c7f917862f845f28b330b4e29ea112c231050a11f4112849a866b1f9437d92db17aa1fa419a91851b060e1c3f4869b04621f943e2824523764ad46da847d25050cd63f487e50df64b6c5ea869b27aa08c44b08db50d6e1cf4122833495632ac45384335a0520cd41858a7092c31a3410a8a0f067225827bec6ab0d6600427bdc0d901d13de68608307211d3dde15e82b49e8308c40ea87b30f721a6c44b824523752f8e8a1908f22762f5e33d8d989777089c6ab45ed94fa1fd453c44b5896a2b4c5dd8bd717c62cc43cb81890bda03bca2144b582e612d279dc33510162394157433581d21ff419a4f3194b61fd452b45018bf2140414190209e5b39cc2548b1e9e3744f47d993d32119328e40587fd1945014e78080529e1f0fac7ff4f0da43e19cc3d8858928993c1e4058b1f1ce615d499e41958c6e0652659c181149e1fdc6594f0385da1d52780c6e10ea539fe359873e9343350c9378d7280a7014c3a789a106024a4c6f9c6ff139e1cfa4d0c0530e9e268443480e301b639fa4d0c0cb230a273c4db8951116f143c288873e9007200c6f945198a3236f2185c30b1f220c1c7c4405380a639d445b8053147a39947e5833705fd0c2e18589a0855704b40938f5880a722dc3a7805306020aac3a943cd848a4b0a155c0cb0c8a0a1c1428e1d055636fc2438ae280a7014c1e64ae395321fcc54b43cd848a4e8a06ad3f70dfe18041e6405381961d4c32293d5038e0784029939104161bfc31982310d561a44143826f0c7e16cc91791990b7616fc8db88f70c26278c03880d5005a056c5cb48b78e9e22dc1f38ae29df702bc06c82b695c71d3c45b857d0ad202bc24d849303b22b8c1c64dbf9b7e3af40928e6e9ae70a4c35b8d94916f032c2be85691dde22dc3a983cf8c8a18cc05786ff046a0a3c36b8279079e26dca2b924d0c7e1e3c8d985b303aa07642dd85bf0eb2057c6b9862500e223dc01680df13c522de2b480cb1dde15f43a983738c8a02bc37f82350d560a3c36b827928ae493431f81d90b7616f42df85b30ce61d841ca837327ee0ae403888b69ddf46146c186451dde350e6a1829a9ddf26dc92681d925d1322649683be8633322418c4eeb8d1a283c3fd8a4a9dc7404c8d04edb8a863b162d191d29cff03a473283371f9539de0b987f916d539d61f38ffe9ce729046224e69818e33c218ccc530fea313a188c319212a0c447dd480b90162a62728ce630256002a4d5ce511cc604747374301860226aa732d11f28222ada728c121024e3ba2716ce2d163939263f4838b177d391e3dc85bb0d7138ee3d691269c7307dc113485190a249fa69dce271c32164469d4e1d809e02ac70e4e2d8fea2c6270ec24501c9200e4018ab7100a2ad2401c801100537ce54c8a970ffe2a52157c2af17a537ae036849b04120432155ceaf1f5e449c15590b2948f291c186830b1f75372e15e81b8924f44dc493901c89571a2402184ab284e01f26e4cead1f650c6618983191f1106b60d6901c9b8f038c0744d53a28a354c8a44dc589b612f259bc4db09ce2cdc89f4dc38a3e43da6dfc12d02423ed239cc6a90e72033a6dec1d50c49) (ReplayFast.packedGroup 6 0x1bee53d87f914f112f64d584bc8c8f3d6c77493ab0c8d0fde1fb90f88db317449ed465589d2195457241f1a18207c47ac457d920a0e6c8f792ac899744dc0a2901c896712cc7ac811b1f6912ce09481231dd10c2e1858fee88ff39ec77e81292031101e2f785f923a50e8662787f918a10c9e54b87f9152908962fc943317062e6a0dcd23f11b503f66c88e05073637d2054c9c51c09021e859912705964142037c1e10c8618740dc4053844a0d5c043822500de014c1408e490a8218840f0838b070a1ecc0654087844a014c037820d0a820d34381406f844a0d5c0298225121e1d144ba808700de08cc35b8273015209c411c80ca80df021c112890f0e8a03f403780cb04fa09fc11cc93325e501be02980e301d208944878daf0e8a03f4043897501b6032c2fc806f051202748e789331776172499481c1112e07d670a81d91c2d03f604384db00a6089448789751b5e1d1407180e901a603847df91650fd2345c3e380fd046209f413f838b07024ed436c869f0d6a1acc558881f191216fc235815f1a3e00b402c83a103ea0c9c11c91450cee1b021d0d08920f6422c23f829f05490c9e0fa8239080e38ec3624239920a24348f78825255a2ebc1ce89091fb107d674b831b1d7103f60298087044a243c7df861f0a7a12cc3e38d170fd2459426d89751b5e1d1407180e901b615f407e91c508d63f240378289239e202461b839d08fe2772037c5f90f4623549798327099601bc9bf40fd81c603a42be83210d4e1bec06d86c1121a235c48291ef11aa1f1c4ba80d30a362ac40fa828910121eb407e92550a8e26ec2bd87fd142103f62be8e5101fa017c2358399255907d62be83210d4e211414b81f50c9a490c1be81451f920c6c1d090ae810f014c112890f12ea36bc3a280e301d2034c043823304d21adc13988d506422114275898701533efc3e38b590e7d021e1128053121e1d14054827d04fe1ebc118823912ea08946d780d301c2032c15789870f661a6c1c593ff010e0e0425f853d0c3e18842148897191211ac68f8201227613a474342018ee60802054c225121e36bc02980e301d21d1419088d512ea034c06d80e11162032c157898709d6139442280a9051214dc3d993050b3a1a642cc9021159225b449980fd0abe11c4235873f038219b44024987934239ca4b6cb8d1af648d2487c90f0dc61d22487c90f0e9120163dc88050b92330a402c5c3002120064c98987100a200463e490f8dc2032c458c7af00a5211665f8cbd037203e241ad0650596431a3bfd141211a0cac7d946d79d7a398c08f8e6e8d4b22c4847452580da1a92054c96d227d014e0298357015109663b985248153096402982690151149689e820189d63aea054c6d704b2014c10080a90e8a09fc13e834d01d214948a1800b228a423c891805d0cee1a9c3d686bf120a47bc12d80cb073626bc1c08f488a4b09f413f80a90e8a032c49992f323ae0c64292913f0a4a2c7a07ec0fd13a11dce27284e71d7d1b5e12c805304d2096402982f301d2013c1008daf046202a43a2827f04fa0d648dd836701ca463c05580cb135e24cc34d838b25e600141c093ff23ae0c641578f070dae355c7a088970b7e17f41df8c330ffa2cb236bcb2721110966029835704b10c9e2be83210df639440fa86d684b3014c10080a904b2083419386b70dfe1d14065873f069a09c449989e2864f08040298259041a1bfc05487450efe0d341ac828901d20cb415b8b7717ca3eec00e80150df61a9c02f8773064e032c7d787a312661afc4f1890523de4ab41cc873f08e21acc2208781a39e027a3bfc0a90e8a31aa384c3ef0195096605487451b5e0d341ac80e906ce096413986b704ce032c56491c50bde1c223b9d3590f46366237dc6770cfa418a190cefb229109661a680e91b5e15f446a835922ee0d9c8dd80a90e8a032c18c82af04b2011414480e5231e1ecc0558e51137e0c7469c90c50a3e25b48b48699112e473a12cc2af019603a446a81f5015640a4072855b009a0144979890e83eb15f4728942f137e0c7433e8e97024613ac55741e58cfa1e8c5ee920c8153345c3f492db0fca1bec05482310d36392478182f3009e2f0c8dd838b07020394134827d06ae211444c81dd01562ac435980fd13a211ac23781f5077d03f607e8f8906363e4207ec327064241ea054c357015103e67428ec105963a5a054d2db015208341a693a281531f9437d87e9069a0d648dd917701521adc9da40a9869a0d648bb91bb1b5e1f9437d87e90e8a02a4814873d276902a6074857d11aa45dc8dd87e525b61fa4728805f15c62ac43bf8781243e1dcc4dd919126021a7c53a8bbb04b20794438883501f202a4862851f217d03e607c856b01f92b8e2be8e5100be50bc4df831d064e1a9c33e90c51f9211ac237839908824ab443988e90d82101c26d92b51d2d27467d8908b063a42f24dfd035205a0c747c0420180a63f0c10048d591aa4512100cae30fca4b6c029834d06b203a45e58201237645dc3a488eb91d626fa4e3c9d10ffa271a7dbd14b21860c947db4809a0a220248934fc9a17a416c165913686070c0c78c4fc58b3e349e19481451a4d2c7e2908f5c94a3294458f4fc385021d227e0c6a70cfa1afc9bd93d89f773ee477482e31f0131ae63580ca9f5f416c89b8f8b85c63d525f2cbe52125)) (q (ReplayFast.packedGroup 6 0xc1c85f408f83a2014c07583110402018c39380cb0f461ca418c861319661c8c15e87410e861bcc14983f9052a0bec30180b50f320cd4047809b270213646ad89870b16102468e85ef0eea065408b867288133d5c846905d1f8244f219ac06306320abc65980cb00a620bc9e586730eea061c4d08ca3067231a4783429580c6014c39486130e4e0abc65980cb0e461d043a186f3015624e409d8409008a04440e0809f279617e449882a91aee3c3433887cf27fa07dc8018ca306722892100c7270e520c6415780cb0e821d0c3798225130e0a5414c82f905de475c1f183351342328c0aa92071a3e1484100830921810c460e8805301d61d043a186f3065a0c4403184ab04621a5c0248283138e032c6598731135a32a41c585fd0bf22e3409d92aa938f014c07587430e8207441968311095608c403180e90e4a486c1d08eeb156219244e08327028238224e0c0c126c1192609d89aa895703a42c0904b068a02ac09d80452646039479d851b0a7641fc82290f709ca12aa188c0eb00a61d043a189c100a603ac0e886490e861d041888298937f3c641838f228623014c065831113560e1c1c2813d1a0e1f8a324c7430c9126865718f368a4344cc7aa852122611dfe34b82311131074602980eb0e8607443bf872705de2c7a3bfc05303a21a5c11880eb139a1d043a186f30efe032c39882af06160dac15b801d07de26b414c838b25551dfe02981d101d61d0c90d8ab106160dac47e859b8f921f8c1c5939283a3014c07589cd0e821d0c149877f0e1101be15b80150e0608d4037928b25f607442ce859b24b11e063fa8a148eeb17bc3ba87b08eff014c39380e901d61d043a1829505261bcc3bf872701d21c7c2c0830b0ca2243c55889c707f2487c3c080450e4e1c9495a9323251e02c405687df0c4925be1d080e9064e2cb406086478c8e3ba23c0c14714251dfe1b587fe8d4b3e8408f90f88c8f3cdc0928f5886230e1c1c2896e81d70c44075875087430e843fd87fd19150c0e79b8f190c8e3d5a075c35900a6282407591cb060609fc34b83110df208d41ab827d1b5a12cc193921f1c8e333a181c31106061d4219fc01d158d0c0e1ac8053141203ac18187250e521c8418886f9046a0d5c06581ab243e007400a930118d60a243c0430386221d4419f805301d61be417591cb0e621a541ab83191b5a0abc18186a50a421dfa19fc33f06221d42436c33d1dd11ffe67182d506870d0c39388fc86871f240e391b4867f014c075921b23961c9c37c835706b236b455881ab11fa0c9c18186a501721f2408f8d231a4246d2188c0eb06220cfc1a18053050e0bbc37c872506d60aac3708e65098205421a1c05301d60c4437c868b05de1cc4504823513410c9e19387fb155d0cfe1408311964e11d44df80eb00a61d1c4e882bd05e21c9c39493bf0dc20a3c3718ceb067e1ffc08c882d06220d0c44091c910da2ebc114902d20ca3ab47c04bafa11a37248a0482da08a2b8c7d090f7007608a44168c0e8fff39943ff8b9b825604747da47ff95c61ffc87c433f9e6e3d7c78c833f1dd127460298747164e26fc075828f0dc63ffc02986f90e8e0adc00a801d13a2126a5c1c46305692c9e3708b26965b02bc92342d59aea376416a8cf0937f1b8459380530e8e26fa155cb2d170643e41558ebc970704a40958ea496b31fd473b4b2d9e6e0aac7314b2780a61a2c07586cd046a032c0298eeb0df22262557c7fd15650ca651184b1013d03ae19480eb155e09fc3a849f187360f42194c9f11a1e0ca24f8c9f113ba0ca258fc30b055d225e44b81e295c743dc29090f8955f1b8419449f193e23f1415749f1865203ac140827d171d27160a389f0865327145d6832894eb3bd47ab85911ec10ca61948a750ea12a5608e82c31f2129d653a832900a603ac34b82310d9a0a1c19a8a091466399219ac3351d4a3cdc09490f894eb0ca43a889c50652014c07583e70926126c17c804f0d9a282452388eb015607dc07285391c19291e34b823114671c5444c49c5865203ac02980cb1dd61c5434b823113421d424d5c04f28a1167e10481e286530d5c7e28ab081d7167c4ee80eb065208742cf8d03065123ae1858fca916304f42c080d9142603a2194c0eb0b3e160402980cb0e4e03a4194813d14250ca61858ab081d7167c4d580eb0dc20fd414940eb80a6167c4d588eb0b023f2c1858329116203ac245900b12720a42475c5810e4a1c9c4e280e922ee46ec00a8651121e4b0c4758e409357167c4d580cb13bb1b843a849ab8b3e160402987250e4e1c7c4d580e922ee0d9c8dd80150156194448792c306161f7c475927915624a9c14a879b251e027a4e8c219013d27169918045137f0f9c14849ab8b3e160402987250e2a1c9c38f932322ee46ec022829513431b3444c496d8b8a06d2388c00f0e2233c22cfc59f1a4e0d5c2cf896d1a4e2ac24bacd5f2645167e1ab859f1562167c4b6d21b055d243e6ba8dd9057e003a484d0611eb60b2486148dba0b642f41648f54916341fc84f831f21fd225e0f081c1044d211674c86be806f04f401b4809948e2f9a01bc06d03ee46fa018c03700623d5a1d9c3b308c64e8a402cfa121f643a407687ad1d222d9a36bcea51f4243a487b90fb0f5a28ca1fbcdbf07ee3a92259c4b30dad1dce0659433130d16a693785a904cd) (q (ReplayFast.packedGroup 6 0x359a0e8c06100de09ec13b8b8e8163195c178406f8162074445e81d106ae014c030827504e224cc16480b1055e1dcc037836b077636d47db84e9056901be03081d104ea09c449983570162014c3b982af04720d3407482c9094609a4259806f0df236d47db82ef89d63442037c35701b2202c1a680e900a601841388275276e09a41198731243e4c043dc8f310b720bbc1308c33078e353c03782f485df01841198cce859307443a1805284bf071c21341d180a607441b5825f101202c406c83f70bd9097e05880d904be0fdc732425f80c21adc02986f30466097a0e8c0b101b212f473281d1094612f405880d900c208cc02985ed0dc2202416484bd19450b2637c83f5276e124c14d921f05de1ee447e87030b6e16e433241d1897a02c406c80610466014c37986b703a2200c12fc9cd199d074625e80b101b2399403086b700a61bcc11983f5135e273490640b1a4360364030805301620dac0e882750e8609a41388357156236d47db82c904be19f401a87ad07f21a7c66843f980a61c9439391bb0e2a1c7c0308233113107460e880d924360fdc19341d180a60364058836b243601840e8880907ee1bea133c7c908520e048f441d18e4a1c9c1b391bb0d6e1d04523853304cd02c690d80d901620d5c25983268163486c06c84bd064e12f402987272436036403080b10df6202447e81ab003a07441f3859b05350cd61ee8a6883a31ac413c8cb4816312f4029872701d21c9438f921b01b2018411986b70e82273493c83e7275e0a6c1d9885f09fe1b5c0e886fb1766485c54d87f9153902b6393932301d202c40568651121e1892192c69705f21cc2187d3b7243e473a184d301239e350a183cd1d130d0bc63308730859341947c08325206903661ac80d8856b45047d98325217d0a567c882c91f01023e0478e6281b30364030829504f21d4214ac0d90ea227343708fff00a61a2c03086b1019601841198a3300a508a6394872701960c643cc8ff71e5905467ab905d227a0a5487b40d9939a018411980530de61adc3a0822904d609dc0a8815306d603640748345043a0bc415a869526ae09646678800856b014c37982b485e3273435b86f304661c7c44c40d980c208a413b80d902a10ad606d87308453014c03086b70de6273411982291ffe333c065429580763d32114c06100a608cc35b89cd24ea1d0411488d31ae508a635b86f30efd0806030826b1ffd07b639292c283cf15ac2bb8c56822f04ec92a40eb85e22cb2064c1c30c4902de57a83cb17f102ce35a84fa8137450c75e84e92275023e74b82c91d09018607580530e861d0404780b700c20fd4122829280c3014c05b8727011e03ac3a087430136079c0308119052a0bbc059828302aa122c0648fcb022e41ec184908a822f0c1c18790bc819343ec87c909f1d4a13ac2ac81168167126c0a0829880c3014c0758743016e023c04d81e70c061ca430987230e4e0af43a086f31cca0aac10082ef0506126c24981f712c23f2c2d980a100c226fc0958f7880c33994155828320fe43ec87487ad21f23cdc6eb85cd0556018c05981f70092039c10c8b8d09b61b14a0d890523de1a9c21f84730732032412d85770a4614740308ca116ce30e40f687bf1ab9080604d805301d6023c05b81e70e861c9c73282ab00c60bec9fb80b50401079e3a0874305f2390204dc053016e1ca439382bd011e11d407587410e860ad41858e6503ce054404d8d5b04520bbc4754229905a0d1c78d8881239208a48169061067a3e02185c64717361a9215ac053016e1c9c075874305e223aa100c94b021902de047805301d61d0c1f38fff016d079e79b8f1910da3d6a05bc05301d61bcc14a869703ce1cc4047874304020f9c249849b046203a423a8741056a0cb403181f7021a173405985b3016e18d49e58ccf1cca3f2c19b90fb213e43a43d68b59245e2ec215ac1e7011e014c0758743052a1a5c100804907ce124c11880e90e821bcc4e6830b056e007415a84650622487c19443119cca3f2c19b88048617014c07581e706221d0c074830b0bda0c0e3238a950d49079e047805301d61d0c14a869704020f9c249849b04622eb40f3832d00c607dc2e680b30b66247c469847306e228da0f3c053052a0c4407586f303ce166c15a41e780a603ac4e682952436023c5d6872506221d0c1f380e90e821bcc399830b066a1cf437d900b0b4a4fc4079830301822f6c5978bdf03ce2b3a19ac77f00a50c46047805301d61d0c14a820107ce1d044e2831101562582188c05301d61bcc14a869706221cc429d808f0e86080402483e709260dac4e2843f093608c423a8741139a0c2c80583350f4626b4667921f19520e0439e850114460ca42df85d5077e016425a8be314ee29e42b68a72866b014c075874306d60c2c7e5831180a6023c0758743052a1a5c100804907ce124c1b589c5087e126c11887410de61c94324921b26460d9c8dd830b016202b444c82090b4a08640ec809f0e7a1ad415484fb0b6e16e44e188890f7a1f7c2d38bc107222b4c2068b30852b023c02980eb0e861d047204201811e014c07587410e8613720e8d0c305863d6a08bd07f1e6e43ec3768ea4811f014c07587410e86074418887270e461ca40658cb3055e0c64100808f04620be417787990506473c3dc93d7130e17bc4d08d1d211a) (ReplayFast.packedGroup 6 0x14a47328fcb034e05843e046cf86a2086468146a5a30a31fa346cd5d19ad0bee6a182fa89a3022c2684671872e056c1c746579516115453e464986a20cd2323c79b0bf21b3a31cc61b24f21ad40ca44b78c5a12da305c6290c4e11222d3c4090b4d17b62928b68887b2514451843c8bb71fe4574440da61e1032127c015049e035c66c45a98fb23b7a2d3d355187115668c2872912a21d3c4e788b68aa717742cb45298a523042299c7f5191d069e5b48b1b1b1645d40d345298fe6304a0dac6d9036914963fc8e908a47507c8c688788683129c03983408a4315c40788737268a23c446489370aa6182c1de417da4c205f4065451d846e498a289c7f91501102631c93550fea30f21efc7f508110ef63cb845d25010db61b683bc84a31964128872319b50f262bb83de8777159c1dd42f58ad60bd205bc3c9016d14062898d5089bb508465d40118b8600421a9c35317390bc62b382f081870f2c06140c98b16032226cc67719a9132606d9292898f14ec6cf44bd8b86330a25ac3f5112900462db801088a30b4422844b3a69647dc5f542398dca08e2255c165204511fe2b98a8c88cf1fe462c44438e6e3fd21f9c50707e5103649d944088131fe460a43f98d6e1d4206cc44301b10f961f787850db50f7e31480c11b810f762bc8577187d03360df80cd1c65084e2b5821287830a243dc41f383e6312212cc76b04b107ce54c81f315f10eee25485d9098a176a178c4a90c5a0bc21adc92910f10d365fd88c28427084c4919362868f4c4c0a687b2864705349de875286231424262856711c2230c294430ba77a03cc1ad88ae860f00cc6db40758bb201d217ac0ef288a20dc17a4303919246a217ac0c128710bc6262892a85df34d441c827980f2239a138c5e700f215d494e426b8f3a064c1f283be83631e7c56181b084b3131c264881684532bdc3f98af884031fec4ea41f398ce316c2788b5083cb29143f7944483a31aec3a441bd972244ba0a8c069230104ee141826d077d036622c8457165501be0378a5c818b2d4c03c8a6081871e5494340a18cc2198c3e740758c5a3fb2037c4591509019e092812b1cb901860948ee680a7082c03a8e92809b2a5c623857518a100c6030803104e6013405080cb00620d34074806104e2014c02680a100de019c8e58275276e24cc11c80c50186261a062c7430a4a50a495f87308187023c1778908809b014c39380e900621d0c50487250e3e1c540308233014201bc03391cb00da09c41ac921b15620e8419380c10186149405591bf137607044ba814503e601343f183c127690136030806700da00c41ac8053239601bc3a1872701d208cc050921b15620c9c39283a10182030c8df81c114121c7c29289bb015625d40a2842701ca013400b82711309030e6a0847f1e46051419188da81430d5c018406f80c209a4018c06100ce014c01880a104da09dc06c815100de04ea050c03100c2019c02980a1018603140a8813b819601b42c091bf0c6e02ac393932301d2013448781c103ba00dc558832713f2239484f90f5053e112c15240c581860284030806700da04ec06240c3814200c4033806100a6030c0a888b10b01054688887270195030e0618581027a126c13c83dd25f21d4209dd1bf07ce119c92e40c580ce018402980a10b02030e8d6806d066a0f9c5bf40a180620184033805304de09ac05080ab018626ac6f580ca818704f43a8849b0d6e032c3798eeb0efd028606180a100620aac73240c3814200c410080ca81430184137875100ce0184029803101861c5434b8eeb014246aa061c26b0466126c2498bad03ee25a4061826111a649d2061c59b08e5028611986b725f2247c93c93b5258900c6030806700da1b84018826d04ee16a405085f9018604ec6a140c380a60184033803104ee26bc03680a1018617bc2fc86e10b5209b406c82330b021be488882bd0e52061c0628b8d003602b489e81e520b90316033806100a6160488882bd046604640a089ff02a232cc11440c384da1c9439387df222246bc2c0806f248d00c61f78030815b0c1c18c4031a4361b844d7803100c208cc3a887770d6e32cc80d40a19592376a04dc259013500c637087a300c2019c036805308ea0fd424d93b7135e0a6c24981f7006e3c3c086921b014235541c5864301e61d44379873105560af40568347110221fc74c882b018a00c40618f591eb6096436240c59d7e398c75e80c51d7502b675290fb015a43da06cc49319d6126c01b8580815b268432a406f827609b42c0406780c201bc139806f00c209ec3a880ad03a2032c0e889cd00c201bc13d826d04ee35cc056806701b208cc1f0849b08ce06f41da8e6506220c2c0748045059303448c781d9270d074602989cd00c201bc13d826d04ee35cc35b86f300ce03641198c61159216a434681d120361604101837523ca118c20c82b5844e077a0e8cd7324de4714346833f05761602056c06100de09cc0e880d900a61c9439380e9056a02b419383a1156220241b589c0815b018403782b500a608cc25187270e3e09dc13680d909260b24022836b015a1f2493c826107bd0b26074826d0ffe160215ac0530e2a1c9c392871f00de018413b826d04f6074406c82330d6e35cc4e6927524f20ad439380e90e4a0c9c4b78303008a02b215ac58901d2124c5c185810ca2)))) (q (q (ReplayFast.packedGroup 6 0x155e00d920c82db006c0b645538036247a1dcc01b077112be00d84ae8a53006c8c744f380364662252c01b2335128e00d872c8943006c339402d803600b2242c48520e20b1c86d448585c20b3c81d433597aa0cd417082e51e15116e1608e8087bf0f7c29442538006094c074444b90b2083221ec9c30f6910463b88d8c88173f5c58d43e9a07e0b7c7974335a0de0b7c7b4430d866a329215dd0a71e560b648614215846a08c4301857e83171f2456d41819baa03a2083c0ef173245ca04ac1852886025442a848724f503969b880e8812f006c11a8ac480531f245e5402380363b640bb83e9038a070c0d7401b8052008c00d80970fea279452940978036008c4f28a4a8057070410581de8037006c014d24d0c8a082c2d9401b8036008c775401b970e006c0148003175a03949ce85b2804746c40158181012e008c10a89cd01ce041c69f818b141e262c5018461128e15cc9b794428317223c011402b812e008c01589771236283a015c181012e00ac0118215020e18d42508d3f031623e45b8891b08e2277c50188150ae6454c22d898a8317008c04b8bad12e5060604b8023164a2eb45004097964a025c3fe8a1c812f0aec23a821508961ff4015802314121ccc0838635094225dc4cf88f916e234fc0c089e7082211c451f8a2d03161fc42c184a90bb225048a988b909c6025c76342bb804608544e680e714121ccc083844b0ffa267ca218d3f10a6216c51686c7128606043f884110fee293c4cb88790ec60f6c92f41818f7e1f0c527855713ed008e0c080232362486c5274181a362008c21e87f7141d008e21e80230fa20602011c7fd09e612142f1843d08161284335802912aa262c50b93cd170e08545058a030aae15dc9768b6d13da0aec47888f50f7a115c49b88bf00461ccc3f885af0f2e277c6e685f9137a2802011c9550bc64bb447d883d0056128400d84a50046128c94d80e7013e280403c84a90c1e3a6c1868ed289e712142f1843d0ffa255450b8b8714064bb44788ea325b2155c4f64485887a102c4b991b10ffa25da22ac4e51d9510f61ab921b005618d40148023139a04340e0894b0ed110762428030836b17f40da44118f2e279a205c40f0b650c768509081063a3e8a204cc1d182e12a460c43b5876a2ca42268bbc876b11842258b40875f391442641039d46510a07fc2071bbe040c0cd8e2901fd038e071872e86a309848fa434f859e3dfa1a4c3491dc20b947c1434985c20b7c7764335866a0b8416f8efe866b3bdc1728fe2860b0b0477885911e4d0bf616c82cd1fa6164485142fb85f60b4c170900885f73f7c16d8fe285930b3485042938e0610744e1425397d6344c4fd4249816a1c0c8cf86248007000c1a78e748333082424d400380060d4439382450331073e076870c836343bc3d390f2834f43a43d690fa833306640018e530fc90666a10800282631a045d040f5a4f24e3a061d22b2415000e0cc8002812b3aaca2140038186072c0d3800301ea2dac4d189a5012903d600181a70186072c3fa8b67133a267c04acde30361000e0d380c307ce0af423a803100060d4419a849b043202548f3813101ea10f440340f58396073c07a82491d4623c42d1927f0c1648946374249830a4aa496c8bc481eb178c07a8a9f154a3a8c2b986292621073e7988aeb15ae2c0412481bf160902566508ab717e238b420481730bc633d46474003800602540cf81b18186479c1a8879d07ce1b844d6824514da21d414983090eee2ea400d82611c5d04c61a8833523ce038c3948301060a180476d40c799ae0d6c54d40958fea000c01887d707ce030c1a891e723e60cd410c8f3115ce2b4c57e81bf266606c42d18853161a2c4c3638c9310f22c1a001c0c3034e192491982190fea2acc5f68c39163203b4999818510aa215c001884b119e20ec04a8c7b00f213cc0b083510f3e32546498c8b131e04c412280bd018e2ea42c0929f1ad502560d387f515660f9c06192330c9230e401881bf04322c645258a490fa61f6c1a893b1039e322c0ed8c95099a09143719377104250f4149873d012a0eb41da80d5059216020e7c0e30e524a64300830081bf037c0ec81ce849318a43058c751615069e06181cb0f461fcc2f680c30f4648cc10c87f307ce19240e587f9156a2c6c61d8bef0bd206140df933308aa214c42d889f12860d2424987930f860944a2087f1192e1ccc6498c8d048a069c0c1838d06ba0ec41d783ad0822393c6e8829d061a0c7c19f9235210d069e64e8d690b0613b40ec85b50a0e4d74a2740c38186066611092328187030c36783e727620d445d286e1048a191c419882103320bec19f92b9123a50fa0ccc01f002e027c5bf40f594c6195c66b8a8a81a326bc3b185228187066464080c303321b3c1f381a701a211cc9d840d19496060c1f38e15038e5024910921901a203d43be835127620914a1f836f082600b417e88210d9a38ba0d3c0c30d9e39949198e2d0bc616b2061c19919021b3c1f387f91cca4b7c2948351092610fc0618855034e4baa061c84b11223624061807304a6102a0d3cd8b1f95066636783e70bc200c4732835123e608240d38e2d033216b464d8ca116ce1f6c3eb8fcb2552214c12282490d8e35a40b085528b5b082423a83df0a4a05cc29985ad1329069e1f391f304120d4436787f90fe6) (ReplayFast.packedGroup 6 0x1bfe08c86ff1ddd1dce08c8113236218fc8c285f70ab21fcc5af88690eca1dcc2198c5917a20cdc2218af68ee73ed42b787f718b11d963fb8c468ab326dc44185588dff088c43b46b1957a2b4455c467f80e200b2320c98323a603721fcc6b107f1180e1b48602810f021c320903305c242e2320c2c7059e415a301c6190c6610a44758b9685af0b5c6b78d7f05b635d216bc2d705a60b846f442d79c420b5c6ec42cb9396003c71082cb1ae90ea63b983a8886f186c30c896d086e387a300c0af0d06372a2d4c67f0fae16a22f5c4490aea310a2aacc530aea312226ac2e11e250dee2dd8e9280cf1c0c42c84d480c3018400580670ec90a46301865681ab035405a8633121e22f42aa86130bd60a441b5874e85231554300863301aa02d448793930bd6515c45785f1246a187c45e86130c4211d43a7848111220a441bd92568bd718cc06a80b5121e220a2aac63301aa02d448794570bd6220c2aa45eb8aba38342dd89108aab17ac31980d5016a243c11a86ff27ee071c32b87230aa917ae31980d5016a243ca2b82351ef6135437f93f7038e2e9c32b40df8bd6037c320455580b61552487c7031b96170448740d581aa1c0c4b3d0130abd1d964b38e6a81ab404c06a863e848f091c2aa40d5a36203543b289a18ff61fdc5f8491f8fe62cd23b2d45701aa46048d885f30bd6191423a83cf0672220c19187fb0fee2dac63f8c8f193e03b492740d58c7e25d42dd873d01aa247c01740618eca01824cfd2b91b0e027a4cec17f02e200b24cbc50f0e42195a4cac3f10ee1263e0b8817f012d262e26989778d9a2e4a4bad0130ac52486055806d005908ee02e823b0101019e0338921001525b67268e4b0c491dd62db896c80cf248403343d98d561dd2074c36901d106f61b483d9071905460a881bd013d0546031815092e70f8c60647cf8ebe1f3a4b7c95b151a12a4547496997fa1fd45fc4967824a047c730476582461d92030c967025a01824b0c0d907691dbe866876f0d0111fe31b8b60800f001c2bb847e92ab1fdc64b430ba6160c2a0aacf7b0c9e05524a5c93505e2232c3ea8d7c88db175c987846c810715c439b808282bf057c01647659242259c08d8f3c8b231d942c89109058243422c8c2db0b211d9689b90bd058a43d2340d10521060c6c852460b8d021d920e4c1c9032e11aa288c6610a22182a4a3c6cd2505251687a8f55058642f23e0c1c70cad0af615e87c0926f0af44f74245857a36ca074c24501d1112e15e844a80530af401442a1857a0a82124c2bd049112ce15e84b285270af4149471d8e3a03a206fc0df01d124c694c80e8849f093c07445598ab203a2001c00301d102c615e80b0925b0af4968425184a203a2185c2bd06150d4e1a980e886cf0af41b341ed857a07b21a1c2bd068524ae15e8b8287670af41d94929857a2762280c2bd0a011dce15e877289bb137407441ab857a06aa491d36901d1247e15e89e2923b0af44fa491b857a274a487c2bd13d111e615e847892130af4a074901857a344a372c6e501d123f615e911087530af41d448f999ee03a2475c2bd1351239e15e8c7891cb0af45e548bd992603a211fc2bd047d1c0e15e8702916f0af48bb40dd81ba03a2458cb3f01d11de63bc80e8915f3804074489f857a46d244cc2bd11f9225615e8f4491233744074488f857a4e8a442d3c501d10cb615e832c90b30af442c4881857a4e1243fc2bd256921f615e890089830af42604755857a1d5243ac2bd238121b615e919e85f30be40744247848e03a2176c2ed01d10bce17980e885ef0bdc07442e785ce03a2175c2eb01d10ba617480e885670af415947198e3203a2398c2bd0e610ae615e82b8856f0af415b47238e4603a206bc0d701d103d607a80e88f134b1c3c48d2e909b141c30f926a906708dc118817707e20e32416c2cf21e120ae68b8cff2445205e9db87830b5a1f8a10bc0791d29008e10c8022810b085ca0083f10109038e07180e8902b1bb43db42bf801e205416082bf1ae920566ec82c71add20267b787a71ed5201e650843118712016001887c9003000c10e89d88fff1f8479982c11e3d1f8616c82cd2135176e2ed8ae68f6b1ed43bfc77f05b20b0472f47b58fc20b6416687b48fc3290c1608f2103423bc23e0d1f713e51ed684e81a11fa51e6679f82cd214d1dfe73082cd1d29197689387ab2291164616790a0860b0c143bf910e860b0b0416d90da85fb272417e8db914ea0b0c7ea8591217d0bf617e83050cb91e568ad90cf059e44d23bfc2cf214d091612283d707190bee17d901d1fc20b5c801477d93ae4b7a3bac6ff094103fe3df87c31875006e00d80fe8e3b006c38e40f5803603d231cc01b0c71108e00d8422861f006c1874773803636ea0cac01b03291dc600d8ca88ed7006c66747698036331a215c01b08551cbe00d8cb0897b006c25e44b5803612d2396c01b27d91ca600d89ba8e4f006c515470d80361f8237dc01b11311bb600d921e835f006c0d746e5803638ba36ec01b24e91b6e00d9380888f006c22346d98036406a080c01b02011b5e00d93b4810b006c04246cf80362ab2339c01b19e519ae00d922e8caf006ca0d4649803638da121c01b048518d600d892c88fb006c23e460b8036299a301c01b110917b600d86dc8b67006c97b45ad803649e22bfc01b2519)) (q (ReplayFast.packedGroup 6 0x234e46983b88e3b1c747a546ffa0d23d8c16f913684471bfc1118a629257449c1688f4a92433b7475f82cf1d3d247e0b28fd091ef077c9c881c5056519fe2e285c10b1619fa475c5bb0b7e01c246ac58f1f910d3e6ee8dc305c20d3a463c8d5118e0b3c1709038918f4364163906e91833a041678e88869f0d3c6ee48af9ed20b3486c48179c2e000a14ac295102d22461638d489113222479582e521b5222616782cd1ed521de8198f2105be42ca42cd0df229e0b1c83a4839a0ee3dbc16f91509057388468282df1afd205e7728ee1058e3ba240ac7030cca19a2242cde7059e0b848204321890a0c823f6c7ed1eda1ea47a747ed8f4e3d4a3ddc2a11cb11e967908f3505823d2a3cac9c30c7d069e0d387898f120b6416687990f5a42720d3c1a71a2a0b0c51390c28f131e2479a82c11e411e263b287ad0ee70b0479f47658f5a3caa38ecf21058e3c12386cd65224a1e9c89546698e0623943dd82b28c131be415b460586923eea2dac025002e35b22d8c5fd204116be16990368b1f163c16782c720d1163e81b82e121a115fe01487e481a30f14068455180064b6c48e85688a23198428842ef8fc60bbc3f445118cd21542280c063133d13be4f08883176912f60e08a6a84bb120c018422b8456097206fcdc701bd093e327824e893f1964288444d8a3a2052149c41f05250f664418250878f147438643b3a782244a1d2c6d112e50d362808002867708d41ec43119256000a178c3b300050ade15b800284f308dc3ad84a083db147440b412783da2782090c5c9097904762b584a9023a049c090834d2315040e46e8a1b11ba231c46c88c9095218b49d2811b12b902561e18645230a1fec13c844d040206148d8833b012a2a7455185e702062aa41d28b7d24fa2a24302860925b61694383895b05e212a43f68310874b1fec13c844d040246c419d8095020619148c28a9d07862a8c55484c50bce061442b885b119e24d43f685b50b0616944ad42f599ce510a081c64512c60f0c5519185153a26dc31f895b0b764afc94287290df61f8c39e876312ea21e4073810311b1025619d91b104f208040c2844d0ff6461404a8a1f05ea26dc277863f18ee510c2dd85bd0baa160c42a92bf250a1bec2ac873d0d9a30141e383a485eb1fec8d89185012a287c1e18c6d067609e4100844d18e603bc2b5935105ea1424a2192970b5e22c44f0876510b61ef40df89430fe213b4441873318ee1d2c3c486cd0e3902568d88279040211343fd83c30bce01e424f857f190603bc2b780948aff0f0c8d887fb093e28bc100833b04f20614226863f0b764afc277944310aa212c91c83c7250a302437d85598e7a262a277c279230a163a24fc20100f2179c8d88279089a1fec8c294570aea025407380ed093e2d7a19dd1b104f2080422687fb0fee461432283c3156e31fc64785e700f215d48b380950b1e3262177c7c50db908066c182ef23620802177c279089a1fec8c28d830c8a0f0c8d88a5915fe2c242ba82ef06760bd458780d5249a26dc31f9231162a16ec254910d2276434c8a982cf028a45743a1856285df1fec3228d83236229648c28aff07862c244bc8279116200bc4f0861f0f8e2ba43f48ba3161e4f2c36b42798ff61fdca2b8d8304f22b044b58559157d09e617785a505de09e43fd945716c626642ac42ef84f21fec3fb945716d6168c5b242798ff61fdca2b827923622daa13cc58d0ee61fec8c2864528ae360c1e1923109de15fc03c833b0b6215d425480c104f220ac177883902c2224c0f0848310fe3aea2d8c3c316b626442ac44ef8ff61914a2b84ef0aff15fc53044ef93c21fa43b191850786163491887730bce1feca2b80790f2a15d4254887911ba237c460881d09de16c40d48483090e220c87b4795946a2d6a3b9c7fb0fee4614a2b8b55131a15645a945518dba16b43f2411d8aa2047403a4765805e1fec6188c2d22ce309a352c63f0b6e49341e186330f92071c8f48889162223dc28c94188b1f039c076849e8aff25242acc5f50afd12e65af8aa914c203dc53d449fa3620f0c32289b70c7e16ec2af89a10c3e22c45c487e50ec61c1c24f87fb17c1127e3fd8bd914f62fa40608cde889f01e476743c3878621a432291b1259e0f3a1e1c0c524990ebe3f98c46858b251c39f422995263a0a0f9c00f03e60b041678de883e737641628e2082a3100484e40c5841621a40628d8323624b3c1008228818b07cc8c2850f0a8e04648d892cf0c66067c0a880c5030a26dc31f924d1dc616dc2dd85bd0b7e17548c08dfb125e25342ac80e7065a4bec49080bd237e21a40ea8dbd00b20f0c8be895109724ea498291d30666051433a8297078a0ebc20894430f2a215424f86a50f4e1e9471a88e2875f01e41d7923887871cec0c2850f27961d0c3a08727132e0a643af846f078a0f0c227944310aa212c91c858f0d4b1d9463f458f8fe61a92062c1f3023246c4967858f018a01e43f98b548b1f067c0a8850f23624b3c4db863f249a3b8c2dd91811bf624bc4a68559065a4bec49081d510d21dcc8be93050b52163a3b9c73b0e86265c2378e8b123e2cca0a8c50f02a1163e2c78b6a8d4b1fec624458f8ff62d4219cc58f07a107ce96791b10ee6461431f85f702320ce443481f286734b3c8d887731b061fec58e8bf119321cdc19c8ff50d49) (q (ReplayFast.packedGroup 6 0x12bc1c591e9113102ee1cf82d480cb00e41f3813b0c12005490a8003001a00c437c892906e6086440087d108ea01941fd8439114a3a6405d93b90f5a470c71540bb80ca04ec001800d0072182405d8ce30df224a402081d30e3e08d4366866a82770f9c01c86f900060a8439886970d26124c188822880cb00e444c800280834a7c9c981e10c3a242201cc00d06ae16040ae8387001a0d5c2c0815d00060e2c1c0859f0d2e085412580390de61cc436b84932726251c35984af00ca04ec239403986ae00342c0815d0716092c10a84af007200341ab858102ba000c1c081990ffe01041f4858107163bc43d281591e3a4a7c10a816b01620a84131877f0f6a0c1c41f88191ae2226c22d836304de1462131c2870db105ae02c8f1d0b021a5c10a87150df6217c36682630b7214643b2845b0cf60c4c6cc403980060d5c006858102ba0e2c94f838103320b643ff80410d2e08541c385c900721c5437d885f03c2092c34f86cd0cc614a485381a700b2098c33d90790afa1afa01cc15d06ae00342c0800307160e040cc82d9070e1ffc02081e3043a08849e886970e621bcc85580390f461e1c079866302d60bf479880c10fea2c1a0b5c0030b920b642c084750f6a0a1c136822d20f21a8433d839b067100e6001819906ae05740068581070e17241c583810ffe010416c8fd302b200e40f1821d04424f4423a87bb0b1a50240b5883f1032480444d82bb08620bf43da828704da069c4f8907885fb296c0608b0a85773f4c0ac85db06c21ed41cd826d20f106661ab800d0b0205741c581e3044200c2020c357001a16040ae80030716078c1108041058200c2020c19906ae00342c0815d07023ccc006800306ae16040ae838b03323cdc0f1822127a21a5c200838705fa1cc415d86f30f0e0fa40798a311de601043d187a51e6e160437085190d4219ec35f8905120e4804420850524060e6c3da826d08b50bf60ae8357001a16041c38f3700060e2c94f8697042a11d43e887150df6217c21c869f0d9a28c445287890a3219ec42242bb8b020e1c3d2840106ba0e2c94f86971362085439887bb0dee1bcca04897107d2176c0e281c30f6a012413684af08b6022c1cd831f0c922eda0ccc00d00060d5c2c0815d0716078c11082cd006105760018357001a160417e838506fe272434b89b1042a066415d8d0d0442074c01882d90b920b3400791ed0e620bbc34f86cd02ba429a15dc7e121ca0b0c857422d85760b3416190fa83330d5c006858105fa0e1424d8199000600341ab89c905fa16041c287a50f5208b44d68697042a1c1c110821d15662a8c59e80310fae2aa455b87290fc50666001800d06ae272417e8581070a1e943d4837f0b8e1d5c48580f308ea04640cc83c90442124c01887d70b721a148fd8813113a22a41e8843907320fec23943c986ae20120ccc357001a16041c28198845b000c1ab800d0b02242c386895b07920824116470d86ae00342c082fd070a351a1e4c00306ae00342c0890b08920bf44d6838527e2272408c80c10f4a1ea45b18b15045a088464d857724fe23ec41e8e2517d10bf61f3800d06ae000c4e48581121603cc17e844903c608744ad80c10f4a0f2419b89ad0f522fa21e4c00306ae00342c0890b01e60bf422489c914621a1400181e3043a256c0608f371e3a1e9411093d1139216044d685e10e1a290c143826d0f32116c3d588ef0792326a386cb130ff22c52336c8db059a0e9a331ca3105860b6485f42c992920b222e4c2d9059a42722e3c7ff1e8d057633c815d0fae1d5c413890688b7116c78a45b994620b0479343e987d23cba28ccf2b0ee63d6a22dcf1705823c621f4cf4305823d7a1e3c94512923ce21d6c66d0e610e9e46d8f25058e3c221cfcce905a633721c8c70d0fda0b7c1cf87a90f5a41ca1b9c3731a520b7c16c904286e73cd47a582d31e090c9687c82df209108a61c78413241506c614f8f24804b35041f482cd058e3c4200bc22905a6005a006c3e70019005e22d8e82801b351c1b58869002e000c01281b1009e0c9449686f70dea1bcc1ab89af1a1a3f2c732800d066e37b46de41b1802e06c2012c017004a06c61cb81d91a11009600b87e30f8a0f1c28e82ef23d21f440018367009e26ac48580f31ada0d5c9d78d090d9a009410c820903b20e441bb83ad0ab20a6404f84db006206c416083730972229c3d687a921b90dce7cd8f711f1e22cc7ca41b1836212e47d68f7311663e9200bc0030d2617243ef835709363ffc10c8367116e0dac38a80170e820e9c1b985b90b8e1944027885f0df613ec04f8946874f1d0445b83670b6e17042c483a7057e13ec2a9804f013e0b121b9c01700061a4c2e487df06ae3ffc24d88b706e61dec2a940178b92000c1ab8fff0e2a22dc36b85c906ae124c1b58003093608240ea8fff116e1f7c90a895d12a24f3c0278045002e1c5428c836703b20864269866308c62dfa331c6630f0648dc1c6898507620eb48b686b90bda17fa4a8c7150d26171c328838112a21bea4aec5c10b120afc36e838112a325dc51b84728b931a4c00187310b92469437986f50dee254468681d513864ddc5ba49518b0a0eac6de8d0c8b931bd437b894d0b9236f456545c98b721724657494d8b6e170c657494985b20b0479249359ac635241708d58839f073c59880f116b9) (ReplayFast.packedGroup 6 0x474c00c803d0b0a18642a1844906ca33e4682851f19f900661ab8019007b1a5c134828104fa08c401e85890b0a17042e18743129a1ae436e878e807b0a0413e861b0b8616dc3db86831685006600c837f0c3a07842c2814323a600641c08d3b0c361f9c01e827d0462170c2db804f05020bcc3db82cf001e09a4057827f0cfe04fc9ea8357014b0f0c065403d803216140a191d306fe0e042484019803237fc0b5861d1c4200f400781e104d2368407e827d1c220e6c173822f0b0a050c8e98e3f093a0e2c1fe86850eae02941fd884f111647744378903014e1b9c2608d2c81fb162435486a71caa392c348833a814f368402f825a814b1d5c1cd888f047e395469686a90656017c11586e71eed00f67108dff04fa38442c2814323a638fc30c85430c3a186c14e8199080210a4001848308110066134827f014e18642c2814323a605ac2a1861d0c360a14173800f08520e2c3f3801919f233c46768263080230ba00cc61b0c3a0b9c214800f0b86171413e83bf0c3216140a191d30a861f9c00c803d1c32116c705403d8b8617141df803d0a4e029407e8c0a8033186c30e82e7085216140a191d304fa003c3f3813100320a8430e84e9050210da142c27f014e170c2e2827d077e18642c2814323a605ac2a1861d0c360a1416182fd07160e6c3f382ad05ca386465e852717fe302c2748a6f086d0ab62c2814323a633e41318c0b0952301a052c0a516e620a441891d112320ab430584010fba380a053c16b014d0bf667782e51c090b0e6fa82e519d90a166c882e519c105ae118861d0c36013c0b5807104fe10a42128269015e36a433f407185e60a04027827d028608c430e861b0b1617042e2838b0fce10a42128269015e36bc016827f00e204fc496814502ee146c1618d630b8616dc3db85850286474c14282fd07910b0e2e185c5077e186c3f3861d086e33246fe82c31c622b7217ec2fd060e13a457288b5121a136472d87ab1c250c1e65c87ab19a50bf62e185c5077e195465c8cb7195a006425642859c0a386470f8e27197a1eac32a416b85e607cc007816b07160a0c16782fc8507170c2db827d05021edc30d87e703e6003c6ff84891c42395c20087d7187905ae0f9800f050209f42c2814323a609fc3ba82831c7e38446a28dff1c96333427481a102d61004570428385e60b3c0b541f385e6013c1188269015e08fc13f867e82d70a0413e85850286474c2e185c51c0a38646fa8e1f04fe09a48b58cbd01520efc6c884e907362b62062c0c514a1050e0b58283050a050a0b5c5c10b6e05ac14084ae83330c1c71082d119e105ae1b9816b00ae161407982310c32162c0f9836303321b8c14c808b0a8202bc016436383e605ac2c280f31b8e10d20f9c36306e60bfc0b5858503e61f4407985c10b8616dc0cc83a7085e0f0c35c8f7d01950d8e1b981f30fa216140b580f3046216242e085c300060e141e8819906c60e9c39391cf0d7226d4447841309250d8e0b58003070a0f440cc80570462162c2db83e906c50f460b580570b0a03cc118828107a10e161c5837f08a20e121fecd0b05ca395a1c2c5c300060e2c8ea816b06e607cc02b858501e608c430e858b0a0a066437184fd0532022c0168097015e460c0ef939d044200c43eb83fd097234ca1b9c26f0b8216dc136850283e71b8c0f9816b00ae1614079823107160f420f9c1f3050a05ac02b81f30b0a03cc118838507a10d8e1b183731cd10e9e2e085850b6e05ac38981990da610ba0f9c6e3074d06662c2800f03e60aa40cc45058a0a374a1d3c3a706fe05ac02b858501e608c41e845059c0a161416d85050552384227ec5c10b6e4b721e8c58b0b6e190c268802c874f0bfc1e8833302d6015c118858b0b6e0e9c0f9836309fa0b6c1f48cf0874f05ac2e191d507a20ccc02b858501e608c42c585c10b8a16dc1548199001e10bc369850309a209b401683bf074e141670282d919dd0e9e48b83c3074e0b6401844fd82d60ccc02b82310b1616dc0f9836307d234121e8c16b0b0a17042db871302d60f4417f84db0b0a37c46e98dcf1bd21d5c1548199001e10bc34f86d31bca1eac33c86c324121db21e8c3d11ba61146537827f02850f462e085b707a2114453784af84fe140a1d3cd0b19da34041d38ce0895b0e6c60a445182d61c1c02b82310b1616dc0f9836319d20fa6057802d0dc613421e8c70707a2000c30d87e702d618741f48dd91b9e10d4176800f0852100461143e98b0a05ac079861907d10f460b5858501e618641e883e985e624c21e8c4831bb1006600c8cd285fb07646ac413185fa38640988cf085fb170c2e283bf07a20fa43ee845b05fa33b42288ce088b737e46cb845188020e6c5fa43e99c860bf468543d199de0bf470543c98b8617141df85b70f6e390c7058df91b2e38f43ee83a787361eac60a439f86c633c41b9cd0505b633a21b1c363095a37621b1c2d905ca37a219cc56509710c1e16782cd1a090bf601e852708a22192161ce0f0736367215dc61d03b90a8672187dd1c31098e67887dd1a1504c605281308453003c0ccc19919e20b046744199859a0b0c6ec416b8b8216dc27e828709f5057614087b882b322446ac413b8e3a0b3443b4065858e337201cc8990b010076336903705be0e9a006c357007208d4006800302760194304801d002a))))) (q (q (q (ReplayFast.packedGroup 6 0x7641cb81ef237e0a2c3a48daf069e03e4091806e852701a43198601118d07be034863312260b5c122406987ea0fc42b4820d00d20a2c31f8293071d01a610683f100560ce430291851b060fac0f787e90786137c05c89ad16ee01a441588391b961e9c19f83cf08220c2425c807901aa16a42aa833486731c0c05a832d1c1901a64d680b907e21fa41f581ef07fa46140158d83041a15a426f83dd0e06039c2008289067e267c1c8844b00d20ce21fec7d905ca11ec1fe8c6688030fc401587e90ad208344d6840107fa3d8425c87d501aa05aa200c2e31d0a046c03743eb87ea0fc41e1820d0ad21c0c26f84130832106c1ca838f05160a245bb897103be05148c288150c0a3f3441583eb1c3233c45bc8cbc87fb2ddc9ca87a709aa20221afc35f17a50fd61f880b907ea00ac23743f587e202e40f7802b12c10fc605c89ad07c71fa4065430d88262ee47bb40b987c6083418682b301720fc411081de87e30f8c106830d09be00c41f58668861b0f8c2b4820d0e06137c1ee830d091e0884018838f083e18941f5c82b05c20b9466e430d861a0f8e1f180af06ae0fa61a582d71b950f8e1ab891287bb18740e3866885f708c41d542df85be0bea1e9c0f10e6e084a063c0450156031a1e8cc2916450f2629292ea878f30cc4b443c1913200721ddc5bd26190a161f18284874f0f0c32285b4870b48441804373928e1b341fc86b886cb1d8425041f183e222bc17282cf1e510d8e8358e868423193c3a9420f93d610c450a41ff83fe083c764400b83fe002c107d15309d2455a0ffc1ff1d8e13ac8aa41ff89ce11520c7c18f041e161c17281fe831f08440c7433b86c650d419d911486c750d416d82c121c10cee16790ac845b08b428c432580da46fa164c2c912890c2655f846115a90b2616483c6860f089c77c42fd989a2f3c22b8c1e848f1c9400640d781ae091a16fc0af10ea239c6de42d590da1c0c6de42d1959a115c56f4201816a02ac1e941818302080403c80a684030804577418198de1fdc61f41559ef6087c0ef864f042a070c0c086db02a9007600e88da858708c411a8912857b0c9479e42bb8cc616e215bc04f125908ae42c822b059e0b8481f4263815e098a0f3c3a103ce0c9a07cc0f911820b841638ea0855b1bec39842a7989603bc5a342a1987e15ac620429b88f600c2142c79d050717d43dc426da12643147dc88ef229109ae2ab87b284c706f406541e78ad615dc0f387fb1929001e19385770aea001c12dc7fb18f508be216843313f906d61f881b4845720d442c41f3878600c20f7c6ff03de0b941708f0883df3e2c82d41ed8bfa26520f4c087264604ea0ded2db057904ee09d8d4e836f448489682e120a506661ee82a683274c942bc943682d70d5c633416582ca05ac16882e5216505ae79082cf1255059685c8f51059a449a0aec09d280504fe35880a6826309f40ae40fd851a0f0205dc0bb05aa0b6416f8d6e818f018c01640c583264bbc1b481bd04da09aa053c02300de0c9c05387fd0fee2ad4018925b150e02a62168a34814f008c037880b24360c9a037d1b100dd01c6318844480df008c04a806f1b062952037c023079e02541e1918512a62a5c2d2928512b625bc28886fb00461e4c2f4945714ba0614038816107862a3c3168583230a2a344a980a715221a9428483bb150a01bc3f5868c814f18b439493cb0fc61f9428386210ec61c1c0f08879017a14c2038c583230a2a341e18a8f12a6181c46c88df247a238440e8a910e524f2c0d287e50a0e138c38387048047029c1f58023014e01c43688d4b0f0607b2038c0a713b6008e0538ea900463cc406282090dc20fd44d7835714da031c34d84930b460e044ad85830bba03dc03884730f2e06240e380fd0c8e1d4473e866106ae124c21f80230e661cf44a380a9067e131415b88b9085225043de87f081fb155c90984a481ef0fd44d787770dc20d5c5368ac906a21b62063c20906ae0fd437088210536124c06384731b2a071c323899e818f0fd41ab84930dc20a6c001879d23ce118c184833f0965031656580a681532aac3fa8aa6814f029c4348e64814f21a405480a72016297a053c0a90046295c07b8a7f014e2a1c22980c7154e06245598793018a29e2063c0a7150e4a144af85110df616944ad8b8b0e7a2a840068d0d0fd21f9410487630c3e297c94d80c681ef029c0548a87250a257c28886fb15661e4c0118a570396297c53c897b030a03142ac8aa6818b06fca2080f703dd02a605380230ff2258c52c8a890f861694942895b0a22160c31386fb0152144c0e58a6108b206140df81e90d1a141c9e58aa90a1215b45518b85153902a63fc80a7151216944ad87c3004629644b187970312114c0548b8b1552343431385830bc6082453081bf24fa07a4346854910a902a60538a890b4a256c4b1800d15461fa43f287630c3e3434104852314c22a740df872f08da2aa2053d2db22ca0032038ca7f0fea2a0a01ec089005900661ab827f014e09f40db80190b0a029c038814b12b60bcc140803d03b202a407e82cf001e4f542bf80c481fb029c03881d9050200f400c827d0b0a050c8e98e3f1c22392c6668d4509d2068457d40a9803209f42c2814323a6386465e80a91c3e13a457d4071814e0bcc01e82bb07160dfc038828303e60592053c5850286) (ReplayFast.packedGroup 6 0x1ec190806504563efc9ba84a7078601a43c6945b080a160c558803122ca1ebc02f878b0ec60384069851b0fa219dc17082cf00fa151c5c58237046640c481586a70d82241c48688a311da235c385857b0dd618ec31587fd11b2100c21c407d8f8e0c8473f873f0cce1a7c35b86c102ba40ac482830723de18e427b80f9052e19341eb845d08d6235203dc6e30f5d0196399872503a1017e26d87ae80bb023c09182948097003c38882cd00c9010e70b80e2807f097c51b8463091a0e0c7ba403d8eb60ddc3c5837d11a500ee7618ebd1cc61ba43874037822e018c417820c806725c48d2400982de00f2000c221000243f48a2812b024a04b47ae8fb91d824074018820b1271000607d803f1d820a348a480371f72018c02190930d4e00048a7805d00663d748a2901d028a44dc13f9063041a00ec15193f710ba219c1fd91ef240223a41449127073a363c03d8009227e0d84025911b06de025a01bc05d00663d74021909300be046c760827f1eba418c106803b051a0a248a49127006e21748f78d8f255a44dc1cc839b2236104c235405d80663d74000914f007e3b0413f820d065a3ee408f9144807f00cc7ae8129228900ce02190930002453c1a68daf218a40740408ec100ba01f489380a3018e0a04027914903e61a9c4968fb903b23b347ed887100660684412807f09b613a401f40c7810201f40218001229e1d1414b40a38086424c893805d0002453c6d790c505e6418c1958fb9028a44dc18d839d04aa1cd4435407d851645240f980811d8240748a28001229e36bc862804321260d3409184eb1f72051489b831b1a6e21cc474807d20c60adc1794081a03a010c000914f0e8a00c41e1828904fe452489387ad2292424c35380450002453c6d790c5069a418c33e826d028a24b489b912720c60c6c1ce8cfb04ad01ee33e84e50d81010e1398ec1069a4514018812902463d747dc901d04160c92000c043000209a4a0a4043a126505411080431d8245140008e211c4604a40918f5d1f7240740ec8da71fb609f48628033224e068403d404384fe000201fd1d7227d00d6028892c800300d4760803f051200d4760803f05b2028c01a8ec1007e43f42b48913051e418c8a4804504020d347108e23062606b45c684db1b96000201fc0a3006a3b04893806320c60d347108e2300863f6c01f8081016a031c06792b3006e09048a886750d1244fc27c93c900962e442cc8097031a0a3435681b30ad207541d440cf806a3b04051827b2126418c42e91ef0de2249a063c08120c6010c7ed803f014600d47608063228a0d348a4867d0d424a944318867072e210c47486c109b6139489f804b0d3212fc5c880970b1a067c0ab81688103418c0218fdb007e385405180351d8245141a6820d008a031c0ab81cd229219f435092a510c6219c1cb884311d21b0426d84e5171a44fc0cf8699097e16340b44043a24e00d476080812292033c42e81cd006a3b0402380a300c61ccc13d80972126055c0ad911b07360a3487e816710d6010c8e3864a819f02048a480351d8247bc13d9093008e449c05180cf0706446c10d828d21f907361468912819f018c28e8671019d020605180351d82451483187330d7619f4350804310ce23a435f86c10cba02048a84043808e418c1a6823d048200ec0218f5d227e02ac6b681d702ee14dc280929b022d033e04b80c70419020626d84e50b3a44fa01bc3b720c500d68318035006e43f404081cd04ea033c8499127076e418c051885d23de1bc426541cda28a452433e852a819f00dc14590fc810300dc87e914501461ccc1a68e211c46020406780b5047e1c0c70681cd0491033e8318275212600d4862820d00f60e44145912680f70c7c0678871104a1bbc02e807f00f615bc39c4081a0c600d46a940378e660ccc3a6803701460ccc100856912260d347108e230102424c2f8823f10fa1c0c4368dbd1d690206199856920c6451409680350476136c273913f0d1e014418484be806f0ccc2b49145025a028c0409145025a0ccc39983cf062e44dc01b901c879f45141a6874d0dc6371c59b8a72872306846d840a3a82a0e4476080a31f7209cc8a290930a961b9c3778dad21890e467dc82210657048c8a24221869a029a07dc03104424072051d0630ad23ee47ae80a3228a047c1958ec101f609cc849432b9f7245147ae811f01460cac8a491451f7203ec13a9092865719f435084eb192103ee02f832b01f50d3680e821f00610ce68eb80f307761d72184c9b700610b6613b909285a719140184081a1260c4c6bc8080857b018c0a0899e810b0af49d340398d260e2c042858119c602ec37c82930e620b4c01c834d05b100e61c5808500710b66332838909250b4e1c580850b021be434982930e620f0c05d8ce3042a1c0c6e5801501960e240c1830f25f50af615e82d305b23c2a149c38b010a098e2c08ce301760d0a042c38b06d602120f7c7fb187105ae82382c10b5d02e60e3808786d634aa042c1d9143101be419808480d301a40378913015e0fa2037c08700d201bc05c89ad04c5021e05c87e900de01a44d68803006212143eb808701f207bc463408785120a34043832109061eb40b541ef806212143eb81231c2e0d3c0ec8145072e2354145829b06421e9c0b5406f80d20f0c6c1945706ce461443f8293249a)) (q (ReplayFast.packedGroup 6 0x8c0578880804701649d7848b10d200cc232835700fe013c001803100fa008c21483810fd20cec3eb87a9135e00c47328fcb0792328419b80ed007e1654496402390d200cc11893af06ae01643e4824d09e611940478003006211d436683050e961adc39e802305820b6c83e8f99012e0cf2011c031000600fc04b8022811f1f3430f82310b9a266c32b4059a75e122c434803308ca118c1ab807f017a10fc1188003001a1a5c29d853906d607540ec826700b2030c2dd85bd1386105c3e584f30ce602d436683f906e6173443080731cca3f2c04b8337011d030e02c93af10d200cc03f836b001a0754133853b03b21a5c24583570462168405a841706e21c9c00681d50a7200cc23280030cc2195c2e68e651f96025c19b8d191a3636f205ac4290f9626d202cc07f03aa00349d785390d2e122c43480330462048402c8381082e10f202cd3af10d200cc118869700fe00340ea812109621e8c231836b04ce14e429d848b08ca0d5c02780bd087e10a425286f50d920fe432b8d0f0b9a01cc06180590006008c0188097011e0b0419b8f951f0a2f5c7cb409784461fd40e7408f9f3e3e947d48f871f4e3e7409784e5073620dc59d8c012736300a03fc357147a0f9c24d8219016a0f9c9d7803308ca118c04b9409272605841c589af0bc2023c03f8c1119422fb45b38c9b1b1618bc590803080ff178497387f317de304c03f8bab1635023e04b803307ce126c9d7808f08ca4e4c1c589af0b2a149205ac3e70066025c9c9838b135e3992047c00d016a025c0478f011cc9023e05a83e700060b749d7803308ca118c04b808f060210fc06380c91a1e1b84178874a819300c4180829d1f960f241ef833701da4a5442b887b065e0e6c79982e521cd031e143875281871bb419440b580060c041cf93af0c662052051c0b51c19025e2cd8032811f00cc1b7836906f2023c1ab800309260c34180408f80660d5c006837906fe0da41b7800309260c3420a8417045226c429a90b0810315a448982d706960b7a019c3570102091c0194081a75a028c01980971a06122c21f8209043a086434b800d000611d438b80c3011e00c44038899034e0a1c04040c384621dac4d6877107020d4423940a38066025c68181d903aa122c051800d0a7208c438b84b52896270a051c1d903aa00cc00685390a76122c21f8209043a08640188097000611d43be85a70792023c38b8431037e49f40c288072896215442d85e9138603fc3c9894303d61fc464e87330b064ddc9ef8bf711c5025e0018357012e028c061848b1431030e01983ab06ae025c2c080c30006003429c853b057e003c24b81d9172a36f43e783948187000c00685810a720afc0078a191b7a1c5c8ed40a3812e0d5c00185810066003429c853b057e003c1d5849b03b22e541c98dbc812f000c44c803386ae00ca021c36d077100ce04b800312020f9c24d820909263ffc02180331226028c4d7838101ee11ca051c209043210fc23a808e812f0d5c00183010ad2223c3a586e1012d023e29285a71cca275c3fc817319ae2144299404386ae023c1f38042811f000c3f48d17123a4fd42a840439ffe244c16187e900861f9434d85ac80670d5c01982091a0500ce0198473275901f603e82cf058243c2019c00307aa0f846a3808f00d20eac051803307c2023c129848d102d028e129848d159500ce43a857f062223941ee8032811f0f546a381cb00060d5c24d82190ea60a1c01886e1012e023c3f480818dc6020204bc57f111e240411f826f031e3f2a047c2870d2208c437186cd0102144436b4081a5d639942d38fcb0816033414f8337042e31f203fcc1316360f2c650407da13a0b6c85c4065a3d2071c69240439226340c24987e907020824021847304c21e841df85cf12ed010e18089131a06124c35586b7053236ac0018031060a1acc6a587e90702345c10c82090fca11cc30f819d133e1cbc02182c105b642e47cc87ad0971010e01f84b90f5a20b484e403f9f560b3c7c6403d8b5a00f43bd87e2807b16b425187e4801f017c1d580e300fa034c070807f001e08240ec81d5072e38541c6803f12260b2c96d848d093e00f446a8e290d5d00fe03f807d001e07641c6839703aa0384069805f0756038c38d85390fbe473406482bf007e123401e400f810201fc03e80e101a6017c1d585a500861c6c395854d001e187491181d703861dec70a81b90b661bec0d786350f42135c2e985ff0bda022c70d400f80fe017c021849b00fa036c07185390e561c6c01f808101c2034c1d5800f03ba05c42a684950f8a1f7c28e838f0186019437d8243229a099491a8e0d08460a5a007c00f23990206434805e80ff0f9c02f407d8e4a083201fd1e90f92071c01f407ba286435c163906c801f0564007406587ae38a446985a50fc614741cb838f0df600b431a8177076216ac26b85ff2451017e0718725118e1c9410680db01c601a43c580e101a6516c1e1807b064201941158fbf0f5e45943e3937500fa017c73f873f1c2e199c35b815d044e18e427b829706fa020202fc07d0e4a038c10680db00f60c848b287af00be0384069945b0786146c3e885471716460c655823700fe1b143d681e901030f5c23588d507fe0a6c152407f846e00c4483890d1146235c2bd8e170ffa38e41ff843880fb1c94071820d01b6) (q (ReplayFast.packedGroup 6 0x461402640a184621f1436b87e2813f0f0c24080898e6218cc1a189e0804300840a3924c804326dc1e18b6f030e03ac04089e10e320bdc6c187510e7a029c02289b707862dbc0548b8d013e350c13b94570042128404483710185022600191b108de258404e831d01120c5204ec003012a0d7a044c76f063a13940928fbc81030f0c6c1887e8097248c07182e923fd00b6016861d0c2e188c02f80810a76012c2c081c71211012e040871700960224370809c8113000c052808180be022401681c701010226001802d0786345c098405f8006012c01686230c42185c30e83c300be0284063827d04fe0d6423f8245038e075c0ea808908de247c5dd84ab05a211dc4c040c78142017c01680030c46188430b861d08fe09140e3846f12c22352050c05f261200b202fc003009600b41e1853b0e2e1c943a3805f01960276203803e80bf000c0e081c712c211bc1e0404b800600b41e18231046a017c01881c702b900b60a5802d013a031c050823505f6012c29a40c78006050c00285348143052c04e87250e2e1a5401683c301c20d643a380d300221bb429a930102550276001814b0e4a1c5c34a802d0786056404e80a102b6057c063823507de00c409d84831449031e37684f303c2015406780fd018d057e34a803102ba00fc94f8055019d0576001822f041d056e00180a5029502860018725078602842c0409d8e8e02720acc00302961c941e1815923a61c24001871704620c3c052c725014905660168183253d055e3c687e88297000c01691ff02960f0c7df813181961b8420389ad0ea604c43c3827f0776474a0a5c02d041a1c0c2a040e199c615a405d8534819f17e435140c7a4b2464c2ce40a181c2032a04ec58123fe0f0c44c80e1019d00b606d802c81170b0c3ac875308fa1d3a016c08b0a760f0c01682310d3a027405085ad09e6031c13e828104fe034c0a5878704724c1a0a5c7b707763b12069c0030195031e00186150c361d3c37e91db07c61b841f7844c814314ec045802d013a031c4e780030d661ad491482310c36014413f881f23a6221c06987af032a18d405084710661031e366853b0e91027604586150c36091401684070d3a08c4045853b078602743a980b780061b342d680ca813b000c01684070a760f0c1f1802d0d3a09fc13e84070462022c02883c307161d641c08599136a28dc98387290bf6245c001826904fa47d401883330baa16fc11880bd018e23ac07380b7064e101404e86271b8102de13e8003064e02742b887fd08cd02760018ab108d60bf404e842d03dd027600182a518c60a7c05b90b4805b000c04586150c3614ec03486990eb200b4122859900be4c1c2fc878e805b000c04586150c360f0c122805f005a168c065402d81a6000c29d8069260e1b8c028808b0c36185412286990eb2017c3c783ef09a20f0c0a584f5013a07d4001802d133a077411381950392111c665414b89a2461c2818297005a26740cb9194811714ec29b80511386055c2e0858b0b0a050c165814b046a02bc034802d260e022c9c6414b82ae052c0a1c5850286474a0a5c53b05ae052c49a4157800614dc0028624825f000c157412d80060c62095c0030c6e0ad200bc01709fe02a2094c61f0fc90486053812100061fa43b185df0a462f345a58cf525b63072090c00301ce1fa43b1873d014e199c2b986290bbe148c31e8bcd11f6042441e8af30c1e1fe419b84ef18bd046e30f884d0fca03044f0403f87de00fa08bc7d91f8d03ee36b82ee80e3159c28485830bb212a4944807081133b646cd817b011214a2054c0a9012a045a054c00301f602a408d921b1481046e001899301f7000c09085f501f6244454640fb80060f0c61f811b01f6360c5769457168a06141508bc701de4aa439b92fe8243000c1e18c3f023603ec6c18aed28ae2d143228a8d0242312409487bd0f92305c0df81db0c5a37bc62141298006515c5a283c3187e046c07d8645151a0a8428480ef024231240f288c3106e1f943f188b10e0e030429681350a5e129c199862d05263614621412180060eba08dc003023631248d883ae8237000c6c18aed28ae2d1408d8c17037e1f0c96c845910a6000c1e18c3f1b062bb4a2b8b45030a46c44db8c470c7e310c3c985bb07e613b208dc00328ae071c3e487e523d200bc3ca86030172505c92b40c582ee0312084c441032235ec084816c822f1ff4054c0030152309408b8c448153000c622825b0006311400180310152261a08bc7fb18f6000c92d898681f7000c62080fb012a31c207dc0030ffa310207bc18912fd012602280490ad1038629f85690e0208d439086ed0c3e4a7c01c805501c21c9c364925919ca17e497d40e18c2a186c3e58668819f000c3e480ca819b1d7c3ac8394802f0d1482584eb002e026a064c569126e244a063c52902bd030e0e384a4816b1c641c2409780060f1a047c65f075901fe6c183c3161501f60c292388067441c75384e92205008e20e825d21d50036340909706264562001cbad07ce000c00683c306ae00ca001c02306ae244c2b480af00060d2c16b82d5093501661499392806700cc249849b0046000c0e3805908260e341c781d9007215a202cc4930936008c00182bf12261604328800d239a076420b838c807f1ecc3dc879b0aad008e1ab8d0300fe07541ab807f0006) (ReplayFast.packedGroup 6 0x501200ec00d00160f0c319801d01aa26dc012805b1b0646c408280a728ae01ac08080cd0fe603f42bf84dc819b02a435e85e500f204f40e8857509c2160c0b480cd0f26061408a92a8827b3a1c76b8ebd05c21f6449241018152013408680cb018e01e40768461198a39c476486130cdd01ae00e8025020a029c8d88d8300b602a44db80d5078601ac0b3804d021a050c03c84a91daa0534767406b803a00940829457014e016c05489b700160f0c035810125b648c4023410582aa087c6a688f6820301ac6c1805b0152007406a83c30fe6076c69e80fc80d7360c02d80250e7626dc00e80d5001a002c1e18745029a19142b483b3014e1d5401787f3015204ac0ed80fd0392113a02dc025136e003400583c3099a17cc99b8da5103e01442b44025803a18cc0128155043e24444878687236d009600e800b28ae009438188830e9d0076006800b1226515c322801d01f2220a00ec0a7001a002c489820d0786220c4638367024646fc1a7400d8462002c1e18633001a00740808105027a0bcc3a694570e76184c2ad91bf127201ac6fb83390152011c0e3805b0cad04f6082810128ae360c00e800d00160f0c4db924d230a1d4c0798dfb028a02a45c682e7008e4e4c1bf8420820b0404006800b0421040600e823103de04140cc804f027a0404294817103b906660f7801d001a002c1ac819883df0074006800b07860adc0cc827f1bee002c006801d07860adc0cc827d04fe029c8d880a923ae026c3a481991b4607c40b288890aea120c3d6816683331d341968300803b0034005801d0ea5000e00181988173000c05c40878006021a0f5c00305f9079e00181e6800f000c00341e980060a9a0c9c00303250796001840483b7000c2aa41d780060d520e8c0030bd5073e00188a081b3000c06c41cd80060ed20bec00302f9072e00187808393000c4b2404d80060132056c0030159070e00188968373000c1d041b3800629c20d7c003104506b60018ab0834f000c6b041a1800638e20cec00318b9024e0018092832f000c1524195800629420c8c00307a1063e0018a3a800b000c002418d8006281a0c0c003140905ee0018a1082e7000c506416f8006089a0b6c003189505a60018b4682cf000c628415f800631620aec00318a9056e0018af082b3000c60d415380062d220a5c00318ad051e0018af28287000c62f41418006316a09dc00318c904c60018c668257000c629412580062bba086c00315ed03f60018af881d7000c61040e980062fca071c003183103860018ade81af000c60f40cf800611ba066c0031791032e0018bd0818f000c5a740c380062d3205dc003167102960018b4a8147000c5a040a180062caa04fc00316a102760018aba80db000c23840638006318a030c0031845007600e806100c60b9c0018053038e34aa031c003003a018400c863300a6071c44f8d2a80c3187c4b3401d878600748c291d70152003413f8053008d0076006800b0ea500361e18633001a259c30c861f003a029c143828100c2013c1e6401d801a0d64143821f02a50036348823100160f0c006873b0e8a184c926801d020a04f4180832d27ee035c148401d801a0f0c309873b0d2208c400e87c127ed00761e1800b001a1d1470e8300801b002c140874e8017000c0058741249a25d400681f708de00744f087c90c7e23f42dd855d0c4234aa00ec003001a002c3a0924d12ea07dc238846f07861a2c1b49013257e1574398861f0c4218fc21485bd06d20f5c074819d131d005e143828f072e1b84147828723660e32006c00b0e8249348c289750d1618fc2dd85f7257e00340318141051e4ae43668287002d003600587410c7e16ec2ae85170c42187c95f85b712ea1d1c319864528ae04346fd806d003a003470391d906e210aa00ec6210c3e27845c48293024e0782006c00300161d0431f85bb0aba187c12f8645014e17dc8d8918501521d1c00e8079001a0254168400d8006002c3a089750c8a515c31f85bb0aba145c086806d014e17dc8d8918501520f0c3a3809d030215d4006401d9d1a027200bc39704f20e32005c00b0c42187c31f85bb257e16dca2b83c3003a37dc4db93bd015218cc023843b002e097c5cb847905d61d4439e83710dc9005e00183c3003a37dc05489b7277a515c023800b0c42187c31f85bb257e16dc31984710142196c00b809f08f20baca1e40a18016187c31083c3003a37dc05489b7277a515c023843b0c7e16ec95f85b70c66022423c86e505d61cf41fc8a648113000c6954047800611bc4b081fe802f000c214842706ea11c2005c63f0b764afc2db924d0c8a515c1e1801d1bee26dc9de80a9279615742af8743125e011c00b86970f82000c23789610015005e3198581002e07646de80cd0dc9011e19693f70e461f02012c0a30ac100863bf84e90575007600e83c3136e00940108b6f04620be404083a70db6051c1bd85ca804b1c8c8c28645010100761e18645003a1c8c4db8b6f004a360c19f8883042a1d442c0873d22f61b949c980470c7e38ac2de83890ec1009617f801d8786009400e823104fe1d44379873d0aa60284398401d804a0f0c00e87430de6160405d8088803b00749264025a49a191434b80a5003b25d43a891cb028a00943f7801c814b000c349869707861d0c2c08085277226248d880d50f4e)))) (q (q (ReplayFast.packedGroup 6 0x71c1f283ef0dc216c4207817703da06d4279808905620022008c12f0062005c011888308ba034c370839901aa09743fb842d07de0f9461d81c700220644207817703da06d4036827f186a06da008c0170062008c44187f7085a30ec0e380d3135a1ddc37083e500220fbc4998061193a006c002825d025e11743cb8333002a029c06a81890bba010c4238849111a1b1c1d1835d00de04b401686730ed2325c32387371fea02a2037c3ef0c5a21e42c9880d0152129c13f80be808706241f780f7035202a4039823880470e6400a80a7025e034c01183370dc20fbc17f8d730ea1008e00d812f08ba0e6400a80a7002e03540698023010a01b4076910b200a3e8c3c2816f022607b439d8042804704bc22e800507320054053801701aa034c01881c1081e064437083ef07ca26b40088777004604ec02187331ae600ec17f814b086203c422180d7042602a409686470ed1010e4ee80d28047034c1f786e11266018400a80a7002e0354097825d0fee008c80081a11f3e03c464b803b02ea4bc4021403b8e761cf43b5401b990a034a00ac0d3190a005401d8096802b006c00a825d083a01841ac80d3238a0f6c021c323015a43b201dc061032a006c00a812d0c5a034c03781910bba097420e803108f60d6400b80d507321e5c0c4803b0e66010c3f880ff011a0c8c05680b1220502361ac85f90dbe469c45692bb0de6026c0469258808718b42ee8583127624f4363884b11c621e42c981a909860d04054403b81a60d644ee401b86b2005c09780d3006204ec3e9801b012e1e5c22e803b0fe21ccc4ee403b80c20654069806f0322177400a812d0062005c09d87d70fb624ec36388790b262e7c054401b802a04b400b813b00c206541ac80d501a600c48e2801b1c5202a401a80430862035c0e383690166196439d803b0e9d010e1ac80430e761c643a7404387b61e741ac872d0b7616fc2e580b3019e0944127804281671e741ed872d06d247d41fc826b0daa026a058c06d040e401a01ac017025e04ec0a587371295005e06980d9002e02a42fc86df006a0d648d38175115a1bcc11280150dda1ec4046c6f30bf2168c2ab8187016500d63fe80a701a6005c054812f0b4647140ca8097006a14840eb4035802e02a406986df0bf2036428a803e802f005c2b98579025a029c00ac35901b6005401a85810ad2037494581aa802f005c0c8817d002e06440ca80d30bfa04bc97e930115921d8c2e880971b260584948808d014e25f41028085994e02c200bc4db01a6034400b8079014e0d64030819501be04b400a80db010a190206fcc850a450346069884b11ea4d1406f40178bbe034c3fe8061032a189c9a288f30d8e034400b81610346321c2cb40d1832a4d1447a84db01a604b405680d1112501862d180d2802f04bc313934511f620f407c80b1002e07f43fa806081f3070425e888503c2029c19b92a081e723fc0ca40df8b46065206cc7fd0395035652687f702e502c60e7809e8137155c376836481233a74167895922b9023e76e84e722bd020627584e51da20b3c74d405b8b4a386c15481ff0151015e06c81cc80ab1c9401693750fc900ee058808f0e621be425240098122002201ac02d01b9005632280db002a42c42a28725071626b40694015805a005426487790c9e37cc1a94015805a3302000c00100ae0a2c13a801501aa3aba00ac057010200c2000c05b00ae00ec00080350062005473182e31d0a09a413e809b1d5d0056018803500ae00ec06f8031006a015c169803b00be002c04080150be6140c5148748802b017400a805527260aca06fc20d04d209f404d8164806b015c02f805705a6037c140803481bf014416988950076029c07c892d069e048c463403b80ae1d1c01d405785a6029c1fb8057006202ac1e1800b28ae0d9c087405785a6015a066d1d700d34ac407940578556029a01dc03100760f0c02b805b061212ea02bc05b002a014402a805700d208343a4939322f501a602d806900774614018403580b6220c02f80350152475c02e801500a200ec034c0cd006100ee000833508962ddc275803a80bb475c98e814f00d100d602d888300be0174184803501be004c00a80550222002c65581c281bf03cca0391fd0d3201a202ec05b1106017c053830901e60174154919100d10176079805d01be0cd43028123023e398a06fd407002a06aa02ec05d1a21035604d80308197002c04a81ae81370f0c04d83c5230a032c8eb8296819b0f0c4db93bc8197016c04dc7470e8a00c4000800b0c8a02047478ec31d7a1ba42a58e6f28ae044a01dc03b1d0902063a38645136e0f0c44182810dc601a40549313014e01e40058d8328ae04fc0898fb509ce3eca035c0d313c24b6c033c7fb0ffa30e202dc4ff013602a2026c6cd0941007627480a8802f071c2ca81dc801b05fc02281e28017005c053800b001a00740268911020a05542dd87030ab9013648981490419005e00b8025a30a02a200bc11909b6009406a8017003a003400583c31b0646c4a2b833f009a032c063923500ce13740768131022e3ed2012c01d001a002c489820d0102220a00bc4db02320074006800b004a067c19f9457002e0204033820c802f136c00e800d0016220c2b480df09ba49343a981d9002d009626d801d0016360c3f980fd249a18fc68b8129057a) (ReplayFast.packedGroup 6 0xb3486b400f803a0054054872500be14f4381801b001d007600191b1002a02a41ac80a70ade15d46c1924d0416002c3528b0302da2d5c641881b1855006e140827f00020204490808f09ce0b3c86a4017850201a427f4015a30a000a009cf651cce3d9c27f801c80230254001400d80f2061404c84b702b9002602c91e8800f0d0c02b80cf0591001602b80cf02d5000e002921b00050016001800722ca1f240dc91e903164b6c0e3802f0ec61a4c3838715000a360415681e50012029c0608cdf0152133c365800d272607e41c18a3709f616dc44f400d800a3f3c36584cf07da13ec02285b7024d002601792db031647a43e483590d9e00e405c9392800f0024001800d032e4a142d2801102e6144437d800706b21b3c02a80c31d6e004c39e8751123606b406786cb053e0c2c0ce90ca8027000c004800d032e16940f2800700aa06e400881730d9e030c0df8063002e06b2003c00d0022001c0a580a70012065c0318793002601540014013835a06e40f38014800f000c0068197250a00440b985110df61f0c2d281e50b062e2c39e84d3037218b400980c3037e001c00d81c50156009c0ef817702dd006e0018009001a065c2d281e50b0600443e1928502e6144437d873d09a62e2c0dc862d0026030c0df80071d6e029c06082b9003624b40d680cf0361006e001800d032e4a1400881730a2216940f285830f861bec39e84d3171606e43168013018606fc6fd8007814e000c6f08565000e141c308811a8027000c0048031001a4a1400881730a221bec269873d1716070408489150572006c009899d03c235b4022804f0ac606840f5858f02d61d1c02d4013a50a144437d873d0026007c085894e803707049c18367048500463fc8003001200340cb85a503ca00440af801b014e15c49a288f11192008c02a81b88047142404181ac80371f0c0bd80030b4a07943678055018e06e40df846c8023000c004800d250a05ec28886fb0b4a07945c5873d037200441ac86cd0ea10046269873d0bae189c053857725da030447988c502364a6c2b280a9024212a43838810801b0024018842d00cd002600189e10fd204a4004801b14424a143bd800d0022144425093cb03cd006e0048ba7000627843f487e511f2022c0dc8359014e079c2bb81730e5100464f08129007a150400889ce802f052c3c987c308190046179804a8013220c001800913c201ac12e841d0fd21f943e3803107660e041c58387253e438c1768150801b278400687e88013000c4f087e90012029c006c3591ef62efc1c585688013000c004801113c21f9400680b7000627843f287c50012004400680f5032e1fe43c988f9037206b400a814b0e7a220c3a540158a121cdca2080f1257900463fc8172801b4a14001400982f6018c00189e10fd21f9447c81b90f8a1f1c3b1815703ca364c291800902c202a405380e5253e17b49714009800627840ab81e502f6018c3f487e511f206e43b18129268a148c47880a911921cbc0af8509010606ca001c0d30012025c3ce93010062005c00180110046002404b80d3238a02a41ed825d08f6005405380d5025e064403c801b033600340168eb103ee39b40788035117a255201ac0d3002e035400a8009012e000c0188011004600b48e280a9014e064403c83db00c2097405683471d6500b61ed91c50dc231843bb888305fe0e9471586e50091008e2168433187500360e08e7903f600345c6401b82de033c80840118012025c0698003238a02a412e803108f60054053812f018a11a40c8808501da255ca21400381a61b840118011002e034c00480970f3a0054053926f03222dec054801b00f21ecc3dc85ef005a000c0ce93131d9d00b6069801b1266004400b80d50a1e4afc9e5826a8047002404b80d307b6034c00480970f3a473c05486e1126600d446e883b002a01cc008801701aa008c053802d0005008e004809701a600442ac8c610dc2005c09d8015014e03540978031004604dc07380ed010a080c06b8139086202f444183d9016a1ddc250403581a6002404b8ac90bde06540088031002e04ec3eb80d510f204b4016c03b2341008e0698009012e2b242f781950022156437080a90062005c09d87d70fb2005405380d5025e0ccc19b88bd025a337c05e80b50ed5006e069800907b6025a008c009012e034c1ed812f002a029c00b814b01e200c409d87d70fb6034c00480970f3a473c05481930f3e232c46886c7107a004456493010baa17bc0c8819500f2165c0b081c3017a04cc6e3401181a6002404b879d239e02a4096803501e5002600a80a7002e04bc008801b029603c4004401b81a604bc00b80d5002a029c011803111061e5c22e801102761f4c00d80370dc20fbc4998061032a1f5c3ec91a1025a030466f82390151002600d80310046220c00b8011027601840ca80d301aa10c406b8009032217740c4858307de1f4c3cb8015014e04bc39b83bd042624f409688e3005a131480b80a8806f0fbc399803b0fe208e40a5893f0152064c07888cf2339006e06980310046220c00b8011002a029c06a812f04fe09cc00d803f0076052c01b80f1069236bc1a7403f804609cc00d80d30dc21d2200dc0d30dc2008c4418017002204ec1f78933002a029c06a812f0e86006c38b92bf025a0f4c0a5401b8dc200fc532876a8013)) (q (ReplayFast.packedGroup 5 0x9400a802b00fe00bc095402b803a005401880ef000600942b780bd1b06001c00f802b288a20dca2a8095024900c600e801b017a000c0128d8328ae00c4019801102d100ce2ec80150ade12a403a931700f21d8c0048ac0806300440184005803a01440028dc50d324d32018c00328ae26dc052401b803a004c0ec80bd00060094a2b800b002a006c03c85e7002200c40a9816900ea18c4052933508bd00c600e80110006009400a801b00f202f4a2b800b006207a40b694550ade041c26288370c1a0c0a018c0150006009405e801b00f200b4001801100161fcc8d8815e805f01e42b78107098a00bc30691a8805f01e446688d1109620f403e84870271006e00981d9017a000c0128d8328ae002c00a8011003500b698d92652641006e00e8125013a056c318931b119623149d284a7095236140a340158036000a000c001002900ae1fd81a680530fec0c74027838e0052011d3930029007e96d80158022008c37080030046005414280e8802b0054a2b8002802b004405183990d5e000c0088023002a0f0c005801f004a038c0ac80ef05e9008e001801101d60054a2b800b004a028c0ac84f10037006c92640218306078200ac01500060254070401fa346006e10f80a6803318bc03840178bb2040a007c62d02390006000802e80131fa4003c00113c1001626d84ba8003003c0008d170fca1fa43e387c901920e2c002891d000607741058057019e1642002c0050003002444c8001001e08a44d88009000600ac00340098002003c00440018e4a000200acd83000500060008045002e35b40018d83230a0cfa000c00f00020b0c3f287e90f8e1f243e280c9002a000c1c3874b00160b12002c00f0afe0c02000c0030032000400d924d28ae075400287c9010d0016007880f0009006e00c800f04c5006600c8725002e006c9ea82b7019a01940018001002e003c8c294570152032c02b80cf00660b047c9401b80321c940008017001e092c00191850152017400d80210459006e00780091131006611887150d9a03ea00bc01900250056348804c80274934001400f802a005c0078d11002e00540078003050209fc8c283c30152475c0094019843e000a00bc7030052000c00a86330fca1be4020892903a61e5200ac015015e06f41b5801586b2000c1e180031b06005400b8019230a21fa00cc747001e00648c284c68033000403d84ff01523a741638362802f1d1c319801904fe013c15b8017279e014c05491d70f92011a00ac00f118e005400d827f002e02a48eb8091000100761e180028037435c8b082cf2285005614088c68027000400a8013059a3a7200ad1431ece) (q (ReplayFast.packedGroup 4 0x54052862d0952005c2c987630012024a002c01d000e000ca2b81690016009400a87c3000a05842d180a50952005c3034005803a000ca2b8007000a486c04f8169001600940f081bb0032269c0524007803a000c012800b098a001400a8011000e179c0c28099136622ac2788161078a1aec01181bf0932194c0b387910505001e00e80110016000c0128d83002a049400680fd000e2e8c00f400d8006360c00887f323620432005c005000600946c1800b002a003c009800700122efc3b18011003a05840ad816d03060032009c01d001e000c0058d830022056c0c280250bce005403c816d000a004c013802302c2069442486c70c0e00840ae4013803a000c005801102821fcc0af8025002a05b42ba800f1b06056c0c285e700f206040c692d910a6215436388bf109606942d1815d147221e4138807702c6142c286876704b1003e00194570016006a002c00328ae002c0078013000a006e0088152802700740078003001600440b64005801e000c00d800b000a00440a0400580060094007801303b200146c28d830016001c004801f0ec600a4008815b02ba0d6c66b400f802607640018025000a361400d80bd1b0600542b7803101de00ac016931b00f2234442d883d026a003c58b8147000e05e400f402b803a00c400d80bd0006) (ReplayFast.packedGroup 2 0x22001c0019457001600940028001013e00243df80a1003a05a42a789b9017500260019457000e0014000809f0fe6031a002c003004a360c0039457013a179c00a8079001613142b7800500122e0400e800328ae00940058007002a05a445d88c91a620282004c01d02d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35599 : (runProg 6 (evenMask 217) (s35599,get4 s35599 0) p35599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [30, 57] [40] 0 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h63 h64 h78 h84 h87 h90 h94 h104 h110 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3277 64),(R Z7333 u16 16),(R u1 Z3 1)⟩,⟨Z775,Z4556,Z775,Z775⟩,⟨Z1471,Z5673,Z1471,Z1471⟩,⟨(R u45 Z2298 45),Z6524,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3547,Z7504,(R Z166 u20 20)⟩,⟨(R u84 Z1028 84),Z4846,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1636,Z5818,Z1636,Z1636⟩,⟨(R u49 Z2528 49),Z6780,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z330,Z3773,(R Z7658 u94 94),Z330⟩,⟨(R Z1145 u94 94),Z5027,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1887,Z6082,Z1887,Z1887⟩,⟨(R u113 Z2725 113),Z6933,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4200 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1342 90),Z5451,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2102,Z6336,Z2102,Z2102⟩,⟨Z2984,(R Z7073 u94 94),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,(R (R Z7368 u16 16) u94 94),(R u65 Z26 65)⟩,⟨(R u78 Z819 78),Z4612,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1513 u94 94),Z5714,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2326 109),(R Z6586 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z194,Z3598,Z7570,Z194⟩,⟨Z1051,Z4878,Z1051,Z1051⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5866,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),Z6814,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,Z3842,(R Z7733 u94 94),Z359⟩,⟨Z1162,Z5217,Z1162,Z1162⟩,⟨Z1956,(R Z6134 u94 94),Z1956,Z1956⟩,⟨(R u120 Z2772 120),Z6961,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z579,Z4244,Z579,Z579⟩,⟨Z1371,Z5481,Z1371,Z1371⟩,⟨(R Z2203 u110 110),Z6386,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u107 Z3045 107),(R Z7109 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,Z7421,(R u1 Z44 1)⟩,⟨(R (R Z907 u20 20) u26 26),Z4682,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1575,Z5754,Z1575,Z1575⟩,⟨(R (R Z2483 u104 104) u110 110),Z6640,(R (R Z2483 u104 104) u110 110),(R (R Z2483 u104 104) u110 110)⟩⟩,⟨⟨Z263,Z3656,(R (R Z7599 u94 94) u104 104),Z263⟩,⟨Z1097,Z4935,Z1097,Z1097⟩,⟨Z1782,Z6000,Z1782,Z1782⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6852 u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z384,Z3885,(R Z7779 u94 94),Z384⟩,⟨(R (R Z1224 u20 20) u56 56),Z5258,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R (R Z1993 u104 104) u110 110),(R Z6212 u104 104),(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,⟨(R u120 Z2867 120),Z6978,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4359,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1411,(R Z5537 u87 87),Z1411,Z1411⟩,⟨(R u107 Z2232 107),Z6432,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3115 45),Z7147,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,(R Z7456 u94 94),(R u1 Z102 1)⟩,⟨(R u84 Z971 84),Z4781,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u63 Z1592 63),Z5777,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2511 113),Z6719,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3716,Z7628,(R u78 Z291 78)⟩,⟨Z1113,Z5003,Z1113,Z1113⟩,⟨Z1843,Z6046,Z1843,Z1843⟩,⟨(R u120 (R u84 Z2672 84) 120),Z6886,(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨Z459,Z4032,(R Z7833 u104 104),Z459⟩,⟨(R Z1275 u26 26),Z5296,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2046 u104 104),(R Z6276 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2942,(R Z7007 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4480,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1446,(R Z5563 u87 87),Z1446,Z1446⟩,⟨(R u43 Z2248 43),Z6468,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7298 u16 16) u94 94),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R Z7339 u16 16),(R u1 Z9 1)⟩,⟨(R u78 Z806 78),Z4564,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1475,Z5684,Z1475,Z1475⟩,⟨(R u45 Z2308 45),Z6540,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3559,(R Z7522 u94 94),(R u84 Z175 84)⟩,⟨(R u84 Z1032 84),Z4856,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1656,Z5826,Z1656,Z1656⟩,⟨(R u49 Z2532 49),Z6789,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z341,Z3795,Z7663,Z341⟩,⟨Z1150,Z5033,Z1150,Z1150⟩,⟨(R u45 Z1892 45),Z6092,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2754,Z6938,Z2754,Z2754⟩⟩,⟨⟨(R u43 Z522 43),Z4214,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1349 90),Z5461,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6352,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2989,(R Z7086 u94 94),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R Z7379 u16 16),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4626,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1517 u94 94),Z5723,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2331 45),(R Z6596 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3604,Z7574,(R u1 Z206 1)⟩,⟨Z1064,Z4886,Z1064,Z1064⟩,⟨Z1742,(R Z5968 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2588 49),(R Z6823 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3849,(R Z7738 u94 94),Z366⟩,⟨Z1166,(R Z5224 u87 87),Z1166,Z1166⟩,⟨Z1964,(R Z6148 u104 104),Z1964,Z1964⟩,⟨(R u120 Z2776 120),(R Z6965 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4316 u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1388,Z5491,Z1388,Z1388⟩,⟨(R u43 Z2212 43),Z6404,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z3065 64),Z7113,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R Z7428 u104 104),(R u65 Z64 65)⟩,⟨(R u84 Z922 84),Z4698,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1580,Z5759,Z1580,Z1580⟩,⟨(R u49 Z2491 49),(R Z6664 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3680,(R Z7603 u94 94),(R Z272 u14 14)⟩,⟨Z1101,Z4963,Z1101,Z1101⟩,⟨(R u43 Z1793 43),Z6010,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 Z2659 120),(R Z6857 u104 104),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z391,Z3982,(R Z7787 u94 94),Z391⟩,⟨(R u84 Z1238 84),Z5270,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1997,(R Z6234 u16 16),Z1997,Z1997⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z6986 u104 104),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4384 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1420,(R Z5543 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2236 107),Z6440,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3141 109),Z7167,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,Z7464,(R u65 Z118 65)⟩,⟨(R u84 Z1016 84),Z4808,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1610,Z5790,Z1610,Z1610⟩,⟨(R u113 Z2515 113),(R Z6732 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z302,Z3724,(R Z7643 u94 94),Z302⟩,⟨Z1124,Z5009,Z1124,Z1124⟩,⟨Z1853,Z6054,Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R Z6892 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z483 u26 26),Z4044,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1281 90),Z5305,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2051,Z6296,Z2051,Z2051⟩,⟨Z2958,(R Z7023 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4504,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u90 Z1451 90),(R Z5574 u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2252 43),Z6478,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),(R Z7317 u16 16),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R Z7354 u16 16),(R u1 Z18 1)⟩,⟨Z811,Z4578,Z811,Z811⟩,⟨Z1492,Z5699,Z1492,Z1492⟩,⟨(R (R u45 Z2312 45) u47 47),Z6554,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩⟩,⟨⟨(R u84 Z181 84),Z3575,(R Z7534 u94 94),(R u84 Z181 84)⟩,⟨(R u84 Z1036 84),Z4861,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1672 u94 94),Z5840,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2552 113),Z6798,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3811,Z7680,(R Z349 u87 87)⟩,⟨Z1154,Z5040,Z1154,Z1154⟩,⟨(R u109 Z1924 109),Z6112,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2759,Z6943,Z2759,Z2759⟩⟩,⟨⟨(R u107 Z547 107),Z4222,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5466,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2175,(R Z6366 u94 94),Z2175,Z2175⟩,⟨Z2999,(R Z7098 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,Z7412,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4640,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1528,Z5735,Z1528,Z1528⟩,⟨(R u45 Z2337 45),Z6616,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,Z7584,(R u65 Z227 65)⟩,⟨Z1088,Z4892,Z1088,Z1088⟩,⟨Z1768,Z5978,Z1768,Z1768⟩,⟨(R u113 Z2605 113),Z6840,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3866,(R Z7769 u94 94),(R Z375 u16 16)⟩,⟨Z1172,(R Z5230 u87 87),Z1172,Z1172⟩,⟨Z1968,Z6160,Z1968,Z1968⟩,⟨Z2785,Z6969,Z2785,Z2785⟩⟩,⟨⟨Z613,Z4331,Z613,Z613⟩,⟨Z1399,Z5500,Z1399,Z1399⟩,⟨(R u43 Z2223 43),(R Z6416 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3099 u128 128),(R Z7137 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,(R Z7444 u94 94),(R u65 Z68 65)⟩,⟨(R u90 Z927 90),Z4722,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1584,Z5765,Z1584,Z1584⟩,⟨(R u49 Z2499 49),Z6682,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3688,Z7608,(R u78 Z281 78)⟩,⟨Z1105,(R Z4972 u87 87),Z1105,Z1105⟩,⟨(R u107 Z1819 107),Z6020,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u84 Z2663 84),Z6865,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z402 u104 104),Z4008,(R Z7792 u94 94),(R Z402 u104 104)⟩,⟨(R u120 Z1242 120),Z5275,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2018 u47 47),(R Z6244 u16 16),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),Z6997,(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4402 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5548 u87 87),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2240 107),Z6452,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3158,(R Z7184 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z139,Z3505,Z7479,Z139⟩,⟨(R u84 Z1020 84),(R Z4816 u87 87),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5797,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2519 113),(R Z6742 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z310,Z3758,Z7648,Z310⟩,⟨Z1131,Z5014,Z1131,Z1131⟩,⟨Z1862,(R Z6066 u94 94),Z1862,Z1862⟩,⟨(R u49 Z2700 49),Z6904,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4080,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1287 90),(R Z5421 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2058,Z6304,Z2058,Z2058⟩,⟨(R Z2972 u26 26),Z7040,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z752,Z4524,Z752,Z752⟩,⟨(R u90 Z1455 90),(R Z5584 u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2272 107),Z6486,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (R Z7323 u16 16) u94 94),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,(R (R (R Z7364 u16 16) u94 94) u104 104),(R u65 Z22 65)⟩,⟨(R u78 Z815 78),Z4592,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1506,Z5709,Z1506,Z1506⟩,⟨(R u109 Z2322 109),(R Z6574 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3585,Z7561,Z185⟩,⟨(R u84 Z1040 84),Z4866,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1676 u128 128),Z5850,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2556 113),Z6810,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3817,(R (R Z7699 u94 94) u104 104),Z353⟩,⟨Z1158,Z5048,Z1158,Z1158⟩,⟨Z1939,Z6122,Z1939,Z1939⟩,⟨(R u120 Z2764 120),(R Z6950 u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4230,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1360,Z5471,Z1360,Z1360⟩,⟨Z2195,Z6376,Z2195,Z2195⟩,⟨(R u107 Z3028 107),Z7103,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3394,(R Z7417 u104 104),(R u1 Z40 1)⟩,⟨Z883,Z4664,Z883,Z883⟩,⟨(R (R Z1542 u14 14) u26 26),Z5744,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨Z2435,(R Z6630 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z237 65),Z3649,Z7593,(R u65 Z237 65)⟩,⟨Z1093,(R Z4923 u87 87),Z1093,Z1093⟩,⟨Z1778,Z5990,Z1778,Z1778⟩,⟨Z2626,(R Z6848 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R Z379 u16 16),Z3881,(R Z7773 u94 94),(R Z379 u16 16)⟩,⟨Z1209,Z5248,Z1209,Z1209⟩,⟨Z1979,Z6188,Z1979,Z1979⟩,⟨(R Z2810 u56 56),Z6974,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z617,Z4350,Z617,Z617⟩,⟨Z1407,(R Z5522 u87 87),Z1407,Z1407⟩,⟨(R u107 Z2227 107),Z6424,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3103 u128 128),(R Z7141 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z7451,Z88⟩,⟨(R Z959 u20 20),Z4748,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u63 Z1588 63),Z5771,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2507 113),Z6696,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3707,(R Z7619 u104 104),(R u78 Z287 78)⟩,⟨Z1109,Z4993,Z1109,Z1109⟩,⟨Z1833,Z6036,Z1833,Z1833⟩,⟨Z2668,(R Z6871 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z414 1),Z4024,(R Z7805 u104 104),(R u1 Z414 1)⟩,⟨(R u120 (R u84 Z1246 84) 120),Z5286,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z2038,(R (R Z6258 u16 16) u94 94),Z2038,Z2038⟩,⟨(R u113 Z2924 113),(R (R Z7003 u94 94) u104 104),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4416 u87 87),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u90 Z1442 90),(R Z5556 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2244 43),(R Z6458 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3173 64),(R Z7257 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨Z159,Z3521,Z7489,Z159⟩,⟨(R u84 Z1024 84),(R Z4821 u87 87),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1627,Z5805,Z1627,Z1627⟩,⟨(R u49 Z2524 49),(R Z6769 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z321,Z3763,(R (R Z7654 u94 94) u104 104),Z321⟩,⟨Z1140,Z5019,Z1140,Z1140⟩,⟨Z1879,Z6074,Z1879,Z1879⟩,⟨(R u113 Z2714 113),(R Z6919 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4110,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1335 90),(R Z5429 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2067,Z6320,Z2067,Z2067⟩,⟨Z2978,(R (R Z7062 u16 16) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z767,Z4542,Z767,Z767⟩,⟨(R u84 Z1459 84),Z5667,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2276 107),Z6506,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 (R u63 Z3270 63) 64),(R Z7328 u16 16),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3280 64),(R (R Z7334 u16 16) u94 94),(R u1 Z4 1)⟩,⟨Z776,Z4560,Z776,Z776⟩,⟨Z1472,Z5675,Z1472,Z1472⟩,⟨(R u45 Z2299 45),Z6526,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3553,(R Z7506 u104 104),(R Z167 u20 20)⟩,⟨(R u84 Z1029 84),Z4847,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u64 Z1638 64),Z5820,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2529 49),Z6781,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z331,Z3774,Z7660,Z331⟩,⟨(R Z1146 u94 94),Z5029,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1888 u104 104),Z6084,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2726 113),Z6934,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4206,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1343 90),Z5454,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6340,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2985 90),Z7078,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,(R Z7373 u16 16),(R u65 Z27 65)⟩,⟨Z820,Z4614,Z820,Z820⟩,⟨(R Z1514 u94 94),Z5715,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2327 109),(R Z6588 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3599,Z7571,(R u1 Z195 1)⟩,⟨Z1057,Z4880,Z1057,Z1057⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5956,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2577 49),Z6815,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z360,Z3843,(R (R Z7735 u94 94) u104 104),Z360⟩,⟨Z1163,Z5219,Z1163,Z1163⟩,⟨Z1958,(R Z6136 u94 94),Z1958,Z1958⟩,⟨(R u120 Z2773 120),(R Z6962 u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4246,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1383,Z5483,Z1383,Z1383⟩,⟨(R Z2204 u110 110),Z6388,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3052,Z7110,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,Z7424,(R u1 Z45 1)⟩,⟨(R Z908 u26 26),Z4684,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u63 Z1576 63),Z5755,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R (R Z2484 u110 110) u128 128),Z6646,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨(R Z268 u14 14),Z3671,(R Z7600 u94 94),(R Z268 u14 14)⟩,⟨Z1098,Z4956,Z1098,Z1098⟩,⟨Z1784,(R Z6005 u104 104),Z1784,Z1784⟩,⟨(R Z2652 u20 20),(R Z6853 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z385,Z3886,(R (R Z7782 u94 94) u104 104),Z385⟩,⟨(R Z1225 u56 56),Z5263,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z1994 u110 110),Z6216,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u120 Z2870 120),Z6979,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4360,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1412,(R Z5539 u87 87),Z1412,Z1412⟩,⟨(R u107 Z2233 107),Z6434,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7149,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,(R Z7457 u94 94),(R u65 Z115 65)⟩,⟨(R u84 Z972 84),Z4782,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1599,Z5780,Z1599,Z1599⟩,⟨(R u113 Z2512 113),(R Z6722 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3718,Z7633,(R u78 Z293 78)⟩,⟨Z1114,Z5005,Z1114,Z1114⟩,⟨Z1844,Z6048,Z1844,Z1844⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6887,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z463,Z4038,Z463,Z463⟩,⟨(R Z1276 u26 26),Z5300,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2047 u104 104),(R Z6278 u16 16),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2946,Z7012,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4484,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R u84 Z1448 84),(R Z5567 u87 87),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2249 43),(R Z6472 u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(R Z7303 u16 16),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3318,(R Z7341 u16 16),(R u1 Z11 1)⟩,⟨(R u78 Z807 78),Z4568,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1477,Z5685,Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z6542,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3561,(R Z7531 u94 94),(R u84 Z177 84)⟩,⟨(R u84 Z1033 84),Z4857,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1657,Z5829,Z1657,Z1657⟩,⟨(R u113 Z2549 113),Z6793,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z344,Z3797,Z7665,Z344⟩,⟨Z1151,Z5034,Z1151,Z1151⟩,⟨(R u45 Z1898 45),Z6094,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2755 u56 56),(R Z6940 u104 104),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4216,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1353 90),Z5462,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6356,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2990 90),Z7091,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,Z7398,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4628,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1518,Z5725,Z1518,Z1518⟩,⟨(R u45 Z2332 45),Z6604,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3613,Z7575,(R u65 Z221 65)⟩,⟨Z1065,Z4887,Z1065,Z1065⟩,⟨Z1754,Z5972,Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z6826,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z369,Z3854,(R Z7739 u94 94),Z369⟩,⟨Z1167,(R Z5225 u87 87),Z1167,Z1167⟩,⟨Z1965,Z6152,Z1965,Z1965⟩,⟨Z2777,Z6966,Z2777,Z2777⟩⟩,⟨⟨(R Z591 u16 16),Z4328,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1391,Z5494,Z1391,Z1391⟩,⟨(R u43 Z2214 43),Z6406,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3067,Z7114,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,Z7429,(R u65 Z65 65)⟩,⟨(R u90 (R u84 Z923 84) 90),Z4700,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u63 Z1581 63),Z5761,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u49 Z2492 49),Z6674,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3682,Z7605,(R Z273 u14 14)⟩,⟨Z1102,Z4964,Z1102,Z1102⟩,⟨Z1807,Z6012,Z1807,Z1807⟩,⟨(R u120 Z2660 120),Z6858,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z393,Z3984,(R Z7788 u94 94),Z393⟩,⟨(R u84 Z1239 84),Z5271,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2006,(R Z6236 u16 16),Z2006,Z2006⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6992 u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4388 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1423,(R Z5544 u87 87),Z1423,Z1423⟩,⟨(R u107 Z2237 107),Z6442,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3150 109),(R Z7175 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,(R Z7468 u104 104),(R u65 Z125 65)⟩,⟨(R u84 Z1017 84),Z4810,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5791,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2516 113),Z6736,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z306,Z3733,Z7644,Z306⟩,⟨Z1125,Z5010,Z1125,Z1125⟩,⟨Z1856,Z6056,Z1856,Z1856⟩,⟨(R u49 Z2687 49),(R Z6895 u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4054,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1283 90),Z5310,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2053,Z6298,Z2053,Z2053⟩,⟨Z2963,Z7027,Z2963,Z2963⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4514,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u90 Z1452 90),(R Z5575 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2269 107),Z6480,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 (R u63 Z3213 63) 64),(R Z7320 u16 16),(R u64 (R u63 Z3213 63) 64),(R u64 (R u63 Z3213 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R (R Z7356 u16 16) u104 104),(R u65 Z19 65)⟩,⟨Z812,Z4580,Z812,Z812⟩,⟨Z1503,Z5700,Z1503,Z1503⟩,⟨(R u109 Z2319 109),Z6558,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z182,Z3581,(R Z7535 u94 94),Z182⟩,⟨(R u84 Z1037 84),Z4862,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R (R Z1673 u94 94) u128 128),Z5841,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2553 113),(R Z6800 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3813,Z7682,(R Z350 u87 87)⟩,⟨Z1155,Z5042,Z1155,Z1155⟩,⟨(R u109 Z1925 109),Z6116,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2760 u56 56),Z6944,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4224,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1357 90),Z5467,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2176,(R Z6368 u94 94),Z2176,Z2176⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7099,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3382,Z7413,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4644,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1534,Z5736,Z1534,Z1534⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6620,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3637,(R Z7588 u94 94),(R u65 Z231 65)⟩,⟨(R Z1089 u87 87),Z4895,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1769,Z5980,Z1769,Z1769⟩,⟨(R u113 Z2612 113),Z6841,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z376,Z3868,(R (R Z7770 u94 94) u104 104),Z376⟩,⟨Z1201,(R Z5232 u87 87),Z1201,Z1201⟩,⟨Z1969,Z6162,Z1969,Z1969⟩,⟨Z2787,Z6971,Z2787,Z2787⟩⟩,⟨⟨Z614,Z4332,Z614,Z614⟩,⟨Z1400,Z5501,Z1400,Z1400⟩,⟨(R u43 Z2224 43),Z6418,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3100 u128 128),(R Z7138 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,Z7445,(R u65 Z69 65)⟩,⟨Z936,Z4724,Z936,Z936⟩,⟨(R u63 Z1585 63),Z5766,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u49 Z2502 49),Z6684,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3690,(R Z7612 u104 104),(R u78 Z282 78)⟩,⟨Z1106,(R Z4974 u87 87),Z1106,Z1106⟩,⟨(R u107 Z1827 107),Z6022,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u84 Z2664 84),Z6866,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z404 u104 104),Z4010,(R Z7797 u104 104),(R Z404 u104 104)⟩,⟨(R u120 Z1243 120),Z5282,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R Z2020 u47 47),(R Z6246 u16 16),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),Z6999,(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4404 u87 87),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z5549 u87 87),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2241 107),Z6454,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3162 64),Z7215,(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨Z141,Z3506,Z7481,Z141⟩,⟨(R u84 Z1021 84),(R Z4817 u87 87),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5799,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2521 113),Z6745,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z315,Z3759,Z7650,Z315⟩,⟨Z1133,Z5015,Z1133,Z1133⟩,⟨Z1863,(R Z6068 u94 94),Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z6905,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4084,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1290 90),(R Z5423 u87 87),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2060,Z6308,Z2060,Z2060⟩,⟨Z2973,Z7041,Z2973,Z2973⟩⟩,⟨⟨Z755,Z4528,Z755,Z755⟩,⟨(R u84 Z1456 84),Z5653,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2273 107),Z6488,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 (R u63 Z3265 63) 64),(R Z7325 u16 16),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R (R Z7365 u16 16) u94 94),(R u65 Z23 65)⟩,⟨(R u78 Z816 78),Z4596,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1507,Z5710,Z1507,Z1507⟩,⟨(R u109 Z2323 109),(R Z6576 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3586,Z7567,(R u84 Z186 84)⟩,⟨(R u84 Z1041 84),Z4871,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R (R Z1677 u94 94) u128 128),Z5854,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2557 113),Z6811,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3823,(R Z7701 u94 94),Z354⟩,⟨Z1159,Z5049,Z1159,Z1159⟩,⟨Z1943,Z6124,Z1943,Z1943⟩,⟨Z2768,Z6956,Z2768,Z2768⟩⟩,⟨⟨(R u107 Z557 107),Z4232,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1362,Z5476,Z1362,Z1362⟩,⟨Z2196,(R Z6380 u104 104),Z2196,Z2196⟩,⟨(R u107 Z3033 107),Z7105,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,Z7418,(R u1 Z41 1)⟩,⟨(R (R Z904 u20 20) u26 26),Z4666,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5745,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u64 Z2449 64),(R Z6632 u104 104),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3652,Z7595,(R u65 Z239 65)⟩,⟨(R Z1094 u87 87),Z4927,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1779,Z5992,Z1779,Z1779⟩,⟨Z2628,(R Z6849 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z380,Z3882,(R (R Z7776 u94 94) u104 104),Z380⟩,⟨Z1215,Z5249,Z1215,Z1215⟩,⟨Z1988,(R Z6198 u94 94),Z1988,Z1988⟩,⟨(R u120 Z2816 120),Z6975,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z618,Z4352,Z618,Z618⟩,⟨Z1408,(R Z5527 u87 87),Z1408,Z1408⟩,⟨(R u107 Z2228 107),(R Z6426 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3104 u128 128),(R Z7142 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R Z7453 u94 94),(R u1 Z89 1)⟩,⟨(R Z960 u20 20),Z4749,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1589,Z5772,Z1589,Z1589⟩,⟨(R u113 Z2508 113),Z6702,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3708,Z7623,(R u78 Z288 78)⟩,⟨Z1110,Z4997,Z1110,Z1110⟩,⟨Z1837,(R Z6040 u16 16),Z1837,Z1837⟩,⟨(R u84 Z2669 84),(R Z6872 u104 104),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z440 65),Z4026,Z7808,(R u65 Z440 65)⟩,⟨(R u120 Z1247 120),Z5289,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2041,(R (R Z6260 u16 16) u94 94),Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R Z7004 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4472,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u90 Z1443 90),(R Z5559 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2245 43),(R Z6460 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3174 64),(R Z7261 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3540,(R Z7492 u94 94),(R Z162 u20 20)⟩,⟨(R u84 Z1025 84),(R Z4823 u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u64 Z1629 64),Z5808,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2525 49),(R (R Z6770 u16 16) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z323,Z3764,(R Z7655 u94 94),Z323⟩,⟨(R Z1142 u94 94),Z5023,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1884 u104 104),Z6076,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2718 113),(R Z6920 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 Z499 90),Z4112,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1336 90),Z5444,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2070 u56 56),(R Z6328 u104 104),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R u90 Z2979 90),(R Z7064 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z772,Z4544,Z772,Z772⟩,⟨Z1466,Z5669,Z1466,Z1466⟩,⟨(R u107 Z2277 107),Z6508,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 (R u63 Z3271 63) 64),(R Z7329 u16 16),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3283 64),(R Z7335 u16 16),(R u1 Z5 1)⟩,⟨(R u78 Z804 78),Z4561,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1473,Z5677,Z1473,Z1473⟩,⟨(R u45 Z2301 45),(R Z6534 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z172,Z3555,Z7508,Z172⟩,⟨(R u84 Z1030 84),Z4849,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u64 Z1640 64),Z5823,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2530 49),(R Z6784 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z333,Z3793,(R Z7661 u104 104),Z333⟩,⟨(R Z1147 u94 94),Z5030,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1889 u104 104),Z6086,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2731,Z6936,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z519 43),Z4208,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1347 90),Z5458,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6344,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2987 90),Z7082,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R Z7374 u16 16),(R u65 Z28 65)⟩,⟨Z823,Z4616,Z823,Z823⟩,⟨(R Z1515 u94 94),Z5720,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6592 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨(R u1 Z200 1),Z3601,(R Z7572 u104 104),(R u1 Z200 1)⟩,⟨Z1058,Z4881,Z1058,Z1058⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5960,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6820 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z363,Z3847,(R Z7736 u94 94),Z363⟩,⟨Z1164,Z5220,Z1164,Z1164⟩,⟨Z1959,Z6140,Z1959,Z1959⟩,⟨(R u120 Z2774 120),Z6963,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4248,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1385,Z5485,Z1385,Z1385⟩,⟨(R Z2206 u110 110),Z6392,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u64 Z3057 64),Z7111,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3418,(R Z7425 u94 94),(R u65 Z62 65)⟩,⟨(R u90 (R u84 Z920 84) 90),Z4686,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1578,Z5756,Z1578,Z1578⟩,⟨(R (R (R Z2485 u104 104) u110 110) u128 128),Z6648,(R (R (R Z2485 u104 104) u110 110) u128 128),(R (R (R Z2485 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R Z269 u14 14),Z3672,(R Z7601 u94 94),(R Z269 u14 14)⟩,⟨Z1099,Z4960,Z1099,Z1099⟩,⟨(R u43 Z1789 43),(R Z6006 u104 104),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z6854 u94 94),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z387,Z3888,(R (R Z7783 u94 94) u104 104),Z387⟩,⟨(R (R Z1226 u20 20) u56 56),Z5268,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R (R Z1995 u104 104) u110 110),Z6218,(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,⟨(R u120 Z2873 120),Z6980,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4380 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1413,(R Z5540 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2234 107),Z6436,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3137 109),(R Z7152 u104 104),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R Z7458 u94 94),(R u65 Z116 65)⟩,⟨Z982,(R Z4799 u87 87),Z982,Z982⟩,⟨Z1601,Z5781,Z1601,Z1601⟩,⟨(R u113 Z2513 113),Z6724,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z296,Z3719,(R Z7634 u94 94),Z296⟩,⟨Z1115,Z5006,Z1115,Z1115⟩,⟨Z1849,Z6050,Z1849,Z1849⟩,⟨(R u84 Z2674 84),Z6888,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z474,Z4040,Z474,Z474⟩,⟨(R Z1278 u26 26),Z5301,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2048,(R Z6280 u16 16),Z2048,Z2048⟩,⟨Z2949,(R Z7016 u104 104),Z2949,Z2949⟩⟩,⟨⟨Z724,Z4488,Z724,Z724⟩,⟨Z1449,(R Z5569 u87 87),Z1449,Z1449⟩,⟨(R u43 Z2250 43),Z6474,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R Z7307 u16 16),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,(R (R Z7344 u16 16) u94 94),(R u1 Z12 1)⟩,⟨Z809,Z4570,Z809,Z809⟩,⟨Z1489,Z5691,Z1489,Z1489⟩,⟨(R u45 Z2310 45),(R Z6548 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z178,Z3572,(R Z7532 u94 94),Z178⟩,⟨(R u84 Z1034 84),Z4859,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1659,Z5830,Z1659,Z1659⟩,⟨(R u113 Z2550 113),Z6794,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3799,(R Z7667 u104 104),(R Z347 u87 87)⟩,⟨Z1152,Z5037,Z1152,Z1152⟩,⟨(R u45 Z1899 45),Z6096,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2756 u56 56),Z6941,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4218,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5464,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2155,Z6360,Z2155,Z2155⟩,⟨(R u90 Z2991 90),Z7095,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R Z7402 u94 94),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4632,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1521,Z5729,Z1521,Z1521⟩,⟨(R u45 Z2334 45),(R Z6608 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3620,Z7576,(R u65 Z225 65)⟩,⟨Z1067,Z4889,Z1067,Z1067⟩,⟨Z1755,Z5974,Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R Z6833 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z372,Z3860,Z7744,Z372⟩,⟨Z1168,(R Z5226 u87 87),Z1168,Z1168⟩,⟨Z1966,Z6154,Z1966,Z1966⟩,⟨Z2778,Z6967,Z2778,Z2778⟩⟩,⟨⟨Z608,Z4329,Z608,Z608⟩,⟨Z1397,Z5496,Z1397,Z1397⟩,⟨(R u43 Z2216 43),Z6410,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3070 64),Z7116,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3436,Z7430,(R u65 Z66 65)⟩,⟨(R u90 (R u84 Z924 84) 90),Z4702,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u63 Z1582 63),Z5762,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2495 49),Z6676,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3683,(R Z7606 u104 104),(R u78 Z275 78)⟩,⟨Z1103,(R Z4969 u87 87),Z1103,Z1103⟩,⟨(R u107 Z1815 107),Z6014,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 (R u84 Z2661 84) 120),Z6860,(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z396,(R Z3996 u87 87),(R Z7789 u94 94),Z396⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5272,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2008,(R Z6240 u16 16),Z2008,Z2008⟩,⟨(R u120 (R Z2889 u104 104) 120),(R Z6995 u104 104),(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4392 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1432,(R Z5545 u87 87),Z1432,Z1432⟩,⟨(R u107 Z2238 107),Z6444,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3151 109),(R (R Z7179 u16 16) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,(R Z7474 u104 104),(R u65 Z126 65)⟩,⟨(R u84 Z1018 84),Z4811,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1621 u127 127),Z5793,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2517 113),Z6738,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z308,Z3735,Z7645,Z308⟩,⟨Z1127,Z5012,Z1127,Z1127⟩,⟨Z1858,Z6058,Z1858,Z1858⟩,⟨(R u49 Z2688 49),Z6897,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z486 78),Z4056,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1284 90),(R Z5419 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2054,Z6300,Z2054,Z2054⟩,⟨(R Z2968 u26 26),Z7029,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4516,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5578 u87 87),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u107 Z2270 107),Z6482,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z7321 u16 16),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,(R Z7358 u16 16),(R u65 Z20 65)⟩,⟨Z813,Z4582,Z813,Z813⟩,⟨Z1504,Z5705,Z1504,Z1504⟩,⟨(R u109 Z2320 109),Z6560,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3582,(R Z7536 u94 94),(R u84 Z183 84)⟩,⟨(R u84 Z1038 84),Z4863,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R (R Z1674 u94 94) u128 128),Z5844,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2554 113),Z6806,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3814,Z7683,(R Z351 u87 87)⟩,⟨Z1156,Z5044,Z1156,Z1156⟩,⟨(R u109 Z1930 109),Z6118,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2762 120),Z6946,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4227,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5468,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2177,Z6372,Z2177,Z2177⟩,⟨(R u43 Z3009 43),Z7100,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,(R Z7414 u94 94),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5740,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6621,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,Z7589,(R u65 Z232 65)⟩,⟨(R Z1090 u87 87),Z4896,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1772,Z5984,Z1772,Z1772⟩,⟨(R u113 Z2613 113),(R Z6842 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3875,(R Z7771 u94 94),(R Z377 u16 16)⟩,⟨Z1203,(R Z5233 u87 87),Z1203,Z1203⟩,⟨Z1975,Z6182,Z1975,Z1975⟩,⟨(R u63 Z2802 63),Z6972,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z615,Z4337,Z615,Z615⟩,⟨Z1403,Z5506,Z1403,Z1403⟩,⟨(R (R u43 Z2225 43) u47 47),Z6420,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z3101 u128 128),(R (R Z7139 u94 94) u104 104),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,Z7448,(R u65 Z70 65)⟩,⟨(R Z957 u20 20),Z4741,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1586,Z5768,Z1586,Z1586⟩,⟨(R u49 Z2505 49),Z6690,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u78 Z284 78),Z3691,Z7613,(R u78 Z284 78)⟩,⟨Z1107,(R Z4976 u87 87),Z1107,Z1107⟩,⟨(R u107 Z1828 107),Z6024,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2665 120),(R Z6869 u104 104),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z405 u104 104),Z4012,Z7798,(R Z405 u104 104)⟩,⟨(R u84 Z1244 84),Z5283,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2021 u47 47),(R Z6248 u16 16),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2893,(R Z7001 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z699 78),(R Z4412 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u90 Z1440 90),(R Z5552 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2242,Z6456,Z2242,Z2242⟩,⟨(R u64 Z3169 64),(R Z7218 u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z150,Z3517,Z7483,Z150⟩,⟨(R u84 Z1022 84),(R Z4818 u87 87),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1625,Z5800,Z1625,Z1625⟩,⟨Z2522,(R Z6758 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z318,Z3760,(R Z7652 u94 94),Z318⟩,⟨Z1134,Z5016,Z1134,Z1134⟩,⟨Z1867,Z6070,Z1867,Z1867⟩,⟨(R u113 Z2712 113),(R Z6908 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4096,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1293,(R Z5426 u87 87),Z1293,Z1293⟩,⟨Z2062,(R Z6314 u94 94),Z2062,Z2062⟩,⟨Z2975,(R Z7055 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z756,Z4532,Z756,Z756⟩,⟨(R u84 Z1457 84),Z5661,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u107 Z2274 107),(R Z6498 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R (R Z7326 u16 16) u104 104),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R (R Z7366 u16 16) u94 94),(R u65 Z24 65)⟩,⟨(R u78 Z817 78),Z4604,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1509,Z5711,Z1509,Z1509⟩,⟨(R u109 Z2324 109),(R (R Z6580 u94 94) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3587,Z7568,(R u84 Z187 84)⟩,⟨Z1042,Z4873,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5855,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6812 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3825,Z7708,Z356⟩,⟨Z1160,Z5054,Z1160,Z1160⟩,⟨Z1947,Z6128,Z1947,Z1947⟩,⟨Z2769,Z6959,Z2769,Z2769⟩⟩,⟨⟨(R u107 Z558 107),Z4234,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1365,Z5478,Z1365,Z1365⟩,⟨Z2201,Z6382,Z2201,Z2201⟩,⟨(R u107 Z3035 107),Z7107,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,Z7419,(R u1 Z42 1)⟩,⟨(R (R Z905 u20 20) u26 26),Z4668,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5750,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6634,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z247,Z3653,(R Z7597 u94 94),Z247⟩,⟨Z1095,Z4930,Z1095,Z1095⟩,⟨Z1780,(R Z5994 u94 94),Z1780,Z1780⟩,⟨Z2642,(R (R Z6850 u94 94) u104 104),Z2642,Z2642⟩⟩,⟨⟨Z381,Z3883,(R Z7777 u94 94),Z381⟩,⟨(R Z1222 u20 20),Z5251,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R (R Z1990 u104 104) u110 110),Z6204,(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R u120 Z2819 120),(R Z6976 u104 104),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u45 Z633 45),Z4357,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1409,(R Z5532 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2229 107),(R Z6428 u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3105,Z7145,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R Z7454 u94 94),(R u1 Z91 1)⟩,⟨Z962,Z4774,Z962,Z962⟩,⟨(R u63 Z1590 63),Z5774,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2509 113),Z6713,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z289,Z3712,Z7625,Z289⟩,⟨Z1111,Z5000,Z1111,Z1111⟩,⟨Z1838,Z6042,Z1838,Z1838⟩,⟨(R u84 Z2670 84),Z6874,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z449 65),Z4028,(R Z7819 u104 104),(R u65 Z449 65)⟩,⟨Z1254,Z5293,Z1254,Z1254⟩,⟨(R Z2043 u104 104),(R Z6264 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u113 Z2934 113),(R Z7005 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4474,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u84 Z1444 84),(R Z5560 u87 87),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2246 43),Z6464,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3176,(R Z7294 u16 16),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3545,Z7497,(R Z164 u20 20)⟩,⟨(R u84 Z1026 84),(R Z4824 u87 87),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1630,Z5809,Z1630,Z1630⟩,⟨(R u49 Z2526 49),(R (R Z6773 u16 16) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z326,Z3765,(R Z7656 u94 94),Z326⟩,⟨(R Z1143 u94 94),Z5024,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1885 u104 104),(R Z6078 u104 104),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 Z501 90),Z4114,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1337 90),Z5446,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2074 u56 56),Z6332,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u90 Z2982 90),(R Z7065 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z773,Z4546,Z773,Z773⟩,⟨Z1467,Z5670,Z1467,Z1467⟩,⟨(R u107 Z2278 107),Z6514,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R Z7330 u16 16),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R Z3290 u56 56) 64),(R Z7336 u16 16),(R u1 Z8 1)⟩,⟨(R u78 Z805 78),Z4563,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1474,Z5678,Z1474,Z1474⟩,⟨(R u45 Z2306 45),(R Z6536 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3557,Z7509,(R u84 Z173 84)⟩,⟨(R u84 Z1031 84),Z4854,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u64 Z1643 64),Z5825,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2531 49),(R Z6787 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z335,Z3794,Z7662,Z335⟩,⟨Z1149,Z5031,Z1149,Z1149⟩,⟨Z1890,Z6088,Z1890,Z1890⟩,⟨Z2734,(R Z6937 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z521 43),Z4212,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1348 90),Z5459,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6350,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2988 90),Z7083,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R (R Z7377 u16 16) u104 104),(R u65 Z29 65)⟩,⟨Z828,Z4624,Z828,Z828⟩,⟨(R Z1516 u94 94),Z5722,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2330 45),(R Z6594 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3602,Z7573,(R u1 Z201 1)⟩,⟨Z1063,Z4884,Z1063,Z1063⟩,⟨Z1731,Z5964,Z1731,Z1731⟩,⟨(R u49 Z2579 49),Z6821,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z365,Z3848,(R Z7737 u94 94),Z365⟩,⟨Z1165,(R Z5223 u87 87),Z1165,Z1165⟩,⟨Z1962,Z6144,Z1962,Z1962⟩,⟨(R u120 Z2775 120),Z6964,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4314 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1387,Z5489,Z1387,Z1387⟩,⟨(R u43 Z2210 43),Z6402,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u64 Z3063 64),(R Z7112 u104 104),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,Z7426,(R u65 Z63 65)⟩,⟨(R u84 Z921 84),Z4688,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u63 Z1579 63),Z5758,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2490 49),(R Z6658 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z270,Z3675,(R Z7602 u94 94),Z270⟩,⟨Z1100,Z4961,Z1100,Z1100⟩,⟨(R u43 Z1792 43),(R Z6008 u104 104),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2654 u20 20) u56 56),Z6856,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z390,Z3976,(R (R Z7784 u94 94) u104 104),Z390⟩,⟨(R (R Z1227 u20 20) u56 56),Z5269,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1996,Z6220,Z1996,Z1996⟩,⟨(R u120 Z2879 120),(R Z6983 u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4382 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1419,(R Z5542 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2235 107),Z6438,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3139 109),(R Z7159 u104 104),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R Z7459 u94 94),(R u65 Z117 65)⟩,⟨(R Z988 u87 87),Z4803,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1604,Z5786,Z1604,Z1604⟩,⟨(R u113 Z2514 113),(R Z6725 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3722,Z7639,Z300⟩,⟨Z1122,Z5007,Z1122,Z1122⟩,⟨Z1850,Z6052,Z1850,Z1850⟩,⟨Z2681,Z6889,Z2681,Z2681⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4042,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1279 u26 26),Z5304,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2050,(R Z6284 u16 16),Z2050,Z2050⟩,⟨Z2952,(R Z7022 u104 104),Z2952,Z2952⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4496,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5570 u87 87),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2251 43),Z6476,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7311 u16 16) u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3320,(R (R Z7353 u16 16) u94 94),(R u1 Z14 1)⟩,⟨Z810,Z4572,Z810,Z810⟩,⟨Z1490,Z5696,Z1490,Z1490⟩,⟨(R u45 Z2311 45),Z6550,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3574,(R (R Z7533 u94 94) u104 104),(R u84 Z179 84)⟩,⟨(R u84 Z1035 84),Z4860,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1668,Z5835,Z1668,Z1668⟩,⟨(R u113 Z2551 113),(R Z6797 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z348,Z3800,Z7678,Z348⟩,⟨Z1153,Z5039,Z1153,Z1153⟩,⟨(R u109 Z1918 109),(R Z6108 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2757 u56 56),Z6942,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4220,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5465,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2174,Z6364,Z2174,Z2174⟩,⟨Z2993,Z7097,Z2993,Z2993⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z7411,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z4638,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1523,Z5730,Z1523,Z1523⟩,⟨(R u45 Z2335 45),Z6612,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R Z7579 u94 94),(R u65 Z226 65)⟩,⟨Z1076,Z4891,Z1076,Z1076⟩,⟨Z1756,Z5976,Z1756,Z1756⟩,⟨(R u113 Z2604 113),(R Z6839 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3861,(R Z7748 u104 104),(R Z374 u16 16)⟩,⟨Z1169,(R Z5227 u87 87),Z1169,Z1169⟩,⟨Z1967,Z6156,Z1967,Z1967⟩,⟨Z2780,Z6968,Z2780,Z2780⟩⟩,⟨⟨Z612,Z4330,Z612,Z612⟩,⟨Z1398,Z5497,Z1398,Z1398⟩,⟨(R u43 Z2222 43),(R Z6414 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3076,(R Z7128 u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,Z7432,(R u65 Z67 65)⟩,⟨(R u90 Z926 90),Z4704,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1583,Z5763,Z1583,Z1583⟩,⟨(R u49 Z2496 49),Z6680,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z276,Z3684,Z7607,Z276⟩,⟨Z1104,(R Z4971 u87 87),Z1104,Z1104⟩,⟨(R u107 Z1818 107),Z6016,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2662,(R Z6863 u104 104),Z2662,Z2662⟩⟩,⟨⟨(R Z401 u104 104),Z4004,(R Z7791 u94 94),(R Z401 u104 104)⟩,⟨Z1241,Z5274,Z1241,Z1241⟩,⟨(R Z2017 u47 47),(R Z6242 u16 16),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),Z6996,(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4400 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5546 u87 87),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2239 107),Z6450,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3153 u127 127),(R (R Z7182 u16 16) u104 104),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,(R Z7475 u104 104),(R u65 Z127 65)⟩,⟨(R u84 Z1019 84),(R Z4815 u87 87),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5794,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2518 113),(R Z6739 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z3756,Z7647,Z309⟩,⟨Z1128,Z5013,Z1128,Z1128⟩,⟨Z1859,Z6062,Z1859,Z1859⟩,⟨(R u49 Z2694 49),Z6898,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 Z488 90),Z4078,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1286 90),(R Z5420 u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2056,Z6302,Z2056,Z2056⟩,⟨(R Z2971 u26 26),Z7032,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z750 u47 47),Z4520,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5579 u87 87),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u107 Z2271 107),Z6484,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R Z7322 u16 16),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R (R Z7363 u16 16) u94 94),(R u65 Z21 65)⟩,⟨(R u78 Z814 78),Z4584,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1505,Z5708,Z1505,Z1505⟩,⟨(R u109 Z2321 109),(R Z6572 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3583,(R Z7540 u104 104),(R u84 Z184 84)⟩,⟨(R u84 Z1039 84),Z4865,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1675 u94 94) u128 128),Z5845,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2555 113),(R Z6809 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3816,(R Z7688 u94 94),(R Z352 u87 87)⟩,⟨Z1157,Z5045,Z1157,Z1157⟩,⟨(R u109 Z1931 109),Z6120,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2763 120),Z6947,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4228,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5470,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2178,Z6374,Z2178,Z2178⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7102,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,Z7415,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4656,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1541 u26 26),Z5741,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6624,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,Z7592,(R u65 Z233 65)⟩,⟨(R Z1091 u87 87),Z4901,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1774,Z5986,Z1774,Z1774⟩,⟨(R u113 Z2614 113),Z6846,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3880,(R Z7772 u94 94),(R Z378 u16 16)⟩,⟨Z1204,Z5247,Z1204,Z1204⟩,⟨Z1976,Z6184,Z1976,Z1976⟩,⟨(R u63 Z2807 63),(R Z6973 u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z616,Z4338,Z616,Z616⟩,⟨Z1404,(R Z5521 u87 87),Z1404,Z1404⟩,⟨(R u107 Z2226 107),Z6422,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3102,(R Z7140 u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,Z7449,(R u65 Z71 65)⟩,⟨(R Z958 u20 20),Z4746,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u63 Z1587 63),Z5769,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2506 113),Z6694,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,Z3694,(R Z7618 u104 104),Z285⟩,⟨Z1108,(R Z4977 u87 87),Z1108,Z1108⟩,⟨(R u107 Z1830 107),Z6032,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 (R u84 Z2667 84) 120),(R Z6870 u104 104),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z406,Z4020,(R Z7803 u104 104),Z406⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5285,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R Z2022 u47 47),(R Z6256 u16 16),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u49 Z2902 49),(R Z7002 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4414 u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5554 u87 87),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u43 Z2243 43),(R Z6457 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3171 64),(R Z7229 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨Z156,Z3519,Z7484,Z156⟩,⟨(R u84 Z1023 84),(R Z4819 u87 87),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1626,Z5804,Z1626,Z1626⟩,⟨(R u49 Z2523 49),(R Z6766 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z320,Z3761,(R Z7653 u94 94),Z320⟩,⟨Z1137,Z5018,Z1137,Z1137⟩,⟨Z1878,Z6072,Z1878,Z1878⟩,⟨(R u113 Z2713 113),(R Z6917 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4104,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1306,(R Z5428 u87 87),Z1306,Z1306⟩,⟨Z2064,(R Z6316 u94 94),Z2064,Z2064⟩,⟨(R u90 Z2976 90),(R Z7058 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z758,Z4536,Z758,Z758⟩,⟨Z1458,Z5665,Z1458,Z1458⟩,⟨(R u107 Z2275 107),(R Z6500 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 (R u63 Z3268 63) 64),(R Z7327 u16 16),(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R (R Z7367 u16 16) u94 94),(R u65 Z25 65)⟩,⟨(R u78 Z818 78),Z4610,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1510,Z5712,Z1510,Z1510⟩,⟨(R u109 Z2325 109),(R Z6582 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z189,Z3591,(R Z7569 u94 94),Z189⟩,⟨Z1044,Z4874,Z1044,Z1044⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5860,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2575,Z6813,Z2575,Z2575⟩⟩,⟨⟨Z357,Z3830,(R Z7719 u104 104),Z357⟩,⟨Z1161,Z5212,Z1161,Z1161⟩,⟨Z1955,Z6132,Z1955,Z1955⟩,⟨(R u120 Z2771 120),Z6960,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z565,Z4236,Z565,Z565⟩,⟨Z1366,Z5479,Z1366,Z1366⟩,⟨(R Z2202 u110 110),Z6384,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3041 107),Z7108,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,Z7420,(R u1 Z43 1)⟩,⟨(R Z906 u20 20),Z4676,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1572,Z5753,Z1572,Z1572⟩,⟨(R (R (R Z2482 u104 104) u110 110) u128 128),Z6638,(R (R (R Z2482 u104 104) u110 110) u128 128),(R (R (R Z2482 u104 104) u110 110) u128 128)⟩⟩,⟨⟨Z251,Z3654,(R Z7598 u94 94),Z251⟩,⟨Z1096,Z4934,Z1096,Z1096⟩,⟨Z1781,(R Z5996 u94 94),Z1781,Z1781⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z6851 u94 94),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z382,Z3884,(R Z7778 u94 94),Z382⟩,⟨(R (R Z1223 u20 20) u56 56),Z5255,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R (R Z1991 u104 104) u110 110),Z6208,(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨(R (R Z2839 u87 87) u127 127),Z6977,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z634 45),Z4358,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1410,(R Z5535 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2230 107),Z6430,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7146 u104 104),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R (R Z7455 u94 94) u104 104),(R u1 Z100 1)⟩,⟨(R u84 Z970 84),Z4779,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u63 Z1591 63),Z5776,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2510 113),Z6718,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3715,Z7627,(R u78 Z290 78)⟩,⟨Z1112,Z5002,Z1112,Z1112⟩,⟨Z1841,Z6044,Z1841,Z1841⟩,⟨(R u120 Z2671 120),Z6879,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z455,Z4030,Z7823,Z455⟩,⟨Z1273,Z5295,Z1273,Z1273⟩,⟨(R Z2044 u104 104),(R (R Z6272 u16 16) u104 104),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u113 Z2937 113),(R Z7006 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4476,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1445,(R Z5561 u87 87),Z1445,Z1445⟩,⟨(R u43 Z2247 43),Z6466,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3189,(R Z7295 u16 16),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3546,(R Z7503 u94 94),(R Z165 u20 20)⟩,⟨(R u84 Z1027 84),Z4844,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u64 Z1632 64),Z5814,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2527 49),(R Z6775 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z328,Z3771,(R Z7657 u94 94),Z328⟩,⟨Z1144,Z5026,Z1144,Z1144⟩,⟨(R Z1886 u104 104),(R Z6080 u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2720 113),(R Z6928 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4116,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1341 90),Z5449,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2075 u56 56),Z6334,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2983,Z7069,Z2983,Z2983⟩⟩,⟨⟨Z774,Z4548,Z774,Z774⟩,⟨Z1468,Z5672,Z1468,Z1468⟩,⟨Z2294,Z6518,Z2294,Z2294⟩,⟨(R u64 Z3276 64),(R Z7332 u16 16),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35599 ok35599)
