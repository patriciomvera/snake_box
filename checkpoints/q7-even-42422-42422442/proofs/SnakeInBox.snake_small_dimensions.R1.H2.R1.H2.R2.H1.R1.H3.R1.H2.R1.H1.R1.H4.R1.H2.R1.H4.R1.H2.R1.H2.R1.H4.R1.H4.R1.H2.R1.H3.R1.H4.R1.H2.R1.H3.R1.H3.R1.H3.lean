import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s42018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1729453183464112192) (lf 936830094944108564) (lf 57349)) (node (lf 32438747504683) (lf 113262784528436) (lf 8560226102284798001212) (lf 32438747504683)) (node (lf 35738356244527) (lf 8264961092519480180776) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056347) (lf 9372063005305799114848) (lf 2056347) (lf 2056347))) (node (node (lf 13892837519) (lf 3162419) (lf 7231979450987862016036) (lf 13892837519)) (node (lf 105015105904783) (lf 756688303771942936) (lf 105015105904783) (lf 105015105904783)) (node (lf 8657575993) (lf 1008908577555300396) (lf 8657575993) (lf 8657575993)) (node (lf 6912794663) (lf 1098994318964588586) (lf 6912794663) (lf 6912794663))) (node (node (lf 119309428007049) (lf 3473755) (lf 7674638261661448142890) (lf 119309428007049)) (node (lf 64325255864357) (lf 900803493458673688) (lf 64325255864357) (lf 64325255864357)) (node (lf 8560262142083443753096) (lf 8265069182209072152622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911055) (lf 6272640657369000624136) (lf 16040911055) (lf 16040911055))) (node (node (lf 88859811084653856798556166) (lf 878307490654584856) (lf 8781496952580097933360) (lf 88859811084653856798556166)) (node (lf 94300641405253634983526424) (lf 7822239229252087496734) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1098995421161226388) (lf 7600923351756606799930) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 6936768483318561112078) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1105927) (lf 3162383) (lf 6494019616045590200356) (lf 1105927)) (node (lf 26941055131685) (lf 927848738104918074) (lf 1062953974254895166) (lf 26941055131685)) (node (lf 69823216672815) (lf 900812289551695912) (lf 69823216672815) (lf 69823216672815)) (node (lf 8657838161) (lf 950352989795991572) (lf 8657838161) (lf 8657838161))) (node (node (lf 114361021612168) (lf 3473723) (lf 9003056033251550101540) (lf 114361021612168)) (node (lf 35737416605737) (lf 83567984345112) (lf 35737416605737) (lf 35737416605737)) (node (lf 1630403) (lf 113254932774956) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004680) (lf 1004406083345154104) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12550627475) (lf 3211625) (lf 7674674290458467172394) (lf 12550627475)) (node (lf 93694038668630720082395158) (lf 9150593950447406153752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 61028197523471) (lf 927847081589604404) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040730801) (lf 7010555456314998652936) (lf 16040730801) (lf 16040730801))) (node (node (lf 1035927981531652230) (lf 107212987531294) (lf 7231952437086679138354) (lf 1035927981531652230)) (node (lf 9150449853405433495704) (lf 9371810767442782191646) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1728663) (lf 9371954898024021098554) (lf 1728663) (lf 1728663)) (node (lf 136905641238713) (lf 7010501419716539875348) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 7231916400593078714404) (lf 13356032135)) (node (lf 34637904994343) (lf 1008916280780783688) (lf 34637904994343) (lf 34637904994343)) (node (lf 105015911309471) (lf 95661001654316) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925351) (lf 1004406082002976804) (lf 1925351) (lf 1925351))) (node (node (lf 14295408787) (lf 3342661) (lf 6789203551122010554406) (lf 14295408787)) (node (lf 1581233) (lf 837753097467363352) (lf 1581233) (lf 1581233)) (node (lf 15503794375) (lf 837765192095268910) (lf 15503794375) (lf 15503794375)) (node (lf 16712016041) (lf 1044957721847988286) (lf 16712016041) (lf 16712016041))) (node (node (lf 8191210140077751713934) (lf 3309941) (lf 8707718980185845383210) (lf 8191210140077751713934)) (node (lf 135802505322675) (lf 819741997224263710) (lf 135802505322675) (lf 135802505322675)) (node (lf 1712209) (lf 1008919572671742004) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 8707709954294892953608) (lf 16443662515) (lf 16443662515))) (node (node (lf 57727112224777) (lf 1116999921246863400) (lf 8560226096787239862322) (lf 57727112224777)) (node (lf 105016045559979) (lf 9372062969021915398174) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901705) (lf 9371873836529263165504) (lf 8120901705) (lf 8120901705)) (node (lf 17114816755) (lf 6936768486617095995412) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11342651529) (lf 3457321) (lf 7010591500505180471332) (lf 11342651529)) (node (lf 91277957943850287122169894) (lf 6198817661073102192664) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 35738356260921) (lf 113254932578348) (lf 35738356260921) (lf 35738356260921)) (node (lf 15906709733) (lf 122606687617062) (lf 15906709733) (lf 15906709733))) (node (node (lf 12282159239) (lf 3457359) (lf 8781496947082539794470) (lf 12282159239)) (node (lf 133053390676114) (lf 9371765728147973521432) (lf 133053390676114) (lf 133053390676114)) (node (lf 99135754527527676485877828) (lf 9150404811357684154414) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772246187) (lf 6567707497755597504520) (lf 15772246187) (lf 15772246187))) (node (node (lf 55528894308389) (lf 3473791) (lf 7010564485504485965872) (lf 55528894308389)) (node (lf 66524816023607) (lf 8264925058224903012382) (lf 66524816023607) (lf 66524816023607)) (node (lf 942163) (lf 8265006136212335362102) (lf 942163) (lf 942163)) (node (lf 16712114405) (lf 9002677718788222386190) (lf 16712114405) (lf 16712114405))) (node (node (lf 101716705222821) (lf 139651063988268) (lf 8560226100085774745656) (lf 101716705222821)) (node (lf 35738222026805) (lf 7084333443002902364200) (lf 35738222026805) (lf 35738222026805)) (node (lf 1007709) (lf 954876376337989708) (lf 1007709) (lf 1007709)) (node (lf 70927023726655) (lf 7231952420594004721684) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 1098959681529741332) (lf 155659)) (node (lf 58827831894059) (lf 136352529055796) (lf 8781695117560772362300) (lf 58827831894059)) (node (lf 35738356211743) (lf 7379535391378320605224) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 1004399483054063624) (lf 6241820749) (lf 6241820749))) (node (node (lf 113811198828687) (lf 3522869) (lf 9002866882067200196644) (lf 113811198828687)) (node (lf 131404458746023) (lf 7379454317788934766616) (lf 131404458746023) (lf 131404458746023)) (node (lf 106115691421873) (lf 105558217064492) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257831) (lf 1004403883784994864) (lf 15638257831) (lf 15638257831))) (node (node (lf 7969822186296669536392) (lf 3408225) (lf 9002803834970951778346) (lf 7969822186296669536392)) (node (lf 64325524299797) (lf 9150485864056349065240) (lf 64325524299797) (lf 64325524299797)) (node (lf 15772278987) (lf 9372062977818008420398) (lf 15772278987) (lf 15772278987)) (node (lf 16040714415) (lf 7010510420318724866056) (lf 16040714415) (lf 16040714415))) (node (node (lf 96218610196615) (lf 954870333587488792) (lf 855780694814081072) (lf 96218610196615)) (node (lf 136902151184567) (lf 7084387480700872769566) (lf 136902151184567) (lf 136902151184567)) (node (lf 729111) (lf 9371810782835944980538) (lf 729111) (lf 729111)) (node (lf 70926621122665) (lf 8560136005003482988558) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 7010528450110397169700) (lf 4764803079)) (node (lf 59926403964965) (lf 1144021520219095098) (lf 1044942874280263748) (lf 59926403964965)) (node (lf 96114251527134608856891438) (lf 9371846801737359360040) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15101313232) (lf 1004393987374891044) (lf 15101313232) (lf 15101313232))) (node (node (lf 12013707411) (lf 3244349) (lf 1098968477622763556) (lf 12013707411)) (node (lf 1369129474381430828) (lf 1116976278525018136) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 97926681079912863791333380) (lf 139646433067052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757367775272) (lf 1004417078461595704) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1548437) (lf 3342697) (lf 9002839863767970807850) (lf 1548437)) (node (lf 93696104730988573316399126) (lf 6420223629252828135454) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 100949364644900102929432590) (lf 1144019866924613684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638077617) (lf 792708309798223880) (lf 15638077617) (lf 15638077617))) (node (node (lf 22542605918217) (lf 1116999920575774750) (lf 9002839868166017318962) (lf 22542605918217)) (node (lf 34638710399019) (lf 8265042151815214858270) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023623) (lf 7822320312737077985344) (lf 2023623) (lf 2023623)) (node (lf 1121531563521933496) (lf 738671711339446292) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 40134926082057) (lf 3178789) (lf 8781442902787499622436) (lf 40134926082057)) (node (lf 61027123601455) (lf 116561319460940) (lf 61027123601455) (lf 61027123601455)) (node (lf 140200551866527) (lf 900815587817930796) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925315) (lf 1062965521542905892) (lf 1925315) (lf 1925315))) (node (node (lf 2080579607) (lf 3260743) (lf 801732001727397926) (lf 2080579607)) (node (lf 63225878454323) (lf 927825091356950552) (lf 63225878454323) (lf 63225878454323)) (node (lf 15503777927) (lf 927837185984856110) (lf 15503777927) (lf 15503777927)) (node (lf 1925227) (lf 122608298229822) (lf 1925227) (lf 1925227))) (node (node (lf 6510092313) (lf 3424633) (lf 7674728333653995716650) (lf 6510092313)) (node (lf 7010591510958326464662) (lf 86866519228446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53331750395977) (lf 1117009263874179124) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 7674701293364533772296) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 57728185999369) (lf 107214866432044) (lf 9003074055346641010738) (lf 57728185999369)) (node (lf 138001394393259) (lf 837761893560320040) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368585) (lf 9150593972437638709312) (lf 14564368585) (lf 14564368585)) (node (lf 16846250171) (lf 9002803822876323872788) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 900812294652502150) (lf 3309867) (lf 8707691955289546227748) (lf 900812294652502150)) (node (lf 97318524510375) (lf 6715326495137909162008) (lf 97318524510375) (lf 97318524510375)) (node (lf 35738356228145) (lf 837769590141796396) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443613413) (lf 950360687853895722) (lf 16443613413) (lf 16443613413))) (node (node (lf 1677910025) (lf 3293521) (lf 8560145025396877279270) (lf 1677910025)) (node (lf 31339638579221) (lf 7600896311467144855576) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912455614661) (lf 9371783754641110941742) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941739) (lf 6272631650169745866760) (lf 1941739) (lf 1941739))) (node (node (lf 88255274414891845003001860) (lf 3309953) (lf 6936804530807277813808) (lf 88255274414891845003001860)) (node (lf 35737953542185) (lf 864777994169122846) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728659) (lf 9150485880549023481910) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 6936714440123032567822) (lf 2023543) (lf 2023543))) (node (node (lf 128105521160357) (lf 878307492130979886) (lf 9003074058645175894072) (lf 128105521160357)) (node (lf 11658630518499585720364) (lf 819747494782468136) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1007691) (lf 1117009263874179148) (lf 1007691) (lf 1007691)) (node (lf 115457138711701987074490430) (lf 828743703887020052) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 6789149506826970382372) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 927848737836482614) (lf 1098981671762296892) (lf 90068884532266470469812234)) (node (lf 69823350956063) (lf 9371783751342576058408) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 122604674351112) (lf 778271) (lf 778271))) (node (node (lf 1712271) (lf 3506487) (lf 9002893903664964468772) (lf 1712271)) (node (lf 8781505959783715651750) (lf 9150341748868272947224) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 869299194305118384) (lf 1116998268757737516) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781927) (lf 1004417077924724784) (lf 16577781927) (lf 16577781927))) (node (node (lf 3959676955) (lf 3514795) (lf 7010564482205951082538) (lf 3959676955)) (node (lf 93091568025198314593337364) (lf 1008889885857775640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 59928820162629) (lf 1116992771199516724) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407143362735) (lf 747672313524437000) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 100617059360903) (lf 878294296917508126) (lf 9002947953457562779696) (lf 100617059360903)) (node (lf 106115288604825) (lf 8264979101420431556638) (lf 106115288604825) (lf 106115288604825)) (node (lf 103367511432038938879508502) (lf 954865381221695546) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 113643749955258445950943320) (lf 8560145012202737745934) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 8707628904894762926116) (lf 9597689991)) (node (lf 59927477755949) (lf 954870336271843392) (lf 59927477755949) (lf 59927477755949)) (node (lf 140200686117051) (lf 8265069178910537269288) (lf 140200686117051) (lf 140200686117051)) (node (lf 876647) (lf 950356289404665892) (lf 876647) (lf 876647))) (node (node (lf 1220629) (lf 3375425) (lf 7674611237864660615206) (lf 1220629)) (node (lf 11879702697) (lf 6862972505321892069400) (lf 11879702697) (lf 11879702697)) (node (lf 125357748953282) (lf 1144027563506122796) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638257833) (lf 1004407183125233724) (lf 15638257833) (lf 15638257833))) (node (node (lf 4228112399) (lf 3162479) (lf 7674692304856976687146) (lf 4228112399)) (node (lf 135802102669491) (lf 7084306415907579953182) (lf 135802102669491) (lf 135802102669491)) (node (lf 113813078204559) (lf 1117002666804314164) (lf 113813078204559) (lf 113813078204559)) (node (lf 130857723101360) (lf 6936804508817045258248) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 57727649128487) (lf 92363473453096) (lf 846774595070951474) (lf 57727649128487)) (node (lf 34638576115755) (lf 1008893184392658974) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 927847081589702720) (lf 1777753) (lf 1777753)) (node (lf 1121530463204868280) (lf 6936741465019331723284) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 79791760605869319544422404) (lf 3309861) (lf 6936777502612443775012) (lf 79791760605869319544422404)) (node (lf 61026049810471) (lf 954876383787122766) (lf 61026049810471) (lf 61026049810471)) (node (lf 140200551768223) (lf 1008901980485435436) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315726437) (lf 116009483632676) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268893331) (lf 3457353) (lf 8560118003799113007142) (lf 10268893331)) (node (lf 92487031319405306755432466) (lf 1143997876691959832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 57729259987013) (lf 1144009971319865390) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1099000918584492112) (lf 16040960235) (lf 16040960235))) (node (node (lf 158336117375000) (lf 3539321) (lf 9002947950159027896362) (lf 158336117375000)) (node (lf 9076653869361651826838) (lf 1116979577059901470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027448521) (lf 1144050653250650164) (lf 14027448521) (lf 14027448521)) (node (lf 66528306044981) (lf 8560226073697495678984) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 92919941079177) (lf 109964249595948) (lf 8560136028093227171896) (lf 92919941079177)) (node (lf 102816351084699) (lf 927833887449907240) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711950553) (lf 1008916274136842312) (lf 16711950553) (lf 16711950553)) (node (lf 16443613373) (lf 7010564470111323176980) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 43433863667727) (lf 3408175) (lf 7010609514903689986084) (lf 43433863667727)) (node (lf 105015240155303) (lf 711652309108768792) (lf 105015240155303) (lf 105015240155303)) (node (lf 70922862583857) (lf 927841584031383596) (lf 70922862583857) (lf 70922862583857)) (node (lf 16443547813) (lf 1004407181917274154) (lf 16443547813) (lf 16443547813))) (node (node (lf 3825410057) (lf 3539285) (lf 8560226090190170095654) (lf 3825410057)) (node (lf 64325524299827) (lf 9371783742546483036184) (lf 64325524299827) (lf 64325524299827)) (node (lf 128107668906181) (lf 8265006131814288850990) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438291535) (lf 6936714436824497684488) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 15302197413) (lf 83565836787736) (lf 8781478938181588418608) (lf 15302197413)) (node (lf 66524279119913) (lf 954849988058710046) (lf 66524279119913) (lf 66524279119913)) (node (lf 102762089264516544363790356) (lf 8265069186607118663734) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130803) (lf 747675612059320334) (lf 16712130803) (lf 16712130803))) (node (node (lf 128104984289417) (lf 1008913530592428078) (lf 7674701321951836094524) (lf 128104984289417)) (node (lf 1423171021246464044) (lf 92364077432872) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1827019) (lf 1144050653250650188) (lf 1827019) (lf 1827019)) (node (lf 1148555360443547838) (lf 9002857866071852417044) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 4630585349) (lf 3178761) (lf 8560036937906308562980) (lf 4630585349)) (node (lf 128655344124075) (lf 1144021519950659638) (lf 882809989159747646) (lf 128655344124075)) (node (lf 34638576082975) (lf 7822284270745919422504) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826975) (lf 1004407180038225934) (lf 1826975) (lf 1826975))) (node (node (lf 1450121) (lf 3277113) (lf 9002947946860493013028) (lf 1450121)) (node (lf 1450033) (lf 819738698689380376) (lf 1450033) (lf 1450033)) (node (lf 106115490054320) (lf 954873077803057196) (lf 106115490054320) (lf 106115490054320)) (node (lf 66527500755017) (lf 950360688390766642) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1269907) (lf 3228003) (lf 801734200750653482) (lf 1269907)) (node (lf 34638441930803) (lf 9150512885654113337368) (lf 34638441930803) (lf 34638441930803)) (node (lf 12249124504285802504260) (lf 1008908577555300404) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040960209) (lf 7674611221371986198536) (lf 16040960209) (lf 16040960209))) (node (node (lf 819750800968704134) (lf 878301993499017246) (lf 1062946277673500720) (lf 819750800968704134)) (node (lf 864792845495894168) (lf 864777994974527518) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023641) (lf 8265069188806141919290) (lf 2023641) (lf 2023641)) (node (lf 113643749955258445145505848) (lf 6493992585651732906004) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 10134610055) (lf 3359007) (lf 6567833613938326896676) (lf 10134610055)) (node (lf 26941189349415) (lf 1116999922857476160) (lf 26941189349415) (lf 26941189349415)) (node (lf 106115691307167) (lf 9371900844932887904296) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892581) (lf 1004400584444756004) (lf 1892581) (lf 1892581))) (node (node (lf 46732801122309) (lf 3547567) (lf 6936768496512700645414) (lf 46732801122309)) (node (lf 1450159) (lf 7822203197156533583896) (lf 1450159) (lf 1450159)) (node (lf 5302198343) (lf 1117015860944044076) (lf 5302198343) (lf 5302198343)) (node (lf 15638241481) (lf 103362683723836) (lf 15638241481) (lf 15638241481))) (node (node (lf 999886538786652302) (lf 3482023) (lf 9002857878166480322602) (lf 999886538786652302)) (node (lf 101717107859607) (lf 9150341752166807830558) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191291231262545068174) (lf 123151745384500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 7010609499510527197192) (lf 7852679219) (lf 7852679219))) (node (node (lf 26940786647049) (lf 107213658619944) (lf 855781794325708850) (lf 26940786647049)) (node (lf 94905178124558541550665754) (lf 9150539910550412492830) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 1144019866924712000) (lf 5973385241) (lf 5973385241)) (node (lf 2089211) (lf 9002776801278559600660) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11342520455) (lf 3227943) (lf 8707664933691781955620) (lf 11342520455)) (node (lf 34637770711055) (lf 1008922877850550356) (lf 34637770711055) (lf 34637770711055)) (node (lf 9371810785588751483038) (lf 102258474123308) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7315693637) (lf 950356289538883622) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671546515) (lf 3457357) (lf 7231970444888118886438) (lf 10671546515)) (node (lf 133603213598867) (lf 819738700165857304) (lf 133603213598867) (lf 133603213598867)) (node (lf 57729796874309) (lf 819750794793762862) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846282987) (lf 134155384914036) (lf 16846282987) (lf 16846282987))) (node (node (lf 417827) (lf 3359103) (lf 1062942979138617386) (lf 417827)) (node (lf 31339772813337) (lf 6862972508620426952734) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101206729) (lf 9371783759039157452854) (lf 15101206729) (lf 15101206729)) (node (lf 13724904574675183108148) (lf 936823497874341896) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 128104984289447) (lf 123151745122339) (lf 9002866893062316474424) (lf 128104984289447)) (node (lf 9224227824150620029082) (lf 1144006672784916520) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 8265096218100487585864) (lf 16711884953) (lf 16711884953)) (node (lf 137455329968316) (lf 9002812830075578630164) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 10671480967) (lf 3178801) (lf 8707709969688055742500) (lf 10671480967)) (node (lf 131403519221903) (lf 9150296712871999160344) (lf 131403519221903) (lf 131403519221903)) (node (lf 70922862567481) (lf 864793387331960876) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449944167) (lf 1062965521945559082) (lf 7449944167) (lf 7449944167))) (node (node (lf 101715094462613) (lf 3490135) (lf 6789194546121779052586) (lf 101715094462613)) (node (lf 33538930286629) (lf 7822284261949826400280) (lf 33538930286629) (lf 33538930286629)) (node (lf 7969930299079227113608) (lf 8265042160611307880494) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718443) (lf 8707601867903835865096) (lf 17114718443) (lf 17114718443))) (node (node (lf 30239724216359) (lf 878297595049787416) (lf 7231970450385677025328) (lf 30239724216359)) (node (lf 66524816023577) (lf 6863008537417445982238) (lf 66524816023577) (lf 66524816023577)) (node (lf 134704470204565) (lf 9150593966940080570422) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 8560054940210190172174) (lf 17114783987) (lf 17114783987))) (node (node (lf 8560081976655523119240) (lf 107214866432052) (lf 7674728343549600366652) (lf 8560081976655523119240)) (node (lf 1548475) (lf 1116985074618105896) (lf 1548475) (lf 1548475)) (node (lf 2056403) (lf 9372062995410194464846) (lf 2056403) (lf 2056403)) (node (lf 70927023808609) (lf 855765301651292180) (lf 70927023808609) (lf 70927023808609)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 1044916486001197076) (lf 90117)) (node (lf 32438613270539) (lf 116561319460916) (lf 8707800054874742849596) (lf 32438613270539)) (node (lf 35738356244511) (lf 9150404808059149271080) (lf 35738356244511) (lf 35738356244511)) (node (lf 1126021966727823514) (lf 1004392885984198664) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 13892968591) (lf 3195187) (lf 7674701308757696561188) (lf 13892968591)) (node (lf 131404458746027) (lf 6715371531134182948888) (lf 131404458746027) (lf 131404458746027)) (node (lf 8657575985) (lf 1116994970222805036) (lf 8657575985) (lf 8657575985)) (node (lf 16040927463) (lf 116009886285866) (lf 16040927463) (lf 16040927463))) (node (node (lf 828746454143238280) (lf 3490139) (lf 8560081977201117233194) (lf 828746454143238280)) (node (lf 64325255864341) (lf 7600959361861928157208) (lf 64325255864341) (lf 64325255864341)) (node (lf 1663051) (lf 8265096203806836424750) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 6494001586253917896712) (lf 16040911023) (lf 16040911023))) (node (node (lf 88859811120682653817520134) (lf 900827138058944536) (lf 9002857881465015205936) (lf 88859811120682653817520134)) (node (lf 94300641436780481642561560) (lf 8264961087021922041886) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 778329) (lf 7822284280641524072506) (lf 778329) (lf 778329)) (node (lf 9372063017957968363702) (lf 8560117990604973473806) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1006706695) (lf 3293455) (lf 6567806592340562624548) (lf 1006706695)) (node (lf 33538393350187) (lf 954870335869190202) (lf 1098982771273924670) (lf 33538393350187)) (node (lf 69823216672799) (lf 7600959370658021179432) (lf 69823216672799) (lf 69823216672799)) (node (lf 106390194929471084095537232) (lf 801722103908155412) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1204243) (lf 3506491) (lf 1044925282094219300) (lf 1204243)) (node (lf 11215908654132681343016) (lf 927825091356885016) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1663171) (lf 116553870311468) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 950363987328352312) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1269909) (lf 3228009) (lf 8560118005998136262698) (lf 1269909)) (node (lf 93696104730989123407855654) (lf 9371954879332323426328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 100949364644900102929465414) (lf 954868679756480564) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906709713) (lf 7674638242969750470664) (lf 15906709713) (lf 15906709713))) (node (node (lf 1384489) (lf 927848736225869854) (lf 7674674294856513683506) (lf 1384489)) (node (lf 1116998273120665752) (lf 900806791993557022) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1827015) (lf 9372062984415078187066) (lf 1827015) (lf 1827015)) (node (lf 136905641107641) (lf 7674584206371291693076) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 7674638258362913259556) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 1117002671837872200) (lf 26941189316623) (lf 26941189316623)) (node (lf 140200551866551) (lf 819750793317302316) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990887) (lf 950363985986175012) (lf 1990887) (lf 1990887))) (node (node (lf 14295441557) (lf 3162439) (lf 7010564480006927826982) (lf 14295441557)) (node (lf 1466419) (lf 864774695634239512) (lf 1466419) (lf 1466419)) (node (lf 13490512007) (lf 864786790262145070) (lf 13490512007) (lf 13490512007)) (node (lf 15638012073) (lf 1071972722542493758) (lf 15638012073) (lf 15638012073))) (node (node (lf 4362330137) (lf 3252619) (lf 8781505956480817807402) (lf 4362330137)) (node (lf 100617327796375) (lf 837756396002181150) (lf 100617327796375) (lf 100617327796375)) (node (lf 44535523156041) (lf 1117005965339246644) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846348531) (lf 8781496930589865377800) (lf 16846348531) (lf 16846348531))) (node (node (lf 31339370061833) (lf 1144021519011135528) (lf 9002947954557074407474) (lf 31339370061833)) (node (lf 103916399648939) (lf 783718697226567720) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973286937) (lf 8265096213702441074752) (lf 5973286937) (lf 5973286937)) (node (lf 17114816747) (lf 7231916391796985692180) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13490135177) (lf 3162411) (lf 7231952429390097743908) (lf 13490135177)) (node (lf 91277957943850287122169870) (lf 711652306961285144) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 35738356260913) (lf 123151745187884) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443580645) (lf 950356289807319082) (lf 16443580645) (lf 16443580645))) (node (node (lf 6715326495144419672198) (lf 3490127) (lf 846767998001184806) (lf 6715326495144419672198)) (node (lf 1089973376620322962) (lf 7084387477402337886232) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 99135164195684672269221896) (lf 9371765740242601426990) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 7674512142180183867400) (lf 1941613) (lf 1941613))) (node (node (lf 88253503491431971867082756) (lf 3506559) (lf 8707664940288851722288) (lf 88253503491431971867082756)) (node (lf 31339772715033) (lf 9371729702649489375262) (lf 31339772715033) (lf 31339772715033)) (node (lf 1745107) (lf 9150449851752004452406) (lf 1745107) (lf 1745107)) (node (lf 16712114389) (lf 6272631653468280750094) (lf 16712114389) (lf 16712114389))) (node (node (lf 97318121808009) (lf 107214061076526) (lf 9002947957855609290808) (lf 97318121808009)) (node (lf 35738222026797) (lf 8264925063722461151272) (lf 35738222026797) (lf 35738222026797)) (node (lf 680011) (lf 1008919572671742028) (lf 680011) (lf 680011)) (node (lf 115457138711704186634747998) (lf 7674674278363839266836) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 6272640672762163413028) (lf 548875)) (node (lf 90067113590792198824411146) (lf 139651063988276) (lf 1044938476233752636) (lf 90067113590792198824411146)) (node (lf 69823350956087) (lf 7822257249148155150376) (lf 69823350956087) (lf 69823350956087)) (node (lf 794719) (lf 1004403881100640264) (lf 794719) (lf 794719))) (node (node (lf 927837191354310790) (lf 3359031) (lf 855774097744314404) (lf 927837191354310790)) (node (lf 131403384938639) (lf 756688305382555672) (lf 131403384938639) (lf 131403384938639)) (node (lf 106115691389105) (lf 927847081589604396) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 950362887279837232) (lf 16577847527) (lf 16577847527))) (node (node (lf 972878684850667656) (lf 3440993) (lf 792727001495896106) (lf 972878684850667656)) (node (lf 64324987297813) (lf 9371846792941266337816) (lf 64324987297813) (lf 64324987297813)) (node (lf 128656686538946) (lf 837769590141796404) (lf 128656686538946) (lf 128656686538946)) (node (lf 140203773485231) (lf 7674593206973476683784) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 127005338443943) (lf 1008913529116033048) (lf 7674728336952530599984) (lf 127005338443943)) (node (lf 101717107875993) (lf 7379535385880762466334) (lf 101717107875993) (lf 101717107875993)) (node (lf 974919) (lf 8265042167208377647162) (lf 974919) (lf 974919)) (node (lf 70926621122617) (lf 8707709957593427836942) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 2617368583) (lf 3293461) (lf 7231889378995314442276) (lf 2617368583)) (node (lf 59927477723179) (lf 900827140743299136) (lf 9003056057440805912656) (lf 59927477723179)) (node (lf 106115691405495) (lf 1008898681950797864) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709958062288) (lf 950352990869733412) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 12013723795) (lf 3211583) (lf 6494019617145101828134) (lf 12013723795)) (node (lf 1369129474381430824) (lf 1143997876691894296) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 97926681115941660810297348) (lf 954876376337989676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757233557544) (lf 1098994319904112696) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 12617728148) (lf 3178861) (lf 828755798514925610) (lf 12617728148)) (node (lf 105015777091763) (lf 756691602306826270) (lf 105015777091763) (lf 105015777091763)) (node (lf 100949364644899552838074382) (lf 109956263641140) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130857723298000) (lf 6936777487219280986120) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 57727112241189) (lf 1144021518340046878) (lf 828760196561436722) (lf 57727112241189)) (node (lf 33539064487979) (lf 9150485867354883948574) (lf 33539064487979) (lf 33539064487979)) (node (lf 1630359) (lf 8265042170506912530496) (lf 1630359) (lf 1630359)) (node (lf 1121531563521802424) (lf 6494019607249497178132) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 9740061028098481635332) (lf 3195173) (lf 9002803831672416895012) (lf 9740061028098481635332)) (node (lf 61026184060943) (lf 123158389325900) (lf 61026184060943) (lf 61026184060943)) (node (lf 105015642808479) (lf 95662612267052) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990851) (lf 1062972118612672548) (lf 1990851) (lf 1990851))) (node (node (lf 3691192343) (lf 3375433) (lf 6936804525309719674918) (lf 3691192343)) (node (lf 63225878470707) (lf 954846689523826712) (lf 63225878470707) (lf 63225878470707)) (node (lf 8486430125394151096454) (lf 954858784151732270) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 950373883738456132) (lf 7449976939) (lf 7449976939))) (node (node (lf 158333969612824) (lf 3449251) (lf 882798994043469866) (lf 158333969612824)) (node (lf 9076653869361651925158) (lf 927828389891768350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1513254010252525640) (lf 1144030862041055284) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2007157) (lf 8560145008904202862600) (lf 2007157) (lf 2007157))) (node (node (lf 89464347826477860678565896) (lf 105557411594275) (lf 1062947377185128498) (lf 89464347826477860678565896)) (node (lf 105015911276715) (lf 864783491727196200) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 9371954901322555981888) (lf 16711885013) (lf 16711885013)) (node (lf 16846332141) (lf 792714906867990548) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 2885804043) (lf 3326251) (lf 8781478931584518651940) (lf 2885804043)) (node (lf 105015240155307) (lf 6862900447727854010392) (lf 105015240155307) (lf 105015240155307)) (node (lf 4362592313) (lf 864791188308672556) (lf 4362592313) (lf 4362592313)) (node (lf 15906676933) (lf 950362886877184042) (lf 15906676933) (lf 15906676933))) (node (node (lf 1677893641) (lf 3375445) (lf 8781505954281794551846) (lf 1677893641)) (node (lf 64325255864371) (lf 7822257240352062128152) (lf 64325255864371) (lf 64325255864371)) (node (lf 128106595147973) (lf 7379562416274619760686) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941733) (lf 6493992579054663139336) (lf 1941733) (lf 1941733))) (node (node (lf 88255274414894044026257412) (lf 3342721) (lf 7010591507102250238000) (lf 88255274414894044026257412)) (node (lf 35737953542169) (lf 900806791724957726) (lf 35737953542169) (lf 35737953542169)) (node (lf 1744981) (lf 9371846809433940754486) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 9002749776382260445198) (lf 8523817079) (lf 8523817079))) (node (node (lf 128104447385737) (lf 900827139535339566) (lf 1062950675720011832) (lf 128104447385737)) (node (lf 11658630518499585720364) (lf 837761893560385576) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 614427) (lf 1144030862041055308) (lf 614427) (lf 614427)) (node (lf 115457101795695841518534718) (lf 7010609506107596963860) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 6936723459416915230756) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 954870335600754742) (lf 7674728344649111994430) (lf 90068884532267569981440010)) (node (lf 34638576148527) (lf 7379562412976084877352) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843423) (lf 950352989393338382) (lf 1843423) (lf 1843423))) (node (node (lf 11879440521) (lf 3522871) (lf 882795695508586532) (lf 11879440521)) (node (lf 8781442908838841073806) (lf 9371702677753190219800) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 106115624304824) (lf 1144019866924613676) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503777959) (lf 1062972119417978928) (lf 15503777959) (lf 15503777959))) (node (node (lf 3959644179) (lf 3539297) (lf 8707664936990316838954) (lf 3959644179)) (node (lf 93091568007182266614972436) (lf 1143997876692156440) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 100344827939109294114947140) (lf 1144014369366392884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773255855) (lf 6494019600652427411464) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 127005875364007) (lf 107212987269150) (lf 8707908134668730171440) (lf 127005875364007)) (node (lf 136902151184553) (lf 9150422816960100646942) (lf 136902151184553) (lf 136902151184553)) (node (lf 1777875) (lf 1008908577555447866) (lf 1777875) (lf 1777875)) (node (lf 113643749955258445950943288) (lf 8781505941087655018510) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 10134560903) (lf 3473689) (lf 8781415881189735350308) (lf 10134560903)) (node (lf 59927477723173) (lf 1008911876090232867) (lf 59927477723173) (lf 59927477723173)) (node (lf 106115691372719) (lf 9150512894450206359592) (lf 106115691372719) (lf 106115691372719)) (node (lf 942183) (lf 792723700746420260) (lf 942183) (lf 942183))) (node (node (lf 46730922074131) (lf 3440961) (lf 8560054953404329705510) (lf 46730922074131)) (node (lf 11879702697) (lf 7379481339386699038744) (lf 11879702697) (lf 11879702697)) (node (lf 1026937276696404162) (lf 1008922871206674476) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835915945) (lf 1004417078730031164) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 86441664369572064459407374) (lf 3285391) (lf 8560136020396645777450) (lf 86441664369572064459407374)) (node (lf 105015777091751) (lf 7379454321087469649950) (lf 105015777091751) (lf 105015777091751)) (node (lf 131405532717199) (lf 1144024264971190324) (lf 131405532717199) (lf 131405532717199)) (node (lf 130857454665904) (lf 7010591485112017682440) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 57728185999399) (lf 878304193193394216) (lf 7231979458684443410482) (lf 57728185999399)) (node (lf 32439015923739) (lf 1144001175227039774) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288981) (lf 954868679756578880) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 7010528441314304147476) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9740205152083657170950) (lf 3326245) (lf 7010564478907416199204) (lf 9740205152083657170950)) (node (lf 34637770743823) (lf 1008919579315667022) (lf 34637770743823) (lf 34637770743823)) (node (lf 7084410014100092207262) (lf 1116988373152940076) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7852597349) (lf 122606553399332) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671562903) (lf 3375437) (lf 8707691956389057855526) (lf 10671562903)) (node (lf 102816619585683) (lf 6863008534118911098904) (lf 102816619585683) (lf 102816619585683)) (node (lf 40136939708425) (lf 6863008546213539004462) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 116012436422736) (lf 16846266603) (lf 16846266603))) (node (node (lf 303139) (lf 3187075) (lf 936842189572014122) (lf 303139)) (node (lf 1515577) (lf 1144001175226777630) (lf 1515577) (lf 1515577)) (node (lf 15101206735) (lf 7084387493895012302902) (lf 15101206735) (lf 15101206735)) (node (lf 66528305913909) (lf 8707800026287440527368) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 128104447402149) (lf 13086851116) (lf 9002857885863061717048) (lf 128104447402149)) (node (lf 138001260109995) (lf 954855485616783400) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 1117002666804346952) (lf 15101272217) (lf 15101272217)) (node (lf 16779215084) (lf 7231925398996240449556) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 9961448981879698046982) (lf 3457327) (lf 7231970443788607258660) (lf 9961448981879698046982)) (node (lf 97318524477583) (lf 7600770210677578252312) (lf 97318524477583) (lf 97318524477583)) (node (lf 8657575999) (lf 1008906378532012076) (lf 8657575999) (lf 8657575999)) (node (lf 15369543845) (lf 950367284923760682) (lf 15369543845) (lf 15369543845))) (node (node (lf 5972893705) (lf 3359063) (lf 8781695105466144456742) (lf 5972893705)) (node (lf 29140480991253) (lf 7379562404179991855128) (lf 29140480991253) (lf 29140480991253)) (node (lf 128106595131529) (lf 9150449847353957941294) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438094895) (lf 7010501413119470108680) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 15302197413) (lf 83567380365336) (lf 9002839867066505691184) (lf 15302197413)) (node (lf 66524279119897) (lf 1008893184392462366) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974726248130400632852) (lf 8265096208204882935862) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114800375) (lf 6494019603950962294798) (lf 17114800375) (lf 17114800375))) (node (node (lf 128105521160329) (lf 1116999921649516590) (lf 8560145037491505184828) (lf 128105521160329)) (node (lf 1423172670715232300) (lf 927833887449972776) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 2056415) (lf 8265096221399022469198) (lf 2056415) (lf 2056415)) (node (lf 1148555359906676926) (lf 846758102396534804) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 2483200005) (lf 3227913) (lf 8781397866791225835556) (lf 2483200005)) (node (lf 15704899755) (lf 878307492936286266) (lf 8560226103384309628990) (lf 15704899755)) (node (lf 69823216705583) (lf 8265006128515753967656) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 1071979316391034894) (lf 1843297) (lf 1843297))) (node (node (lf 1712265) (lf 3359035) (lf 936838891037130788) (lf 1712265)) (node (lf 26941189365801) (lf 837753097467297816) (lf 26941189365801) (lf 26941189365801)) (node (lf 565315) (lf 1008916274136809516) (lf 565315) (lf 565315)) (node (lf 66527500754985) (lf 1098994319501459506) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1532059) (lf 3309923) (lf 6936804527508742930474) (lf 1532059)) (node (lf 31339772796967) (lf 8265096191712208519192) (lf 31339772796967) (lf 31339772796967)) (node (lf 61028331806791) (lf 1144016568389681204) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960177) (lf 765686712033951752) (lf 16040960177) (lf 16040960177))) (node (node (lf 1035927981531660455) (lf 878304192522305566) (lf 1098975074692530224) (lf 1035927981531660455)) (node (lf 1116998273120780456) (lf 7822284265248361283614) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1777815) (lf 8265096210403906191418) (lf 1777815) (lf 1777815)) (node (lf 113643749955257345633878072) (lf 6567779561946705330196) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 6789194542823244169252) (lf 11208351879)) (node (lf 34637904994347) (lf 1144021520621748288) (lf 34637904994347) (lf 34637904994347)) (node (lf 140200686117039) (lf 9150593959243499175976) (lf 140200686117039) (lf 140200686117039)) (node (lf 1925349) (lf 950360687451242532) (lf 1925349) (lf 1925349))) (node (node (lf 10182836929063844724740) (lf 3195205) (lf 7674638259462424887334) (lf 10182836929063844724740)) (node (lf 12953460905) (lf 8264925054926368129048) (lf 12953460905) (lf 12953460905)) (node (lf 4899528711) (lf 1144037459110920236) (lf 4899528711) (lf 4899528711)) (node (lf 15638241449) (lf 122608164012092) (lf 15638241449) (lf 15638241449))) (node (node (lf 999903581552459926) (lf 3391859) (lf 846770197024440362) (lf 999903581552459926)) (node (lf 135802102669479) (lf 9371702681051725103134) (lf 135802102669479) (lf 135802102669479)) (node (lf 8781650092566125297806) (lf 136347495530548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111830139851395719213236274) (lf 7231970428395444469768) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 57727649128485) (lf 927848736896958504) (lf 7674728338052042227762) (lf 57727649128485)) (node (lf 94905178124558541550600218) (lf 9371900839435329765406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288969) (lf 7822347334334842257472) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 765693309103718420) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13490004103) (lf 3260711) (lf 9002812838871671652388) (lf 13490004103)) (node (lf 61027123585063) (lf 1117015865977405536) (lf 61027123585063) (lf 61027123585063)) (node (lf 9371810785588483047582) (lf 105557411659820) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315693605) (lf 1004399485067329574) (lf 7315693605) (lf 7315693605))) (node (node (lf 12282159251) (lf 3359055) (lf 7674692302657953431590) (lf 12282159251)) (node (lf 102266796662930) (lf 7822239225953552613400) (lf 102266796662930) (lf 102266796662930)) (node (lf 44535120437257) (lf 7600878309163263246382) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 6936615357632695353352) (lf 16040943819) (lf 16040943819))) (node (node (lf 1351717) (lf 3383707) (lf 1098971776157646890) (lf 1351717)) (node (lf 66524279136309) (lf 7084333437505344225310) (lf 66524279136309) (lf 66524279136309)) (node (lf 1712329) (lf 7379562420672666271798) (lf 1712329) (lf 1712329)) (node (lf 13724918087123332661300) (lf 8781695088973470040072) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 101716168335497) (lf 123151745310764) (lf 855785092860592184) (lf 101716168335497)) (node (lf 9224227824150619963546) (lf 783718697629237288) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9150593986187708924056) (lf 9150593976835685220424) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16376496316) (lf 801722106122747924) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 11745222791) (lf 3211569) (lf 8781496945983028166692) (lf 11745222791)) (node (lf 105015105904807) (lf 9371657641756916432920) (lf 105015105904807) (lf 105015105904807)) (node (lf 4362575921) (lf 900822184887795756) (lf 4362575921) (lf 4362575921)) (node (lf 7047274567) (lf 1062972119015325738) (lf 7047274567) (lf 7047274567))) (node (node (lf 101715094462601) (lf 3539287) (lf 6936768498711723900970) (lf 101715094462601)) (node (lf 33538930286613) (lf 8265006119719660945432) (lf 33538930286613) (lf 33538930286613)) (node (lf 8560226109437932765320) (lf 9150485876150976970798) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943823) (lf 8781388844198808289288) (lf 16040943823) (lf 16040943823))) (node (node (lf 56628003282983) (lf 107212584681496) (lf 7674692308155511570480) (lf 56628003282983)) (node (lf 66524279021593) (lf 7084369466302363254814) (lf 66524279021593) (lf 66524279021593)) (node (lf 1098997070630109380) (lf 9371954895824997842998) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577880247) (lf 8781415869095107444750) (lf 16577880247) (lf 16577880247))) (node (node (lf 8560118009301034123400) (lf 107215269134388) (lf 8560172059089269456956) (lf 8560118009301034123400)) (node (lf 1581245) (lf 1144006672784982056) (lf 1581245) (lf 1581245)) (node (lf 1728667) (lf 9150593983432754987092) (lf 1728667) (lf 1728667)) (node (lf 70927023808577) (lf 7674728321559367811092) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 9003074038853966594068) (lf 90119)) (node (lf 58827831877675) (lf 123151745310772) (lf 936852085176664124) (lf 58827831877675)) (node (lf 69823350956091) (lf 9371765736944066543656) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 1004393985495842824) (lf 6510321749) (lf 6510321749))) (node (node (lf 96217938911367) (lf 3277107) (lf 8560145024297365651492) (lf 96217938911367)) (node (lf 131403384971407) (lf 6862945483724127797272) (lf 131403384971407) (lf 131403384971407)) (node (lf 96718788228421268288241712) (lf 1144016568389681196) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577798375) (lf 801737496265637936) (lf 16577798375) (lf 16577798375))) (node (node (lf 972861642219094152) (lf 3318163) (lf 8707655929791062081578) (lf 972861642219094152)) (node (lf 33538661720085) (lf 7822320290746845429784) (lf 33538661720085) (lf 33538661720085)) (node (lf 5302231115) (lf 9150593962542034059310) (lf 5302231115) (lf 5302231115)) (node (lf 17114718415) (lf 6789149491433807593480) (lf 17114718415) (lf 17114718415))) (node (node (lf 88859811120685952352403462) (lf 107212584878104) (lf 846773495559323696) (lf 88859811120685952352403462)) (node (lf 106115288719529) (lf 9150404802561591132190) (lf 106115288719529) (lf 106115288719529)) (node (lf 729159) (lf 8265006138411358617658) (lf 729159) (lf 729159)) (node (lf 2039929) (lf 8781478919489890746382) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1543577607) (lf 3326223) (lf 6789167521225479897124) (lf 1543577607)) (node (lf 59926672416811) (lf 1008913531397734458) (lf 9002947964452679057476) (lf 59926672416811)) (node (lf 69823216607263) (lf 8265042157312772997160) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709958062288) (lf 116008409890836) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1543675923) (lf 3178813) (lf 9003074047650059616292) (lf 1543675923)) (node (lf 11215908654132681343016) (lf 954846689523761176) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1613893) (lf 123151745384492) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 1004407182856798264) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12684845205) (lf 3260777) (lf 8707691958588081111082) (lf 12684845205)) (node (lf 93696104730989123407855638) (lf 9372062965723380514840) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 100948774286038799349235726) (lf 1008911876090232884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906709681) (lf 8560081958509419560968) (lf 15906709681) (lf 15906709681))) (node (node (lf 26940786663461) (lf 954870333990141982) (lf 8707691962986127622194) (lf 26940786663461)) (node (lf 1531963) (lf 7600959365160463040542) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 900825483691229248) (lf 2023647) (lf 2023647)) (node (lf 136904835801273) (lf 8707601874500905631764) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1122313) (lf 3244321) (lf 8560081973902582349860) (lf 1122313)) (node (lf 61026184060967) (lf 1144024269602144328) (lf 61026184060967) (lf 61026184060967)) (node (lf 105015911243935) (lf 837765192095219756) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892547) (lf 1004407181514620964) (lf 1892547) (lf 1892547))) (node (node (lf 116558434312338) (lf 3211591) (lf 7674647266661679644710) (lf 116558434312338)) (node (lf 32439284441139) (lf 900803493190074392) (lf 32439284441139) (lf 32439284441139)) (node (lf 15503843527) (lf 900815587817979950) (lf 15503843527) (lf 15503843527)) (node (lf 136904835670185) (lf 1071979319612260414) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6509813785) (lf 3375481) (lf 9002866885365735079978) (lf 6509813785)) (node (lf 105015642742935) (lf 864777994169057310) (lf 105015642742935) (lf 105015642742935)) (node (lf 53331750412365) (lf 1144027563506122804) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 846751505326768136) (lf 16577880243) (lf 16577880243))) (node (node (lf 57728186064937) (lf 107214061027372) (lf 936846587618525234) (lf 57728186064937)) (node (lf 103916399648923) (lf 92362466754600) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901657) (lf 9150539929242110165056) (lf 8120901657) (lf 8120901657)) (node (lf 17114816699) (lf 7674638249566820237332) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13490266249) (lf 3195179) (lf 7674674287159932289060) (lf 13490266249)) (node (lf 91277957943850287122137102) (lf 6420178589958019465240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 4362592317) (lf 136347495333932) (lf 4362592317) (lf 4362592317)) (node (lf 15638241477) (lf 1004399485335765034) (lf 15638241477) (lf 15638241477))) (node (node (lf 1253401) (lf 3539279) (lf 7231979452087373643814) (lf 1253401)) (node (lf 33538930286643) (lf 7379535382582227583000) (lf 33538930286643) (lf 33538930286643)) (node (lf 99135754527527676485877768) (lf 7084387489496965791790) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1639370194860933164) (lf 9002677715489687502856) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 88255274414894044227608610) (lf 3539327) (lf 9002812845468741419056) (lf 88255274414894044227608610)) (node (lf 66524279136297) (lf 819741997224329246) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728707) (lf 9371810780636921724982) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 6493992582353198022670) (lf 16443547861) (lf 16443547861))) (node (node (lf 128104984289445) (lf 878301994572759086) (lf 936849886153408568) (lf 128104984289445)) (node (lf 33539064504365) (lf 9150368779262130241576) (lf 33539064504365) (lf 33539064504365)) (node (lf 1007699) (lf 1144027563506122828) (lf 1007699) (lf 1007699)) (node (lf 115457138711704186634616894) (lf 8707691946493453205524) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 6494001601647080685604) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622626) (lf 878304194132918326) (lf 1062952874743267388) (lf 90068884532267570048622626)) (node (lf 35738356146207) (lf 8264979106917989695528) (lf 35738356146207) (lf 35738356146207)) (node (lf 778319) (lf 950373879711924232) (lf 778319) (lf 778319))) (node (node (lf 1171593) (lf 3408183) (lf 7674728330355460833316) (lf 1171593)) (node (lf 131404458745999) (lf 7822176175558769311768) (lf 131404458745999) (lf 131404458745999)) (node (lf 106115557171377) (lf 954868679756480556) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 1004406082808283184) (lf 16040911047) (lf 16040911047))) (node (node (lf 972878684850651272) (lf 3473761) (lf 6789203553321033809962) (lf 972878684850651272)) (node (lf 93089501971846011145191444) (lf 927825091357147160) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535388921925) (lf 864791188308672564) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452495) (lf 8560036922513145774088) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 100616656707719) (lf 1116999920173121560) (lf 882802292578353200) (lf 100616656707719)) (node (lf 136901614297257) (lf 7600896314765679738910) (lf 136901614297257) (lf 136901614297257)) (node (lf 581655) (lf 9150485882748046737466) (lf 581655) (lf 581655)) (node (lf 66528306077753) (lf 8781496933888400261134) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4764852231) (lf 3375385) (lf 7674611236765148987428) (lf 4764852231)) (node (lf 33538393350181) (lf 107215269232704) (lf 1099005861018108008) (lf 33538393350181)) (node (lf 106115691405487) (lf 1116985074618302504) (lf 106115691405487) (lf 106115691405487)) (node (lf 843877) (lf 1004396186398179364) (lf 843877) (lf 843877))) (node (node (lf 12013756563) (lf 3244351) (lf 6789167522324991524902) (lf 12013756563)) (node (lf 1369129474381414440) (lf 783709901536215064) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 125908377215173) (lf 1008919572671741996) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712016103) (lf 122607895576632) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302559) (lf 3244397) (lf 7010609518202224869418) (lf 1302559)) (node (lf 101717107957927) (lf 6715371534432717832222) (lf 101717107957927) (lf 101717107957927)) (node (lf 131405666967755) (lf 927851479636181044) (lf 131405666967755) (lf 131405666967755)) (node (lf 130857723297968) (lf 7674647250169005228040) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 31339370061863) (lf 107213658357800) (lf 7674692309255023198258) (lf 31339370061863)) (node (lf 33539064487963) (lf 9371846796239801221150) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023575) (lf 9150485886046581620800) (lf 2023575) (lf 2023575)) (node (lf 9187586568371679461560) (lf 6567806583544469602324) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 9740205143286557491204) (lf 3227941) (lf 792723702961012772) (lf 9740205143286557491204)) (node (lf 34637770743847) (lf 136352529055820) (lf 34637770743847) (lf 34637770743847)) (node (lf 140200551833775) (lf 927837185984806956) (lf 140200551833775) (lf 140200551833775)) (node (lf 1089999768121016514) (lf 1098994318561935396) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 3691241495) (lf 3408201) (lf 7010591501604692099110) (lf 3691241495)) (node (lf 92487031319406406334308386) (lf 1008889885857579032) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1646665) (lf 1008901980485484590) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 107760730136644) (lf 7315742763) (lf 7315742763))) (node (node (lf 158336117096472) (lf 3473785) (lf 8707800044979138199594) (lf 158336117096472)) (node (lf 9076653869361651925142) (lf 954849988058644510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1513262256791076936) (lf 1117015860944044084) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 66528306159669) (lf 7674728314962298044424) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 97318121824421) (lf 105557613084716) (lf 1098976174204158002) (lf 97318121824421)) (node (lf 105015911211163) (lf 900812289283031080) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 9372062987713613070400) (lf 14564368537) (lf 14564368537)) (node (lf 16846332093) (lf 6789203541226405904404) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 1171471) (lf 3391789) (lf 9002839860469435924516) (lf 1171471)) (node (lf 97318524510351) (lf 7084261376612771282968) (lf 97318524510351) (lf 97318524510351)) (node (lf 70922862583865) (lf 900819985864507436) (lf 70922862583865) (lf 70922862583865)) (node (lf 15906676901) (lf 1004406082405629994) (lf 15906676901) (lf 15906676901))) (node (node (lf 3825410069) (lf 3391829) (lf 9002866883166711824422) (lf 3825410069)) (node (lf 33538661834789) (lf 8264979098121896673304) (lf 33538661834789) (lf 33538661834789)) (node (lf 128106595147913) (lf 864786791067549742) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 6567779555349635563528) (lf 1957999) (lf 1957999))) (node (node (lf 1376421) (lf 878288798956634136) (lf 7231952435987167510576) (lf 1376421)) (node (lf 66524816023605) (lf 86866519293982) (lf 66524816023605) (lf 66524816023605)) (node (lf 64327135043605) (lf 1008906378532192310) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 738668412804562958) (lf 8121147447) (lf 8121147447))) (node (node (lf 101716705222793) (lf 107214061273134) (lf 1098979472739041336) (lf 101716705222793)) (node (lf 1423172670715281460) (lf 864783491727261736) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1007643) (lf 1117015860944044108) (lf 1007643) (lf 1007643)) (node (lf 140204310388927) (lf 7231970434992514236436) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 13020315782) (lf 3514795) (lf 7010510435711887654948) (lf 13020315782)) (node (lf 129205167055019) (lf 1008913531129298998) (lf 8560172060188781084734) (lf 129205167055019)) (node (lf 34638576148511) (lf 864783492532666408) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 1004396184921784334) (lf 1827023) (lf 1827023))) (node (node (lf 14026924169) (lf 3178809) (lf 8560226089090658467876) (lf 14026924169)) (node (lf 8781505959783715651726) (lf 783709901133545496) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 106115624304816) (lf 109956263641132) (lf 106115624304816) (lf 106115624304816)) (node (lf 9076870068535266164902) (lf 116010288939056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3959644171) (lf 3162467) (lf 8781451913285289263146) (lf 3959644171)) (node (lf 93091568025198314593222676) (lf 7822347312344609701912) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12249052440094493458500) (lf 864793387331960884) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9372022478413690945710) (lf 6936741458422261956616) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 127005338427527) (lf 878297595452440606) (lf 1044931879163985968) (lf 127005338427527)) (node (lf 136902151184537) (lf 9371783745845017919518) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827033) (lf 1116994970222952506) (lf 1827033) (lf 1827033)) (node (lf 113643749955258445950812216) (lf 6125057704176870785044) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 11208302727) (lf 3490073) (lf 9002776810074652622884) (lf 11208302727)) (node (lf 11068316686594672508964) (lf 1008911876090257472) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 106115691372703) (lf 8265096200508301541416) (lf 106115691372703) (lf 106115691372703)) (node (lf 942187) (lf 1004399484933111844) (lf 942187) (lf 942187))) (node (node (lf 46732801122323) (lf 3506497) (lf 765703204708368422) (lf 46732801122323)) (node (lf 12953460911) (lf 783709903146827800) (lf 12953460911) (lf 12953460911)) (node (lf 125358554259650) (lf 1117009263874179116) (lf 125358554259650) (lf 125358554259650)) (node (lf 128108608430249) (lf 103362683625532) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 105014032031887) (lf 3309935) (lf 8707709972986590625834) (lf 105014032031887)) (node (lf 105015777091735) (lf 7822176178857304195102) (lf 105015777091735) (lf 105015777091735)) (node (lf 131405532684431) (lf 113254932774964) (lf 131405532684431) (lf 131405532684431)) (node (lf 129757943038128) (lf 7674674271766769500168) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 57727112241161) (lf 878307491728326696) (lf 8707718984583891894322) (lf 57727112241161)) (node (lf 94902964506261946789871642) (lf 8265069173412979130398) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385289) (lf 1008911876090331200) (lf 5973385289) (lf 5973385289)) (node (lf 8523833459) (lf 8707628896098669903892) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 9740205152083657170948) (lf 3162407) (lf 7231925407792333471780) (lf 9740205152083657170948)) (node (lf 61027123585067) (lf 1117005970372755534) (lf 61027123585067) (lf 61027123585067)) (node (lf 9371810785588751548590) (lf 1144009971319816236) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7047258181) (lf 950352991003951142) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268893319) (lf 3391821) (lf 8781478932684030279718) (lf 10268893319)) (node (lf 133603213631667) (lf 7084369463003828371480) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535120453641) (lf 7084369475098456277038) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 127558315147368) (lf 15906726091) (lf 15906726091))) (node (node (lf 319523) (lf 3219847) (lf 1044928580629102634) (lf 319523)) (node (lf 35737953558581) (lf 783713200071098398) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101206735) (lf 7822257256844736544822) (lf 15101206735) (lf 15101206735)) (node (lf 13724918087124272316468) (lf 8781587002582412951560) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 101716705222823) (lf 113262784528428) (lf 846777893605834808) (lf 101716705222823)) (node (lf 7010609527555859234970) (lf 1008898681950535720) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885001) (lf 1144024264971223112) (lf 16711885001) (lf 16711885001)) (node (lf 16779215036) (lf 7674647256766074994708) (lf 16779215036) (lf 16779215036)))) (node (node (node (lf 9961593105863866925062) (lf 3506479) (lf 7674692301558441803812) (lf 9961593105863866925062)) (node (lf 131403519221927) (lf 7822131139562495524888) (lf 131403519221927) (lf 131403519221927)) (node (lf 35738222010417) (lf 1116992771199516716) (lf 35738222010417) (lf 35738222010417)) (node (lf 9003074085041038983332) (lf 950373881993625642) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84628054252196339615170568) (lf 3408215) (lf 1044926381605847078) (lf 84628054252196339615170568)) (node (lf 64324987412517) (lf 864774696439644184) (lf 64324987412517) (lf 64324987412517)) (node (lf 128107668906121) (lf 9371810776238875213870) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503584176538450182190) (lf 7674584199774221926408) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1867941) (lf 107212584615960) (lf 828759097049808944) (lf 1867941)) (node (lf 35737953443865) (lf 1116979577059967006) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974708232082422267924) (lf 9150539923744552026166) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130791) (lf 6936741461720796839950) (lf 16712130791) (lf 16712130791))) (node (node (lf 6789194545579406164104) (lf 1144021519413788718) (lf 8707718990081450033212) (lf 6789194545579406164104)) (node (lf 12953559227) (lf 954855485616848936) (lf 12953559227) (lf 12953559227)) (node (lf 1826971) (lf 9150593980134220103758) (lf 1826971) (lf 1826971)) (node (lf 1148553160883421374) (lf 7674701299961603538964) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 4630683653) (lf 3293449) (lf 9002758795676143108132) (lf 4630683653)) (node (lf 15704998059) (lf 900827140340645946) (lf 8707800055974254477374) (lf 15704998059)) (node (lf 69823216705567) (lf 9150449844055423057960) (lf 69823216705567) (lf 69823216705567)) (node (lf 8657838173) (lf 950349691261059092) (lf 8657838173) (lf 8657838173))) (node (node (lf 1712305) (lf 3391803) (lf 8707908128071660404772) (lf 1712305)) (node (lf 35737416622125) (lf 864774695634173976) (lf 35737416622125) (lf 35737416622125)) (node (lf 581699) (lf 1117002666804314156) (lf 581699) (lf 581699)) (node (lf 66527500738601) (lf 97865125486642) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671579283) (lf 3342691) (lf 7010591503803715354666) (lf 10671579283)) (node (lf 34638441930791) (lf 9150539907251877609496) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535523106831) (lf 900825483422728244) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040927441) (lf 6789194527430081380360) (lf 16040927441) (lf 16040927441))) (node (node (lf 1035923583082487942) (lf 878307491057238046) (lf 6936804531906789441586) (lf 1035923583082487942)) (node (lf 1116998273120780440) (lf 8265006123018195828766) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1728711) (lf 9150539925943575281722) (lf 1728711) (lf 1728711)) (node (lf 136905775554745) (lf 6789140490831622602772) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13355835527) (lf 3440927) (lf 6936768495413189017636) (lf 13355835527)) (node (lf 26941189349391) (lf 109964249628744) (lf 26941189349391) (lf 26941189349391)) (node (lf 140200686117023) (lf 9371954888128416448552) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990885) (lf 1004403882979688484) (lf 1990885) (lf 1990885))) (node (node (lf 10182981059645083369476) (lf 3227973) (lf 8560081975002093977638) (lf 10182981059645083369476)) (node (lf 12953460905) (lf 9371729699350954491928) (lf 12953460905) (lf 12953460905)) (node (lf 98531217785703672605851654) (lf 1144050653250650156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474212521) (lf 950373883335802942) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 999903581552459918) (lf 3195253) (lf 7231979454286396899370) (lf 999903581552459918)) (node (lf 105015642841255) (lf 783713199668428830) (lf 105015642841255) (lf 105015642841255)) (node (lf 8781650092566125265038) (lf 139646433067060) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 7674692286165279014920) (lf 16577896691) (lf 16577896691))) (node (node (lf 31338833158153) (lf 954870334661230632) (lf 8560172053591711318066) (lf 31338833158153)) (node (lf 94905178124557991190806554) (lf 9150593953745941037086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120967257) (lf 8265069192104676802624) (lf 8120967257) (lf 8120967257)) (node (lf 2056427) (lf 6567833605142233874452) (lf 2056427) (lf 2056427)))) (node (node (node (lf 92919001325703) (lf 3309863) (lf 801730902215770148) (lf 92919001325703)) (node (lf 61026049777679) (lf 1144037463741677664) (lf 61026049777679) (lf 61026049777679)) (node (lf 9371806279240076607646) (lf 109955995041836) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7852564517) (lf 1004403883113906214) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671546503) (lf 3408207) (lf 8560136018197622521894) (lf 10671546503)) (node (lf 133053390700723) (lf 8264961083723387158552) (lf 133053390700723) (lf 133053390700723)) (node (lf 57729259970569) (lf 7822239238048180518958) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 7674485120582419595272) (lf 16040943787) (lf 16040943787))) (node (node (lf 29140078370853) (lf 3408255) (lf 6789203556619568693296) (lf 29140078370853)) (node (lf 35737953558569) (lf 7379481342685233922078) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843409) (lf 864791189114060854) (lf 1843409) (lf 1843409)) (node (lf 16712114419) (lf 1044909888931430408) (lf 16712114419) (lf 16712114419))) (node (node (lf 128105521160359) (lf 123158389325868) (lf 7674728341350577111096) (lf 128105521160359)) (node (lf 9224218816401005428890) (lf 6715398561528040243240) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778333) (lf 9371954905720602493000) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 6936804515414115024916) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13892706439) (lf 3244337) (lf 9002857874867945439268) (lf 13892706439)) (node (lf 96218744414351) (lf 756688303235072024) (lf 96218744414351) (lf 96218744414351)) (node (lf 8657575997) (lf 102259682132012) (lf 8657575997) (lf 8657575997)) (node (lf 7047274535) (lf 1071972721200316458) (lf 7047274535) (lf 7047274535))) (node (node (lf 101715094446217) (lf 3359067) (lf 7010555475006696325162) (lf 101715094446217)) (node (lf 64325524332597) (lf 9150449835259330035736) (lf 64325524332597) (lf 64325524332597)) (node (lf 8560262138234951729288) (lf 1008901980485681198) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943791) (lf 9002749773083725561864) (lf 16040943791) (lf 16040943791))) (node (node (lf 88858040197222780681601030) (lf 878301993096364056) (lf 8560136023695180660784) (lf 88858040197222780681601030)) (node (lf 94298575369917379513745432) (lf 7379517371482252951582) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 972894631594852500) (lf 7379562422871689527354) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783975) (lf 765690010568835086) (lf 17114783975) (lf 17114783975))) (node (node (lf 8560118009301034107016) (lf 109964249595956) (lf 8781532987974186729532) (lf 8560118009301034107016)) (node (lf 1564735) (lf 7084369471799921393704) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 9371954912317672259668) (lf 2056395) (lf 2056395)) (node (lf 70927023611969) (lf 9002893894868871446548) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 1062930884510711828) (lf 155655)) (node (lf 32438747488267) (lf 123158389325876) (lf 8707908141265799938108) (lf 32438747488267)) (node (lf 35738356211759) (lf 7084387486198430908456) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 950352988990685192) (lf 6510321741) (lf 6510321741))) (node (node (lf 113810124955783) (lf 3391797) (lf 8707718976887310499876) (lf 113810124955783)) (node (lf 105015105872015) (lf 7084306412609045069848) (lf 105015105872015) (lf 105015105872015)) (node (lf 106115691421881) (lf 900825483422728236) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638257863) (lf 828759094029910064) (lf 15638257863) (lf 15638257863))) (node (node (lf 972878684850667668) (lf 3375457) (lf 8781442906086034505770) (lf 972878684850667668)) (node (lf 64325524299813) (lf 8265042148516679974936) (lf 64325524299813) (lf 64325524299813)) (node (lf 7181279307) (lf 9371954891426951331886) (lf 7181279307) (lf 7181279307)) (node (lf 17114718383) (lf 6936723444023752441864) (lf 17114718383) (lf 17114718383))) (node (node (lf 100617059377319) (lf 927848735823216664) (lf 8707718983484380266544) (lf 100617059377319)) (node (lf 106115288719513) (lf 9371765731446508404766) (lf 106115288719513) (lf 106115288719513)) (node (lf 974937) (lf 9150449853951027707962) (lf 974937) (lf 974937)) (node (lf 70926621139049) (lf 7231970431693979353102) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 2617319431) (lf 3178773) (lf 6936741473815424745508) (lf 2617319431)) (node (lf 33538124898341) (lf 1116999922454822970) (lf 936856483223175236) (lf 33538124898341)) (node (lf 96111964126363120197550110) (lf 9150485872852442087464) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101313240) (lf 122605479657492) (lf 15101313240) (lf 15101313240))) (node (node (lf 10134659219) (lf 3195197) (lf 1062939680603734052) (lf 10134659219)) (node (lf 1369121227842879528) (lf 1008889885857513496) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 46734412161093) (lf 136347495530540) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751456828358694338600) (lf 936849883133509688) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1548443) (lf 3309929) (lf 8781478934883053535274) (lf 1548443)) (node (lf 93696104730989123407757334) (lf 756691601769955358) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 100949364644900102929465358) (lf 1116998268757737524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906513073) (lf 8707655911099364409352) (lf 15906513073) (lf 15906513073))) (node (node (lf 31338833174565) (lf 1008913529518686238) (lf 8781478939281100046386) (lf 31338833174565)) (node (lf 34638710399027) (lf 7822320294045380313118) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826967) (lf 7600959383852160712768) (lf 1826967) (lf 1826967)) (node (lf 1121531563521933528) (lf 9002749779680795328532) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 40133852209157) (lf 3293473) (lf 8707655926492527198244) (lf 40133852209157)) (node (lf 34637904994319) (lf 113262784528460) (lf 34637904994319) (lf 34637904994319)) (node (lf 140200551866543) (lf 864786790262095916) (lf 140200551866543) (lf 140200551866543)) (node (lf 1990891) (lf 1004417077119418404) (lf 1990891) (lf 1990891))) (node (node (lf 1237015) (lf 3227975) (lf 8560090982201348735014) (lf 1237015)) (node (lf 32439150206995) (lf 83567984410648) (lf 32439150206995) (lf 32439150206995)) (node (lf 13893165191) (lf 95662612316206) (lf 13893165191) (lf 13893165191)) (node (lf 9150634525732254580904) (lf 116011228463166) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 6510092319) (lf 3408249) (lf 855777396279197738) (lf 6510092319)) (node (lf 135802505322663) (lf 900806791724892190) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750412361) (lf 1008922871206674484) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 7231979435594699227144) (lf 16846315699) (lf 16846315699))) (node (node (lf 57727649128457) (lf 107214597963820) (lf 1044932978675613746) (lf 57727649128457)) (node (lf 138001394393267) (lf 819747494782402600) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272277) (lf 9371900858127027437632) (lf 15101272277) (lf 15101272277)) (node (lf 16846315707) (lf 8707655917696434176020) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 110512261243017) (lf 3244331) (lf 8560118002699601379364) (lf 110512261243017)) (node (lf 91277957943849737030778894) (lf 711652307498156056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 70922862583869) (lf 139646432870444) (lf 70922862583869) (lf 70922862583869)) (node (lf 15638241445) (lf 950357389318963242) (lf 15638241445) (lf 15638241445))) (node (node (lf 1677910037) (lf 3244369) (lf 7674701309857208188966) (lf 1677910037)) (node (lf 31339638579237) (lf 837753098675372056) (lf 31339638579237) (lf 31339638579237)) (node (lf 99135754527527676485861384) (lf 8264979110216524578862) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429720636300764741676) (lf 6125057697579801018376) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88255274378863047984037892) (lf 3277185) (lf 801737499285536816) (lf 88255274378863047984037892)) (node (lf 66524279136281) (lf 837756396002246686) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990867) (lf 8265042165009354391606) (lf 1990867) (lf 1990867)) (node (lf 1117027414004498644) (lf 6789140487533087719438) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 101716168319113) (lf 878304193596047406) (lf 1044936277210497080) (lf 101716168319113)) (node (lf 35738221977645) (lf 9371729708147047514152) (lf 35738221977645) (lf 35738221977645)) (node (lf 679963) (lf 1008922871206674508) (lf 679963) (lf 679963)) (node (lf 115457138711704186097745982) (lf 9002839851673342902292) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 6567788577942053109796) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 878307492667850806) (lf 1071960073998024764) (lf 90068884478223274941366282)) (node (lf 69823350956079) (lf 9150422822457658785832) (lf 69823350956079) (lf 69823350956079)) (node (lf 1040479) (lf 1004417075240370184) (lf 1040479) (lf 1040479))) (node (node (lf 1450127) (lf 3424567) (lf 8707745998485074772004) (lf 1450127)) (node (lf 7010555477762724118670) (lf 8264898033328603856920) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 869299194305118384) (lf 1008911876090232876) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 1004407182319927344) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269787) (lf 3490145) (lf 6936777505910978658346) (lf 1269787)) (node (lf 93091568025198314593337380) (lf 954846689524023320) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 59928820162635) (lf 1008906378532012084) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203773452463) (lf 8781397851398063046664) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 127004935774343) (lf 1144021517937393688) (lf 8707800048277673082928) (lf 127004935774343)) (node (lf 136901614297241) (lf 7822257243650597011486) (lf 136901614297241) (lf 136901614297241)) (node (lf 974871) (lf 9371846811632964010042) (lf 974871) (lf 974871)) (node (lf 70926621024313) (lf 846754803861651470) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 4765048839) (lf 3408153) (lf 8560054952304818077732) (lf 4765048839)) (node (lf 59926672416805) (lf 927848738507571264) (lf 1099008060041363564) (lf 59926672416805)) (node (lf 106115691405471) (lf 1144006672785178664) (lf 106115691405471) (lf 106115691405471)) (node (lf 876645) (lf 792723699941113892) (lf 876645) (lf 876645))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 6936741474914936373286) (lf 7748434236364146507923)) (node (lf 106114751783081) (lf 6715398552731947221016) (lf 106114751783081) (lf 106114751783081)) (node (lf 116561655931074) (lf 1117005965339246636) (lf 116561655931074) (lf 116561655931074)) (node (lf 15638257865) (lf 950363987596787772) (lf 15638257865) (lf 15638257865))) (node (node (lf 2080563215) (lf 3309933) (lf 7231970447087142141994) (lf 2080563215)) (node (lf 101717107957911) (lf 6862945487022662680606) (lf 101717107957911) (lf 101717107957911)) (node (lf 131405666967695) (lf 1008916274136809524) (lf 131405666967695) (lf 131405666967695)) (node (lf 1071986469257216176) (lf 9002812823478508863496) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 26940786663433) (lf 878297596123529256) (lf 9002857882564526833714) (lf 26940786663433)) (node (lf 67624059232307) (lf 954849988058906654) (lf 67624059232307) (lf 67624059232307)) (node (lf 9076798002143725928598) (lf 9371846814931498893376) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1121531562716496056) (lf 6789167512429386874900) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 9740205152082650513412) (lf 3260709) (lf 6789203550022498926628) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 139651063988300) (lf 25841409253391) (lf 25841409253391)) (node (lf 140200551833759) (lf 954858784151683116) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 1099000915631702052) (lf 1876069) (lf 1876069))) (node (node (lf 3691175943) (lf 3424585) (lf 7674674288259443916838) (lf 3691175943)) (node (lf 92487031301390908245950482) (lf 1116976278525083672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535120453701) (lf 1116988373152989230) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960491) (lf 1044957723055947856) (lf 7449960491) (lf 7449960491))) (node (node (lf 158336117375006) (lf 3506553) (lf 8781587021274110623786) (lf 158336117375006)) (node (lf 9076626847213796245654) (lf 1008893184392396830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027448521) (lf 1144037459110920244) (lf 14027448521) (lf 14027448521)) (node (lf 66528306045013) (lf 882780302345797640) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 101716168335525) (lf 107215269134380) (lf 7010609525898806263864) (lf 101716168335525)) (node (lf 138001528610987) (lf 92364077367336) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 954873077803089992) (lf 15101272265) (lf 15101272265)) (node (lf 16846266557) (lf 6936777493816350752788) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 43432789794827) (lf 3457325) (lf 828752499980042276) (lf 43432789794827)) (node (lf 131403519221931) (lf 7379409281792660979736) (lf 131403519221931) (lf 131403519221931)) (node (lf 4362592305) (lf 100060658843692) (lf 4362592305) (lf 4362592305)) (node (lf 16443547845) (lf 950363986388828202) (lf 16443547845) (lf 16443547845))) (node (node (lf 31337759285257) (lf 3473749) (lf 855775197255942182) (lf 31337759285257)) (node (lf 33538661834773) (lf 9150422813661565763608) (lf 33538661834773) (lf 33538661834773)) (node (lf 128107132035269) (lf 7822284274044454305838) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438324303) (lf 6789140484234552836104) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 15302197413) (lf 878294296514854936) (lf 8707691961886615994416) (lf 15302197413)) (node (lf 31339638497305) (lf 927828389891833886) (lf 31339638497305) (lf 31339638497305)) (node (lf 102762974726248130400632900) (lf 1116992771199696950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 6936723447322287325198) (lf 8523800631) (lf 8523800631))) (node (node (lf 128105521225897) (lf 954870335063883822) (lf 7231979464182001549372) (lf 128105521225897)) (node (lf 1423172670715281452) (lf 900812289283096616) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 104576584825608356753915930) (lf 1144037459110920268) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555360443678942) (lf 7674692292762348781588) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 2483101701) (lf 3547567) (lf 7674593222366639472676) (lf 2483101701)) (node (lf 12483674283) (lf 1116999922186387510) (lf 8707746012778725933118) (lf 12483674283)) (node (lf 69823216705591) (lf 7600923341861002149928) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089183) (lf 950363984509779982) (lf 2089183) (lf 2089183))) (node (node (lf 14027202703) (lf 3211577) (lf 8707800041680603316260) (lf 14027202703)) (node (lf 8781505959783715618958) (lf 83566373732376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115624272048) (lf 927851479636181036) (lf 106115624272048) (lf 106115624272048)) (node (lf 1908841) (lf 122607358705712) (lf 1908841) (lf 1908841))) (node (node (lf 1302683) (lf 3195235) (lf 9002812842170206535722) (lf 1302683)) (node (lf 1499191) (lf 8265069170114444247064) (lf 1499191) (lf 1499191)) (node (lf 12249124504285802504266) (lf 927843783054671924) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040960233) (lf 7010528434717234380808) (lf 16040960233) (lf 16040960233))) (node (node (lf 127005875298439) (lf 107212987334686) (lf 9003074054247129382960) (lf 127005875298439)) (node (lf 136901614182553) (lf 7379562407478526738462) (lf 136901614182553) (lf 136901614182553)) (node (lf 1777863) (lf 1144016568389828666) (lf 1777863) (lf 1777863)) (node (lf 113643491687329514818043960) (lf 6272631656766815633428) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13355786375) (lf 3522841) (lf 765702105196740644) (lf 13355786375)) (node (lf 1433647) (lf 1008913531800387648) (lf 1433647) (lf 1433647)) (node (lf 140200686117047) (lf 9150539916047970631720) (lf 140200686117047) (lf 140200686117047)) (node (lf 106994141370981130044981282) (lf 950357388916310052) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46732801155093) (lf 3522881) (lf 6567833615037838524454) (lf 46732801155093)) (node (lf 12953460911) (lf 7600842268271616311320) (lf 12953460911) (lf 12953460911)) (node (lf 1630279) (lf 1144030862041055276) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 116011094245436) (lf 16712016101) (lf 16712016101))) (node (node (lf 105014031999119) (lf 3342703) (lf 8781496949281563050026) (lf 105014031999119)) (node (lf 135802505339063) (lf 8264898036627138740254) (lf 135802505339063) (lf 135802505339063)) (node (lf 8781650092566125297862) (lf 116553870311476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 828737106817253384) (lf 1990771) (lf 1990771))) (node (node (lf 31339370061861) (lf 900827139132686376) (lf 9002866889763781591090) (lf 31339370061861)) (node (lf 94905178124558541550665770) (lf 8265096195010743402526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901717) (lf 1116998268757835840) (lf 8120901717) (lf 8120901717)) (node (lf 8523833403) (lf 8781415872393642328084) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10268778631) (lf 3211559) (lf 7674647265562168016932) (lf 10268778631)) (node (lf 61026049810447) (lf 1144027568137027662) (lf 61026049810447) (lf 61026049810447)) (node (lf 9371810785588751548574) (lf 100059182432300) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047258149) (lf 1004396186532397094) (lf 7047258149) (lf 7047258149))) (node (node (lf 12282175639) (lf 3440973) (lf 828753599491670054) (lf 12282175639)) (node (lf 133602945163411) (lf 7379517368183718068248) (lf 133602945163411) (lf 133602945163411)) (node (lf 57729259986953) (lf 7379517380278345973806) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 134154579607668) (lf 15906726059) (lf 15906726059))) (node (node (lf 352291) (lf 3416479) (lf 9003074050948594499626) (lf 352291)) (node (lf 31339772813353) (lf 6715398556030482104350) (lf 31339772813353) (lf 31339772813353)) (node (lf 1712335) (lf 8264979114614571089974) (lf 1712335) (lf 1712335)) (node (lf 112434528969722038816768052) (lf 9002947931467330224136) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 97318121824393) (lf 116561319460908) (lf 7231979461982978293816) (lf 97318121824393)) (node (lf 9224227824150620029098) (lf 1116985074618040360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564270233) (lf 8265069196502723313736) (lf 14564270233) (lf 14564270233)) (node (lf 16779149500) (lf 8707664924895688933396) (lf 16779149500) (lf 16779149500)))) (node (node (node (lf 9961593105864873598982) (lf 3522863) (lf 8560136017098110894116) (lf 9961593105864873598982)) (node (lf 105015240155279) (lf 8264852997332330070040) (lf 105015240155279) (lf 105015240155279)) (node (lf 4362575929) (lf 1144014369366392876) (lf 4362575929) (lf 4362575929)) (node (lf 1892455) (lf 1044951123436044330) (lf 1892455) (lf 1892455))) (node (node (lf 84122774184073) (lf 3424599) (lf 6567833617236861780010) (lf 84122774184073)) (node (lf 64324987412501) (lf 7600923333064909127704) (lf 64324987412501) (lf 64324987412501)) (node (lf 8560262142083443769540) (lf 7822320302841473335342) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13503516619794991923246) (lf 8560027915313891016712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1368103) (lf 783709901133471768) (lf 7010609521500759752752) (lf 1368103)) (node (lf 66524816023593) (lf 1144001175226843166) (lf 66524816023593) (lf 66524816023593)) (node (lf 134704738771093) (lf 9371900852629469298742) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130743) (lf 7674611224670521081870) (lf 16712130743) (lf 16712130743))) (node (node (lf 8560118009301034123428) (lf 107214597963828) (lf 855787291883847740) (lf 8560118009301034123428)) (node (lf 12953559227) (lf 1008898681950601256) (lf 12953559227) (lf 12953559227)) (node (lf 1728715) (lf 9371954909019137376334) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 9002866873271107174420) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 4630814725) (lf 3326217) (lf 747687706687225892) (lf 4630814725)) (node (lf 128655344124075) (lf 107214866579514) (lf 9002947961154144174142) (lf 128655344124075)) (node (lf 34638307647519) (lf 9371810772940340330536) (lf 34638307647519) (lf 34638307647519)) (node (lf 8657838169) (lf 1004392886789505044) (lf 8657838169) (lf 8657838169))) (node (node (lf 14027202697) (lf 3440955) (lf 8781695104366632828964) (lf 14027202697)) (node (lf 35737416622121) (lf 900803493190008856) (lf 35737416622121) (lf 35737416622121)) (node (lf 1614019) (lf 1144024264971190316) (lf 1614019) (lf 1614019)) (node (lf 66527500509225) (lf 116010423156786) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12550660251) (lf 3178857) (lf 7231952432688632627242) (lf 12550660251)) (node (lf 34638307680295) (lf 9371900836136794882072) (lf 34638307680295) (lf 34638307680295)) (node (lf 61028331806735) (lf 105558217064500) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040927409) (lf 6936768480020026228744) (lf 16040927409) (lf 16040927409))) (node (node (lf 1035927981128999046) (lf 900827138461597726) (lf 7010591508201761865778) (lf 1035927981128999046)) (node (lf 1116994424628641944) (lf 9150449838557864919070) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 2023635) (lf 9150593969139103825978) (lf 2023635) (lf 2023635)) (node (lf 136905641238745) (lf 6936714443421567451156) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11208417415) (lf 3473695) (lf 7010555471708161441828) (lf 11208417415)) (node (lf 61026184060971) (lf 927851487487967304) (lf 61026184060971) (lf 61026184060971)) (node (lf 105015911309487) (lf 9372062974519473537064) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876163) (lf 950362886474530852) (lf 1876163) (lf 1876163))) (node (node (lf 10268876947) (lf 3293509) (lf 792724802472640550) (lf 10268876947)) (node (lf 1450153) (lf 819738698689445912) (lf 1450153) (lf 1450153)) (node (lf 13893181639) (lf 819750793317351470) (lf 13893181639) (lf 13893181639)) (node (lf 16712016073) (lf 1044951124778221630) (lf 16712016073) (lf 16712016073))) (node (node (lf 999903581552427150) (lf 3277173) (lf 7674701312056231444522) (lf 999903581552427150)) (node (lf 105015642841239) (lf 86864908615710) (lf 105015642841239) (lf 105015642841239)) (node (lf 8781650092016033906830) (lf 954876376337989684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 8560136001704948105224) (lf 16846332147) (lf 16846332147))) (node (node (lf 57728185999397) (lf 1008913530189774888) (lf 882803392089980978) (lf 57728185999397)) (node (lf 105016045559987) (lf 9371954882630858309662) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288921) (lf 9150512907644345892928) (lf 6510288921) (lf 6510288921)) (node (lf 2056379) (lf 6789194534027151147028) (lf 2056379) (lf 2056379)))) (node (node (node (lf 110511187370119) (lf 3326247) (lf 6936804524210208047140) (lf 110511187370119)) (node (lf 61027123585039) (lf 1144050657881211000) (lf 61027123585039) (lf 61027123585039)) (node (lf 1581121) (lf 5100699692) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1004407181648838694) (lf 6778560549) (lf 6778560549))) (node (node (lf 12282224791) (lf 3440975) (lf 8707709970787567370278) (lf 12282224791)) (node (lf 133053122240658) (lf 9150404799263056248856) (lf 133053122240658) (lf 133053122240658)) (node (lf 57729796874249) (lf 8264961095818015064110) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 6051198663690790535176) (lf 16846250155) (lf 16846250155))) (node (node (lf 29139809902597) (lf 3441023) (lf 6936777509209513541680) (lf 29139809902597)) (node (lf 35737953558553) (lf 7822203200455068467230) (lf 35737953558553) (lf 35737953558553)) (node (lf 696403) (lf 7822284278442500816950) (lf 696403) (lf 696403)) (node (lf 16443662549) (lf 8781316789903305113614) (lf 16443662549) (lf 16443662549))) (node (node (lf 128104447402121) (lf 136352529055788) (lf 882806690624864312) (lf 128104447402121)) (node (lf 1548349) (lf 6862972514117985091624) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 9372062992111659581512) (lf 761931) (lf 761931)) (node (lf 70927023792239) (lf 7010591491709087449108) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11745353871) (lf 3326257) (lf 846766898489557028) (lf 11745353871)) (node (lf 131403384971431) (lf 6420223625954293252120) (lf 131403384971431) (lf 131403384971431)) (node (lf 4362543153) (lf 927843783054671916) (lf 4362543153) (lf 4362543153)) (node (lf 7449927719) (lf 1071979318270083114) (lf 7449927719) (lf 7449927719))) (node (node (lf 119309428007061) (lf 3391835) (lf 7231916403891613597738) (lf 119309428007061)) (node (lf 31339638464533) (lf 9371810764144247308312) (lf 31339638464533) (lf 31339638464533)) (node (lf 8560262142083443769480) (lf 1144009971320061998) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114718439) (lf 738665114269679624) (lf 17114718439) (lf 17114718439))) (node (node (lf 88859811120685952419553314) (lf 878304192119652376) (lf 8707709976285125509168) (lf 88859811120685952419553314)) (node (lf 94300641436780481776877608) (lf 819741998700740638) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1098997070630109332) (lf 864793388137316410) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783927) (lf 6789194530728616263694) (lf 17114783927) (lf 17114783927))) (node (node (lf 1400875) (lf 13086851124) (lf 882808889648119868) (lf 1400875)) (node (lf 35738356244535) (lf 7379517376979811090472) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 9372062998708729348180) (lf 1663131) (lf 1663131)) (node (lf 70926620958785) (lf 9002947938064399990804) (lf 70926620958785) (lf 70926620958785)))))))
set_option maxRecDepth 524288 in
private def p42018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215c95f8881100a4a941f781b31e4633041e092ed1e794afe0aa823702fe060418f802b1e920a0476e52a5a616068c1f781b31e4605d431d86670cda19c47a88f531eae08941188f191e7a086c10e8237074a4a941e08f2d1e92056439c92cd1e6a073c785867d063e4afa966c1b31e4605d43368f5304623cf41128f190c7608741e08f49254a3cb41d2821b0ce23d5c3338f512616068c1f7878d262211a418c92cca62b19fc1418f54a62708dc0aa831d02fe05f433f802b1eaa0a1476e531182b21ce4166831906363d2413d8f0aa61f1b7c301530da5ca0aaa4a0c56b0ada4c147a6483792a6220240bc817106d203e3ac80bd101e2502983d3070eb14c2e0d981730cce19b439a530985123d22983c56b0ada12d47a65305893e12d2981c0410b5d4c06499893ea5eb00ec0ce52b192aa21ea495d2591ea90fbe0b692f507de0e944958f3525623cb49518f5706064c02495d2a31eae4c0c4958f2ca60707a47a88653039e3c2c33e81a325ea0fbc0d982c9058a05d433686731ea63d3424d93031e3249f4366817f0c6e215c4aa8916a60748dc97a83ef25bb0e9410e492ba5ea0fbc1d2929512564b74980cee325ff02a40ba863d05c124ae97a831703d23d447ab8653039e3c2c33e81a303663c8c78c927d02fe2154402892b02ea19b47a9822524a94bf677192fb9eae4be605492b2a5ef254c42a52f582aa3c2c0b681cf1e6a056479681571e324b7477180a902ea18f433882e11eae0f0c17e8f3ca5e719b40b743ef87de05b2978c67102e54bbe0c0802b1db94bb643c92ec87df0fbc79681750ce23d5c17882f725cf3cf448ec1291dc520264048858902321ac31b881112394b663e88f56a5630bac9674535894200f429a868d09950fbe0d98f2325b23b8c054923702ea18f4336923305c23d4c95892a507de08dc10d92e6a54b089411888a7a54a3c621f7c1a3054a21e443d8805100e218c45392ef1e320f0c1f78f3ca5df1b3410652b1a5b23b8c0ba863d24660c5c3388f5701520b840d98f2325de3cf41e183bf1e323d2495884691e694bbe17e84631e6a0cac7a452ed88f60a92975c6d325d31b5430152e79e323c8c93e823b067a3d22972c85512a621e2971c4a30c054b860708350a5b34b6496e8f18a5bf21ec40388a707dd4b760ba863b0ce23d5c1848f3d0786087296dc3c325914b660d98f2325b2089496152d9a5463d5c1818f3503fe06cc0e7927d03463c8c0ba866d1ea61b3410692bb90c6201443c82a6a56307fc0d181b31e46073c0f48f0b24fa3d4433e817f10ae201c43281750cda3d4c3668225041906ce9588f3525763b8c0d98303259d4b5e4aa8864836706cc0e6816ca5ab18ec10d52d38c82086a94dc7d11ea52216126929b1e310fb642a8805114a0fb2405c80b11094b4608d83d8a53708dc12d929a836706cc967d2a31ead4b361bf888112a62252965d2cb05660adc5e552cb988e0af45e141b39e1606cc7a8875b83ca4b1a0d9d2b11e6a1e3432981b30cfa1d6c351482b893e19cc258475ba5623cd43c6865325763b8c4908807127a1d6c2b6882aa5931b5c10e482ba4de3d32407c80f10554b1e333816ea58b254c43152bba5764b0e7a992c18cda05d295fc17f059a4af642b895511054aee0ba86710dc64ae609487daa56f003c26180c50bae13fa95ac5c90afd22f64a188bca5671d0417052b183c205b2957c67302e10f361e68602a55b24b4955c94310994aa632d801b02d54a9e370821ca54b0f0c79e52a38ce205d2950c0a905c14a7e43386cf1233202448c8636a53b091494dcf5525331b7410d5297877e4a5616e863d02e94a4e2e38624a523055c015824f030120e64ad8838a51f164441e894b11ed4a3677a8f3d060a3b8a945c36506f62b52944c11902360b82790c0270cfa060278bcdad16120dac6984f019e423c0478982411e2d3c867908f0904763c0a790c24d04723c82943c7010c994a1636b821ea5071a3c368871491a325244a588b2902b088c1d58c44902725344a78813102a234441a84e52503163407a527f9272234293ecf0b1e4608e478c45598c26173c2ac8624a4f701e493c4ef78362069477b4efd8c263b962e886269dbf3b7c77282f31df93b7e17b82f51dbd49e608b8138a4bf185492f5277a08e1444821527589e213ac2d752738dbe086a3a1c5af0c061d0c32687c30f051f1e1ee85018f921f1c32644fb8a02165c27d5271893e15e433784b4a4df19cc0ba526d8db61b64301526b82320052934c5d70215499e48486ab92ae23b2354c6ab0c5a1aa2932c5050a29238e40a88e2a4c7362c2228cf8a4c311142208cdea4bf12fc29e525d8f8a1fca92dc7bf0fb1496636e821ea4af0e3c2ec810a87af21044888962821b085c10d811b0dbe1b843014103821a166c08143d587ae18041ea52558d9a1b92929c6790d9e1bda928c28b0341493e08f813aa49b0d541ff924b858a0c92924c0cb016e03d2923c2c507c20c42922c5c506ce1e52921c0c3247b04140838061073517762ee8b9f1b92051457e45dda47a2ef40a18b208b07157c2c185dd0ae5490608b813aa47f490491f8d6306b2349a920cafd15be0d54567523f86d60d7c688523d8292051c53c523b8c1618346fa52399dc603b479a52378c7605d291ac15704aa0ea4106523381520b7a918c15302cd) (ReplayFast.packedGroup 6 0x2477a83d1266e06640d081dd0d1e3d447aa865726723c641e183cb1e7a3d24116824926514ce60048ef502a6088411f86cf041a219c4a1884d02ce006c9198ee2a66f0cb499ac00f05bd0f461d2832d1c1e190c3a081a11eae00fc01d8edd0af23c641e183cb07a233047a48141048e04c45aa457980123bd432e8153047a0884035820b10ce250c426857902ca4cce79e932f86162472985c285065a4cbc999864326160682999c32d05b94cc632086470342003c171532f850a0cb4998930b265d4cc6142832d0c860b72997cf23050a0cb499280091dea054c707819f03ba3d4432b932f1e32088416e82db0e6e1d0405680ab01523d5c771801b0616058c424884b12a62554431891510f6002c7aa828905163d240a08edd00d62fac152930988060ffc5b2400b8d9e19e4005525180123bd4110832d0af221244a98863261201ac76e9251050e3d547a492358d9e48d2997c285065a4caa996cf3d045a4ca2995c2dd0c8e0872994c57908c64c9e42592b105494c260048ef5045a054c1078beb0d9e0ea49848f54a64b08dc99281a1001e00ec1718edd0c8e08f498e5325846e1904347821f1eaa08fc78c42859e463c2c142823724fa09141208f551e921b741e5821e850b3c8c0048ef502a60a144a988490af23cf4991929b263e059a94dc0091dea197494d8f56a647002477a8221045e3c6496d8f52a537002477a865b25354c860048ef5263f006c48e457980123bd40a983df045a1b247ab874125da4c7c7a9865b02ca059c946801f246602a47a6866f0af2031492b8766a63f1d0497680091dea054c7068e0f0cd24c540b18167251a197c32b92331e9a3d44198849f0af249d425953158cd2002477a801f00363d34771849f0af212d2364c1530cba0c1c0b242859e163c8c364886310aa002477a8153062e4c54195817d0c5a18c433f8f49000200140158f551dba4c7c0b3820f10963c644aa86dd050a21ec10f83c31e7a118c152531f80123bd411682211e7a3c641e19307850a085a364cf0b1e46002477a86c905b60b7c3a08f572642002477a865d074a054c9838f1907960f0c7a48f3d08c60c1c98d8164a60f218c42a820d041618c400281808d93218c79180091dea054c00980a91dc6006c364931f05ba18f439b87411eae19741858169109e24cc49f80091dea0c2c32e9306a63f002477a931f264308b411088a6a63f0e940048ef51dc6006c0a9820d1e320f2c1e18f491e7a4a34231931b02c51b260048ef501523b8c00d886310aa3c2c79181530c5e18c40bf8181000a00ac76e86c9074a2fac78c83cb07863d2479e928d045a118c0b4931b909a250c98cc8a907d12fae0a9822104151b2636480091dea02a477180ab015a3c8c70782dd0e8e1d143a08f5706164c647a9931b03f22f6c5f5821d1e321b3c7aa828d1e92105409d8b2aa6331b243669319263b087c78c531b80123bd418586c92636087c78c86cf0e2e3d5298dc0091dea054c3648e0f043a3c6436782211eaa082c1468f49082a105c3f8813b16ed4c6636686cb1e320a147aa531580123bd40a98317065a3c2c0d2817ea617003c16d52ed865e02ac16f52c38cca0e6c1d1832f066203fc95ed2750b5e1a1c36352a58b9216ba94ec041033d4a5e34985ae9983002477a8f3d251a0bb41838f2d1eae0cb4491c7412465209e3a082dc8f533cd43c78f5883671ea42cc87b08013002498581d30366201696087348017083c005863687df250c49141218242005218fc68f00764942004c1b31e46002479e847b2616068c952831f1e323c2c0d9927d25da07a47a8867d25864c5c40288792629002698581a3254a0c7c78c8f0b036649f497681e91ea219f49619317100a21e479182a500124bb41f7832b252d0fbe0d98f2308de3d22004cf2d2616068c18f81b324fa0024431880510f24a941538f2280133c2c98592ed03d23d4433e831f036649f478c8157254a068c1f792bd07560ec46608f3d1e924a7442a8805104e4b0c1078003001204a40ba8ee30ce619c405e93191e994b0e18f8f190d9a4b0a94ecf0b26164bb40f48f510cfa0c7c0d9927d1e32055c95281a303024a440028edd041e0a3494e52bd82ae08341058635000a00240c092bd05a14c662b68f56a62f055c42a8863030200141075315854a3c8a988c64705b94bb60d9930b25bb0f040fd52cf9eaa0a3476e52cd92b6251295fc7bf07b94a763678f549007200c0064cc1a54a0fbc620431f863e0f063338174863f0f0418f930b036607ec13f873287834c2c0d983c11e16074c10d86d70dba1cba166c15506360b32441c237262600ac7a4931503010c7e44186dd25ba0c7a441d30b03d206cc4414c598e823d5a18fd30b03d206cc18f8883a5821cba18fc31f1e5a4c2c0f48f51039e3c2c33e8155254a068c1f781b31e46220476e802b0486060442a8805114a0f041418f4918b20f0c79e846307d5220636e8807850a086a1e0d2a507de06cc791929d18810c7e98581cf1e160f0418f8f4903d206cc0ba863b0cda086c141872e87830f0498581cf1e1605541f782cd0e724b3a1e0d30b03d23d440e78f0b0cfa05540d181b31e46220c403885707823d24120831f02fd0f0698581a3039e3c2c0f48f510cfa220c4038857257e06cc791929d2616068c0e78f0b03d23d4433e8883100e)) (q (ReplayFast.packedGroup 6 0x1b5c10d826f08cd02ee004928d1e7a0e9410680091dea3b8c00d928d02a6383470780ba800b002477a8ee300364a3479e81531c1a383c113800512a6212405dc16b017a19747a880bb1ead000e1428f3d0146002477a81851e9a24ac78c82271c1e383400580a3050a06147a6892b1e32096c1968f0b06563d244428f3d062e0e940048ef502a600144a988490006245405e865d1ea23d5c0f784648007002477a81530006082c432895511560fc2495c3d324e21f5248ac2851e7a002477a81531c1a383c0b58167017a0c1c0d18f511eae11963d092c2830b11941428f3d04b60cb4785832b1e920c5c00580091dea054c00f81851e32089c48a884912a6001642a88630009245605e88a78e4a3d4225ac0091dea089c0a9923504163d5403582791db9061612d832d1e160cac7a4888508ca0a1479e80a3062e0e9400580091dea054c36b83f1043622b4047826f12863b747aa8859030911967a9828504b6028c195832f00163cf40048ef504663d24707808f249e3b74232813116890fc60478edd08ca0fae09884268177198c05d425b8146002477a83f11ea6096c1198229114d096e1f8825b117e002477a83eb00363b8c919874702521f621f5c25b117e3d5c0048ef507d612d499943eb80123bd412d88bf1eae197405183a502a605ac42689431152245478c83c307963cf47a4846507d524564268943125a0fc47a980091dea096c45f8f570cba4952452d2c510910fc605188a502360fc245fc74105bd229612d88298e8e0b7a407c905117d1bd6136821a896b002477a830718b20b7a1f8c3f10dae086c05183c31e7a0f2c005826904de3c2c233cf551e92002477a8e0f0e4a0adc1598f511eb249740d584670fc2307a255c64705bd02f60048ef50cae054c05e43f19e32028c00582851e7a0f6c245808f1dba002477a82270e360ae47ac8f5508fa095c62340bd82d6059c66080bc850b0fe4051425b814602b4054825b07f23cf212dc3df02550836426894311520fc205ec1ab1e1502ee0f787a11051028e106800b00123bd405d845f091612347a48f3d017a3d44051832d1e160a147ab830704b50a163a092b3251202a4095425b87e612ac45240a380123bd416e82db0e6e1d0405180ad01523d5c771928d0cba006c48a880e817b002c05d8f59091a083400480bd05ba0b6c3a080a91eae3b8c9468789050902f60048ef50cae002c05d848d1e7a122c7a4820d062e0cb4785867d0356096c42489530179096e0048ef502a6059425a8166817b002477a815310aa218c0bf8005046e096a05dc20d00123bd40a980bb062e0cac1968f491e1602f425a86f51ea2195c33e81ab02ce21244a9885502fe08dc126825b84b624ac78c46f581760cc4197800b1c1a383c0f786f51eae1d0495987a10cc602a4414c7670746173495e857c8deb02f40048ef5060e4cca25ac0091dea006c77180a902524acc79e83071ead02f605d832d1e160cac7a48331065e0c5c106800b00123bd40a98e0d1c1e02f417092b30c7a192c7ab865d096a05ac0b2801f03563d347a89275096112d632380091dea054c424895310aa12d47a8867d035605fc11b824d263912d642484ab92a624c438f87251eaa3d4c7ac867f0d96096c3f086f4817b02ec1968f0b06563d2418b820d0016002477a81530026028c05680a905ae3b8c00d84b51eae12ac977856b017a20a4499884f02d64a6c09552ef80123bd43b387a1071a3d440d58bc48957002477a81530c76193c331816b1ea2212433e81ab12a6215425544b580123bd400d81530cba05ac424884f12a624cc42a8829017a15ac2b68f4d096a18ec3328f510cfa06ac255c4ab02fe093478c40bb841a002c0048ef502a60b7416d863d0c961d0405180a91eae3b8c32e801b061605ac425884f12aa24cc4908829017a02ec2b5856d01ca3d341ce839909661e140d181ef03aa13347a88f0b0cfa1a9a106c0091dea083478c822704523cf47a9929b02521f447718f5700360c2c97782dd05b618f439b80a31282203a977c0091dea002c1068f19044e3cf424682291ea61f447ab81291dc60c2c7ac87cf1c1e0cbc198832b1e9249043f884731a52345420e8b68841b383470792a7041a3cf4928c127261e0872106c0091dea08cc1064beb844e08cc78c820da5923d4a0c2c67f00560612002c24d075208341058631000a061248ace0d1c1e2fac48a8f1897d70874953930e922b15b47a680091dea054c32e801b02d621344a1892d122a19ac92a8f52922b15b47a6856b002612d22bcc6850c9912ae10f80091dea054c11b826d25dd0f462618014850b1cdc0048ef502a6197400d816b109e24cc49f87548493126c2b684aa80173c8c0048ef50016069478581a3065a06ec7a88689033e00fc020800f1c1a383c16f863d0e8a16bc3d2839f0bae1b1a005cf2300123bd40a98285065a4c2c1d28249046e0f4478c82210af24ca4928819f1e7a077494d8f51265a1cdc3a08f57265e21244a98863122a2fac005806b1eaa0a2c76e532f80123bd40a9932f02c94cb60048ef5044208dc0a9923326723b8c7aa801b0516059c76e884900d6254c431820aa653002477a86430d1e1a247aa8f510cae4ce22bcc3a500764cdc76e87410af23d5a1e8cf23050a4c2c124823700123bd413d83c3265a3d22124c3a5065a) (q (ReplayFast.packedGroup 6 0x61605e81851e7a12d4002848900063cd47ac848118b506160018185017a12d4106884d128622a479a847707e502f60c2800500063cd40048ef502a60e941e583bf1e323cf417c8227041a21244a98863017a3d4c366825b042102f600283cb1e32002477a83bf1e7a089c1d280031e6a0be40c2820d1092254c4318153017a082c12dc06b011e3b720c2c00500063cd40048ef5034e06fc78584671ea102f600283cb1e32023c76e825704b500160048ef5030a001411b80bd1e7a08cc1138f531e3209b636b821a817b09b47a4800304f1001613680bd030a0e947a480031e6a002477a82791e7a08cc1138f531e321b5c10d8269000a3c2c42c831d128622b41f842799e6a002477a81292472040c771846b05fe2b0a136c0bd030a0e940018f3500123bd422f826d1e320f0c79e82f904663d4c36b821b07da0012136c0bd030a002477a822704f1061605e80031e6a002477a826d030a0be413cc3f51e79061605e818504da117c1d28f4900063cd40048ef51c1e0fd408d8f3d07d222a44a1884d050a069c0df8f0b1ea20d0c13c8edd028204c459f418584da02f415781a308be0e940c28285109a0fd44a193191e7906160018f350012061477a42af84da0abc0018f3500123bd40c28bc4855f000c79a80091dea069c0df8f0b1ea21a2415b819a850b002477a8153041a058c9908f3c830b0bfc18081851dc509b60048ef51e92000c79a846b18b60bfc17c92e6817b3d240018f35096a09b40d180bd1e7a11841c1820d1092254c42a82bd18f20ea43d48f18817b3d240018f351eb211b425a826d017a3d443c781a300123bd432b82851096255444b837f062e213c499893f096a0b7416d863d0e6e1d040548f571dc625043ab428580123bd40a9931f02d102f60d184b500063cd40048ef503b23c2c18e888507023d6423680bc84db0a147a480031e6a002477a815304da069c0df86311e163d4478c82791dba094c03582af1e7a11841c183a91536082c1b1886512aa22ac1f542af80063cd40048ef5037e3d4448a87251ea509b614284b51e92000c1368f19055e3cf4540812924710abe1c183a9179109b60018f350f524a9c14284b50006002477a885712aa245c540923901524be41708f570c8e1cdc3a387450cba08644d880091dea054c707826904da09bc7858f550a7619fc5f987f70c6e1bbc5fd4285896a3d241428f3d07060abc3648f190f1618c60018f35001218c477a46c98706000c79a846100123bd40a98e0d1c1e0ea45e481a7037e3c2c7a8868904f23b74129806b041621944aa88ab0d920c5c1f546c9979231a40cf8365001e010401f8c8305c617643a285ae855f1b241428f3d0706000c79a8f4908c2039425a81a3055e0834424884b12a6255442a8863112e0df44528317063a3c6478583a9246a31147aa82530d1e3b7444ac03b03411b261428f3d0706000c79a8f4908c212d463c83a91e321b240d1878b841a21244a9885511491b260018f3508c20e0c63c83a91e32002477a8bcb0c63069c3188f0a870700245f58ef4850b3d240018f3500123bd41428f53070606fc453438380063cd47ac80e5096a002477a8383112e255449e810301524be41708f570e6e1974232438380063cd423683830f164b621c0c153112a22644a9893310aa213c0bf817d0c5a00040b44285896a3d240018f3500123bd40a9865b07023d4448a8285112a22644a9893310aa213c0b281690d920004785831d110a05f248ac0091dea12d40018f3502a6069c78582791dba1b243188f190d9a01ac129820f10ce250c42692a912391b260048ef504523c64318c269042d0a167a483811ea2039436480091dea196c07284b51e92000c79a815302ca21244a9885510c6229478c86cd0c620c5c18e8f0b0d12076413c819b1dba08dc14248a580063cd43d4c005042d1b260048ef5096a000c79a82291e32085c1348f0b063a18c6235837c8703039425a80031e6a002477a81bf0c6208a478c8217000a09a442a8f0b12a60c7444a86c9070118c60018f3500123bd40df865b01ca12d40a981651096255444b863102051b2600187a88c63000c79a80091dea06fc25a80a925f20b6c7ab83170f1a0e0225ac0031e6a002477a82ff06024bf2233c33d0d120764138819a88cb1e2c3aa40a38d9e028a214cf551dba109e3678257050b01ac107427984e61a240ec92f484b71c6c7aa420d80123bd40a9820c817700ac127815304b60604316863102ca229405d425b82a6215442b895312aa212443281650c5e02ea106c1650d92058c32d8f57262a3d4a0c2c9231ead05ae05482da817b000c79a837f06fa1e2c97d9238817701ac127820e8147094433f9316801701040ce400580123bd4134826b1e163d240d3931280070014707825b0656028c197800b0006493c7ac838708be0a1479e832d1e163d2418b83a5110a02ec78c80bd096a21944aa88ab084e10a409887e11dba09e47aa40bd952a2cf40a2862918a102ee12d832d1e160cac7a48885000a383c051832f0016493c7ac833107a61fc405e81311dba09b437a8c550dba02ea05ecb3d16a609bc05dc7e11ea900160058003050a3cf40048ef50466089c7a98f190dae0adc10d4003850a3cf412d832d1e160cac7a480a305aa0cc419783170016002477a8003000a3c6405d82331ea6) (ReplayFast.packedGroup 6 0x4bee49c88e0979b2f345ea92ef8c324af25e6c61925de1d5c5eb8bcb135a182c2de814914fa034c452927900da02045e892fb0b9a175c5e98bcd0c0a151c25c8623120e256c46d85250a0a2f3a97dc7a90736041a977c75717ae2f2c3ff92e797aa4b6630992bca4971db41ad924aa59f10c4961c3f709294af62ae8628a5631864224924ea53b140494e448f88560fd424748a9822e22a2954c5670c054a7621f83d907b60b54426492b80ae1ea23c5d27907f6023c24c47578eae1e2c49581b3135a0fec356929ba51a4a663dd87d4a52f155c29e52938eee1eaa946c6b724fa193248ec3f7123949f637487bd0fa549ee30c842f249d210e45c88429eb30fec7ac92398c021f527accbc7178a0fec498812b179205ac16291b1239a05b47aac30720b924ae3ab839514fa3bf45ea85bf07122f1c065892b17b21dbc5e283530f1626b41fd89310fb61f545e486e90dd61eec20b82c5179e193419286070eea1ab444587a712b6172c2ea88eb17a62f342af80b7094e15c2447c94b111d20c64a588309ea31dd4706c7710c9924c63df83f90fa924763df87d48eaf2f2c48e8757164d247630c8bcb1c1a247449843f187e2256248ecbcb123a052453e491d935a045c30c80d30272229448e492b8f161dcc4958bcb1eaa1eac2cd85d90ba229f45ea8f591ea148d638285369eb3185c21e87f10c0204ea7aac92b17960e5453e8efd1eaa3d445ea4f55925624fc5e54f538c2e10f49204f51828a2c9a791c7c30f821932785c5670f821d22772c25723013b8e04085389dbb158c2bf4e0f8ac615ea487c911121d24ae4958e0d8bb2174453e814917a924ae30b89ad19822f540a38149164e24ac53e4cc18c2e3b9262cc4c30b5d11ae35b846a97d702c40618bd30abe16cc2b949b1858a46c24a0c70b0e1e1932455c0b70ae520d63b986170eba1d843dc88aa8f171e2c5ec8617106a24c67728bd4906b20d4593894112622f2a4a0c78b17b224fe3b98617087a24f63dc87f092631e2c5ec8617135a052453e85d91257034c4529279123b1ea448ac08d020920d63c58bd9028e2f2c3b98617106a26b43dc87ef028a29f42ec83950f5e1a0c23286d10fad22ae3f788658df21bfc32648638bb2041a3c5c78b164e1d5c3c58b27106a2f2c77e8bd5028a29f41ca849905822f2a3c5c76317a61d2c4318bc9178a1e2c2af8835135a186408b8ee502562f5405885b30ae623b44ab888d10ca2f2c4548bc7058a1dbc20b88ab14fa032c456c359064922ae30c85d9072a034c93c810b00621ea2454c619086a037c09d44678bb2119a452c0dd24f5218e4318b27114a2f2c3abc1470ead224e45c8892914f175435f87ae914b218c5938efd17aa051453e8395106a225e1608498912b241c442c95b12b1220e307876f08161f92431c11f0c3220d43df875d1dca2f54431842f179621960a48a7d0c32034c4d6812b24f61ea2431c11f0c32493c1ec80d901be0b7a42cc0c302552156307876f08461f92426c2150c9920d64d683fb17963bf45ea8149028e29f459385d901a6186408b927b24821ea4083838f002a15a405783bf104d1ea605f80148f1718143abcefd17a91cde25f84fe8ddf0b1418846c989ce1a4e4768957119918d622080df249d18c64768957105d18be3e287730c2e10c43f844b581a6041a236c6830fdd11ae3b986170d5a19343e186f90fdd119e06b810688cb1d743b0864c8853244442043f3921e24444a743f192b622c21f6c0d3249d0fae309929282cf007c0b343e98b9215f21e1c27f25310e0e34986910b5d0e063e2837f8efe1fc21a1c8bf0e82004c32642af8d264a7213cc27906760a162d78693001509e60cd839b0eea4a5a108c647015a0b82106c641030b00d40ce40bb929e028e4888834800b1b7410e400380123bd40a980031e6a001479181b7030a12d4142820d1092254c42a82af1e1609e41088f4901463c6414088831db9028e1088f4904f20abc7858185096a0a14106884912a6000c79a80091dea001479181b7014602ec967427980063cd40048ef5000a3c8c0db82af03ea09e493e8185096a2f6a157c185096a0a14106884f126624fc424895310c6001479180031e6a002477a815304223d2419e932506864cc4157821f1dba3c640358427041e3d5431786350d1e068400782e30e823d642328f56868708447a48185096a0a14106884912a6218c0048ef502a609ec144828708523c62157c03b04b607f40cc4285800a3c8c0048ef5045a4c8c79e421180063cd40028f2308d2061425a80091dea06dc0a98285046e084478c92c91ea6196c11782a504160592108c285046e000c79a80051e4611a40c284b500123bd40db822104210a160018f35000a3c8c2348185096a002477a81b704f23c64110823b042109e60c2821684234c9c106420ba562212a0c2c0031e6a002477a80051e460e940c28f4908d2084478c83c31e7a0be4116931b0415096e34488948423000c79a80051e4606147a4846900123bd40db822104760fe479e9327041508360018f3500123bd40028f23036e0a12105c0031e6a002477a80051e4606dc17c820c830b0e941e583bf00063cd40048ef51e7a0be40028f231e32088423a81b72636083205ec26b250900160028003017a12d40c283831e7a122479a81291eb248e408184811585)))) (q (q (ReplayFast.packedGroup 6 0x4e96936872a92b32a743058145168a316c1cc8619022e037c09c939f248218d43bb807f0102324c1fe8c79188e322c3db86f30fce25644ad88eb11564e762ea934b8d7e1e9a455c5bf0e961d8c646855f0c0a22aa95ec07f023e111409ec6190279222e1d1888aa3c34c6c3ca488b991e222c2ca8599257a176c54e8757190e0124648869f06f6478464987f91e6e05145a288a500d147864e787b90fde1c149d48c8b0fa6151c38b871923c14af66488c8f0b9232342ca8757153a0dec95e8145168a22949d252bd8c0a157c3ab8a9d06f616fc0a28b4518b64e8c95e488b953a323c445934aa57b02dc3a992bca71f02dc62d488b99224e9c646857b02de316c2b1875706f64e3c2df860b139e05145a28117114a4e8c2ad9399273a0fe48378c792756256c4458959275a324c3dc935b06fe311c63581790826032c19353ad8f6e4d543f28c6b01be4d0a9d5c37b128a20b43cc8795038206ec0d5830b01ea45d486b80c705720e0c0ce457b8ac61d942bd446d8efa11b29d4c7650ebe21929d3c75706f64e3c2df855f0c0a05145a28c5b114a02dc3a9857311da255c4a393a30f2a4e962ad939ca7471dac3b68c93274331ac9cfc7b906fd4e763ab87f90c42324c3dc935b06fe311c0cc8c6b273705e486753958ea6316a9a5cc8f272a323454e8757190e0124648837b271e4d2c2d68145168a045c4528139268a01a40488f34a6971d5c54e8c9106f64e3c2b18c87009216fc0a28b45022e22940348f370c3a32449c78757190e1a7c30587f90c42324c3dc87ef26b60dfc30186ff188e067463585030eda05e49a5871d21a14e660959397818200529caca9d0eae321c0248c910d3e0dec2df855f0c0a316c05b87530ae623b44ab8947105e1e5c2c780f4a7271ba498c53918d0a1b1a9c7c617265e3ab29c6c5ad020d4e2e30a84bf0b5d4e2644e883aa70f129427c538589da16ba9c1c69709ed4e060bc90e2a6ff322c2a386f30c4622543f3537d8d2613829bdcbcb0f2d4de62ad8063020a4dde2d584fea6eb0d943b687949193232425e48d191a212129b9c0b1020d4dc645b8484a6df0fc4242536d8f7a1eec326536b8c021f62467c94b119d4da635f855b05721cd439986eb0dd21c0c9b3c64d08ca4d963b887a6a6c31bac9b053638dda0a429b0c6e90c994d7e069806302094d762a18ca4a6b71ee42289322a6b31e644a2935792b6183c4ac87e4a6ab1edc30784170ede1f929a9c777071e1eba2bfc57f19194d4630b87050fde1fcc2d4877f08a6020c94b4ee38c3212fc2a88ee2a69f0d949a6c76d0f310dfe30c844f06fd4d2e3dc93491916321c25c8c910eae1a7c9a586ed0a46236c4ad894511a61e5c3a587d30dc6145c644534b8eae1ee430c87ef0fe61dfc3be845118d6311c0cd81790736433a9a4c6190e0a02043f785a9252d4d1e99688caa68b152464445718abe15c29a1c61907fa106c09f807f188d4d063689318a67f12e4272533d8b9615fa99dc7af0d0e16ba406c7730f550036006890510194cce3df9332a66f0ae499b533980c64cde2ad80a0a667111c99143818c2e0e02998c103020a035c1cd532f8ff2324a91ac4bf24693c3e2d58104906749fc4194efb9eb63bec0d58f0ea65b256c46d532988424c4a780c0491e014c9e3b98835264b1e9c785846aa647185c991457f8ac615fa991c7070fe54c862cd85ad0f554c7e301927d0a154c763ba86ad0f4d15ee256857aa62f185c3b987f087db112430b83ec8aff1d8c2bf524f8c32493a98ac7170f4d21de45c8876a62705e419352e78a9e497a966c96110e724e443952bd8ae64ad65e5879489230adc248434b8ebe19321a4c3490b5a0d2a7acc77f12792c9e0618a7d81ae1734083493d8c2e24f231ac6190c690e062218380935b018c9344757935a2c9c3ab8a7d028a4b9a3abc75726252f2e35589468eaf26b4593814717961d5c5f5c38717b30fec44b4bd580ae00524d6c619135a4af45ea4bd786da2f4e3a98794935b18643ab80df022e04ec4548bcb027226b40a48a7d114a1ea40468015020615a419580ae97a304445e64bcf8ac64ad25e6c32517930ee4446889d92ae22725e3c95b11152f16162919e978718642e986268f171c2c98c4757979a0fec3ab86170f721f5c3c58bd50c52189c2cc87190fdd21563ca8841a59a222a3c5cbcd0eae1ee498a8b27028a29f41fd87d50e961f5c1609317092a2f245e78bc507fa10ec303884117851d5e9738bd9179a1e2c593814514fa0b045e38423019a1d5c5eb85bd179a0fec5e8876d09320d4c5e28f590e961e544a2894712b6255c445895911da492c42a8bc90bc2046c5f5812a8f171d5c5eb85bd179a26b430c8bd3114a005406c839f0f152f4e5e683fb022e18643078bd10eae2f5c5e3876d01a62164920927b17a62f141fe8bc906b61d4c3db87950fca4c6e442894491e7256c4798590a6331de43be864ca62f185c21892cf0e3649725e8d2e7179a1d5c5eb87f90c3a2f641fd87b90faa1d2c98a8b27028a29f416092cf092a2f245e2843b17860ff4420c111178e033430b860b0eae2f5c925888b1122256c48888eb10822fac099812b00da01c42ff8bd10aae1c1429d53158c2e3d4c21e85ad0fe122de45c88b6979b2f2c5e68b270286051c53e931397aa4c2e2e986258c26157431252fd92c2) (q (ReplayFast.packedGroup 6 0x2f2c2b740038c52000a790c5d10c55000e54e89cf191e3c84648932926923cd45a28117114a4cbc64691dd00054cbe2df860518b61d4c2b988f10d56205c48480f50c464e849975349a6522a7464789cf016205140018b44841748c410582aca6533c8464789cf265232349a48f35168a045c452939902523f8c08b88a5073a005406f80af065604ea9bcc11b07f204aa994cc8f0c0a01147908c91153a16fc2729329168a4d2462d87530ae61aac4a389090c461fe49d18c930f2e0afc9cf86970e6a0e749afd2c103f94d4e31192670ae54d260758a9ca653323c79ac14515393c866478a9d139e3c840a28b45022e22949948a9d18b605145a285bf139e18149a4936909ca2a7479a88e100120e3417a8c6b0ae618c449b4003822e22949b4801500064d4606c80aea6934e3c54e4f21953a323c4e78145168a045c4528f212653323499e91dd82524e62790ca9d028a2d14452804509ca15ac36082bf01421cd4399807f0dd6322498281751e4247740fc838d0d1e0682991c6e30fb50ebe1d788fa801b003431b52e18efe1fc294bc66511d94a360c38350a517063497052878e0a49263dc87eea48f4ea43f752438a0a148a91ac18706913c8625284a7190e1b1427d4ef78cca12ca4b5c4bf09ed259e070895b806e16ba06dc0db0029255e2898523265a234a4aac6ad2519254e3689286929717349214949a6924d42409c5c31025250e2eb937892771dbc994493986aa491a49bc5b9249124ce2a792349253185494b41678cbe059a48dc377251524460d78ef6917306d4790417d82aa05f2167c159059d0b460ac82d0830305540c0417f82aa05fa107c157041d084e0ab82128953126c25445758abe15d20b2c15302c9149630685248ae7157c2b9456f8abe15ba311c60b0c451f9630787e48267184409947e78c1e1f9a3f1c60f0fc51fae30787ea8a57183429545298c1a14a2291c60d0a45149e306852682d3054c0b4416382a6058a444c8b9111123f648888fc91eb244447a48c79286231a40dc943103523fe4aa88fe9177255445d484b92aa212a46cc93911b121be49c886e90c324e443048f7929623da48bc94b12911cee4ab873a91f3255c47c48d592ae2352443c957110d21b64ab886c91f7256c47d489b92b6226a457c8af12d524164578936920722bc49448c1915e2302474c90511d1211e482884690472414411481d920a2072480c93312cd22664998898897b254c25e480392a6200a410c95310411cee49d873a8c6f246c31b48ff922e18da2f7c9010bdd23f648185ee91f723f42f748f991fe17ba2c8c8fb0b2123de47b859091eb23e42c848c391ea164225ec8c30979231e46384bc918b231425e52ed8cfa060e0aa8182a4f31d04976525d822e495e069813a8fd3183c3f452458eda4912236c61708d949062ec93529e6f175c9af4f2d8f724c8a233c38f08cd0fa62b183e88c4f185c313442782ae109a452c61911493c2e30c92789deb185c92e44b3893e12ca3a4c5670e9102be2b480ae8c53184c31445818ac616022bec5630af9142e251850a895f127c25748ed893e12c229cc6150a7118ae309862a89971284265453b8c2a14ea29bc6150a6d14f630a853c8a7f185429f47f78c2e1fda3f7c6170fdd1fce30b87f28013002477a48e180063cb246dc0d724ad04fe30c813e8273186409c413b8c3204ea3f8c6170fe11fd630b87f491571ee498b488b886e3d623d8c7791e1515fe00a87a901a20412272d2d9153a1d5c647888b11c205145a28f370c421ec4643804909ca31ac1b1857e89cb1ec464386190b7e182c9cf80df1926490493c844b00da02046238c8b0de612e462d852911b6256c46588eb09ca22ac34b81b28aff1d5c3d88c87009218644528c6b0afe166c93c807f188e06640bc90cf012a3c122bfc0cb0b7e273c62d857f01ea20bc4ab88ed11564e963d581b3263a1dc49464f37953a323c0a28b450eae4e9430c88a5153a1d5c9d688a7190e012479b53ad8c3222943ab85ad0eee1dd493c8c6b033e01fc86b8179188d4e961b78c5a9e6f01a479b41418c3205023d8c9cf0baa1afc2ad87af0f62167c2d285a90eea1dc427b84ff0cde016c326926b0dd24e929d5c6192481238644588e1191d4e8606480cb27422d129bfc4c10b5d4da630c88a5011a005406c9278a68712fc2a884fe92b3003c06248e186a62a742df860b0eae2564643804926864da462d83990afe4eac64981450c422d1430c811701be04e4920863500da01fc04083fd18f2311c64587b711c14da654e8959190e182c1cc8145168a186408b80df273e04e49208635192601b403f808107fa31e43db8c4719161bcc2a384b90fce4bf42945343953a1d5c4ac8c8700920d4c2df860b0b2a166c2e587a3191a24c463c936918b60e6405b93ab19261edc0a28621168a045c09c934300da01fc0408c471916238637984b90a52236c470895b127220b44b080f50b1e1faa9b4c7a3126231e42e58c8d0c0a166c2ca8a9d12b2321c2df860b07324eac0a28c93168a1edc08b8139268601fc040937f188d25663058a9d139e17544ac8c5b07321ddc9d58c93273a22ac0a2862111da2d144ab8619022e037c09c92410c6a4da446e895d00da02041fe8c79188e322c3db86f30a52162c3f553ab8f720dfc9d3c145168915fe05880b70afd) (ReplayFast.packedGroup 6 0x16ba001c003261602925e5c56f276214624e7c60924ca4ec42b749cb8ade2f2c3c8494d91ea253a289c76f11ee257a052c0a50006144c2e68c8f139e030c99e8edd19221fe464987b927521fbc2d6877f1295144e00180a5191a030c9f480a5000617340618edd0e9615f4252937918f23d5c6438c8f139e32344e58c910b7a316c1a9838b0a2631ac4a2894d0eda0b145e3888524fe4d5464987b927521fbc3f985ad07fa04149a28325008a4ee27abcc8d00061b0c05280c312853b2e4218950991b000c0528b45014a000c2e680c3267a322e0319330968b030c2e6932e939b1bac47649cb8ec64ffa33ac35b0f29144e001835307164f843ca430f897e14da092c5e90a2d017602e80d527bd033e38287ee814b033c05893f51eae321c6478c8d0c0a16cc00189cd1396273c62d86750ae623ac355932d128e144c09281a3168a32443fc8c930f720c3c3f787f30ed21dfc1fe8c6b06b61e5c34b8c890fae1cb41ef83f92596029463c4c898dd64e4a5a2c5d9072e4fdc2d6810b00ba1ea2092c513191a181405885b30cea15cc355894711d64cb462d8c870eae049464887f90d3e0dc464987970f720c3c3b487ee824b000c0b68c8d0c0a02c42d986750ae6144c4758c5b017e321c2af860b024a1ecc3dd87bf18f20b8464484af094e3b2c00189cf27ce155c5a28c8b02223ff628288fa9d9748948dd908d0f9a0bb48fc4513a68a321a092cc8d0c0a02c42d986750ae623bc46c88eb190e157c3058c89095e129c4e780030a2620d464993e7168a0494623d3c30fad049609283f918f21edc08888fb0a06141464586150aae3b2c30145138bb224c49d2931d071e05ac28946758006316c64689cf0e961d4c4988c910bb24e9498e838f02d6144c9b686eb2571144e93e87d30dd619343b88748861f000c4e786ed0e0a1c1c6458c47097214a403893e71689033e9fa8f57019e323a103c5990b5a0412067cc87191a18142d9800326f231e46448549094e033c9f58c910ff2324c3dc93950ade23ac4778bc7265a49fc9fd87ef0fe616642d6877f07fa041462d8c6b008a4ee492540cf991a321c64484a70a924de430285b30eae081c2b788ef24fe033c64887f90d3e324c27087b90972252464540cf991a321c64484a70c0a16cc103856f11de2364475889b178e1d5c2a4937918f2000c4e7846718b631ac1ab82c5019e1d743b0883505ba05bc2598c932342415420b876f0f420c8c0d591bc819f4de463c8c5b0006119c63582c50bb232346438c89094e273c98e93f3019e324c37186eb0f6e105c289816f096617ac8488ffd060a0ee2103cc8d27e2321c644854918b61d2c00185d9263a49f46468c871912129c4e780cf0dd605bc259864d0ee21e9c391932906164232067c7d30f764db44aa816d095e19d2052c2c506b623ac47886ab178e226c444894724960c441878797014a033c05c8657246221244018115040e0ed29ffc5d9072e4e929fec66f09654fee376870519164fe625c9242a7ef176436083970f5d4fd67ab8c87191e32349fa80b119124e8630285b30a92129c9d04085810a00529facf57190e323c64686050b6632242a484a70c462424355856f27e232347ab8c871912129c64786050b66152431189090d5615bc3a58907110a000c2ec846718d64de463c935519264fce3dc87730fde4c5698a87d2a7e34e5464853ef8d3e4d3a9f6c7730f5d4fae1cb93e980c2040a9f3c8a50f514f963dc93e38ee61fba9f0c76d18d54f7e2ec839702114f76361855b057e13ec0fe93db8ce64c127abcc8f0006018c7ab53d981a63c2a7abc55b1ead4f562d6810a9eaf000c7ab86c3191a4f5464480b10bae18142d984ff09f612dc25f84a5260a322c2b886eb0a8a1414475932d0a461bb439553d59286000a486d2fb12193d5e3ab93d518b605b42ad80b11912000c2eb8c8d0c0a16cc4e793d919220dc43a9857311d61aac99689471eae1a5c35c86af0f2e4c149b687690b161dac27c8c93097e1fbc64586ed245715149214f579912000c2eb84ff09f612fc9388c8b0a8a3d5c84c81c124554f6635f84ff09f616a4938939ca7ab000c2ad93d4a7af01c409953d58bae04142d584ff0d7e4cc2385c70f0e1611929e9c10527a303542bf53cfa7521caa364c4a70c121b242b853cda56a15ca9e5c0cb06b203d2043c0871e154f263558572a78f11249e2c7c50fe1316601c8c58a7871b8c28c53c189fa4efe2d487aea77b17a43f146938d2615ba9ddc80310914e1e9c3856ea773163427153b78f6e1dac3fc87e48a6749b4299850aa69b0d9c9a653a7897e14e29d1d31d153b4db43ea44e58972149206dc0e101b5000e27280030a8218a2272c0030a82139454e8c8f057e32242a48545190e322c03293a30141499e933856ea74702049d34003800615749d153b5a5fa148a9d9c4a70ae2144c9d8c8d911dd4ebe5e3924aa6a718143a99352a75b05dc0fc53a1a74215c29d1ca9d191e05145a28003139e4d229d0c6ab1212188a9a4c8a526914df630484a726fa15c29c7c8fd12c54d260488f0b11c3036400a40098272047c22a4003953a000c0048f2111c23242997c57d1dba477633788ec91c30dcc62d4009991e2a7400189cf23ba05145a28c5b26d223841738008a653321c2b58c89095e3fee2538ffaa3bb2a7407880029e6b))) (q (ReplayFast.packedGroup 6 0x366c1628d72a80714149968526a7931b0c9d7c55b09f54a7e884910b0f12440a89ac221045e08b489a517f844e08a48bf523b814e038a6b8c2bd0929355620f841308422e52067c2bd019d2c7e1fd90550f7224f43eb873d1ead033e0678b1d87f6125258ccac1028a2d9a3a1d45515d51ad6a0a8bba819f0e441fd941b07260e141a9848b019e10ec21c874325b21ad4377c5bd289d1ad635a874b07fa2c6458e8b1f0dde3554a2a8d9a9aab032c0588b810c1e50c42c194591b15160e2af858311d623c435588f3102e251c07a84d70f2d2e066d0814517291bbe58f80cb01622c645c08d551ae21bbc6a7924b111a1aaca268dee9ae3032c0588b7324962234355944d17611bbe3db860f0abe032c05881110dde35c44758839110a23cc09987eb096e01b43768521125235026b8c0b1289a34e2377c1110f6e183c92582c5111a22445e3888f0e76221c44e842911ea25144af86ef06260ef4099849d0f2e1fac21381530cae19ec94f4d559a8e509444688870dde32ca5c0c0cb028a2e04a178bbb0ff2515a5c0c605284e15cc3fc88eb275e2dda58fc0b116322e0458f80cd14ea29eca188a7697032bb4575943115e12c7e0588b1f159a492c44688870dde2a9a35ac7db0faa1baca1f92c9018a004c053936d0d6a062c38181f9011a0a4a58fd4290ff22b4458f924b0c0a4f244464b1d81622c646aa8b81163a2b7455f8adb1ae22b825c0cb6517062e046b88b869aab342c6ab8d551ab235c63a99430963b03241fe80b1028a04446b98d7b1a1e1edc3a98d6d0abe1844304944d11d620e444288f311f604cc3f584b70a06141403686ed0a7e35c258cc76d2812501c3b5940c8e87033c21c843b09160e441fd838528360e4c22f92d907fa0d4c58e9403046e068c023945128b2176ca218b1928b607cc35886bb282648ec3ed87d50e4617e42f985fd0c02028403d80c50996004c0538742a477157c91d80b10e961d9ca2e85670c8e1eec47587d7178e23cc39183270d0200bc0c0812310b64bdc285890110f2180c1558e971d221884400545ba8865144058835328b6011407a80c5105e004c355809b0e661cd438186eb26da1f543a5941328bb15cca2686051bd9516ea21945107fa02c4a2d86eb018a05d400981f902ee062c193936d111a1f54355874b28265174a268dd2a8b3156ca2c545b8e5a0a24a2d54598d861cd4375930500ca13eaa01c7090aae1ccc0f98b858106028258ed2d9008e1dbca014047970a35e2006c04700192c6658e8acf164a2b7c5778b191612157c3079451058a12e419288930b214ae63f4931b0f31160e2af85830aea516407a882d102e23cc4a892b8a8b3134c26e9458a8bb157c44688910d56028c2c1857501ea134c47a545ba87e07e2a2cc8f3128a1e5aa2bc0cb028a492c5dd888f12be4d52a2ac145171d514e3f488950c45514606680cb14f1513e2db85c51635513630485728d6b1ef43dd85f30bf24e5435a936d0bb6512e34386850b5d51269d68326a88f05145bb5441a88214e2a22c6050ae51bbe1f286eea8875114a2185bd0b8a170458354458b6616e42da8b06a8872c742df8dfaa8830a3429b543fa5821f5c3ed87bb287b19c43b3543b91aa145a9d8c6090a2e4ec42b94b85970a051456f543596a205145545433828a2dd29cac663272950c63fc9426819f122c1c883fb070a506c1c980c5001e004c08c80a7019e1eec3de87b908ba04e4a1992c1286a50c2a1cc1570442059a9fdc227045a442a7aad3fb28723d548d8543985e20bd483f53fba1524fec90852cba59603d2a1bc76f26af4d5c3115431a8621932a1ad34926d2020435881f925061ccaa18c6390cc250c2a19c7db0ece18e43388663286306849b481f8819f0e4406283850726506c05383fb0fae1f5433487670c8e1cf4067542f959650b60a28b70a85705145b240cf8ad2046406786190c2e1172067c6030a16033c0408138a85350243ca8945110a509c58f935515b5509e30293cca84b2c6c6b994238196492a067c0cf08b95086040850aa8370e441fa811b018a02a4a0d842d2801507e2db941d8ea618249e6541b8722031405483f5023650663df83d8a82f129c2b85415828a2c7aa09cb1d1bf605145dc5411a3c21f92a07cadb028a2e026bbc76b0eda35daa06c145170d502e3ca83f387e6188aa04c76b0eda2b82a03c76b0eda35eaa02c11b12621efc49183d8a4e70f6493983d4a8072c945e081451c0150063df83dd04da1f5a9ffc5530c514fee17691cca7eb224c4b253f3882e492a9f8c60102554b5e96b887aa7c3019c1c580d724d14f7e3bb88a6a6af4d5c4834e0da73a4c7470653c38baa1afc27b53b98d120682848c7b907ee10c4848891ca5270e2494953b38b6a4eca9cac6610fb54e4e3db841b0fc94d163808536a68332a43fc8ca6a65341541fd87b90fae19a430b811b08623bd449e86d10b3e4b8c98c52cb808a13ea95cc4d10f2d48963828536a37b1d2c48e48ff8d063c8a462cf230fdd1af647f802d11891ad635a86bd0c9946ee0c481f4a1231f5c334893d26821fca82ac7b907f61f527abc6690ecd324e3348c918da2193231bc637101e12a2362c6c50f5d323e10a83da991b323455285bf196532362dc85b3154d321e460885298f31b040d94c6b9c1e27343e94c5b8eda0d6c3cb40a58996) (q (ReplayFast.packedGroup 6 0x1b8c334930501722b142a48bca85a31edc9ab402f870a011c96c802f1a1e033ca378b7307264de468c83fb1a9a0e443778d4706a60af4168874b0d6a0c4c3048d388d6b10540658d4d0eda281c4a3888d0f2e0c9c34b8177025650fc0fc868180b249aa189c393019e011c96c802f0722353437783fb05a21d2c6a386ab0ade129469c84a7017234ba168d3f10fa901be1f786a4805f0e4c0678047005e51bca19402f808e00bca3c942c805f011c0678385062600bc3a58047019e01bc3fc814528de41545bb406f8eda00bc3a586050b7e011c067905512ee05141fd946f00de0b4409589970f6e17fc9ab880324d61504267c4c700fa14e2168d37928de2d9a017c3fb005d02ce117902880df4de4a378b77082e2d9a017cd710d6a032c3b6806f016618142af85bf0c16011c1a983fd126e2ae43fc9245128a251c4a78bc7110a23cc355890f064e0c949aa87e90fca12742b786230d0200bc28d87b5099e232440582d09573011c0678977a8de511a49bc48b090e01bc02380cf072610f43dc92cf087605140758b67132e2d5409587d7287e4b249358b3f00b208047898f15045a3ba2401cb6d0a8a2dba35ac047019e0e14189d46f285501be2df86050ae623c440b88eb178e0d4c0a28743008e033c1c9838507f651bca318b7716ca03d458f876d008a50fc1fe848b26f60c9c34b93ac808f5094a38848b090e0ff418986b5008e1d4c1c892d90dde033c1c28353126e01bca04851912ee1e54401894515e220e45e388850fd21f9437685ed0f6651bc3eb845d14d64b240668133064e01b40bb829292ef1fe4310812b0c021f543eb8b130dc619a45e5930501722c2a401d4090ea61e544a28bc7110a50549aa946f14f51466a048ae115a61fe405ac7b7282101be1a98385019e4b64189804707221bbc35a8487126e10f421d806f016913463238766816b10ec1c88385155e2b4c35a848720aa1ee43eb866925922b6454c930507ca080489780b9094e2b5a037c6050ea6157c30583530eda1344066806f0ae6509c9bd88eb11de18845e388f311b250543dc87d7016a1b8c28c8ae689a329ac1628a6b09a204ac08c82db14c60f948d844d194d625b431087b902561f5c08c8c8905b61fbc5318719097b0f948d6406f8eda18143a98353034601bc25e856f11de1aac46c89470f2a18843dc8c4715cd12f625280b928aa2b9205cc065279102d625284d10d2e2b9403293ae80df033405a80b90eda18143a9855f0c165054a39888d11222f1c35588f5128a15bc24e802d18b61954268867b0d4a247c25e807100de25dc401493787fa051455c843d0876051405b893716f22d5c58a8ff307ca2d0258ac7530c0a15cc475889b0c421ee409587d7021e1b8c5bf8b4127620f9410085e9077524de3a98605016e15cc355894711e2205c4758bc70c161db4065893718b6160c92580450d2e2e2c2ad84fb20aa2bae337930495731d4c05b87430c0a15cc4758bc71572032c925946f17012ae6a378b868e871daca1846b587224b640238313019e0e4c1c28e23090e0ff437786b5086210f421d90550f7204ac3eb810f0cd21d9c39e87ef281e1d0c1628ab914ea2d7c065924b111a22745a683e504020ed255cc14528e62ae4038870516291ad6575946f0d692bae6bb87f9090e0d4c9bc946f025618043ea874b0f2a503c4a28b93178e29d4a0a8aea9c47011c18980cf07260e441c2937928de2c7ca0786b50ff22e4c53a8aeb019a2bba5c9c7f9028a032c5c78aefa6aa4fd49f940478726011c1c880cf25b251bca094adf823a036409d4047819e4de418992d9019e0e4c1c88385008e0e1406783fb0256046416d860107260e4456f8aef058a0aec55483e522be1f5ca1f92c907534144110910e808f0ea4a378046875351bc1fd812b288602dc1d48fcf028a0b145c943a9828a2e4c1f28b5086274b64067839307220e141898d79164237ec05b93791b3e0b141fd812b02320b6c65c83e51f9d0c4e96c8385062629641c88b1b019e4de46cd940d07f604ac08c82db002a32cc02c83e51f9e03ac7954313819e4de43a99477016e51e41c292d907221bbc1fd9449019e0e4c095860102320b6c3eb92c9062631cc1f2943f1f3e3ec411082bb1f810c4e05b82c51f5a0d4c3b680b70ea6032c1628e230b063f3c0d183a924963fac4468891178e3ef444386ab01462514189944d0aea4f2c62d8657002e50e4643cc87095151261c892d90dde0e4c1c283531722355c30880c90eda0aec2c18d8b1b260194304944d26f623ac34b8bc7092a50fc1fe9448a8f3033ca375351823a4d42a3bc39125b2033c1c9838528e20aeca358aed07f604ac30081190fae0b6c553943f259251d61f29051221e08848af5473882a0334a0a8111112210a40995471819e4de2a37c3fb28db045c095546b95ba0b1457654698d4a013ca33c81d124d51962828526a8c7032c0648b64a8c30374470545f80fe04f25e4c2c5082a2f24a0a4feb83c2122c7d08feb05da3f42a2ec43900fe04fa4a6c94d0f31516e21e87f0a8b31eec16e54578e0e1cb29bdc5b726f615caa0ac0cd282951562538ae6a8a30464a27c50b0c05510e08c82daa85f1ee43f787190fad50a608c812aa84b0aec58e541b82360fd40954bcb8c12129c5e553bb828a2afa014c0292775505620a924aa81b) (ReplayFast.packedGroup 6 0x240c42f54b18d1e4bd2191c5d90f5d0c86191858f064152be13e821aa463005c9184041808200ec29c46f58dae1bd296bc6cf047e0a9c96b820ea95b00ac33e8243054e4b940c054ab809e230440f54a9a9523f34182904ea9530bbc1768f9ca94f10e4a2f54a58de61f9aa51c4b90a8e1492a50c145028e2be2a4fca490029527617f82e920714166a4e82ff05d24162a4ed06905e64692800d00121360bfc8f240f7806603dc034549b8b961d8c70754998e02131429b549789e63bda5e5c5b51795525633086690f4d524e2dd85470c45524606f8435027d523e4b0896325f6243c29185850c45523606185cd0afa3b7433788ed00c64f4aa45c66509e623b2a43d487164252261ac8d78a90f0d6c1b98adca90b1dac7d8547f8f720feca3f87d684df09bc10d547f87f61ee4a3f87f2a227030c2be4f038cd619bc3ed40478a92011a773cf03037606c40e38ee69e07444c0e081ab1e05444e8898eeaa90740bc8999077044245f2817d483044608b48175483a08a089c881548181520b8aa3fc71b092951f61608494a2ab455411390a2a8f706ac0d8903ca8f31ee43eb5177a1fa40fc1139176a8ef51dca3c9087046241c2a3cc22d045e47d2a3bd03f230e08cc8bb5471835606c481f5463824615f2a2ac02f073d511e09b839ea85b31941628c82a1a7404496090d2a82723c44448314a1ef080487b50a5a06a4294112904aa81f0bd48045189a28e4624110822521164b0491043f387e61e628b1cccd04023462889c1b5201943de14d902083c7078c0b650239a9a367c1628d7896ff0444a0a841516fd3d4e7a9902322c6088482c5023844a08a481c4f53a22643dc1179022955f2abc1b3835b15592abe5578373197d3cae7958f5320b60c0c7cd4f5386020bfc7ec4f2ba3523f34185904e96ff223444e83b496df1a143c14137805e0e4409b91bd14ce25ec7664137a37a4eb45bf802f072604dc5b78b75132e1fe45bb87b9281e3c8e37587650fa52dbe09b93ad16fe0e4c7a98a090ff2282c15e843d1639178e3f987f50efa3c8a09bd1bd005e0e1409b849f0bc63b345b245e3a37a0e4ca238b75275a2dfc2df8137005e50b44858917269a1a5c48488d5094a2db430385e316d6504c032934316de200c93245e3a75a2dfca2391bd16da181c1c98b750b7e04dc0658353070a50b44858917269a1a5c418890911aa241c4428bc72776129430584cd0a923cac05880f509ae23cc2f185149e5720ac15d8385072646f49dd802f093e0d4ca0d8b6726aa2ddc795832702ee07e4476866b2867026c39a4f2b87fa104c7958b54a85b46f49d68b7f005e2db4a1686072866504aa16cb6d0c0e188c2a48803285a2daaa24c6c32685511e09b849f1ea700bc766c8a511ae121c56c4137805e3b34707874b0afa02c49d68b7f0b7e46f41c98391070a0d4c15d8f5307f6512409b8b652476491402c8039129e0284487854116da50c63038622826f031c3a585bf28621e544a2894f110a243c05180f5008a12541fe843d026e02842a086230bc2181c3f28d3ca8631dac3b68d1313ee10f446b4f5387f60e1401791bd2862032c7668e0f0e9615f405893ad16fe16fc1c9835328921db4922894f121e028c07a80451ea6511c05c8b6a9ea722947858f5301222b6425084f913f951265048b752823229456c4ecda37a00bc1c9859b1d9a2824a088b749d9b0e1401791bd0b3650c43b6802f0b364eb45bf85bf237a182c1a994131ea6511c4858917248a1d2c2c080b11d99511e5b6943b8c0e50ce2a486229d9b1db4065891710624d3407a84dd09ae3b3447b4f53a75622947a9927b1e1651741fe848701022b6450589e313f227fc50087b70a922e4aa18c9f728222d92a09c5c90b362dac4fe9411a756045c4528487273114be39a852f0e594eee5ba876d16c94ec638285570e6546f69d68b7f282605141c88ac7005e4eec9d68b7f276216f41c883530c0e50444bd8ad10ff20fec56c8059237a188c2a08545159201f415d80a0a37b1db4483890b110a245c9aa8795237a2b02a16c6c300ca4d0aa09d3ad16fe0514a09542ba7522c543985413872200bc4bd87b920aa0fec58f5411a75a05145bf540fa7e2121ca06c7d7162a1f529ddd3ad16fe0e441c293baa7e31ee49e4c93d0fe61be498c53b5a87624229d8d3ad16fe0e4c1c88145159d4eb601792cf8b8e1892923c2dd0e8e1d143f84ae78ab62b9a7f5c18b0d293ec63ca931b0fc53cae38387f50fe616643be857d1dba19bc7914e238daa142a6bbc5c909fd35c610d86dd0dae1cc25c9c6f3097214149da87ea96ff0fec15d8495005e0fec15d8a0716fe333456c805900f606240508b930eca05d40fc86b10e46311e9b687d697271f6c960872303f12dfe017838507f6281c11b8b7f1a322b6408d800f123a2e0645f940096ff0e9411b802f070a0fec5038ad9114a11745afc7b920aa2c7e3eb8b158f7232249234ae78d8613fa56cd26b273125de56f8977027d2ae698c87f4939f01ec00a497781ba005249bc0590029235e4528adf00291e2e3f8878b0fe52326040880ba6d202823dac06501411ad64818852862710bc24a40cf80fe4962023c4a7097218144e7926511ae2354467890909c21e24311402f87224b641c98047005e2b3c3778acb159a033c1fd812b0c022b1c3ea87d70e96))))) (q (q (q (ReplayFast.packedGroup 6 0x263c4bf85370b7a1dac3fc87b70dda3ec27e6c3fb0faa0ea4160849525b21924322863f0686406430b84310876544c7bb8fed14293dde008812d0116004ca77814512ea26144c3897f12f2151403882011eed3d6e1fd82c1092a225c96c95290c92192c31f87bf0f721f2c7ad8fcd028a26344be898f12fe03343fc8aef12f53d6e1fd95290c7e0e141958175076205144c6897b131e1fe47aa43a987f60b0424a889725b254a4324864b0aca004c25086450c7e0044096855b213e24c482a87d50fb617cc39187191eb653bc04880e305c611743c182930b5e067c0e785db237a0ea47aa8145131a1fe44c7509f8ab60fec44b95290c8a18fc85e909f0d8e1c8c1c287d70f72406285ec55707f60b0424a86490c8a1c643eb87b90e2a10cc80c509f87f60b0424a889709464b64a9485650e5a1f2c7ad90190c2e1fbc3018599073e0fec44b849f28c600ba80cc3fb112e0b0496c95290c92192c31f839f237a00bc1d48175028a26344be8975131e1fe40668aef1d22547c4bf4f5b87f654a431f838508560ccc1958175076242f4488814512dd3c967ad90f30352427a786c55b2a2924467738f25122240640dc8f0caa57127c25085d709f9549e2b284a12a4d54a624f949b0aca004c2508011025a0fec160849907120e5407180c5025617d430087d52a4f1e8c3ce85ae905f0adc22e43b38c020fec09543ad978e23ec1938325075a0ecc0d490268a371414307882d105e221447988d50fd6146c28b54ff8e46026c77394829f9b0fec7e65125a2de449411790f8a2df0884114916e9f9b3f341d494feaa471594250838701f21e0c2d754ff802605cca9182e1093e526c88983b1944a296c50389bf06e2004c00889dd29de0f940ae902720be41441d88201073e53fc83855238f7e1f5c4ee951f05823994a02d4f709290ea615e8a07002612641c28a1505be549ca028a252a46281c51282c522be004c008817513ba53bc1d454058f7e046ca0283dd085a086aa93c49f0afa16547f654758f7e1f5a7f6ca0700260044a8f8a25058a05d44ee94ef28e93f365038a591f9a296c3b3875302ea27747f6815d137e00bc7e94feda0fa393c1f2951f14493f367e68fe1872a225a7e9c2bd09313f3652c8a070026262c06280b714963f347e984a72a4a29027e9c49f00263fb417682f91fa63f841c482deaa4b156c9e14fcd940e29644c580b7002603147e681751c3e547a7e6ca0714b2262c05b8013018a28941709525142a0b141ac8f9b1f9a0e4c0b955258712225aa91c3e513b9548630b8565094254363bf950caa3f128c2b2951d82361efc301551ba2f23e1c11e912e948f15049e18a3f948e15142a48a3e948f291c2a38a3ca227173488955198f72185ca8bc4a30aca045c3015515893e128403185d709f1544e2ab9224aa2354443ff87fd14bd544651c87f91475489625184a1244942f6008855b00d13c967738f25208a06a485e53c3893e12849e1550f8bb2159425087772a1b035c2d7550b828a2632a84c1230c05541e0a2899c9f9b262c503801314b2031405b8fccaa0b1f5ca81c3d92a0353dc1ee54ff886627c2a7ec143134d53ee1fd8498a9f328b42538a3092d716cc311454f8a9e25aaa76c6ed0d2e1cb2746c187087e0d421dbc76312610ed61db85ed0769174e2e986269cdb18543098619169e32b40388c509ccb39947468e6d045a38b2746c22329d939967468e35044e3992a7bc26d085a4b2274bc66b26093a467298ebb045a3a5a723ce911c8d53d638186fd0c9953cea6f899ca9e304c45d04ed599e233d43fc8cf29d8b095c7624dbf8de636fa70dc0710de6386a749c145150d22e671a8e93045239920aac15511713ace2d3859502093a46748822d1d6539860a18a8e94c305245304e119cc23a5c0d281af0362394c70881eb1da953be10e8649002953b61108e40a9d753ac23d847d1d2d53ae74684831d7553a60a48a62a9cf050c5a754e5a9c6298c0a48b4ea9c7050c0a38aa6a9b31a240cd4e89937e2f52023c5c1008d07ae33381eb02e1382e0ef94d89c1320744284e039c16380c71a81bd1c11380e0e181b71c05382e7448e3d0372382aa70c5a70b2a041aa6fc145130153763228195002952f6344819e9d433a8423d94bc9d433a3423f8ea0a9b72e6c2538b969cbb397c5d04e5b883a354a714ce291d1238d40d38e5a9c53536c71481b71cb9536e0d681a51c79536634486cd806a067a107c6cd041d535e347819aa9ab00ec0cc54d3884a3622702ce051cb638240d48e349c0b38140d281af1c05381670281b91c511b9e36586e6a9a310442118cd4a99b147c9294e7f8d12533270ac03503313016344819c94ff29fc59d841f180929fe2128421165909565948be3028a29fa129c2531c2a097c73f425384aa094c70d43af875a0eba3aac65d0e721d52a67c411081610145bc54cd833a004432654cb883a307aa64c4051675530621184171711397e20a8d889caf1a3c0ce424190f60a9a11dc6150c2e186411b84591cbe08ec12382411cad397e11b86150c3239c411e82391c32530472f54c7804e060aa62c4df0d49530e33c86a49caf395c70a94c18076022aa5dc02b04ba52eaa5fc54526ad52f623b8e88a97719fc0c052d780d64b5aa5ccc251846151461054b79836305c2a28c14a96b0604a59c6a510bf) (q (ReplayFast.packedGroup 6 0x1648ff879309ba3d12559cb8b16ba2d1c59982010536442a1f4c0b50b7a181c0a283e928362acc2a486231216245c1fd888b17b20ecc1a983850faa1d2c3ca87930ed61a7c5494ab385822b1457283fb17b212541c28a9f08662a241f28ab314cb0a6c8c2451987fa3dda1f4c5bd15ae25f455f80e115b60b04a0d83fb17b20ecc24a83530faa1f5c1fe874b162a1462070c5bd0c0e1d4c93340b5a71602d4534896d07f60fa416080e087d30fec533888b14f6181c3c28a752b1229ac1f48541058255145318d7114ca2cd61f28491840244ea1f4c7b70ed616f4311935712160ff420d891714ca1244aaa40b5a71656d405a85630b920fa444582c10ab649d2070cbd902562b6424a85f501c2130c19b92a4816b16f43c2888b016a56dc1fd958917b22d345c78385287e0f94add8b34ab6f0dcc3c29543016e1dac1fd95891fe62d4c1f28b94816b0b043c28b7707f60eccac48bd90ed612543ea8b6706a60ff43a580b4ab6b1e144cc82c10ab656d45e7941b07f62f64a15849515b20e7c22e807b0f694e2e160855b2b6e0514adc85630b920fa4445927587f60ecc5ec849502561f5c19b8335086617d437492a5271649d426087150e6556e62ad82c10b7a1e14a0d888b2b7256f43b583fb07662f6409584950faa0d4c2ff83fd0e961e544a2894f110a243ca9787e928621edc3768545061e2ba2adecaf107f62f645558385287e0f9454995bb82ba41faadccac115a20fec8f0c3b317b210743b587b70faa0d4ca97874b23c156de2ad82c10b7a56d45e783e928361d2c24f814507f62f64a15849506a60ff428c55b58f0a56cea2a8bd8ab1310ac08d83f512621efc3eb83d90dd60b543b353a795d22b6403e93a695a7181c569958915ad56c654c8145168156be15b8494ab5b1c143dc87ef2b5732243eb449186a61242ad4d3e71e6d569ea9b93aaab4b020478555a3a7c2322aad0c1930d2919d63b68674ab3f1dacacd52678a92129c9338622ab3b20ac2c0559b8a924d5aaccc0630bae565e02f857e90ab0d6c42a559586b6507aaa4c5cd2a91564e2198490ab2310eca3f558f89865582ac6c3e52b1708041dd55898a92561e20e82d0ab0b4f44085553586da0de45624d598812100c6ac54cfa99e54d45ca41258bc20492ac1c44d1eb1272e2e08609094e1d4c4e55581818a04aaabfd047217a4412abec76d0ed63592abdc4a10aca16baa28c56928a13cd62db8f34aaf309d413887f6aaef37f46b995531b354f462cd93d0aabf37f44b58d9aa47b150c2a48df2a32f16642d6877f2479455e383955f2ab144262c985a1020942968529109045e08848ab5109a32e08a48845413a8265132abad18d1e9e06e4849557381a202baab8c5930b42041a9c6c599271955be06a80429917175c645556d8572155c5c2556ba5e605bc33887d2a453129c34f9228aad330945fb8c3d0ed64ad2ab3c59f0ace0b841a74f0f8b2e3c3a23bd56708ee11fc8c25567a2ea11ec8ea55658986010aab1c411080a2d9a7e6c0631f9a54aaa9ac4032a69558627f84f90cca4c12aafc7330e6219849c8555d818629643d4555b940e1ea2aacc7b90e0e1fbaaabc5d7020a041c033839aa38b454c8e283ab240955562db8bd2aaa725ac3db83e1058a4e1e4ae889d07711e6e2af860911f11a4e34984e0825f1dac996812f0c5501562db8753283a1e540588947020a1aac2d5938680a7014c00080548f271e4c2c3879aaaa32514aa7c88512d53cd679a879a90ab1db442a9414aa9b035c030838b02154a36226877f01ae0e2c946554b9332005202fc0d500be041295ac5c10c12129c3a992b4aa93030c76e524f888a493aaa3c6030946142c98f84d18c7613429d3c551274d55162a48a6f0a82151453980830e12497a465c6110a0a12e427088cb265a23cc097c12f0a49550e2e280b72839550606f844b275554fe15c818729a11ed62ad87b4aa7b0f8c242462b8c1e221447985e52a5d15562aa862b0b2e166c29c953b8bfe04e2a9cc609282d54de06e80a7002954d61ff8405170d54c6036808302662c5c2c685050a861492a68c6c300ca02e493781f8a95b06c4a5647438b7a1d0a5bfc2c516fd2f260888bc8a6a716f49a946c98b6a1b229bec5b526f9517e2e2945ea983102ca60534d884a53428bfc0d9027142f6110917e918f17149a6473b8ac21cea24ec49d118d25ae3fd95309267185c85e46dd8c0a25aa137c6dd04dd059e30b893282a7054c0b3553381a649ea2bdc5c90af554c63db84052a5f1dac3f2552d8a7a131c00a52a58ac64a9295ad2b50add54a62a384b90a45548e2b194638a66180a4abc50512ad517e3b683670f2d46f608f8138a1e71414a5150bd8aca12842ec87730b5d427e08b945ea037045ca53501992ea27740a289929fdb16fc2dc8a5893ff280c4ff8a07274227f27e6c6450c7e3c343634f258752264a2e3c5c71c1d3bee7928efb036a070480d4fb18c2a547a7bbc76b05a13d6e7958fe705ce3e9a1d4d5290752127c88983fb0c96191431f876720aa1f542f983b3112e03fca9143b18c021f5a1d4c3fb0582125444b95290c961594250863f075217cc3dc83b31eb61f6c80c8767066e0cd42bb85ae87530ea41fd889706a60b0424a84a325b254a4250863f0faa1d2c7e6888b070a10cc215832b02ea0ec40a28f77131a) (ReplayFast.packedGroup 6 0xfec24c839f034600b44bf8a64805b0d6c2de80cd0eda1844a0a9473058a22445e3889323623a748b3890f128a16441f282ad28621e64016887d0a92151433d849c957b1e1418b814516fa05ac1fd8af1058a46c41f28aaa80df0fa405a806f157a24c41fd87bf0fae046c3b6831701621e145669487283e2c6c06088bf2a052af606680b115da10540888abd07f6262c5af905528fe56b421d86ef16361d2c58b8abb289a01c4569c8eb107204ca55ecb2315de2b32532cb5f28a901be05a83e900de231e18b878514c901be1f483170f0a2df41f483fb016a0c5c3c295b3062e05ac16085c5019a1db4058878500de254c2118aef07522f64a3e8ad9073e117402c807b031255b43da8d991b1612e43158945118e491434b874b03f24b043ed406f85820d9c2e280cd0eda0c5c308878509320e7c0d18abd282a0b144488bc7112646c474e9167014625141f28591055a03d4463924510fa194c33d84d700dd2af65128b5e92a7368416291b107ca32ea1f4c0b50f0a47840a283e912a62996498811b07f62f64a3e9455085a56d24a9c3fb28fa2f64160897d0b7a1e14a2a839f16be2b64570940908ba01ec3da8ad287d34784a2c814517b20e14532835307f60b04a3e83fd08660cac4a98ac115622a141f48a9a92a71dac2de86070f6e0ea4a97935712be15042a289170f2a1e643a586970fb61f5439986eb25e61eec7aa8953159129961fd888b15a22bc454982c128fa2aac21983e514ca2af29c5c2c1092d47869c58add23c2222c59151e1a3c2516457651e1a3c22b329c5c0b527160fd4ac4843128f9562605a938b07ea5624adb95b9885a51f2adbc76b02360fd4a2c8d0f06e6550c4988d732b6b1d7c9199400a8b30fd4a2c559d82ba40faac4c3f51af65166215947ca74f4abc27d538ba7161e141fd888b17b241543dc8a15163e51529c5d38b274e355c219943f87f651f29d3c5c507f62f641a993a728b21dac3db952f12be245c3ca874b287e343c0b595458fb64b047aa54599af650fe219947ca74f0ff4a3e538b85824e2c6ab8d1919ce2f641c28c8107d230329c5d239058203242e280b107f62f64a3e835308ba0cac199838502da4e2c3b587b72a5e257c48b88310f2a1e6407a874b0d2e01147aa891117ed4e2e6a78d071976085c59a5239a47210742128ce6a473368420c8d0694e7346420c8ccc87d305b49c540b5816a29cc1f48a7726f20d9c4d3876d07f648e45af8bb72a862dca91cc3fb17222efc9aa895f122e48e492243e994e602d49bc83e88a77155c29d52cb979e567293ad13b221608b481b43e9819a1db418b878507f60fa44c58aed159a1054a43924b15de2f1c591894516be555458d43e987f61db418b878506ce49d468c8a252a86366c5af83e8a4eb0c5c3c28b7d082a0fec066924b178e2514965924494e702d4539927517054d0e100912aa4eb49d4a0d8b90a4eb0fec5b98bd907662d3c1c2956b07ca56ec59b4a73816a29cc56e927528362bb293acacd11162c8c8f0c3fb02221edc20e952f12ba227455383e523ee0eec2198b1584022aea539c0b50f0a47846878a1506e60fec93a905528fe4ca43dc843b1aae1f5c66f86e9162a31cc10c945507ca29ca93ad1e11a1e0dcc50a8785280e550c6b983e987f60b045ec83b307d2506c24a839f0fae3c8c3af8ad908ba4b240c4807b29ea0a4a91cc12b0e9648e28f0c88b26f20fec2e292751a3247846a7527587f617141b9927526860b046408bd9076612541c2956b08663034673938b82ba0a6c82653438ed610743db952f12be245c3ca92cb8e960fa293acda119762f641d983e5070a55acadd8c3c971f1c24041853a971b362c34f8c0c95b7185425f92a4886f10dc24a4ad78d3e18242538f3495671b8c5e54a738402446a534c18d002902d630385bd016a0c5c3b68ab315ae299c1ad8a6914de1524070862314ea242c48b87950e962e32534c96d0b7a29a44a7890f2862151453982c12a8a0fec9bc95ad08ba1252534c7952aaa1d2c5344ad7862e16f4303878501962b5c5be9379171e188c485891715b649125c7c5490a8a267c5c58ba515de0fecad68bac971b160441583fb0faa24c4a2c8f5495af032c18b878526f22e3456b9244971b1e1418b8b7d058216f44a2894f178e243ca18854507f62f6424a839f28aa0ff436180650b92492c9a18b8c956702d418b85bd0f0a03340a28ab316fa2e3ca1885490a8a260c58183fb26f256b45728aef16152e3e1ad876d1216245c3ca8adb8e960fec1f44ab3862e16f43c282c115b62acc4a2894f178e243ca18854516fa50541fd8bd907524de409594550bfe4e9a5bed44717b12b6e3c28ad78e962f3cad94ab38eda1e549ba879106a60d6c54086970172019493781fc900b20140fe4a69979e29d228cc4a50ada4b2a1f4c3b30fa902d62de8607016a0fa428c8a6914de222c2a48a7b0ed60b04a0d8a6b0f6e4d5c1fd83fd092914661f480b50b7a181c1608ad70a320dcc55985490c46242c48b888b07f62f641d983850faa1d2c3ca87930ed61a7c59d4ab385820fec5ec83b326f212541c287d7086653dc55945198b7a181c5b5854907f6222c9bc849516ee14645b34ad78b7a181c3c28b6516fa26645a083730a920fec5ec83b326f2188c095839f0faa1f5c5bc890b24d627343a583e5122e))) (q (ReplayFast.packedGroup 6 0xc51b83f902364e641c08dcb0dde1efc163876b0f0a33c43a6874f0fb21d2c3ca8945110a18ac3f484b70de636f403e89288e9f33c43df8a370dd209b41ee834105aa0cac19e864d09921a5439286b118360a6c8ba474d87f21efc08d83db058e000c136817502b251dc15f83a28ddf1dac37687e912be245c34cc7950e9624c2169c7bf07f2046c1fe83d905a60b540168a370a0e1dac212954319e2370c163929d29ea064c15c89cf052d0b1e3b286eb0fb1003601694a9001a12743c2802d073a04441638afb159a48a4a358add07c2554ca0a947316fe2c8c5e388b1090a08f455d95590ef20b748d542c7801a12743c2802d073a0b1c291c1431a490b1e064802d025a050c51b8d61282a10545778bc71b962514922874b23b6114c101c7b92ab232243e9400d805a52a4016800d0e9d00de3db938f12d50036101802d0a0e00340a1958316461dac4b5803712be1bbc58d891717a500de10182b9001a0f84016850702860444ada87b712d625744b0896312ca227497d8429116e0ee41dd8485058607fc01b8b17058e148c58385c12a6256dc149869f030e2a3a291d53f140a0a8455342c78a0a262c37682c70af62c1c25c85430a450b1e38194f526da1d7c3bd8748806f0ae4ab685570e12020c49480370526497c0c3806884070034ada802d0a0e050c0888abb04062c8c3dc877f12921fbc58b86ed0a0a01c41638b1b0d3214ac2c6858b02663b2caaa469991be239448b88432a0a5552163c7b90efe1fbc3f88abb13163c8c9d4925910ca1d241959343154d080e1f081110f6e25ac4ae889d07760804a71400d805a141cada8afb107a560c06485c5022200b46e5876b2b6e1edca97895d12be258c44e8917106210a43ca813300da1d343a885c5146a28cc15c800307ca0ee41dd82f7058e080c10280f5008a008c050855b1b561a64006483d805a2bec28395b5107a33c2ac6c0db031a016403e84c700852ba603284fe907b03242e28111005a2ba4058958d1b961ee43bf87ef0dda1c146de850500e204cc41e883f122e20c497d80f528ca14ac02285410a8612dc2c58dab0f32550c34b8d771b852ba60648111005a56346e587b90efe1fbc37687051b7a14140388133107e4beca32852b0a86162c6d5954315d2370c3a58bceab1b04443b587b72726257444e958d000556d601683fd2b2a3cb474e55b3a5f623baacad5951b0a10446d05595880610746e5557582862b7229dc7050a7554162c78132a95336149bac14315d948a657d840315d93a7674e840d0806339a74ece9d1b09451ea7180029d3b10646784b7d971a1a7c2018daa940b398460d495381b65022417c14316451d3e69286bd82862b32283c36d06e62bea02fd4a920be46741798fdc805b00b4985805e85971a3c0fd41678c8a192c3c1957a82af128c3d4405f87f600b4aea805f017e055c08d891d0f7e22fca824157805a017c06180b12baa0fec3c281570c2e41543dc92710fae19a43b385670e7a1fbc38d87190e2e126407f80f901fa16bc27d85350141055e308812d280e3a74aca812506a60e44ae695c902221edca97895d12be258c44e8917111e10a40ab8167099a20bc6a38a051a1e157c2db879b019a0c949ba87990a0a141c47a813305961d3c34d86bc905f507ca0a8d7282cf501c1f487950f3256d434f8d2e824b124c417849880bf0fec016812b0bfe5744096812528fe10ec24589530bae017c0b3808b2671254e01695d1024a51fc245843b07f604ac30087d725821f54334839102324de4aea878511da444c3b386430c961cf436387ef0e32254c6a38bf7245234ba4a9c19b17aa0284488806d181a51cc600412587f600b409586010fae4de496492c10faa19a437195d107220d4c08c95d5025a0ea474e95c912a6122c09285d700be0052092d4070e9623b488983e9024a1e524a9d14721162df4ad94125a226046416d849508ba2f5409295cb2ae904964a388d5128a221408c8bd524d601ec0508541024a54bc4a98d7aabab2fac01655d387f63f4aae8c3fb0932573e04c8102ab9b3464a0f8d9aab2b56546a755cb9a8e129c69755c9981a30040668bf7187a2bbc60055b58ea656d40668d72ab8f2fdc1b28d0eab8b16dc9e65595a80e37f4aca8d7aab870d441a4877b05c100b696c802cab831c643f755bf8d3e56daadecf03096556de3b587b7083a4d620acc11b1d463a9408683da82af055c0ac83bcab6b1d4c6fe8d9b15de35ca016c45f025a00b2ad9d1f7044e318aac4c7bd0439521e0cc819b007e0e0aa2cc5c5019203d2a04c4c32549478611690a6a37701648dd505980b206340fa4e9d9d3a107420a8d7a9d3b36842118d5696fb47dc7fc830521152d7e0c4829295e34c6ca9744ef89de4a5a539cd1902223334539958a94d3166c2cc8a69069d12763c29487093a2b32574c5c501921e54570cecb02652af682c8fe51f4a0b9c7eb433f86820cfc2d74a658b2a180a463c187051d19ee334866b0b0112761b38d0e87d316dc2e08dd8816b14142a286f3291e1fa2037c4c309fd00b605a83e9118e02d41f4802d00dd04be2a29430805b0b040a285bd0c0e033418b878516fa00b41fd8abd17b2108c5779455073e0ea4a128ad908ba016403d80a12ada1ed42a08ae915ca188c28284b9025e241a016c785062e05145be816b0582) (q (ReplayFast.packedGroup 6 0x2c401686ef0c121d4c2b988f10d5622dc4a3879307021d4c1b693d7171a2b5c5be83e119360a8424246ef88f6110c006862b01861dfc1c0941688f7110c1b6800d0c56030c25783e9016200b409688890d3250743b4876d0dde0afc92f918d07f211ec8ff469987d235cc65980cd08121db41b687b907ce29a46cd811b07f21a644a28951178e22dc192848505860a741ec84471a0529a61f380cd08120db492582c516fe22345e3888711620c34110848491130034221836d0c56030c25783e9017e02c4946954d071629cc30487530ae623c4444923d148229a464d82c307ce0c4291ec4a723bd29ce52c8dd91a06103465983e7053a1214458932d042a37cc91e8505097222ce03885248c57110c006928b14e61e14096802d001a2d141f4928b26f2110c3dc8d2f232e318c68c8d47094e497caa18bf70d3e0a8431588b3122e233c3cc858b09c2150c4a48d40a51700349bc84430f7200b43c2836d232e2d141f4928b2a86505c3a993d715ae326c6c582a10222100c31588b1116620e448b95550b1e04ccac1894919f201c46eb53d78ea618241b687b9184a303425392b50222100c2b7858f11d6560c4a4883917c64f5c618541786da37646598d9b186a057434f82a10c5622cc48b87930e961ee43f7956b209a4f7638d87d2a51704b492fc7b91e6b556422987f08887003401684431e6a030c69293dd1b8618242db80b10ea615cc355894700c61ee43c986970ab613ec98292710dd61f4a79ac0630bae28dcacb49cb978e497a221c02d146e00346d585c113960d4c79a80b1017e030c6928dc306b60dc43048d611836505c3bf928d2a9a23ac44d80032abe110c9458014aabf33c451b8d851d3a0f9410083b5058629a279ac35327d2306c1b88d24939736ac4e580b1018634946e184af283e18243a984a70eda3cd46b0869f18360e2c8ef49cb9a4a36ac5a28dc30c121d4c25392b51e6a1db434f8d612a86306a315c4032a7900de4e5862b006d556e1bb83e326df0a849b74037801a54c4a3b8036aaa70f442ad95608aa312fc2a895608a0f1e14aa94037801a54c41f48d4f0ed6104401b80b1017e27fc6a38d2f0c12129ca0b88eb11de221446c952f0fd217a437685152ab615042a185071a8100de006803714e70d4c1bb93e917ed00de00693792a62353c1f48d4718c63464aaf855f0c121edc4b583e3006e01844ae8505113a3504ab68a72aabf34bc68c95bf17ed18ae4e5800d2a6218aca3bc0630bae3c342ad9476aaa7322c3618942a8ef5584261857e8c570034a98836d28ee1dac3158dd92aaa507c4a280b1110a4de44b58d8a8c570034016953128ee1dac1f4836d256a554c52c84110ed60db4aaf8d73019a2bbc6cd892b19660f9c34c876b128a25445e388850c5622dc19387e9097212141228df32ada340aaafd55314b2557c1fc892b2aba55dc15f838b25bb063496e9058aaef32cc1f38c352ad305b4add555f81ae10440968d9b2abe04441f087b70f22257434b869f113a30d41dc8061057e0e2caa682c303f616641a6818708b1554e20893791b3604443c895770d3e30d4aa1c38b27d151de1f4836d1bfa37743048753094e4ad4a3b856f1e6a501c03088f10d2e0e2c15f8889020607f425780b102b645b423d8314aa63444c24f948c939700b46e58d25005a0034aa189caa7bb0d4c1ad953113592f263db8bc89397370c304876b139636ac2eb80630ab601541a9837127ba306a4e5c76b146e4ad44e5835306b60dc434b8d6118360afc03093e903f606343d45543946e5232a98c0d71ac15416029881b108951de2668609094e55a434f8f34a8d7115c8dc8ff905e6422a966d2cd04c54e3e472887704c5497e4a29554a453154c1f551db8a0623e23c8c76b022210743db95b72a5e25744af889d122e1e4417e82eb077100de3088111006d473e1fc925a801b4b6400651bb8dc2142a765c8cf09c13ac62c5924287a312841e84eaf86e60d9c6864bd381624de258fc6970f3128d602294588fef1dfc22687f694671dfc3f74a05844241fa41ec411081235ea377c4a5094e02e46b3452397c60a743ab449d882210346834215ab1a00520acc7b92b565562006c02d0f0a003410a839d093a148c56e876d02b21efc1fc8acd13162bec08d937901622a9ca0f83e716364e6415c82c722d205d415091bb151d056600682150a462b740168afb081204b43df83f915ba1db4566898b093a1e141ce93790162507c0ac8b1b0ea2116a291c02d0a46050c0068215093a1e14016839d1ac21db4aa18dc30dde28dc1fc811b2732000c3df83f9058e0ae40ba91bb18361d3e0ae906e8ddf00b410a849d1ac21db4aa18dc3001a1d3c37747518f7e0fe458f89308e9f185c2b187bf07f2046c09580c1021a0f743a6c8bf12611bbe6b08cf1083e12743c2812d08b61d32169c40d0812337a10ac00d07020b4c591802d05a62bec208800d0f7e0fe4566836d02361e143778abb087e0f641ed8aa7042a0f9c7578eb1239e180c1d1832d0a160acc3848083052d1bbe0168afb08221dac1fc836d1316046c09580b1154e507c1f3829d163612149cc80c1116222143f486ed0de62c5c2ab850780fa54b2169c02d0a46050c0168a370a0e03242e2800d02360fe41c08dcb0ed60b4caa18dc30dde4e643a782b9032201ec21f82968e9f) (ReplayFast.packedGroup 6 0x16f43dc877f0702560cabb87f11afe2bdc6768db307fa04446d886050ea601c4a1385730b1e2b4a62cd5310af5015630385bd0af611b43c2812d00aa0afc6c08ad7145634746ad835b0eda31646d4941d139602c49bc8d7c98b31ee42e68c6b0e9650ac2a08d1695af2b5c62c94769b031ee43bf93e109f30e04ac187ef15ee1bb46dd40558b7a1ee42bd846d0f0a015418b839b02064f54aac87ef0dda1c146dd85d70ab626b42d584ff09f21c5c93887d280ab16f42bd846d0f0a04b4abb8cef00aa356c4ffd55315ad01562de87b90af611b43c280d70efe0e04ac187ef0fe22bdc37683fd1b76175c99880b11b0226b44ff833300a9360630385bd0a8a4d4c3118cc3120e01c4a0140558ab615ec78685d70c0e16f42368d211b0201543a981110b1e51344758839026601b4ab2857e9b77181c67595b51b4d33be30387b91abe1dfc1c095830fde2bdc67786ed1b7656d6038854528ca243431155778af61e142e680c326614ea63dc8f23275254fe3d88864a7ab16649ea505991be233caaf4b1f808a162cabb810295ef1ee44a44807884a33c2402c7b91e464f222bdc8052b9211b43c2812d25b24a3415f8af715fe2b0c57a8b1f15e602e43da86c30ab615ec5758e9715f21cbc3a98003260a18ec339880721492c7e303876b08da2b0c4c085bd057e1e14070854915f250c448589172b0e2b8c3df83f9058e2b640ba805920b20e7456a81fd06b62c7a82cc05920b206341a98b1f03f115ee03282bf0d861ed42e4857b15ce51240ba84c3011607f4a9f839ca79b05146924af788da4f32402d5c925b21ee42368785251a0afc0a28ac315ea2bdc579855b100a2ba4ada839c95ef26042de87b90a920384a188af9120e1d445e3932d12922b8c57b9415247a2b543768a32abb3051457955d5aa2656b23a7c00302da1d3a72fca691cbe3592ae4d5c92ba34b64ae855c988da57343c283a3028a000c0b695c920dd5746236928cab9b57345438371158557361b9837b17d95726543815d15854f360a2928d801a36d28f3c0170cb605a27a7c36106f22b72578c4a716352156204928c88db4b64236836d2bb111ee0fd81f50d7605d2236d2d908f657240a3846d10aa3d3c208876b25b24de400691e70186575c6f385e115e2555242ac38126664f32236c46d028e572423d84cd25b22154aeb446d88da0afcae49543071604a423b55b79a7a4e846a552dd871655342ca954300c20afca8f80bf25ba00529e6d37902360fe44988b81817e2e0242ac00d168a21546c9446d88da4b640a39359801a30aa468d2d91bdd11b696c846d06ee11ec34f95c90b8223440a38f4f0ed6104474e85e123cf4b642e084cd26f200345a280b11bce4f343a98d389e9f00346f748d1ab924b64236837708f61a7c2e084cd028e56540068b451e9e479cadb8dfd1a9e1d4c1f088d0a3cf4b646c94f4fa5b20ddc1508cbb2b6e320274ec76b26b111b623d83771d3a1a7c2668785070211b41cd91e69d3b051cae485d30f720ddc23d869f099a1e14006846d23ce0e6c3fb8b451d3a364c6f38d3919fa1d4c1f08f4e88db1ee423686c70dd6198c3e955c9a5b25722ae5c36d06ee0de4540447ba5b211ea62cd33318b151de2ad8ea181721b0c15f8e970e6931662ad85630c2e175c03187b515d2512462c808a88f751dcae59379018602fc750814708f65732aa9d3790186175c05f95529d430fe49bc80fd12560264750951e93971db44e59414a8ef572ca3b95d0a6374c6caaa5477828e0034a9895d52bb251dc42acde71ada16dc3a9885495af156c92f85ad15d22b5aa3bc7852b46030ca3b55d9828e575e0068d38abab00346c94d5988223562ae8c1472b9b00346e855cbab92156430d8143001a2c02ae4c147001a050c588480580ca156c15f86c3100956fe9cb8bce8f6b0afc3da55bb9e064c12adad4d12b570ccc3f8559782862c1aac6c0830e1224a2abbc3530f31557e25c854309c54d3e01d819ea627033420f9312a67f34745f6934f1a1920ce07a8833267d505e376923c95d316a42cc86c315d133d620c8cf4a81715140389464a7f3051457a53ef80fa1ea28c6c37123194f5e2a28d80806300c400a537f913a1aac1dd85e10ae54d3e2e093ee8427095c109528d881a334a459c4a7116648f2945c5a90fdd48f62a193f8a31b1a7c3c94f4f853e234646887929cb7079c0b6495392a64e5a68bc5bd28151fde38387f6971b156c39a4b7d86c20db41bc8abe95af0e6c4d64a73880610246854a698846396a4ffcc1706e234824a8cd1d06e2304a459d5b30ddd22269bc8d16805b129c377400d801a4c2c01646ef8b6e18242b746998e0a1c1c680462b894e35ca283c78126fd00de33584b2805b00b401b44438e2e1f4a016c00d088654c401680bf00c611ee2eb9552805b00b400685070887110c3dc800d005a18ac05880c307d211ec6978d47094e18242b886ab128e1a645fb83770d3e4d3c3cc8d0f0b164df42a18d410702252234cc00d0c56030c23d8d470c120fa40588d2f094e15c4355894711d64cb42af89ff095e02fc221861100c21a64687876d06c203343cc88f309ae3d3a34ccd2f251a333410a8d410a0a12e42a188b288f7003431580c307d202c4221836d08f61bbc34c8753283a1db46b38ad718011bbe23d844306da003431580c307d2)))) (q (q (ReplayFast.packedGroup 6 0x579c7d482ef20b9579e18282ed1fb5574e83f8ff305e646c2ae3cf4509ba47faa7dc4c109f9434e16d816b01560412856d47318193826157819f0d1213f268dce0902a50fce2de83f29a2707f40fb80350341148e291829f054231424fbc9f7010a32fa244d25d2ba622a4a998439087a346c2458489057a085ca7d90d3215a571c3fc8d1319a205e45fd55c79a1e33340bc8bf6a1a7434c3fc95c6a1a7344c1b28bfaa15b432c856822b044e434aa7dcc630ff2319a68dc43d0872574c454953329f604dc68d87f9140e572268dcd1317f633440bc8cd11a36319c100829b042e42aaae9c8a92bce04dcae955e780760664143925c8a2b129c28a411d81a604e4050811d17a9579608880cd082a04caaf1d3330e9d0d2e791834b0fa55316328867d298927166288c53138a2cf28e9d1d320b646bc17c91a8a3a7578c83e82e723a5578e17282ed20d957861fd8fe0897b0b1425e55df87ca0804887550187f6046ca8055178c32545aaeec35702f20b1486055db84020f94162910eaba30f94162815d20a13a7e6778e9eab934f9ca374e8d8eee0e34746528fa65a221494755b58b8a0de43ca4c6b8eea1dc4326846518d555de38293e498b3221499686f318b21f8aaa9c5d90f5554e60158243030153fe7ce82f720d9533e08b813ca8ef0e0c0525457885a10fc1ce545588be2df491f54498ede0c9aa23c6df043151163df83f90fad50aea7a872ca84f18343038ffca83b1dbc3fe9356a01340248f682ff2151500e22f87fb00a94c4e3b6836526254f86a23839ca5fb10bc46b528f8a52149c2c593bc8aab02042aa45ed870e26b22f2c5ed0bca4a3c0994fd38fd24bf42954c4f8f8a1fba01cc039007a16bc07f89590b960e72626c2db05ba003c32181a098930e4c7e94c418ee64fda370c6e104352fae3fc8c54938b27140a28a94938b2fac4e2943e97d7051c00149c597d60fec621876d138a311408d932926f2216462a80b11882313c9f0835b0ea64a324e2d403167a2fac1d2845d18820fec3dc87d717d6310c4e2941528e6224403688e3191256b416093390fde313462594171891500e2de9533280610d421e8c45188631549aa895f122e51bc0618c4112a2313aa01d3e118aa4fbe21e947ea7c31fe49858c50a77f00e491d533fa8aa0e726accd59299d14ce2ff8532a63f16cca224ae98ab62ba21f4c5bd07d14b8e2da9538a2ff04748bf52dd8dc2087a954c09d29fd4a7656b931e8b07170c2c14e8980c23a225c9c54317254a362db9426a31b172c3b192929eaf165c9df4f4d87b20f74140845a9d63030c99e4eaf8cc21a0c3264dbb8e0e4f8a6d8c7750f5d360e00980c49b034a8c96087d899df15a42b382de99db1dcc40687a70d820e62675c5cb1db931ae35b81b28ea31d2c101474f82360fe43dc86172a3e1d443a74c598a8a3ac258fceaf15860d6c56a4921887e248494e46b98d722c7a60cc4b715cd305620c8d52963f1abc3264ad78aca4b8a569c63f0c961d9a4ffc38b1d19272e2b3876692a31d4c33a492183260a5a45dc8bb1241253e4839430805b1d4c01648cf8c9a1404954479b8402098a3a7c9312a3e1f5c2bd86eb0c86159c3a0810d0f8d19ce15c94568af71f5c7ab87d489f3131449444bf897e5632273c90d2925138606a801480ab0154ae844d7898a16ba10ad2d91a49015623685bd09f2085426b80551aba36cc3b6835b1395015626b821509f2186c02a846d0a92181c0708d5f0b7a188c4838bc7282a0d6c3b6874e89af085427c861b00aa13342de857b08da184468f8d231a1a1524303855f2742129c066876d0c4602c4483890b11e6245c25c933f1a4201849f483530f32135c2ab84af1e99085627c861b00aa15ec23684e109ce28b46d986731b721e6c60a9543016202fc9a98547042a36c23cdc7530b7a1a7c1b887910f3519ce3a985bd0ce6463460a9543070202c49a9854715ee36c2339c605128e253c355890f0ae6524c0588db126f22bda273c5bd0c0e186c02a85490c46242c48b846d0af613e427080e109ce371c3b595871b0619cc96e8c188ce71a7c1b8879889cf16f430d805509f211b42bd84e101c20c5c67744e18b7a347c69185490c0e4e8425386230162242caa18917119e2fb434f84e1163e139a27cc61b00aa15ec2668b4480ab11b402a928c87af0f5c099405580aa19cc27c479b95a61d0a3a7c5bd0c46242c48b8d172aaa1d2c4988d828ce71d3c62c87850af604b42eb80630ab61e6c15f80b90f6a1b0ca248943256e3a5c982808b0e5e19cc14581f88f37175c1cd810b0b5655823a7cc590ab615ec03185d70f0a4f847e69561098615fc2bd40b58c0e02d227cc46d1b5e13e43b5846d1b4a181c68e85bd0af618440308951168a36a43a9941d2aaa345c05889470d564de43778d7d0a1a04443db879a89f311b46d284f91b5211b468e8a2b0af61d3c1a9895102060afc05893530a82151405093ef1b4d1d3e3a9876b0c0e1d0caaa8d17016225142a288851b4e4de4ab68d7d272633aa27ccb450af50156236928d0af611b43c2805500c2018c4a884f90736304c3a78d1c89f311b42bd805500c636942de877f0f7213e202ac46d00aa27fc6d249cb8ea6272ca138ad397a635fa4ffc57b0f0a04b44ff93e115ad27fe2bd85d70f0a04b499880b113fe11b468f8c1506e2) (q (ReplayFast.packedGroup 6 0x30c05f80d31e1601b492e83fd1a56524c36e85e10bbe352c50194a3010a4bec6658961294934ae69b844f01a63c2c036925d07fa241c9968885294617a469594a51a7f282c9f34d2ba4ba034c785844f016202fc0618d371a7e01b4483932d2946177c2f484b90a8e14a448486ab110a16ec1fe8d4313c63344665894b11064c7c69589f70e9617641c793a49a87550404289f7283a282a69fc06d120e4cb4a5185e90a8e22142dd83fd1a7e350c21c89fb0109350e2ef85e91986334445493570ede32fa69fd4a52b6d34dea8c8d35a7ce113a696c773264934ae66786f31aa1113ea37844e91131514695444faaae4c2c0698f0b00da49741fe9631111234846928d27089e252c79b8d1c92971fe42de85471296528c99692fb120e258431185e12a5d22260698f0b00fe22224a5c5bd0ed617a42ef9356911358c4aab930b01a63c2c036925d07fa113cb198f37111235046a68ccd1a5e34e43b586f3097214147e94889a4ba0ff498595572c662d144a580d31e1601b42d988891a8634ec69f8d30911318142d9955701a63c2c036925d07fa1dac69b8d351a5a15249ab87b7111134de69b8cc7198a34fe2a290f3121a50c269bd3bd2c5634aa4a5cd371a92351c69f8ccb0ed602d2227c44f2c62034c78581171e6e34cc04691972212590a227d6412c62555c92e894b089e282c6a28d51291a59124a5d641022e034c78596312aae02344a582072212590c6a28d512c8b34f40238d4aac871864af65641aaae4c2c08b8619140e353c1f6939f114a00543dc957326225142b1fc87711c958f6069963b80fe3c2ab1cc29f00fe3332b1bd37928de1152b1ad573002958ce3fe87fb1a991e6e14e879aaaaf034cad24087a73e0fb492e843d01a63c2c04387a9022e1864aab85930b3257b2b18c0d31e16176448a552980b600529ded4930de6241c9968885277a54a2b17c8eb265a48f29e2c773278958b691983d88e171c2c9f252e982364ba4a22562b8ffa103c05a46db8db6142ab14c6650f4d57fe30385452bfd56161ca92818bb2561402b8bd50f520344431527f88361bcc3db87ea89c7129c2a492e311de23c493f88172502138ab13c5d509fd589689990dd049e3e220c0c18110be1a8a8a4c7fb0ed61fa278cd14909ba3c6295cc40f0de61fec3b592b88893112445555f9abf21caab11d20f2276094487155c586da1dac3fd87532b895886042828115bd555e00a8569015e0b74aab87c10ef216bc29a87ee810f0354043561fa63255625bcc7f928fe2d4a083c10503da041a5abc56705c1215642a961f16f210045ab561f87fe101c5ac48c19182207c026550d8c2e543242ac40310a933566728b5b082a3352b0ec0d701a6114a270c0d109c1586e936852d0a1558663b5955498a34b6462856178702511c92c87eea17b023c09c5079a0f244d485e90faa0f340f483c8225204d540ea819378ac2b10bc21a82e2860f0c1c827561385e2474ab08d61105d60c048285611a0be0bd48ce560f8dea1f6a9d3c55b0d7e4e9c488560d80ae018c07d80a4ac170774a5e4279a90e0ce413c560981a646f2b03c3890eee0d32b02c42b0925540e08d87bf288a24c43ae92332a0556be21c95aeac0710cc15b8496a70f0b149c39354ac03322438d92489d8f3b1ca4390eeabf725744af8965113a223c45b83b52bf60c82affc6f30a0a523ca5255fd8b1614aa2f2c611097201c42f28b92abf708e42424627822e184c31385930b32166caf68f0aabf311ac3e093e2841b236c233838f01ae17643b987b9115620349f19241089a1d743b092f90d0619341a781df041957de41a893084ef09dc1468732abbf4a3c483444188824972ac9c0df275554068d8907f05ce0e548ea43f187e24d52a0dd20d20fe08a489d4edda632492231bc6610365126e24d86368feb1dcc3fa467b8cf6160476e85c911d94e1613e868925e912a628884db0951152e28f854a9bf3166c19c907c9b8337e46e087ff1bed46be27a9384a0fb0abc0cf803f0b5d3fc66a88d290ffe353a279c4f317010026004845a9fb341f48d78ff1060e0bb47ec507da836540483e82f720a15406177830920b5506e7cd8f9f05e23e9a7f8d1af1f9e0bd47f851af86160c1417991aea5fb0cec70550918cba0c2c00d81689a37006468d804e986701ac2138075104621a2616c65702d1309e0d38168981f511449887bf287e506c21589232a012f96382931911892e0633286c6938357541fc8af68aab155496c8c3a8aab155454881451672052460e901b17ca22a460189c128de0fec3ab8bf925fa303c10b816b2bb515569858c3b17022ce46168c1d184e15546194c2d9382572208ec0810aae04725c0d30b187627040a38c1d2a620fec5c08c3f111651fc3dc909120aa1f5c601843b181e19a45fc8be5058a1d9c39e87410fde4964aef875697030fec6168bd9287e0d4c1c3875717f2300c61b8c0f2836046c2168b81123930de3b780cd02220f943db82c5179930b6211842518062f941c39592984f27040a48a912a62034cad48c371e16309c302806d0a8e30b428290f311ba57d646a85148aab02042aa8c3b02924f6454855f381aa01e409c55f181ae030c2e695ef822e245409c55ed8f72518c3f755eb86560b6aaf4d5e905fe0bcc8d555e99fd20b9c7ed55e7835206e485f55d3aba6) (ReplayFast.packedGroup 6 0x276465d8c7318c65214307876f0816032c2568f3719020f8492682c50f6e22344488bcd110e028c2f38113022a24e418693cb11ea197400b802924613cde00194e3169e047c3df83f9288a0f6c84f826c9d9b111ca12495795521fe455545c398ea1fe463b4447888e170c4ab8391070a00bc9d684871e6e08dc7e989df181e3b3422e4fd3981e08dc22e8fd313ba3b327e9c7f913c23b3279bc43d20322a7a4abd2d90006170c94787b912ae0e2c1bf931f1e6e2aa24abc5c300064a3c2238237073a255c3ff89df2bc63f4c22949578b86000c947844712ae0e744ee8fd3822e034c785806127ce44241039642953f1ee4a064957846e578c22945c387260e5c1c685c31dfa224e4ba8003154e1ff455587b927ca1dcc41a8aa10dda1c14676939d0c0e2a8c2e58a9f191a2a9425c84a712ae1b8c3e945c387260e3422382370b861f7422a845b0f7e047c49883f9288a09b43ae83dd24664de22e1c393071a0e5c77e85c30006224cabb8fd29127000c44981491959224e9ae93e50dda224a9aec0031fa7052465d4e85816e3442449c00311260524706c9dd1069224e3b9800319da4e744494c8d991a151c9ae4c8d9936151464a48939126052464d48938b960524a428ca51a2232ca2e1c0031dfa16460a48c62888f111c77e84470726000c1cb8451271e3f4c223838d07260e5c0018451271e31cc55380cb13ba318c307876f0d820acc256848302862d3c95e807f1e16320440587b50b3616b406c82c5249a155c64d87a7117e3a144498cad09721642256caa70b86323464d949b0ec612b493e8e0ca90b02c405b933d1965383655389dd0b62170c6468c9b0ec638329c7c0030ffa2d7c881c14915552d7e38393e488a331440a48a94888f111c6288c530c361ffc3fc800318aa4fbc4e24447a2064e3c5af8003251e1ffc2268451088e318c4ee8c73169e320415987072ab20f84a398c8916fe01b439681ff03ba0a4a5afc3fd090e04dc1c88385005e10e421d848b085a521455389dd18e632ec5a78c81280e03249f9811128e61edc162888d111e01b444e895f077a1fac56c81ff0dda2d7aa42c7f9286f2aac9e0c14516a54e3e65c938f00060e4421c9434a71f32e49478451264b051c5a8531f8ffe539c553528fa51e32f43ff8cbaa51f1fec3fe8cb8a2074eb400191030ff64a3c5a8930b2573050c554528f88962f0c1ce510388be4c2c1ce844b089a2aac0a18b529fa732ec553845129cd3cde0a18b509bcb008c26e804f28ce1aa26eac3bf05b92176411885c9b2f1e3426f81c90d51241613a8e56904b19f4412485f8cfa06d4412c6a510be4a4237bc67f0a3e01d437b89051049230601180190cb2136c46084a884931734707401d803a09226a5c1ab0cfa00aca5a4d4584ea06726a1c665179f23b45e793049a7b194c3c486a09a6f16a43d34cff878e1d1c1704b13a4ba4f649f3807f2c6d23460308a02888311045d9814711a11106468844102922c4a220ca4f01a64c2c6f787ff24ba3c2c69e836d27ce01fcb1b84412a8630ba45ac8a50029110606f95f124ba11047858deb0896365c67f829f116a0f8469e48b5a4ba0ff45278485116a243cad480810dba37542a38de493ff035c4ff4d3587c6562a695cb45095d20c62ea93c08d8b17543bb838d0d8914669cb933c8a0f18d468c939f1a9e1edc06f8a072b260ff421a844b1a4a33342278acd114a3c2c08b806d0102350437980910a0e3534b19896b0b8a0de44ae895f12c24ae4a4286ab10624bec34b874b1a5634bc69c85050a561634adf8d470c12146410b857118c64da485e80eb22c60a747894d2b8ed634643db8b931a71141e9cf8d4f2b26112c666843501be349478580811a821bcc0368117114a0ff431a8619140e34ac35f85d51a6a34dc032801517ee15a4b1c8507033a2fdc631821702da458c88190ab0356408269bcccd09fe34e425b8c630a0a458c14e938f0a5534d62ea86bf1a9e33340408d410de6186404982bf09fe13ec5fb859d09824abc0ce8efb24da1c52695c0df022e42f46979593086a037c6928f0b010235042258ccd0c6a318c10b8d3922c60a742a191009a2358bc9714b6f8206081c1c5925e94071764688444fa616113c2ef8a0727cd149e3b985250a4e12dc37685af13fb17e49f145df8bbe34da4fbd5df0db922263db94368bbf177c227888913fa4f9a444c8890fba175c22780d30c3226b403193e72a56192c4fd957b11520e545b748899a56177c4fb85411112545469a49f98bd257f24fbc7fd1a56177c22780bf01a63c2c036925d13f21b74483928f0de627dc4f195a9198927e622780c314064f9a4fbc7fd0dba241c4429541088a27dc042935513f134ae22795571a55177e22795570bbe34ae50093e69a230e5c08545df889e02fc0698f0b00da49741fe85df1a6e1ff44a58d111a5627ec0428cc29a57497421c95e1199d34462ef8d370ffa34ac2a384b9089e02c40698f0b00da1bcc68885290f661edc46e86ab263e1d2c49887d51a7f0fec68a4d379a6e34fc2274d119a56177c2a384b9089e02c40698f0b00da49741fe87fd12961bcc29488dd25f61aac4b0931f0fd61d2c3b4876f1a86349c4548d109a875784aa9838f1a1934ae2ef8d37089e030c0698f0b00da49741fe8d4b0ffa252c69195e11a91177e69b8547089e))) (q (ReplayFast.packedGroup 6 0x1a7c0738b470efb51fc243848b2b221a5c82a881712860e7a314c5c301ce00a463a87572b2251fc1648c53090e05e46538a9f26521ee482a94792b5a15eca168c89195e1d04a1785452189170e07380290735054607380290736044c402815113ba163e4f087f913bd0546089880507f6039c24d815100521d5c2e18cbb18a2163c0bc8629287e122c409882d12621f6c3ea8c8108ba4a143dd934929021ccca6b90dd218e0eac859462987f61d5c31487230e521f6c41684948c53314465c940719760fec3ab8629105a50fa314d3950faa49f43d985fd0f764db465286b92932326c5c98cac8b87044c40283fb01ce126c0a880290eae18a449887db0faa49f437592850f6617f430087bb26da4d040959481287e0ff4245845d0b8605e43be94d90e461ae4a4c88330ff21dbc6578b93193920ce6428c9f1962151c86d90c5075642c23bed3490e66535c3be4629822620141fd80e7093605440148757105a12543149379025651bc30089c50fae355439387250c42486a314c113100a0fec014875701ce0544416849509360e7c46b80ff017e271431488bf02f2107c41994d90e4a51142f248339d823afca4390e8905b0fec2458813102f0e7c2c180ff018603f405f80f9102e20b439689110f96066c321857a905b53649ca8e050ece190c2b3873d0d8e0f442d74817a9ae24449ca86830e2e311a409d37928de1172402c11301ce00a43dc947f090e20144e38c7318de2a7c82a94792b5a4bc42bd8c57191231c43a09249285e151438b9201212a0bb48e0480582a2039c08993ef138a51fc243802905923c943ab817927de204c4028b4e90274ca44098cb9190214eca398c6290271d5c0bc8805a8f23224924942f0e2e1df631090f08c3f14ecaf29329190114ee0368071195a1c1429d89290bfa4a2a216c117087a495c1cf42c98336535c3be924882a30fec15b8495087210b41fe82b702265644073849b00520d4c1cf8151197232f45a88c83285a1dbc06687b702220c944468891111e2274214895f077a57943f581ff00da188430f86ed05264ce41578ca72a6232744948cb5094e32bc2af88ca82a300a4073839f01ca10e421683fd0226564424d845f06a61db416480cd100a32ec6408c630f6e044492582c528e62234447889d12be0ef43f5842710d2211c0a848058eda1fe42de8c67190a50545e389450f2e54c43a98cb68d9332ec6408bc918c518a65a88b79169d04fe09f813d0b5a1804a2d45f58336535432289768bcb05e42f287f9084250b486145e5990a319c16284132185170e5f58c528b1f0ff42108495056e314224dc5c318e50c5654c80cd14c5044e073802926160e7a073c15f11520e1c445811301ce186c4ab81450591039e0af838701ce4b6455340e781ce4b6463140e7822617140af83fb062a22a4445849b016202dc09585ff0c021f5c3ea866901ce163c1d4943f07fa10cc62892d9193632ec65986e90ed64cbc3af8ca50b2e19342f28cad0aae4d122c7cb4d259e0b2224dc02902be0fec2c1849b287d160e9798575a5e21f6a24dc1130b8a0c540af88a9111600a43ab83530666122c24d86290a8215d43a9858316a62d1c3b5869f0092204c3cb458380521d5c2c18c9f0d3e01243648ca88b070324308875300521d5c1a9876b0bea160c64a45758c52150496785c500521d5c1a98c99169a1a7c02480c910664ffc655449b82be10cc628842b09160ccc1fe83151152222c08980290eae0d4c64d82c91976320402480c90ed604443db9459105a329441c88850bea04cc3f58cb31cda092c12e82570ac60434855431582be0fec45483871116044c014875706a61564164831506560cd419b83330916126c65d8c63154e27743b58ca502da15d42c785f519662b644a9805b1c0917d62e287530c1251349bd88f11dce205c51a458f93ba04ac7ec85f5023249ac3a5952928123b9c1048cb28aeb277405880b7025632cc2fa940924d5126e0af8113111622a42ac82c9070e05144ab4315a87e057a164cb530ff22d3a104c60926f5057e01483a30226000c3ff80290eae0d4c985928f18c627743bf83810f72560c9cf9287249232043f88c510a462d3c65686ed07c20ff4195811100e24ea465985b70ea6057c099858d0b1e05ec29588dd11be2394443891710ee1e5c13281ab0d3e0c5464d80b12b4505ee2828ca482bf000c63183e113b220ec41f88870d564bec439826304ca08240bd85e71936568c058944d06220c542ba82c902c2057c24d45e7a47a3292089c1130006179c554930b251e32e43dc863186fe4c922f3c029022603941d14113870e2aa496c8cb9028a044a256c0c728b9111e31880f4822722a45a84029888e00a41c2838d0006044c7ac84ad0ff6564c5a944adab262d42089c44700520e141c5838d0006044c7ac81431555044e00187fb257100a6089930b0051044e0898efd00510c363b780cd08120f843db8115858a2f42089c029259e4cfa014c44703463b34001802902261ee43f8877f18e63cb4628840713ba201464493c911561de43f995e3197232cc63187530c9e31cc9238c8124b20b1488891b5236e4954a1e866f125a414c8d992ab02a5044e01484470f721fc43bf88ab1d9a000c3ff839d24ba4c92014cecd0006111c1a9928f071a0e5c449814900064a3c44981a313b6) (q (ReplayFast.packedGroup 6 0x27c631861d197200b45538373169e17d4640802918e651cc0a180032b22271492c853a813f318c30e8cb9005a2a9c1b98b4f0bea32043dc8029249228cc3f9877918e60b74a3982c50286000cac889c507f614ec3eb80bd093100b630e8cb918c62d3c2fa8c8113ba00a40168c73082a0334a3982c524960d6c4468887089a1bb492485a90ef24e349ea82dd0162027c628959100061d4449c409f8dda01b4038824b195a457404f853c8a775644886823d049e457486082bb0591113630e8cb918c617d40168c7306b632041628b4f28e600a429d8c512ab21c1c3bc938d2542469a016cca50efe187465c9287195a2d3c3dc87f1089a314429d8a330dda035c63180290a0a15cc2b3869b0a5623743558b27135a32cc0168c9a8d3712dc25c950d0bae326a2b9c77f0c3a32e49438cad0a0a2d3c3dc87f1089a314429d8a330df21bb406b8c6313ba00a44328f23196616dc3a986091166326c35c85d70ae651942958541096e018c27f457391ba1aac9b985728c3b38343b980292aa62a9ca739055000517d64ee8561a66657dc3a744b1a9ce000a245c7730fea23fc3f8443ba1723e0412790fa81cf039c63141618c2e535c4fe948681cf058454b40a3a15642e41d590b6806715a42b185fb2b0100a607380a3006600a21dec28929ad00ce9f287730bb20e3c1ca87b90c2e00cc3d383bd2a3e20d21dec7732ab21ee445584532a2e20d2014c0a301ce4f943dc802900671e84221402981ce028c77e87b900520e241bf94e5000500a601480e70146122c3ab88ab27ca0ef42138399090e160c488893f0f721dcc30b92870df24154a28843b0066038a245d3e51156122c38d87b907320cd43e9843ba7ca1bfc37c86170ec21d74a93864c884f0ccca6b43bd889a10ec1cc4161828a2cfa051c0a31dfa039a051c0e70146000c0b083bd0ffa2784555838f1626051c5a943bd82c2028c014800301ce1d5c1a989dd19762a9c3078eb1071e17646318cb318e6157c205876f16262d3c18680cd190251144988ca50dd61ba43a587a10f3a1d743048465062a326c2da84a70ade23ac5e388f31276512425b8c5102ee53d434a431589824de407e927109f90586051802901ca058465d8399000600a44ee80e501ce1ddc6319485055232cc0a18b4f022e037caa0813b1e1611441998081195a1bcc18a939d07790c560408cad13ba1d5c3d087a325e20c541decc9b1a22329218ac1170c32156c9b48efb09fe1674260926d08c90aa62e5949b0ec61e9c332939d0961058605181138292000a051c0e7072a0e2408985f52b6217d4089860b01ce0e241ca845f00521d5c1a980a312e625c4555831514c62a5c3b78423058218741fd8c0f287e160c54d845d15421edc1628111046e0c944468891111e2274214895f077a57943f581ff0d9e109c03686ed0526219c96282af10f224a41548aa30a0a1bc447e85611c5e058448c40a3822617d49e081130bea039c1c4802906a61dbc34d80cb0b7e1d5c0a28b3f056e12eca1f8b4307fa0b14192889101461a749e5804500922d1c9d38287266d1a7605880b7267a2d3234dd43f0c53303c22e45f5a03617d230fc389114a066424d45f58052039c2c7c389072a22940cc858f0b87127ca4d8d8328dd163e3ab849b85820fec2c1936912221ab43d0929a885b526c3b18f032745044e65d811301ce117c3c2880112d2211c0a74151a4f2583a089c0e70712044c64083f72a05044e073838918e6108c1ca8aa701961dbc631845f0f0a0d4c3db82c502220c944468891111e2274214895f077a57943f5842710d622bc40040e780521d5c073811302a2170c24d8cb918e6276c4ec869d0d361e243c3842d0b1e32ec25d8c810f6e105c2fa8439169e03340888c63058a4fcca39888d111e227439d895f077a1fac3678811084d17d62e1842d056e2c722c7c5c32b2210b624d811300521d5c65c80e718e6170c628842d169e4c4c44884290c3e044c073849b18e632e42168b4f0b86163ca3e85e587be0fdc364458f8936044c014875701ce10b44ee85c308ba20b4498442d80521d5c08980e7093631cc628817902a232e434f8c9b0f0e1e242e1869706a60b042ad8b8d0e661bb4a6b842d197610842c7842f19021edc3f5895f111e0c841628c628b1f12543e890ec8937170c3be849b09770fdcadc449b8bca320c2e180e7022618a424d877d046e0b040a886972682181c65e858f0c1600a43ab8353073e50b42fa8c9d0b76105c3db876f2b922d44a9880cd022232d4192855f111a2244447889d11f210a447a895f077a1414af284bb18661faa3bec6290b1e039c2e18029181e1df4ae4839e8bcb170c60787f90c52054401487570d3e327c2e1869701ce179462a82b70beb2e34375855b073e4bcc2eb894300c654c498292b71c1224422f2c0290eae039c0898629093605e411b87f902a21a7c64f85c30d2e18842f2848b0ab62e3439994d7217606ec97990168bcb2014014875701ce044c314849b02f21fe46428413046e05443c48adf0bea43b445f85e4900b08dc31480e70b861df622e943e8c53170c31493ef1e4918a640285c328fe121c9f780e7022656444e2932902a218a401487570d3e1df46368c7b2626224421495e500e256b464b477d8b86039c01481510efa1d5a402c5c327de054431480290eae) (ReplayFast.packedGroup 6 0x16cc30380290f62325c28a93a124ce17ac17b83b88f63156c35f939d240a1f443954787805215143c3932d25f6241c4b094310b0e02d43f287b718891e1e28285450c0e00a4a3285250de616142c582d11889164696c8029197632f44f08ca919621ddc28c85450a0a32dc36e8907265a43cc2928c9f096e17542ad8ed30b5d141e96c85910a0e32ec63b89e1195216f406f88a90efa3c2cad28003120e01b4658932d21e6327c0a495a91555141e3a892d90ed6141c6408c6918fa550406f88a9188a5694001962b18fd141e28383fd08364eac84f80df1885141e3db876b25b200a4a97895f12c2259448b92fb116e1e1c6528c732a82037c454850718a23c2cad2800307c20db40368cad090a58640bd8b930de6148c659852b193601942e48c188f0f00a43db952f12c6243c2de877d18de274c06f88a91e165694001806d1942252c0a48c952b522a823bec029286215142a4877d18e2275464b88a92b52000c3c0c14915451df645295a501be03644e380148b231db496c80290ea21e1c3c0859109462774a8b89c913a2274c77185bd0f66105c30394bf13a916463c38751062e00a458985910efa2a6c54b83df07f64d5420b835b15de0b1400195fb018e58ec54a4787862e4b6465d89e116261df455583fb02251e062e087510eda0c5c96c878116264b643b687510b821e040148591154e2a6c3c38aa08f0300a44ee95171392274c3d987808f0f1edc3c0c4170c0e566a2c8c751062e4b643be83fb000616440a48c808b23032c0148aef0b211df63a888a5022e1e140958ad92b02569c99f80a71e1601fc5ec84548ea3229408b86190f7e547c1fc9379257a00542b480a9021a0f723a7c96125f648f239dc76f0eda32f2378c7630fa91b26ae98c5e8d731ddc360838d0f5d1ade9fa869b81960b1445646938ea61db41ad928c8bcb1dbcb15431180fe115215ec0d3249d04968688f83049e448a014d2d9005102f69819476810f12048b4402d8b6a129c2a184b90d2500a605e8087024a00b401495e100061ff44f09280810f00b494780870005049634d8029024a0fdc44b41258d6e32e434d802d062231cc01482bd169e179409242bd99021adc65c869b062231cc05e802901a6114462883fb28de3c2c24c816b09120af43ab94d52bb91ade34d95e101791a6e001831118e600b49478cbb017a1adc6318355005227749fb8c6b0f7a16942cf869b25d24974640830d169d1ade014802d00064a3c65d80bd0bb217d41888c73081627743ab835d0d362c4c9d28c631d463a945a7876108ca0c349b692e919011a769fb86c1056631ac37486fd0e591a6e2ec85f5274a119437494451626115a188c02d13ba02f4014831100064a3c2ec87772482554c2fa86b708ca4db437487d70ce304a42334311862231440149602862300a43388311005a277405e802900064a3c2ec87772aa617d423286e9288919c611b80bd01ae00b4014808700064a3c2ec87772482554c2fa86c111b6119c0c292f9069d18c606b834f08564be230ec0d70216580c0c245f58eea1ab43d745738866061229dc73519261cca258cf1d1e0a06947774451856e10e424b4265909a0a5205ec4b1010e000c01680bd19662a9c4ee928f0052318c1b582650366255435f87bb19361f4c24180370e4a3294253916c84cb00b40438003251e12c45538cbb0052318ca42836b017a1d2c23e848329c62d3c08b853b07f23204228826525f242f47df4451818e037c639876f249a24e4443888c84cb00a40438003017a12c40168cbb251e2a9c631836b290a11f424194e3169e14ec1fc811708e64eac09c806d010201fc656845508a21ddc1a786f3114e05dc1328c9b10ea238c2f3453b822e56047ee9169014e42f2258c087000600b43fe9102817b00b4947949b093e00a405e444d8842105c6224443857a06721bfc6430f020b841a6408787f6021a188c3f72c0902f62e58763274900b6016800307f600b400180878052225a016c02d010e0c4404387b9005202f401688350f72545c0a3899286231ffc4ef85610ffe1ee4318870724b21ffc4ef86ff08be0c4492f837f10ca159c3ff8c750e0a1ee430b8029022e3194a16835508861d0494e44438c42120c8d1872122b90dfe63a8c530f7200a431e864f0dd61f4c4528c6505ba50b4337867103420d548d2910d2182413c8d0925502f24ab40a943118ffe16b43f693ab2649021e01687b927ca492451987f30ffe021c2cc845f00520c4422989df02922aa49f384b48623277c2b04087a6b64c92016c08719724f943dc802d06fe31cc9f780030bea32044ee86170052318c1aa82c5022e0c4474c926d1c1a4f943dc81b30fa61ec47574311805217d401687b906fe021c65c93e5104e02f622181b2813f237c3c48eca810f00b49f78003005217d43dc837f18e60d8405e8aa713ba5234631848319020b143c28617022e021c04f88271d32551a05ec7b9005a0dfc639876d27de000c63185f51902032c9268bc7128a223444385c5058a0f841b089dd0052120c57b8117013e1d2c3cb83110d2e02c405b812b19661f449a493ce813f1ee430b927d0fa65144b0082db22b900b604f80bd0e8241540169147169d02f604f802d154e17d416e888b0961027e63185f5190202f4001888b18e60b1404f40bd805a187498f8cb8813f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ada3a8c7bf0ea1205e3c08987089a050c51748118f02261c2268811145d204e2e587772af51ec63c08987089a28bc3d888118292294a3d8c44d145e201452b87fb0f6120163c08987089a28bca8c87e78286268a3c0c7812616294a3d8cefd14a91e062268a2f0f021f9c52b4781889a28bc3d8880514aa1dac3c0849f222629442268a2f24ba545c1fe87b314021f941b6931a900b127c8898a510c0a16cc2268a2f148e201452b88111346186492e95172a1e0ff43d9941d142120462268147145d20162268a2f0fcf54643d8c14713451e062268a2f0ffa1ffc52b8a550c2e1dcca8c87b92a1e547c79a47518c32047c56b444d889a1efca8b87508d97184ca8f444d940228843d88a51089a1e04508444d889a29541d489a327de295c36587f9259e294a3d8c0130c960b84510844d14aa18fc2b5875315a61e04508835b058a46a401789bb02e6416c0ae89d48f0f3cac7ad82e905e641b23c0c8a90ea1110e30985d12af50ad63228011056a110a226c44d0026578406283a928de268a3bec64500221ddc06f84352a820d4422184968ea30ea44d146e58eee1ada365c49f082e052c88989868d6f186406f957a8c3f1504a8a8a3e8bcf17e42f985ae8b231b2c32d86e5255a48c22c7c6d7295d162668384011b4116160ae903a8a3749f4707849f0c99141e36586f6803b194c26e801c897b49a42eb93768963079c97844478b6a111c97144ab8972129c282955f268e1492249d05d05f246aa216c42d089b127ca4d44398c1a03d2053c0a708724b6421a8cdf13e212c207ac5430972157c30484a71186235493240a7895610e407a8aad12f210bc55880a7086a10f422683fb28de044c0b59349156a12f44648545156d03d6053849307f603d409b8896892710f421c842f014e10d41ac849313ea33a416283fb28de03d4452811302d62b641f2802f2339124e21c842f014e124c1fe814b13ce12c6452844d07f603d456c802f093110b62e5842c89270fec25888a5093210e421e8507005e124c3fc89f515b1141e07a80a68963029c226c2bb01e9029e21a8439087a338c05387f919c227941fd8c490a36225a053c435087227942178cd309560fec2588117114a51bc10b844d15b2209cac091c519b2029c2a295a519b512c621c84350962338465f89e5085e141c1c9851b8c3e2f72283c1b309324a643ad82dd1ea912c62558435087210f4671842f19a61edc1fe876b2a5e257c48b88a513ca2abc65f955519ba0fec56c44ababc2034c21a8439087a0ff42558ce319c2279478595a52b522f0c0368cdb19ae252c66f44ab97b20e4407a449b8a8633f2249cc49005e27cc56c444d886a10e44f29348875b3bc40d7901281eb03d421c81f50c7e26bc0b883fb087210bc4f380130c965854ae889e281eb0c5c21e8b13062e10e44528199085e03d45ef83fb112e126c1cf40f587f651bc08b88a5273205b422687b70ede183c18b8439033210bc1fe81f5016205aca9b82172b4a124c5ed8aad1996331c66483630196157c30485b90a0a4d249b490bd01ea01241d680a3198a241c2ac8ccd025e18843fc90650936333a07ac91107fa12c407a839f0f424c8c28d40a3835206e4051449387ca0b14828910f044242f48af444d885e10e421e81f5062e2f9c67483fb28de33440b583e5058a05740b69050877349cc255821a8653186403f92bd294e517415a83290bf6166c2d6907d0c821a3c10e8294865301fc95e82b5051e001414b431382f2104c86b90c9216a43bc1d5848721c507d69f7811282a307d49dc81fc827b047c3df927b085e0fdc09e849307b20f6c0a8831282f7105c0a5c76f0d6e4d5205ac4210169044e28392d9022e05ec18b8113197632f44f08b131556052400183fb294e2f64624858e8227141c0bd83b902260c5c96c80290ede105c9aa895f111e052c4ee8b130b21052e0148317025a11342ef83290296274c5898aa0865327545898aa28297181c162935512c6243c4b092fb12be223c20b876f0a8a1414097948f0b1216149268325065214940a583572976202442245df8bbe2a5a226c02926aa258c487895f111e105c3b785bf0d3631840978c5e82270c5c3a892d9190227246428c7d18fe2c4c54d811307fa427c22641138ede00a405a811318890ee60bd8751114a569404080d9299e0ff42f383b9139200522f3d5a501b222944f080148773569406992d900521dbc9aa895f111e0ee42c8caa70d36318a1dcd5a50b5a0ee43038605194e274c1548ca28773569406c80d30b56020445283b912ea00521dcc02926aa258c48785bf0c46150429c84a3002905ee3a892d902f631cc4e38c7718de31a45898a990b7e1df448383b918e2155c04088c9299e0ae4160845487731edc0148c591886044e80d811282f71d44452861925b200a4aa080df11523c2c9d595a5000601b41fe8591077232946408c51197232b43db86f30eee05eca52896125f6179ca32852b1936150425b85d50d7e1b142d784ff0a46024c74a43b981be3c2c03688a900065694aa088a525b200a41dc8ca713a6312c65085190de6328c4fb8c8d2b52052455043b981be4eac1fe8f0b00da22a400195a52a821d4445280290f0e32bc63f89d50eee14643db8c6119560f842d9877d120e242444d888511aa1f9c37683b90a92325cad487808773) (ReplayFast.packedGroup 6 0x18fc32286c706f60e9432480110ffe1fec52089bf14ba1a7c1bb81250e0e19cc15c958325e6455c0cf821d12220254149412586f6269c20180e3074a052c32486450022087c4f8819d011601c40928f791f2208040af84528c63038c31f86450d8e0dec1d286490022144c3ff87fb148226fc52e935b273e1a7c10f89f1033a28540bc90b3040200a2289ca5b2a3254421bdc77d01c628e40a5837b2a221e1c31886e50a251e1e2a28a2c8dcb181c5164513947228ec3b587b72a2216f49ab841708361f9a1bdc0e30a26052c51c837b0dca28aca79849f145a444c0238a308dcb0dec4ce8fcd29bd0dee4da8a390c8a00443728a2b1f9a156c4c0837b273e4d6c5168a0f033e0e844f4854527351b9631f8645099a1b1c4da8a390d3e00449cf935b141e067c4f4817906ca0e6c868451381c628e41d2814b093e144c4c08061261628dc05c8a2b0dca5444516878711d6546424f8b6f01624b8c3f14787945a1ee424f80b9145612e415f83a5178e4cb491590f30dda28cc507878726b62674a0a89fa8f0f1924322801113d2087c0d0825d0496095c85546e5893e02e4515854700aa26743f289070f0e221451d93550dca1f9e507954113d11f9624f86dd0fc7444c5184787893e02e45158055133a4e7c15f86450022241c996935b13d2068425c8a2d245643cc12e824b217d144e071814b0a261df696c8a368a2728b4a8386071472171424f80b91456151c51c83a50c92546451d9511043a1dac28946e58f6e1dac37987e28c6301544ce45138f6e4d5ca4993bd07fa105c48389e9141e2214159818726c61f8a188c5b324cd05ee454817b1429099e1d489a681c70c4413380e317b20e9432580130c7e0e241c982e31432270c0b98a0b13c20fecae840e38a26185c0098011111641545ec951901c6549a2e1c7871e560bac17a94fe8623099c1888a3b0622549451585131302052c24f8a2d29364f9451889fb0dda3a12133c5131dfa0c440a58267146e26042df85c3133a18c450780cb0ede28dc0a58a2d2a4a28fc306849f0a0a181ca4d8a310abe549451584b92bea230a309c613275518c630c80df0dca204c2ea8a31145655044f486f30f3628b22e1c5130622099c4c08efd028a28da133c0130022099c1d485c30c62552c1c48bd88c63406c45489e48b87099c1d485c3074a004c325831705c618fc5ec83fb0726265c4c881732ba2264a2e1c2c1014e2c7215ac6090f01099e3ee85130296192432282370de61c5415a86310fca01b413383890ef9099e379841b074a192c00982e312fa1dbc93f896110e6170c32483a5046e087c133911502f20c6c162896f026e449a3f2c649074a08dc10f864b00265244171897d0b864454162897a8c63191432482370e2a0e9410f8513029600444b6808b00e23dec2e1c20112e90ad63ee86450c9208dc38a83a502961bcc20d85130022170c04582b50c9208dc10f86450022068422e8f9321d6093c8a142b58de619241d28237043e0e2431880ed1f0a449c127823d21aa0ad48b846318de6170c32483a5046e087c3188fb71ebe080403889928c6346346c14307a3a618c418396108c63474c17e961089270b1424995008a273bf4188814b2bc2144a30ec3950bb21ddc233861d0c624a4a289c5131e1a28aa289ca370a8e127ca4d8a310c0a28b4282851311a61452289c49f293628c42af932d247a43cc376806d27ca4f6451d899d0f6e0444a1343119dfa0c443f387e50a26052c4c58805105a29741d2845f102d20b628281110c1a127c3db911314b2157c30488fb11a63c3452084a70a864992402c7e514950c463f28513100a034c78586192a1e117c1d2881106224972402cefd13151f9e3f28efd134d1f961d2849f0fce20140a3949b105a269452387e5112a1b723f2c45f074a004c008881713561edc20287e526aa1da4aa593f72a1e0e3c4c88ead06d2265a40bc5d90aca128440b482d8bb2117c2b284a10ffa26ac40bc7732a1a497a402c7e70a26051c4b647e7aa322014289814b093e526c3f3898f13121edc20285b30c0a291c36e941d120e25f444286e5294a17544bc89830896486425389848fcf186422f83a50fcd2016a8c88049023034c49948058ffa1864289845f074a263c3f3d50f0f63034c92e861386223c2a289c1491dfa1e04289814b0c263bf4306855f0b72546452e9525148212e452585050c12150c3cd95f50fbe1bcc46180cb0f291e6e25385b91a2248f407590588c27050c30946b7a5b2269a289c1430a26184e77e86128a271adc20287b702963bf42898965294a4d543cac14913e2550450a4513893e526c0a58efd1fda1adc202860d116e21dc0a487810abe27743ca8a410972144c50a80df2a823c2c4f8806d0de61e6a3cac3e3093e17543728a1506be121415080b9137d144e065851326a91ade35b8efd029229723c0c49f2936296235bc1432a32052466089a68c2705244d345d1829253f22e3c2c507fe467a0a5c14b100a295a226c6130887046c56b414b8f02261c2268a2f0fce1ec43c08987089a28bc3a88a21080a110c508814b1401110e40885d1128a1ec43c08987089a28bc24f80df088629541bc876b0b8a1e543a585c714a2586450044438eee110a2e8c8110f6211345178885102e268c3a88a210f6e10144b593550fca295450887690ba2)) (q (ReplayFast.packedGroup 6 0x54941608a1d00d23c02228c81105c705244bf40f58296038c27b862f018e1a6c17180f50de6279c03f814927b225fa07ac0f50a8a181c282948f0b0e1fa4b15840b13ce550450642e38296031c07a85450c0e141424f8a1b05c6523c2c387e907fa526c51189f700da533a171c6190aca191437686f313ce029c160807f28ba114414b85ad072637e207ac60d093e1ff450d95252936287451185bb05c61bcc3ef89e7095a03d2171c79b05c51a6e3a884f68c6325e478689ea8b0f151430385870b16188c48692428c5f031c3a88a1e8c3f05244b644f781c6031c0a59525147e187c27b862f1342266c24b89ab0de62654a92899f0c6212ec4ce46318c0e141424f81490ffa25b4a499113121257d44d2462f8296031c0719525147e187c24f8145028e18c428286070dba16ec171862f091e260488988db146253e402295f5119a557a247c2c10712123a317c147028a125c317869b147518bea928145028e1b7431786308dbb1b745154631945a57844c2462f875216ec0a381450c1a127c4c08a0f222603343b780f5146113dea9284f7092e18c424f8145028e0ea45158a2d13021414303862e8dbb57844c1469babc2263a318d5251342267c4d58607247a4cb448394930ffa303c4ce461faa4a031c0a586ed09ee18c44d0899f0c0e48f499689072926187c4ce87fd0c7f05c44d546318c62051c30f8a2c8c635494303814b0a0a1bb451f849f028a051c30f8a2b130218be91e911311ba57d4518461f8c92191431784bb0e2913de4cd8145028e0b8e171897e892f1dcc6274443894e27aa1bdc5d509ed0b8eaf08a1a857b0e5424b41718f8a185c22140e3818e289c0b880e3057a26a417180c706f6289a2f2c14714710dee52d8147181e28e2071c0e314b60b8e06386cb144d038e0a580c7144e05c44f98a4d05c626a40a380e285c754cc1f68a3914be18d42f28a1682e3031c51386cb14b626340638a27028a1d444d441258236004cac040e3875228e2063c0c7075205c407189a9024a05c407180c7029626349f78a5f07f622a4ad78a1713e61dbc20b927f12be223c34d8a0882e7034ca2e4171818e0ea4063814b02e205cc98589a705c626ac1bd851b8a8a2682171c17105c6031a1bdc49f2226269498589a70c0a16dc1fd87b70ed61fe49ab83fd0836125415b899482e705c4063817305c70b043ee83a50c92192c009864500220fec445959117b20dec17181a1043e26544c982010a362644aed81368a3705e414d90aa82e705c44b685c5018e052c4d587b70ed64b64a1f89a1134e0ff430387f9297d05c697780c7074a052c32486450c7e54641fd95af043e1c540b9947d17b20b0405381130e66080428d81e902e1146e15d83af0de629742a28a4e875f44dc883822d20650aee8989101045a40b20b9d5190c8a192406383fb2b5e1c5497780e30296024478594cf0b36029c1fd8649074a56bc10f95172a32191431f855b013a2f64089820105761b1c39181728577192c322863f0e5a1f2c28d929f005e0a6c4df89b9137a011c4db4173874a004c31f801105762f64a77813702ea044c0b3c3e520f104961d280130c96031c45482e30c32038c24f863f22264974069843d17b2059c017848701fe05cc3b38fd902490dee00980112a96546450c419f8b7a1ffc24f911300c6187ca958697024a0db40cf890b122e1e4c3cc87530eda284a0cfd4310dba2922092c44f132d031e31880c706f6052c092819f1e1a16f43ff8149028e26144b6812f273e241caa7898e833f049418b8631018e0dec24f87870ab2262c1bc80b9137e050c1d789a701be4e7c9d5879514ba0ff414f896b12ca22dca9e89dc824b18c4063837b033e3c341d28559142a262c7a783ff0ab60ebc0a189a70b8a127c25081252a2e297430987b31d3a166c9c143af8ff6049452e419f8c62031c1bd80e302961e1c0cf814912f9067e1ff83610eda16f43ff83a50026192c171860d093e191400881490172156c4c2819f074225bc28286070a8a04bc8d183f3219e3a9c483891303620ebc9b847879e1a031a3bec5d72a9a3f32318c0e306f618c452d80c71e1a1df2318c559018d057e4a38887127104960a19519134d03863fd800c818f4b641bd80e3029604940638a43148216f4236899f2a3229144b58963121e04bc51e40c7818e18c40a581250b7604bc483932d21e601b41bd80e301c2057c9ec877d82922632070c5bb025e241c442896b265a43cc03680e127b254640a4898e81c316ec0978907265a43cc0368149028e25b43be80e1132d1df624f911327b211b44d246318296031c092837b01c618c2372d13b230a089490646318a8e127c5268631120e1b740a48a4922262612318c88512d61104a8c8525828e2682063c0c71495144e2008d34818f038c0a5812506f6150c2828a5b097211b44d380c71e1601b429292fb12c225ac31840c794b6031c06f8a152a32281c5778a5c824b0dec07181250a261ffc3fd8631aa322972092c37b01c61b940a5837b024a0e943ff87fb1482269c52e82bf0b8212e452585050a8618c403889f12b06556450a8769019a292c4d3860d0022050c07a898b2aba01845b74631934e052c008852511ca210caf281430906120450a898b2b060e2c0458f7e824b18c41bd80e3024a1b9652d815f828e26a2092c63101c6) (q (ReplayFast.packedGroup 6 0x9c204bc2c1012e3a0a138c657000e158c7038017185a214c48186a30d4a1e3426684dd1d024ff4739409782b6006c73580011caa11e404b82710d1207640c28e07037a2f843798c1684e30d4c2cf85931cee1ebc3c78dbf19e5025e37685f70b3a14fc04b853682b70adc00d8e6b000239541388e6f08c217ec2fc85a104e6050470982751cfa167cabc813117421f8474141519c0e005c73181b7000e0d4c0ad81fd059a39e48f3822f10a2054440e802100950b3600b80070ac63a5c739865f02d2214440e805309b61c8c73a4151836e0d4c0ad8163109e212c44c887b06fa0a8c18b823702a1096626684dd095e39ca0d3c023009d006e0948e2101da04a41a995710035067e73b83530b3e164c74087ad0f1a2fe200dc01b1c0e026400380011caa006c7038e63036e2a040ef819f0fa239e41178a96803704a4710800706a6158c2d08593008a06f407781091596006c74090910ada2144739881d033e158c77b84cd00a5067e74083530b3e164c73b87ad0f1a2b3a00dc0070252388407781bd0036000472a87d11cf2479c428881d033e384c011804a833f15942b4803b002905fe0a481470bbe2cfa0bec0291d05001e17c82ff059e39aa000c35302ee000400382f905ce05fc3658e6b077e399a003c56304b2001c18d8e670ace0c5c40b4007800e0c74739801f10a2207442492f7034e0b340cf8e07004e531c0be867f1cfa18b470982430c6518b6703862d1ce518ce38f8e628c5b024402784db1ce9067e04c8e630c5a05f4015819e8c5b090c0cf42cd9cee19f497694c700560b3218ec8531206214440e81a70ac60c7473b94971dee381c2668017004e03c4028431d8ac619f435286a3099a1e349fe8e80859f04a47104007834e158c003856304b100062b1800104b3197c32d8e731d2e39e2000c00110ae212c2cf83530b4205dc1a8817f034e158c003cc2702ca007c00d8e731c423a5c40981291cd500062cf83530b4205dc1a8817f1cde0c740d38563000e20dc424800125da060c73b862d184e007c00b8e73292e381a000c1a70ac600040138c27185a381c32f8e77292e39ca0bfc2e719de399a003ce6f063a069c003817f298e0964166ce07033f023470940079cde0c742cf83530b4205dc1a881a70bf617e42fb8633105a399c16782cd000e05f420d84190fe2067c5c3482d8b3e0d4c2d0817706a233ba40bc56905bd00c62b285690061204e11982271cf120462c98a64900b04a400a8127015d152e288854a888311046dc47f58d96180a3f4c37517f11f9e26c8f168fcb16a43f685368fc718542ce85310c0511062208df08f8b114c5198458860f0c1cb0891d2860f584c18343cf8eee1dcc22d43cd879e0f3228dc1d70a35152e25484db117a239c2a545798ef615e23ccc33d050e3132318c38d05b912ce25993fd2c51110e06385570c621df44fa879b13e21e644f487fd018e128425185370dda27b4303844313e616f43118907110a051c8a4896b132a102c4f3863513c9110e4f6877d13ea1e6c4f8879913d21ff424f949b278627bc22192268f33031c25184a10a7202043cc46318f3627c406384a3094214e40408995028a18c42a489ec8f374ffc0634799875226523cac5ad1bf11e4e42a8cd48f0f105461b456b803e15aa016c609005910be21792c2827f10f409f430d86aa0c3232cc77f2c2d12a632c84a88eab0bd43aa43118c0e0c42365c5690d95083e112820e856b181c15a44278512109a3c0c32b1ba914ce2fb85328efb48940634751aa26031a36ec2bf29a11b2e2d095668d3718249d946498b6e254231fc06515cd18beae595cc8c3f104453445738d12077c2b98e0a8ad7197c64381528a3700d448244f788aa029c22e44ad9d2e35dc4e6428b851652c2107c23d00d6083a056c3c5015a4aca226d06f20ce1e2483642e385e60bdc85442a580fe085a0cfc6190c06168409d41258cb648c207ac2a525ca05fa071c7b90fe5033e0068a4a818f038c09280c701ea033c3c283a9146e547c30b951100a9049606387bf089a031c3df80f5019e1e1424f864b0286051c4c5911307f215ea071c6cb018f031c0cf812501ea289450d930b01c5067e06381251436051c07a4125875203d607a80c7024a067c9778a24833f1d4407a412581ea04940cf414b8eda032c47941258ea2031c09280cf02964fbc514876b1152406c50689e7016a287a0cfc0f5018e1d4450d82e3018e03d43a88a1b019e052c069925d1e160ff4036819f143a252ca8c8a28833f033c3c2877d033d1146379840f0fd104960678785018e1ffc0928a1b2a220e4e9e385ad2561049606787f9018e04f49f78a2881eb033c07a80c7133604940a541718c3e2672092c9a70a3618fc4d385bd0ff2511437189a10a0a181c9da812e81eb031c365899a81c7050c4bf40cf8726033c0638a2501c605c452e40e3819e038c51b80f504cd038e3ee80cf01ea269c0638a2501c6052c32486450022104425687812a3e11441fc856b024912b6009864b05be046c22f87dd0f7e547c1fc83d907ba116c13594ea88a311444f8808b0e2a386a228c777087e543c4ff838f1d4a26fc1b48a0687273bf407140f5818e038c0678efd0ea22892067c0e309ee03d43a880c7002228a4408897f08a2286c21e87f5271604fc0678389072601fc18f89b313ce) (ReplayFast.packedGroup 6 0x18967f4830b20dd17ee8ec8fdf061641822f6c75d0ec21b04a1540b38166421c110914081670894059434d8b42167c1a641d38bda074c7e845ed85ce0ba47d045dfa58247aa2e3c2291f8d15ce8b790f88acb02b430145539f6a3eac1178f9689fb4b0480343d587aa20a41ed44b18b7a19d223cc35b1789031653f80c517b911d654584a7151911c65fb8c01215a2cda1ebc5370a721bb403683d70fd5118e16e88270e8a554a230c14515610c6e41a831a874f102ca0e437d86aa171a10cd5912652086218ec8550f260c74209841f17110c7660a8b7a863717543b9934a86330a7c24242cf8e821e02166c59f24da3d4215bc5531e410a8e3ae874884eb05145564273844a08f495d820e84e341e4014425b8f821f0c4a08ab884b3007c10541e5a0de0ba482e415182a23c1a0ecd5f30029075e1b980b70ea63f9a0e9c2ff20a5073606b85ec838b4c245398b66830300ac33e8243030105460a890dc833f2f5408241838d1a132a0bec31f21c505a68d882e720fd058e127825721c1056e78f81b522f905460e090128283037c03f8140821315a45ab40f59f62031a077c281042d03165f38423165101460d880f080630ccc14394d4803b1a3c14481a0800f159c2b28c9280030004715800703d60004715800700624a8c74081511ce639dc2b1859f0b2605b409481e71c4239a43d6856d06061e346a44007800238ac0628e6902ca39dc0288e631c0e071c0008e2b00620314734800702da04a40ba92a324de073c710864f1d0239cc72a801d0cfa22ec35240c59c0e000471585a10b260d4c0be8e21021203bc0628e77033e001c9518ac506063a02062c001078238aa018ce6b0bf617e42b3856902b60f6c1ee82df062e0cf4195842b1caa01447318e6908ea06b40008e2b258239e411880c503d600c473b8e130cfa090c07a40c580a2398c73484750ac615a47038163018a388407782fb1585058e2d085930215056e73580511cc6159c2b4859f0b420b84733815b1cde118c1d3818302c639a41a682e50632342a0b1ce07000238ac0288e630ac6059473b819f038e001c604802f1af9056e2b3856905c2056c7338e6b000238ac2cf85a10306381c0b18e69069e0b940e281d3258d058e0008e2b258239e418b80511cc605941998e771caa071c3288007004e19f4a5992ec82b7159c2b482e11cce39ac0008e2b0ac6058c17282ef05e2056c7348e2102d23a020b1c5670ad20b847338183000238ac73581631cd207140b2c1e9258d058e0c18e07000238ac0288e630386058c963816482c739ac0288e630306000471592c11cf208c40e281d31caa0c6c0b141c59c0e014473180011c564b0473c82311cee001c62e819f8ac616742c993db09f9060e0288e631cd6000471592c11cf208c40f580311cee384c0c181cd1cd211d40e2819f03a2395433e8243063603d20cfc0511cc639dc0e280011c564bc40cf41cd800238ac2fc84b10fb1060e0008e2b05ca056c0f38e6882fb158c2b485a10b26042c0624169818a0e5ca1e41659cee01140008e2b0b3a164c9578e7309fa13745f7416385ca315a0adc0011c560bc49788e8080a3000471592a300a10546000926f1c5501460a880011c56167c2c98e8102b6068c0e681e103ca39547348e770f5a194c3c6926f1cee19f470380270b3a164c73984fd00321374353891f124e4bdc40e818300a20d64698415b800205b471541518002078c71540f18cfa54e200dc6570356006a01bc2ad0292014a00dc67d0d49001e2b182588003058c00d815b1cd63a0c0a880f10e96001c0008e690bf217dc2b385630b3a167c2c987d30e361c9c3928e7d1cea14dc73b87a70cf21e240b287e11cde1e0473387552602249469e84cd09b200dc73941659b8237c42a28e0082c703c43a580070bf2167c9ee87ee82b703c43a585f907be1f520a8c0f10e96001c0008e690bf212343ea40f1800e03c40ad80011cd23a0404b8e770ac619a42b387670f0a3a5c739808f0132384c70381c11bc903c67408007000239a42b385690b3a16842c9817d102639ac0948e21012e39dc07882e11cce0bcc04e80991cea13fc703810509be03ac56240f190260fe473540978ace158c33187a10ecd006e2c98624800f398c003801b1d021f4473c822f02f9006e73180011cd205f41178e790036068c0dd81a5037239dc72a8e070d12382c0c2803103b20ccc14a401b800e006c2b18e971ce600047348097005e158c5fa81290ada388204bc15b0cba001c0008e6902d2213c98085631d2e39cc2b381291c4215b43ac8d230e72399c741878108e239ba00dc5670ad20bd473383f905c1001e735822d02f900060008e55000e006c73580971cc611d411681b703ae058c427884b113221ec151823702ca384c1238e6f00061d5c2b98e0701e205420ecc5670aca198464841658d1239ac731847504b64bd418b81df06fa03c47034163812e398c0db801b1cd608b4003816302ca056c32d8e7883af025c73181b7000e006c735822d1cee195c0b2884b10f611d4156415b8ac6007c74b8e72812f025c73e801b0bf21c6c3eb4097812e075c376815b000239541a985f90b3e164c74187ef03b206143448e770f5e06fc3c78c3e83b3006c7358e8308f21bb42fc859f0fde381c0de82c1183d075e0008e5503b239dc0d181d70cf2)))) (q (q (ReplayFast.packedGroup 6 0x21a67b4903d047a409a433c227045a0c147d548658f964db4396868d0d16179a42bc5970b321a5242ad13704963dd2427c8430c9a062c348868f031e492422e812107b9213600c8de49087004432284a10946031c0d08557288120ee2518254851b0b041468165093120ce0b38290851b0b041468498902b0aec11190428f2344c4110917a88c349d42308a05230911869fd822320990a3604a828d0f760e243ea87a1267d0a3604a828d0f221ba438b846110264e5432686ad073d11864099395005e1ac423048138942128c29b80c6851b1e4437b809505821f6c3cb87310f420e7c0f983f728f250fc08980a1051a11723c8c09505821c8c3ed84990f421e441cf4797a0f21e5c4098223046240c2409d047045640823cbd079226a08ccabf47918e46155c06393950d62311a2c1c4a10946031c2ab85828d974b2436547438c861ab43b3473f8e061abc39946f7981e0fec21a86cbab121f5a25dc21b097608722c1c5830a6d1a0e2cb8d368b07220438486e10a7111861c4864c886b0b04a0243f787ee51d2219d285288e1f5a215c42b20be446c1109168885710ac87c822d204910ae113822320750ebe39886830e690e263dd875f0fa90cde6468cad1942152464b4275a0164034111901284cf099c85782212171099e1168227215509562508833018d08165dd87f91771059e38480c729e9043e409923916c2106c5df40e78d624db204ac3fb0129028e3658f98812b0b0404a943f086a4b64445849906a60cd4195833706660e241c280a302ce043c014875701ce00cc7088f552ba61d2c058883b0eca15dcabd820512ce2b62102c0a11222156c35341678582160c24c410f81460b0424c8389287e10d496c802919722d3c077c00d1949028e1608499070a0e24a1f8333065602542158433086a0ff496c888b042e160c07790791ea6028c087816705da339c2308c0c821f1d0c666916308c20a6c1199104814708143a18275163241e408784610536026c11980a31e4d08167a9907902ce0bb41338461075d03be160821725b203bc1028255075e205460683e5040210ec2d8c243215d0ebe2d8814515262a141d78a908b632cec5978b39075f1fe459a420582ba4aa41d7846119ce0f9483a902720263da4035820528f600aca4187170dee41ea230c29b1eca4084127900c875f05741d7829b2086188482643af82ba099c1f290750c4241fa133c46116b103be10b874325522194077410f909a2c62077cccd22c6346414d90f721563dcc87d81ab04ba40bc38b9106812b50fc3c88095085603bc0368433086a0ff496c888b0582099c1fd84991cca0244046833506560cdc1998389070a022c39f803d006616bc087874312221c5c4328ccd22c6353c6a086f3075d043e2d8888b09320e241c28e65018e043c4ac857712a63d5442a8843109e188467e8d010a8633e2087c49906a604ac7ec95d3021e1d2c42a8ee71086213c3108d0516c2341c55d876b01922b843cb4855902a188442a88570575099e5ec8557287e1e4404a842b01de10cc21a83fd25b2222c1608353090e0cd4195833706660e241c2808d04ce1d0c4328ccd22c6346414d90f701463c4a432cb19109a09d613a8b54909b0a6c10082bb0c42442a3a1ca8117ee051459542678e7e00cc160808d00fa01b496c874304ce20540ae884319fa2aec6828ce70b8a00549358ad907ca02bc68180b10ea6504a40acc0d187a2a3c59b8be307ca04443db80c904020eec9c481328e870b04046807d0aae21340918743102a188415d884f10af30441008be6902b205459d814515251d0e058861510aa3d543a587cb28c61f8c39985af0d2e16c42bb8743102b0574421905d206e413440a907e8e8715543a18e9d0f6e302a42ac6210ff2213c2aa484d8256574c08c8621109e15543fc884c909f0aec0ae8843208641d440a9056909b270c00a48439222057438b829b20924084128900c8cdb08848b94095886610d444582c10b0602540ba86670cda14ba04ac1752582199c4218735012a07ec0c6808a90874bcc963816f0e5a14bc31c863b0e291e463c8943f17b2160e24383850b051e46a1f842b086610d496c888b058200a45ec83fb06a60cd4195833706660e241c280330eae384439f86e9011a3b9c07395d31eaa02c4091874b0f96180c28585310b5e16c42bb883b1976320465c8791169d20ee41d814515562aa43a18aa490772d4c5a8874316991cfe1fd82c10fb61f5c39f87bd01221cd439893950d061c543638adb0ecd1dee0008ec304ae385a3a4c77b002a0b5c3a44839a21608bc8ac4837a06e1d1482647398fa21f3c39c48338aae14e239cc74926c115ce39c8572905b17642fa846518d6554a414c54916d5205e2ec929301ae119c97c9606902748e45c845738ae640ea3d6c201083643f233ac0d7246a061c1a8d5c306a202a49c640b3816619d23acd26f0eb11e4e3c98faf22520bdc88647938f263ee417491168f270c0c1758fac8eb34a8c707475598f21f442f647458442089485346758cea40fa39cd125204a089483446cb8aa608947d241e5abd207947d446a7a8961b1a33fc67f0d4e3efc179915c8d4f0bfc1738fbc8cff40eca4e8f988ceb461c11490fc8cbb0bac71b456582121592327c6ad08c918ce1858fbf04423eba316d0090c4b189418083031f51) (q (ReplayFast.packedGroup 6 0x3cc985864d071209542309483055a0b24194869f073e2f2c6ff82051aea35243c38d9c873f34ec6ca95d11add0ca619487f91a66363cae88d6a86532eac6b48ddf1a621e1c6c642c985921a7c6f68bcb1bf50b266b38d2f2ba2362a156c2ad059230946158bcb18690b263fc8554855b30bc6148bcb187108660488292800f0b049d882750dd20864ac8804d07f6225c1c8838705924fbc16084950862185c375839501e64c2c00392490e7a011e5a28766800f0e541c382c1092a0ab400380fd02020a3499789ca800f0b0424a8387072a0ab438c839125e60284488806d0a6a0954045846101aa2d1400385af01fe0ca45fb8bef17ea2fc45f9804717f10ca62aa84710c420c9c4338790864f205483a42ad8fda0a2639e878284eb01341fd88970fb60e4497882c104ea1cb402683fb092a1cd42ab87d70f7a225c1c38395018e0a24a3c871505060e443cb8254851b0404b0642898e5a1f6c31c86430e061bfc3b385cd07ee1f5c22e80d310c909d61fd87db009a225c1ca839101e64e54363818f968a1d0a0b9c30b22c9055670e8e3705ee393208ec2c1023a05cc38a414f8186081a079c04d01d3156c053cf0d012b018c2eb857f2a62563a026c3fb009a01ce96092a30fb50136160828d0dee02540c782552906053c0aa8289009a1ccc0398f65011a0a2c488407385821bdc0a78155012a0a340c7825529060a24026873320421e5c37486eb00da09d441d8499092a303c03986ff0e0613da039d36d0faa11941cf404d858238cc71786f720421e5c3758461012a15742ad85570e32024404d92a911da412424c84951eca3bac0bb904106a60ff403582570caa137400c80a7009a5644164404d8cf201346ee8b071ace375c3ef80e901e6148447a8891064d013602686a10ff22c2c0a28bac809b008c48f892710422074039814500990a2637b82c1029e05548108095051a063c12a87970dd61b8ca4182891dd60ab42a0855d0ab6155c38c809111da126424a8f6520820d4c1fe865509ba209428b42ad82aa053c146818f012a0ab412a4275846e093ca6b8274855b0b0437b903d102a520c3cb86eb05123bac156902108c24b6424a80a104ee18845f18a8f184a080407584fb181a3e64938891c85131bdc1609021207a1e5c375948308c2025422f809b011a4b6424c84950e66205441d8f650c420ef413a867d2522093c42d8be3120253d440083890f0a4cfa0aac14f051a0b0437b8095031e0954a41845f0512055404d808d092a1ccc7b183bd04ea03c60d8824301e1055614482c10dee0a3404a818f04aa520c3cb86eb029e0eac230845f1dd2071c194815504863d8c96c80911dd21e5c15d8621151e309407584fb1f2e3a5c25680c107a105560e3815486530a3416086f7012a063c12a94830512053c77481c70f2e1bac1d58275055e109c39984ad077a535c27d947f06521a0481444278dc6025416085410aba156c2ab8719093212541a983fd0a2d0a2616086f7051a02540c7825529061e5c375814f0756117c11184271de2071c2ff8275108e15742ad80911512309424a88690511211e15782c10e660ef4a6b84ad28fe0ca483884fb0d0330a43408bfe8bff071c11c8155a61a0552213c2c12906117c04d808d0932125439988691ed2109c13a947b01e34c3407843ab899a23b41d5822320e6136426e907501363bc21d5d02b09b2137415d809b1dd1053e37b82c1012a0a340c782550f2e1baca41814f045a08841d584cd11da44bc26c84dd0576026c78a43ab812a0a340c78255029e088411682c10dee520c2ff855b0e660eac0dd86570036247c97b80f11eea023478a8843802e009a2ffc28d05821bdc04a818f04aa520c0a781bb044208b432b87970dd623b4544912f003e17fc399884304ce009c00d8f15123e023497b80f11ee9210e5ff83bd29ae51fc194912d18521a062118b328bff0b042ae87190122309442a84950513029c0a28b32829f0a3416086f7012a063c12a94830cae1e5c37586e30512053c12c80170bfe15042ae855b0aae1c644768499092a0d4c1fe868109ba009c28b4681a2f2089c87f4517984a308c5448c2117fe141430380cb0a2e234c5e3832728921da49248c288bff0b0437b8095051a063c12a814f04b2005ca4182890cae1e5c3758733055a009c1d5c267077a50fa156c4cd09be1374476918a804f009c33e9468829f025437b82c129060a2432b87970dd6118422f809b011a126424a8733084e099c33e82ad05763dcc31083ab0d4a352c493884711d21534038814e8757133426c88ed21fd0ab632b82271f021e4441284cd09b223b48bc4289858206ac0e0826704b2026c70a849505121cca12ccf1f044e3c4a12ac2c100521d5c12c82ad232a06ac0e090bf04aa3ca2156c2c1037606e40d28f5d04aa43d212cc2c1214641340e381b11dfe407c12ac09b006a125400e8732831f0b0414686f7012a117c0d18897005e04dc1c48c0f05ba0954060818f00523d549388259206e41fc826905d055a0eac96f42598bfe0bb48c2920b04b247fa2ffd167238e46fc12cc65704b1063e04a8897005e0e24a1f82c10dee1e5c2ff884326c2063c56c45ff858207e4163c08d107624da12ac095051a225c0178389181e0b74a1f86f7058251bc1d9812b0fae0b1c2ff86e9109e07e404682550d01) (ReplayFast.packedGroup 6 0x22b620995fa91373b2476348998c2e57b2283c02b0a0d1cf640995f889c716cc2714417882e4e1a0e6c1cd2b4517163b99196829717140a545898e7a162244bc6571a95225612b94cc91271f24974446d88be11b2446c36d06f2299a443c3d109fd0d861b0836d16c91d3e379874f08a121e63fe8da2833f4d440cf44e789ce139628284e4833f034c0cf477dac021c9c3be478b8942128c238425b84b61e2a43bc20119710dfe1bf8184906b13e42ec9521106921ae1b58d0e90d30efc0b54847818e155c409426582ce0992272c54309c918a642386288fdb1afc3f6486588ae35648fb485b842249b2427c70527c5161e37985872c5514e629c80c6908f0d7c1ba8c00904b1ab439948219b42341c1008cba895716d42a184aa902f2dd41b58a78902b031c4e74801894e47fa306c60d1ff91fb6031855b2c4d1fa635f8063275d1f7e207841116c1102e20584111705188e3118c0106d2343a3c8cd7b187a05e468347898b3616b43d3454f8d7e17542a74783871a31e2346c6bf0baa4e7427f87330eba1a3429d473d881e1014673473b881e1bcc22889f929491bde65d869d854230f2345c0812c110e0e142834e8217035402b810a80170e0c00546818972150c9be4469a3ee11a48ea446b9f023b9487d40d1871e031c2ec87730c2e1afc3d0846b1a5a159c16d80a5801e0344052467d959a0d5456e462995ba0d74547462386ba0d545fb461d9f9605ac8b346019bf61fec6fe45ff830e0e2c03082b103f515462eb80630aa115ee2ab8b8e8a7f130438a453581064a9c14a40b58ede02d2290c5fd0fa90f5e08887b7083a0f5a28bd44727c513e61c787772aa5109e92086c1072a17642fa84f887e7109c1f987f91b8913e630e8816899f08a48cc44898bd214aa23ac26d08c111c629f80c6886325540d944278ffa0fce6e387ff1bfd08160038db307e62ebc2388d91040a37ac20292d91bce292421380df1e1601b42188b0f2b524f9cad28dcf2c6237844a58de88863001c2184427800e36cc1f98baf25b2109c6f34471800e36cc96c8de707e62ebc31a8427840a29245898149161d08162138471161e497408b80d314921ee445293e728da527c9b48805040a040c323878088e34fbc218d2d91bce05246d94427975e0fcc0038db2841b0e0410643f7872e1a721f9c1471bce050c9858b0e877b11d45444347a3760f3205ec345068e02f21d9d1bb119d0eae8b4905f034a432a1cfc70109f10e468028f611f9209cc7dc43879e8a41fc0e0920a855b11943ed4219855a063a07cc0811076155c10c40f38aaa03cc07c43439fe258cc69287f91a4d0ca6194836b06aa2a0a194cbfd06b22a1a193d4d7055e24a2164cfdf20c20bcc8cf42bb9f7e45cc17b915c855b18bc1b58369152109d613a87ff0ffa342213acd070ff6341210cc081002a5184a9d84ce840b18642b480d90c06508409c418f8c5e2b3c3f48d2681ff03fc3fc8db71b5a03ec6e240ff9b5e371c6dc80fb8a922f2a07ccc1d18361fe460f40f38ffe1fec61e404d9b1236143fc8d86800f013407983fb112e0e441ca82750dd64bcc00393910d8e190c34392970592063c07d8fd901f203fc2f38e0f0af503ee1fd804d0582125413a80070e4653dc16480f3112e0e541c886eb0d8e4bcc1568029031e24741448717272249241c3930b040a03ec10c839e81f70b041fd804d112e0e1c1c8800704ea1c8c07d8495055a4c2c1ca871701e61bac9c892490d8e063c48e80a1252e190c409848908ba01ec124857b0f520eca133c267034a06a412c42ad8592013416083fb092a09d400394f7112e0e1c1c8839501e61bac36392f307fa0d4c98584610eae063c1568f5505750b260268275000e0fec44b8395072203cc37586c70c860e1c60782dc831f1bac0c740fb800e01341fd8897072a0e4407982750dd61b1c3438643272203f407d81010bce4cbc2bd42bb8052318c62f8c5d18ae1524303869f0eda0fca156c0290eae329c6328c75193a32e43038f5503ea16ec2a482c316a2188c0668907178e0c94190873b02f256444e2427790ce460c110913884ab3e64184904a843334c42a48d4c840b2fdc5fc87f917f5011ea9f8edc800f0fec0268897000e1f5402380ff0765011e1fd80070faa013444b804701fa0eca023c3fb000e1f543dc891d009a225c1c382c1092a011c2ab956d0142020422e404787f6001c3ea87bb04ea031c9b0804d000e03cc13a86eb11da09241fd8897070e0b0448e87d50f760b743dc86010bf20e44979849529ee095473283952616011c488838301f20eca023d2f32906118473280470e660a24345868d057616bc07c8fd8808f4bcc37185410e32024402380f9055a3f643c48bf8808f0e0c09c821908b9001e13a804d07f6225c375839501e6001c3218046800f09d402683fb112e1bac1ca80f3000e011a08ed1dd2225001e102804d058203cc1fd889704ea1bac374839125e6001c38c82770e1212541c3864b023a18a215dcbf717de15245f8428985760c9c113879084ef0e1c1ca828907220b0424a871504ee0a0c050825500ae03f407d81011cca132c99789cb0b5d081613a83fb05821254a7b82c10e6601341648c0f04090b2604893d8840b0b043998557018e1504003804d07f6225c1c382750dd21bac1a1874b07224bcc371839506a6))) (q (ReplayFast.packedGroup 6 0x14487141ad9ac22bec60d836310b905f651b8859012a12420b4c10f057246140b4817d087e11bc8fb417d82d2043c15c8477021e0ae40b4817d2666046c12181c3035a03343b7890d00aa21640308a5b1bda37ecab680951bea376c14fc5b50871090e1a9933302362efc5de840b280e47dca2b8bb1134e216404a8bb716e64ad45d4417d873611da0b4c1691739043e087829f04860c641e783450d8a1ae43c193f70b964ff40be4375993632942538cb2868b108c1a2918508ee24a41c78e60868b3adc75d84f723aa229c1c183750842172c08687af0e3e588c1a282848843050c210437597c60dd455d4383914e176406b924108ce236c99d85af12ce0e0c394871f0152024c3ca84ca89ef0e3c0a194e3151e55a4566449da3aa229c24e8afb06de349224ec859092312bc4994423800623c4692431984860a7c0b48319057e11dc1c5890c863324940b4846d197255a46a6429f821e2ec45b08b9d08460a7c5de8491169e2cdcab48b72853f0a7c59b82bf230a0a745a7429f87022efc1fe829f06ee0c648c291d511620ccc44290e32292094412e913b288a1bd47c74423934e043c2b0845a85a735b43158d668487043c22d81ed8ea215820f4c801184905f68ff87630286054e6da8dc3094e36aa09fc83d1b96108c6b0410fa3ee043c09f8381093a201c6e5413f85a64d340b493c51b95043e5b08b9d093a101c1c08b8281bb4b640878117114a03749ad901b00fe0504309883b11c10376087813f01ba037cad293ab1e16054c8c284770666148c36e8091042e481419b846125821b920a9c0df09ed0376087813f08be22940f6875101ba054c047918508ee07a447f8243227605f431f4243a4b2511c9f1839c83d3117c1cc4153821e04fc08b812d01ca21640a6884525561ed48c284770a46068c1218061095e3d148ff87c11202137414e920b02a607a483f47b581a613de08b90bc81bb1d4445293d9299e13dc15f87b5230a037431fcad9095e241227bc45f0c5104fe09f80df11524e7cad28f0b19e2372c6c28dbd0de6483c98388df227504fe09f81ed058251f48c284f702fa0374152913a827f22943a8813f0c7e07bc45988ff8ab62b64750463f887a51f209fc8a51e1604fc2cd85ab19e207bc6b0863f11fe306a314c62910b9241648091fe81bb3e3c06e8f0a9087195c4214243899a068c07280670f823d1206ec0dd0496090c907801d21c5240667e8cf9094e340a47fc199270122ce6b08cf129aa4e0460d4865ab8e482a42ec39923a91f06a82814c80ef217403b46b593162b64210c4af0ec647fa209ca5d0f8107be6da8a371b562b64257891283db11548fb858908261084678401b834607bc0f681e103aa482c7a2907f21c6195c91886b500351f066f78ad9095e249c8ff44139b4235ec2098d06821f001c087476396222bc458344918d8a0e3435c8c791752172c9fe8900838737bc0068e00835b35b40068d7882d336d40068dc8821f4b644598491021e1f0415c918502d22194aca91f7035a050c23b838d12522a3a0d6c7c110ca56548fb9185035a1b141c6876318f106b63bb8c1b1252475445381c3035a24b2432d185173a11dc237838d23ee24a459b41698eee13e41c7846727ee4be497891d508ee05a469247c190ca24645ce449191661dccaac849111663adc75d89050f8223fca5449339b6a244c6d5492d9e8a438c01a806892530ccc3ef90e291ff196489d88df02862c54a7148df99e2080400147c18ee631042ec84f901ae0e3c23392f90705124645984912b0636ec3e088fe89232e444828b6109222d3a459c8b300aa177452d948d012a247425791fe916722cc0878b9d177e2ef45c88865080a25ac3b591f712be259448b88b711be11dc195892914ee56d43a5954516e5237e14c82b3090a0ddc59b48b391be015452d81591165237e4d3815917222ef45ce890516c210048fb892914ee0de48ea833321c624b415f88df230924b65ce8bbd14ee0de41d191d492532ec44d3948d176e24a45d484af100124a64d380958ab60252493cdfd094e3772492d3590aa91f7e0d881a5035e482c3ef907e920320045db48b3920210cc00688b3227524766f68dfb094e376a48cc4571cbe47da3b1cdab1b6a1d8c9fe89139002370a486c0550bb905f611c823d047e05f2108c2110c05241618e845323ed124632c8490920310cc43b913a91ff2dcc5c88b8305ba26c2459c8b3194921de6cf88771a0923ee5388a75094e29ba2e3d2dd261d154eaca8b9c821f116408791f68147028c2a982210b8d23e602a8a6c91e7536c5cc47d9a4b61f64ac4879691e355a460d48eb835e407a473cd1f094e3472472c3732911237e1218239048a3e3c89d9307241d108620d84211aad1f7e0f58f44893b12743ef8bbe831b06340fc448989120eea0bed20f02fa3e3a467d36f12d5232e0638081107522ce67e82011b25027e459809f2479230e207840516b122fe3a58ab286330ddc18c450784ba141a20bc7b7082d17de2fb961a8f2b204ca96421988be08623a1c6390e850f4e1e995888a9700642a545a18b421e5245ec1b5298922ee0038af68897001c4e042a38ee20a8a0a0c44b028112a600c84a88a6717c429945d7a7ca1be437f9577018e119218ac5d7062914563048514915f1824afa45278c2e149a08ac4150229) (q (ReplayFast.packedGroup 6 0x70e13a8ed4837346b483a82f31fdd06dea308f0a834f069c7ba82391edd031606291f0834f08f42d8417d83ee1a3c6894169aa22297451b87fb14b505362cf85f90fdd04560668114806f01cc01b413d838e06bc86e41218b2e1e9a03bc855047e08f47c64075845e481a037c06f1de2071c83b406f837606e479f405b875a06e40d28f06805700aca22821e80a71284238401989ba0062028c5012b11013e24182aa806f006c092827080571b7c3eb4023804601d2012c28107b1007e330826d006a382c00f8021a5920484490401f83be4e1200dc0250036008404c801e80434b048c2801f0c3641fc04d808d1f1e0084266806500561c5c90581bb009e11843ab402b8e66204c02d907f230a3adc75d84ed09ea00ac0db81a523aa438c97e960b01b616ba010c01f011a3e3c04d920520fe461430d89cd23fe00dc38b920b03761364027913b08c208f4010404f84da0f0c11b889721c500de399881320fe461401581a3036e06948ea90e3006a382c00a806924d60cb407e95728057483c0468f8f0056461489d846125ad00ae3309205011a3e3c907851f230a092c409826d0dae4b2440584bb023624c49bc89210c9e24ac705890d21c652ec0158076804350e44258240803f4b0400f8f4520fe005c0109205006e482c1c384df0cae023c7c78023009e207c48186a50cf21c6c90740378e4a007a010c727003f4b0400f4019803219540d394672985007e75b8ebb006e007c01084fb093e3a5c33584ad0b56130426183d124d64e5cadf92eb015e1d043264021803e482c7a2907f002e00dc90284df230a06e432b802721c627348ff802100a23e3c2c78460803f41fc8c28f451d761984029801f08c209b436b92c902361abc2c184bf0765014e01b907f1e8a3adc75d929723fe0144230826d2592046c3df8603170a46ea028c65f240a04f48c281b9002e186c4e883371192082c0a38b46806f02447c78723241600842ad89cc804341fc32b8f45004646140dc801723fe571c0d38d1b1032207c23092f712060144a6190e30786483a00fc1b90d861d5a00dc01b0132006c00f809b03d61cd200fd1850036483475b8ebb20fe08bc00f81a3036e06ec0d291d52416438ca4580351c164bf48ff832d0672026c9028511235e01a407e86c8803f48348c2907f045e196c00d809b0eae1cd48c2948b03e647fc00f80368037006c0108053034605b2029c75b1e8a4834029809d09f6127c9ed85c900de2b62029c09d011e48147c7802300a5008600d8f45230a00840d181c7258e482a010c0210dca0496a2286ca80a720ac09e91ff003252ac254402187821cd48c2920d241602447c794ad04e6438c89d83c30e59006e7a2920d004a41fc00d91850042005c11781b9024a214440e84cd0cb6053402940219e8a483483f80250036461411781b9024a212c43d8851103a005c0108169241605f4ae381a7038505f6906907f230a08bc0dc8125109621ec42492c502fa44ec10781c381223e3a0bec8ed0c7646141538237043505a6012907f230a06e4906822f024a214440e884b10f6008438e8591241d05360a4820a806f11dc1054021a30a481409e8036803741fc7a2920d1d6e3aec00d8229227600840d4814c8043483483f801b045244ec7a28021099a08a489d826f241e005c75b8ebb011e3e3c011804f10324bdca5d814da1c609a40864021804209bc2a0814d23fe4a5c395414d827a483428882bf1841006e00d8021813a481200dd07f1e8a3adc75d8541029a47fc00d81a3070e06a40de929709e213ac87191d52ac21a242d092a506760ae4a43401b8cb63d1400b812510a2214c40e890302d218e4332866f2416484426f88bd0d4a365c02790e30cf24754010920f003635120b4cf4511da13340278023011e3e3a0a6d07f0cb63d1426d8511095215ac4078387125e1b9c38f920e827b137c26d920b252e47fa087c32d0731009696c802481bb194442f4095911a205a025d5351e2d009606e8095114a18d495e80250332438c025813d0197358467881791835012e95e811b0096032c29191848197034c85e404b88be18d43144025812a03741c988cb0c6a2294096811b1d6a3ae40d182bf085e461447f81ef082611dc23f80cb01ca21640308397029a12bc7a2884523fe00643e0881b05a624742e095c709a6012c3b780251299032e31a92bd0726232c15f9185114a10bc47f81ef08de47dc0b484130d6a032c08741698aae2322087d261053a31ca065c76f0196043c67e8d0119f22b6414f8d02821f0a746528cad0e9e326a04ac0dd000e043c99982b9230a05a40be8095087e47dc234838d0386104437b41c3966e0a845a7409582fa05a40878095038504fe33e835f10d5025604a83b7035a050c4c582b90842156c0328ae90d190256999813f23ee18a408d8859048626fc6158c35012a12bc0f442438236216415c918505421f7c8718287267212bc1ba91fe83870ae48c28b4f05422cdc0d683b716e62e0c53b835f23aa269c08d8eb71d762edc05b8ff312b248ec3df8931112656043ce87a308ca135ca2841ad80c20e5c9ea93f682fb05a4087817d035a306c35c859b1d1906b63bb843f02360ae48c2849d0fbe438c196941882fb046c15c817d0f0a461411b81ad03461b04155920b10fa0fbc40486a9099a07bc03d81891f1e) (ReplayFast.packedGroup 6 0xa436887170082001c38c8e970172546c96081fd290610ac14480610f1e1f9a0a8c02104fe00dc38b883b03a205440fe41d1806e008438c81d1014106ee1a38014834f115c14a413d83b60282045c5970b525252020c4650365008602080210e0e00dc38b871b0412022c979826d011a06ec0d38be306c6001c2418be08117082402080210e0a1c1c01b87190e2e1c6c979826d011604f40149483051252dc3108483185630c485c903d1e3e150c421408b86ce01040108707006e09b410492f30e361c5c09e87050e32125421e808b007a12b427d802905120d143108c2486cf008401b871b0e320282104c04100421c1c01b87190e3609b4104808d00ca069c20580290512188434c849b19f1082638b871b04110d1e08c860286732bec1b38d60815702ac16d42d98baa53ea151c7cb1021082696081f880a7480479e84dd23f101060038053011a008410480370052014c44092c10e361c5c09e87190da2520c14481f901e6097c4e68041052f304c61487fd18490826029808d08160822140c05b094e0fcc0a94209806e008438d8717027a1c2406387030da207e407981ef8dd6058a029c037258200dc010871900b2014a0f4c221225d016625084a30a71014e01b80210e2e1c6c02981f90e32016413680290512069c0e1842d1d2e01943108cf11202120c8bc4059806e1bac01087170e36014c38181e90506059c375936d03f20164964801502360b641ec41e9804200dc38b871b00a607e40a8c03700521c6c73287030e121bac368936d28a224da029c021006e1c5c38d81bb00a609b438480c7006e1bac36880f30e06058a029c03700421c5c38d81bb0dd603cc36881a706321c2438180c702c5008601b815100420fbc07184a300a60a0413640e7823658b2010c0372582008202dc33908821fec3fe8dec8043039c01081e9006e016c01080e7037600dc0a880f30dae1bac4238f510e66155c964826d01221efc14b83cb05464d8434a859d0b460d1a073c03702a2021e15c826c804300dc96080370042016e21a8150804b120c043402180b6009401b815102d2039c0f986b10d864d841c4806100b200dca45872502d2198434b86e3259209b4046802112624de43a580b1068607bc241833901fe37246e18d61280e0d6c10441efa2f245a41b188e50ec5039e01b872502d200940a880e701e5056e973839f0d8d039e964826d011a4af414b843f26f224ac1d085dd12360eaa012c02500b7054401b86d70e46204c33081ee804b00dc3928025280a0542012c03702d21c8c392805b01e61ac4073803702a205a49b092c904da4de409189310e820094050413d82b642e40ad813d1e0d102e9608036847f14dc3f284c51189054601b92c102a2102c11f86c103d307a4399424581361cca11fc007108e091411f44139b56150c6de4251908e09161f78036847f102c0a880370052104c048808d0e660a243618621139a10840e18251047e0a746d584db21b209148fe4421806e00a42058413012205443998e650dd2211c2104423a8a20052210c083139e039ca284413834e0a4c0e1440b857e0542090c1210d290f463ae9298879f1df40e14151800e05421e1ce3f1d16088400042678cd218da0a8c1510786099c42380370dd21bac1e893e50632069c04883cf0e650f4607993190705099e01b815103761c8c409866107861ba413381a707a20fbe644924887a3204c0f781c284a342e487d825123010f0e0a8803705260f0c42380910e661984374961f079f03cc0f7c6ad0c9e2a720ddc1bb217251ec8be405b83de016c85c43c382a20a4c133c029011a07bc133901282a3023c0a8416388ca2a720a8c163057200dc0a8877d0631054601b8725013205421d9c7cb0f4d01de03b846a80df01bc81e8f1f038245f21d8c41b1b9506fe0df833304790eb63108274834f069c21d4383a49203ca0adc15b036206bc79f4375aae62f521b1c09b0c4245ea0f7c05b03de40f219ccdb91b6a1fe46db425f8baa589c39b853e8083010419c423f9e2a08fc7a1423d847a48247c4825f23e50d1602091fb0673137c79d41c9a972010626c84db1e7d00de00d803700820722155c473026218845ce4275a40241d40e08f3c80831f6c95182c1057e0102121c20b20a20ba47cf420b85ce0bfc7e7404184de1f5c36c85fd28f21f6c1d8871f0e4200a410782b90132023c095862124e213ec105868f0e2a01040ce420b8486082c0a88319184a589412784df1e29072601b82c10391083e1079202839300dc15f827481cf4e5407341bf837e41dc77881c920bd06fe15581bd037e3cfa18ccbe117ce1ff45f142d38c5e08641b78afc855747440e08f30854f482489982571f1109d601b801b0fae1eec3de9479288a1f6c365809d0572211c047872b272a39fc0b1864f038509ce8969071045247d2138c5d9073108f611e81c11e863b6c12f8f38847b41ec7b4825f20e1054611e815084d34b4c0cd425d9dea511c3f9424b892e145a105c20b21bd08f611e81ab036a3bc2121cf8b1ed208a47ba42419e2a3d0c12b8eda847f0944783423da0ee3cfc0d490dc82c7058c87090af04ae3dba0b1c23d02c609447c6423da26e09747ba420fa26208a483a420ba02608a485741f7909a3c7a0f7c1a91e3d07a604d81f8837706ec0d281b120ed06ee80981bb21b9))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc1a4424d853640fc810824d20190d4635d88328693035c1a88348870b3534aeb8b728707020c40a42e5962e01c455d41c780be071c17d82e51f3506f68308f33035206f21b3c5f90be6512c9b64363891e109a178c2f122b90d7608d83da868f171c10f43458d6636c219cc0b126a50c9e2ec92f103661eac0f593d4863f181c3028204863305aca1482da85b3002490541158f6e1dbc08a41a5834a0b64af388ea85f31c8c48841a585b23bfc0d28f1085b33ca4af3904c85a7066c0cc86432669097e936825e81a317642eb87732aee203406887a6859b3444a768680857b0e3c9ef42a78d961182151c6bf17190a5ead280d901f10a2e1dc83d4850f35943fc8d62850b2bf43fc8afe83930ae40e4409f8a86027a140cf4f067109fe0d182d28097117c025405980b2202a13ecb7d163d01dea2a8076841715a41a341c785f2082a00cc1c7003109d62f885f684cb026c0468059036d034635680d084bb1e2c49040a58ad20292013c1b5004d096e1c5867484a31694166424b860218ca0d8c10910b506063258748811306c40c040858112031c04242458f92323a120c0092309011e3e886eb0dd2011a11ec5ad2c3a1fc20c5c65908a6062a11bc54126f902f615080bc81c71ee43e280e28413098cb1f852883fb0b04213845d057907deab6857b2b1a020c3848061254e0abc14941efab1a55b42638068837f051c0df41df8d1e1cca0eec149028a2e82027c405009d074637992cd2949072638485350af500c67858031299d06fe0a48a6a837b433480a81bd1e1106ee2b185cb0509069e92c824a832b4b642ee419180e2098a04fc4a70b6a12e404f418ba4b209720c4d3fd1dee06ca0c2c4a715e505f62a1860d11a649920b1c1291f9500de6ac803682b71edc1dd4151a54e09ec3fa41198e223faa062c411118502f61ae848480ef2c7c91f406f91f22bf2027c41d08362d6a020cb312996301a01dc07f036d00de01b8e5d1ac900de30f94c116f500c606f8454804b04a40814021915e237200fc0b12b89002e2d5800a8037006c004c009011e007c0468008803f00840128009003e00ec602828b00ed007e010801f032600dc01292f3001209f4145803b0dd21bac0148e650786020c423850b0081007e01b802525e60084004828704fa00c4145803b269e52f431c86450d2201bc12d8383085a3a5c014801f05b20a5a018c0210012009424c803109290096004808d0012102c01b8021009e03142c7809100761bac01483c31cca00940ee87330d1e0c7c29981190f7202f208cc16900834db40dd40258816002401b8021009e03142c7809100520a2431086e90dd607f401286890e2e1b0c51b864d04a24a5c0208389050205f2062c091093207741c2831f0e6502f63bf95aa809f002404686c100420024027838d063e01da029c34500a501de0488732809f00dc360935e8083376c6ee87fb1b5500d60c981a6803f007ca4184dd02f9007e0e88f1e801300dc02092f3003e027404c8059006a09b4392871b058200241e78189054e09040e0838319120722004c01f006e1c6c04e805907de007c16080370e360084020809d013200d4392826d25e610b474b84fb001249040278275075a06fc03b404f82320a9c12080bd09ba0ef461281491825002627d805903320c9c01f8009036e013c13a83ad047a01de1a28cf8809f13ec0c580c4806b0ae400fc03700824bcc41d8035003e09b403b804f0e66026c03783ef0233001c18c404f8082007c01080370e461a240c2401f806a20ec01b804125e6007c0278733013601bc1f781c8809f008401b8723009e560c0ef404f803e00dc3308041006a056c39180210d1220ec97981c9000e1ba49b6802903be06441a1815d1c82108a00fc035107600dc0208021003e1ccc2ab804f0dd61ba47a881630a1653740ca811902561ea40a88193073105460a881b2809f00dc02092f3006a1ccc04d806f0ab627343c28237092a53dc0149483009e05f200fc035107600dc02080210d7e07bc0c88209003e0a540348333250107be39181df9c16028201ac037008200843478719006a06160c280a08393001c07940358392008413f87070e1200dc38b868f0da220ec02092f30dd6001c9b6802901e6399403780350845072601080370d1e1b4441d81ee83170c640e480bc831341ec7b48257204d010615f8040817b02f48fe415185461eba05ecf8704ae44ba020c0410042077c0ee87330ab600dc4e680070aae20ec37583ef017a09b496491bb031609ec13292bd0ace0e240c481f702a253ac12241f7a3fa3e1c8bc91ef09061f84a784189806e09b4010818b25921ba42328930817b00dc010883b00820fbc37486eb03be0774399855b139a001c014855703b6073c0d18077290639940be804f0f0a070c0c4818b26da108a027c0bd120621fc02781f71f010916a8e92c883bf0104010836303be09121b1c03726be00dc104c723014107a620985490a8a369a0e8cf1504423bc20bed07303d245e20a8c153050204f66d787f91b5902f632a86a90d46137433c8f428083008401b8719027a00dc0a880210e0a1c1c30b87170d1e1b4441d86eb153e4d8402093f10ace4b0474b817d03fa02e405e80610bb50546010803702a24a0c30a87170d1e1b4441d800726c201042b381c3021a1a3c41d93610712) (q (ReplayFast.packedGroup 6 0x1d4446581a1131603bc51b41a18342004425080c72b1a110c3a888cb0aae185424f81d92a1e444c077845b141e28b4a7c85492426107c4ce41d98022001c4c041a180221284063958d0ea2232ca928a2b1482267c0778145130500464659525002229040a3899e80231d44465801114ba051c4d5401183ea117c25080c72b1a110c20780110342232c29241a188be07d425080c72b1a110c20780110ffa16ec42386ed1196185415a8549028e514c4b6876f2a1e2662010c5bb2875004630784a1018e563422188470dda1d4446585570c2a127c00986450022262c4d3950f2226076450a80210342116c52c8a4b019a1fac2af84a70b6a258c872921311ea05e426a8e891e8d07d646585d083b31edc07a8a2482ff13647a5411384664132060c29d000500e681c904b05ee3e62017c3ab0dca442c1159198805311f40044021942a1dbc52e401d803a2d64674841119c9007600e840d29a500765ca840f17110036201840116c5000e0068039003a000c1dd8a62800700e400e83b900420f0c9f2817f001a00a40a28149077a000c1fd90552652222ca3c959107060c641e8866924b22d0c5a086d1167a19341628359005d008601c801d077205fc006802900424154994947f0e960ff444580c1028a2d045a192451082508a060c039003a0ee4010888b20aa1d2c994817f001a00a454c8a63075a2a6a010c01d00720034014800300aa53a200ec03902fe0034014812d02264e7c1de93ef0006052454c8355004202c400e8aa9073a1a4c0fa80c10516235c4348a9b058a46aa010c12d077a5184010401d822605fc9cf8029007200349f7800302922a642248a9b058a4d6c9f29259114a22ac00e8a9506aa02c40b59119235643241cc8239057e187201cc00d000e000c0a383bd079602fc01c811703b100e61e5800d000e000c0a3803916a60a345a883d58f7204a41e7c5d70fa90a36014800d0796030c0fa80b102fe4d4c2a08753000e000c0a380a705190f2e1e79379001a001c001814702fe00e43a5954903ea1d4c1e58b5316a21714233925e879f54c40fa800d000e000c0a383bd07960f3cacc8b46879f0f2c00680070006051c014831116910f2e00680070006051c1de80d300410ee601c9437001905fe0bf83b8878750d4006417f82fe00321dec03913c254644c94389894a15c42b780b10e9604ac74b936a87071ee43784363a5464b2a060c117071204ac4ba80c1116900e601c83b8866f16f47bb4039801a05240a3803903ea1f74a98833685174de407a80c3018222d453140398fba044c01c828b000e000ca74800c851b2d241888b4680730a34145800700060034302803913264de40588b3f2b8a2d44189803905160a349bc80070fba264c3df84e1017e02c41fc811b001a00a4495801502c22d243a6838327424afc1ec8b4704f65592146c039000e000c1b1828d051600342d9802916a225ac4af891703fa2cfa1b1c28b00722d0a146c28b000e000c3ee800d02920a345a189c915361ec49f38466851b001c001800d02920a2c3ee828d066f044c531428d851600e44c98b3f051a2d04189c38f25010a36003800307c210143db828b0fba00a418b88830ede0d54162841708ae25744af896112ca22b42f5889d111e4bec45b8b3d076a4934190848503fe16340bb8299051e0a4403680830dda14ac5a5428b800e000c0a3800c83fb1dac5eb415f8f6e1dbc0af41898852033408881330a3a23d20afc0cd0222476c1eb40ef9fc20fd40fe40398fba044a006d2d9001900be8d5868f005e0c4c3ab400d801a00e45a794e3077100e601c939f022500e608988a513ba03bc00a85691e16045c01c8773113103be4ee88d70b3600e40068113087a175c6764039997200e45a7802901dd00e601c80b1114a003455389dd0052318c0c49397022607d49f7939f25621d4c0018c731902057c922418993ba518201cc9dd28c22774010d5a5022e229430c811326f21ee49cf812b08464c44402400d93ba0034ad493d9291a329464d806d010207d465683370a0a0084272400d93ba003401c8cb90bb2062409493d2831300341fc8063193654c40fa8ca5094e318c1458c7300c21d5c1ab8039197200341ef8b4f005232041b18111082e0b1465d88ab27ca185c3b984531d3e0624387871305190a2e01c8cb90ce2003201cc00d169e00a41fd8054801b2d3c1de80bf18c627740148123002a32945ea80d5001a32e4ac288d111b6000c0b6875718e600e465d830d19021efc0b0874d07b24afc135827b0349058622d828a80730ef405f89dd17aa00a4652800d1972236c639801501aa23443ab958500064a0430b877302c201eca6a808f0072314429181791cb105860148ca5001a32e41de8b5f13ba00a4652800d197202fc5ea88db18e6005406a88d10eae17646288179078632b403881611ee10f0e06a87730bb2131c2f3884e877b27740148ca5001a32e42ec93d313ba50a45ea436398c63204014839507f60d8c18c8073092631ca0c4c18923bd07d60fa92d9196507d61dd8b4d077a07d400143bd877a052455243bd87762d349ec806d13ae00a4ad480811932081418f84e719550eee0a383b9800e000a1d6d415108212c21d5c6e5044608c48ac43a1a8360e84853822b206d0e86113823322b10e26061946c86ff18d4170434981ae) (ReplayFast.packedGroup 6 0x1e6094846b26a20c4c03c88a9104e0b742c0863d179d01e6094846b062606dc0b493510f32023c2b186190076000c086826507a2045ca9888a5081a127403c847b093e0d8c2c0449f8f9a1f44a91873086c70d8c33d8d430ae62444108449d836e023c235935107a2209c2c0867b1a861cd209fd2d9027e349224dcbb30ffa2e6224bc061030e11ea24ac16b25f213e20afc8f7096e057a231c00923a907c62ec83971406118c3d781f122b9124e16e882726c9124610b90fa891f0e3c067448ba3223f14185904287b7046c9bc83f90f7e0f6ca0c826d1246473a244c0010912088c1108e3e89133a2c1138e3088ff170c15a87cd0c0511f6004920c88e3480c83a822f22f507be25f81ee80230044acc446b802222d2234c01128210d9e0088366833f00440cf40478022011a01dc011007508fe008823e88cb00449b343ef80220fba22ec0110bc501460088050836f00440db42ad80220ab2226c0110c9d10c6008843088870044416444180221ce221ec0110bd910ee0088f50887300443aa431b80220c6a128c01104a110d60088804885f00442bc442780224d82154c0110551108e008848a8843004429d441f80222a7a1fbc01107ed106e0089460882f0044b1044138022587a206c0110a31102e0088d2c869700441a543f580222f921f8c0112751056600881588407004410140db8022036a1ebc01127a10f560088ad887a300449a443cb80224f9a1e1c0110e150ef60088c88877700449d243b980224db21d6c011264d0eae0088464875300449354383802214021bac0110f8d0d66008864c802b004400a435780221ea2194c20116fd0c66100902880eb0c6483b807522f90c6618c822d0466464a18cd09d0462411217cc2231dd1095612a903c84df068c97982f884af004407e837484a70d5c1b88d62849f0ca41ab836906de2b5210cc04f19ea2e82108c62f043230720ddc1bb1c763aac17a8e98837706ec32e8e4c83770b9c1808e9a81bb094c7388ec51c3100fe0848210804716542d287aa80170ae471e8e3b013a023c8328f67021a000c15f902520de008c12b8201049e41ac808871f0e36146c8338eef0016137c96c8621288a362a011d06f00da188401f906b0a3e008a01fc2bf05721c7c38d906701323bbc96c84df01ba002c67c4023a0de1884812906b00461c948339253126a23a42a684cd09b227348314023a0d6409403582bf05721504834872b0a0e02648088eef004638f434487250e3e5364602906920d600fc2a590631dee2e043bb81ba80470274832800b0e4a15641ac90688017027404c84fb255e38ec71e90650572008c00590690b923a5a011c08f013a026427d92af1ece38f471d8eef20ce12f416082b90016166c2e785c90baa0c64011906b04de4094837844d0c4217748de887680474abc28f930525aa4094035889504ae24d441180228017002c27f435980220c6437183590cca13c415c8c05007e0d9c3e94359811e4b1c7b3809907063bba18cc08f01324bc418c8eef1ece0d641c1d0630a961c7c8354359811e4bc47b380991dde49c40818f9d01d61c7c83792e720d6188428f8b1686331b8c04e84fb0cde0ae43958e57001e221c2e4930481bb41a4812901120ce3bbc06e8f6686272b7c1df935085c70b8c18991a505ee47a2189c2e306060ba48e442e3a00a3f5c1758fe485870c0c85242b79c5a392c1128e34856b38f471c82e91c3d0a360ae8fa085174a9c928426b8fa206ca121d083243a08a489f40c3a7b2034c2e680c3122908e610083e3227508de09485c4841b0b8ca078fa8838f071c12141d986d20574150903a82f71e5c0014171a336456c11090a882d3004446b41618292299a03cc01100f2235c00a832b26a103e68ba912b044a47aa03dd1552415004e00880132b0a004496c80130bb234942278b73018e353c208807b26f2119c9f58d191a1e188c00181110f6e03343b783e3179a0b0c9e980f58022015c9359634819f0044940407b8022004c189800300f64b64692844f0026031c6878d19019e353a05ec3e30179033e00883e3089e2dcc208928102520e5c0048bf7017b0fc405e407b80224b6405f80b10026113c0638eb11a8e17641fc811b0f7e24ac6c092810afe138446d8d3902c20e5c03d874d17ee0f6495f827b04d655bcab28ee7014212dc11b8d2e818f0f54008820d27ca22ac3b987b90bb24de4229870b2629004e96c8d4d000e34942278b7300aa0d0caf1844b000634646a0811108060f8c00480e91a5e12e409485c524be4924aac95430dda33348b1852300e2098c4388875113a238c2444011800e232c06380130022127c88994f2818f004c008849f222603d40b480c72a321e6c52e898b144a281c0bd8a36818f004c3cd89a7075228da009c171019e031c009814301f21ada0b8c0cf0022127c88980c72452262a067c45f0022127c8898169119605c2008c00701ea232c0b480c70472154498580cf03b20c7c465875102d200444d4899d133626ac4d0899f07d21edc202959e8473232c0b480c727fe05c406741f5881e54ba0ecc01100aa17920b8c1d900aa05c20ecc0112a1626a20d0c3fd25c20c72067c01114b6033c4d34169818e4ffc0038751002205a2077c0a31ea60bdc8524011818e0adc07780111196001ca838a3681df004425080c72b1a))) (q (ReplayFast.packedGroup 6 0xae481f40dd81aa0372083c2bf0735037618b812d08be03741fc845281bb004418b812d08be4b641ef80dd020e22ac0ca814315760f6c1948aec820f4b6441740dd819a102418b92d9020e045406e88ab1a0a0a741ed8877204643f4995916081bb4b646838e01053a037208ac3f9020e102418b801125b20f7c08a82c516fe07fc4109189248e120c8b0411588be4b646d087b9046e1fc2083c01106aa0334204831708be4b6414c80dd020e0e6c0b6800b02ba30f42aa83db248e11e46064107862e0f6c20480cd0532037400892d907be041c7008da110422dfa083c45f0f7208f43f885990252041a06ec01106aa0c5c96c83df11560f6c6d08821058a0ed444f888f064a0c843b4879103e20e5c055837c81ab00441aa8409062e04b422f92d907be1f7408a8143027e116ca0183db1b3e339c57685d9035a30340a094d70336066413494d5055e1dd406a877b01ba16ba0a0c179002205740b69014827f4b64a0181430ede00441aa83df022a033409f83f91b3e2bb46c98eb101d2366c14f8d8a827f0fe496c8d9f15da055c6cc40938572175435f855b05461cfc37586e908c9012615984388023004496c804916e60fec692814300f3004c5664049a5b200441fd8d250126120c23981b700da01fc0408ccd1a8201246a786f307f2000c68c916304c634e443a88730a0a238c4b0852b0b1649fa024c01125b206dc0408d4100fe01b42278acd00f234e46a380491a5e0e4c96c8011022e186400182170f720c6c8b180012a8d024e0db800300224b641fd8d25052e350403c8d471a72113c56683df00da01fc0248ccd1a5e0a740498d0f027e101c24288b1265a221439d8d4f02820fe468c4141874a0804152831b073a44aa049c01125b20fec692807f199a0a7403682971a8218d49cf8d1922c616246a787b703a101262dc86090956129c27280eb2b6615c2008c3f907f601240a092d91a2a349c2de8093002205846948343052e348468f83a70a8a253a0b0c1410126004422780491a2a000c693939f26b609f49f08cc3042e08040a080792256348c31091210ab6239c257911e812705040248d27012634a40968161059a038c3828d21198601c40a2862115861ee407187051a421bb468a8003198608040d0823724be04a40e695431a3a2fb425c829b04110b360a080491a4e024c69482032ab21f443bc81450ce62b0c33195310ecd05860a0804900aa349a049c7f900a901260a0804907f6024c69181451d622b0a049c3fb0282058402480931a52347c302855f0f6e04440a28ac302be34840748d1d11ce05f20afc1451586176430285b30abe34a420e812d0c1618542ab81571986116412f8d0d0ede057c9c986211d7a06b4a438bed02f2439a0afc76f019a25740af895e84bf17641c7846711b6553405f834882af0ae4ab6857b00ae055c23381f681270fec024812d028205140638ac280930fec0a08011089e2b0c2df800302c201e414b8d231a42347c2a285050126347447388af119a557c02480eb17da0afc1664093852e348408b861906361afc2ad8d2904a20ae46618217006208043798001229e024c12f42518ab61afc15187330fa21bac128939c859b141434d86e30599058669f8141875a18640a0849f089205843dc93e50bae55dc3e986f9008e514416d4161a73e050622781410ffa05820a0c44f025a05040a48acf06c204a499e449f889e05040a48ace82830eb41fc849f089e0524568844f273e4d6c5568ac10f0a4f840a087ff0006085c9a1449f87f2052424f844f0759127e3b587ff08be0154008803b0fba117c0188aad0102127c56441418f0a117c1bc83ad022e113c03b80df273e56940a08ad115922ab43b5849fac562b1a1d6c14700210d8600883f907f60d8422783811a2a0a5c68f8d21025e15142828907265a0e9c694939f075a3c2c03684e50a4e175468e43ad8b3602ac1d643a7910a1edc62c935519865504686436182920d842278381159600ec302844f15822afc22f849f15a200c43db8081074e2b242a28ac6893f113c14b8ac7159204bc2a285051212235418d851515890e062d985bf15950d86227836106ef0524560436181be4eac1fe95a5022e05049cf844f02c2113c3db8149155a2b24aff8ac682c30524568401180224b645b983fb16d20d843fe87ff16ee2dd41c080d102c10d8600892d916e62da400183f916ce0d84533849f16ee558c250837716ea176475882bd07762dc45b5874b06222db21bbcb690942128c1bb8b2b02524fa2251cb6912d6259445b92d916e616f43db801107be3a74242869705420a7459585ff16a9128600883df06a60e3c1c58b75119e2caa24fd2d900221dfc5b480030f720fe45b38b730fee4a1c5aa80e303160a74100910b0e42200c8a9436196d24b640a48b7280234b645b9801114ce0fec0a48b68802300441fd92d916e62da43fe836116ed00461fd8010838b4c844314011aa622dc41fc92d916e618142d98b6916ca2d9c0e2836116ee1dbc1688129002220a45b6436187f61ee41b0877307f23cd21b0cb6916ea0d8496c8b730ffe4eec3dc8b6d0c0e0fe492f83bd0fa61d2c22588031a2d12760a28ac2888b2b0c0a28b6886bb1efc1fc835c823f047c222941888f7199c397440d8d2a0d62165c6b105950d8e0048eb686273f2c8b382f72335) (q (ReplayFast.packedGroup 6 0x1b653a8149176d01260df8b90805b051c0a18003005a03743bb806d028204442018611025a117c96c80f5009203f400192d9157608041548b1b0abe0e941ef88bb0aae2c8c22c87b702b62c44451860911fa140ca4c81070df649641d587ad227e4e7438d850d0a1e01c2083c30f042e12bc3b1913c81fb2aec100811108060e94096845f162e0b9407e826310e221d444e84290a2617a409940fd95761bb437980e31645012696c806d028600b406e877705522c6c2af81410222560c59187b70092024c5838b110ec618240f7817d162d01261c6804881eb4b6414c82a1053a2a3c55d838d08710376036814a80e312bc90b406d81ba00b42ec83bb00da01c496c80dd2a9235cc6b6802d0282100c1d2812d08be0e5c60080f50b521dcc3f684571ace129caa4801100060574257816d210103d6036807125b230046b680dd2a9235cc01685d90282100c1d2812d08be004400180c7273a057422b8d6709661e9c25392c7210103760388141074a209c06e810701fa03d2083c06d00e24b6401680dd072e30043d085d90282100c1d2812d08be004400180c70ec20a840ae816f08ae3bcc8428115036a035206ec071005a17640a083a5025a117c08386630216108c06e84528217117c096807102820e9422b813f005a041c2ec810b035a0504201806d25b2188c60092f1297a06f209fc10700e200b40a08403074a01b4096845f00224b640f580610c46300400180c702ba115c8304107805a17649f6810727aa0c8a083c45f025a01c40a083a508ae100c03692d900c60184a988d6727fa188c6b991d7094e35b2038c671005b000c0a7845f02820e94008814d06da01b409692d902860154a01848300e204fc15c8d7b164600b4953953121f237f40b080e9071637740cc80f280e304b496c814d08be015424194030286053c0a083a5080600440388459164654c46fe8753042e004496c90fd228a0afc97880f302ba40a2038c12d029a117c02a8483029e00441b6814108060e940c5807108a643f4083911c80e304b496c814d02820e9422f80e30df21bb4008836d00aa050c0c581950f72252430b8483029e100c088877f0fe206440cd85b70ea60724a2881a110e2098c130807105ca05dc11e81cb06564acc89441cb8efe1ee400892d9008e0d3c3e9838b025255ac6188c8b02ba375c9fe84a72055068600887530b6e0f7c0d041c9825a05041d2845f01c61bb4088840300220f7c0e48263034221c20e4d2d900e2378a0d0c86d113a4dfc1da82f30469066e37692d91be601c410282630a0a21d4214813283231dfc3f886f90dfe0fc41a5832b0efa43e2016c01125b235eca988dfd0ea615ec6fb816101d2377401686970d3e17fc079414f8282080422f83a5002205341b6806d025a4b6402a94030322050c0ca82b9027e05846bd8b2301d254c46ee8dfd0332053c079419980221d4c25386ef11de218496c815d0d3e072c01680452ada37da0cad2d903862aec07186ed0d3254c46818cfd013e03a467c4191829a117c2418054827f560c09f4161a5b2016cac18d6c829b04b422f92d90bba000c96c81951a0a05041008161029a01b46bc811108060e9422f83df032220fc450851302b617a43d98e01146625243768df5026701c409982630b1a21d4471852a83234b64682812d10de21cc0cc845901c6112c37681911be906660cc838b057e45aa0ccc01125b20f7c61d815d046906560b0814d25b201b46bc81410222100c1d286110006560c70087b705724b64a988dfb0abe06542fe857b1bea03a46f685051bb618242f7854311b214520cad2d92a6237ec0ca80e91bda376c253819924de55ac1c5916c833304a400892d92a86066461d832b0b09066696c95311bf6376c6f684a70022550c07a867f18760ccc0ae89111dee41020cac01125b2096c61d956b2b39058696c806d1af20304682800305324b641508c3b029f0e2c24b414da5b200441b48c3b06d62c840368d790252550a0a0c3f9028e4b640a0806d1aae05340a787b90efe20d451986ed250e366409492d91b3e54c46cd81cd1b16027c6c9414fa5b205040368d5701ae54c46cd814d000600441ef8da10ff6367c23384f911a20af4058874b181a364c6c5836902ba16d4a09414da5b205342368d9e829b4b640a0806d0ce2355a0a0c3f90281052e03692d92ae9050696c814726e901b6001814700d904fe15c87070c2e497c10183ef0b32167c3bc872d0cc61d9c3ac9531073a050206ec3c3101903567218e45290e4052036c0dd01aa4b6409f806d16be1a741fb882e80db04b409f829901ba00441aa831708be01b430b87b90e0e4ccc92f83ef029a1cb42cc87790fa6198c3b3875902820e741cd81f3029d05061458572827f0fe422f813f00da03740088355062e184409692d90282367c383925f1176080c15c83ef0e5a1cc43bc8d990e961a5c331855b0ece362ca9885c109720e745768c5b1d0e052c4a2414188be04fc03680dd00220d5418b812d058a0ae4383925f04060fbc3968779104e198c8ae87672a620e72036c0dd01aa033418b812d08be004496c83df1bde38041fc876d08ae3684926814328e62dfc4488b2300da07fc47182b903924ce414a8df7282e377209fc0dd01aa00442048317025a117c96c83f916be115c0a18b23035a30f40ae816d022b) (ReplayFast.packedGroup 6 0x9646948145158602f4686876f019a0a7a0afc013000e4b6469280111a3e10b469186050b6609646948093047a1bcca0588dd028a1aac56183890fd104de21695bb0a9d02d638283ee80f304dc03c80070026004496c82630f7e349469480b516d2015468f8d27085a4de40018d230faa51140588d810eba49c437493a108ea109c2268d1d0e4e055e260837a816b04dc03c823d000e004c31a82971a1a348405a8d1e826f001c00982150026001c68a8079047a04dc5b4841900aa349c0ab8d29028a2b0c2ec8835188234342298bed02f2226a0abc0070026057c69185b302ad057e00980071a2a04dca98844482af001c03c80131a2a04dc3ee845916d20154693855f0c0a0514561815f04be34840c48d0c826f01e40038013002211a422782970702347c6908137025e34a41d3890680f3001c0098011057209c469280791a4e16f402a8b6908d2550495e805926b6427c18f957d1a2a150469483fd05a101e6009800704e234940ab92bd16d2347c0a28ac32a6203a469180791a39055e009800704fa34341388d250572004468a8157158616fc1458b6908d201649ad909f063e150469483fd11110a2e009800702ae2b0c13893cc82af004c0038d1504fa34341388d25089e54c40ab8b691a4634842af85b30c0a06240638d2883131054305876f26aa561c0c4896284fb004c003954116d209c4692848f093909c615c80070026157477e8d2700aa01645b4402fa58200ba010c641004109a60ba84608493059c39642358ffa161a05ec38f017903663ea82350fb502f62ec84430bea18ec010c6470425004e05e80210026036205ec0130179069e8dd8e2302f5036696c86bc8043036414540138026051c0109531261603640d38b7716e62dc45b6824901d22daa124c7fd00f32f4c9d0402181b201e4134930b035a00845ba81471a99008606c81a704d201e40d6845f26160d0c13e95632a6209c4a01896b16e62dc44b18605121e09242a080a716da00845b5427d96ee11b46a8426981b24b6413480bd81b205240a38a6680f34b6405e8147052a01e205ec29504e209f406c81a716ee2cac53392d92ac62dcc00180bd16ca0a642478b748533556c9db429581b205240a1828ba5b22dca13ec01125b200241f1800284e303645b392d9028e346206cc0d904e2113c0088003036e01fc047823d06ee09d614e83e30402124206cc27125b234640088469022e113c001958107c603648bf90bd00fe08f48b1829d092109c6227801104c34af40198469022e18649bc9581021a02a495f41a784fa09d496c8271034e0044130838484fb069c96c80110012000c0f683e31a3109d696c81a7089e2dcc138846d1a9909c6008825884d32b340a18b7284c3045c30b87b928f2107c37495d528a256020d3c61b00220984131409f813e069c1308003047a0044942823906ed098e3dc800303da51e43ea877d25460a9a130c0110051069e003818b80221ee400181ed089610cca3c87d51a421df41de95c10a8a4a8c1444137847a004409b87b9000607b4225843328f2345469083bd2b8208042a29152826f004400193290582126421b813727c205b40d38460813f001c227818b16d2027c02a80c71a4d027e0c5844f000e031c0f6844b1a4e038c69086ed01d2027c68e418b8022051c014844f000e08f4008800303da062c11c8b66847b08f455680071986113c5aa92d9028e333211ec23d25b2333212cc7b9079d08f600381491985022e42785fd0e0a1cf429b808b0479072e3e181ca82431dd409042498ff20cda05ec3ff017907f63fd81fc848b001c2e2421f843e05ea0fac7fb03e908fe21f838307b2091416a835880af015c1d48357025503de3a0835881a31ee498b85d708164f8c3b987a70e2e1f6c1df880d07f60cac06880f681a70f2c06995ee83ef0ae40fb423d847e117211bc2b3087908d63dd84268427109c1dc87d684230b2c38a420d84b23baa0d5c1ab1e11077e34481de83a708348c7418f83a6063a104c211042608247754213845e08c477842119e4e3be41168f40841b08cc821420984663c7a102c175258211ea035c6cf00d6084a101c73504ea1cb20ffc7ff0ff62efa0f8c3f31b8507ae29686da83a709fc10841d1879256220e6c1d30591072e30b926d27c507267d99145061640a20dfc8ed049106f60d982710f4d05ce19e82d281ef0e64360839c80d301a407b895a829705240a58b010a8e2c320a5c5490a8a2c0a027c01d0432013c200802d16c500e601c814b1f7a0bd47e4414b85e605ca0a0c14b028106ee8519003061648b20d0d0371f760c2c8ad419b8f022b7c1bf82de815b49e43a080ad0f0204ea0ccd04d1f960c2c8cd4195821206ea0c8c3c5288505f6196832b052105de1df845682df05bc7d19099060641920b7c16f1ffe0c047f1416f85fe0c2c8f14161806e115c90f8ff50616420a0adc03728d5053e0168e928267083482e81332399053601b84572446422c17a91b88297052c84482f720a5052e18582f3236d05067e88fa105ea3fda09fd22321160c2c7fc4115822a426482b82f71f45045608a91c305e63ffa099c30b1fb5045617a830b1fa9016603f805882234b6459b802d1835042e96c8bb5005a36f2083d2d9176200b46da40fd811e06da07ad01d1f2a0bdc80740dd9dbe3bb2038d3f91b69)))) (q (q (ReplayFast.packedGroup 6 0x466a044c3fb0111043e002883702ce20e2044ce5b0252001400880890132043c00187d1106e3d4c17980a2821f026404680891cb61d040568781021e0174030839b065a000c0988138821f02243a08781015a02640468e5b000604e409881db021d04e6002910b0fa2059a098c005051e46240d4813104423df2044c003002204a472d80050342049c0d7808d0132066411090a91eda04e41cc839d03b607cc3c2901f0376194c044413980220664099832f065a0cac09c81a9027d06be00881291cb604cc093800503420174030839b065a0cac09f925701320664110808d0353001414781311ed9067e1cc805d0735059e00288370e8a133a088c1750c720442002c0050005056e008862d065604ca098c247026211bc5ad4005800a0fe4964415180223b64119830b1c4d0016a2280050572085a01fd531074500160e8800507f24b243e940058252056c95181d107f600443e883f9024e0874002821709a21cb439893e5046e01743d0816704f600fc55e867f045e071c15a8151049d00fe0ad821d09a2017410b92a303a20fec959803f053638a40a7416787f2085c953812703a20fec84f8167007e026c701814e82cf004455e867f039a08bc1a6847e82b704a43e881d107f2049c953800510221cb439884ef0af905360b3843b1fd60d62037d2d900de1772088c72d01be3c2caa0852f0e2904161298d0d17da0d9469340f585860042033c04f03510176033805d0ce20fe441340d58136041202ec1290bb2019c07a8395071e175c1fc814d0fa21d743b087a104920d4c02e8011033e00dc00192f102b604440ae8e45210a390c06a827928e202640d44111802204440d7802d0ffa2cea0d7cc1f17fa301c3c38b30829b115c094819e80030044000812901460bcc15440f580ba0c9c1fd80f50bb2004409484b507f219c40e640f58bae019a068c2730021032e01b84570281019e03385d901a201741fd8931019605b427c8457006e00440a68495027d032e27c87b080cf176406883fb09f224c43d889310bb2034402e83fb09f2115c01b927d00064c74033801125b204a40b6821d02820b743a390d30c7a1f4c36680990136098c38b829102c21884088815d207e405415080ca81bb037407a81af0071029638b844125b60a42033d55302524e3202ec39702520714094839702060e5c094805d0b4e218a02ec12900ba0ea4033829507f20eac3e6875d014a55cc00a40a58bb20b7417085650eee1424052417f82fe3d2490984dd243505fe0bf8f4709be48520bfc4db02fd0b4e3af876506b10b46944812b01525602166c30b1f8100fe953803f0439025604a82e280df00441b9806e859736a405b8af285930b2403642c7a5b20b1a164d4a11b850aee96c82ba858f01c4083802d029229c2162c59d0ace10320c6c2c703190aa672482251c6107ee2c48cf107623612082c3d70209061e28882a924ed060e937816d0172061c0fd809b011a0814463870903060cfc0858ea91d9e1e3476842a5a6a211aa04ac2a5044a1e4a037c09500dd079e75981e729c101260248b8880db01b45cd42c382ba053e088814f14c22cc2020c041005a532459741ab804206aa15ec56313950a161428afa839b00dc22b81cc807b1b0c35885db007a16ba15dcafb005a29da04ac02d01290abe0088129055d0ace820908f044a40aa06ec0dd1dbe3cbc1858ee0855f0acc2b9403d807a0aba0cac19500210a9615282ba85670b0c05142af8fc6132a154c22520590a9e1538fd5060a415a153c2ef05da3e8a152c2a506060ba48b242a59f920bac7de429f8c0608cc1858e248537105c8bf424985720922085d2d9053600b40a58ba91762150c085429b83d201c60388b988533057400542958bb20e5c1a241b5836a0bf4175915e836b0bc48b441a9835206d20e9c47103a608c4116909684fb057413e428b8f7e56220e0c5990b2e56820d5c21d074106a60d590e903523d2a0d5c1c1035506d68429015036a3bca129c25306d20db41aa8c0284a7094c60e835b17f909f6851901f036a3bfa139d1cb05ee401a138d1191f760bdc8ad426388760e3c0de422b8ffa2f020e3ce3b00224a9c11583d308fd017e0e3805e84c355440fe401380060f9c009425f87ca00c211ec3f30c0207c2119ce511ca6180a115ce3d1c76180a113c0092421085627d8e97095a130c1ea420d844e426a0c4c20d045a0622107d04b01e3428480e80f11ed5062e84c848b044245420c4c2f91dd505e67cc82231f2d05ae7e482211f71057e0088457006e05ac12785fa826f1e942d7832f01550486894866d20d901e603c8272819b083c066822b046640b2066d14d044e425a05ec6e1079a085a017c02f08c1027e116902880f301e41158227210d01e68148233228100ee01d80d90d5a1c0c0ef812080771d743b0821302ce2092018c013000e01e45b4803b0061022e1e880588063004c003807916d2004496c8d25052e113c0018d211a3e09840c583d1042e15140188073011e0a2203cc079000e004c00892d91a4a022c1a181ed28f2107c68f8159013e348a045c013000e4b64692812d002203346908557011634a421681371a46347c68e95bd11ce15240af823d084a484c22d80bd0939057e2ab82b90af61c243998509089a1482066c0070026057c68e80111a3e4b64692842d1a46) (q (ReplayFast.packedGroup 6 0x129c2418fc280cb00b4012800100ba002c1a980110ffa126c53d8251016e138c5d64047805a009496c8bb70ffa2eea01fc09b00720004012801125b2049c13283f9007e1bac33d8bcf008e00b403087530ffe2eda030c02d004a4b641158bbc808f00e4000800b004a004496c804d03e21d4c5cf8dc91b9a10740208145050a018412b80f300de0a32020c02500220c2c2b68621211900fe000802525b200e40058005002203bc0518735075e01bc18581f309e602cc15983a3222611cc2b681f080730fec1328099004a001400892d90006429401f803900de023404d818b008e188403080650576273405b85811b8600b40364039800a429401f8025002200e42418089013601f408a87850c420102044c02500224b6405b809b0cf604543108dc280fb0094008809b25b200e40468483000a4294000800b0dd619ec0f8807d00c207cc0ed8285041e02dc0b5407d8022009424180010016067c01180470746057419a83330202018c72780f102aa1a9a037c00100160cac0bb40478002009400892d90046057484c908905563daa011c02525b203cc02e814e8003000c094800b00fa01bc000877f048a0e72000c00b00fa1ee401187d300021fbc37c86ff250e04a403787b90c2e049ca2785930ace025c21082bf0746026499840018f721fbc49e80230c2e002c00287210fa6049c1678f53000207ac3014023877a002c49e804706560efc011407d8016121ca3f406f8252002c45587b900fa01bc16787d280df0014037807d024e000c3dc93e30c2e00440778f530002072c30186db0e1a0eaa03ec00b0f720fe49f186d11156185c427804728a257aa037c5d70f724f749f140238c2e0b7416d863d0c86191c3a383f528a1002e001806f011204a40058005055e19ec008802525b20fec055802303e201f4310816f016a0a140eb83d10bb902d604d810280fb002c0028089055e02ac01283fb25b2008c03781290cf601f405a93e901e501be09480110112002c01280050906120403740b5804a004496c81f11b92075c57d407d80460fec044812900160014157867b00224b640ec8dc31b920dc43a98120804702ac005800501120abc3e783fb025200442e183f9032a049c02e826703664c84011860325d61c5c711843b0f5610c463c87230b2e14f4ad2807d0302057a055c00b000a022415787cf07f2065409386170c0602d47114089824e04a41fc800b000a00443e887cd0ae6028c1748f530212209c04486171466180c0d8844b0a1502261fc800b0fa200142b980110252028c1748f530e82209c07682ff004a12041fd812725b20224055828515ea4cf45758af90566129c1288af28157017453e876681131f4401292d90cc61d841429433020501be81d824b024100fe0b58fa680170fec012801125b201bc0948089013a0afc01f80f5029e05bc005836906de188457d403fa5b20fec01f83f900de022404e8025000a004415c82bf01ea053c005836906de09fc5718afb0bae0864310845904850226093841b217901be09495ce807f0afc3be87270e4a0fec008803f053205741b4837106de0104037826b031d01be01292d900ba041406b87d10dd626b402d81bf027a3a5c6e28549094e4232020d2d91b92017457d403f804a4b6413580f2804b0fec094800301a200140378025021e1f440b8402581a20094037808901560afc04e808f036e01040728eff1f52426c7b680eb1182424c575933d007d0396002808900220574114814f1e36454c7be80e52a622304575914a8083034401283f900de02ac3e882bf011e06dc0448011214e401c0ae82f3029e472c10382cf127a010491040ab81a20094037800522b642a40938229245e02ac09c80f9033d00960688003004a01be951816d25820afc098402587f2000c0998089002218b40f287d10f9a043c012808f036e01bc99e809d15d6400409f810b0c2a1594284839f075504fe35f88308267000c002912b01a247b43e891eb04524a8c83740d18022034400181330252189409f8151060645d411285de82a3004431281331f96089427e413f8022189409dc2bf02d904ce1fc8005002244ac181830105d63eec81b92ff2231037e0ea832d033d0346094800302661d2c002801124de160406f816d01a209c206fc3f90266004496c929502da0cac1c5838d01be17743a9805500d904ce3a583f90112004409d805d02a2067c094813302b60cb44559593027e053c02782b9034905461c6812901f30fe4044801102660b740c887bb0fa603e471182bf0d8255b462681f8827704ec00140dfa756497406f839c82771d2c1fc8011025204cc05587d3021e1ee43dd8781033604fc15c804e815700440948133024e0fe400287cf01f21b547118139033e0e7405582dd0c7a190cad281f707ea0afc22d831d231104e61fc87cf01f20044099800502b60cbc1968331027e04ec3f8804f027205f4299828e82730fe4027808900221c94158827d008103460f092c100220c4c098822501a103e600881510c060a7c76b4089800603e40448099021d022609480f9011200443e8862c81f30224002800303c64b0407c80032582078c951813100220c0c0b3813903c6058a0b3c01100064b040f192a302620c0c09490068273004400192c103c64a8c0988303000a08940948fba826300148ad922f044a) (ReplayFast.packedGroup 6 0x1b54a8440198002002438c8723013647fc8c28f8f05b2483c00c8f44807f00048bb8223013d00e66c293d71afd00a6004862100520f946c2403585721c0c2098035052500b600082a7037100ae04781b7013a0b0415c8003005a05d496c800128f2511401584590356033403c862103f500b600092d90062000c31d802d05720b0410d82bf013a05b437583a1019a0024310802907ca51146c2402d805a0004375812480672204050402d800201cc00086eb02f5001600082650136026404680450d2e001c3308717259209b408d825d25b20a2c9bc87d50076015c058874b0bba0e740168005173a0a046b08afb28b202eca2f402d800200a423b40058002015c0038265000a0004001861b00e200b496080330dd61ba401c821d04360a2c08d82b91d22513c2ab84bf170a1c240f78083007600f4399825d03e6152403b91e480730004001861b00e200b49608269057e027404c8725042a01ec4e68039007a15241068f18807b57645cb40398002014c1c38c12805b000403981250741001630d8621004a001403840258002000c1e88117036e106c85e807f1ae20a2496083c10e69001600080030062186c00483e5004a13340168145000a2b8caf18284805b0004310861b009229b40f68931288a07743a586e30ff22f2c2ee842d1735009600080030062186c00483e5004a05145cb8049023607b449881dd0ff2177421680930eba0b44a00402595c62bcc0f68931288a4de42ad828524e21d7421386bf02ad00160008147025a186c038814515e61524002800907ca2b8c1db8931288a22fca5040058002051c096861b00e20514579842d2b76528400293a106220c248ff4023800204aa008c0010fb1003e000802880171f6c000c0230002000a002c8f302a605140c294a08003003c094802d00024a8c9378581001605b40d183fb02ca1cb439a802500224b642ab83d1012200e43e987b90bba02240028753008e07c2002c02d000a0e4201cc00102ea18f431d863902da073c72d8165005a4a8c00287890d06010c21a8781051e22ac38a400f8252049c00081750c76002c0b681cf005a059439a8e5b03ce44241c58f0f0aae02441eb944f2ade10d41e3929480170fec094800b005a00040ba863b07824a8c0088005012a4b640b68c7907f24a5408887d319fe003c2fc926f0b021cb439a8b8d0136155c9f482110bb6060c2ee400b80160002016c13b0001008e960800080171ee495187d280030044001803902ba00b4005848d00b2000415f8022807300b41fc800b091a000c02c8001004a001496c803900c20ae40268459009e0c640e14039805a0fe4005848d00b204a4000801100721f4401f82b900ce013c06f8140807300b41fc809d0016123402c8129000200e401f8040807300b4094933d00ba0fe404e800b091a000c02c8001004a001403682b90c4211640278242805b000c02c8129007200040028011007a028c1fd806300ba4cf4163806d054612bc0378065056603ac47d802d2942129c165406f80c60fe41fd8003000a00f409480a300b20004005801102ba0bcc18580231ea642943a0863080c70fe41fd8003000a00f403181290146049c02c80010016009400892d900c201bc0ae82f3061603cc7a990a502120b3c3a087cd104e02cc301832d009e0d44101406180b2000401292d9005a07fc030406f8006001401e8129014600e403280eb000200941fd92d900b60a1407495311a5607c41598153094e04f2032ceeb1df20894774403d87f2001c0018059025200e4000800b00221f4401e80cb01b610d4032802302ba037419d81970881019601e8129024e001c3e8801100b2000406580db015e10d437486eb031a1ac42178440807b001c37481290fa219ec3e7812700b200e4000800b004a001496c806f0212019404b80ab01b60cc4196838b03f21ac439180a50142013c0e1807d007902ae001812700b204a401c800100160094002801125b20e7401b8eb30392513cab68557038605841008621009a00b45c840978212049c01c800b071a1b0424981f90d061654626958d289d0196084800700b201bc00186e90f9e049c01c800100160094002801125b2067c0328331065a0574488824d04de381438b80a10c06513c0be8531026e070a033c00b091a016401c8001057e0ae4392806700c9016607e81290002002c15283d108d605a40cd805905ae58da044c06d004a004496c83f3016e0a143fe87ff164901f611d8e8e80c722e415b822f044239ea01cc1290132000c00583fb007201f43e88063074607cca1940638072002c04480ad059e018a044c00b024e095a031c02500160fec002803925b2000403e87d1016611cc080805b0e9600441fc804f006e096c079815d2a622bac15980d500c6061c07f815280fb002c04c80390f42026c3e8873480730fec0018099007101b600892d9057602dc0238dc280cb000401140418002009496c8fa31f4218842398552807f0ae422c40398072011496c809b007e0174675826500ca0b246758065024e01740058353002201b40208b9914da02dc12884e3172d01060938ceb00ba09442578041028a2bd457985491ff501b602e800b06a6004496c810705762e7406480b7088e09446d540658002049c02e8025000a004496c802d008e019408382bb016e028c74b82511752))) (q (ReplayFast.packedGroup 6 0x16f411a812f19ae242c06889170062192467b4071806e01c203dc055175901ce0078013000e012402a8077000e01540398545174501ce00380552a622e9c9bc8339006101160098045028e2eaa022cddf0026052431a8b091ad258f4345876f1ba633ecb1580488027001c6d5801317520114acb401380f6362c1c98ddd000e004c6ed876b1b561fec0228b0706f201ec6c580d11bb24de46e880b1283e34ba022c00700f6362c6d58073175207b40224073800e36ac0098ddb00f6362c061925d01560fb46ec83e924c634bc0588ddd03fa57144a285e1110a07d2009c0071b5602340228ba9002601cc5834013800e36ac00980071b56023404d8d6706be37740488cf9081e003c05088b101821212050c007011a377404d8d670ede36ac0488cf9008a2ea4007888508a20a5c024409b800e36ac046807b1b16011431a8ba88123001c6d5807b1b16023402292bd17510236003807b1b1636ac2248ba90286031c583407b800e36ac03d8ddd074a02cc0018cf900821df4075408b8efa010203dc007074a36ac03d8ba9022e000c20d81b7217a01fc0758cf880f7001c6d5807b2806376a03dc0071b56565c0038dab1a5e0c342478d66808b37746e880e11bb6003c208812d0006050c58380cf071e0e5c61282a1008901de0a48a6e80e30524585406f9b160524572404980924b646eb404980922e940378037160501be00381491b4d012600381471b4d011e3918066807701c403784db013500d605a80af09be03bc000401581ee0282008c01502da001c15c8003008e004402486690dd21d74213803b00ee4de41528091043a00d203bd28900450176262944e80930ae402e40119dfa0044018807b00ee012203dc03100860024116822300f60c2403b903480f7010c004822d02f201de49892c8808f000c15c80470d5a01dc06c404780060ae40238077800a01760788088808f0ae40018011002a011c06c870300b9019e04e806109b6019202ec007263a07040de4015802a017438c803b857200ea02ec0150e061bf405d40158d820ae439680151eae31e413386c10dd21d740a6401585721b043968047002a1e8c2cb8feb01b1011e3b88775084d005615c86c10e5a52543d3805d0dd21d7406f814d008e13242d194510029017615c86c107661cb201ec007007a36aa01bc3cb0155006e003803700364b646b0401b806e4b64687800307ce006a022c0070026017402280ca806f051c00380371aa6357403383b7288a24c46af86e30dd21d2c1d5844d00ee033c18a80fb1ab501de003807a80cf001c01b81471ac6354c02a81ed050d00de0a380071a1a04b41d2807708ae00dc033800307ca05740b6808c80f7051456a4077800e0e940968041077a497a033c00725b230045fe80670572022c03d4067800e4b646008bfd17ba01dc60187ff00aa2cb40558003114a00540db8be907360f9c14e808f0152019a03bc00725b230045fe814700ee2cb2069c007074a0f8422a805c80f7051c5964077800e2ff40a48a8300e71764069406780f6019c07982e700ee4bc4039405b8756027a028c0e500a1014e021805180a6014402d809480a301448f04053819601448cc40018002014a07ec0010ae903e6000846281eb000416c40f3800206d2078c001024903be000818881db000412c403b800200ea075c00104e903a600081a681cf0004104402180020082072c00108e9015e000805680f3000403c402f800200ba06fc0010425036600080d881bb00041b140db8002219206bc00103a501d6000807481ab000411c40d1800211a2066c0010741032e00082408013000400440c980024afa05dc001055902de000842a816b000414440b380020562057c001290502b6000821e81570004a3640a580020f52051c001272902860008374813f00043ea409d800247fa04dc00122f1025e000920e812b000483f4093800241ca046c00120e10226000817a8107000475d407d80023ada03dc00122bd01de000918280e7000481e4071800245ea037c0011e3d01b600083dc80d3000489d4067800245a2032c0012409018e00090e280c300047a2405f80023e3a02ec00123ed016e117801880b300041f28009044e41fc7aa830b25423fca028c2310225013e000805f000a0c1a024c00104aa09dc43382cc808f131408c401b8002006a022c2b908b5010e0008461259224c4002937880830004a3c4029826a0f341a3401980024b6423e4005800a49c438c86692546010c022874b0f961ba41d582d307de00c40918001000e1504371855b0122155c2ae8019289e0f9c748805b01fe08f45e58daa800b000433492a3008601140028e650512010400080310cd2010c07b92a308c2001c09192d906ea00a2002c001008619a436b821d04da014407b9333023e001c09192d1047e3d3414180a1000a1cca022c0010ace122436b83588087000495186690086011424482bd007609b2022c001008600c43e58007254601141f787330d5e1ab434286870d621d0c1f580470c2a391c748805b00120f9c0f44047800215dc08e85af08d201a406d93bf0141011600086410e061c041368e650246513a021c7cb254619a438c87230086000439187190c8619040918557289e16942d18e650d2a0874136819304f6039a021c0010c82167c2b48489058a537413640418da6) (q (ReplayFast.packedGroup 5 0x6400b87270e4a12b200bc9cd0032130c26084eb09d20ae400b82bf0339006600c8027139a156400492c10085009e96c8019001200a4009855b0072014a00cc0270e62006404480270065006600c802724de00e600080b9258d00660138013003220ac03392d90011006600980e701ae006426f929700e9009e2ae800900a6156c41583c10aba00242ad80db002500660738019007200ea00bc01700264b6400480f500c2137c0324017899a000415f92d9255e002407a809500c2018c32b8017004d011e02388791b3d011e3fd87ff1b4100e606b822f09b6024a014c04701b5000627d80010025006e30c88a5022e00e405281b702d20f44235808100fe023c2b48023017a006c0148175246e18e438a82048037045c23580a9019209941e8841b0c32000c96086e91d2e001400d945125de014405180310f760d9c007804f00b21e9402240298ad218640748029011100e60db808f010211ac30c87b90416514491b80e8800f001c01c4049800e086200ec00700390116003804c807b001c5714037800e361201ac00708b100be0038b88804b001c22d401f8e02215a00dc03509f6004e01780370026009457240138036004c00f8037006203b402583e1000e03b4313939f073a03e200fc007003e004c017801b1716000c05980e300822d7438d80ea806f001c00f8037005e2e2c00d80130ba6003c00180b301c6496406a8b5c803f006c96c80488027007c00d804500264c2c5858143008a00f400940458036051c00d801f00e22eb201ec01f25de2eb2012c01b25b201ca00fc03d0036052400d801f028e29bc14b814b0049007e00d8147008a006c30d801f0ffa00bc3ee8b8b17561014247801101a62daa022c0070036186c00f802f0fba04b492e80ab27b202fc0428455091e0112017c01b25b200ba01ed2d90025006e00392d90026006c6d6805f172e0154004813d03da000c6be83e51a39006e00392d901da36bc02f8b97007a06b4067848f00360d4c68e801100061e1c22d83db1af9017e00392d9004a369414b81e8808b00dc5d5401f8026051c02285bd006e54c45d3801f171609845b54045808a007c0374045802616f44b5895f122e051c0a48a6f01a22c140fe8ac4805f007c1d2800f03da01141db8003095e511449886e9089a0eac01880110cee0f9c041807d013a03d408686550d4201a4017891f0e364b1404b806b011e017a00fc785003e1e14af140738292004a024c1470025007e0038045001e012414b807b000e004c007804500920a5c02a8ba30c0e01dca988ba726f2007c018404980260114007804900e601c431a92bd011a00dc0a48b00811b) (ReplayFast.packedGroup 4 0x60014000800701124a8c005400781e20016960800125b2014c0028931002a000c00980058002001c002800b0022085c9518088800b0004003800900064b24007800501da004496080ab0019003e0078007263a0362007c0070012005437480010036005c96492c10006003c04f87b9002200360068035007d003e00187a3000a00c405b82fb001d005e2ca859300021efc498811b00b6513c3cf801f0aae077a00ac00700161d8400880010016511401092a30159001e00394451262000c009c11b00020014011400f90ce05e2003c013117600043dc86170006010404f86e9000a514400a83bd0062003c95995c1000e4b04016401584be0022009c0030012004c12f80448027000c00483e3008d0006000801306ba022c15c801b004a0004a2286eb0dd21c9438d89310f7e046c15f801300da00540b983410d2a0b142d1805c8027000404394448003022c00d82b900060afc01a8217001a000407e80788003000c000803107ce0f9437587270e4a006c15c808b001a4b6401a8037005e051401e80a700ae23b40bf8012801b0034024801c80030264000400d818a003400e4001803200ac00b80190e4e1c940004017802e006415c82bf255e009c00480dd0106043406640278aba15641f584ae802f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42018 : (runProg 6 (evenMask 217) (s42018,get4 s42018 0) p42018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6303 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h70 h72 h78 h81 h90 h120 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s42018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3290 u56 56) u62 62),(R Z7282 u128 128),(R u1 Z3 1)⟩,⟨Z1044,(R Z4444 u90 90),Z7782,Z1044⟩,⟨Z1574,Z5358,Z1574,Z1574⟩,⟨(R u109 Z2327 109),Z5867,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u72 Z335 72),Z3553,Z7461,(R u72 Z335 72)⟩,⟨Z1188,(R Z4939 u90 90),Z1188,Z1188⟩,⟨(R u16 Z1644 16),(R Z5459 u86 86),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2591 49),Z6442,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z611,Z3738,Z7572,Z611⟩,⟨Z1322,(R Z5021 u102 102),Z1322,Z1322⟩,⟨Z1889,Z5567,Z1889,Z1889⟩,⟨(R u120 Z2819 120),Z6793,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z959,Z4084,Z7657,Z959⟩,⟨Z1437,Z5252,Z1437,Z1437⟩,⟨(R Z2206 u110 110),Z5710,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u107 Z3045 107),Z7109,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z88,Z3382,Z7411,Z88⟩,⟨Z1096,Z4528,(R Z7814 u128 128),Z1096⟩,⟨Z1590,(R Z5382 u102 102),Z1590,Z1590⟩,⟨(R u16 Z2455 16),Z6182,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3594,Z7481,(R (R u72 Z404 72) u80 80)⟩,⟨Z1212,(R (R Z4958 u86 86) u102 102),Z1212,Z1212⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5481 u86 86) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2649 u56 56),Z6536,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u109 Z663 109),Z3794,Z7591,(R u109 Z663 109)⟩,⟨Z1381,Z5048,Z1381,Z1381⟩,⟨Z2015,(R Z5610 u90 90),Z2015,Z2015⟩,⟨(R u120 Z2876 120),Z6821,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z988 u81 81),(R Z4224 u102 102),Z7690,(R Z988 u81 81)⟩,⟨Z1464,Z5276,Z1464,Z1464⟩,⟨(R u107 Z2234 107),Z5746,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3093,Z7194,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,Z7427,(R u65 Z130 65)⟩,⟨Z1153,Z4604,Z1153,Z1153⟩,⟨Z1610,(R (R Z5418 u86 86) u90 90),Z1610,Z1610⟩,⟨(R u113 Z2511 113),Z6316,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3641,Z7512,(R u78 Z492 78)⟩,⟨(R u120 (R u72 Z1247 72) 120),(R Z4980 u90 90),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R u107 Z1818 107),(R Z5510 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2672 120),Z6612,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z776,Z3848,Z7608,Z776⟩,⟨Z1399,(R Z5210 u86 86),Z1399,Z1399⟩,⟨Z2049,(R Z5633 u90 90),Z2049,Z2049⟩,⟨(R u113 Z2928 113),Z6852,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1005,Z4304,Z7718,Z1005⟩,⟨Z1494,Z5311,Z1494,Z1494⟩,⟨(R u43 Z2250 43),Z5773,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3143 109),Z7229,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3512,Z7445,(R u72 Z184 72)⟩,⟨Z1170,Z4921,Z1170,Z1170⟩,⟨Z1626,(R (R Z5436 u86 86) u90 90),Z1626,Z1626⟩,⟨(R u113 Z2549 113),(R Z6400 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3684,Z7536,(R u107 Z558 107)⟩,⟨(R (R Z1305 u81 81) u90 90),Z5001,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z1858,Z5529,Z1858,Z1858⟩,⟨(R u113 Z2726 113),Z6753,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z898,Z3884,Z7635,Z898⟩,⟨Z1420,Z5230,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5667,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 Z2983 126),Z7051,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z1026,(R Z4368 u86 86),Z7754,Z1026⟩,⟨Z1520,Z5330,Z1520,Z1520⟩,⟨(R u45 Z2300 45),(R Z5817 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3220,Z7250,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3322,(R Z7292 u128 128),(R u1 Z12 1)⟩,⟨Z1057,(R Z4460 u90 90),Z7788,Z1057⟩,⟨Z1578,Z5364,Z1578,Z1578⟩,⟨(R u45 Z2334 45),Z5984,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z346,Z3570,Z7466,Z346⟩,⟨Z1192,Z4943,Z1192,Z1192⟩,⟨Z1653,(R (R Z5465 u86 86) u102 102),Z1653,Z1653⟩,⟨(R u113 Z2605 113),Z6456,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z615,Z3759,Z7576,Z615⟩,⟨Z1326,Z5026,Z1326,Z1326⟩,⟨(R u109 Z1930 109),Z5585,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2823 120),Z6798,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z968,Z4100,(R Z7666 u128 128),Z968⟩,⟨Z1446,Z5258,Z1446,Z1446⟩,⟨(R u43 Z2214 43),Z5716,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3063,Z7140,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,Z7415,(R u1 Z92 1)⟩,⟨Z1102,Z4552,(R Z7826 u128 128),Z1102⟩,⟨Z1594,Z5389,Z1594,Z1594⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),Z6296,(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z3601,(R Z7488 u128 128),(R u65 Z440 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4963 u86 86),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1754,(R (R Z5487 u86 86) u102 102),Z1754,Z1754⟩,⟨(R Z2653 u56 56),Z6548,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3800,Z7595,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1386,Z5194,Z1386,Z1386⟩,⟨Z2021,(R Z5616 u90 90),Z2021,Z2021⟩,⟨(R u120 Z2885 120),(R Z6828 u128 128),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z992,Z4244,Z7695,Z992⟩,⟨Z1468,Z5280,Z1468,Z1468⟩,⟨(R u107 Z2238 107),Z5755,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3100 u128 128),(R Z7201 u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3488,Z7431,Z161⟩,⟨Z1157,(R Z4628 u102 102),Z1157,Z1157⟩,⟨Z1614,(R Z5422 u86 86),Z1614,Z1614⟩,⟨(R u113 Z2516 113),Z6334,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3647,(R Z7521 u128 128),(R u43 Z519 43)⟩,⟨Z1261,(R Z4984 u90 90),Z1261,Z1261⟩,⟨(R u107 Z1830 107),(R Z5514 u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2681,(R Z6628 u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z796 16),Z3860,Z7612,(R u16 Z796 16)⟩,⟨Z1407,(R (R Z5214 u86 86) u102 102),Z1407,Z1407⟩,⟨Z2060,(R Z5640 u90 90),Z2060,Z2060⟩,⟨Z2942,Z6857,Z2942,Z2942⟩⟩,⟨⟨Z1009,(R Z4328 u86 86),Z7728,Z1009⟩,⟨Z1501,(R Z5316 u86 86),Z1501,Z1501⟩,⟨(R u107 Z2270 107),Z5780,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3151 109),Z7236,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3524,Z7449,(R Z191 u66 66)⟩,⟨Z1175,Z4925,Z1175,Z1175⟩,⟨Z1630,(R Z5443 u86 86),Z1630,Z1630⟩,⟨(R u113 Z2553 113),Z6410,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3694,Z7541,(R u16 Z570 16)⟩,⟨Z1310,Z5005,Z1310,Z1310⟩,⟨Z1864,Z5541,Z1864,Z1864⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6780,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z907,Z3891,Z7643,Z907⟩,⟨Z1424,(R Z5237 u90 90),Z1424,Z1424⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5677,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2999,Z7073,Z2999,Z2999⟩⟩,⟨⟨Z1030,Z4384,Z7764,Z1030⟩,⟨(R Z1540 u14 14),(R Z5340 u90 90),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2309 45),(R Z5825 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3236,(R Z7256 u128 128),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,Z7401,(R u65 Z27 65)⟩,⟨Z1067,Z4488,(R Z7796 u128 128),Z1067⟩,⟨Z1582,Z5372,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6028 u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3578,Z7472,(R u72 (R u70 Z383 70) 72)⟩,⟨Z1196,Z4949,Z1196,Z1196⟩,⟨(R Z1673 u128 128),(R Z5470 u86 86),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2616 113),Z6472,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3763,Z7580,(R u45 Z634 45)⟩,⟨Z1330,(R Z5031 u102 102),Z1330,Z1330⟩,⟨Z1955,(R Z5595 u90 90),Z1955,Z1955⟩,⟨Z2832,(R Z6805 u128 128),Z2832,Z2832⟩⟩,⟨⟨Z979,Z4192,Z7676,Z979⟩,⟨Z1456,Z5263,Z1456,Z1456⟩,⟨(R u43 Z2225 43),(R Z5726 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3073,Z7147,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,Z7419,(R u65 Z115 65)⟩,⟨Z1110,Z4568,Z1110,Z1110⟩,⟨Z1602,Z5398,Z1602,Z1602⟩,⟨(R u49 Z2495 49),Z6302,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z459,Z3614,Z7495,Z459⟩,⟨(R u72 Z1233 72),Z4968,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z5493 u86 86),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u120 Z2661 120),Z6572,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u16 Z732 16),Z3818,Z7599,(R u16 Z732 16)⟩,⟨Z1390,Z5198,Z1390,Z1390⟩,⟨Z2035,(R Z5622 u90 90),Z2035,Z2035⟩,⟨(R (R u120 Z2890 120) u128 128),Z6839,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z996,(R Z4263 u90 90),(R Z7704 u128 128),Z996⟩,⟨Z1477,(R Z5287 u102 102),Z1477,Z1477⟩,⟨Z2242,(R Z5761 u102 102),Z2242,Z2242⟩,⟨(R Z3104 u128 128),Z7218,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨Z165,Z3495,Z7435,Z165⟩,⟨Z1161,Z4652,Z1161,Z1161⟩,⟨Z1618,(R Z5426 u86 86),Z1618,Z1618⟩,⟨(R u49 Z2523 49),(R Z6346 u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3656,Z7526,(R u107 Z542 107)⟩,⟨Z1279,(R Z4990 u90 90),Z1279,Z1279⟩,⟨Z1840,(R Z5520 u90 90),Z1840,Z1840⟩,⟨(R u113 Z2708 113),Z6668,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z3864,Z7621,(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1411,(R Z5219 u86 86),Z1411,Z1411⟩,⟨(R u72 Z2082 72),(R Z5651 u90 90),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2961,Z6869,Z2961,Z2961⟩⟩,⟨⟨Z1018,(R Z4336 u86 86),Z7736,Z1018⟩,⟨Z1509,(R Z5320 u86 86),Z1509,Z1509⟩,⟨(R u107 Z2274 107),(R Z5791 u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3202 126),Z7240,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨Z320,Z3538,Z7453,Z320⟩,⟨Z1179,(R Z4929 u102 102),Z1179,Z1179⟩,⟨Z1634,(R Z5447 u86 86),Z1634,Z1634⟩,⟨(R u113 Z2557 113),Z6420,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3715,Z7552,(R u16 Z582 16)⟩,⟨Z1314,Z5011,Z1314,Z1314⟩,⟨Z1877,Z5546,Z1877,Z1877⟩,⟨Z2804,Z6784,Z2804,Z2804⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u86 86),(R Z4061 u86 86),Z7649,(R (R (R Z932 u66 66) u81 81) u86 86)⟩,⟨Z1428,(R Z5241 u90 90),Z1428,Z1428⟩,⟨Z2177,Z5688,Z2177,Z2177⟩,⟨(R u107 Z3028 107),(R Z7094 u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1034,Z4404,Z7770,Z1034⟩,⟨(R (R Z1544 u14 14) u62 62),(R (R Z5344 u90 90) u102 102),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u109 Z2319 109),(R Z5836 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3260 u128 128),Z7263,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3351,Z7406,(R u1 Z39 1)⟩,⟨(R (R Z1090 u81 81) u86 86),Z4512,(R Z7802 u128 128),(R (R Z1090 u81 81) u86 86)⟩,⟨Z1586,Z5376,Z1586,Z1586⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6140,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3585,Z7477,(R u72 (R u70 Z391 70) 72)⟩,⟨Z1201,(R Z4954 u86 86),Z1201,Z1201⟩,⟨(R (R Z1677 u80 80) u128 128),(R Z5475 u86 86),(R (R Z1677 u80 80) u128 128),(R (R Z1677 u80 80) u128 128)⟩,⟨Z2636,Z6494,Z2636,Z2636⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3769,(R Z7587 u128 128),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1361,Z5039,Z1361,Z1361⟩,⟨(R Z1969 u6 6),(R Z5603 u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u120 Z2869 120),Z6812,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z983 u81 81),Z4208,(R Z7684 u128 128),(R Z983 u81 81)⟩,⟨(R Z1460 u90 90),(R Z5269 u102 102),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2229 107),Z5733,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3077,Z7190,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3460,Z7423,(R u65 Z125 65)⟩,⟨Z1149,Z4580,Z1149,Z1149⟩,⟨Z1606,Z5407,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6308,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z479,Z3620,Z7503,Z479⟩,⟨(R u120 (R u72 Z1237 72) 120),Z4973,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u43 Z1789 43),(R Z5500 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2666 120),(R Z6599 u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z772 u80 80),Z3830,Z7603,(R Z772 u80 80)⟩,⟨Z1394,Z5205,Z1394,Z1394⟩,⟨Z2044,(R (R Z5627 u90 90) u102 102),Z2044,Z2044⟩,⟨(R u49 Z2902 49),Z6848,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1001,(R Z4284 u102 102),(R Z7711 u128 128),Z1001⟩,⟨Z1489,Z5300,Z1489,Z1489⟩,⟨(R u43 Z2246 43),(R Z5767 u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7225,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3501,Z7440,(R u72 Z173 72)⟩,⟨Z1165,Z4676,Z1165,Z1165⟩,⟨Z1622,(R (R Z5432 u86 86) u90 90),Z1622,Z1622⟩,⟨(R u49 Z2528 49),Z6354,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3675,Z7532,(R u107 Z551 107)⟩,⟨Z1299,(R Z4994 u102 102),Z1299,Z1299⟩,⟨Z1849,(R Z5524 u102 102),Z1849,Z1849⟩,⟨(R u113 Z2718 113),(R Z6712 u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3880,(R Z7629 u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1416,Z5224,Z1416,Z1416⟩,⟨(R u72 Z2093 72),Z5662,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R Z2971 u62 62),(R Z6873 u128 128),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z1022,(R Z4349 u86 86),Z7746,Z1022⟩,⟨Z1515,(R Z5326 u86 86),Z1515,Z1515⟩,⟨(R u107 Z2278 107),Z5802,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R Z3209 u110 110) 126),Z7246,(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3545,Z7457,(R u72 Z331 72)⟩,⟨Z1184,Z4934,Z1184,Z1184⟩,⟨Z1638,(R Z5454 u86 86),Z1638,Z1638⟩,⟨(R u49 Z2576 49),Z6434,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z594,Z3722,Z7568,Z594⟩,⟨Z1318,Z5015,Z1318,Z1318⟩,⟨Z1885,Z5554,Z1885,Z1885⟩,⟨(R u120 Z2815 120),Z6789,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z941,Z4068,Z7653,Z941⟩,⟨Z1432,Z5247,Z1432,Z1432⟩,⟨Z2201,Z5699,Z2201,Z2201⟩,⟨(R u107 Z3037 107),Z7102,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1038,(R Z4428 u90 90),Z7776,Z1038⟩,⟨(R u126 (R u78 Z1555 78) 126),(R Z5349 u90 90),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u109 Z2323 109),Z5851,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3270,(R Z7271 u128 128),Z3270,Z3270⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,(R Z7286 u128 128),(R u1 Z4 1)⟩,⟨Z1050,(R Z4448 u90 90),Z7783,Z1050⟩,⟨Z1575,Z5360,Z1575,Z1575⟩,⟨(R (R u109 Z2328 109) u110 110),Z5972,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨(R u72 Z336 72),Z3555,Z7462,(R u72 Z336 72)⟩,⟨Z1189,Z4940,Z1189,Z1189⟩,⟨(R u16 Z1645 16),(R Z5461 u86 86),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2602 113),(R Z6446 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z612 u80 80),Z3739,Z7573,(R Z612 u80 80)⟩,⟨Z1323,Z5022,Z1323,Z1323⟩,⟨Z1890,Z5572,Z1890,Z1890⟩,⟨(R u120 Z2820 120),Z6794,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z960,Z4088,Z7658,Z960⟩,⟨Z1439,Z5253,Z1439,Z1439⟩,⟨(R u43 Z2211 43),Z5711,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3047,Z7132,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3388,Z7412,(R u1 Z89 1)⟩,⟨Z1097,Z4532,(R Z7817 u128 128),Z1097⟩,⟨Z1591,Z5383,Z1591,Z1591⟩,⟨Z2456,Z6191,Z2456,Z2456⟩⟩,⟨⟨Z406,Z3595,(R Z7482 u128 128),Z406⟩,⟨(R Z1222 u8 8),(R Z4959 u86 86),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5482 u86 86) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2650 u56 56),Z6538,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3795,Z7592,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1382,Z5050,Z1382,Z1382⟩,⟨Z2017,(R Z5611 u90 90),Z2017,Z2017⟩,⟨(R u120 Z2878 120),Z6823,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z989,Z4228,Z7691,Z989⟩,⟨(R Z1465 u90 90),(R Z5277 u102 102),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2235 107),Z5751,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3094,Z7196,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z139,Z3467,Z7428,Z139⟩,⟨Z1154,Z4612,Z1154,Z1154⟩,⟨Z1611,(R Z5419 u86 86),Z1611,Z1611⟩,⟨(R u113 Z2512 113),Z6318,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3642,Z7514,(R u78 Z498 78)⟩,⟨Z1254,(R Z4981 u90 90),Z1254,Z1254⟩,⟨(R u107 Z1819 107),(R Z5511 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2673 120),Z6618,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u16 Z783 16),Z3854,Z7609,(R u16 Z783 16)⟩,⟨Z1400,(R Z5211 u86 86),Z1400,Z1400⟩,⟨Z2050,(R Z5635 u90 90),Z2050,Z2050⟩,⟨(R u113 Z2930 113),Z6853,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z1006,Z4312,Z7721,Z1006⟩,⟨Z1497,(R Z5313 u86 86),Z1497,Z1497⟩,⟨(R u43 Z2251 43),Z5774,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3145 109),Z7231,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3517,Z7446,(R u72 Z185 72)⟩,⟨Z1172,(R Z4922 u86 86),Z1172,Z1172⟩,⟨Z1627,(R (R Z5438 u86 86) u90 90),Z1627,Z1627⟩,⟨(R u113 Z2550 113),Z6402,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z559,Z3686,(R Z7538 u128 128),Z559⟩,⟨(R Z1306 u81 81),Z5002,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z1859,Z5531,Z1859,Z1859⟩,⟨Z2734,Z6758,Z2734,Z2734⟩⟩,⟨⟨Z904,Z3885,Z7639,Z904⟩,⟨Z1421,Z5234,Z1421,Z1421⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5669,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2984 126),Z7069,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z1027,(R Z4372 u90 90),Z7757,Z1027⟩,⟨Z1521,Z5335,Z1521,Z1521⟩,⟨(R u45 Z2306 45),(R Z5818 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3232,Z7251,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3324,Z7398,(R u1 Z14 1)⟩,⟨Z1063,(R Z4468 u90 90),(R Z7790 u128 128),Z1063⟩,⟨Z1579,Z5367,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5992,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z352 u69 69),Z3572,(R Z7467 u128 128),(R Z352 u69 69)⟩,⟨Z1193,(R Z4944 u102 102),Z1193,Z1193⟩,⟨Z1656,(R Z5466 u86 86),Z1656,Z1656⟩,⟨(R u113 Z2612 113),Z6458,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3760,(R Z7577 u128 128),(R Z616 u80 80)⟩,⟨Z1327,Z5028,Z1327,Z1327⟩,⟨(R (R Z1939 u69 69) u102 102),(R Z5587 u90 90),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2828,Z6800,Z2828,Z2828⟩⟩,⟨⟨Z969,Z4104,Z7667,Z969⟩,⟨Z1447,Z5259,Z1447,Z1447⟩,⟨(R u43 Z2222 43),Z5720,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3065,Z7141,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3418,Z7416,(R u1 Z100 1)⟩,⟨Z1104,Z4556,Z7835,Z1104⟩,⟨Z1599,(R Z5392 u102 102),Z1599,Z1599⟩,⟨(R (R Z2486 u80 80) u128 128),Z6298,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z3608,Z7489,(R u65 Z446 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4965 u86 86),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1755,(R Z5488 u86 86),Z1755,Z1755⟩,⟨(R Z2654 u56 56),Z6562,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z3810,(R Z7596 u128 128),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1387,(R Z5195 u90 90),Z1387,Z1387⟩,⟨Z2022,(R (R Z5617 u90 90) u102 102),Z2022,Z2022⟩,⟨(R (R u120 Z2887 120) u128 128),Z6830,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z993,Z4252,(R Z7696 u128 128),Z993⟩,⟨Z1471,Z5282,Z1471,Z1471⟩,⟨(R u107 Z2239 107),Z5756,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3101 u128 128),Z7215,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3489,Z7432,(R Z162 u8 8)⟩,⟨Z1158,(R Z4632 u102 102),Z1158,Z1158⟩,⟨Z1615,(R (R Z5423 u86 86) u102 102),Z1615,Z1615⟩,⟨(R u113 Z2518 113),Z6336,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3652,Z7522,(R u43 Z522 43)⟩,⟨Z1267,(R Z4985 u90 90),Z1267,Z1267⟩,⟨Z1833,(R Z5515 u90 90),Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z6630,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z3861,(R Z7617 u128 128),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1408,(R Z5215 u86 86),Z1408,Z1408⟩,⟨(R (R Z2072 u8 8) u56 56),(R Z5642 u90 90),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨Z2946,Z6858,Z2946,Z2946⟩⟩,⟨⟨Z1015,(R Z4329 u86 86),(R Z7729 u128 128),Z1015⟩,⟨Z1503,(R Z5317 u86 86),Z1503,Z1503⟩,⟨(R u107 Z2271 107),Z5782,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3189 126),(R Z7237 u128 128),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3525,Z7450,(R u1 Z206 1)⟩,⟨Z1176,Z4926,Z1176,Z1176⟩,⟨(R u16 Z1631 16),(R Z5444 u86 86),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2554 113),Z6414,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3707,Z7543,(R u16 Z576 16)⟩,⟨Z1311,Z5006,Z1311,Z1311⟩,⟨Z1866,Z5542,Z1866,Z1866⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6781,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z908,Z3892,Z7644,Z908⟩,⟨Z1425,(R Z5238 u90 90),Z1425,Z1425⟩,⟨Z2155,Z5679,Z2155,Z2155⟩,⟨(R u43 Z3005 43),Z7080,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1031,Z4388,(R Z7765 u128 128),Z1031⟩,⟨(R Z1541 u62 62),(R Z5341 u90 90),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2310 45),(R Z5827 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3237,Z7257,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3335,Z7402,(R u65 Z32 65)⟩,⟨Z1068,Z4492,Z7797,Z1068⟩,⟨Z1583,Z5373,Z1583,Z1583⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6118,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u72 Z385 72),Z3579,(R Z7473 u128 128),(R u72 Z385 72)⟩,⟨Z1197,Z4951,Z1197,Z1197⟩,⟨(R (R Z1674 u80 80) u128 128),(R Z5472 u86 86),(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨(R u113 Z2617 113),Z6480,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u45 Z637 45),Z3764,Z7584,(R u45 Z637 45)⟩,⟨Z1331,(R Z5035 u102 102),Z1331,Z1331⟩,⟨Z1964,(R Z5597 u90 90),Z1964,Z1964⟩,⟨Z2833,Z6806,Z2833,Z2833⟩⟩,⟨⟨Z980,(R Z4196 u86 86),Z7678,Z980⟩,⟨Z1457,Z5265,Z1457,Z1457⟩,⟨(R u107 Z2226 107),(R Z5727 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3074,Z7149,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3436,Z7420,(R u65 Z116 65)⟩,⟨Z1113,Z4569,Z1113,Z1113⟩,⟨Z1603,Z5400,Z1603,Z1603⟩,⟨(R u49 Z2496 49),Z6303,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z463,Z3616,Z7496,Z463⟩,⟨(R u120 Z1234 120),Z4970,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z1781 u66 66),(R Z5494 u86 86),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2663,Z6580,Z2663,Z2663⟩⟩,⟨⟨Z750,Z3823,Z7600,Z750⟩,⟨Z1391,Z5199,Z1391,Z1391⟩,⟨Z2038,(R Z5624 u90 90),Z2038,Z2038⟩,⟨(R (R u120 Z2891 120) u128 128),Z6840,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z998,Z4272,Z7705,Z998⟩,⟨Z1483,(R Z5291 u102 102),Z1483,Z1483⟩,⟨(R u43 Z2243 43),(R Z5762 u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,Z7219,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3496,Z7436,(R Z166 u8 8)⟩,⟨Z1162,Z4656,Z1162,Z1162⟩,⟨Z1619,(R Z5428 u86 86),Z1619,Z1619⟩,⟨(R u49 Z2524 49),(R Z6348 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3671,Z7527,(R u107 Z545 107)⟩,⟨Z1292,Z4991,Z1292,Z1292⟩,⟨Z1841,Z5521,Z1841,Z1841⟩,⟨(R u113 Z2712 113),(R Z6670 u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3866,(R Z7622 u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1413,(R Z5221 u86 86),Z1413,Z1413⟩,⟨(R u120 Z2083 120),Z5653,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2962,Z6870,Z2962,Z2962⟩⟩,⟨⟨Z1019,(R (R Z4340 u86 86) u102 102),Z7739,Z1019⟩,⟨Z1510,(R Z5321 u86 86),Z1510,Z1510⟩,⟨(R u107 Z2275 107),(R Z5793 u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z7241,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3540,Z7454,(R Z321 u8 8)⟩,⟨Z1180,Z4930,Z1180,Z1180⟩,⟨(R u16 Z1635 16),(R Z5449 u86 86),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2558 113),Z6422,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z583 16),Z3716,Z7558,(R u16 Z583 16)⟩,⟨Z1315,Z5012,Z1315,Z1315⟩,⟨Z1879,Z5548,Z1879,Z1879⟩,⟨Z2807,Z6785,Z2807,Z2807⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u90 90),(R Z4063 u86 86),Z7650,(R (R (R Z933 u66 66) u81 81) u90 90)⟩,⟨Z1429,(R Z5242 u90 90),Z1429,Z1429⟩,⟨Z2178,Z5693,Z2178,Z2178⟩,⟨(R u107 Z3031 107),Z7095,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z1035,Z4412,Z7771,Z1035⟩,⟨(R (R Z1545 u14 14) u62 62),(R Z5345 u90 90),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u109 Z2320 109),Z5838,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3261 u128 128),(R Z7264 u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3353,Z7408,(R u1 Z43 1)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u86 86),Z4516,Z7803,(R (R (R Z1091 u69 69) u81 81) u86 86)⟩,⟨Z1587,Z5377,Z1587,Z1587⟩,⟨Z2435,Z6160,Z2435,Z2435⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3589,(R Z7478 u128 128),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1202,(R Z4955 u86 86),Z1202,Z1202⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5476 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2637,Z6526,Z2637,Z2637⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3773,Z7588,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1362,Z5042,Z1362,Z1362⟩,⟨Z2002,(R Z5607 u90 90),Z2002,Z2002⟩,⟨(R u120 Z2870 120),(R Z6817 u128 128),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z984 u81 81),Z4212,(R Z7687 u128 128),(R Z984 u81 81)⟩,⟨(R Z1461 u90 90),Z5271,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2230 107),Z5738,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3078,Z7191,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,Z7424,(R u65 Z126 65)⟩,⟨Z1150,Z4588,Z1150,Z1150⟩,⟨Z1607,Z5409,Z1607,Z1607⟩,⟨(R u113 Z2507 113),Z6310,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3633,Z7506,(R Z480 u14 14)⟩,⟨(R u72 Z1244 72),Z4974,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u43 Z1793 43),(R Z5502 u86 86),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 Z2667 120),(R Z6600 u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z773 u80 80),Z3835,(R Z7604 u128 128),(R Z773 u80 80)⟩,⟨Z1395,Z5207,Z1395,Z1395⟩,⟨Z2046,(R (R Z5629 u90 90) u102 102),Z2046,Z2046⟩,⟨Z2916,Z6849,Z2916,Z2916⟩⟩,⟨⟨Z1002,Z4288,Z7712,Z1002⟩,⟨Z1490,Z5302,Z1490,Z1490⟩,⟨(R u43 Z2247 43),Z5768,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7226 u128 128),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3503,Z7442,(R u72 Z174 72)⟩,⟨Z1166,Z4700,Z1166,Z1166⟩,⟨Z1623,(R (R Z5433 u86 86) u90 90),Z1623,Z1623⟩,⟨(R u49 Z2529 49),Z6356,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3680,Z7533,(R u107 Z554 107)⟩,⟨(R (R Z1301 u81 81) u90 90),Z4996,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z1850,Z5525,Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z6739,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z883,Z3881,(R Z7632 u128 128),Z883⟩,⟨Z1417,Z5225,Z1417,Z1417⟩,⟨(R u120 (R u72 Z2094 72) 120),Z5663,(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨(R Z2972 u62 62),Z6875,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z1023,(R Z4351 u86 86),(R Z7747 u128 128),Z1023⟩,⟨Z1516,(R Z5327 u90 90),Z1516,Z1516⟩,⟨Z2294,Z5808,Z2294,Z2294⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z7247 u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3546,Z7458,(R u72 Z332 72)⟩,⟨Z1185,Z4936,Z1185,Z1185⟩,⟨(R u16 Z1639 16),(R Z5455 u86 86),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2578 49),Z6436,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z599,Z3724,Z7569,Z599⟩,⟨Z1319,Z5016,Z1319,Z1319⟩,⟨Z1886,Z5556,Z1886,Z1886⟩,⟨(R u120 Z2816 120),Z6790,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z943,(R Z4072 u90 90),Z7654,Z943⟩,⟨Z1433,Z5248,Z1433,Z1433⟩,⟨(R Z2202 u110 110),Z5701,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3041 107),Z7104,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1040,(R Z4432 u90 90),Z7777,Z1040⟩,⟨(R u126 (R u78 Z1561 78) 126),(R Z5351 u90 90),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u109 Z2324 109),Z5854,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3271,Z7272,Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,Z7288,(R u1 Z8 1)⟩,⟨Z1051,(R Z4451 u90 90),(R Z7786 u128 128),Z1051⟩,⟨Z1576,Z5362,Z1576,Z1576⟩,⟨(R u45 Z2330 45),Z5976,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z343,Z3559,Z7463,Z343⟩,⟨Z1190,Z4941,Z1190,Z1190⟩,⟨Z1647,(R Z5463 u86 86),Z1647,Z1647⟩,⟨(R u113 Z2603 113),Z6449,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3756,Z7574,(R Z613 u80 80)⟩,⟨Z1324,Z5023,Z1324,Z1324⟩,⟨(R u45 Z1892 45),Z5578,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2821 120),Z6796,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z962,(R Z4092 u102 102),(R Z7659 u128 128),Z962⟩,⟨Z1444,Z5255,Z1444,Z1444⟩,⟨(R u43 Z2212 43),Z5712,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3052,Z7134,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3390,Z7413,(R u1 Z90 1)⟩,⟨Z1099,Z4536,Z7821,Z1099⟩,⟨Z1592,Z5385,Z1592,Z1592⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6230 u128 128),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u1 Z408 1),Z3598,Z7484,(R u1 Z408 1)⟩,⟨(R Z1223 u56 56),(R Z4960 u86 86),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1731,(R (R Z5483 u86 86) u102 102),Z1731,Z1731⟩,⟨(R Z2651 u56 56),Z6540,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u78 Z703 78),Z3797,Z7593,(R u78 Z703 78)⟩,⟨Z1383,Z5055,Z1383,Z1383⟩,⟨Z2018,(R Z5612 u90 90),Z2018,Z2018⟩,⟨(R u120 Z2879 120),Z6824,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z990,Z4232,Z7693,Z990⟩,⟨Z1466,Z5278,Z1466,Z1466⟩,⟨(R u107 Z2236 107),(R Z5753 u102 102),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3098,Z7198,Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z141,Z3471,Z7429,Z141⟩,⟨Z1155,Z4620,Z1155,Z1155⟩,⟨Z1612,(R Z5420 u86 86),Z1612,Z1612⟩,⟨(R u113 Z2513 113),Z6320,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z3644,Z7516,(R (R Z509 u66 66) u90 90)⟩,⟨Z1255,(R Z4982 u90 90),Z1255,Z1255⟩,⟨(R u107 Z1827 107),(R Z5512 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2674,Z6620,Z2674,Z2674⟩⟩,⟨⟨(R u16 Z784 16),Z3858,Z7610,(R u16 Z784 16)⟩,⟨Z1403,(R Z5212 u86 86),Z1403,Z1403⟩,⟨Z2051,(R Z5637 u90 90),Z2051,Z2051⟩,⟨(R u113 Z2934 113),(R Z6855 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1007,(R Z4316 u86 86),(R Z7722 u128 128),Z1007⟩,⟨Z1498,(R (R Z5314 u86 86) u90 90),Z1498,Z1498⟩,⟨(R u43 Z2252 43),Z5776,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3147 109),Z7232,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3519,Z7447,(R u72 Z186 72)⟩,⟨Z1173,Z4923,Z1173,Z1173⟩,⟨(R u16 Z1628 16),(R (R Z5440 u86 86) u90 90),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2551 113),Z6404,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z565,Z3688,Z7539,Z565⟩,⟨Z1308,Z5003,Z1308,Z1308⟩,⟨Z1862,Z5532,Z1862,Z1862⟩,⟨(R (R Z2756 u56 56) u62 62),Z6762,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z905,Z3886,Z7641,Z905⟩,⟨Z1422,(R Z5235 u90 90),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5671,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2989 126),Z7070,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z1028,Z4376,(R Z7758 u128 128),Z1028⟩,⟨Z1524,Z5337,Z1524,Z1524⟩,⟨(R u45 Z2307 45),(R Z5822 u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3234,Z7253,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z7399,(R u1 Z18 1)⟩,⟨Z1064,Z4472,(R Z7793 u128 128),Z1064⟩,⟨Z1580,Z5368,Z1580,Z1580⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6006,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3574,Z7468,(R u72 (R u70 Z380 70) 72)⟩,⟨Z1194,Z4946,Z1194,Z1194⟩,⟨Z1662,(R Z5467 u86 86),Z1662,Z1662⟩,⟨(R u113 Z2613 113),Z6460,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3761,Z7578,(R Z617 u80 80)⟩,⟨Z1328,(R Z5029 u102 102),Z1328,Z1328⟩,⟨Z1944,(R Z5588 u90 90),Z1944,Z1944⟩,⟨Z2830,Z6801,Z2830,Z2830⟩⟩,⟨⟨Z970,Z4112,(R Z7672 u128 128),Z970⟩,⟨Z1448,Z5261,Z1448,Z1448⟩,⟨(R u43 Z2223 43),Z5722,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3067,Z7142,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3432,Z7417,(R u1 Z101 1)⟩,⟨Z1106,(R Z4560 u102 102),(R Z7848 u128 128),Z1106⟩,⟨Z1600,(R Z5394 u102 102),Z1600,Z1600⟩,⟨(R u49 Z2490 49),Z6300,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3609,Z7491,(R u65 Z449 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4966 u90 90),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1771,(R Z5489 u86 86),Z1771,Z1771⟩,⟨(R u120 Z2659 120),(R Z6568 u128 128),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z724,Z3813,Z7597,Z724⟩,⟨Z1388,Z5196,Z1388,Z1388⟩,⟨Z2025,(R Z5618 u90 90),Z2025,Z2025⟩,⟨(R (R u120 Z2888 120) u128 128),Z6833,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z994,(R Z4256 u86 86),Z7699,Z994⟩,⟨Z1472,Z5284,Z1472,Z1472⟩,⟨(R u107 Z2240 107),Z5758,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3102,Z7216,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3491,(R Z7433 u128 128),(R Z163 u8 8)⟩,⟨Z1159,(R Z4640 u102 102),Z1159,Z1159⟩,⟨Z1616,(R Z5424 u86 86),Z1616,Z1616⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6342,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3653,Z7523,(R u43 Z531 43)⟩,⟨Z1276,(R Z4986 u90 90),Z1276,Z1276⟩,⟨Z1837,(R Z5516 u90 90),Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R Z6649 u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z3862,Z7619,(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1409,(R Z5216 u86 86),Z1409,Z1409⟩,⟨(R (R Z2074 u8 8) u56 56),(R Z5644 u90 90),(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨Z2950,Z6863,Z2950,Z2950⟩⟩,⟨⟨Z1016,(R Z4331 u86 86),(R Z7732 u128 128),Z1016⟩,⟨Z1506,(R Z5318 u86 86),Z1506,Z1506⟩,⟨(R u107 Z2272 107),Z5787,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3191 126),Z7238,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨Z300,Z3528,Z7451,Z300⟩,⟨Z1177,Z4927,Z1177,Z1177⟩,⟨Z1632,(R Z5445 u86 86),Z1632,Z1632⟩,⟨(R u113 Z2555 113),Z6416,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3708,Z7544,(R u16 Z577 16)⟩,⟨Z1312,Z5007,Z1312,Z1312⟩,⟨Z1873,(R Z5543 u102 102),Z1873,Z1873⟩,⟨Z2787,Z6782,Z2787,Z2787⟩⟩,⟨⟨(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90),Z4056,Z7645,(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90)⟩,⟨Z1426,(R (R Z5239 u90 90) u102 102),Z1426,Z1426⟩,⟨Z2175,(R Z5682 u102 102),Z2175,Z2175⟩,⟨(R u43 Z3009 43),(R Z7081 u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1032,(R Z4392 u102 102),(R Z7768 u128 128),Z1032⟩,⟨(R (R Z1542 u14 14) u62 62),(R Z5342 u90 90),(R (R Z1542 u14 14) u62 62),(R (R Z1542 u14 14) u62 62)⟩,⟨(R u45 Z2311 45),(R Z5829 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3255,Z7258,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3337,Z7403,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1083,Z4496,Z7798,Z1083⟩,⟨Z1584,(R Z5374 u102 102),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6120,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u72 Z386 72),Z3581,Z7474,(R u72 Z386 72)⟩,⟨Z1198,(R Z4952 u86 86),Z1198,Z1198⟩,⟨(R (R Z1675 u80 80) u128 128),(R (R Z5473 u86 86) u102 102),(R (R Z1675 u80 80) u128 128),(R (R Z1675 u80 80) u128 128)⟩,⟨Z2626,(R Z6490 u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u45 Z638 45),Z3765,Z7585,(R u45 Z638 45)⟩,⟨Z1333,Z5036,Z1333,Z1333⟩,⟨(R Z1965 u6 6),(R Z5598 u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2839,Z6809,Z2839,Z2839⟩⟩,⟨⟨Z981,Z4200,(R Z7681 u128 128),Z981⟩,⟨Z1458,Z5267,Z1458,Z1458⟩,⟨(R u107 Z2227 107),(R Z5729 u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3075,Z7188,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3437,Z7421,(R u65 Z117 65)⟩,⟨(R Z1116 u6 6),Z4571,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1604,Z5403,Z1604,Z1604⟩,⟨(R u49 Z2499 49),Z6304,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z469,Z3618,(R Z7500 u128 128),Z469⟩,⟨(R u72 Z1235 72),(R Z4971 u102 102),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z1782 u66 66) u102 102),(R Z5496 u86 86),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2664,(R Z6597 u128 128),Z2664,Z2664⟩⟩,⟨⟨Z764,Z3824,Z7601,Z764⟩,⟨Z1392,Z5202,Z1392,Z1392⟩,⟨Z2041,(R (R Z5625 u90 90) u102 102),Z2041,Z2041⟩,⟨(R (R u120 Z2892 120) u128 128),Z6842,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z999,Z4276,Z7708,Z999⟩,⟨Z1487,Z5293,Z1487,Z1487⟩,⟨(R u43 Z2244 43),(R Z5763 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3117 45),Z7223,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3498,Z7437,(R Z167 u8 8)⟩,⟨Z1163,Z4664,Z1163,Z1163⟩,⟨Z1620,(R Z5430 u86 86),Z1620,Z1620⟩,⟨(R u49 Z2525 49),Z6350,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3672,Z7528,(R u107 Z547 107)⟩,⟨Z1293,Z4992,Z1293,Z1293⟩,⟨Z1844,Z5522,Z1844,Z1844⟩,⟨(R u113 Z2713 113),(R Z6688 u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3868,(R Z7626 u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1414,(R Z5222 u90 90),Z1414,Z1414⟩,⟨(R u72 Z2084 72),Z5657,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2968 u62 62),Z6871,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z1020,(R Z4344 u86 86),(R Z7740 u128 128),Z1020⟩,⟨Z1513,(R Z5322 u86 86),Z1513,Z1513⟩,⟨(R u107 Z2276 107),(R Z5795 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),Z7242,(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3542,Z7455,(R Z323 u8 8)⟩,⟨Z1181,Z4931,Z1181,Z1181⟩,⟨Z1636,(R Z5451 u86 86),Z1636,Z1636⟩,⟨Z2574,Z6426,Z2574,Z2574⟩⟩,⟨⟨Z589,Z3718,(R Z7560 u128 128),Z589⟩,⟨Z1316,(R Z5013 u102 102),Z1316,Z1316⟩,⟨Z1883,Z5550,Z1883,Z1883⟩,⟨(R Z2809 u56 56),Z6787,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90),(R Z4064 u86 86),(R Z7651 u128 128),(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90)⟩,⟨Z1430,(R Z5244 u90 90),Z1430,Z1430⟩,⟨Z2179,Z5695,Z2179,Z2179⟩,⟨(R u107 Z3033 107),Z7098,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1036,Z4420,Z7772,Z1036⟩,⟨(R u78 Z1548 78),(R Z5346 u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2321 109),Z5844,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3262 u128 128),Z7266,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3357,Z7409,(R u1 Z44 1)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u86 86),Z4520,Z7804,(R (R (R Z1093 u69 69) u81 81) u86 86)⟩,⟨Z1588,Z5379,Z1588,Z1588⟩,⟨(R u16 Z2451 16),Z6174,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z3591,Z7479,(R u72 (R u70 Z395 70) 72)⟩,⟨Z1203,(R Z4956 u86 86),Z1203,Z1203⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5478 u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2643,(R Z6529 u128 128),Z2643,Z2643⟩⟩,⟨⟨(R u109 Z657 109),Z3774,Z7589,(R u109 Z657 109)⟩,⟨Z1365,Z5044,Z1365,Z1365⟩,⟨Z2003,(R Z5608 u90 90),Z2003,Z2003⟩,⟨(R u120 Z2872 120),Z6819,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z985 u81 81),Z4216,Z7688,(R Z985 u81 81)⟩,⟨(R Z1462 u90 90),Z5272,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2232 107),Z5740,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3082,Z7192,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,Z7425,(R u65 Z127 65)⟩,⟨Z1151,(R Z4592 u102 102),Z1151,Z1151⟩,⟨Z1608,Z5411,Z1608,Z1608⟩,⟨(R u113 Z2508 113),Z6312,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3635,Z7507,(R Z484 u14 14)⟩,⟨(R u120 Z1245 120),Z4978,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1807,(R Z5507 u86 86),Z1807,Z1807⟩,⟨Z2670,Z6606,Z2670,Z2670⟩⟩,⟨⟨(R Z774 u80 80),Z3843,Z7605,(R Z774 u80 80)⟩,⟨Z1397,(R Z5208 u86 86),Z1397,Z1397⟩,⟨Z2047,(R (R Z5631 u90 90) u102 102),Z2047,Z2047⟩,⟨(R u113 Z2921 113),Z6850,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1003,Z4292,Z7713,Z1003⟩,⟨Z1492,Z5304,Z1492,Z1492⟩,⟨(R u43 Z2248 43),Z5769,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7227,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z175,Z3505,(R Z7443 u128 128),Z175⟩,⟨Z1167,Z4708,Z1167,Z1167⟩,⟨Z1624,(R (R Z5434 u86 86) u90 90),Z1624,Z1624⟩,⟨(R u49 Z2531 49),Z6364,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3682,Z7534,(R u107 Z556 107)⟩,⟨(R (R Z1302 u81 81) u90 90),Z4997,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z1853,Z5526,Z1853,Z1853⟩,⟨(R u113 Z2720 113),Z6742,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z894,Z3882,Z7633,Z894⟩,⟨Z1418,Z5226,Z1418,Z1418⟩,⟨(R u120 (R u72 Z2095 72) 120),(R Z5664 u102 102),(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨(R u126 Z2973 126),(R Z6877 u128 128),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z1024,(R Z4352 u86 86),Z7748,Z1024⟩,⟨Z1517,Z5328,Z1517,Z1517⟩,⟨(R u45 Z2297 45),Z5810,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,Z7248,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),Z3547,Z7459,(R u72 Z333 72)⟩,⟨Z1186,(R Z4937 u86 86),Z1186,Z1186⟩,⟨(R u16 Z1641 16),(R (R Z5456 u86 86) u102 102),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2579 49),Z6438,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z605,Z3733,Z7570,Z605⟩,⟨Z1320,Z5018,Z1320,Z1320⟩,⟨Z1887,(R Z5561 u102 102),Z1887,Z1887⟩,⟨(R u120 Z2817 120),Z6791,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z957,Z4076,Z7655,Z957⟩,⟨Z1434,Z5249,Z1434,Z1434⟩,⟨(R Z2203 u110 110),Z5708,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u107 Z3042 107),(R Z7106 u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1041,(R Z4436 u90 90),Z7779,Z1041⟩,⟨Z1572,Z5353,Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z5856,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3274,Z7276,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R Z7289 u128 128),(R u1 Z9 1)⟩,⟨Z1056,(R Z4452 u90 90),Z7787,Z1056⟩,⟨Z1577,Z5363,Z1577,Z1577⟩,⟨(R u45 Z2331 45),Z5978,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z344,Z3564,Z7464,Z344⟩,⟨Z1191,Z4942,Z1191,Z1191⟩,⟨Z1652,(R Z5464 u86 86),Z1652,Z1652⟩,⟨(R u113 Z2604 113),Z6453,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3758,Z7575,(R Z614 u80 80)⟩,⟨Z1325,Z5024,Z1325,Z1325⟩,⟨(R u45 Z1898 45),Z5580,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2822 120),Z6797,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z967,Z4096,Z7663,Z967⟩,⟨Z1445,Z5257,Z1445,Z1445⟩,⟨(R u43 Z2213 43),Z5714,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3057,Z7138,Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,Z7414,(R u1 Z91 1)⟩,⟨Z1100,Z4544,(R Z7822 u128 128),Z1100⟩,⟨Z1593,Z5387,Z1593,Z1593⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(R Z6232 u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z3599,(R Z7485 u128 128),(R u65 Z434 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4961 u86 86),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1742,(R (R Z5485 u86 86) u102 102),Z1742,Z1742⟩,⟨Z2652,Z6545,Z2652,Z2652⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3799,Z7594,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1385,(R Z5193 u86 86),Z1385,Z1385⟩,⟨Z2020,(R Z5614 u90 90),Z2020,Z2020⟩,⟨(R u120 Z2882 120),Z6825,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z991,Z4236,Z7694,Z991⟩,⟨Z1467,Z5279,Z1467,Z1467⟩,⟨(R u107 Z2237 107),Z5754,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3099 u128 128),Z7200,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z156,Z3473,Z7430,Z156⟩,⟨Z1156,(R Z4624 u102 102),Z1156,Z1156⟩,⟨Z1613,(R Z5421 u86 86),Z1613,Z1613⟩,⟨(R u113 Z2515 113),Z6328,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z512,Z3645,Z7517,Z512⟩,⟨Z1260,(R (R Z4983 u90 90) u102 102),Z1260,Z1260⟩,⟨(R u107 Z1828 107),(R (R Z5513 u90 90) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2678,(R Z6626 u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u16 Z787 16),Z3859,(R Z7611 u128 128),(R u16 Z787 16)⟩,⟨Z1404,(R Z5213 u86 86),Z1404,Z1404⟩,⟨Z2054,(R Z5638 u90 90),Z2054,Z2054⟩,⟨(R u113 Z2937 113),Z6856,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1008,(R Z4324 u86 86),(R Z7726 u128 128),Z1008⟩,⟨Z1499,(R Z5315 u86 86),Z1499,Z1499⟩,⟨(R u107 Z2269 107),Z5778,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3150 109),Z7234,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z187,Z3521,Z7448,Z187⟩,⟨Z1174,(R Z4924 u90 90),Z1174,Z1174⟩,⟨Z1629,(R (R Z5442 u86 86) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2552 113),Z6406,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3691,Z7540,(R u16 Z566 16)⟩,⟨Z1309,(R Z5004 u102 102),Z1309,Z1309⟩,⟨Z1863,Z5537,Z1863,Z1863⟩,⟨(R Z2757 u56 56),Z6779,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z906,Z3890,(R Z7642 u128 128),Z906⟩,⟨Z1423,(R Z5236 u90 90),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5675,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2996 u90 90),Z7072,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z1029,Z4380,(R Z7762 u128 128),Z1029⟩,⟨Z1530,Z5339,Z1530,Z1530⟩,⟨(R u45 Z2308 45),(R Z5823 u102 102),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3235,Z7255,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,Z7400,(R u65 Z25 65)⟩,⟨Z1065,Z4476,(R Z7795 u128 128),Z1065⟩,⟨Z1581,Z5370,Z1581,Z1581⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6008,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3575,Z7470,(R u72 (R u70 Z382 70) 72)⟩,⟨Z1195,Z4947,Z1195,Z1195⟩,⟨(R Z1672 u80 80),(R Z5468 u86 86),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2614 113),Z6464,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z618,Z3762,Z7579,Z618⟩,⟨Z1329,(R Z5030 u102 102),Z1329,Z1329⟩,⟨Z1946,(R Z5593 u90 90),Z1946,Z1946⟩,⟨Z2831,Z6803,Z2831,Z2831⟩⟩,⟨⟨Z972,Z4120,Z7674,Z972⟩,⟨Z1449,Z5262,Z1449,Z1449⟩,⟨(R u43 Z2224 43),Z5724,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3070,(R Z7144 u128 128),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3433,Z7418,(R u1 Z104 1)⟩,⟨Z1108,Z4564,(R Z7851 u128 128),Z1108⟩,⟨Z1601,(R Z5396 u102 102),Z1601,Z1601⟩,⟨(R u49 Z2491 49),Z6301,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z455,Z3613,Z7492,Z455⟩,⟨Z1232,Z4967,Z1232,Z1232⟩,⟨(R (R Z1779 u66 66) u102 102),(R Z5491 u86 86),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u120 Z2660 120),Z6570,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u16 Z729 16),Z3816,Z7598,(R u16 Z729 16)⟩,⟨Z1389,Z5197,Z1389,Z1389⟩,⟨Z2032,(R Z5620 u90 90),Z2032,Z2032⟩,⟨(R u120 Z2889 120),Z6837,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z995,Z4260,Z7703,Z995⟩,⟨Z1473,(R Z5286 u102 102),Z1473,Z1473⟩,⟨(R u107 Z2241 107),Z5760,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3103 u128 128),Z7217,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3493,Z7434,(R Z164 u8 8)⟩,⟨Z1160,(R Z4648 u102 102),Z1160,Z1160⟩,⟨Z1617,(R Z5425 u86 86),Z1617,Z1617⟩,⟨Z2522,Z6344,Z2522,Z2522⟩⟩,⟨⟨(R u43 Z532 43),Z3654,Z7525,(R u43 Z532 43)⟩,⟨Z1278,(R Z4988 u90 90),Z1278,Z1278⟩,⟨Z1838,(R Z5518 u90 90),Z1838,Z1838⟩,⟨(R u49 Z2694 49),Z6656,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z3863,Z7620,(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1410,(R Z5217 u86 86),Z1410,Z1410⟩,⟨(R u120 Z2081 120),(R Z5646 u90 90),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2960,(R Z6868 u128 128),Z2960,Z2960⟩⟩,⟨⟨Z1017,(R Z4332 u86 86),Z7733,Z1017⟩,⟨Z1507,(R (R Z5319 u86 86) u102 102),Z1507,Z1507⟩,⟨(R u107 Z2273 107),(R Z5790 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3193 126),Z7239,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨Z315,Z3531,(R Z7452 u128 128),Z315⟩,⟨Z1178,Z4928,Z1178,Z1178⟩,⟨(R u16 Z1633 16),(R (R Z5446 u86 86) u102 102),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2556 113),Z6418,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z579,Z3712,(R Z7545 u128 128),Z579⟩,⟨Z1313,Z5009,Z1313,Z1313⟩,⟨Z1875,Z5545,Z1875,Z1875⟩,⟨Z2801,Z6783,Z2801,Z2801⟩⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),Z4060,Z7648,(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨Z1427,(R Z5240 u90 90),Z1427,Z1427⟩,⟨Z2176,(R Z5684 u102 102),Z2176,Z2176⟩,⟨(R u43 Z3018 43),Z7086,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1033,Z4400,Z7769,Z1033⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5343 u90 90),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 Z2312 45),(R Z5831 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3258 u128 128),Z7259,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3339,Z7405,(R u1 Z38 1)⟩,⟨(R (R (R Z1089 u69 69) u81 81) u86 86),Z4504,Z7799,(R (R (R Z1089 u69 69) u81 81) u86 86)⟩,⟨Z1585,Z5375,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6138,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u72 Z389 72),Z3582,Z7475,(R u72 Z389 72)⟩,⟨Z1199,(R (R Z4953 u86 86) u90 90),Z1199,Z1199⟩,⟨(R (R Z1676 u80 80) u128 128),(R Z5474 u86 86),(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨Z2628,(R Z6492 u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3767,Z7586,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1360,Z5037,Z1360,Z1360⟩,⟨(R Z1967 u6 6),(R Z5601 u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u120 Z2867 120),Z6810,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z982,(R Z4204 u90 90),Z7683,Z982⟩,⟨Z1459,Z5268,Z1459,Z1459⟩,⟨(R u107 Z2228 107),(R Z5731 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3076,Z7189,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3439,(R Z7422 u128 128),(R u65 Z118 65)⟩,⟨Z1148,Z4572,Z1148,Z1148⟩,⟨Z1605,Z5405,Z1605,Z1605⟩,⟨(R u49 Z2505 49),Z6306,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z475,Z3619,Z7501,Z475⟩,⟨(R u120 Z1236 120),Z4972,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1784,(R Z5498 u86 86),Z1784,Z1784⟩,⟨(R u120 Z2665 120),(R Z6598 u128 128),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z767,Z3825,Z7602,Z767⟩,⟨Z1393,Z5203,Z1393,Z1393⟩,⟨Z2043,(R (R Z5626 u90 90) u102 102),Z2043,Z2043⟩,⟨Z2893,(R Z6847 u128 128),Z2893,Z2893⟩⟩,⟨⟨Z1000,Z4280,Z7710,Z1000⟩,⟨Z1488,Z5298,Z1488,Z1488⟩,⟨(R u43 Z2245 43),(R Z5765 u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3121 45),Z7224,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3500,Z7438,(R u72 Z172 72)⟩,⟨Z1164,Z4672,Z1164,Z1164⟩,⟨Z1621,(R (R Z5431 u86 86) u90 90),Z1621,Z1621⟩,⟨(R u49 Z2526 49),Z6352,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3674,(R Z7530 u128 128),(R u107 Z548 107)⟩,⟨Z1296,Z4993,Z1296,Z1296⟩,⟨Z1847,Z5523,Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R Z6710 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3875,Z7628,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1415,Z5223,Z1415,Z1415⟩,⟨(R u120 (R u72 Z2085 72) 120),Z5658,(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨Z2970,Z6872,Z2970,Z2970⟩⟩,⟨⟨Z1021,(R Z4348 u86 86),Z7741,Z1021⟩,⟨Z1514,(R Z5324 u86 86),Z1514,Z1514⟩,⟨(R u107 Z2277 107),Z5797,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),Z7244,(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),Z3543,Z7456,(R Z325 u8 8)⟩,⟨Z1182,Z4932,Z1182,Z1182⟩,⟨(R u16 Z1637 16),(R Z5453 u86 86),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2575,Z6430,Z2575,Z2575⟩⟩,⟨⟨Z593,Z3719,Z7567,Z593⟩,⟨Z1317,Z5014,Z1317,Z1317⟩,⟨Z1884,Z5553,Z1884,Z1884⟩,⟨(R Z2810 u56 56),Z6788,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z936,Z4065,Z7652,Z936⟩,⟨Z1431,(R Z5246 u90 90),Z1431,Z1431⟩,⟨Z2197,Z5697,Z2197,Z2197⟩,⟨(R u107 Z3035 107),Z7101,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1037,(R Z4424 u90 90),(R Z7775 u128 128),Z1037⟩,⟨(R u126 Z1549 126),(R Z5347 u90 90),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u109 Z2322 109),Z5846,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,Z7270,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3359,(R Z7410 u128 128),(R u1 Z45 1)⟩,⟨(R (R Z1094 u69 69) u81 81),(R Z4524 u102 102),Z7806,(R (R Z1094 u69 69) u81 81)⟩,⟨Z1589,Z5381,Z1589,Z1589⟩,⟨(R u16 Z2454 16),Z6176,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u72 Z398 72),Z3593,Z7480,(R u72 Z398 72)⟩,⟨Z1206,(R Z4957 u86 86),Z1206,Z1206⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5480 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2648,(R Z6530 u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u109 Z660 109),Z3793,Z7590,(R u109 Z660 109)⟩,⟨Z1371,Z5046,Z1371,Z1371⟩,⟨Z2006,(R (R Z5609 u90 90) u102 102),Z2006,Z2006⟩,⟨(R u120 Z2873 120),Z6820,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z986 u81 81),Z4220,Z7689,(R Z986 u81 81)⟩,⟨(R Z1463 u90 90),Z5274,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u107 Z2233 107),Z5744,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3092,Z7193,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3464,Z7426,(R u65 Z128 65)⟩,⟨Z1152,Z4596,Z1152,Z1152⟩,⟨Z1609,Z5416,Z1609,Z1609⟩,⟨(R u113 Z2509 113),Z6314,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3639,(R Z7511 u128 128),(R u78 Z486 78)⟩,⟨(R u120 (R u72 Z1246 72) 120),(R Z4979 u90 90),(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R u107 Z1815 107),(R Z5509 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2671 120),Z6610,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z775 u80 80),Z3847,Z7606,(R Z775 u80 80)⟩,⟨Z1398,(R (R Z5209 u86 86) u90 90),Z1398,Z1398⟩,⟨Z2048,(R Z5632 u90 90),Z2048,Z2048⟩,⟨(R u113 Z2924 113),Z6851,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1004,Z4296,(R Z7717 u128 128),Z1004⟩,⟨Z1493,Z5306,Z1493,Z1493⟩,⟨(R u43 Z2249 43),Z5771,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7228,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨Z176,Z3506,Z7444,Z176⟩,⟨Z1168,Z4728,Z1168,Z1168⟩,⟨Z1625,(R (R (R Z5435 u86 86) u90 90) u102 102),Z1625,Z1625⟩,⟨(R u49 Z2532 49),Z6372,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3683,Z7535,(R u107 Z557 107)⟩,⟨(R (R Z1304 u81 81) u90 90),Z4999,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z1856,Z5527,Z1856,Z1856⟩,⟨(R u113 Z2725 113),Z6749,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z897,Z3883,Z7634,Z897⟩,⟨Z1419,Z5229,Z1419,Z1419⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5666,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2978 126),Z7050,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z1025,(R Z4360 u86 86),(R Z7753 u128 128),Z1025⟩,⟨Z1519,Z5329,Z1519,Z1519⟩,⟨(R u45 Z2299 45),Z5815,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3216,Z7249,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3551,(R Z7460 u128 128),(R u72 Z334 72)⟩,⟨Z1187,Z4938,Z1187,Z1187⟩,⟨(R u16 Z1642 16),(R Z5457 u86 86),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z607,Z3735,Z7571,Z607⟩,⟨Z1321,Z5020,Z1321,Z1321⟩,⟨Z1888,(R Z5565 u102 102),Z1888,Z1888⟩,⟨(R u120 Z2818 120),(R Z6792 u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z958,Z4080,Z7656,Z958⟩,⟨Z1435,(R Z5250 u102 102),Z1435,Z1435⟩,⟨(R Z2204 u110 110),(R Z5709 u102 102),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3044 107),Z7108,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1042,(R (R Z4440 u90 90) u102 102),(R Z7781 u128 128),Z1042⟩,⟨Z1573,Z5354,Z1573,Z1573⟩,⟨(R u109 Z2326 109),Z5861,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3283,Z7281,Z3283,Z3283⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42018 ok42018)
