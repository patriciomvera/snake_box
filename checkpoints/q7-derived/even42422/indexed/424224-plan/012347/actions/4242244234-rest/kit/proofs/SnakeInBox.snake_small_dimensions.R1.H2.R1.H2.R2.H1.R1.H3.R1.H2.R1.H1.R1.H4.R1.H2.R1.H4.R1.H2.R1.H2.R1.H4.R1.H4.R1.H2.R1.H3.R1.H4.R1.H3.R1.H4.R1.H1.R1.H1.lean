import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s32665 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17345856065) (lf 16243326221348) (lf 3589)) (node (lf 15967660888712) (lf 17344202864712) (lf 15967660888712) (lf 15967660888712)) (node (lf 8949980942916766) (lf 8880640559717416) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 120549) (lf 14311925749768) (lf 120549) (lf 120549))) (node (node (lf 44899979) (lf 209815) (lf 8175442357940272) (lf 44899979)) (node (lf 8468059663) (lf 12805191785496) (lf 8468059663) (lf 8468059663)) (node (lf 29180138181) (lf 6767929756511278) (lf 29180138181) (lf 29180138181)) (node (lf 8741766846058664) (lf 8175436989231112) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 8139287) (lf 213369) (lf 16793892612164) (lf 8139287)) (node (lf 48588437) (lf 6133646834028574) (lf 48588437) (lf 48588437)) (node (lf 13040392777) (lf 8953897938382906) (lf 13040392777) (lf 13040392777)) (node (lf 32005804240) (lf 13079533868044) (lf 32005804240) (lf 32005804240))) (node (node (lf 5263725831013024772) (lf 17480961031198) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 33738815147) (lf 7895476791712798) (lf 33738815147) (lf 33738815147)) (node (lf 65385173) (lf 18287207944) (lf 65385173) (lf 65385173)) (node (lf 17144231350488) (lf 13488094214158) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 83591) (lf 214297) (lf 6486041387098150) (lf 83591)) (node (lf 6556273527833738) (lf 17072546181216) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 33849905) (lf 8948810818018348) (lf 33849905) (lf 33849905)) (node (lf 30724709) (lf 8313700577454088) (lf 30724709) (lf 30724709))) (node (node (lf 23529856647) (lf 212301) (lf 8599304093605936) (lf 23529856647)) (node (lf 25682075279) (lf 17341768297496) (lf 25682075279) (lf 25682075279)) (node (lf 53843595) (lf 7895478939196462) (lf 53843595) (lf 53843595)) (node (lf 16805844557) (lf 8316586795498504) (lf 16805844557) (lf 16805844557))) (node (node (lf 79387) (lf 213375) (lf 79387) (lf 79387)) (node (lf 5588619561984091158) (lf 7189452882466846) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108227) (lf 7895893671979072) (lf 108227) (lf 108227)) (node (lf 16808995413) (lf 16242520911884) (lf 16808995413) (lf 16808995413))) (node (node (lf 31048683143) (lf 13767023562796) (lf 31048683143) (lf 31048683143)) (node (lf 21732014455340) (lf 6767241756432424) (lf 21732014455340) (lf 21732014455340)) (node (lf 128735) (lf 19092514318) (lf 128735) (lf 128735)) (node (lf 66975419) (lf 16236889036814) (lf 66975419) (lf 66975419)))) (node (node (node (lf 10228231) (lf 200999) (lf 16789862905894) (lf 10228231)) (node (lf 8200149541) (lf 14177439071256) (lf 8200149541) (lf 8200149541)) (node (lf 5840189336935760900) (lf 7050091661656108) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27577895) (lf 6696456399899656) (lf 27577895) (lf 27577895))) (node (node (lf 21241353) (lf 217431) (lf 15967648272440) (lf 21241353)) (node (lf 8386960926002318) (lf 17068231524376) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 28105348805) (lf 8879680366084150) (lf 28105348805) (lf 28105348805)) (node (lf 8882779749193900) (lf 8601222870259720) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 57750676) (lf 26221245464) (lf 57750676) (lf 57750676)) (node (lf 94777) (lf 6767927609027614) (lf 94777) (lf 94777)) (node (lf 45639) (lf 8881881805275208) (lf 45639) (lf 45639)) (node (lf 64342741) (lf 16793889441804) (lf 64342741) (lf 64342741))) (node (node (lf 6587436553) (lf 15419383005238) (lf 6587436553) (lf 6587436553)) (node (lf 17062196783) (lf 7893828866436136) (lf 17062196783) (lf 17062196783)) (node (lf 59095757) (lf 16246161070122) (lf 59095757) (lf 59095757)) (node (lf 6849983638762731580) (lf 13079533868068) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 9808654857) (lf 197939) (lf 12667216490538) (lf 9808654857)) (node (lf 61954730) (lf 17065010286616) (lf 61954730) (lf 61954730)) (node (lf 9816541705) (lf 8739766168229932) (lf 9816541705) (lf 9816541705)) (node (lf 6489412817325690920) (lf 6274931126460424) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 13380115) (lf 202089) (lf 16383181627452) (lf 13380115)) (node (lf 25950509737) (lf 14596199980056) (lf 25950509737) (lf 25950509737)) (node (lf 6020685853485732878) (lf 8953897401511990) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 66969263) (lf 15747084) (lf 66969263) (lf 66969263))) (node (node (lf 49695) (lf 11841668929566) (lf 49695) (lf 49695)) (node (lf 65368759) (lf 7261196016713758) (lf 65368759) (lf 65368759)) (node (lf 102039) (lf 8881883415887956) (lf 102039) (lf 102039)) (node (lf 17345867369) (lf 6203875992292366) (lf 17345867369) (lf 17345867369))) (node (node (lf 5335924988247821320) (lf 14182435036224) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 34276212383) (lf 8738940997632040) (lf 34276212383) (lf 34276212383)) (node (lf 115297) (lf 33603132) (lf 115297) (lf 115297)) (node (lf 34291441343) (lf 24711819300) (lf 34291441343) (lf 34291441343))))) (node (node (node (node (lf 9735) (lf 204035) (lf 16248963387428) (lf 9735)) (node (lf 5372024291182269986) (lf 17069861826636) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17071677) (lf 8952246255009832) (lf 17071677) (lf 17071677)) (node (lf 120551) (lf 5850382196022280) (lf 120551) (lf 120551))) (node (node (lf 13904191757451) (lf 220481) (lf 14317294483504) (lf 13904191757451)) (node (lf 14914706983) (lf 14179586563096) (lf 14914706983) (lf 14914706983)) (node (lf 31325522569) (lf 6768204634420270) (lf 31325522569) (lf 31325522569)) (node (lf 29152811) (lf 12662670913544) (lf 29152811) (lf 29152811))) (node (node (lf 14433815) (lf 219513) (lf 16248968632424) (lf 14433815)) (node (lf 48325780) (lf 7189178004557854) (lf 48325780) (lf 48325780)) (node (lf 28105874121) (lf 7895069038252096) (lf 28105874121) (lf 28105874121)) (node (lf 31736307888) (lf 16378081334284) (lf 31736307888) (lf 31736307888))) (node (node (lf 7394316839) (lf 13216730873896) (lf 7394316839) (lf 7394316839)) (node (lf 17205419664554) (lf 7895889108576286) (lf 17205419664554) (lf 17205419664554)) (node (lf 17072551995592) (lf 58476556) (lf 17072551995592) (lf 17072551995592)) (node (lf 17144228196536) (lf 16374323247118) (lf 17144228196536) (lf 17144228196536)))) (node (node (node (lf 99979) (lf 210207) (lf 8597103728156710) (lf 99979)) (node (lf 8245948290253962) (lf 17484863044704) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 25953923248) (lf 7260510700989484) (lf 25953923248) (lf 25953923248)) (node (lf 28625445) (lf 12662652028936) (lf 28625445) (lf 28625445))) (node (node (lf 11978432910470) (lf 213327) (lf 23924340786) (lf 11978432910470)) (node (lf 23533014671) (lf 14043757704216) (lf 23533014671) (lf 23533014671)) (node (lf 105037) (lf 7895891256059950) (lf 105037) (lf 105037)) (node (lf 12814616116631596) (lf 8598474091169800) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 79507) (lf 221567) (lf 79507) (lf 79507)) (node (lf 25684176551) (lf 8737565265909790) (lf 25684176551) (lf 25684176551)) (node (lf 15725791765) (lf 8741143242129472) (lf 15725791765) (lf 15725791765)) (node (lf 33484564181) (lf 26324531212) (lf 33484564181) (lf 33484564181))) (node (node (lf 31052353159) (lf 17065558470700) (lf 31052353159) (lf 31052353159)) (node (lf 8740697631) (lf 6767379195386920) (lf 8740697631) (lf 8740697631)) (node (lf 108187) (lf 29976715300) (lf 108187) (lf 108187)) (node (lf 129661) (lf 12116920650788) (lf 129661) (lf 129661)))) (node (node (node (lf 43848327) (lf 216361) (lf 8316590822030374) (lf 43848327)) (node (lf 14645748269) (lf 17338547059736) (lf 14645748269) (lf 14645748269)) (node (lf 8036082504795268) (lf 7894516598079532) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61197991) (lf 8385306272746504) (lf 61197991) (lf 61197991))) (node (node (lf 6665) (lf 218459) (lf 14319173532732) (lf 6665)) (node (lf 8737021481) (lf 14183076237336) (lf 8737021481) (lf 8737021481)) (node (lf 31867642573) (lf 7262023871666230) (lf 31867642573) (lf 31867642573)) (node (lf 12886153764588622) (lf 19068361740) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 16530959) (lf 26222821400) (lf 16530959) (lf 16530959)) (node (lf 7664849433) (lf 8949358694788126) (lf 7664849433) (lf 7664849433)) (node (lf 60951) (lf 7895482965728332) (lf 60951) (lf 60951)) (node (lf 31780407) (lf 16795500060684) (lf 31780407) (lf 31780407))) (node (node (lf 14103629321) (lf 13768902611002) (lf 14103629321) (lf 14103629321)) (node (lf 17062194719) (lf 6768203829113896) (lf 17062194719) (lf 17062194719)) (node (lf 113365) (lf 16385212210224) (lf 113365) (lf 113365)) (node (lf 34022746332) (lf 16240641856548) (lf 34022746332) (lf 34022746332)))) (node (node (node (lf 26879528068) (lf 210231) (lf 13079533877290) (lf 26879528068)) (node (lf 8468586027) (lf 12530044393496) (lf 8468586027) (lf 8468586027)) (node (lf 10890807817) (lf 8739903607184428) (lf 10890807817) (lf 10890807817)) (node (lf 61198025) (lf 6908249828777992) (lf 61198025) (lf 61198025))) (node (node (lf 7400970914441363) (lf 207213) (lf 16798721298492) (lf 7400970914441363)) (node (lf 13217941772456) (lf 17482429013016) (lf 13217941772456) (lf 13217941772456)) (node (lf 8389164252632262) (lf 8950049647657018) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288279215) (lf 31703713804) (lf 34288279215) (lf 34288279215))) (node (node (lf 25461273) (lf 13424767036446) (lf 25461273) (lf 25461273)) (node (lf 50688681) (lf 8879677144858654) (lf 50688681) (lf 50688681)) (node (lf 25473621) (lf 8883534293954656) (lf 25473621) (lf 25473621)) (node (lf 17345860153) (lf 11701385712654) (lf 17345860153) (lf 17345860153))) (node (node (lf 24874667657) (lf 15418975371328) (lf 24874667657) (lf 24874667657)) (node (lf 25684696735) (lf 7472853348814888) (lf 25684696735) (lf 25684696735)) (node (lf 15491736383696) (lf 29980426302) (lf 15491736383696) (lf 15491736383696)) (node (lf 17557083503806) (lf 16792278822948) (lf 17557083503806) (lf 17557083503806))))) (node (node (node (node (lf 4650039322884967428) (lf 203021) (lf 16799258171428) (lf 4650039322884967428)) (node (lf 25144679083) (lf 15420862808142) (lf 25144679083) (lf 25144679083)) (node (lf 17331158585) (lf 6767379732257836) (lf 17331158585) (lf 17331158585)) (node (lf 120515) (lf 9776435043336) (lf 120515) (lf 120515))) (node (node (lf 9434640309031940) (lf 206149) (lf 16791205083184) (lf 9434640309031940)) (node (lf 5444222897855679502) (lf 17340694551576) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 8177095005538440) (lf 7261198164197422) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248619) (lf 15961199507464) (lf 62248619) (lf 62248619))) (node (node (lf 48053911) (lf 211325) (lf 48053911) (lf 48053911)) (node (lf 64057492) (lf 8737290388000798) (lf 64057492) (lf 64057492)) (node (lf 54894281) (lf 7262025213843520) (lf 54894281) (lf 54894281)) (node (lf 64875251) (lf 13080339177484) (lf 64875251) (lf 64875251))) (node (node (lf 5299825134215644166) (lf 17065021599784) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8809174868251802) (lf 8741138678726686) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 42571) (lf 55343116) (lf 42571) (lf 42571)) (node (lf 32831035) (lf 8386956345506830) (lf 32831035) (lf 32831035)))) (node (node (node (lf 9705989) (lf 218399) (lf 8316178505166886) (lf 9705989)) (node (lf 6588487181) (lf 11566088993816) (lf 6588487181) (lf 6588487181)) (node (lf 35395) (lf 8878991829134380) (lf 35395) (lf 35395)) (node (lf 64344805) (lf 15961199495176) (lf 64344805) (lf 64344805))) (node (node (lf 14179607584390) (lf 211285) (lf 16242520913976) (lf 14179607584390)) (node (lf 32123999887) (lf 17067426214936) (lf 32123999887) (lf 32123999887)) (node (lf 10891856397) (lf 8883527583068206) (lf 10891856397) (lf 10891856397)) (node (lf 62248621) (lf 8388192490790920) (lf 62248621) (lf 62248621))) (node (node (lf 41760395) (lf 26213891096) (lf 41760395) (lf 41760395)) (node (lf 25683650199) (lf 6556271619103774) (lf 25683650199) (lf 25683650199)) (node (lf 6128982939130169364) (lf 8953898743689280) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 34022484709) (lf 31972685836) (lf 34022484709) (lf 34022484709))) (node (node (lf 8104935117636742) (lf 17480964701228) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17062723127) (lf 7471066642406440) (lf 17062723127) (lf 17062723127)) (node (lf 8811378329097370) (lf 58488868) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 17346910781) (lf 14315952294948) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 52240007) (lf 204075) (lf 8389845784776742) (lf 52240007)) (node (lf 14641547789) (lf 12529507520536) (lf 14641547789) (lf 14641547789)) (node (lf 20746823) (lf 7191378906877996) (lf 20746823) (lf 20746823)) (node (lf 64868007) (lf 6485625043702792) (lf 64868007) (lf 64868007))) (node (node (lf 41485) (lf 215393) (lf 25534954556) (lf 41485)) (node (lf 17064493) (lf 17344184225816) (lf 17064493) (lf 17064493)) (node (lf 16247379040970) (lf 8880642438765622) (lf 16247379040970) (lf 16247379040970)) (node (lf 12886153763527726) (lf 19074653196) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 15281266963606) (lf 28505319448) (lf 15281266963606) (lf 15281266963606)) (node (lf 16257413673) (lf 7260783699850270) (lf 16257413673) (lf 16257413673)) (node (lf 111303) (lf 8881882342146124) (lf 111303) (lf 111303)) (node (lf 65400551) (lf 31172120588) (lf 65400551) (lf 65400551))) (node (node (lf 7661177353) (lf 15419384053818) (lf 7661177353) (lf 7661177353)) (node (lf 25954186927) (lf 8738528680768552) (lf 25954186927) (lf 25954186927)) (node (lf 49759) (lf 28368240696) (lf 49759) (lf 49759)) (node (lf 130687) (lf 13080339177508) (lf 130687) (lf 130687)))) (node (node (node (lf 26887656068) (lf 219447) (lf 16378081343530) (lf 26887656068)) (node (lf 6589009423) (lf 14041878648856) (lf 6589009423) (lf 6589009423)) (node (lf 5912387943877872708) (lf 8951422158153772) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65393381) (lf 8597099701624840) (lf 65393381) (lf 65393381))) (node (node (lf 18977855382532) (lf 204143) (lf 31708993596) (lf 18977855382532)) (node (lf 10774259140674578) (lf 17483234322456) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 8389164117101710) (lf 8880505536682042) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62773937) (lf 11704602217484) (lf 62773937) (lf 62773937))) (node (node (lf 22051) (lf 13770109259806) (lf 22051) (lf 22051)) (node (lf 17068248624296) (lf 8739489411272734) (lf 17068248624296) (lf 17068248624296)) (node (lf 25473609) (lf 12662659117064) (lf 25473609) (lf 25473609)) (node (lf 6777679273082794040) (lf 8597100506931214) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 31321318057) (lf 17343120734272) (lf 31321318057) (lf 31321318057)) (node (lf 34275684015) (lf 8950596987555880) (lf 34275684015) (lf 34275684015)) (node (lf 52837) (lf 31197036648) (lf 52837) (lf 52837)) (node (lf 17347443297) (lf 27938289700) (lf 17347443297) (lf 17347443297))))) (node (node (node (node (lf 83589) (lf 218385) (lf 11704606938150) (lf 83589)) (node (lf 31590275755) (lf 15421668114516) (lf 31590275755) (lf 31590275755)) (node (lf 17331157553) (lf 7471067179277356) (lf 17331157553) (lf 17331157553)) (node (lf 100003) (lf 8172550771186696) (lf 100003) (lf 100003))) (node (node (lf 20733455) (lf 214345) (lf 7331842055243824) (lf 20733455)) (node (lf 32124526251) (lf 14043220831256) (lf 32124526251) (lf 32124526251)) (node (lf 104011) (lf 8950048037044270) (lf 104011) (lf 104011)) (node (lf 65918635) (lf 18287196168) (lf 65918635) (lf 65918635))) (node (node (lf 14955029) (lf 217469) (lf 14955029) (lf 14955029)) (node (lf 8470687271) (lf 6415396690745374) (lf 8470687271) (lf 8470687271)) (node (lf 59089609) (lf 8950875086690368) (lf 59089609) (lf 59089609)) (node (lf 65922739) (lf 16791205077004) (lf 65922739) (lf 65922739))) (node (node (lf 23532490375) (lf 17477338463272) (lf 23532490375) (lf 23532490375)) (node (lf 16794286637) (lf 8953894180286494) (lf 16794286637) (lf 16794286637)) (node (lf 113363) (lf 55377932) (lf 113363) (lf 113363)) (node (lf 66451179) (lf 13488109946894) (lf 66451179) (lf 66451179)))) (node (node (node (lf 39129733) (lf 204069) (lf 14315952306214) (lf 39129733)) (node (lf 14641550885) (lf 12803044293656) (lf 14641550885) (lf 14641550885)) (node (lf 100933) (lf 7190416834196524) (lf 100933) (lf 100933)) (node (lf 64342725) (lf 5992768952880136) (lf 64342725) (lf 64342725))) (node (node (lf 12852749) (lf 218453) (lf 8316593237949496) (lf 12852749)) (node (lf 32128196239) (lf 14044563013656) (lf 32128196239) (lf 32128196239)) (node (lf 5984022775292528652) (lf 7894105623393334) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 66443981) (lf 8389841758244872) (lf 66443981) (lf 66443981))) (node (node (lf 78996) (lf 23396637720) (lf 78996) (lf 78996)) (node (lf 8668436978558102) (lf 8737702704864286) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 7755433910044820) (lf 8880507415730248) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65399509) (lf 25534954508) (lf 65399509) (lf 65399509))) (node (node (lf 7661178405) (lf 15419380908078) (lf 7661178405) (lf 7661178405)) (node (lf 8471211567) (lf 8948810281147432) (lf 8471211567) (lf 8471211567)) (node (lf 24422989) (lf 58523684) (lf 24422989) (lf 24422989)) (node (lf 6849983639570143324) (lf 22313716772) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 70153) (lf 216367) (lf 7330466860392490) (lf 70153)) (node (lf 46226090) (lf 14041341775896) (lf 46226090) (lf 46226090)) (node (lf 60661447) (lf 8739491290320940) (lf 60661447) (lf 60661447)) (node (lf 16267921961) (lf 8174474916549640) (lf 16267921961) (lf 16267921961))) (node (node (lf 21258761) (lf 200035) (lf 16381571008572) (lf 21258761)) (node (lf 46489261) (lf 15420568410136) (lf 46489261) (lf 46489261)) (node (lf 14919441935) (lf 8741141899952182) (lf 14919441935) (lf 14919441935)) (node (lf 66969319) (lf 22290122764) (lf 66969319) (lf 66969319))) (node (node (lf 15897) (lf 33874049048) (lf 15897) (lf 15897)) (node (lf 10985779033828392) (lf 8879264827995166) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 126675) (lf 8881882610581582) (lf 126675) (lf 126675)) (node (lf 66973415) (lf 11426502035470) (lf 66973415) (lf 66973415))) (node (node (lf 14107828777) (lf 13770118172736) (lf 14107828777) (lf 14107828777)) (node (lf 25954184863) (lf 7190828614189096) (lf 25954184863) (lf 25954184863)) (node (lf 115423) (lf 31730751548) (lf 115423) (lf 115423)) (node (lf 6886012574026480702) (lf 16241447165988) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 11278859) (lf 203069) (lf 13079551179818) (lf 11278859)) (node (lf 14911036943) (lf 17065547159576) (lf 14911036943) (lf 14911036943)) (node (lf 28104298181) (lf 8883527314632748) (lf 28104298181) (lf 28104298181)) (node (lf 65393353) (lf 12662653087752) (lf 65393353) (lf 65393353))) (node (node (lf 55913093) (lf 200053) (lf 8177093504442430) (lf 55913093)) (node (lf 63794867) (lf 17350626701336) (lf 63794867) (lf 63794867)) (node (lf 21274189) (lf 8741142436823098) (lf 21274189) (lf 21274189)) (node (lf 62247633) (lf 16240104983564) (lf 62247633) (lf 62247633))) (node (node (lf 91811) (lf 15415081746462) (lf 91811) (lf 91811)) (node (lf 8202774059) (lf 7895339352758302) (lf 8202774059) (lf 8202774059)) (node (lf 23368217) (lf 28355622920) (lf 23368217) (lf 23368217)) (node (lf 33485083321) (lf 7331012858114062) (lf 33485083321) (lf 33485083321))) (node (node (lf 15967660888742) (lf 14183106911304) (lf 15967660888742) (lf 15967660888742)) (node (lf 8950050334534830) (lf 8950871865464872) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 58983) (lf 12112894105608) (lf 58983) (lf 58983)) (node (lf 17347428929) (lf 32779565092) (lf 17347428929) (lf 17347428929)))))) (node (node (node (node (node (lf 5637) (lf 13519680638599232) (lf 15970863194148) (lf 5637)) (node (lf 87595) (lf 17481641819208) (lf 87595) (lf 87595)) (node (lf 98881) (lf 7895890450753576) (lf 98881) (lf 98881)) (node (lf 124645) (lf 16236078438408) (lf 124645) (lf 124645))) (node (node (lf 53288587) (lf 211265) (lf 8386548592046128) (lf 53288587)) (node (lf 14914706987) (lf 13217510218776) (lf 14914706987) (lf 14914706987)) (node (lf 31327621829) (lf 7893829671742510) (lf 31327621829) (lf 31327621829)) (node (lf 120427) (lf 8316174478635016) (lf 120427) (lf 120427))) (node (node (lf 14430743) (lf 214393) (lf 15970869497936) (lf 14430743)) (node (lf 64320179) (lf 6555859302240286) (lf 64320179) (lf 64320179)) (node (lf 21273161) (lf 8954172816291898) (lf 21273161) (lf 21273161)) (node (lf 32005804208) (lf 14316489167884) (lf 32005804208) (lf 32005804208))) (node (node (lf 10280713976038404) (lf 11979780283432) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 25145726619) (lf 8739901728136222) (lf 25145726619) (lf 25145726619)) (node (lf 59093705) (lf 28355657736) (lf 59093705) (lf 59093705)) (node (lf 17144231350456) (lf 14312731080718) (lf 17144231350456) (lf 17144231350456)))) (node (node (node (lf 99975) (lf 218393) (lf 12116923801638) (lf 99975)) (node (lf 8245948290520738) (lf 17347415701600) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 5769115597764849712) (lf 6767929488075820) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 27576901) (lf 11425696729096) (lf 27576901) (lf 27576901))) (node (node (lf 27824823943) (lf 216397) (lf 16378891394096) (lf 27824823943)) (node (lf 32128197295) (lf 17479207775256) (lf 32128197295) (lf 32128197295)) (node (lf 61710027) (lf 8739903875619886) (lf 61710027) (lf 61710027)) (node (lf 16805841485) (lf 13074987777032) (lf 16805841485) (lf 16805841485))) (node (node (lf 15482395) (lf 215423) (lf 15482395) (lf 15482395)) (node (lf 5588619149531696150) (lf 7259821627168798) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 124627) (lf 8740318608402496) (lf 124627) (lf 124627)) (node (lf 13097123769017444) (lf 16792278822924) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 24607805063) (lf 14179340426284) (lf 24607805063) (lf 24607805063)) (node (lf 97855) (lf 7893141671663656) (lf 97855) (lf 97855)) (node (lf 114331) (lf 28358803476) (lf 114331) (lf 114331)) (node (lf 65922747) (lf 16786644854798) (lf 65922747) (lf 65922747)))) (node (node (node (lf 10231303) (lf 202023) (lf 22313728038) (lf 10231303)) (node (lf 6588484109) (lf 14589757504536) (lf 6588484109) (lf 6588484109)) (node (lf 30789702341) (lf 7190829151060012) (lf 30789702341) (lf 30789702341)) (node (lf 29150791) (lf 7329775102217224) (lf 29150791) (lf 29150791))) (node (node (lf 25103) (lf 210267) (lf 8601229312710712) (lf 25103)) (node (lf 90673) (lf 17343110479896) (lf 90673) (lf 90673)) (node (lf 31864494795) (lf 8950049110786102) (lf 31864494795) (lf 31864494795)) (node (lf 122479) (lf 16236083730440) (lf 122479) (lf 122479))) (node (node (lf 112788) (lf 25786598936) (lf 112788) (lf 112788)) (node (lf 8739122729) (lf 7893827524258846) (lf 8739122729) (lf 8739122729)) (node (lf 61017) (lf 8952250549977160) (lf 61017) (lf 61017)) (node (lf 8883537143515348) (lf 26340263948) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 14105727527) (lf 17343528368182) (lf 14105727527) (lf 14105727527)) (node (lf 17062196767) (lf 8738253802859560) (lf 17062196767) (lf 17062196767)) (node (lf 66437853) (lf 28366108720) (lf 66437853) (lf 66437853)) (node (lf 34023009005) (lf 13491852301348) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 27022135943) (lf 199987) (lf 8316179042037802) (lf 27022135943)) (node (lf 61956269) (lf 17339889242136) (lf 61956269) (lf 61956269)) (node (lf 14114132551) (lf 8880503657633836) (lf 14114132551) (lf 14114132551)) (node (lf 12674634408824872) (lf 6486037360566280) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 7089683) (lf 209257) (lf 27950882876) (lf 7089683)) (node (lf 46488233) (lf 15420836846616) (lf 46488233) (lf 46488233)) (node (lf 6020685853485730830) (lf 8954172279420982) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62758575) (lf 25517639692) (lf 62758575) (lf 62758575))) (node (node (lf 25461279) (lf 13423424854046) (lf 25461279) (lf 25461279)) (node (lf 25952612009) (lf 7472302250819614) (lf 25952612009) (lf 25952612009)) (node (lf 126615) (lf 8952252160589908) (lf 126615) (lf 126615)) (node (lf 17345866345) (lf 11426507803662) (lf 17345866345) (lf 17345866345))) (node (node (lf 24876765863) (lf 14594341644352) (lf 24876765863) (lf 24876765863)) (node (lf 25684700847) (lf 8879678487035944) (lf 25684700847) (lf 25684700847)) (node (lf 33866321) (lf 58523708) (lf 33866321) (lf 33866321)) (node (lf 34290392767) (lf 13081412923428) (lf 34290392767) (lf 34290392767))))) (node (node (node (node (lf 9739) (lf 220075) (lf 16386402865188) (lf 9739)) (node (lf 5372023466279846922) (lf 17344739735628) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 17331158589) (lf 8883526777761832) (lf 17331158589) (lf 17331158589)) (node (lf 124647) (lf 5991119685426184) (lf 124647) (lf 124647))) (node (node (lf 20191755) (lf 222127) (lf 15966568216624) (lf 20191755)) (node (lf 14910508559) (lf 14591904996376) (lf 14910508559) (lf 14910508559)) (node (lf 31327621769) (lf 7894104549651502) (lf 31327621769) (lf 31327621769)) (node (lf 62773995) (lf 13074970474504) (lf 62773995) (lf 62773995))) (node (node (lf 41758355) (lf 221561) (lf 16799261321324) (lf 41758355)) (node (lf 64057522) (lf 7259546749259806) (lf 64057522) (lf 64057522)) (node (lf 30253883085) (lf 8739493974675520) (lf 30253883085) (lf 30253883085)) (node (lf 124531) (lf 22850589708) (lf 124531) (lf 124531))) (node (node (lf 13838868007) (lf 14182428744744) (lf 13838868007) (lf 13838868007)) (node (lf 17205419664538) (lf 8740314044999710) (lf 17205419664538) (lf 17205419664538)) (node (lf 48733) (lf 28366102540) (lf 48733) (lf 48733)) (node (lf 17143959761080) (lf 16786641680398) (lf 17143959761080) (lf 17143959761080)))) (node (node (node (lf 99987) (lf 213279) (lf 12116941627430) (lf 99987)) (node (lf 88621) (lf 17350645315704) (lf 88621) (lf 88621)) (node (lf 50691256) (lf 7471616935095340) (lf 50691256) (lf 50691256)) (node (lf 30722597) (lf 18269358088) (lf 30722597) (lf 30722597))) (node (node (lf 14177456166022) (lf 215375) (lf 13080624921650) (lf 14177456166022)) (node (lf 32123999911) (lf 14181197181976) (lf 32123999911) (lf 32123999911)) (node (lf 14649955909) (lf 8741140826210350) (lf 14649955909) (lf 14649955909)) (node (lf 6561611424266754092) (lf 13487304640520) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 79499) (lf 201089) (lf 79499) (lf 79499)) (node (lf 24878337687) (lf 8878302755313694) (lf 24878337687) (lf 24878337687)) (node (lf 6128983214411523140) (lf 8881880731533376) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65399539) (lf 27938289676) (lf 65399539) (lf 65399539))) (node (node (lf 6415535501558918) (lf 17068647837740) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062723131) (lf 7048854174194728) (lf 17062723131) (lf 17062723131)) (node (lf 128715) (lf 28368203812) (lf 128715) (lf 128715)) (node (lf 17346917949) (lf 12666678561828) (lf 17346917949) (lf 17346917949)))) (node (node (node (lf 52236935) (lf 197931) (lf 13079014308902) (lf 52236935)) (node (lf 14642600461) (lf 17475986537496) (lf 14642600461) (lf 14642600461)) (node (lf 8036632260609156) (lf 8738941534502956) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64872167) (lf 8596412506852360) (lf 64872167) (lf 64872167))) (node (node (lf 12851721) (lf 207763) (lf 15968447265852) (lf 12851721)) (node (lf 12869161) (lf 14595394670616) (lf 12869161) (lf 12869161)) (node (lf 8318658068976836) (lf 7895342573983798) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 12886153764588590) (lf 11701380979724) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 5155429569463331854) (lf 26894700568) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16255315497) (lf 6768202486936606) (lf 16255315497) (lf 16255315497)) (node (lf 6165082517612825622) (lf 7895895282591820) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33353271) (lf 27950882828) (lf 33353271) (lf 33353271))) (node (node (lf 7663276581) (lf 14043780519994) (lf 7663276581) (lf 7663276581)) (node (lf 17062190623) (lf 7049678807921704) (lf 17062190623) (lf 17062190623)) (node (lf 66435789) (lf 29976756272) (lf 66435789) (lf 66435789)) (node (lf 34022742236) (lf 16378081334308) (lf 34022742236) (lf 34022742236)))) (node (node (node (lf 13766479907972) (lf 213303) (lf 14316489177130) (lf 13766479907972)) (node (lf 6589011471) (lf 12804923349016) (lf 6589011471) (lf 6589011471)) (node (lf 14112033289) (lf 8951009841290284) (lf 14112033289) (lf 14112033289)) (node (lf 61197993) (lf 7330462296989704) (lf 61197993) (lf 61197993))) (node (node (lf 76309) (lf 197999) (lf 31172120636) (lf 76309)) (node (lf 91699) (lf 15421642156056) (lf 91699) (lf 91699)) (node (lf 7825252091006094) (lf 7895068232945722) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8953285932850350) (lf 31972673548) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 49729) (lf 13425303909406) (lf 49729) (lf 49729)) (node (lf 65372857) (lf 8950045889560606) (lf 65372857) (lf 65372857)) (node (lf 23374409) (lf 8953903038656608) (lf 23374409) (lf 23374409)) (node (lf 6777925770117435480) (lf 8596688190067726) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 31321313959) (lf 15418957792832) (lf 31321313959) (lf 31321313959)) (node (lf 34275686063) (lf 7895065817026600) (lf 34275686063) (lf 34275686063)) (node (lf 30257297624) (lf 28371386436) (lf 30257297624) (lf 30257297624)) (node (lf 17556546632894) (lf 24729645092) (lf 17556546632894) (lf 17556546632894))))) (node (node (node (node (lf 69253) (lf 206093) (lf 31708993572) (lf 69253)) (node (lf 23533541003) (lf 17070130262094) (lf 23533541003) (lf 23533541003)) (node (lf 17070649) (lf 7048854711065644) (lf 17070649) (lf 17070649)) (node (lf 120483) (lf 6694807132445704) (lf 120483) (lf 120483))) (node (node (lf 73231) (lf 209221) (lf 23655905328) (lf 73231)) (node (lf 23802500775) (lf 17478134029336) (lf 23802500775) (lf 23802500775)) (node (lf 8177644761352328) (lf 7894516866514990) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65920747) (lf 16236078462984) (lf 65920747) (lf 65920747))) (node (node (lf 48049799) (lf 212349) (lf 48049799) (lf 48049799)) (node (lf 93751) (lf 8878027877404702) (lf 93751) (lf 93751)) (node (lf 59089615) (lf 7895343916161088) (lf 59089615) (lf 59089615)) (node (lf 65923827) (lf 14317294477324) (lf 65923827) (lf 65923827))) (node (node (lf 5299825683971458054) (lf 17068646789160) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740173357) (lf 8881876168130590) (lf 8740173357) (lf 8740173357)) (node (lf 63051) (lf 58488844) (lf 63051) (lf 63051)) (node (lf 33355323) (lf 13075793083406) (lf 33355323) (lf 33355323)))) (node (node (node (lf 18094597) (lf 198949) (lf 8597653483974694) (lf 18094597)) (node (lf 14642600491) (lf 11840967949336) (lf 14642600491) (lf 14642600491)) (node (lf 101059) (lf 8949360573836332) (lf 101059) (lf 101059)) (node (lf 61196997) (lf 16236078450696) (lf 61196997) (lf 61196997))) (node (node (lf 7259959083209862) (lf 212309) (lf 16379960391736) (lf 7259959083209862)) (node (lf 25681546895) (lf 17342305170456) (lf 25681546895) (lf 25681546895)) (node (lf 14651005453) (lf 8953896327770158) (lf 14651005453) (lf 14651005453)) (node (lf 66444005) (lf 8599298724896776) (lf 66444005) (lf 66444005))) (node (node (lf 49102491) (lf 26216517656) (lf 49102491) (lf 49102491)) (node (lf 24608853655) (lf 6767377853209630) (lf 24608853655) (lf 24608853655)) (node (lf 32940337861) (lf 8954173621598272) (lf 32940337861) (lf 32940337861)) (node (lf 34022484693) (lf 32779565068) (lf 34022484693) (lf 34022484693))) (node (node (lf 8104935922943110) (lf 13217536180270) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740691487) (lf 7893279110618152) (lf 8740691487) (lf 8740691487)) (node (lf 25475669) (lf 31730751524) (lf 25475669) (lf 25475669)) (node (lf 17346902589) (lf 15965226028068) (lf 17346902589) (lf 17346902589)))) (node (node (node (lf 43855495) (lf 208171) (lf 15965232353318) (lf 43855495)) (node (lf 14645746189) (lf 12804386476056) (lf 14645746189) (lf 14645746189)) (node (lf 54366919) (lf 7261747651579948) (lf 54366919) (lf 54366919)) (node (lf 60657319) (lf 11700580406280) (lf 60657319) (lf 60657319))) (node (node (lf 21258765) (lf 218465) (lf 14319978842172) (lf 21258765)) (node (lf 17064489) (lf 17481623703576) (lf 17064489) (lf 17064489)) (node (lf 16247378252996) (lf 7895892329801782) (lf 16247378252996) (lf 16247378252996)) (node (lf 66969323) (lf 14312731057164) (lf 66969323) (lf 66969323))) (node (node (lf 15281266963598) (lf 30107549720) (lf 15281266963598) (lf 15281266963598)) (node (lf 16257413657) (lf 7471889933956126) (lf 16257413657) (lf 16257413657)) (node (lf 126681) (lf 8952251086848076) (lf 126681) (lf 126681)) (node (lf 65400503) (lf 16799258171404) (lf 65400503) (lf 65400503))) (node (node (lf 14107824677) (lf 17067437518906) (lf 14107824677) (lf 14107824677)) (node (lf 25954186911) (lf 8879266170172456) (lf 25954186911) (lf 25954186911)) (node (lf 48719) (lf 29978853432) (lf 48719) (lf 48719)) (node (lf 17347436095) (lf 13492657610788) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 71179) (lf 201017) (lf 22850598954) (lf 71179)) (node (lf 14911036967) (lf 14179318126616) (lf 14911036967) (lf 14911036967)) (node (lf 5911824443228325896) (lf 8741140557774892) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 61197001) (lf 12112915095560) (lf 61197001) (lf 61197001))) (node (node (lf 76435) (lf 205711) (lf 31977430076) (lf 76435)) (node (lf 10774259677545490) (lf 17072526508056) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 107089) (lf 7895480549809210) (lf 107089) (lf 107089)) (node (lf 62771921) (lf 12116920650764) (lf 62771921) (lf 62771921))) (node (node (lf 26147) (lf 14044987168798) (lf 26147) (lf 26147)) (node (lf 95803) (lf 8880226900676638) (lf 95803) (lf 95803)) (node (lf 31769177) (lf 14524541333512) (lf 31769177) (lf 31769177)) (node (lf 6777925770114281528) (lf 12113720401934) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 31319216777) (lf 17343530989632) (lf 31319216777) (lf 31319216777)) (node (lf 34275683999) (lf 7895340694935592) (lf 34275683999) (lf 34275683999)) (node (lf 54885) (lf 9776422983688) (lf 54885) (lf 54885)) (node (lf 17347443265) (lf 31165806628) (lf 17347443265) (lf 17347443265))))) (node (node (node (node (lf 99973) (lf 205077) (lf 8174478943081510) (lf 99973)) (node (lf 31586604683) (lf 17070935568468) (lf 31586604683) (lf 31586604683)) (node (lf 33849917) (lf 7893279647489068) (lf 33849917) (lf 33849917)) (node (lf 8530729332999330) (lf 8383657005292552) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 10615537167) (lf 216393) (lf 8176266991667248) (lf 10615537167)) (node (lf 25682075303) (lf 14592978742296) (lf 25682075303) (lf 25682075303)) (node (lf 20748875) (lf 7262022797924398) (lf 20748875) (lf 20748875)) (node (lf 61707947) (lf 6909211901459464) (lf 61707947) (lf 61707947))) (node (node (lf 7656974857) (lf 219517) (lf 7656974857) (lf 7656974857)) (node (lf 8470160935) (lf 6556134180149278) (lf 8470160935) (lf 8470160935)) (node (lf 15421268400328) (lf 7895481355115584) (lf 15421268400328) (lf 15421268400328)) (node (lf 8813030826419378) (lf 23655899148) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 31050257063) (lf 12530072972332) (lf 31050257063) (lf 31050257063)) (node (lf 21723960603692) (lf 8954169058195486) (lf 21723960603692) (lf 21723960603692)) (node (lf 113355) (lf 15348102881294) (lf 113355) (lf 113355)) (node (lf 66451131) (lf 8177087061991438) (lf 66451131) (lf 66451131)))) (node (node (node (lf 51712645) (lf 207141) (lf 15965226039334) (lf 51712645)) (node (lf 8199099917) (lf 13215362726936) (lf 8199099917) (lf 8199099917)) (node (lf 11428729413) (lf 7894104281216044) (lf 11428729413) (lf 11428729413)) (node (lf 16799288642244) (lf 6203875186985992) (lf 16799288642244) (lf 16799288642244))) (node (node (lf 21241357) (lf 221525) (lf 13081430228024) (lf 21241357)) (node (lf 6697148857535630) (lf 14182002491416) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 5984585725245949964) (lf 8949636793922614) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 66443949) (lf 8600947992350728) (lf 66443949) (lf 66443949))) (node (node (lf 57750676) (lf 26218093592) (lf 57750676) (lf 57750676)) (node (lf 8668024526163094) (lf 8878440194268190) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8600134121530516) (lf 7895482428857416) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34021427925) (lf 14319978842124) (lf 34021427925) (lf 34021427925))) (node (node (lf 5513169417) (lf 17478143769646) (lf 5513169417) (lf 5513169417)) (node (lf 8471211551) (lf 6556822717099048) (lf 8471211551) (lf 8471211551)) (node (lf 32815701) (lf 15348109172774) (lf 32815701) (lf 32815701)) (node (lf 6849983639570143292) (lf 12117457523748) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 10760713) (lf 219439) (lf 8315629286219818) (lf 10760713)) (node (lf 31721609898) (lf 14178781253656) (lf 31721609898) (lf 31721609898)) (node (lf 54365831) (lf 8880228779724844) (lf 54365831) (lf 54365831)) (node (lf 16267907625) (lf 8315212405953544) (lf 16267907625) (lf 16267907625))) (node (node (lf 41521) (lf 202083) (lf 26340263996) (lf 41521)) (node (lf 25950510761) (lf 17069842143256) (lf 25950510761) (lf 25950510761)) (node (lf 14918915599) (lf 8881879389356086) (lf 14918915599) (lf 14918915599)) (node (lf 62770895) (lf 22828042252) (lf 62770895) (lf 62770895))) (node (node (lf 17055257) (lf 34134096920) (lf 17055257) (lf 17055257)) (node (lf 10985779033821208) (lf 8949633572697118) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 108183) (lf 8952251355283534) (lf 108183) (lf 108183)) (node (lf 66973367) (lf 19074664462) (lf 66973367) (lf 66973367))) (node (node (lf 14105727497) (lf 14044585826368) (lf 14105727497) (lf 14105727497)) (node (lf 34276212407) (lf 7261197358891048) (lf 34276212407) (lf 34276212407)) (node (lf 114383) (lf 31733897276) (lf 114383) (lf 114383)) (node (lf 6886012573489609790) (lf 16791205077028) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 19667467) (lf 205117) (lf 8319477576945706) (lf 19667467)) (node (lf 8468059687) (lf 17340426115096) (lf 8468059687) (lf 8468059687)) (node (lf 31325523653) (lf 8953896059334700) (lf 31325523653) (lf 31325523653)) (node (lf 65393321) (lf 6697693350490120) (lf 65393321) (lf 65393321))) (node (node (lf 109205) (lf 205173) (lf 14319991431236) (lf 109205)) (node (lf 49112723) (lf 17488066179096) (lf 49112723) (lf 49112723)) (node (lf 13040393801) (lf 8881879926227002) (lf 13040393801) (lf 13040393801)) (node (lf 62247601) (lf 12117457523724) (lf 62247601) (lf 62247601))) (node (node (lf 13566757381) (lf 15419376713758) (lf 13566757381) (lf 13566757381)) (node (lf 8471209515) (lf 8739764289181726) (lf 8471209515) (lf 8471209515)) (node (lf 31765017) (lf 29966235656) (lf 31765017) (lf 31765017)) (node (lf 33484559065) (lf 8316175283941390) (lf 33484559065) (lf 33484559065))) (node (node (lf 15966585310344) (lf 14595423774792) (lf 15966585310344) (lf 15966585310344)) (node (lf 8950050334534814) (lf 7473265665678376) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 58987) (lf 12662652016648) (lf 58987) (lf 58987)) (node (lf 17346916961) (lf 33585188) (lf 17346916961) (lf 17346916961)))))) (node (node (node (node (node (lf 9733) (lf 199555) (lf 16245742149668) (lf 9733)) (node (lf 7931189803) (lf 14595960645708) (lf 7931189803) (lf 7931189803)) (node (lf 8740698681) (lf 8741140020903976) (lf 8740698681) (lf 8740698681)) (node (lf 117443) (lf 18287171592) (lf 117443) (lf 117443))) (node (node (lf 44906123) (lf 213313) (lf 12668039622704) (lf 44906123)) (node (lf 14910510607) (lf 13767268129816) (lf 14910510607) (lf 14910510607)) (node (lf 28104297097) (lf 8878992097569838) (lf 28104297097) (lf 28104297097)) (node (lf 29153899) (lf 8386543223336968) (lf 29153899) (lf 29153899))) (node (node (lf 8138259) (lf 215971) (lf 16245747406928) (lf 8138259)) (node (lf 64317077) (lf 6766965536346142) (lf 64317077) (lf 64317077)) (node (lf 25469517) (lf 7191381591232576) (lf 25469517) (lf 25469517)) (node (lf 32005791920) (lf 15965762901004) (lf 32005791920) (lf 32005791920))) (node (node (lf 10280714512909316) (lf 12529536101416) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 33737762475) (lf 8880639217540126) (lf 33737762475) (lf 33737762475)) (node (lf 65389273) (lf 29966270472) (lf 65389273) (lf 65389273)) (node (lf 17144231342264) (lf 15962004813838) (lf 17144231342264) (lf 17144231342264)))) (node (node (node (lf 75403) (lf 220441) (lf 6697147621204006) (lf 75403)) (node (lf 8245123388097674) (lf 17347424090208) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 25954185905) (lf 7049404466883628) (lf 25954185905) (lf 25954185905)) (node (lf 27576869) (lf 11700575684616) (lf 27576869) (lf 27576869))) (node (node (lf 27829018247) (lf 218445) (lf 16791208257584) (lf 27829018247)) (node (lf 32124526223) (lf 13219120837656) (lf 32124526223) (lf 32124526223)) (node (lf 54367883) (lf 8880641365023790) (lf 54367883) (lf 54367883)) (node (lf 16805829165) (lf 7331836686534664) (lf 16805829165) (lf 16805829165))) (node (node (lf 9925982692320266) (lf 217471) (lf 9925982692320266) (lf 9925982692320266)) (node (lf 5588619561984085014) (lf 7470927861274654) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108179) (lf 8881056097806400) (lf 108179) (lf 108179)) (node (lf 13097123365570644) (lf 24729645068) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 31052357287) (lf 15416291016748) (lf 31052357287) (lf 31052357287)) (node (lf 8740697655) (lf 6415535471877160) (lf 8740697655) (lf 8740697655)) (node (lf 108235) (lf 28364526628) (lf 108235) (lf 108235)) (node (lf 65918651) (lf 6697145205284884) (lf 65918651) (lf 65918651)))) (node (node (node (lf 37556871) (lf 204071) (lf 7331428396203046) (lf 37556871)) (node (lf 14642600485) (lf 15414394371096) (lf 14642600485) (lf 14642600485)) (node (lf 8036632798268098) (lf 7261197895761964) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 29150759) (lf 8174200038640648) (lf 29150759) (lf 29150759))) (node (node (lf 41487) (lf 212315) (lf 16242526181432) (lf 41487)) (node (lf 8737021485) (lf 17480549957656) (lf 8737021485) (lf 8737021485)) (node (lf 29717011141) (lf 7472855227863094) (lf 29717011141) (lf 29717011141)) (node (lf 17074802223) (lf 16373522684936) (lf 17074802223) (lf 17074802223))) (node (node (lf 81439) (lf 25812566040) (lf 81439) (lf 81439)) (node (lf 8739122713) (lf 8738252460682270) (lf 8739122713) (lf 8739122713)) (node (lf 60999) (lf 8883531072729160) (lf 60999) (lf 60999)) (node (lf 126583) (lf 15970863194124) (lf 126583) (lf 126583))) (node (node (lf 7661178377) (lf 17480967322678) (lf 7661178377) (lf 7661178377)) (node (lf 8470158879) (lf 8878991292263464) (lf 8470158879) (lf 8470158879)) (node (lf 115421) (lf 29976721456) (lf 115421) (lf 115421)) (node (lf 17419646130396) (lf 14316489167908) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 27022135941) (lf 202035) (lf 8597654020845610) (lf 27022135941)) (node (lf 89647) (lf 17477328719896) (lf 89647) (lf 89647)) (node (lf 14112034313) (lf 8950872402335788) (lf 14112034313) (lf 14112034313)) (node (lf 12674634408300584) (lf 12112897269768) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 39660179) (lf 199021) (lf 16248963387452) (lf 39660179)) (node (lf 50684589) (lf 17070110579736) (lf 50684589) (lf 50684589)) (node (lf 6020685853350202382) (lf 7894518477127738) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34288293551) (lf 27938277388) (lf 34288293551) (lf 34288293551))) (node (node (lf 33305) (lf 13423693290526) (lf 33305) (lf 33305)) (node (lf 33470902967) (lf 7894514719031326) (lf 33470902967) (lf 33470902967)) (node (lf 8670640303869078) (lf 8953901428043860) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17345866297) (lf 6696457205206030) (lf 17345866297) (lf 17345866297))) (node (node (lf 23800925833) (lf 14594751899712) (lf 23800925833) (lf 23800925833)) (node (lf 25684700831) (lf 8950047231737896) (lf 25684700831) (lf 25684700831)) (node (lf 6345578553394901072) (lf 16385215880254) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 17557085609182) (lf 15967641956388) (lf 17557085609182) (lf 17557085609182))))) (node (node (node (node (lf 34315) (lf 222127) (lf 16798721298468) (lf 34315)) (node (lf 5372024290913567754) (lf 17482178690124) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8740696625) (lf 8953895522463784) (lf 8740696625) (lf 8740696625)) (node (lf 118467) (lf 6202225919532040) (lf 118467) (lf 118467))) (node (node (lf 20191749) (lf 200005) (lf 16241447172144) (lf 20191749)) (node (lf 14914706959) (lf 15416541862936) (lf 14914706959) (lf 14914706959)) (node (lf 8177645701663940) (lf 8879266975478830) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65919723) (lf 13487288907784) (lf 65919723) (lf 65919723))) (node (node (lf 48049811) (lf 199555) (lf 48049811) (lf 48049811)) (node (lf 32797451412) (lf 7470652983365662) (lf 32797451412) (lf 32797451412)) (node (lf 54894285) (lf 8880231464079424) (lf 54894285) (lf 54894285)) (node (lf 30729779) (lf 12668020744204) (lf 30729779) (lf 30729779))) (node (node (lf 5298136284355380230) (lf 15415754145832) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17205419660442) (lf 8881051534403614) (lf 17205419660442) (lf 17205419660442)) (node (lf 47691) (lf 29976715276) (lf 47691) (lf 47691)) (node (lf 128635) (lf 19092502542) (lf 128635) (lf 128635)))) (node (node (node (lf 6836920372497540) (lf 215327) (lf 12666679619622) (lf 6836920372497540)) (node (lf 6588487205) (lf 17488084270200) (lf 6588487205) (lf 6588487205)) (node (lf 50691248) (lf 7893829403307052) (lf 50691248) (lf 50691248)) (node (lf 26511909) (lf 13074970462216) (lf 26511909) (lf 26511909))) (node (node (lf 14179603649670) (lf 216399) (lf 13081412925496) (lf 14179603649670)) (node (lf 25681548943) (lf 14593515615256) (lf 25681548943) (lf 25681548943)) (node (lf 14649955853) (lf 8881878315614254) (lf 14649955853) (lf 14649955853)) (node (lf 66444011) (lf 8177086256685064) (lf 66444011) (lf 66444011))) (node (node (lf 95899) (lf 209281) (lf 95899) (lf 95899)) (node (lf 33200369319) (lf 8948671500015646) (lf 33200369319) (lf 33200369319)) (node (lf 6128138514200037396) (lf 8952249476235328) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34021435093) (lf 31165806604) (lf 34021435093) (lf 34021435093))) (node (node (lf 8104935923207842) (lf 17343525746732) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740695599) (lf 7189591663598632) (lf 8740695599) (lf 8740695599)) (node (lf 104091) (lf 29978816548) (lf 104091) (lf 104091)) (node (lf 17346914925) (lf 22295890980) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 39657095) (lf 199979) (lf 8177090283216934) (lf 39657095)) (node (lf 8199096845) (lf 11842310131736) (lf 8199096845) (lf 8199096845)) (node (lf 8036632797480068) (lf 8879679023906860) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62770887) (lf 11425720323080) (lf 62770887) (lf 62770887))) (node (node (lf 21240329) (lf 211297) (lf 16243326221372) (lf 21240329)) (node (lf 17064495) (lf 15420031537176) (lf 17064495) (lf 17064495)) (node (lf 15146256012484) (lf 8880504999811126) (lf 15146256012484) (lf 15146256012484)) (node (lf 12885122300288046) (lf 12113699413004) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 25677346447) (lf 27431573528) (lf 25677346447) (lf 25677346447)) (node (lf 16255315481) (lf 7049677465744414) (lf 16255315481) (lf 16255315481)) (node (lf 111315) (lf 8740320219015244) (lf 111315) (lf 111315)) (node (lf 65400563) (lf 16248963387404) (lf 65400563) (lf 65400563))) (node (node (lf 6587435529) (lf 14182433463354) (lf 6587435529) (lf 6587435529)) (node (lf 5730834862954798110) (lf 7471891276133416) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 113357) (lf 29978818616) (lf 113357) (lf 113357)) (node (lf 17419646130396) (lf 22850589732) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 13766479907972) (lf 214327) (lf 15965762910250) (lf 13766479907972)) (node (lf 14911036971) (lf 13217241782296) (lf 14911036971) (lf 14911036971)) (node (lf 14114132489) (lf 7895890987624492) (lf 14114132489) (lf 14114132489)) (node (lf 33481412297) (lf 8174887233413128) (lf 33481412297) (lf 33481412297))) (node (node (lf 11415071237) (lf 201071) (lf 16386939738172) (lf 11415071237)) (node (lf 10770410849977362) (lf 17070915889176) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 8389164252632206) (lf 8880230658773050) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 62773993) (lf 32779552780) (lf 62773993) (lf 62773993))) (node (node (lf 18979) (lf 13216058474526) (lf 18979) (lf 18979)) (node (lf 65368745) (lf 7472852006637598) (lf 65368745) (lf 65368745)) (node (lf 31765077) (lf 8954177916565600) (lf 31765077) (lf 31765077)) (node (lf 6777925770117435448) (lf 12113702576142) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 31317118601) (lf 15419385626688) (lf 31317118601) (lf 31317118601)) (node (lf 34275686047) (lf 8739490753450024) (lf 34275686047) (lf 34275686047)) (node (lf 30257297616) (lf 29985144912) (lf 30257297616) (lf 30257297616)) (node (lf 8989227831901374) (lf 25517652004) (lf 8989227831901374) (lf 8989227831901374))))) (node (node (node (node (lf 71301) (lf 208141) (lf 32782739492) (lf 71301)) (node (lf 31587130027) (lf 17345008171086) (lf 31587130027) (lf 31587130027)) (node (lf 17331157561) (lf 7189592200469548) (lf 17331157561) (lf 17331157561)) (node (lf 124611) (lf 6905913366551560) (lf 124611) (lf 124611))) (node (node (lf 12336655) (lf 211273) (lf 6909217270168624) (lf 12336655)) (node (lf 25682075307) (lf 12806265531416) (lf 25682075307) (lf 25682075307)) (node (lf 8177645701663880) (lf 8738941802938414) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772939) (lf 16373517940744) (lf 62772939) (lf 62772939))) (node (node (lf 12528190825606) (lf 213919) (lf 12528190825606) (lf 12528190825606)) (node (lf 8470687283) (lf 8948396622106654) (lf 8470687283) (lf 8470687283)) (node (lf 54893257) (lf 8739768852584512) (lf 54893257) (lf 54893257)) (node (lf 64349875) (lf 15966568210444) (lf 64349875) (lf 64349875))) (node (node (lf 5299825684776764422) (lf 17339899508776) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 16794286651) (lf 8952244912832542) (lf 16794286651) (lf 16794286651)) (node (lf 6237280849675981850) (lf 31730751500) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66976507) (lf 7331837491841038) (lf 66976507) (lf 66976507)))) (node (node (node (lf 9710085) (lf 199973) (lf 13078997006374) (lf 9710085)) (node (lf 8199099941) (lf 11978407427096) (lf 8199099941) (lf 8199099941)) (node (lf 102083) (lf 6768204365984812) (lf 102083) (lf 102083)) (node (lf 64346853) (lf 16373517928456) (lf 64346853) (lf 64346853))) (node (node (lf 3938825) (lf 214357) (lf 16792278825016) (lf 3938825)) (node (lf 32128196263) (lf 17479744648216) (lf 32128196263) (lf 32128196263)) (node (lf 14649952781) (lf 8954171205679150) (lf 14649952781) (lf 14649952781)) (node (lf 62245581) (lf 14311938367496) (lf 62245581) (lf 62245581))) (node (node (lf 49100435) (lf 23128201240) (lf 49100435) (lf 49100435)) (node (lf 6697699689188502) (lf 7048852832017438) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 32939281045) (lf 7895344989902920) (lf 32939281045) (lf 32939281045)) (node (lf 66450165) (lf 33585164) (lf 66450165) (lf 66450165))) (node (node (lf 86569) (lf 14182430317614) (lf 86569) (lf 86569)) (node (lf 17062723119) (lf 8737704047041576) (lf 17062723119) (lf 17062723119)) (node (lf 25475661) (lf 31733897252) (lf 25475661) (lf 25475661)) (node (lf 16807942717) (lf 16240104983588) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 52252295) (lf 216365) (lf 16240110262310) (lf 52252295)) (node (lf 5408123594653062156) (lf 13216704909336) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 60658375) (lf 7472853885685804) (lf 60658375) (lf 60658375)) (node (lf 8671741968485542) (lf 6696731277808648) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 25097) (lf 220075) (lf 15969252575292) (lf 25097)) (node (lf 10700453750265896) (lf 14183613110296) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 16247379040964) (lf 8881054755629110) (lf 16247379040964) (lf 16247379040964)) (node (lf 62772943) (lf 16236883745804) (lf 62772943) (lf 62772943))) (node (node (lf 15281266961550) (lf 30115938328) (lf 15281266961550) (lf 15281266961550)) (node (lf 16255308313) (lf 7894102402167838) (lf 16255308313) (lf 16255308313)) (node (lf 111255) (lf 8954175232211020) (lf 111255) (lf 111255)) (node (lf 66973427) (lf 31708993548) (lf 66973427) (lf 66973427))) (node (node (lf 14103628297) (lf 17068651507770) (lf 14103628297) (lf 14103628297)) (node (lf 34276212411) (lf 8949634914874408) (lf 34276212411) (lf 34276212411)) (node (lf 65119) (lf 29980392508) (lf 65119) (lf 65119)) (node (lf 6886012574028586078) (lf 14317294477348) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 3938827) (lf 198973) (lf 8175853869497386) (lf 3938827)) (node (lf 8468585999) (lf 14591636559896) (lf 8468585999) (lf 8468585999)) (node (lf 5912387943877872648) (lf 8881878047178796) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61196969) (lf 6486174799520776) (lf 61196969) (lf 61196969))) (node (node (lf 55913107) (lf 209263) (lf 32782739516) (lf 55913107)) (node (lf 49114803) (lf 17347405463576) (lf 49114803) (lf 49114803)) (node (lf 10892384841) (lf 7895892866672698) (lf 10892384841) (lf 10892384841)) (node (lf 62771889) (lf 12666678561804) (lf 62771889) (lf 62771889))) (node (node (lf 85667) (lf 14182426123294) (lf 85667) (lf 85667)) (node (lf 8471737907) (lf 8950595645378590) (lf 8471737907) (lf 8471737907)) (node (lf 25473561) (lf 12662662262792) (lf 25473561) (lf 25473561)) (node (lf 6777925769845846072) (lf 8386131711779854) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 31321313929) (lf 17480969944128) (lf 31321313929) (lf 31321313929)) (node (lf 34275679903) (lf 8739765631359016) (lf 34275679903) (lf 34275679903)) (node (lf 58981) (lf 18263054344) (lf 58981) (lf 58981)) (node (lf 17347441249) (lf 31703726116) (lf 17347441249) (lf 17347441249))))) (node (node (node (node (lf 71303) (lf 211225) (lf 8315216432485414) (lf 71303)) (node (lf 31590276779) (lf 17345813477460) (lf 31590276779) (lf 31590276779)) (node (lf 17068593) (lf 8737704583912492) (lf 17068593) (lf 17068593)) (node (lf 117349) (lf 9776452869128) (lf 117349) (lf 117349))) (node (node (lf 23529856651) (lf 218441) (lf 8387373225773104) (lf 23529856651)) (node (lf 23802498703) (lf 15417615608856) (lf 23802498703) (lf 23802498703)) (node (lf 54368971) (lf 7895341500241966) (lf 54368971) (lf 54368971)) (node (lf 8812479994762410) (lf 7331424369671176) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14955017) (lf 210303) (lf 14955017) (lf 14955017)) (node (lf 5586648824694721558) (lf 6767240414255134) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 43603) (lf 8739906291539008) (lf 43603) (lf 43603)) (node (lf 125557) (lf 24711819276) (lf 125557) (lf 125557))) (node (node (lf 24606232199) (lf 13424770706476) (lf 24606232199) (lf 24606232199)) (node (lf 11126791401141292) (lf 6133923054114856) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 128733) (lf 15349981936654) (lf 128733) (lf 128733)) (node (lf 66975475) (lf 8389842563551246) (lf 66975475) (lf 66975475)))) (node (node (node (lf 51718789) (lf 208165) (lf 16240104994854) (lf 51718789)) (node (lf 14645746219) (lf 13765120637976) (lf 14645746219) (lf 14645746219)) (node (lf 5840188786643076100) (lf 8738529217639468) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118375) (lf 6485350165793800) (lf 118375) (lf 118375))) (node (node (lf 7689) (lf 210263) (lf 13493747091512) (lf 7689)) (node (lf 8386960926004390) (lf 14594320924696) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 5984586550283113484) (lf 7894517940256822) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62233261) (lf 15961205821448) (lf 62233261) (lf 62233261))) (node (node (lf 57750676) (lf 26220194840) (lf 57750676) (lf 57750676)) (node (lf 8668436978551958) (lf 8948808938970142) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 8600133718083732) (lf 8951013599386696) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66448101) (lf 15969252575244) (lf 66448101) (lf 66448101))) (node (node (lf 14103629349) (lf 14044993460278) (lf 14103629349) (lf 14103629349)) (node (lf 17062196791) (lf 6767928951204904) (lf 17062196791) (lf 17062196791)) (node (lf 32815693) (lf 29974100006) (lf 32815693) (lf 32815693)) (node (lf 6849983639570135100) (lf 12667215434788) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 19149321) (lf 201009) (lf 12117478498346) (lf 19149321)) (node (lf 31721609898) (lf 14591099686936) (lf 31721609898) (lf 31721609898)) (node (lf 102985) (lf 8950597524426796) (lf 102985) (lf 102985)) (node (lf 12674634408839208) (lf 8385581150655496) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 9575653212428296) (lf 199017) (lf 15970863194172) (lf 9575653212428296)) (node (lf 46489257) (lf 17344721098776) (lf 46489257) (lf 46489257)) (node (lf 6020685853485732934) (lf 8952248134058038) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62770863) (lf 23634921484) (lf 62770863) (lf 62770863))) (node (node (lf 25443865) (lf 34142485528) (lf 25443865) (lf 25443865)) (node (lf 50688695) (lf 7050089782607902) (lf 50688695) (lf 50688695)) (node (lf 126687) (lf 8883531878035534) (lf 126687) (lf 126687)) (node (lf 64868023) (lf 14312731068430) (lf 64868023) (lf 64868023))) (node (node (lf 14107824649) (lf 14044996081728) (lf 14107824649) (lf 14107824649)) (node (lf 25954180767) (lf 7472303592996904) (lf 25954180767) (lf 25954180767)) (node (lf 130783) (lf 33596988) (lf 130783) (lf 130783)) (node (lf 6885977045520137278) (lf 23655899172) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 11279883) (lf 208189) (lf 15965769224234) (lf 11279883)) (node (lf 6319525391) (lf 17477865592856) (lf 6319525391) (lf 6319525391)) (node (lf 28104298121) (lf 8954170937243692) (lf 28104298121) (lf 28104298121)) (node (lf 61182633) (lf 6908799584595976) (lf 61182633) (lf 61182633))) (node (node (lf 55913093) (lf 203659) (lf 15969258885188) (lf 55913093)) (node (lf 63796915) (lf 17488603052056) (lf 63796915) (lf 63796915)) (node (lf 21274185) (lf 8952248670928954) (lf 21274185) (lf 21274185)) (node (lf 62235313) (lf 12667215434764) (lf 62235313) (lf 62235313))) (node (node (lf 10276865685341188) (lf 17068644167710) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 25684698795) (lf 8880501778585630) (lf 25684698795) (lf 25684698795)) (node (lf 59093717) (lf 14527762571272) (lf 59093717) (lf 59093717)) (node (lf 33484559033) (lf 8386544028643342) (lf 33484559033) (lf 33484559033))) (node (node (lf 15967659052168) (lf 15420057501768) (lf 15967659052168) (lf 15967659052168)) (node (lf 8950050334530718) (lf 7895478133890088) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 6381115388755739682) (lf 18269345800) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17346916929) (lf 13494536666148) (lf 17346916929) (lf 17346916929)))))) (node (node (node (node (node (lf 5639) (lf 203659) (lf 27950882852) (lf 5639)) (node (lf 5370334616419582986) (lf 15420594372684) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8740698673) (lf 8881877510307880) (lf 8740698673) (lf 8740698673)) (node (lf 117411) (lf 9776428751880) (lf 117411) (lf 117411))) (node (node (lf 53302923) (lf 215361) (lf 13492657616944) (lf 53302923)) (node (lf 8468057615) (lf 14042147085336) (lf 8468057615) (lf 8468057615)) (node (lf 31329718981) (lf 8949360842271790) (lf 31329718981) (lf 31329718981)) (node (lf 28628523) (lf 8597649457442824) (lf 28628523) (lf 28628523))) (node (node (lf 8138247) (lf 217465) (lf 16795503224912) (lf 8138247)) (node (lf 64320149) (lf 7048440515153950) (lf 64320149) (lf 64320149)) (node (lf 25469513) (lf 7261750335934528) (lf 25469513) (lf 25469513)) (node (lf 32004743344) (lf 16240641856524) (lf 32004743344) (lf 32004743344))) (node (node (lf 85543) (lf 13424769657896) (lf 85543) (lf 85543)) (node (lf 13081846043802) (lf 8951007962242078) (lf 13081846043802) (lf 13081846043802)) (node (lf 65385161) (lf 55330828) (lf 65385161) (lf 65385161)) (node (lf 8777846451450040) (lf 16236883769358) (lf 8777846451450040) (lf 8777846451450040)))) (node (node (node (lf 83595) (lf 206107) (lf 8174891259944998) (lf 83595)) (node (lf 8245948021818506) (lf 17484854656096) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 25953923248) (lf 7190141956287532) (lf 25953923248) (lf 25953923248)) (node (lf 28625477) (lf 12112894117896) (lf 28625477) (lf 28625477))) (node (node (lf 27829026447) (lf 210255) (lf 16241715607602) (lf 27829026447)) (node (lf 25681548967) (lf 13768878748696) (lf 25681548967) (lf 25681548967)) (node (lf 8247326714725514) (lf 8951010109725742) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12815647313020972) (lf 8316999112361992) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 81563) (lf 219519) (lf 81563) (lf 81563)) (node (lf 24878343847) (lf 7893140329486366) (lf 24878343847) (lf 24878343847)) (node (lf 109141) (lf 8951424842508352) (lf 109141) (lf 109141)) (node (lf 34022484723) (lf 25517651980) (lf 34022484723) (lf 34022484723))) (node (node (lf 31050256007) (lf 15419380383788) (lf 31050256007) (lf 31050256007)) (node (lf 8740697647) (lf 6556272961281064) (lf 8740697647) (lf 8740697647)) (node (lf 128723) (lf 28366102564) (lf 128723) (lf 128723)) (node (lf 8954181570909370) (lf 11704602217508) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 39654023) (lf 208167) (lf 8175853332626470) (lf 39654023)) (node (lf 8200149517) (lf 17063668104216) (lf 8200149517) (lf 8200149517)) (node (lf 7473132551373956) (lf 7472304129867820) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62771943) (lf 8314937528044552) (lf 62771943) (lf 62771943))) (node (node (lf 21258767) (lf 215387) (lf 13494536666172) (lf 21258767)) (node (lf 12869165) (lf 14045636759576) (lf 12869165) (lf 12869165)) (node (lf 31864494789) (lf 8880230121902134) (lf 31864494789) (lf 31864494789)) (node (lf 17074789935) (lf 16785839548424) (lf 17074789935) (lf 17074789935))) (node (node (lf 8138255) (lf 25787400216) (lf 8138255) (lf 8138255)) (node (lf 16257413687) (lf 8878989950086174) (lf 16257413687) (lf 16257413687)) (node (lf 36375) (lf 8954174695340104) (lf 36375) (lf 36375)) (node (lf 33354359) (lf 16245742149644) (lf 33354359) (lf 33354359))) (node (node (lf 14107824679) (lf 13219146793018) (lf 14107824679) (lf 14107824679)) (node (lf 17062194735) (lf 8949360036965416) (lf 17062194735) (lf 17062194735)) (node (lf 66435797) (lf 15349990849584) (lf 66435797) (lf 66435797)) (node (lf 34022746348) (lf 15965762901028) (lf 34022746348) (lf 34022746348)))) (node (node (node (lf 22584560772) (lf 205107) (lf 12667234316330) (lf 22584560772)) (node (lf 6589011495) (lf 11980286482456) (lf 6589011495) (lf 6589011495)) (node (lf 14114132549) (lf 7895478670761004) (lf 14114132549) (lf 14114132549)) (node (lf 65393383) (lf 6697143594672136) (lf 65393383) (lf 65393383))) (node (node (lf 47000211) (lf 203117) (lf 16386402865212) (lf 47000211)) (node (lf 50684585) (lf 17344989535256) (lf 50684585) (lf 50684585)) (node (lf 32132931215) (lf 8738943413551162) (lf 32132931215) (lf 32132931215)) (node (lf 34288291503) (lf 31165794316) (lf 34288291503) (lf 34288291503))) (node (node (lf 49689) (lf 12528863702046) (lf 49689) (lf 49689)) (node (lf 33468804777) (lf 8738939655454750) (lf 33468804777) (lf 33468804777)) (node (lf 111193) (lf 8954176305952852) (lf 111193) (lf 111193)) (node (lf 16271069753) (lf 8385307078052878) (lf 16271069753) (lf 16271069753))) (node (node (lf 31319216807) (lf 15418957791267) (lf 31319216807) (lf 31319216807)) (node (lf 34275686071) (lf 7191378370007080) (lf 34275686071) (lf 34275686071)) (node (lf 15491736383696) (lf 25534965310) (lf 15491736383696) (lf 15491736383696)) (node (lf 17557085600958) (lf 16242520911908) (lf 17557085600958) (lf 17557085600958))))) (node (node (node (node (lf 34323) (lf 198925) (lf 31172120612) (lf 34323)) (node (lf 5372024291182003210) (lf 14596229081166) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 17071673) (lf 8954170400372776) (lf 17071673) (lf 17071673)) (node (lf 124651) (lf 6483700898339848) (lf 124651) (lf 124651))) (node (node (lf 20208141) (lf 202053) (lf 16378886649904) (lf 20208141)) (node (lf 5442533085787212814) (lf 17065815596056) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 7614145052117128) (lf 8949635720180782) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62248651) (lf 14311925774344) (lf 62248651) (lf 62248651))) (node (node (lf 41758343) (lf 201607) (lf 41758343) (lf 41758343)) (node (lf 64054420) (lf 7892865451577374) (lf 64054420) (lf 64054420)) (node (lf 30253883081) (lf 8950600208781376) (lf 30253883081) (lf 30253883081)) (node (lf 32302643) (lf 23638073356) (lf 32302643) (lf 32302643))) (node (node (lf 5299825684777029154) (lf 15419379335208) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17205014647962) (lf 8951420279105566) (lf 17205014647962) (lf 17205014647962)) (node (lf 63069) (lf 28368203788) (lf 63069) (lf 63069)) (node (lf 33356411) (lf 8175850111400974) (lf 33356411) (lf 33356411)))) (node (node (node (lf 9703941) (lf 217375) (lf 8175441015762982) (lf 9703941)) (node (lf 8200149547) (lf 17488621141116) (lf 8200149547) (lf 8200149547)) (node (lf 50688176) (lf 8738254339730476) (lf 50688176) (lf 50688176)) (node (lf 62247653) (lf 14311925762056) (lf 62247653) (lf 62247653))) (node (node (lf 14179607584394) (lf 218447) (lf 15967641958456) (lf 14179607584394)) (node (lf 32128196267) (lf 15418152481816) (lf 32128196267) (lf 32128196267)) (node (lf 14651005509) (lf 8952247060316206) (lf 14651005509) (lf 14651005509)) (node (lf 62248653) (lf 8317823746088968) (lf 62248653) (lf 62248653))) (node (node (lf 41760403) (lf 21918923800) (lf 41760403) (lf 41760403)) (node (lf 25683650215) (lf 6415534129699870) (lf 25683650215) (lf 25683650215)) (node (lf 6128983214411523092) (lf 8883529998987328) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66448115) (lf 31703726092) (lf 66448115) (lf 66448115))) (node (node (lf 8104385361822854) (lf 17477875334188) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8740695583) (lf 7259960408300584) (lf 8740695583) (lf 8740695583)) (node (lf 128667) (lf 55343140) (lf 128667) (lf 128667)) (node (lf 17346914877) (lf 13078996995108) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 43851399) (lf 203051) (lf 8319477040074790) (lf 43851399)) (node (lf 14645746213) (lf 11979749609496) (lf 14645746213) (lf 14645746213)) (node (lf 101959) (lf 8950047768608812) (lf 101959) (lf 101959)) (node (lf 62770855) (lf 6204150064894984) (lf 62770855) (lf 62770855))) (node (node (lf 25101) (lf 213345) (lf 16380765699132) (lf 25101)) (node (lf 12868137) (lf 17069305270296) (lf 12868137) (lf 12868137)) (node (lf 16245767640260) (lf 7895480012938294) (lf 16245767640260) (lf 16245767640260)) (node (lf 12886153764576302) (lf 12663457324044) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 15277104901262) (lf 27700010008) (lf 15277104901262) (lf 15277104901262)) (node (lf 8739115545) (lf 7190414955148318) (lf 8739115545) (lf 8739115545)) (node (lf 114393) (lf 8741144852742220) (lf 114393) (lf 114393)) (node (lf 66974455) (lf 16798721298444) (lf 66974455) (lf 66974455))) (node (node (lf 14105727525) (lf 15418170064954) (lf 14105727525) (lf 14105727525)) (node (lf 25954186935) (lf 7894103744345128) (lf 25954186935) (lf 25954186935)) (node (lf 129757) (lf 15349992946744) (lf 129757) (lf 129757)) (node (lf 34021169372) (lf 23638073380) (lf 34021169372) (lf 34021169372)))) (node (node (node (lf 26887656070) (lf 217399) (lf 16240641865770) (lf 26887656070)) (node (lf 8468586023) (lf 13766999693336) (lf 8468586023) (lf 8468586023)) (node (lf 14116229641) (lf 8740315924047916) (lf 14116229641) (lf 14116229641)) (node (lf 33481412265) (lf 8315624722817032) (lf 33481412265) (lf 33481412265))) (node (node (lf 18969802318852) (lf 203119) (lf 16799258171452) (lf 18969802318852)) (node (lf 10774259678340642) (lf 17345794844696) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 8389164252630158) (lf 7895343110854714) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 62773969) (lf 33572876) (lf 62773969) (lf 62773969))) (node (node (lf 20003) (lf 13426109218846) (lf 20003) (lf 20003)) (node (lf 33470902953) (lf 7895064474849310) (lf 33470902953) (lf 33470902953)) (node (lf 23374361) (lf 8954181137791096) (lf 23374361) (lf 23374361)) (node (lf 6777925770117427256) (lf 6697144399978510) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 24876765833) (lf 17068653080640) (lf 24876765833) (lf 24876765833)) (node (lf 25683648159) (lf 8880228242853928) (lf 25683648159) (lf 25683648159)) (node (lf 30257295568) (lf 31193890920) (lf 30257295568) (lf 30257295568)) (node (lf 17347443321) (lf 26324531236) (lf 17347443321) (lf 17347443321))))) (node (node (node (node (lf 75397) (lf 211217) (lf 6485629070234662) (lf 75397)) (node (lf 25144153739) (lf 17482447125582) (lf 25144153739) (lf 25144153739)) (node (lf 17070641) (lf 7259960945171500) (lf 17070641) (lf 17070641)) (node (lf 124579) (lf 7328125834763272) (lf 124579) (lf 124579))) (node (node (lf 20725263) (lf 213321) (lf 8175854674803760) (lf 20725263)) (node (lf 23802500751) (lf 13218583964696) (lf 23802500751) (lf 23802500751)) (node (lf 8177645701662856) (lf 8879679292342318) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62772907) (lf 16785836374024) (lf 62772907) (lf 62772907))) (node (node (lf 6565397) (lf 215421) (lf 6565397) (lf 6565397)) (node (lf 7664854567) (lf 6133921711937566) (lf 7664854567) (lf 7664854567)) (node (lf 59089613) (lf 8880506341988416) (lf 59089613) (lf 59089613)) (node (lf 64874163) (lf 16241447165964) (lf 64874163) (lf 64874163))) (node (node (lf 24607806119) (lf 17343524698152) (lf 24607806119) (lf 24607806119)) (node (lf 16793237037) (lf 8883525435584542) (lf 16793237037) (lf 16793237037)) (node (lf 114397) (lf 31733897228) (lf 114397) (lf 114397)) (node (lf 66451187) (lf 8387368662370318) (lf 66451187) (lf 66451187)))) (node (node (node (lf 18106885) (lf 202021) (lf 13491315439654) (lf 18106885)) (node (lf 6051088909) (lf 12528165338136) (lf 6051088909) (lf 6051088909)) (node (lf 104131) (lf 7049679344792620) (lf 104131) (lf 104131)) (node (lf 62245573) (lf 18287183880) (lf 62245573) (lf 62245573))) (node (node (lf 7693) (lf 217429) (lf 24729647160) (lf 7693)) (node (lf 32123997839) (lf 13769684058136) (lf 32123997839) (lf 32123997839)) (node (lf 5984586550283113540) (lf 6768205708162102) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62245549) (lf 8319473013542920) (lf 62245549) (lf 62245549))) (node (node (lf 49100427) (lf 26217568280) (lf 49100427) (lf 49100427)) (node (lf 8668436978558118) (lf 7893277768440862) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 8600134121530564) (lf 8739769926326344) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65399525) (lf 16243326221324) (lf 65399525) (lf 65399525))) (node (node (lf 6587436581) (lf 15416559452206) (lf 6587436581) (lf 6587436581)) (node (lf 17062723103) (lf 8878441536445480) (lf 17062723103) (lf 17062723103)) (node (lf 32817757) (lf 55377956) (lf 32817757) (lf 32817757)) (node (lf 16805837373) (lf 16377544461348) (lf 16805837373) (lf 16805837373)))) (node (node (node (lf 6977933276680327) (lf 210223) (lf 12117460672554) (lf 6977933276680327)) (node (lf 31856089771) (lf 13766462820376) (lf 31856089771) (lf 31856089771)) (node (lf 52792967) (lf 7895066353897516) (lf 52792967) (lf 52792967)) (node (lf 119401) (lf 7330049980126216) (lf 119401) (lf 119401))) (node (node (lf 41481) (lf 197987) (lf 16244131530812) (lf 41481)) (node (lf 23802501801) (lf 14595931543576) (lf 23802501801) (lf 23802501801)) (node (lf 106063) (lf 8951423500331062) (lf 106063) (lf 106063)) (node (lf 62772911) (lf 19092478988) (lf 62772911) (lf 62772911))) (node (node (lf 7824008685366414) (lf 33337176088) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 10981929802813464) (lf 8738527338591262) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 108231) (lf 8741145121177678) (lf 108231) (lf 108231)) (node (lf 64874167) (lf 32782739468) (lf 64874167) (lf 64874167))) (node (node (lf 7663276553) (lf 17342315427898) (lf 7663276553) (lf 7663276553)) (node (lf 25954184879) (lf 7050091124785192) (lf 25954184879) (lf 25954184879)) (node (lf 48671) (lf 31193878588) (lf 48671) (lf 48671)) (node (lf 6886012574028577854) (lf 15966568210468) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 7084555) (lf 199997) (lf 8316591358901290) (lf 7084555)) (node (lf 14914708015) (lf 15416273426456) (lf 14914708015) (lf 14914708015)) (node (lf 5912387943877871624) (lf 8952246791880748) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 33481411241) (lf 7330599735944200) (lf 33481411241) (lf 33481411241))) (node (node (lf 76421) (lf 218023) (lf 13494552397886) (lf 76421)) (node (lf 48064147) (lf 17484844941336) (lf 48064147) (lf 48064147)) (node (lf 13040393805) (lf 8881055292500026) (lf 13040393805) (lf 13040393805)) (node (lf 62759601) (lf 22295890956) (lf 62759601) (lf 62759601))) (node (node (lf 87715) (lf 14594742986782) (lf 87715) (lf 87715)) (node (lf 8471737899) (lf 7473126884546590) (lf 8471737899) (lf 8471737899)) (node (lf 31765065) (lf 15349175054344) (lf 31765065) (lf 31765065)) (node (lf 33485089513) (lf 12663458394126) (lf 33485089513) (lf 33485089513))) (node (node (lf 12668050427016) (lf 14045667956808) (lf 12668050427016) (lf 12668050427016)) (node (lf 6768549873409182) (lf 8880503120762920) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 54887) (lf 11700575672328) (lf 54887) (lf 54887)) (node (lf 17347441217) (lf 31972685860) (lf 17347441217) (lf 17347441217))))) (node (node (node (node (lf 75399) (lf 213273) (lf 11704624763942) (lf 75399)) (node (lf 31590274699) (lf 17483252431956) (lf 31590274699) (lf 31590274699)) (node (lf 33849913) (lf 8878442073316396) (lf 33849913) (lf 33849913)) (node (lf 28627557) (lf 7328538151626760) (lf 28627557) (lf 28627557))) (node (node (lf 27824823947) (lf 211277) (lf 13492673349680) (lf 27824823947)) (node (lf 32124526247) (lf 17066889341976) (lf 32124526247) (lf 32124526247)) (node (lf 61709003) (lf 8950872670771246) (lf 61709003) (lf 61709003)) (node (lf 121453) (lf 8175849306094600) (lf 121453) (lf 121453))) (node (node (lf 5047131659050690568) (lf 211867) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 5588619561984091174) (lf 7048715393062942) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 109267) (lf 8951012525644864) (lf 109267) (lf 109267)) (node (lf 16271074901) (lf 15967641956364) (lf 16271074901) (lf 16271074901))) (node (node (lf 31052354215) (lf 13426112888876) (lf 31052354215) (lf 31052354215)) (node (lf 21732013667372) (lf 6556135522326568) (lf 21732013667372) (lf 21732013667372)) (node (lf 113307) (lf 16385203297294) (lf 113307) (lf 113307)) (node (lf 66975467) (lf 8601223675566094) (lf 66975467) (lf 66975467)))) (node (node (node (lf 69127) (lf 197927) (lf 16377544472614) (lf 69127)) (node (lf 14641550861) (lf 14039999593496) (lf 14641550861) (lf 14641550861)) (node (lf 5840189336398889988) (lf 8949635451745324) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29151847) (lf 11425702497288) (lf 29151847) (lf 29151847))) (node (node (lf 12852745) (lf 214359) (lf 14318380818488) (lf 12852745)) (node (lf 8386960926004366) (lf 15418957791256) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 5984586550283110412) (lf 8738942876680246) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 31869737645) (lf 8390116636153864) (lf 31869737645) (lf 31869737645))) (node (node (lf 112794) (lf 25007256600) (lf 112794) (lf 112794)) (node (lf 8668436843023510) (lf 6556821374921758) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 48729) (lf 8741144315871304) (lf 48729) (lf 48729)) (node (lf 66448085) (lf 16244131530764) (lf 66448085) (lf 66448085))) (node (node (lf 7663276583) (lf 14182432414774) (lf 7663276583) (lf 7663276583)) (node (lf 8471207455) (lf 7471616398224424) (lf 8471207455) (lf 8471207455)) (node (lf 59095765) (lf 15349988228134) (lf 59095765) (lf 59095765)) (node (lf 6849983639568037948) (lf 22832763940) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 19157513) (lf 203057) (lf 12254917452842) (lf 19157513)) (node (lf 31721609898) (lf 15415736553496) (lf 31721609898) (lf 31721609898)) (node (lf 14112034373) (lf 7895341231806508) (lf 14112034373) (lf 14112034373)) (node (lf 12673603213496360) (lf 11700598232072) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 75283) (lf 201065) (lf 16245742149692) (lf 75283)) (node (lf 50684591) (lf 17482160576536) (lf 50684591) (lf 50684591)) (node (lf 6020121941324106766) (lf 8883528656810038) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66969295) (lf 24710760460) (lf 66969295) (lf 66969295))) (node (node (lf 33311) (lf 13422887981086) (lf 33311) (lf 33311)) (node (lf 48590505) (lf 7190827272011806) (lf 48590505) (lf 48590505)) (node (lf 126663) (lf 8741145926484052) (lf 126663) (lf 126663)) (node (lf 127609) (lf 16236883757070) (lf 127609) (lf 127609))) (node (node (lf 5334235587691431944) (lf 14182024780864) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 34276212399) (lf 7894516061208616) (lf 34276212399) (lf 34276212399)) (node (lf 114335) (lf 55377980) (lf 114335) (lf 114335)) (node (lf 34291445439) (lf 23906509860) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 40705675) (lf 197951) (lf 16240647133226) (lf 40705675)) (node (lf 14910510631) (lf 12530312829976) (lf 14910510631) (lf 14910510631)) (node (lf 31325523593) (lf 6556823522405422) (lf 31325523593) (lf 31325523593)) (node (lf 33481396905) (lf 7331012052807688) (lf 33481396905) (lf 33481396905))) (node (node (lf 77335) (lf 211321) (lf 16244136794180) (lf 77335)) (node (lf 8527424342803602) (lf 6063278089326622) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 25469519) (lf 8883529193680954) (lf 25469519) (lf 25469519)) (node (lf 61186737) (lf 22832763916) (lf 61186737) (lf 61186737))) (node (node (lf 10280714513697314) (lf 17343522076702) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 25684694683) (lf 8950870523287582) (lf 25684694683) (lf 25684694683)) (node (lf 56994505) (lf 15352396292104) (lf 56994505) (lf 56994505)) (node (lf 33481405113) (lf 12663476219918) (lf 33481405113) (lf 33481405113))) (node (node (lf 8175442375036040) (lf 17069324955720) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 8950050333482142) (lf 8739903070313512) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 118501) (lf 13074970449928) (lf 118501) (lf 118501)) (node (lf 17346904641) (lf 15968447265828) (lf 17346904641) (lf 17346904641)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x312a3da72b86fa7479d3a12084ee8f963db71782da11684da8eecd128c6e31a10463531b99c5e0279c2e747a3da419906e48691fa42590f28d49cae13580fa8e7635371784828ee631b42791fa41b82fd42ec4de1939cd60bc9c5e0b6a39a8f8a3528fba3b28ff8e2a7598c560bf9d1e41a921e42ea3198ffe3e20bc864e8fb845272ba3b28e685fe00f9d1e0d583668f686d231e8c9e4199d624868d12475a3e63659d3a8fecfa21fc63ef0bc8c12307836600f85fd8d4dcd6137864e8e6a3fe8fe809e70b9d1e8f6906648690968d4a3ee72b63ff73584de8f8864e8e682f271782da3048c928ec9d5a8fb8c4a72b82fe747a3e64199d3a48685664259c2e8d4c0fa8d463fb73584de193a39a8fb9cae8fddd1e717845a19382f28f6906648690968d480fa70ba232159a3f37589d3a887cd1288763ef73584de193a39a8fadc5e1539d3a74784828f9e3da203a33b41aa33a16a63e3193a39a0bc803a01280e617f8c1674783668f6906648690968d4a3df72b8552414635371784820b684168e78d121bba352758639b0bc84ca8e6a3cb00e804a0d98c1617f639b13282f28f2836600f809e17f9c2e30784d68e663cb1328c12327845275884da72b44df73582f2721a3ca13284e28a584e61379c2e7589d3a0408d2e1be84518f6dc5e120a3ce1819d658f5dc5e8f4c06270063cf0b68c560bf63cb7359c5e0b6860270f9d1e01a84820be906a48790ba71784828c663778dd9d5e7588d0a35363c7717a3c31219c018efd09641f84121038bee00383218eec6e61be9d3a20387358edc6e671782da8c89cae1be9d3a747880e3da87398ecdc5e115845a1139cad8ebd06e8ead1fa43c87358e7c2da116840d8e6c45272b500f03c9c5e01882da419900e1058be60c2500f4199c5e0189d3a0b6909e40390ca8e69c860c282fa2fa8c560dc9d6673f9d1e1bb860673b8636177639b4199c5e0189d3a8e69d5a8e79cee8e9cc920ba9c5e0b6830a30e8c523158c5a7579d667528e2a219a3a33588c358e7e39a7568c920ba906671780620b686f60c282fa2fa8c523158c5a0da85de1799d5e7599d4a18981c20d89c3e0098d7a89b639b4199c5e8e5c0628e4c2da3128309470c0aa0d84f1701ea26d3c1cf062a98f1509bd1fa470426b09b826a016638f0b8907e42583228e2c00e10563870ac86ad8e0dd5e3da8d558dfdd6215c9c2d8decd1275863773da9d5d8dcc552027844a30483658dbc6e61cd9d1d8d7c4ca8d6808674ea35e0c8636b47e90f18d9cb9e3e663630b784ca0c7832218d808674e855a70b635f322855e758635b13282de18c831e0c68c8a0219d621589c2d8d5d21a430504b1bb8735406d01a412634f254a34d8d4c56a74e4f8f3e38b3a3e7634f2938a528d2c89a752634721988998d0d1e647d633f027835d8ced21e42e63377589c2e040a23d8ccc3560d6803a30484518cbcc9275662cf8b384158cad21a41f63270c8808670b631b8c685a9421d00e42163233438411346cd1a3478b618c7dcae735a296134865e74e631b20c9d698c5c6f27476313009802a0d78c12112630f14984458c2cdf675662cb13d9cae1328512143a2c98c1e2e2106630388881dd402d07e40291ba32e62ff48690958bececa75a62f73d79d698bcd0828bbd21e43149ab00e8449267c9aa2cd899d8bae26a0a0502746590252bfcafe8b9cb9229d62cf8b39095447d02247e911d8b3d00a8b362e303c9c018b7d1ce8b6d1fa41b62d7314806a0c262d334d810e11362cf40781218b2dc2e758810234b8449414dc0205c9c2d2f4cb7e2be8bd1058d23e414415f057803a05854a31a8868e1a994a18b1c6961aa952d8b0dd1e75a882a73f62bf0208c820c85c9f8af9c7272784de72a62bf8af9c821349c758afc4f61339ccd8aec1ee18862b70438b618acce2a3188e858abe2ae7448ec674362af3b48ece76362ab1b4885d8a9cdb630d62a32a78a9a03f81062d8629f0408d22114510f481920a443629b483913747b91358a5dc8673584ce72b6293011802631c88958a3c3860db9c618a2cbb28a1cb0a2f56283093829d243cbb689348f724388f62b2627f1be85fe307845189ecd3211262773d28f4630d623788d82ae89cc262016492f3208325248c92e2a8892189bc86629a8c722264d2b132812a89b4d2734a8d262d8626f51a8132520626b094825601662674678ccb48a9165331ccca2f88cc5898c262044625f24d89716ccc94a2785b1f0ba83f9457db1e6c8882a6cc4fbf2ee8aca3ef8b61405d016457625b2ed88a624e8a1227562573cda2531088719893c8a6277624b3d08fd1891c93a265624371d9cc60e39cd988fcd2e1144713110844a0968d3234d8b611c3c7122d7870d88ecd0e3536237085825e0ab623315b836588bc2660a862272bd869a3b74b172c596ce69482ba5604b1788997220ad95e529fca3a29f8b16297622b09382a1889c2d20b1948d888dc3e08c9cfd887c2e214186ee104621b0b68301) (ReplayFast.packedGroup 6 0x3d790728d08e451acdcfe20f9c5e0dc85c652a46af0069cfe1ac86ae3b2a2226bec60a75951f70b68c4a3b482fe1ac906a48790e5355c0fa13e8415226c4fe2264a6706f81ce198489b322a38d198dc5e70f806a8c044370bc85361978359078c4560069cfe71782da0c282fa3128372756a3a6721402f115801a73f82f271782da12b9d1e7579c0231480620c2906641b907248691fa479907e47390368fda4023559c3e198843617f804a00b805606f84520788c023418a4e354895225aa349198dc5e0b68c52018830a41c91e647d906e47e90220bc8c063078c2a3858e2a1149d6600a80e63da8e4a8d3812110dc6267009c5e0b6845612b9d5e31480620069cfe0c2906e47e9022419921a41f82f26be9afe8c9802a01480e610d8122188895225a9d4a31c889a2248c362998c7a3ae88aa24a8aca3248c8e1989c86758a40674e63277009d1e0069cfe71782da11584ae7578c52018830a419921a41fa4020bc8452341a3263d89d698c9dc5e0b68c52018830a8bed06e47e91ce3534d570069cfe71782da11584ae7578c527008062747830a419921a41fa4028fd907247991f641b91fa47382f2073860a7598f6a8ffa40a74ea40e72183728be862617c8d56114a23e3089d620168c8a01f8325355c01a73f9c5e0dc82da11584ae7578c5270080620c2906e47e91ce419921a41f82f201484368c98c7a2fb8c8230d8d56756896a3199d498bec1ce0069cfe0bc85fe385a2fa391640f0bc865e17fa27e305803a0d9640b3da9c5e0b68c52018801a73f830a41b91fa43c880a1d064070b68372144831d900dc5e149852a7219d3a0dca3598ffdc5e314802a01e9d4a25a8d563418d0a114853275863f771782da31480620069cfe0c2906e47e90f21b986fa74e880a1cd50bb04090b98facb9e3e444df41f9096137621f717846a0b6a21e1039d6203e854a70b48832fb832910ec86225a8881006dc5e10e9d5e006a3b71279d1d006dd1e7179c02018843a75786067598c5600686e60b68f6a8ed63e38bf9065448d19644863b3717849a74750bb14b844910ec01a1b9843a8ec84ae72b9c0203c9c5e018845642e63b3006843a0bc9c5e6bfa3b21be8d227479d3a8f8844a0409c0270b849a3789d6a758a24a1468fa661063e30069d1e1be843a14985328f89c858f9e32a41963e37589d3a7179afe37d85be16e9d5a75aa24a0de88163e997c98f6c2da0c263b372b9c0200686e68ec84398edc30a41b91fa43c873d8ecc0f27178062747846a42ec2da3789d628ec8d1242e84198ecdc5e312a3098e0c37a72163773e99a6546bcfa63654cc33309c5d006dc5e747801a330c49a70048f70218329137c4f61bb84121038bee0038329006c8f671782da1819d66315860270f806a0c2906e47e91ce419921a4259d1e10e9c0200691ae7218cc20de84dd46bc43a0bc864e17f803e0d5853e14d85267589d3a8879cad330dc02006860270f9d1e23d9c5e0b686067598c5601a830a41b91fa4739066486907e10e8cc246ba32632084df1379d598c9c2f271782da8c98452012810217f9c2e18980860c9632771782da132852e8c951af700909671782da72b80f246ba353105a2f73438d127578de275851af72b84ca13f84f67589d3a21285d237884c1330dc02006860270f9d1e23d9c5e0b686067598c5601a830a41c91e640d906e47e90224739066486909641f843a3418cc225491ae8bd9cae10584ca13f84f67589d3a345884a13085d18bdcd067178c563489d5e3da8d4d46bcc223009c5e01a82f20b6800e00580f20789cae2938a5234b9d4a758889a322802e0c9862617f4cc33419c5e315812203c9cae348a381006c60270f88f671782da1819d66315806a0c29072479903641b91fa408906a48791be419921a46b843a0bc836a0f883c61af9d5a72185fe320802e01581be0788a4e2949d4a8bd8c02341889a225895222e8122330801a38f8bf98bdca527528a4e3209c5e0b68c5601a830a41b91fa408906a48791be419921a41fa2f6048895222388ba32f62f771782da039800e03c832272b84ca11448f710e860270f9d1e1819d6623d9c5e0b68c5601a830a41b91fa47384de7568ec675a4e2f22b805923dce1671782da315806a0c2907247991f68bd8e4521fc0f204844df7178c5637a8df68dd443b0bc9c5e0b69afa6bf9cd6137836a0db839e7219d5a1938c920d8803a00f80aa029843a17f86021818c063078e2e70f9d668ec8aca01a8c560c28efe41d8d0246588ba23d91227528862294887d10edcd671784de0db9c860da864e0bc839e7568c920d8809e70b80460d684ca0b686e617e86021819c3e7479d6601a8c568d4848272b830a10e906641b8c3648691fa317909643ca3b675763530b6845a03e840e42ed09e47e906e0c244df73584de42e86e68f884ca8f99cae8d4a3f67178c9e3249d627568c4a8f663e773584de42ea3e2132a3e98f8c6e619382f2717a3520d583660f58c9e7569d62)) (q (ReplayFast.packedGroup 6 0x1ab9066486801a73f9c5e00b9cd60e5889a355a37d137c3ee1328662721881a1ab9066486909641f801a73f9c5e00b9cd60e582da18ca35a0c7831a72b8bee8e243ef0069cfe717802e735839619883ee20684de8a584b25ce44df4039c2e1989c86137881a1ab906648691d641f801a73f9c5e00b9cd60e582f20b697420409d3a114a23e3419d621398c8a608831e3658806189a3f9198c4de20686ae41a921e46f9066486909600b9cd600682f271782da1ad9d3a197a39a61aa3ee47d98461149c2e72b80fa07884161989d6161ac6b674e881a1ab9066486909671782da153856a1598a6672b58470278cc21008355206c02e8f19cd51adc6b62069cae1549c2e403dc0200b8172735481b1ad84ca00b9cd6717845a1ab90664869096206856e414481b7359c5e11682da7588d1240346b700b9cd65d09cae134801a73f881a717845a0e586b55d0c01a73f802e735881a5d09052608c4de0069cfe717802e73583960bc810211084561ad5743137802e73582f213b84ea8cd44df0069cfe717802e73586e61379d3a2069d1e120a3ae1ab4cc3324a2e11ade33a1abc01a73f9c5e00b9cd60e586b1137c6e60069cfe717802e73583960b686fa72b845a1ac906648690961379d621368d1210444df0069cfe717802e735839672b845a1ac906648682da13784ca15aa3be72144df0069cfe717802e7359cae11683961ac906a48791be419921a42584de198cbe62fb8d0e757801a73f9c5e00b9cd60e58dda75a9d5a3b48cb9137c02e7359c5e72b845a0bc82da106841203ea2968c7a34900bdc5e7008062137802e0b686621b986fa8ec9cae0be80f2419921a425a2f61064663137801a7478cc21ac906a48790e675aa2c219886261ab466313782f27478cc21ac9d6a41c91e640d801a73f86b63b29d6638a860a17f81be19846b77478cc213786b241a921e75a90e6006a3021ad533f0428b6120fc52a34884451addcfe888883e1ad4503151a37a14051f70bca3c9140dc5e0b684ca150841603e9c2d137c02e0069cfe71783720e99c864129d5900be38e00b440f13285268879cad00bc4de17a802e20184de1b9840e0da850126ae36a41b440f00b880613786e61038503747a3ae1ac440f1b9801a73f82f271783720e99c867568c920d6852672b840e425921a43a88068db402f74e802e0069cfe14089aa747880a61197421a494d9103c01a73f82f271782da0dc83a67219d5a324a3260d69c2e13280fa10349ab17a84dd140c4de1b99d3a00b82f271782da0da89aa72b8502721a2ca8d4a3bd140c36a26a9cae13786e671782da0f39d5a3128502132853e8ee9d61140dc5e7568c4a26a9cae137802e17a86e674e82f271782da14083663279d6234485068c6450374e801a73f809e70b8502608880a74749ab1379d3a00b801a73f82f26bf870a747880a1ac906617a921a611907e18ca40272198221e3989e1999d623f6851a328a32d199cc9e34b89aa0d944df74e802e0069cfe0bc9afe47d836a13783fa747880a33086b2419921a41f85ce61a933e1bb9cae900a30e11098228fb803a00a81021df866688d96398e9c46e700573f348a30d137c36a0f39c8674782f200ba2ca0069cfe18c9c5e0b68cc21ac9066486907e137831e72b8c8a8d69d6234b844547ddd3a5cf801a73f9c5e0e99d5a47d8df6757634f2e689995cfdd3a00ba34e72b9d1e33086ee5cf634f74ea34e8e3ccc2747634f00b801a73f82f28d3a40241fa35348690661ac634f5ce8442111a2ca00e8c120d79c858d2cc9e8cbdc2e8b8c09e0d951f77178c5200b801a73f82f20b6836a0dc9c86324a32670b91f68b89cae34380fa140841642791fa41ba3078f483098b8c526110803a0d751f78ed9c5d412c2f21978c920f385360d6489b3448899403e2e21054a677589c2e078cd1214280fa105402f0bc81e2721900e027853a47d802e72b84560069cfe74786b241b91fa43c8a660d9865e74e880a4124a67027a32e47d801a1ac90724799036419921a4258c160cf8c9e7588d1229982f271782da17f86e68c1632f47d86b2419921a42582f20d78356327865e8fc632714e8c920f3a33d47dc01a73f82f2717836a0e9a32e0d7500f0789c8600b9cae70b900e140850a74e9d6232785c610d500f00b9cae03e845671782da40386b2419921a425a3511acdc5e0b686b1403c01a73f9c5e74781e2721802e72b84560b6836a0e99d5a324843674e86ee1039096486900e7004d5702184fa0b691f60c88be22fb82fe8f88d5547dc2da41f9082486921e419909a0bf8be635546b38f582f9078c01a73f9c5e0dc86b200b9cae0789d6275a84560069cfe717a2c247d9afb37a9d59078c01a73f9c5e0dc84560b68d1213f8c8a226831e4869082419921e426841600181e11cec09a2b246b375a85ca189801a73f9c5e0dc845620f86b21a6a2228c086e67479afa8f38f5e41c873a43dd1e643d630307382f271785fe3858e2a7599d1e315a3ce) (ReplayFast.packedGroup 6 0x2ef87da88b586b093907d611ca462d8582389a827d5d0c2ce526521333392123cb8f915ceca8a23a52133388c363e2cd5a3cc8f8947ecbbe47e4abb2ae8ac647ec7a688b51e32d78f91436d20a43650434829041476cea23a68c35470cb9e3cd8f9124bcbb224b51b736f89d146bcbba1f08fce2d782a1469cbba1f0a22945acf3e3ce8c35459ca463ce8e3544bc50a84750ff2ee8f421f68fd9439ca3e29d4a6f28f8a6d433d1aa46940e32ee87ea3708fd5037c0de00980e1432cb863e4462b3388629373cdca3738c35431ce5639b8c35430c5ea1c350a33c8872a3de509f1b58855426cb9e3e5509717a8715422cda636c8c3541fcbbe1ec82220a8506f3a28f11418c24e09f50532e28279411cb0e33c8f111adc6b6459503f3488449403d19a398d23e48e4e4f17a8671355cf36341cb9635c8f95323cea60888bf317a86c219c4be72ea8e961d88fad2f8cbaa3a587923eb4bd32ec8b8a8a146632ec8661299d22a489492f2e28bd523dc8ee226d166220d22a44b481b4829169203c7ca088a22d137cbaa3c78fe61378fae1e6d2261add22a49046b3459922a40f46af3d08e9e2ee87aa3f346632c2854918ccc8e3f2462b3a78bba3338c363cf8da63f245df3938e6230d45db46a9061152cb862f5450346991aa48444df3f9841f3c78f79104cbb22f4440f3a783ef39c830b2c08f090c0c06e0c042f73298ca22b241c33d080fb3ad8fcd00bcc423b18cb9007c2ea32991c1004cc2630480920d7400b717801e735a3c203e801e73584ca0069cee71782da0049c860029d5a0e786b2419921a42590c200b85e6005a39e8f7402f0079cd6717800a756839e1ac906648690960049c8603e84ca0b68bf6104a3dd002c3ee0bd9cfe03e81c270f802e0069cee71782da10785e6002830a315840d107c01a73b8e1a103c60e759402f0079cd600b9d3a747880e03ea3aa43241c30fb80fa00b9d3a132801a73b9c5e0b6806a070a2d60c29d5e2f88be62fa85e643391e64788dda75a91ae75843ef00b9d3a0079cd6747880e03ea3ad0bdc02e74e801e7359d1e20380fa132801a73b9c5e18a83960bd431b46a90450bdc6b2419906a486921e43f90e68e18799004c01e7359c5e0db801a73b802e74e863603e84ca0b686b2419921a41f90c20c6801217640fb00b9d3a0069cee1bd9cae03e8552007905273540fb00b9d3a0069cee1bd9cae0079cd61329c5e0b69c8618d836e03e9c2e1589d62322831e41f921a4199c02717836e12186b103ec01e7359c5e721836e0069cee00b9d3a18d84ca0b680860c6907e48690668f186b1007c02e74e801a73b86620069cee0fb9d663869c5e31584ca0b684de72b82f6721853e14e840e7589c2e03e841e42791fa41b90ca46d85e6002801e0c28bfa11c8c7e14042f71379cae0069cee0fb9d663869c5e00b9d3a13282da18d85de43391e642290a218c9c2e1529d623448c8a0bd463303e8086220841d137c01a73b83ee7598e1a717802e74e84ca0b6852e149853270b9c8675886360218c8a177a2f20ca43ef71784de0fb8c5231285038c29d5d137cbee1379d621408de275744df0069cee00b9d3a19884ca71782da1039c862fb801a73b802e74e86363449cae14b9c2e021832a420921e4318bf6177440f149853e8de9cad0fbc02e74e84ca0069cee71782da10384de18d862a7219cfe149853e14e9cae7589c2e1bd8c7e03e9d5a107909e37d91fa757906e11c83ed137c4de758853e7218c826be44df2fc802e74e84ca0069cee71782da3229c86149853a72b9c2e1bd80fa107909e47e90ca177440f1039d5e14084de758450300b9d3a132801a73b9c5e0b6853214f854a72b9c8670b850218d808642790860ca44df1039d5e00b9d3a132801a73b9c5e137921e41a909a431850272b8632198c6ea7474633717a3b60069cee00b9d3a1499c8618d9c5e0b685da0028309140c2da1bd84728c844df00b9d3a13291da46b9d69103e3d637d9d5a1039d1d0c1c2da0c1440f00b9d3a0069cee71782da103846a72b852e1499c2e721808618d837a24ba3e60c1440f0069cee717802e74e86ea13282da0c29066486907e42584121039cae721852e18d88f670b42f70ca800e107402f717802e72ba3a60bd402f00b9c5e14a854e735836e72142f700b9c5e0b682f647e909e1409cd60db9c8615a856629943ef71782da13742f70bd906e0fb44df183a2d670f43ef71782da8c142f7432801a73b9c5e0b68bea0bd9c3e070a31617942f77178c567598c5a752802e0bd8be613282da01ea26e2549c0203ca2cd00bdc5e0b6802e7218536153856a1599cd672b9d6270b845a078909e47e906e1ac402f0fb802e72b9c5e1ac8d564199c2e48685722269d610fbc02e72ba3a6717402f0069cee717852a1579cd67588c8a8d8907e48690668f086b1006dc5e0b6801a73f802e735839620686ae419921a41f866272183ee1379d3a18c9cae156a35e70b46331379d3a0fb8662721881a))) (q (q (ReplayFast.packedGroup 6 0x250899991ec8a226f4bfb32e8bfa46f647701d888d91cc872295646f24f8b61486c226486646b3c78f71899e26629564672e6a2e9918dc3e26e645f21d8a5a916c96e915d14645b64532719c3e3ec644f2968cca4678bc9460d182493644b07d8e85911c21601664433a3a43f3c78fad90ec29e09987f117bc5ee074643731c889190cc93a274642f22889c590acb0a2f7642707da3318dcc93626f634b09682798cfcb663fd8e422f2a2662976333093a3132e482758c3c89a239401b00686158b1ceb63f362bf3fda2a7390a2258a3cf2a3f24e5b3968fc989fc93626e623301e88915cfc8a6246525b01c807629c523f0258ac948acc6a31b8f022af8919487ce3a34f8f71486c21a016520b25b89ba481d14e44f51f3345a2a51c4c2ee1c451ef2b5a34947ace968c351e70bca27d46dca2246d43033168301475c2ea5cf51c70bba33146cc2ee8dc483f0bb883d10ecc4e10e46670bb86651a8c6a28b151ab0e0a28d21ec3928af45e70bba311178c2ea88c42e70b985e1105c2e617943230b783210cac2de0ca431f0b7831d0b8c2e2105441b0b88419218c86221e4a6328e8a610bfc2da0bf49bf2e989bd297ca3a2974a5728e8a552f2cba22f24faf2ea8fad0a5cbae0a54fb32ea8fb13eacbaa3ea4fbb2ea8fb9272cba627249c72e989c526ecba626e49c32e989c10bec2da0be518346a918140cd1aa40c513b46a91392fed21e2fe519748791f1446d21e44650ef48790ed41ad21e41a514747b914542ad1ee42a509347b9091404d20a40451934829205413d22a413514348a914145fd23e45f50af48f90ad440d102496518f44091e9462d10247151274409125092d19609250374799035461d21a4754bfb46c8bf92cad18e2ca51834648b2945fd1862ca504f4628b292a5d1822a5501345f8a95092d04e092402340480210c9cc820b783253edcbaa3ed62273a4a22518ccbba18c624f288a24d8c0cf2a8c0454b2ee8549330c2ea33041e30b881e142ec2ee42e629f0baa33d8a0cbbe8a0627b0bba29d892c2ee89e623f2eea2496cccbb66cc4e370bba23d222c86622248972198895292ca4638d41d329281d10d8c2ea0d843670ba8365110c2ee1104bdb2ec8bd92f3cbb22f3435f0ba835d0d6c2ea0d643570ba835529eca3e29e4a7328f8a71253c86e253488f219888d224c86622449d72ed89d52f7cbb22f744530bb8451111c2ee111444f0bb844d112c2ee11249db2ed89d9274cbb627449df2ed89dd278cbb62784fdb2ee8fd93f2cbba3f24fd32ee8fd173bc01a73b45ff0bc85fd0aacbbe0aa429f2ef829d0a8cbbe0a84fcf2ee8fcd3f5cbba3f562c31f2a2c1908cf2a8b9641f1eda285459ceaa45963270baa3258b4c2ee8b4634b281a349906cb8a445641701d80cd904cf3e3ce8db218a90c63c1640f08887de0abcbbe0ab52132e78e6a4848f05902c74688acbbe88a4a772c08b9228f81f629d64072ce8279900c8aa2b263ff21d88e529dce7229d63fb8ce88e58fdc24e09d63f333c8f010a9cbbe0a963e32e78e6a8bc8f923e7a38d8f7dd663b763d72ee82221f9a22939dc20619246333ac8631396ce7639690898f4cf9e8ef8f958f2c2222b263c739790898f0cb9209f480f2e48a3e07d880d8efcd5a7584f9f3598e7a3e763bb0e49f5923fc8fe2b263b748d914b46a91498ecd17248d4883228a25e239888245063af0c4a0858eacac224a63a71a58e923b7639f19b8f798e6c9f68cb510f44388458e3cf323cb8c3544cd20a44c6387359a3858e2cb8644563873568c35893cdc6893637f27a98bd8decf2a8dbc7ea8c04ee73b991fe48ed23e2ea923a3eb636b2ec85498d8cf262ea877a3a58fad8d7c6968d6ce923b9635334f8f958d2ccb602f887623b40fb2ef87e603e633b4539129893cbbe053a24d296ca3a2964bd72ec8bd58cdc0be739632f22888e98c8ce9e3c2631f3178c35070cbba0705c930ee9c6d46dc8a646d517346a917171add7271a837a724514f48f914d8c6cf36425631702d80be537503f0bb903d8c3c78e8b5630b3c0916618a63032eea3018c1ccb62bb80be22889fa23a63033708fd18bdcaaa2b18f098bccea23338f018b9cbba3a78fcd88bcbbe88b62e381e896677b624381383ba89062d70c48649243ca22243522749290b347b90b119bc66e48962cf5d08edd8b2c1e607b80598b0cbbe08882660ab629716f885119bd22a480466b19a8ac619b573b5ce8ed58a1ceb66bfcbba6bf626f2ce8b3e1c54e7f28e8e42297480f39f8a751f3cbbe20341c31f381c15d0ccca48055ff3a384dd2bfca3e2bf549b5d095fe0ac949988dca3a21d8a555d1cb8a09f4be33c78be1434d23e43457435d09745372cdca7585caf0969cad888cb9e418621f0798059759ce6247f517b48f917a2a55d633aa8eb230d57475d19d5f2e2906174ec5d61905cd728fa2e5445cbb228c8b062f35113445911172bcb9e09e5c3f492915b47b91596bfcf2a3f35afb39f8b8e3e4589f) (ReplayFast.packedGroup 6 0x2f548c33e8a61e230649709987161c3a4960a94e5b3968f959c5de663b19e599c4cfd23f58eb245a670f2da8bc99c2c14604f805998fca2a35c8e11417e63e4674b23417915a4168bae04b88a24048b2226f6707096827d892e24a1c567032ce8b3e1c666ff0cd8ca99becfde3c7a6f73b79d663ea66f33708fd63f48aa63ac8b3a29c90e631c91699bbc94a01666eb1f088590a1c78e91841f32e481f20a1646336388a224da4623ee4e5b3caa3be3964a9726f915a2a566e789aa3c189cc25e0aa82a6087a2719b8dd623f5427309c8b3e0a166df3c88f79372cfce3728fd19b6ca2236f8e0d944cf72047a5119b5c3069b4ccbe9b3d18a41e66cb1e988599b1cf2648e66c309982a59afcb9e0a166bb0b0947198bce8e98b425f09782160a866b73f895f59acd0e217682959abc7a60a966ab3b7866e3e066a72e7a3f52aecf422ae8fcd270c93627066a31639e1d9a7c5ce216669b35d8f959a5c4221c366932d58fd1911c21e911668f2b68aee565668b9a08bd646bcaa62aa91ad9a1c4c689e84b19a0cb3e2ce87c2937a67f1f08fcd99ecdc238165f72e0a5f5927cba6228a49d99dd1362a564b792d8295915cb7221da45599cc2ce524666f3a4a5fd99ae2da40866673528f7d998ce923a399c5681e6626818fea67d66633f78ff667e665b35d84c57dddf76998a65a82b849a77d666311684861209dfd996c46a11b9e1d7dde65a7e79dba11d9f75996e65a76d848e7df665f11a8472846665b118845e770422b0728229995c78a1dc878e5ad664b57b82b25ca52170ae96ad40ecae699248bf28e88be4589176332917a406920208f88ca3b84a7f01ea345298ca2238348c33a5953d22fca3a29f8a62230823e40e901a45e921622f48c323088d645ea65347f8ee1403d00e2f2664f0848206523664b2b68af657566472dc8a5d990cb662974aeb5768aea6af663f450897996dcc6296d662f3faa62d26ac9aa1d0658b962823d48ed23a2f2663b54e82b25a166375aa82b255766332ef8bba200662f2d9989198ae14a0619f45989cb72624662321d8a598ece3b21075a9b2dd8b7a6a663df3c7a3de3eb59af3a38e9266b45033b785022f2661f3a38e92551661b3a38e9266e6617985948e0b095e5985c2ce984c2b25c8660f0ac972594bc87694b660b2898bd9981cb9a09f660310c8c3597fcada97ece422dd989197dca2e2f664072d7a40597ce22697bdd668d865eb2298a2224a65e7096a551978ccf21b590463c18abe39b892a965891985dc6aa1e0a175977ce7a3e365db3708fd5975cd7289151f33e48f8e2d58f2e47c65d31b28ea6411523b48e9199973ccce3c165cb2e58d7226551f347c89d1971c69a58c65c33908edd904ce9e3f3a4123f565bf00a80d1917cad691765bb040805946cc10246c65b73178f8d96cc14e278624b040a24992de4b627165af2cd8bcd96acf261e08fad969e59a3e365a3371a59f28689d9966cdf63c1659701da345964e55a2e78f2a3e58c6a2ee825a1eaa23e1c69afe34582ee2ac9d62963c86e2d8658b02c8921961cfe263d65831b185ce214657f370a23d22fc8be3b8657b16f87a2214657736f89d195cce8e3b54cef33b8f0595bcac60ab656b45a8fc9393caaa2a9879e393631b099a319959c79e95765630cb83f1957c25a8c6655b3caa3e9955cc6a3458c35919c02a91965533d08715953ccfe3c4654b2e68b61951c7b645a8fcd950e54253a8aea63665432b78ad253b653f33d8f0594ecc6e2246537098813e0a7653304ba479915ca56915897d94bcb72897a45629557435d08ed594ad17e44f65273c8917d948c16e26f42430908279947cc72222651b3d08fd9945c8a627465132c989798efcd668ef650f3a68a49942cf2a34165072d689a189fc8a289f644f2d98ad2280887691365032258c6e26864ff0ab814304e814201645e302785e18d7ccb68d74f9b3cd8f99891ca1a891573b02f8cb65ce64fb3a78f1193dcf2a93cce9e3f264ef2e6a3f590fce9690f64eb33b8c358acc6128ac8621626c0920fc58832af89e158ec7e60a8480f2be880d09dc0d201c827523dc8762dc88f629654db62094da0aca22258e58938b38a5d623cb9e09f588353682ce6248b8a62098872798bd9620d4da0b398922e298862b38af22f38a32620588753682b258e824e0b398922e2989a9069882621988e625c1f609d588753680ba0b398928a298962dd8e426218bd9939c1f629c64e3295a4938ec8f71622e492492588728b8a26621988a21d88a28c38a55937cac60a864db088a281935c08a8a064d31838279933cb5626964cb01d80d1931ceb61f98fd9930c08a03464bf1f6a4bb3d08fcd92dd15a41764b33c78fa992bc92692acabe3c464a701d899d928ceae17c8a49927ca9644d88e9926c94636a89d1925cf4a42e649345689c1923cf1e3a38fa9922c2660ab648701c80d123bcc163a1489b23b85ef2268a55086c21a17b635b1a6a3598bce2f2920e38e3e4647f)) (q (ReplayFast.packedGroup 6 0x8f82de420908e465918a3928cbea33cb7298841cb08781ca01656931d287565a468cb0af82d652267a7128a7a59bece8e9be662f2b9a62d23dcad623d522b3179229a2dcaf6a2d43ff1b783fda11c6d2a11434f0ba834d6ddc7626dd6757312a7552aec7da2ae665f116a65d2bad03a2ba635b2bda359a0ecfeea32678f2d9a8393e0cc723e04be73c78be508ac08e08a677734ba7759a3c94a9e3631b2bda68d393c6ba393563b088963946dc7ca8c643032ee91b50b6c2da0c051d712b91d520fc4ae20f443b0198439199c55619968cb3c98756a3068c717e9165a30ce8e3eb66ef27789da22da6eda2fceb23aa916a4228fd18b3ce428b38a55482c93648268bb188861238a8e85a2dce921a68ee1a2cc866939cb9293968afa2b8ffe3fd93dda2bd3e64009455a2ace6a3e368a72e7a705a28e0164b1689f09687aa9544b7f4908a663dc4a6f2be8b7e29b689b2199f6f2be8b7e9395e7f21d8d4a79f5c6b9d6a725713dc4e71a83920ea9f6da25cf4e2d86893390a491a23c86621b89a59d8ce8e9b166bf46a82b249960a30b082b24aa60172e782c2a13a6be2e78f963e4860ea23885e37e8bd97ebcd7675c5f679348f8d75ce84e3e55c4f75ca0a20dda01546adc4e7eb91aa7d9839a7225e079d89e050ffc5ce33d83fda23d2aa2e79062a0f688b9c9849e9d668871bf8b61a20ca06915687f9df84b5a1ec5ce2176877172885da1ccb9e21b8a42a1bc25a3cd8b61972c86621ba5c9a1acf2a2ee886e2908b9e0938b61a19e8664008ff251668674f78fea4fa6863219886e2e58d722695e837a08ec679e685f21b886a95d604f35d8f8d7ebdc4e7369fae0dda04da16ce6aa15cb9ea14cf92a13cb5e09f4a732e48a71a12c22219e68471708401a10c7a2216683f0ac92f5501d41a501887650f683b2b48bc9924cb769248a5d93aca225cf4f8329a88952f9cfe62f94f77337a4e92c7cf762c78f81a0dc12e04a982d8cfcae68cf679b0408d2e9e668330ac94ed97bcaf697ba359a0bda26a0aca066844daf36e8dae30d5b6b64999323fa99296cbc12e6505b2704c97096c4db6a6c99b121279b2d6cfdb3e607487b0bc82ee1c742df0b78879a09c7325f75bd302480cd6edcc121125b9b2d18b422ee8bbe1c5871e1949b996eae6ce32e5ba70bb844e30880596e2c2b659342c70ad82c653b5b6319487fd6d4cc920d65b1b6d49b1a6c984826c45b536e29b521239b616e2c4861269b896e7d8ea3fc98f96e6c54e1ff5b6b6da84a21269bb5208c8226ea9bd220a9b9d208dba620588226e65ba76f1880a6e95b6b6d884a66da434f306834e01668235b188765ae5b376cd96d52fac78665b42e72fa82e5a07cd0e0b8681b314a3d9a05cc9e0d668130278355a03c796674592304b9921354cd0a354680b3ff8fe665768073f79955a00d9263f899316dedb626e2836e6de63e7024835d6f2c0920d55b93324835d2cbcb422cba6996cfdb3e3f89b8f3f798096cfd8163fa980d6cec13204a961518fd80a3f8981913be3e69f644eb13a9b3a13b863d6cedb3a6e344eb6cf9bca13a9b919ffc76e1d8875659f43530d486759fec7865f25b7f1d596296ddc7921de96956cdc776674463f132851a1449b3618f9b756cec4ca13c84e66ce863e6df67f7327835d9fcd0023fe9ad969dca0a27c8a0669d67ef31f8cbd9f6c086145a7d99facd0a3d88d4d9f9c6d20fc67e31b4884d9f7c76e5ea67db3228321958c6be95867d70408e359f4cf123c28cce43167cf5ef97b627b97b19f2c32232f918a42367c702281559f0e7be58782ce51867bf0b082b252f67bb327a29d2a4cb462cb827d18fcbb62ef8102027816518ec63e2a486399edc10215484499ecc05e88667af02a809e27567ab34884ae42e67a7314a79e8b78d519e8cc7e312a6d29e7c062886679b15884493eccd8e3ec67972c08b8e3998a6d9e4cdb622c89d19e3c13e89864433f7a4419e2c912319807622564572b5a4559e1cc5e31a8f012a0cae22db8bc926ed24a493915a43389ba2a08bc99e0de1e7e784a2846677f13184459dec076319891222466f73a3a6f59ddc5321125c639dd9fca7d9838a71867779dd83720e89c899dddd020dda05d7d4cc6e31c8f8d713dc4e0e783860ed9c45713dc4e0ea837a71d5c4f7d49c4d9dcdfba1269e359dbdfb61269e3178ade2a7f99e5a121a11578ae76e78a8482773676f126848e7eb676b36f8a36384676701c80d99d8e7627f8846e795676311d846a7725e078359e061269f899d7c62207385fd9c9e75e9c99dfe11c9dc19c9c47e9c9675f7979fea11ba0dd9d6e75a11d849a7e4675b783846a77467570de82fd9d4c37a0e19f9d9d3cf2a42667473caa746426674b0c494999d1cf2a3f48de221667430108046758673f834846e793673b0de83867e8673778e8ed279a673379a846e839663798da72f0b3a6b99cadfe2795848684467271289f7d9c8c5329c7cd2e1115f530e49f51178cc9e178671b2df8afa) (ReplayFast.packedGroup 6 0x80a10a47c8d4a5268696534610b57894ca84295a5080c69a1aa977e080978d7d0c28a057a18a7bf9f33352a83571ac28a05789523c5844671aa8367d09dae25a9f3171acd4a71a4e273898f4d8a5c08a03351f33c791f185dd5e221d95a5813c7b68b15c433008c1e3a15bcf08c823a71044ab10284a94b4ceb63f551f32dfa4412a7ca9e2d84e4b1cb955d058cb7a2eb816239095e257095962f88f1e24d80be4909b0241341630848e928c68b7a3b791fe4808162332829604b8e4943ce31a52ea8de52b50eb2eba525392d5c288d959138fc272075873638f8b6a2b98e4a0b394922e790ea09691c23cd8e3a3e58d3e35d8a0a5198bca047919e4508cca25ea64624c8936521948228f8bb62d850eb5248b9e2b98b6a51c8a0a2f2919a4538e628f494963a38f2696a923a51a8746a514edb36381322704e5b3488445392c2ce0758a0a8cf81f65214e3f5228eda43a97262e7a7060758af63a4869a43a9726396972a2e782065aa877a8d8924249181f6332919241090da5c4a6468d6823e1928e3e3928392132961e1b4a295396d2f64bca55a3968e3a989971143ac69a3a481d697f81f65c44edb52296863b697262e7a706907972a3a38b9e2bd81d65aa8f2607d86ba5c4a1762dc87461eba8c249092463329192297a29638e86aa813961e173a94d3b6d6864bd92f252281d63b6879e070972a3a38f1e07d81e607b86ba17a97121c3866a4b4a5fe35286aa593961e10ba98d3b6cb7a5a1948a2bd81d65aa8f2207d81ee1ae971239f8e424b491623328d4a398920259385caa5a972a3a3a5fe96a8ed61aa966e32b961ea54a8451cdc2c21cd4d4727ba70d1cdc73609c8d460ac95ea2e78eda09691c23cd8f963568d7653b811e183860a95e871e546844a04a810276b4edb0848bae075955e1dd824643a95ee3c9a362490924e07d8cca176903a57582962dc8eda04b812a9888932571a9a254650eb2e792a64aa8e5a956a746a4f87be40e95d638e95c6546a64604d91620588295351c1d62de82b2351a9a657b8be24908cca07d903a39f95d5351ce92075955e3c881f657592d297f8d4a1a0a87653b47370b08735321c5967b9481b2068b292a3c42e1c647372eb82720ac953a1cd95ee07087b63ada41e557a5da3f58fce57a82465468d8636f8f1a2de877e5719bce24d8136413905645482962a389c91cdc1d61cd955e096879e07d85ea959903a57587161c395ea2dc8e7e3c691624b48e62352a44253b879610895191cdd2a64aa8bae07582461e18f26a30924233281f640e95d62dc89563b6a64698895ea24d8e3a5668b9e3e795c628888a647c42033c78e8e2de82022bd8bae28e8e4239fa5fe4b49162332881a1aa8d463528d42398917a480922e9108faa3218ed610787961cd90f243a826e4618cbe2288d997ebcb9e7eb69afa6b87861e59915a6bd9fa1df995d8f1e3c63f24aff2bf96dda69c7aaa69a985a6acc6a3a169a73708dbe546815e1e28d2a7c969a3a3a9599396cb9e396a559a67cf2a3e5694f59ba94e593629759b96aa3b78e3a8138f8a5938446102a0cd85de296960966e85d961da66cb922d869971ed8859a64ce42915698f0ce8059a62c102160658b2e48a798f4d25e498a58a8f469871eaa23d962cd863708dbe51a948234a89c1294c872294a589a60d55aa5594e9a5fcb362d68279626d89a100697b0cb8579a5dc40a839697322a8ca9396cf2a396696f1d1a441a5ac7b621469671e09239a55cf22a556847a11989b62680d19dae76a381421b0948219a58c7aa215695f08ca491a56c2ce52169571cba665a54ccfa958694f047858e78d694b390a51191ace42352a469a51c5be21669431eaa4b9a4fcdbe8f4cf2a8f48fc9a4ecd4a0478979a3aca22a3a69373c98a0a48e69333c79239a4bcaa692e4a7f31b8a7da4ac09203549572998cca2de8ada3908a562558ed9899ca0221da2662f24b1f3528b1d255c9563dc651329991422de8d4a94469271efa745a48c1d609c691fa3fa2e92a1c66e2a167ffa3f888d65dc75e1d499755a4e7fe5a496b5a46ce3a39090e654d691738e861da44c7e28a1690f19b8f71a42ccd633a9169997d56e0ac96b982ddfb2997a0b5a40c7d63d0a901a41d6d20ac9585a40c25a89468ff07b8271a3ec25609f68f70ac96c1a3cc86a2908ac987ecc023048d01842c87632da1f920ec2f20ba867520bc82e209883a849482f842882e85b56931d49691a3bcc668d14eeb3ca8dc23f24edb28e8b7241348e32bb8b7a21d8e4217bc5ee2384a873b68a863ba68eb371a515a39cfb6a24dc3e2706527091a5254b4cadaa244e2b188861238a85fd4b3d2ce4b48059a38c7561caa8e1347c7d288b494f2d8894e3478f95625cb9209698950a3cbae24d88a2238912a453917a0a389bda38ce8e2dc8e4213768df2de88768b3655f1f1a55da36ce3a439cb8a43968d70af9491439cafa07d90e5a34c2221f7a229465c2be5194e4b392839208f4e4b3108c82)))) (q (q (q (ReplayFast.packedGroup 6 0x89d984595dceb61ed8fd5826c93a286a575801ca1a90c5afb07d9afa2d7a311756dd5a801837682657435d08a5d459d16642269c73c98ee5a2fe8be3f369c331ba345a6fc25a21e69bb077810a11258ff1a386a654e4f8301e8f811d7c75e63f518f463908d9f7c7529f7428f21d828d3b9ce8e3b969830bc82ea19f59771db9975563c0225635aff17aa981152c54a2a99afda6dc2f20bb870da6cc8a227a88e58b5c2121e2a2d5a69cfce3f28dc21fb69a310884b564cc77e64c46b791086b638f68df2d6827d1cec0a21ce65c3941a6058e9cada970635f2bba8dd67bcaee8d759e32b68e428e959db67699ee67865039408999652c12e65250a339090a163fc76663f699310b871da63cb8a8d269831f1a695a5ec1d697f696b027815194cc87694ca27da55e60a36fa9532898b362ce89d22af8fc9a53d55627a954d89fc9ea89f692f0758e3f2dd8e3da46cb764286877096a6059aacd7a26866672db85032b98501989c4229c04beb1e48be994ce62694c662321da5332b68b72295528f36f8dc2650528716898ed397de36739816a7b9495731b8889083c312656420b3a4a6a9058cb7a1cca665008c162008a875045c12a045411b39e8e5e30d40230af8021045c12e54440230ac8956008958a3ca928a4a48f9d008c2b24a392862558e8ea46957694c957a008a38a55b40232dc8ada28e89f224d8bae228887641591524559142332901225ca622082820e0468116008691b0ac8956254a38a289956e1048a0655e8876949a1f594cc80e2555b432e2a6095cecdc62764fab27ca25d255c2be2554a97869896a795495790682b256189565528b7a55b8aee2818a9695f958a3a38f1e6d0842216ca53255e88763908a56458916e3328e6244d92029108be23ea973a1d1952e361a97a52a65330ac958625590525525b430ac956e28194da0478d4a414a99255e5057281893694c505309690512a5c2b255b8a062bb89565528b8a2eb828a541812a415958a98281c255d815e54b89362289b423a482122a550570ac956e2818aee2de8e8e3c787969188fae55d92422898cca104905655e495790682b22e2956e281a60a55d893604b88a226f9152255a8bb9c6957995fc7d695f4e2f21a8e2d2c7c7322c7505307d9051958cc6e317891967bc87667b47e33ad87e297662b716ba561415ce4288d504f3ad8fc940dd04e41541df8ad8711008c02240d81dd3b7ce921a38edda25cf2a3e768770ac816255f828aa32684f2dea9553e7cb9e3e5a3be3e74e8307d8e81a11c62231aa8b9a0fce423de63c73ac8fd93e7cf2a2e78f9e8f1a3e93a0ce82735675f3caa699991ce3644e82562d86627456916d8f4e3d2672876e67e63d31d4878669642c70b194d92d2cb4a27862ab0d988b232789e185dcc2a308886ea25610b02f8a0632d88f5624cada62449572eb82463c88955460c08a05447371efa5d9058c16208091821cd559302f94b947bcd22114518346082b247b89528da8b069498b8a2f68ace98285ce37e8dfe3e38f9638e8f1a2d78f2a3cd827a84281d63a3860e21587468aaa8c2490924633291929918ed632d959547bcb8a90685ce2f695a253180de37f8cb602f9d79460cb8a0ac91ee8da885e2168aa62b38b061a086d2a298746254a5262f6a60a96a80de2eba2aa85da3d2553959646095918f4ccb602fa3d27558876556617785d95a602f9d558aacbae52e94a652d94ca460ca3a2dc918147bcb8a577a41a9828bda56895ce279893604b88a226f915644c91ee8aa94c596acf2a3e5a5673778fc9460c2463c98936460a8c12cad0122ca65277d488891cdc28a1cd63d33a38f261e18ee58c6c25662362c71838271884c55a89e5f439d78615626d89a03184017cce83e4aa5c6b0d5835a02982f566bc2b253155c3095844d496c90a496889144ec10e1144b1b348844d25fc2ee12c497725d8b1a25f50f343c87861dd99b943cd9fa1e4997139fc7aaa4b8bd516dc5b62134e3f2b68e7d321cb8a9c141630588271080c1f609c416307d9c6a1b48682080828a38f8b8a906a60a43c85ca216913a39086ba05887be05782b257094ba545812e321416339087462e28bda27999ae05887a20ac95e257095965458f1e918416339080de0aca91a556816252e513b1b480de76381aa85250f30a28e3e2e28bd62a9a41a07d9c6a1b4a60a2de90f2a509f3239082b2a6095c256594ba48d913a8c15f330a28e3e9069c6a1b480de0809f3143cc28a38f8b8a90681f671a86d2037a60a1a082027cc86ba9c18e4266b80de0ac95e2a4690f25568792058c2460585f3376381927ab5c6ba1d82020a28e3e2e2a60a2f6885e16f8dfa37f9f4271a8ece8758f6a8845c6b0a2815e8859f327d142030a28e3e183820247ccb8a2f58aa62f6885e37ba84e3f24e4f2aa8aa619d883aa6342033af8f5207d860e71089523c58e3a201828a38f8b8a0758b7a906a60a2f68bd6217885616f85ca1738dfa37f874671a86e63939f42) (ReplayFast.packedGroup 6 0x4478121812c17a05b9bf1766e73a81252db09392de4b6a269640c37a13b475f1d4875d60ddc1a0649d99609d9125998776640517745d9835323c7ca323517797d91762f4983945dd826533501b070aa3e9c78fc9170c5c2ac09905170e0ca65585c28748272546820683299561708e3a0758e726548b762b78a5e45d901a1739766ab0c69202d823d87ae16e7fd837282161d339a9959862cdeaaaf60cb546a0ca65787c2abc60cb546ab061d1858617298360ac966e1e99916888995a1cb8fdeab0504b11d846a77345c3832904aac298361709766546869264187b2abc504b832884a4128f06655a0838208ed23b2a1d1820e1ea3b3a1d5412e0ca2128616412a0827fda0860dc97660f99d3208e9519820c5ce2128616412a0ca5d9a18a0dca0823b2995637da5a6abda079862c84a8329ff23b2995637da5a6abd9fe9861c3a20e29f59832e0ca21285861d1aac2861a16a8628df68576187abea169832e0ca212861617298368618f5eac3618b32b8ec63c19955861dfd611a849e833ab1286260cb21286167f485ca60d846a127a0ca861ab131be8e59ac2eb0aac3e8566566b0b1cb99161e9aafdac1eb02641869a5466b031ecaaff59b82b25466afb3e3a162abdcf5a6566af30ac966dabbe7aa3e34a8f016826a2a36aeb281889b21d8899977cd669776ae736aa51592dc8a227e812e92d4de7379aabdab8c0720f7a2950a8cc52128a79d072c2660a89e2e07b81ca09f81029c0509f1e7909dab7c7a62156adb3529e5dab5caa62f56ad31eea9459a0e6824186acf2e69061ab2c7ba2136ac78ef8de28a36ac385ba126212a1a126ecd8e24d89ba3ec6257099a25591be46e30d62571f4a2552fccea62fc40ab02a835daafc62a3cea4f195bc22288a5d732e79d713f6e56e3f66abb35a8c35aadce6e3178f05a71c2220a850bf1e0a9c516ac5aa42f90869f66ab311287a211357d33a78fd5565c552324a29d564d59202d97d1564d5925656aaf31988959facc529fa441b3438419aaac01e0d880a62b267eb127a7ea8b7a3d9a2be8aeaa9d3da5128ffa510592baa9992a6558ffa649592b3ff8ff664a6aa7658995a400992d13bc4ee0c1643b90e87fdaa8da1227e9a35aa7c03a00a80d5aa6d7225c98fde5ca6a9757b95eaaa4cfde5796a8f3fd8fea57e675b00e802a03367279c9a75a129847a76d50a73128305423d08e429800f0c8800e0b86a8b0889c3eaa1cb5e0ab6a833f98f7da9fcdbe758a569a9ecb062f36a77530aa7660282b27579621a9dc2ce5306a731f0a745a9bc2ca4656a6b0dd839a81568cba3294760b0957da99dd32235a1b5a98c9462786a5f25aa7a540dc2463c8829624d9035a96d7323f8972da95c1021146a5310083f20248365a93c7da099a4ba88f8ac69e682ad825c312825698b04084410a5c24608487760a566ab2e6893a286a6a9221cb9a2215dbb02280d200a8159124ddba1245acf111a98a113562f60d9ace58b6a4b34c844da91ce6a9696a432ef824e9636a371ae8855148c312148678327489da22d81517ecc39e9e75e2f09382a576eddba78b84821219e5d78bddba78b849a9e05dbb12784a21229e1d124dfb21249dba129a781124c492a8d5fb37ec9dd21239fe9432cf2a4326a3f34c8445a8ecb9ea87cf363e565239018f955cfca125cf630f3a58ff248e62d73a486968b55c3f3ad8fd960cce9e8a2a42a2ce8dee3f24fb70708eb61148d323f249cb3ed9c3e272582f3d08fc960ac6dea1e58272bd982a2e2a30e8daa38a2be98269829832281887602e982e2dc8882a6c88a224d912a453a5218c3e30e9c69831a33c2ca536630f60f8af6390a41a9828bda609982e279887698880ba228a30d759cd361125acf0ae94cd692dd662f95a1f6878ff23ff9acd687da4a3f89a4d686da1a3f88ffe687651b00e845165dea1e3ffa5195a4d9765a4522b2c39229990cad299063ef2b5a8cd44ecd3644e51f7197854e1be91f68fb845122fcaf222f65e32c3a5e12c8c9fa2c8646327aa4610a1ce960a166e707ca6e5226cad622665473ada545220c9ea22064ab3a78735620d8823f5579702d97956a3caa292a594704b812a6515a1b6868ff26a3651b6978ff26b747d71f5a519a8dc49677057d302e97d1a8cccda3c44f7f3c78f7da8bccf61006a2b02e97d9a89ce6a4706a233f89585a87da623f89a5da86c69247a6a171b2a579a84c046014886a05489d5a83c6d62146a0b07b8281a7fe17a235a181751cce6a7f596f05a9d451dfc77e65b6a073908f71a80c79691069ff3348c35963ca4296369fb11da0b9a7dc9fe68369f305a9e59a7bcb6e10769eb32b8d3e16e8e05a79c2f218469e324e89d968fc9fe68f69df24e8a1a26869db16885a652669d733e8919967c93a96768eb24ea8e9968c93a96869d30cd83f1446ccbe218911a46f69cf4868679086c1e60864d7f35f84c591cce4291c69cb24e8a129454887286893a9e48bb6229a49a6118d6a221a245611cc36)) (q (ReplayFast.packedGroup 6 0x6b8f967b29c822d7aae209e4f8b96d8f8e3e48f8a35c8f1a2d58f2e8e398be751a79262ba46263361f363e8b9ea1498fa0a3933a2e7854a813983e945885a1839cae09ea6a62d7962e3e5a65637e8df62f1a1f1945c60e8f1dcae9a988014ced8fa152a3c64ce9336a2563c760f828e63eaa7258b829a5268682a28a8964b0934a4d48ae63a4a2d695690d238ea65163ed83e0a3854a0a6949a96198faa1083128f198ea9a0a51659568439a0962d8f1c28e15298fa961983e0a6949aa1098e645da682593878a8b590e2176812a0a598763d0a9861eaa3c636f815e7b268433fd828e961a73b9a096520a3a5170aea129927c35aa058eb28a3583f16f885a1ee828e927a92662a983e0ac8c61927c28e96187bea51535b4d3935a3fd9355908c35aa048356306802689c535f4d793518c5c5bea106287288a515863c7461e3885a16f917584ad4ee53d8ff653c604fad798597b7d4d2084946562aeb6e53b428f152829a2e28bda279892e2b391169c6a5f698290620a396320ac94d10a3d49a7b798de62a964a3a4828d7b7d49a28e9ede3a4a04e537828e519604f3a4949a08180b60ac9f650a3ccb60a35f6758f964632da49d7b7d4f20ac9062594428f0a39dbb0ac94e90a3ca3a0ac94e20a394e5727c9e6a4888f563ed85e6168ff661850cb2dcaae9152c6ba1524c635968fea593454b63e94da3fb9002152829a72794da526a38a037ab62a448f2a8a190ca174865231891a9727e37eada58fb53c86baa33454b15286ba53646b31ac823d610cb3a8134f9f0ac9651203c2ce53c454b15298a2610454b3e7854a1f9aa6d152c29a5268f9e1f88bc245d859220192d236f854a203876605785d2a0d9edd152ceb63f38b3a4458b5e4b48dbe52687e22f09176406880608882ae1749dba9eea316727429b0a6854a1b186ce53698fa7d9a56e2035f678a19f663fba56e5965f6795b96513e7cf9e3f98fee63c58fb0a6854a1b186ce63e94daad98ffa0ad94f563ed4da63ea2860ad94f974dc2b653658fb5368feead64f9f63d8ffa63e480f5948ffa595454b1528bd23e7454b152880e1b494da3fe82ca53d480f53c86d2a33454b1b494da152880e3fbab61203cf9e1b494da15298f661794f21d8880e2e19b9f3e58b5e7d9480f3e7a38a62c880e63786d2536829a35c8956630887686380ba20c9d360f7a129152cf9e0a685493e7e73aadf8f2a6e7934e4d28f9d6e7eb7e0a6a73a908ab766e794d9adfeb7653686daada6b770a6a69dadbd4f23fa94f9ad7d85e3fa98659cec6daad798e663a8ffa9ce6b5f1b6ab5e610a739ad7cffe9cec6d2536429b1b48299961e5869ce98ee3f798e99cecff63fa98f9961d8e696198f14d7d34a3fa935d60feb6e639429b1b6829aadd86be536ab7e3fe84ca9ce87ee1ffab5e60f94f5ad7cb8aad790c99cec92e0938aaa0a784ca2e28fee3fea60a9ce82ca49b94f6a2594f9adfeb665366b7b2e28bd9addc6daadcd4da6289842ada9b9e8dfd34e4d2a8956e7eb6a62898426e2d0024d49356a2558a33ff8ffa639584363a900263c583b6e78ffe3f998ed27dd83a27da37d60ed8ae27b98a10a6c6da0a64eeb0b494f90a6c29a3ba917660e8bc24008fea5369842a9c962d3baceea6e26b6f0ae96516e2c6d2536ab6a1fa8b164009b8a53b6b6bada98f640098edadacfee3fc98e53bac29a1b494da3baab670b294f13bad4da3fb8eeaad8c2ca53e6b5f183a3493bacb86ab58ee9ad6c2b653c429b0a6ab5e1b794daad894f6ad698fa3fc8bd263a6b5bad694d9ad8cffe3f98bd263b94ee1fa9b89ad7eb5e1b494da3f98ffa53c98f61fa82b65946b5f53d98f21b494da3fb98faad6c7ea60fc2b6595429b60f91763ff8ff653686de60e40ff0a680fead5e7820576b535db97523ff9765ad3c53e9fd6b4b02380cd9f2c37a32080869f26b473209009ad0c07694e6b3f3078d81acec8ba0346b3735daa1daccc2ca56f6b2f14ea969287cb06287a5ae94564af2c3a4ad9a4cb0e3a986ce95364c79a4a3ed58ed63a2d7a4c5acae4462b24c63318863318c8d0125dc11e3528975ac9c7be2146b2322889fa2716453363a451a4ec936a4e675f2e7a75d8c2ce9e8c249cb36388a224d89c98f7ce423a3a3dd9a4d162453a27d620e6926206b1f33fab09ac6cd8e3ee652f2bb8e4294b6b1721da9b184cc87684c6b1339aa55926ecb6a27b89b9ac3c7823638f263ee6b0b2c38929ac1cb9aa3789a5948cb9e9485f639c0a70519ac2f20ba86697cec5123e997717cdc2663d087da1c6400f3228d1213f800d7cbdf2e7d883927565f2f0ea9d59402d00a0c85c3727e9c3637b9f2b7ca9f3570ddf3a7cb88d670d5f2b70b88d67ca63c70d6a8168f16b03879a0e613fa08557fcb7639095fd148c5961486afb8b48d224cf844dabdce6aabcc6da94f673b010804e05661d30bc82ee1c860cb3a4a979624cb72624567f024a765597cc1e17f475f1d7a0ca59f874e59760cb1d2875a598511f) (ReplayFast.packedGroup 6 0x26b82862e98bb22e098ca3eea6fa3c698c68a8894d40dc2c69c6964a21da5f659049c722882862e982c62f0828e271965a3fb94da217a5f616f964245d8d8e89f49c70b18b8a2f58aaa8a0812626f89c624d8b830a18ba60b18bc20a3a5f66328fee36394da4d7917528bc2c65388b8228b9b890a1d83a53c82ca60e82c690698b20b18bc20a39036536935e45d983a97d98c22e998f628193462aa91fa61e8f262e2986a982985e0a198d1610ce961e3a46140dd83a0b1965240da71a63750370b18b8a24b94f2906a60a2f68ace97d98b263489e663080ba228905621da3f92e9cba653682ca2e994da62f983a53c8ffa53d4ba761290360b1a68a2f098426138aee2e98dc245d815e61598526108ba637082c69a29036906984e6128aee2f091760579856a0d8d860a389fa7bc82b228b8dde9c694ea7b09ef5615cd860b1828e591946622889fa04c80ba2719ef24558a2e37791325909ef6767896aa6c4ba7610984e61282c69a298be95d9856595964658c94662e988a23a482062bb82c69c6a5f6592964228e8e4245e9162988585795da98661298426138aee0b1a68a614812e0ac94d25359ede3a48b232c88295614c2b2539584f0b1a68a906963e0ac94dd612d83a0b1a68a59482b253c584336fa1294d1c92e0b150374d198be0b185ce526a71a906a5f640d8ed23b28696610a5768229862615984a613a04e61458434d185ce52690361a582c69a2983a37b8bda610a18d40dc2c697da41a2f085be45d85ce526a68a60e965262c98c202f812a281903637b8dbe05780de70b503760e82c69c698de28ea68a5948bae62f98f297d9a9a630a98695da08a61e985e40d98d1863deca534612b0b1a08ba54a609813cb7a17b5ecb0ac98cd7b0d8be60e94f653c94de53894e63d6a5316e2cbda0b158cf594a5c651958bf0b18b8624b8aa696a8bd962be38a58f58ab0ba83f160ecbd20b145ef2b5887627a88a217b535b14ba9892e5cb96975534b2dd93593bacea23338f113a6cea23a68e129558e0d0b1c2c63ba934a0b39839628c206a86583b53e8fe253d534b53b9eb23ba82c653ba58660e949a4d28a76950583b0b1983a536982a961534b0b1983a4d294d94d7c5beab2534b61a985a1a482060b198eeab49176a86921343880b646bc31aa48823d3baceea46b94da0b1934e4d2ab6a0a392113bad1ae53682c63fc8ee946bd1ae18982c60a3885e215935e63b94ee08185ce16faa46526917663980b61a4aa1a2bd90e20c6823e075a3c54d7c28e21782c6a9182ce62a51af46b935e4d8c2ce53451af4d791ae4cd828e1ec88554d7d1ae616986a59351af0b0a83127dc79e21542c746b82c6536aa7227d93530b093370b3946546bc9f60b19b8aac482c70b189f64d793365364de70b394f527dc2c68df98e90c2c7c221542c73d482c684a830a62894da164c2b29a0964d0c2cf520b182ce84a42c70b18ffe0c285920b394da3a7828e51991ae49b926a86245930b082c50c2c2c63ff93510b1c28e4d88f0633d949a0a393628c88b0e3c18e9e0c294ee0b191764d3934aaaf8dbe3388de637a8cce37698ce27d8592536a546616a8161a483128188f5a81949f753b98ae52680c26369ec29e2899e62f89f684c5ec37388f5a73751af46b8f117acc2b259353634d898fb36c98a793c986f2d7983f2ce827d58bdd0a728850a70753634d3934a39b916a93c8da6431535b2b58a5d4d5e18671f535353693470a3885d0b1c28e0b18ffe4d142c74d482c6593535337087ea03893563f442c70a382c6628934753685beac942c792a82c54d0ea6e536429b8119eda13ea0ad0a3c28e2f4829a0a386d6536934253d8ffe53b53430a386d6a33488321d88814cecbbaa059c6a2d3a4f14cdc2d253d52c30e79f5d3e2c56aa05429b0a3ab120a64e67194a815152c07a223429b0a68bd20a3429b15294da0a68e663fc94f9399d4ee0a6c54a0a694da60e828e5268e664d2934e39a8a768f898da2c38f8e62b8d7203098be9498876037a9da2819cd237e9d49399c54a0b494d92e3e7963998b8e7d4a2f1176c606abb454b1b5828f0a3854a1768c63a0c964d176d33a9a0828e318454b17682c21529651176c5da152c28e1528c63888a585176c54a0a382c2318454b4ce828e152935aa9ca8a1152d2c24ce9362a9c854a0a3a92658ba5923e293520a6949a32d9336612934261ba2d643885da0a581362e7a93e62953374b0933a4d8a746212aa72152828ea49962e0a6a49e3e28cae526a6daa25804201393364d181660c481367b0839e7ac52c34ce9362a9c92c2a2553634d48ff64ce935f0b0a68259553572d7a4dd4d4d33a9ce9352a25533b0a3ab713e2c28eadc828e4ce8f8a4d393623fa93553e2d8fa0a3933a2e7935e152a04e60f829a526a1f263b917686383123e29eca94591c27c7d0622005ecb8239bcaa049d3e05e9f1d3e2cf8a37c8dfe3e3a5162164f8b6d49176639a61a63b8b9e3e2a516216a08a37d818a))) (q (q (ReplayFast.packedGroup 6 0x4b7496f2de8a3a21d8ad643a913e458896e3d68a55296c2be2964ba33c98f225174a6f0b582ca2f492a9296c2ca4984a53056a28122fd136a6c466302d9d310b4ce9e03840db61380da2f49425036c66250b984e0b4929e03693c221986a629692ea294939aa1a942a8f5937e3a49f6e22f4a53198942e6138f42231cbb22e2825a96346634a780da4f088c6294942a198984d296d29e03682b64f04a5361382d24a780da4f08a6e5078ba2488922e39891922f98a524df94263a98b0a2964ba303693c26138ba21ca8c864e64ba329b941e2dd82d21078e42614942529bc8667db984d296d83a2314a531a98e8e8e942d34a780da4f08a520b49421294c0da4f08b8a294942e3fba28a5094a534a780da4f08bd25098ffa50aa86a231c2b64ba48bf507a3a63909202299a9190aecbbe099a58d036c2ba50a8b9e03682ba50a8f36a9098490b1cbb2a1c42bb61494260b194223fd80da22f86820ae941e3908272075a62e97f942e3a2a9410aec2c650880daa2c929e2aa82ba47e92e922fc0da625a92261494265078e420b194229909162398a33e3d48c2a3028e860368ff63088052011a96250b86b6923874621385be172936a056844a06285067b542c73d480da61494262198c2a3028b8a39fa34a50b81d69128e8e3f78a6e507a5fe1ad86821d18855036c8c650a985250982c64df8e924a7869a22f80da4baa426507a97a09c40db4a780da0ae942122fc8c650a98525098ff63f7942250b80da9a292e9036c8c650a985250988667db941e3908c2a3028e862e282c64df82122eb8e9201585fe00d8c1a011929e445869a4fc88be07586121b4931634080da32d80c275d48c723194222e1906261248c761494260b1937e3a4939a2e88ae680592eaa9c942e3c9877a3fa8fae49092464938cca464904243398565078a3a2d9a78e279a6a60758a5e296929e1a682068d6901232b88c629493f1615e01690992e90b1d29e0b1942261a82ba4ba42c71ae88664a79f6e507985650a885661494262bd87461ed942e3f782c61ad585761a9849614cbd2613d4220b3929d612e0164ba583b2ef8222a3c4b432d38b422b256572b8a399353cd0a3148d4e8b7a7b1591cd229ed4da304b994d367d95e1d399f92fbcd9e2fb8da1590d64265d9ad5590e7f26998ff6696563f7bc9eba0e89c2d544de463b49e9d542cd6e8e854f714ea29d527cb862f3535f2b586b28fb534712d8dda46a534373292730619c21455dd5e230512b228887624da9b28ce89bd40dca3a3b0c8a299da9b1379cde652780ba5d54de702d80be54248c31e987ba23099161ee87a644a48c33b087b21ee87c21d1a2223798ba60b39526548927649c951e2308f262db8ae648e89fe2838a0a544950a543a25a93b813e051a2c9379c7b21ee87c21d1990665799565468de66564ec33b090361eea85a44cc2ce54850371e987ba40d912b0b3950140dd0363f8982a1ec87ba1d1912a90f82ce490949e2999132a7b8e3a60a86d63c19b5287a51331cb94ce17289c944ac2ce53f50371ee87c20b395252e3cb8e219a7953b0c7ba17089c9379caf61a68fde8f7a4266544b8f2c08b8d2e9cba63fa8ff665a4ba76598fe26584b833f7a3dd2c8e1260e1a085272c6d6217471b049a281176c2663cd87a60a988561c5871a176a6c9271d24a456a27d090c94e1988241239c68a1a394f1198cb8641842432538242a9b94da24b8ace2e18bda198828e27194f251994d27b78e922398a16a2994e6535812e2c849c72f689e624b8ace9c6828e22e828602e82b2633965259296323a48a3a081a60a97d9f669ff964252688761b4a179090c94e09089c63ca80fa9079341271eb62536986a53e82b25964243253824227148f7053a5a1090c2422e082420ad94da1ebaa35090cbaa2e1a8d20a386625198af2594a36a2be964a28ea55e58d8f26982a5f62f6964659080ba27989362dc8876a6c88f644a81d6090917d23dcb7224da10a931949a23da45e361a9e9271c94e27189ca19894f1272c9ca536986a5198b8397d88e5272cbc245d876a3a38b860a1a38a537a60a97d94e6538813227249c70b2894e27194da1ae885e906828e1988f9e02e85ce0a1949a03786aa7444a2f3a98cf61b38f11271d86aa33494f53d894e0ac9655253cde675798e923acb02735420b2b68e42082428f906828d239cbc20a194e22f4802253c428f0a394dd0b1c2328f7428f2e282b2418963d0a1c2c60a382862e1a41a53790620ac98ad0a1c28e2e982c60a1a41a62e42870a1828e0b18fde90698b50a3c28e0b18b8a2f688e698290620ac9645239c2c628994e50a3c2862e982c62f0828e2e288ea2398a2e53e8fde3fb8e8e53d94da6e2885e21585be37e874645d8f963c6a46123ac2c62e29885239c2b202e88a20a18aee27191564569132492a30623a88e65268ed23b18ec240d82c69c682862bb8ba60a3894e21d98e23fba87a536494f0b1a5f62e28bd62aaa22a1d1a2820938a9a) (ReplayFast.packedGroup 6 0x1e48a6e8d247932db8ff62b98bca4668e6217a81c289ba96e4c045b72db8ff62b989fe2f291a246488668afa2264bb8e3a4e642c74bd82c627989ee97292e50b1d37e4bd8ae63faa872a8e8d566f18b2e6f68d3e37e92e64b19b9624d8b6a351848e41741670ab92d605982c64bf4167a26813605992de0ab92d603692ee3908b762b68ffa00d805601480462318f1a3d093023a385b68e9a6f68f79202363876229992ca4b38f7a1cc9afe4b145b71a99261059cbb20ab92d604da89a2e2a8724bba34a39f92fe2b681d64c086b63a38fde1d1a5fa1a0885504dc5b62f4929a4af85b60ab93a204d94524bd86ae0af93d904dd2da4af92ea4f682ae4e88fa24a692f616d80da308805230680461e487a21e793720598dd64e0836604d9ece0c4982a4c7479316d92be4ba93da4b682ae4e88fa24a692f60368c220148c1a011815604b87924dc8dd61e59f211e4c036011a57aa8586de4e092aa033931e1e480b670952db4af92ea4f682ae4e8929a16d80da01480463618d8e4dc87a24b685be05585814bad2be4ba929b4af93864aa82ca4a653872f485b54a6c5b62f492be4f692be0ab929a4e8537f4c08bbaa1c537b3a7982d4c5cd4a0479ea94a5d29650252fb2c389254b8c0baac552974a5929b01480464a652db306804695eaa161b783614afd29601480460b082ce0b592624a4929b1e9a6c2ab481594a5c2ae0b39281493d24e3fc8ffe517524f4f98fe24fa523b3a7a4bd433cf422ee886e290825a95245b70ab93aa16d924e1e8923a09692ae0148046433815688a8aaa24b524f16d82ae4ea825a4ab8052011815a433e6ae4be45b74ab82ca4f742af16d82ae433923b51082ce4ab50cf16d82ae4ab85b60ab9d5e4be4ba339094311c6ce8e1c648c31de92391c6cae63c98feaa5945b71c682ae1b988c22e88c0a16d8c1a011924e21786d234086ba0d890cd493cb8a2f68c2201485ca37e844e48882b249b50cf00d8046034a6bd2e8e0a223049bb3909401230c8c21c682ae1b980da308805201189ba0558ba24bfa50aa49a75e4b984524b292c604781321029d952e8d2620b392f697d92e63d49262219803630a8c0a01185b6a2692e203492ee3a1887602e8e427544a6f07581f68cf92ed26ec8c21c689ba29b92622e882ce4bd4ba32e7926216da89a97d885e2f692e24bb92e61b480ba4af8cb67274a6f230930249882ae00d8c2a30280464bf8fde0b392f616da89a4b880d24bb8e8650849bb4c092621c686e603680363088052306804617285ce16f80ce11392c64af92ca37580b61028d8e72e48c31c682ae1b980da29080520118bbe093986a757a22223085be056a28278b8aaa45587c2a2ca1762e689b9230e6ea61a824e2ef86e6290a1762e48b9a26e88c221649bb2e8929626e94523fd8a6d26ece8e3f7ab0e1e092464939192433929a4e089ba4de529b40e929a35192aa8a994314a6d29a4f0a2254a5cba24e1944a505945e1de8fea26e4a6f4e294524ae941a50f8e921a689ee390a665296e0d682c84827e2471b1c68a6e50285b64c54a5329490a116dc86600d886a0118b0616d92d9294c66e8e9471b29b937e4a5871a2948a59508c0ba507ce427634a53014804624b8aa62aa80e229449bf0af92611c6e5f60ab80da0b288a22f0929a4ab92ba27e89363fba83a008924a498915a24b89be2aa87194bec2b24be479b1e6aa814a5ca6e0b29295502c2d629b537f29b82d64df53f3839a126119a1e14f0ce3a2199412390940a4e6c1f6962537f29b93170b292a94bac2be4bd52db28c80ce247529f1f9aa89499c2ce4f64a6f00d804629b8b8a49992da09f52670ac929129bd37e4f645b7219886a2c18a32a7543ff1f980fa088aa850abca6e0ab937e03682ae27f929e1b9886600d8c220148c1a0119316034939a4a583fe49980be92a8452056835e49d81321659c2e7059c1270684fe37f9c350ffc0360119316034929e30685b64ba83660ff45b71b7929e1ef85b54e6c2ce0ab52eb1eda5812d0cb0e4e642af4a78e9e2f48a6e21a93da7cca67e0ab8b0e4ba8b414e6c6de95352eb2c3886600d886a4118cf21b7ab4a24942af2f4929e3a78a6e4f680da7cc87c25f4a67e2d782ae4e092aa00d805201180d24fe80ba92a815a4dc81321dc9c250abc05201186ca088867a0ab856e056529f4ba929ea1692b14a7c2ce4a752eb4a792ea4e682ce4a6539b2f4929e8288c2a1b98c223d48f4e2e6aa420b392614bad29e29b92ea4dfc2ce4a452eb1b58952036929e27f8bd24ba8036011a85a4dfa53e3c180ce33c8a360b392b249992963f880be75a537f4a7a85a2f492ea38e8e724c582ce2da92b24a892963f8936b2b4a2654c5c6d6219803621a80462c38cf2249a87a033529f2f48c2a1b98a6e4f686d64ba80564c5986a17f938221580da3088052306804645587ba04c8d8e375815a0d9929d4c5cbd27cc52eb4ae82ce514529f7ba9efa18b9ecd488e88a9c950eb0b093d93ebc2c2)) (q (ReplayFast.packedGroup 6 0x1289e59779de9a804849a8725db70de9c79767e3ba7155d770dea059674dd327fd83aa87559cfa9d99ce6745d67562aa2255f5d536879a41659d7ca3f897bd655d9564008ff265959576578fee6555c9f4cc8ff24c659d35f097be3fa97c9673d0023fb98114e5d9d26728fea673471f2cf871d296ca5a4e584821219e654e5e76e8484a5b7fc9fb61239dd9116ca5a4e5846a11653977279fe1402cc423b190094e4d39e4e48a024e55cd72a88aa632a5cbb83884f27b444633cd871d044cb362cf8111117c45e839848e785445f118845e79a5c9f296845e7ea445b835845a8445c8b21a886e27480d917bd5d656c95c617b959970dea4a3e550f343c96865aa877a5ca5c2f2749c279e68dc64df89d5705ccd630d5c137939e221209dc55d0cb725d05bdb6f6a772120848e7775bdb79a9ff6121a12536bcdc60368dad6d2db4aa6b966e1e097296ebce6a9735b970e29de56e2cb569e4a38d6e0c4e280c5b4ba6b96a911fc14289c4467119847d6ccc442a62810a0a75aff28297f123bcbfe23b42af0aba3696a6c0ba5835777022a75a056413f04f9b315d2d7765d2974e1de97715ddd7761e087725e357775dd878e5ea5a7b1b480dd292cb563f089e117ec5fa29258b304ca451617cf42a2f4abb4118cf22ae53ab1d8a30d1e2cb763c78fe61a98e8e390a39e8e9477fa32877e0b382b25b2477f0b2a8c91d7c75e4ea877e1dc878a5a5477f1df9681528d77a5289a79239d8b2239985d69ec69e1a1953d699cb0e3a7a3f1692cb9e3e6597704699538e3a3e93a6e53e1738e9a3c453f71f693f5273c56202289ce6534c4f3138066218594f04081595ded77a52a94a2530577b653977a1a697c1653c68a5289785652da7a04b96e963dcc4a0eaa21963cc6da3c4503b2c08ac92bacaea40e8ad22b795e5373cf3a3cf8dce9b858eba049f19638dd2e74c8f5a74946f786886f685458df0ba82ee15e58d33ce8f3e422a6e11bdc6f683958cf12c98c77dd8285402c08632084e240258c3178a08513ec4fa142a07d62fc55aa62431f139831d62ec90a91d58b31a988e6534437f139837d290c2ee2918a4262c58b76d7839e6eb58b3348a31d62bcc568f6589b1948566a04456b327856a0d9437f0df862e0c7cc8a0c7588701da9c1618cc4a0de8c8232f585722e80dd590c6526f2542f590942e65d9a51614cdfe3c44b332d48b3209f584f6139b6611e9b49613c49e11a9b812a7ca9a2a744972e689a1122cc8a9f6918e366447f82d847e77d847a787447f129847e82b4467119848612584627e444671199dd21169e0d119c4661229db5612eb3268c583b28fa999590cebe590582701180520545643590942e3fa8fde69557432b5a23550fda8a3ff9a7d3f1cabe3f189d150ad42a7a1a1f6259a1fd50bd6423fc8fee3f99ad150ad42a88289627aa542b257896a7a554276a88ffa68954231fb904e1fe541b1c0a8854afc3ca4af540b7989fee128a1d94fdc26695453eb04a9949403cb6e2b9900e4e152774dc92754f0ce4298853736d080d949dd3720b3927526ac9aa8f653ab1d798254b6cfde4b652cf2dd92cd417cb7a41745ef2dc85ed406ceb6406539b1219fb14dacb6a4da404f014804d399c56a399538b251aae54e1cfde9234beb21b8be94dfc10e7595303a1780d94bfc59a16394d94bbc5528a78c129ed52eb34ba6454b9cada5d052db2dea4694b5c02662652cf2b6a2cd4b2ca4285d404f013a4652faea12036467b2e1a6990d2c76e2fa42fb0d2867901acc4a01aa6d20be52c72e68b928d152bf024ab4d4a6c7f2455880115bc56e9ee529747291ce8bfa2daa0780068f652637f59fca3b19fd10ecdfca0e49f550ebd2624a5a2420ec83ae72252974989c7a81083b6817526349892960e0838674052974989cc60e4a101498c37e0e3838a736517b0bb802a014810289c4263a62844209882a543fca0a2819599433cc529ec505f27ca9393cac5629f54dd35c497263909721306d6d25b18e425b34ba316ba9a12cbc7ea374814e6204b1f3ca8fd12aecabeac24a7b29e8ff63fa945d29ed44a3f7945104dcba251240db036813682849bb008940d04dcc8604d42bb35daa390abcaa68a3413703682ae0ac9281036c0da0ab89ba04d9d5e4e8413726e80da2ef81362cb92aaa1c944a0ae986a47e93822aa8e921a6a8b250c8272075a5fe3f78aba51442bb2cb89ba0368bbea1c944a04d92aa2bd8ebe4f6aaa61a98c1a4e08e92081905e0ae9432390a3a647f92024348e622998be651487da97990ce175940e1908b1e1d6934ea4093710aecbbea1c944a2198b9229e82ba38e8f423b79a4a514505f4aa93823a493da1a98ebeaa9944a075a5fe07d94313dec0b6351c5967394c1b1f380d92cbc0da099974529bcdfa2f749bb4a580d9231ce9208191791e5e9228cf479326e93f50b1c2c643f45b792f82c72b1989d059ca92a1c40db04d81660ab92d6036805600d804601492f649882c64bf85b64b389fe) (ReplayFast.packedGroup 6 0x52246c719886c62e2a41a9828b228f185be849885e1b480de06a9d312c8e41a24b8afa9ffa1b62b38b8a2f6a60a813a5428408f262c885be849885e21686821b487460378ee674caa660ed960d2c8e1b693b815e7c6818684985ce08e8dfe037a1a2875aa661e096691b1c6621b185be1cde1260679e691b1e5026d2a1a2200972259ba1a21cd961e1b1a8791cdc596849884a85b86aa52246631cd8bd21cd8b2219852f302e97d52c8e4aa3a7982a98da7be69ea63a1dda1a2372904633c8b0e212a1d64ce8b21372e7be0379d320ac8b4302f9599198c7364bc948a5bc8e9e92a866233d86de2d085ce93ea76a5b78b02255a2a65c44663587a55a19847373729e66a55892e2a987368f1c15e7c682b234aa549799e9562e2a41a24ba71a9ff8aa62f6a1b61cda4ee0579f1a061a12637b8fd608ec5ce21280de85b823a74c4dcb9408dc969ee5761f88dbe057a3c67c64dcb52297224bc9686372869a5b7a16e1b4961e0309a7a74c52f395d87e236f966e5c0815e9554dcb5a1869a85b86d258792f24bd80b674ca55a16f87be8498dca1678ce65938d6e799655b587968659b9bca8eb42930a4a1a2061812a170a125955c1327c665530aca54d813d6f68139715840e1025a9654f55c8022560654b5438022547654711b9e69950d6fe5c788765ba65331b28855630c4ce13584da630652f348913a4cf8451945e8fa1146503940802298565030ac95b193bd47e521887651e64df5b988765c64a873908a85931c2b255c649f2de8f7d923e8225af647b78e9fc211ba0c191dde3a91bdfc2128a1610e0c3827dc4ebb301ab3d0beceba0be646b1e3a43d919dfee798846e838645f352a455368c12a368642302e80b65eb641f49190da47a63fb1e0878e65c49c71e089c58fccd8e27c8132a3963ef04ca2418f7c5c60fd58c387998c27c663c704a812e4a3518f0c8918e3655efb10299720c4979d250c02a2505c171da8756598510f3a48a513b7c68e4438edd250c942940585f3d0a4be0b18eae07087da099985e7cd8eaa36985e27be89ce70563bb02e80be53263b302e80be529529711c9295294cb7629463a3059a8958e7dc8a9bb4d5330f8d51528c806528500f3fd900d428cb764284b832b68b81874c86a87447233d0872163dc05e63d4c4f25a8c4d17ecf4617e539b3129399013c03a013538b288938985dcdb23698dbe0368c35072e9b60724a533fe8a51082cb7608245ab13885a9231caf62314d9f85d8d9d428cffa428639b0baa4218dfcc4a9f240ff2d680fd7cbc0b27cb637327aa52d8d6c68e1a9946d122c9b2145848970ec17270e633b3aaa9a58c8c7ea37241eb1fa8dc29bc81ea7e2631f651967204c97057bacd8e7ba630f3fc9a01251cdaa10c8945890c9368c361d33028c2a890508b3ad82221f9a9824226167ab18dfa4c05c1787483f633a9c1512edd6295941fb35b84b907ac1fa07a8141373c86a21b9ac9372cdce3725eef859a0c21429eed8c3c9ea91e5f533fc8ffe5cd57835e09f516b1d0c6abc5a1f6b19a1e3f99ac18c1c55637562f30379d317dbcd8e7db62df37ba1c589dcdbe93c4fb389da46d271cd8e2718fb13c3cea61b08f0d6b1da1e6b162cf48882858b2c9d603657831a2869e5e062bf67e995e10298ed0fbcea61b083ed44acad627a91298a9c87686d435310c842e30d805a3ae83518a8cfe65c96267476a7d13c2cea62c28f09896c76a1d89905894c7621d59971890cdae21ba5b203662372819aa1882c5a61669765791c5c679161ff66e98120c4995d87ce1ba7f8837a81c61eb2aa8ac63c0618f33c8b0e93a617b1b3a53d85dc76a1d5991584ae12a3f98ff266d612b6718ffe66e612357e8ffe57b61035a688765a742f716b84b102acaca0bd80a982dc2661f4a25109ac226486826aa6460b38ec8a5d82bc33e0fc60a322889ea453a371822cdbe243605f5c88ffe5cb604f21d96e1805cbfe33aaa517f4d9b21d299f17bec5c67be5fcb022994d7edceb61f9a8497ecc7ea2cb825e036847d7e4c45e849512f7b6912e82b5f8b3f58fd22b1aa851c8c7da09987217dbc1321485f6731e82ff6ea82fd7d4df5254e5b1fa53955100cc04200c80d26c75f531a194bd7ccd16a93c5f232d5a4f17becd6e33a8e114e1cd8e27ca8924e15ef72ceaad57bcdabe3fb9ac57bac132ac84eaf1f6a6c1192c3161924d3b0db9fe1251c94634e46733ab8671791ccf6a94457f281800915dc4222efa48a15f85762aa8ac636e9e46aaa5ed72d58b5a1c55ecf2cd8b563e45ec333e85ce98f5a972868b967d49b89634d8d2a2f5a47a8fa4f103ec7e663480f95bbda965bb8fea691508b33aa90a4229c3d7aecd5eaae4c9b34b8c9a3755acb27880d96a5cff25bb5a4fa939f355bbda4e4009ac956bd6ee6a582ce56b5e6716fa6795bbde6675796ed799c2b256b4e9b33d8e99791d50a2e85e0f1d1a56d77dd05e8ed81612aeca2a2ae5de7159a29d773dde677d9fe61299dcd77dc49e))))) (q (ReplayFast.packedGroup 6 0x37f8dee87981c626b8a35071cd0a8758c7e30f9d320179bba6f09ff667484a2433a7a6353a7a2419907641e8b6a2568a822b888ca461918a46691a23648d9a32e8e623a38f1e1c6aa02404917e07180ee092431703c80ea1faa0e50aec966258a1e2ad0a1b5089c96625aa1c6242a1b507acef2aaa405f07a8c8601740af319a2320a0407f189836a01f82260ce88b682180ae0f9a1d67fd8326420906a9d542935639479020d97a64983125ef405f0a481ea1f3829207a9bbe017aad20ae808215e42bbab487d20ae8316330a24e868a57e6efaa26020a2a61d89996616999e66d8f1e77d408316c80810c5cb221b8997a55f97be1a4a16d0bfc8ba28d42bb16eaad26ef82ba689808213842bb84987d2868a57e6ef80824a187621689859020c7d2a6da1d2096a0b69a5a6263d185f6a82814215d405f0a481ea01787a6ab7a6ca17284d2925405f0a481ea020997a649805e95297be7c6831204c8cc28219a36a05890d017d926689805e48e9a5a689997a55f8206138997a1e3a1a23a58cf68758ebe0da93ce4f582ba1719a568498b7a90f98c249092468398a6643686fa107a49e8548e3a3108d423868f062fe8682192405f6499a5265e93da4f4957e1a6a16e017a1264bf985e0bf9a59017c36a0f883c60f7a1d68219d327fd8c4a0c5805e02ea6d50bfd97a1e3a1a20ae85c6695a1262dea4422e098c24909a428398a6607d86faa45841d020c29207a808248e82fe882a12617482ba8829bbe6f18cc25e08b0e71aa08687fa25a2119106398a10242383122f9980d0bfd23a1b6a16e94f8e3aa89881e423868a57b95b257a8e962de84dd0b7cc4a0bf408307a8b220208f7e85b408315a808284985a21669175020c6820da9bba6f085860f783e20f19d327fda1d682180820178c4a32090a6419907a8ca918a0c982de32e8cbe1d688de23588da23288463b791064428e3a231914247095b257a897653b456b1718569423c2ca54e42930a481e93dfd8fe579868a66c4dcb4de8db236990c6a31950a13147eb9ea9f190a4c7360a4874b16f877d198ccca5d042931df85ceabf86620a4879e94ca5010a4eafe19882927c682b28eb4663198879ea8d46635879686956831274ca08605e98e915cda26690887668444d3180827108ec7ea3709f8907ac23a093974608e84d2a3484d213281ea08e86628498f7e1d2a1a2423814e15c855a159a1e68398dca821508f7c68662061a1253dfc662849aad20939a5a68999ca65e877a8d8818686892424929f1a299915a05385726239a3606d81aa695a2428719d322de8f7e6848d3e2458e05372cd1232285a616881b606a908e8719d324628a3622e890a245a1b68758c469fb466316f85b21988542868874a15e466316c85ba16f84ca7c6857a1d28b2286885368218662330e5560379d32292c0b64bc466322e8cf2875a37e7fd457b68984e3536811e79a44d31cd823a07a857a1348d9e13882ca56c955e57b8f26292866295585c64d6a565292c1267998a4a57144d313884d261a9a5a68999ca1e08f2655f8cc21989a123728a06171a1c6536935a37e9221330c12668d9e66292e3f22a2a451198ca22957457b08e81ea93684d1138c4d261aa101134db4a134a1262169156630a0e6138a27a3ca8e068798cc295444e37c684e28a044d36d285ca173a4aaa62a812839a0868af84d27bea74a61644d364585c2641877a86841eb08e81ea61a87e21f983fe58ea1a236f8f2a83984d215ea1c637b8dde84993f216684b645d457b15e874e67789f2679457b64e89f24a344d36499a2668d84d227ca2de84941eb08e866203882d237087ea8db8b2e2a98ac62afa1a27e280da469813a07a8b227f485ba63f98de85ba322a428e063838d6e31b8a36a9289260f4857907ae37a8db8dc20b4957e4f4997a6949a561a6a16e1b881ea16ea90a6908e0634f8209198c23a9a08662292856b849859a84044e308784f2138a1e615aa085292e6821988a4a84082ca557a3ae171a98a959e97653b63af54ea8128eb94bd957de66871655703794be2d09d31292e6827c6a28278ba1022b08ac69558dbe2928fc9955c2ca04c95c5198d926198a12663081aa061a0e674c9f1aa958f2a0228c128798366954c4e68214663672a4aa95285c6a628661952d97a649a8128eb97bd92adf1a923c16e79a63fb08680598f1cd32a95625310981111d2e25267e874a66e62a70b295ed6d2c7f28688d9e6d2a3fa649610364982ca5465e670689e696d2d9fa66e877265746c70dda08508ec23a1b1558f563959d6a6d56e02f94a95b7d6de51e80be5185a7b51f8a0651e592304a8de55b7c0b66a6566b59a812a648566b5b081325994dcb037a42274c4b2352886e285b4663198a0e51b1c77e2e2a41a9c6a28a9ffa1b61b1a55292346c79c6a7fe86d82be0b2a4ed198d92610294d908ec6621b18b2208e8bd26d2a1a2200a5d260a8dc908ec23a2c8c5be272423b2f49b4a86888021b2a5d2217823a) (ReplayFast.packedGroup 5 0x17c7360179e6a37b8579017c0f21cd9ff6017a48e7c6a7aa9cc41e340f807f042a605017dff60178952107a1d631284e2839807e821837a79a82ba99aa79d01fc0f20c89d328798d120c9873601789520f2949a0e9a16e79a83160ae901e8bf81e20b89f1a132850601fa8110c8c05e25498f60c89075138dff6107a1d6312832603ca1e61cda7aa7c684e2821837a9f6908241aa79e79a44e37fda1d61cd805e254852640f9e6a039806204890228b6a3910c8d0260c8441f03c8df61cd432703c8d7a01740f303ca1e27fd82a31289e6903ce1e203ca1d60a8a1e50c8de6a0aec06221f42a3017895235491ce8b69ff68e59e6903ce1e2879873601789527fd9e6a01882a283980f2048901e8bf81e2a079f1a8c9ab010a8c05e1cd841e74c9e6a0f982a27c68176871891603742a30f9808a14b994ea7280d637fa4a5092c3e632485268f941c70f69595000cc4a320986246e91be8ca906a0c88002886407f194a1a1019c65a2b2405f019a1b6092a77a875807e0a898862e4807631b886622e9e6a6ef9bc67fd805e1159bda11b8de2839a1e6348a7aa3609f1a071a086145a37d071c2ee0248526475a26a3cd81dd017c06686d824a9dea1d679a807e242a1c60a898862e48076219805e0718c4a79a80620c582ba408a2da886837a82182ea02498210aeca0a048424b79a9d320a8856a79a824a74c42a3019a1b601f88ba0ae890a01da77a875a1e28719e6a7fd82268218e1205d9f1a0f2a295089c37a618a6ce0a840670ae9e6a01f88ba7fd8c5a089a1e2019a126069a1c6245a1d64e6839e41e918a138406779a807e0ae82268789ff6019846e839a7aa7c681760c9406779a807e0ae822687883167fd8c5a22e80662588325019c0664478861089dff601988ba0898c4e128912244991d240a812203c80ea8399f1a15d857b068a1c515dc916273a1d6354a1e515ac19684944e39fb8dde879441f0649e690aec2ba79a432737ea1c50aec19274c407f79a807e067a125071c1a6849407f071807ead0a1b60719e6a01f8dfa87182ba37da1d60c580662338c4605d88627c691269ea902a8399ff611b812101fc1c679a805e2f0a1e2068a1c637b8a368798d0a7fd84a20c9a1b601da436037a4c293285c617383de01f94da85ba53e239433b2cda8dd0c9de6aa97836a03741c779a9d32071a1e2092cdfa066a1c5071dd320178bc2066a1c6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,1894048285298019877),(2,14317174956040),(3,5378642594998538279),(4,16172475043465),(6,8599305172590600),(7,26757124263),(8,8812358572575),(11,12675254495530024),(12,15969810469539),(19,53815435),(23,65596),(25,2051487104609281724054),(26,1895105603167078933),(31,53827211),(32,2069500516304773218343),(42,2272956331814239162006),(43,8213104414526106),(54,105667),(55,52514953),(56,34290097823),(62,8987709009642655),(63,8388199889581711),(68,29706755211),(69,14179574231055),(70,8918513877615778),(77,4547524318470662752),(79,16383070518923),(80,3500961729889246852),(87,27694546063),(88,6849983639559897645),(89,66422459),(112,66942647),(113,16034633162377),(114,13357128957589),(116,12252775786643),(119,2309849960699147671194),(120,16314076321963),(122,603147494940973182381281447),(124,109189),(126,30782085802),(128,213),(130,1182847685273247051831),(131,2328331109168385380903),(134,93843),(137,3842321776658957),(138,12528190827145),(142,34271477390),(144,30244141100),(146,16035439529609),(151,49888915),(152,6697835918612127),(154,1182384330036077824388740),(155,203625),(156,148),(157,15145168867974),(161,45154860),(163,30244114476),(164,2291078250185218887704),(165,19661703626254),(166,3176526907431739439),(167,21381065870),(168,8810738506277),(169,25543128206),(170,25543126158),(171,34291965153),(174,9434640316910093),(177,34288006815),(180,34290884255),(182,20075359784997),(183,4229353897480229),(185,21041730053650),(189,23533540521),(190,8140671397224086),(191,15421268400201),(192,34279888073),(193,20079519484420),(194,34276208799),(198,219929),(199,10351840516657191),(202,10351222040579590),(206,203),(210,6768205724679711),(211,8139638313653380),(212,78678242767141770455531385930720388),(213,12530342776454),(214,15829952975015),(215,15828877659782),(216,15829951401606),(217,15829952974470),(223,10351840919839271),(224,5849408447203337),(235,8175442374234153),(236,4185825793624262665),(251,65383095),(255,34273574542),(259,34290903736),(260,59091664),(261,21043475932690),(262,10492441101620746),(269,8105555071946919),(270,22279762250253),(272,12805221734026),(273,16105367754923),(274,16103756617354),(275,16105367230090),(276,16105367754378),(278,14317318086701),(279,22850593325),(280,17411173078170),(281,31721608237),(287,3501490389229839492),(290,3912760448536079),(292,61956141),(293,31730014922),(298,2768959281218686048780),(302,2356471823832537466018),(308,94899),(311,1173624208233972661308),(314,4295286040600321071),(315,2003119425784651268),(318,8385296055686671),(320,1182775522677467684920),(328,5444222898795205134),(338,14595962014357),(347,32122162831),(348,2069861580121076435520),(351,7330393576739336),(356,4601566205235451929),(362,2001853407536631311),(365,66942623),(368,4042028999159365678),(374,34007774879),(375,4566420599288202402),(376,32125832847),(377,6133923488812677),(379,1059769165192078091665432),(382,33081648827),(383,16655125669522),(394,8989158574228642),(396,4602484786702946472),(398,10911423485731878),(399,2347211961053031493672),(408,28671613377097),(409,16448427742887),(410,25549696675),(411,195449),(412,8562883862291606),(414,34022736557),(424,13218598908457),(427,34290893499),(428,6146009968129091592),(429,4477021452532756),(433,5849409923598857),(445,6697285614336059),(451,25550480554),(452,4006951485453719178),(454,2292092597885236783),(455,17209580414122),(456,17548612031647),(462,8670640303840903),(466,30111260318),(471,6768205737049151),(479,58818718),(482,2292234983697578009),(484,4547101281371875912),(485,8606200408656),(486,6903991648841138748),(499,49114783),(501,17556546614959),(504,66940591),(515,17065547186732),(518,6147208857128571930),(520,29980454977),(523,24742264897),(526,16929735394966),(527,16312200422059),(542,33603536538),(544,850138490570293909512),(545,3736207126443148442),(546,15696548434117),(547,14595962014340),(548,15695473642116),(549,15696547383940),(550,1071787896534285455880),(559,7659221030466258952),(560,310085877745176252185081399),(568,1155104911853104697926),(569,8738254325314092),(570,33484286612),(571,17350658477780),(573,27836898975),(575,2273154701721233337481),(579,31998186126),(584,15970888681608),(587,115416),(592,7755158359740555),(593,8812342414243501),(595,33868019756),(597,16315023724741),(603,610339731838715503605279),(607,46226083),(615,31730014916),(618,2237308258629995012),(622,4042416295539687455),(623,26213909016),(624,11759150178277902),(625,1182883747260702946863),(626,65372848),(628,16383207118022),(629,14321487285390),(630,16383207117966),(631,16383207115918),(632,16383071587470),(637,25953136823),(647,32002907849),(651,33476931241),(656,16317849118379),(658,7895065817002505),(660,2256065243031828024),(661,11970670340647492),(662,32795322413),(663,11970670340647444),(664,16386428342960),(665,213885),(667,31868694705),(668,29046966420),(669,127701),(670,8954177934656121),(671,16315023723157),(673,6867998037942250040),(675,1182384384219665763208324),(676,223),(677,7331833062660668),(679,17209454072986),(686,17138717126792),(698,33344825433),(703,2254545507407510933534),(709,17072545414264),(710,16311525660298),(711,34291965118),(714,295536007888346133676176406),(715,34279874207),(716,211),(720,7895056138907657),(722,16383609769102),(735,6904026835098589276),(736,4477021452532792),(739,34022468258),(741,34011454148),(744,16242941188777),(745,4584540748992791086),(754,12393708111573072),(755,30256771280),(756,127713),(757,59095256),(758,59095248),(759,59093200),(760,13449243309403679),(761,26267918565943),(762,27968494750),(763,25168269057070),(764,17136700190358),(774,2328764796420014506014),(787,22279759104525),(792,15416289706028),(801,115387),(803,33469329055),(806,8953282166611115),(817,24755145314344),(818,213845),(827,17143958958249),(833,66450637),(838,8354875116201114),(839,25144671894),(841,8425243860378778),(842,14177430941711),(846,7323855018545703),(849,6201812528681480),(853,66427579),(863,30789689517),(871,4583551325958079039),(872,8951010109701647),(875,16662251265698),(882,4602445885291453090),(883,62490254),(884,2328765220006869123102),(889,13767293295625),(905,8954181571695802),(906,12806566520978),(907,7085755747341444),(909,16448965138058),(911,23381431069204),(914,4041778162167994904),(915,1026546182058183462818948),(918,16311526185131),(919,12113722540080),(920,211839),(921,16449639108775),(925,5588619561984085017),(927,17553723327163),(928,60141781),(934,2300518078961812591266),(939,34274623118),(942,17349985278124),(944,285751209015147019488996360),(950,11760318409382447),(953,1182883750150548782136),(954,33480880312),(961,33484296376),(962,17143957909687),(963,17143959761079),(965,32936921749),(970,32126883471),(989,4494115958587740834),(990,6201812528681497),(992,32935873173),(994,16449638322343),(995,66447596),(998,17418838718651),(999,8737565265909785),(1002,11687544348772364),(1003,13426109235776),(1004,300138674135202012910626620570),(1005,8988394725660298),(1006,13449173917031486),(1007,1206236493492571726492822),(1009,8989016565060799),(1010,34291182830),(1011,34291182782),(1012,34291178686),(1013,34290130110),(1014,4602484093718705294),(1026,2327981201389800975),(1027,4477021459104336),(1028,7588219999861902358),(1029,219983),(1030,17548074113195),(1033,207629),(1036,219921),(1037,285751209069190215017442312),(1038,4494255868762229910),(1039,16309915047562),(1040,215833),(1041,33484804792),(1042,15956893260331),(1043,34291178679),(1044,59091643),(1045,22962928652831),(1047,22831664241197),(1048,112799),(1050,201509),(1051,17142344937591),(1055,25952075418),(1057,203559),(1058,4602202275687781023),(1060,217897),(1061,17205419667098),(1062,66450668),(1063,33470903991),(1064,13378667591008827),(1066,217901),(1067,211759),(1068,217903),(1070,16104159270543),(1071,1182883713795790499887),(1072,25550483114),(1073,8777776389260450),(1074,4088545416614408),(1076,211767),(1078,215863),(1081,64078549),(1082,15419385610271),(1083,201533),(1084,4583551327048089663),(1085,204605),(1087,15420027607576),(1088,208769),(1091,2256062972603166775),(1092,222017),(1093,59095241),(1094,970295056187289522180),(1096,207685),(1098,2996110820121608),(1099,4293630996130062383),(1100,17340694577710),(1101,217929),(1102,27295046827),(1104,213837),(1105,217933),(1106,219981),(1107,211791),(1109,25954172462),(1110,217935),(1111,28368208396),(1113,4602273061315110050),(1114,8989294401258658),(1116,219989),(1117,11980299590700),(1118,25546276491),(1120,11978432910473),(1122,208745),(1123,1164148211437266816518),(1124,215929),(1125,11840973461528),(1130,15966584508457),(1131,15100150462819336),(1132,12530075127439),(1133,34006199967),(1136,66447547),(1137,6556823552086183),(1141,16311526971047),(1142,8777913827689634),(1144,34021161115),(1145,3447165995216348298),(1146,5588935808879710742),(1147,16311526184586),(1148,34284602040),(1149,25682597543),(1150,25953123990),(1153,171853),(1154,1016519721563463126084),(1156,10948394560533014),(1157,4474125997368964121),(1158,6838365632402564),(1159,6854107908493603932),(1160,61953069),(1161,196399),(1162,17143019446473),(1166,34290890399),(1167,4439367835568378503),(1171,8954174041555553),(1174,2106899606564699736713),(1176,8600954436087844),(1177,15419385610265),(1180,9776435061256),(1181,51207214),(1189,12849799669241381),(1190,8949980942916654),(1191,17555458440846),(1199,32124522121),(1200,3428583546447745574),(1201,30659676804),(1202,4584538968477758618),(1203,2310249386641492024),(1204,34288008375),(1205,15967660888711),(1206,6849948455055694381),(1208,5911824787632853529),(1209,1182775522678407211540),(1210,2310156276534583319723),(1211,11842745355919),(1214,8776878598490248),(1215,25814917679),(1216,66953411),(1221,16235009186349),(1229,11840981850142),(1230,4602447396448325799),(1231,4511425704497862283),(1232,12113722505224),(1233,4311645604583903273),(1234,11971292036370964),(1236,23126917676),(1237,5849959683609126),(1238,12805624387215),(1239,785376304128700459016),(1240,12530055670828),(1242,4511584128113225),(1244,115395),(1246,34290916539),(1247,27291900075),(1249,2292234982895410702),(1250,61710025),(1252,4042416646932701754),(1253,2347211962709950365754),(1258,1173569424516829970999),(1264,11971292707461705),(1274,8880641364999695),(1277,34274632863),(1281,4583130353959238725),(1282,16386939713581),(1286,4006951489216804523),(1287,4400307123819686408),(1288,4511986727751605406),(1289,2328332169376918978636),(1290,16245765242957),(1291,8954181163516033),(1295,2328765219178343862337),(1318,23129511976),(1319,34016178384),(1320,17066901930553),(1334,25814925356),(1341,15829280312975),(1346,8530935482505890),(1348,4403688672367798284),(1379,2291078248119333305880),(1380,14595416696841),(1387,28507678796),(1392,16105367230107),(1407,2292234983697579068),(1419,2198483185216870440456),(1422,34288004767),(1423,3753478590876897806),(1424,6732951570173577),(1425,16309646347919),(1429,11547633910583816),(1431,16174089332370),(1434,7261198185168911),(1439,13766487779977),(1444,8949636802314815),(1463,13766485359625),(1467,4584397540019192404),(1486,14321487273614),(1487,8177645568496324),(1488,23380213668425),(1489,115354),(1490,4582214044959669800),(1501,14179610205833),(1502,8738942889259560),(1509,3609435549655904777),(1524,34290916542),(1545,26218151055),(1546,65372841),(1547,34290130107),(1548,34290909873),(1549,12113722499086),(1550,17209721459866),(1551,128666),(1552,2292126543291641391),(1553,566865534806481813436712090),(1554,17482177903692),(1555,16246161046061),(1556,8777842687307953),(1557,44110409),(1559,2355461254304279905439),(1562,50687647),(1563,251),(1568,17555464748174),(1569,16315023723145),(1570,13483184410629134),(1571,129690),(1572,1182775522675853127700),(1573,109243),(1574,13150294462095),(1575,34274623126),(1576,10915890115400217),(1577,66974446),(1578,15967660888739),(1579,20081802234372),(1580,1182883747329690074159),(1581,15971254297129),(1582,14596634151561),(1583,13150429730447),(1585,23667496065),(1587,46224513),(1588,17554119163042),(1591,16380783058595),(1592,8601222872594440),(1596,17144228196521),(1597,20080191621641),(1598,66974439),(1599,7893822558208569),(1600,2003299470813699588),(1608,7048854163430921),(1610,4548369567645762094),(1612,2346201392622937601567),(1617,8739903875595791),(1618,4582918967193538575),(1619,14179610992262),(1620,8918444620743842),(1621,4584398362236977710),(1625,2346778489588897054760),(1627,6694393741843981),(1629,8917757425976482),(1643,17339889242143),(1651,4584398364663153192),(1652,15961205798953),(1654,2328115997152212191802),(1656,6777926045389844009),(1659,13238136257932841),(1665,4584539101335974458),(1670,4584537452873826888),(1671,2347284021679183145025),(1679,4582918413135159872),(1681,4602448908813686955),(1682,34021169339),(1683,34274629791),(1689,34290919625),(1693,15420864111181),(1694,7191377029119000),(1699,33481133752),(1701,8918922564043938),(1702,7050091122667529),(1713,8777019928695458),(1714,16382399448718),(1715,2199384611858842474150),(1726,129749),(1727,4582846395123540520),(1732,61980205),(1734,58548269),(1735,3718157473740518424),(1737,4546887279372418063),(1739,4042485216860192271),(1740,6556273527832214),(1741,2346201817042747686455),(1742,7259546741133327),(1743,2347284866925525792808),(1744,115407),(1748,16036111405223),(1752,4582425771145514654),(1754,2347211962708339753006),(1757,6768202503454263),(1758,15348109178921),(1759,2345768479916733255710),(1760,3068292482136298511),(1762,4566489796305585314),(1763,2291437410262510256168),(1764,16035036089990),(1765,3176378666898954249),(1766,7859334262645927),(1767,34019063993),(1769,3356741605425482884),(1770,10317281478887464),(1771,34022477496),(1773,15897598187146),(1778,12530342776457),(1779,8313700577473049),(1780,22592426628),(1782,46202925),(1796,13080339175948),(1797,3356811078247153182),(1801,8423386415454379),(1803,7332601490135211),(1805,4565961478006462090),(1806,5005543878171144),(1807,17557083487415),(1808,17350658479828),(1811,8389845791595561),(1816,8175441024176169),(1818,4006810749039628455),(1826,62496963),(1828,4793884804928036),(1831,4583550087539753512),(1835,66418324),(1838,4293417954743442986),(1845,16386434642598),(1851,14311925769224),(1869,13217236532761),(1870,5590769657777778198),(1873,8530729728574626),(1876,2347284021679183145024),(1878,4186670229308350505),(1879,115359),(1880,8989020060222626),(1881,4584539102141251608),(1884,129772),(1885,3320497155124253221),(1894,3428939587831488553),(1895,5849965724193316),(1901,1700095637231528856072),(1902,14591636559903),(1907,31736254509),(1913,15831159361167),(1921,27961892909),(1923,48053823),(1930,31184703533),(1931,49888910),(1937,4493690303298493097),(1951,2180251026703606110732),(1952,4403689497001494540),(1964,7893140329486361),(1966,8530935485400226),(1968,17413595038377),(1970,4473986227043063833),(1971,66447563),(1973,27296102066),(1975,6415396688113687),(1978,22969371628079),(1979,4293912471106777135),(1980,2347211964076680849473),(1981,65924833),(1991,8951974479883438),(1992,34290916555),(1994,2143576213353649967630),(1995,8177090276905481),(1996,4602448914733434018),(1997,34274628767),(1998,2345876922556001046567),(2000,16800081866934),(2004,4584534558191682078),(2008,49903274),(2009,4165555409319383077),(2011,5444822202293444137),(2013,46224429),(2020,12117478504493),(2027,129709),(2028,17546997218948),(2029,17548210687135),(2034,14179610992265),(2049,31998188230),(2053,8069890065915049),(2066,23657996303),(2067,2291222509001033943582),(2071,2328765216292125835806),(2080,16798722586681),(2082,34279887502),(2085,3428585126997286441),(2086,34279889606),(2088,28391767314958),(2091,8178673267859625),(2092,605636533943530016765972),(2093,17205013863071),(2098,2688657583737434167),(2112,15418978254894),(2114,4263160532193812),(2120,4584539093684748824),(2122,4584539100799074870),(2124,1921998404075052634672),(2137,17557485871778),(2141,17556010027170),(2142,33484271273),(2145,11415501165065),(2146,8989157356036770),(2147,33474581188),(2164,26218415263),(2170,33484296343),(2172,8177090276915241),(2174,17074032578728),(2180,16312200418959),(2183,6836920775150724),(2184,129695),(2185,13238136269205017),(2186,49888918),(2187,25550470806),(2189,4547523759178818121),(2190,12815647311419435),(2191,34288008379),(2192,22962928652814),(2193,16247378778820),(2194,1755815654322231653519),(2196,15210537884811),(2197,17411172293279),(2199,5984022775561750540),(2200,13904193068171),(2201,4493834069012476066),(2202,13353362459780),(2203,29712021170),(2204,6838846670838916),(2205,34291184335),(2206,16311526184591),(2207,22967089928777),(2208,41757838),(2209,31998186697),(2210,65389276),(2211,34291969262),(2212,16864778488455),(2213,22586135172),(2214,193353),(2215,15828877659791),(2216,2328330546566200853022),(2218,3736100264967216262),(2219,8597649458778632),(2220,8883535525015700),(2221,15967526410921),(2222,64057477),(2224,25146769038),(2225,125625),(2226,14320815146638),(2227,31720559745),(2228,27295045803),(2229,10915477798539807),(2230,203557),(2232,8314930137954342),(2233,34291184318),(2234,7753915220167812),(2235,201523),(2236,13766477510664),(2237,33484271767),(2238,10317556894713900),(2239,199467),(2240,34291940527),(2241,4584082397619377831),(2242,4602449325162325154),(2243,2347210621365617197626),(2244,55915668),(2245,50689711),(2246,129675),(2247,8739903885602831),(2248,8987709007545503),(2249,31319215759),(2250,199463),(2251,5912387943879447048),(2252,55918228),(2253,6201812535500841),(2254,4602484437591616670),(2255,4406374609231892),(2256,204661),(2257,15696548432516),(2258,57767572),(2259,27971130564),(2260,34022733933),(2261,199475),(2262,6414429654905374),(2263,1182847685960446284344),(2264,26268053304887),(2265,34022746348),(2266,66437848),(2267,34291146399),(2268,2256062974486942220),(2269,2347282890066428198975),(2270,34291932831),(2271,3699313055910415),(2272,1921456566119264700936),(2273,8918308121838754),(2274,66437833),(2275,8918925657080994),(2278,6697561039654559),(2279,4294759441364491396),(2280,34291938978),(2281,6777926045398510136),(2282,8177645701639816),(2284,12804390417417),(2285,195405),(2286,17477328736777),(2287,8989434124272802),(2288,109210),(2289,17273598858895),(2290,4439367835580984991),(2291,20081802235941),(2292,4583551739885551135),(2293,66940575),(2294,20079520532996),(2295,15966182657160),(2296,17419504551074),(2297,15828877659785),(2298,66450676),(2299,22962928652847),(2300,2310319543990647855),(2301,57753236),(2302,6838365628992644),(2303,3026854291336740506632),(2304,4439684908055106198),(2305,128660),(2306,41757759),(2307,12599194104974),(2308,8989152120500386),(2309,26485002886),(2310,115401),(2311,6903986900071895574),(2312,7050091122668041),(2313,109215),(2314,65389264),(2315,11759150178275854),(2316,16383207119558),(2317,16863704746628),(2318,4582425770742852750),(2320,26267918594622),(2321,6836922120737924),(2322,8883537143515285),(2323,4510276845343252),(2325,2093475991198667276),(2326,6146716136868451396),(2327,1155014171013486500364),(2328,1173570162493812407343),(2329,16378081343533),(2330,13449243309403695),(2331,8316164264450573),(2332,6131835420724473941),(2333,16242508329005),(2334,12667216490541),(2335,15146256009355),(2336,4566243645827679394),(2337,26882675334),(2338,13081841052814),(2340,1182847721010469317140),(2342,31595798214),(2344,33618519735),(2347,8776878597959816),(2348,13449243309436014),(2349,1984368426289476630),(2350,34290105531),(2351,34290103967),(2352,26881102468),(2353,14044563013663),(2354,26895258246),(2355,17280321821380),(2356,32941109914),(2357,21380010631),(2359,2328115853520171993630),(2360,605618033157360828066372),(2361,56732356),(2362,15971963998916),(2363,3826243861036153880),(2364,34291184366),(2365,34291970798),(2366,17556947710136),(2367,917894696594268122326148),(2368,4475466169712689183),(2369,16247379040923),(2370,66976461),(2371,17213353486002),(2372,7516516383606217261),(2373,16109934304427),(2374,16105367754375),(2375,16864779538629),(2376,66443412),(2377,17414535352517),(2378,6003093669052716058),(2379,2310120247737564355755),(2381,27824827531),(2382,16313948932740),(2383,33484271785),(2384,2346562741222164171294),(2385,8804157904421),(2387,2291077966644354498072),(2392,8354461990884038),(2394,4602343361617167522),(2395,49901215),(2396,6777926182836949080),(2397,34288009911),(2398,25953136815),(2399,66942639),(2405,15696548432521),(2406,17143961055409),(2407,31998188174),(2408,27836898958),(2409,17419511886001),(2411,30255718603),(2414,3500820990655270020),(2415,26880053894),(2416,31733162189),(2420,33473004215),(2422,34290105519),(2423,129765),(2424,8775505150055105),(2426,15971963998856),(2427,2310319753499799065),(2428,2310319755110411801),(2429,115405),(2431,2310249386641485844),(2432,2236207379969595496098),(2433,105114),(2434,59095247),(2435,8881876168130585),(2436,8741138678726681),(2437,33344797816),(2439,17479206497816),(2441,15212554837677),(2442,16791211933812),(2444,15350127750318),(2445,30113610810),(2446,15417631883318),(2448,23380216818196),(2450,17484853345376),(2451,17063668117015),(2454,66412717),(2455,13769706606656),(2456,8954172278895223),(2459,2310249382204698132),(2460,17338547094046),(2462,17555202859183),(2464,66945695),(2465,12805490694799),(2466,34284602015),(2467,27827715723),(2468,33472999081),(2469,13081846046381),(2471,50691241),(2472,12102693313036),(2474,54368941),(2476,10946604494760974),(2477,4584391827307676184),(2478,12803054531608),(2480,25550470798),(2481,605636407174237379394619),(2482,25953132703),(2483,185125),(2486,17554659447472),(2487,6849983638758520891),(2488,4602061611485199522),(2489,28639315078),(2490,34276204703),(2494,2292234987870138424),(2495,4439931887864602281),(2496,29712021162),(2497,112827),(2498,3735817413582200452),(2499,12393708110520397),(2500,8988400770710690),(2501,8600947054114828),(2502,115413),(2503,16448965138603),(2504,16448965925035),(2506,14317294483501),(2507,25005965882),(2509,12660651620364),(2511,6696721345174053),(2512,17556679805063),(2515,66976492),(2516,12108736516647),(2518,44111497),(2519,66976429),(2520,605636461217432907840571),(2521,13766483055238),(2525,16447756654218),(2526,31326309001),(2527,8319617181244587),(2528,4294759446740548746),(2529,17144229513944),(2531,24206461151824),(2532,31058927306),(2534,32123213455),(2535,10280714513697293),(2538,31856088719),(2539,14321487269511),(2544,30108892200),(2545,14177456166025),(2547,2069753493177038569512),(2550,20218434833935),(2551,4582213068229726239),(2552,25953919145),(2553,15968868848294),(2554,4546426507119108),(2557,16447352950406),(2558,2346201177255962234911),(2559,28507738309),(2560,2346778490001213915182),(2561,2291437621368742789166),(2562,4583550495292162606),(2563,2346201810574659575327),(2564,12530342776463),(2565,16448428265639),(2566,20080728492548),(2569,2327898548920353315368),(2570,4042275347587439168),(2571,4042416647720444480),(2575,3507191623460580272700),(2577,8883536061886612),(2579,13378874284209709),(2580,66447580),(2581,129780),(2582,129785),(2584,66427587),(2585,8953899163648609),(2586,34291943071),(2587,8916931445363899),(2589,105147),(2591,8319617181244589),(2592,4088820294521356),(2594,31719971365),(2595,31733160643),(2597,34291942562),(2599,34276210354),(2601,129723),(2602,66450156),(2603,8883534312603777),(2605,13237654558633497),(2606,15487674122264),(2608,13449243308651070),(2611,25814915097),(2612,48062111),(2613,17338547077656),(2614,59091573),(2616,2292234983700726331),(2618,27836912303),(2619,16040145816196),(2621,7261196016713753),(2622,112779),(2623,133),(2625,17343119423552),(2626,8989294794986146),(2627,6795940444041697372),(2631,15144365664390),(2632,21),(2634,13766487773828),(2635,23384653361749),(2636,605636534014242895994942),(2637,605636407174237378608187),(2640,34290107067),(2642,3848456388750652512813),(2645,66962127),(2646,14589760940062),(2647,605618033157360290394649),(2650,11979644804746),(2652,8671741968487078),(2655,104084),(2656,16930540701334),(2657,34288009915),(2658,12805221734031),(2659,59078292),(2661,34276208304),(2663,34291964124),(2666,8883537143519956),(2669,49903267),(2670,2310066204542032763051),(2671,65631907),(2672,16315023723140),(2673,25549422234),(2674,31998188233),(2675,1163494918183321801921668),(2676,8178673266024105),(2678,23129522737),(2679,31733161677),(2680,16383207119502),(2681,48318100),(2684,15956892982793),(2685,3718016174550978624),(2686,3176524285216840205),(2687,4186249252711985161),(2689,3507191623460584470613),(2690,57750661),(2691,33470905520),(2695,34019063995),(2697,66450107),(2698,4474619265758016009),(2699,17135891993224),(2700,8777844702417592),(2701,50691255),(2702,66443451),(2703,17273598859435),(2705,34022453425),(2706,17273598334602),(2707,17548610459295),(2708,4187445528637824169),(2709,16105367754383),(2710,2347284862384803463710),(2712,16386830994574),(2714,6203874111408649),(2717,33330098216),(2718,30256767177),(2719,4601920599122347170),(2723,8954165164556824),(2724,4475461011590397976),(2725,4584540755703676952),(2726,2347284866924183601182),(2727,26887657097),(2728,4042487016464622144),(2731,16040144767620),(2732,8246431608559242),(2733,33482459832),(2735,8989158037357730),(2736,5047131592479484948),(2739,105119),(2740,50683551),(2742,8312112098073100),(2743,25953136799),(2744,12736898866825),(2748,65398953),(2749,66450089),(2750,2310120247737564354731),(2753,61971140),(2754,8776879538801800),(2755,13449173369910831),(2758,6885977045511994415),(2759,8775229331034760),(2762,595841864647958121852769412),(2763,12185803234954),(2764,17482160576577),(2765,34014852781),(2766,18423023689),(2769,2165429058339360262),(2770,22588232324),(2772,2328331745932739894312),(2773,4294759099380866698),(2782,115408)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32665,get4 s32665 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32665 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e98eb13f1ccea040924e773848a4b1884a4558eb346093d69f0448b7ce8fa60de996a65793f27fa424b08980ae33a832a406a98618d8d3236584462128eaa30082729129f41089c2865028cea02b832a4df8e02089942e1968eb212283c60f2a53e0928d4214692c647d9a8e3f18f161844d437c39da21289eb5092d35a0928321122ceb202b832a089865a350828633a82ee493836604082721228072022a21d122c48a50b52c77f6a19a42ec4a27934eb302b832a1744b170d5835a00e9bb50d9d1ba49c84a242e42270a19b1202b9dce33a832a4df8e022a0901a18d992a1748d962a98abe3ac8b16278822628d924e0f28366249802600e844a1c48c024b14b1733a8d324df98be0408b160b19181089d1ba2788a3622e927208990bb87685167c34d973f2982ea8f4d3388faa3e3f44b170a19b127738cea42e935a34c825a0b1983a7108b169c58ec60649d2d18dd37a691432b33a84ca14b852a14985b216e85be0a19dce4938c825e0837a7fa9fee7ad9dc27f68d0a0218fa636591de421832a18986367ef97c204788c95f0c8923f4804a31057832e997d2232928e587c11eab6524f493a079565dfe611ca0d9514e1ca7faa37e81e503b40e837a0e49c55509d3ea59d53f33528fe264f47371cd94c54f5d1b240e838e0e49cf13baceea0d9512768691263f99a854f3e2aa0d98b563288fc94e6d0025c052ff31283aa6ea98f54bcc0be02d9a1a2d052eb3a986523c4528f603981e3fc97c5196c65aa02995a3fc9969463d28e4ba918d4a3d28e52f52eb3ff92d30b394a940edfe6748837681d4a3f28f90394a3c2ca0b397bd463d80e0b597c513dd28e463a07e13da0e14a3e0d286784fe81a51d32a08bba4b48fd62a99c6946ce0767d683a6816518f144850680c4fc727892fa28d4e1b38688766874ce722c8a35224e57ea928fd1122c6da0fe424b32391b102bcdfe33a82ee02b852e14a852616c85be0a191a6722889212288caaaf98829c48ce646340af33a8dfe02b85ca3f1824a469df0e86f8176797424b172937e37f8fc6276828617388924699b5295d91d209251a7224848a469924e46e84a249cdfee1459eb5493ddee1289f59474db526e4803a4278441092c87e4749da246e818277b824a6fe51d312881767ad51bb79885167684fc74df935a04091ba02680a227491fa0574ceb130a2cd02bcdfe72282ee02b82864df85d233d8cea33e8cd650ba71245a8fca3f1918e423e1be224dfe21289e5502bc5c602b9e5e37f81a286f40af0bb8dfe72291d249c908e493802602280a222480ae3398cd29c4916a03f8fca09f8aa64b1891d02bc2ee37f9c8a4938026224aabe04080ae463833a9e0508f722848a232aabe2e9992a2a583124a389fe283908e3398cd2243916a41399914a3d4266a74a9777b81767b1448b2a589669de9e627709bfa7689dee342848949ccdfe47482ee7f8a072795927245f924e02292870649d1d49cdc8a64aab52aaf83762329d1e9de8a95493c2ee722994e040815202b8cf23398cd24e2aa7e50b40af09382ee72280aeaaf82c687eaa5502bd42e2328ce22a580ae2e48889474db526e4802600e8fb6224d42e2328ce233c88922a5ca96259895e794448b0dd848946ed94e05489d22b091f913ec4fa81fa0321429ec513ed1ba13e84fe7c451bb83885167b451a764d89fe64e518f69d908e461ca0e27e9a9145fe1c21459f05449da1a6a0511f04a96dd442c1827b651076ae9a3a3ff9aad433de1e429c16e7b6508f69a9a6e3fd9a7140ac42e911439f0e7836e0e19fe50e7df5a0e7a075408d9566da501f60e88953dfcb3aa3e4f470708f293bfc4561114ef3a7692fe16797513b7d41a4ba4e1b25688767544e1379481727c04d9b3a986c24114d932efab29354e4468a04d4349394525128fe63504d4f9b0877d350d24e4f646674068665135c15e92f8f29133c4d67b484ce7b144d71359b8106cc1b20659e550c5c316747818e7084cc30fc8c9ea944c5b7d69eb67f9900a7fc4c431c28e3217f48df34b8c9e8c146774868675232c8de2324bfb02e94b12e9c7ea5ef87ea5f18ff65f04b4fa1994524f68fee5104b23322918d2b2cb9a3e3a5223e58f829334a832ac8b4e3f2433f3d08f3e45aa6e20cf83361fb463318c942d292cfea5cd44e779884e677b49cf2a88aa626bccaa95a4323040832125dc12e44a495b6869a11237c8de6a98fe66a848df3ff8ff26aa48cb68b9a323f89a25231dbfa749896a746468b1a295f122de41a037487f2e9995ea019959218caa23c0481f3aa8fc91fac57a6028ffe605475b1cd8a4a02e8fe25f8473752f8fe2532468b9ad95e50d1c3468fe465ba00992d192c1aa49c41eb3248efe07a457b3fe900260344db72e84da1359f110b8c2e2017457715388590edc57671583b67f945770e7839a748456b0f4885d138cb9a1c4441f21a9ac90c9c8ba2244323154a9690c5c1b205f9f050b8c49213182850aec2da86b40f311b82b9) (ReplayFast.packedGroup 6 0x29c0a60dda1867f040a7715837273c404f02b80a62e6a9de01782e233a85260a085ce17290622c582864df901a6c489a2269804e37f8a2a3e0967e2b283661b28f050d9ccea237940a24f8d4221f851a6ce92c619491b90a0c0ae0b8805e33a85260298b9a18c836637b8a2a2b283fa17183c60a1937e6c489a60138f823c1942e2a08d9634c84e22a98ac62af810a3ef404f2e682820138b521c443fb0298b9aa7780ae0178cea0b8852618c836624f8a2a2b28dee1748eb24a3865aac189820fe8076a4a43fb46e83fa19491f66d891c60d5835a6e6824e1c080262ff901d24fc09e6534367149a9de2688e024df913a32788de17181c20d640af0298b9aa77805e0b88cea24f85ce16f85ca41882864df815e49389a23508dee37f8a2a02183667738aca30f917e21f80aea618c96110517f3af9452ad1493f0298b9a24f8a2a970493f0b8805e0298cea46c86322e68aca2078dee24f85c60a1924e0d98c67196863664a43670d9a7064d6493f01785d23ac94524a3481f2e6a5c118cc2ee2e6a88e37f8dea268899e2d58b5a24f937e3e58282171863233c9d46207942d18cc07a319917e18c51b30178cea02982e216e853214a91b23808a2a2b2943e514c0de144543f4a397d22e951b32e68dfe97051276a3ab1d441d12628389fa4419ab23fe9a35449d43e68389fe684495b44989593f1d1b23f1a15e0dc9fe550fd43e4008ffa6a0539b7ec877d45fca76aab4bfb2fe97cd413e1b281b85167c04dd77479bfa05d9c21366d17e81c43fb413a1ce7c2851a865435f0d783f9143de5605a9f050fee1aa2369d190d7c8ce2349d21029c05e0b880a60d785ce17285be33a8d2e112803a9fd9d72172828633aa79a3508d2e16f844a9c88dea173924e32583fa1ab87aa02b850e4b143fb172828633aa79a350808637a9dce30fa7221738dee0fe8ebead1850e4b1884a1e99a8e7099b390fecd9a0fe811e7954c979d68511259ca0628297d50fecd9a282980e6e398110d7c05e0b880a675c8cea14c8d2e0fe8c9e2598c9619985c6a05835e070a519325cc9e34b853237a8dee50b928e37585c60f19a8e709496732792be34b853237a8dee0da91baa05835e399864e00e8e360709ed69eb8dd50fec0a601782e233a8d2e14c9d7237a8dee0fe89660da85c60f782869c8a79a1129dce4938d4200e802a30f8086514939a6a39c263258e9e5654c973758c96565d046034496701782e20299d7237a8dee2598ba64a38dbe3a78ebe0b8805e33a853217484d6115959686e9fe281c93d679555973af818a56549670fe8cea14c9d7237a8dee87c978225988ca36f8e9e23284d62a549675f0a2e2320837a2599fe95f0e1ca2599e595e0cdee37aa1f233a853250b8dbe7f28a972a58c8205d97737c2837a7ad4c83770837a79643fb33a853275c8dea1448c8217183fa0a1a7229e69dce4938d4230f808651486da4e6d42e36f9a4e04c812a59a939a4414c8337a851233a853275c8ba64a38e9e36f84d637b8ebe37a853232092ff11585d1320c51256592fe86e9fe2320a071565dda27b19f0a4f59eb54bfc51256592fe05d9dc14bfcc8205d9ded320d3d632092fe6fe559705d9e59514d92a3afab4530fcc3e3129fe94fcd59687253772f1a1014a3d28e6598ffe3f998114d9cc4a3af9f6643152f37159d2611c9ca53f1cfc646c51bb46e9fe671583ba7f051bb46e83a20e99d214bbd7525dc8ff25d952734dd936e3fc936546ee15e0ea9cf140ee1ce836850a7c240a775c80a53f1c38e0de9fc13dfc16e0649c21366d7f25fb8fde5fa4a3f46e9ded231de6277b84fe77f475b6879d510cae1be0669e5d089cfd2042983d02bd76a5d98ff65db40a70b8805e02b8e0233a832a089845617285c63ac942e3df8fc60299bca36680dd029c05e19688ca50b80a64a388c63af903a49c8ebe312a79e41e918a32e8cc631f88ba1d69d29029c0a6231dd22a7c9f09029cebe40e904e49c83aa0e99af66bc88c673c86520d5835a0079c6a00980a63a88a3e2c3888d49cdeb6463c16a715504f41383aa74a9c221469d15413dfee7ad851a7f6503b7989dc249c9bf93f1c8ca50b809e8a7994e2ff8a7628880de22288c64bc875a4a34f7f50b8ebe19688ca3df8fc681da07a77ba07e7d6896a31f92fe81b9c7e24280dd3f1d03a3f14f7f09c848a144918d3acc5c61728eb24bb8fb63df904d4bbd1c60d5835a10c982e2ffa7413acceb262992ed49ccc7e4bf4fc746e92723f193d73208c4a32ea6ce9e752ef2e9992a40e9ec605b9ded40ed2720de8fc787385167c24eb30928ba609c848a144d03a77b819271f448b01ca295092d37a8f1a4f1089c0ae0ca8cea38082864df940a08985ce092848a4bb8b16350851221f851a4b1879e111816e05e80126fe45131b2a5d26a389e228d448b0a1940a7738cea4df924e1448d420d9887e12292c621291561709a8e2788a3650988ba4fc9451144c2864938cea4d681023f185124b1884a)) (q (ReplayFast.packedGroup 6 0x2b8002107826e34882ee11384ce3afaabe0948e0e0218d8228aaa9e14344cf2e982521678dd637c84737b68176844441f0bb851635d8b1e014886e107855a40f426f000804e02b8d2212b826ea6185be11143fb9ea8dce34882ee758a71260b883d09bc26e02b804e9ea8dce12b800234882ee37ea16616e937e319863636589da3668aa62af9d62958910509bc04e02b84ae00082ee8598a420fe408778a8c3a31a8a5a3bb826e811a11e7b68086133426f1218c59063de1e0639e55078c4726128fee3fc9a9d06cca8233189b1000c1b201380ae348800235a8d7a35c82860788e0e28a8a1a26189926c68bee09b83f616084e630f45830368d220bb942e47684e640f8b1a50685829f182666118d1e2b08ca9139c03a96f426f078804e0008d7a06c8e0e28a825235c80ae4a380de2e341e301380ae0008d7a09b85ba078426f02b804e0008d7a34c826e16fa75a40f426f013800235c8d39000ca961158a3e06c89ca0fc8e0e09b8f461b78ebe000819e094a0467e793d6845400378784e6000865a22e877e2108a3605385a93d1ca961158a3e06c89ca0fd826e50b80ae013885a3d18f7e040855a89e87a64604f7f06790a53d1d42e20185aa78784e6156887d2a5c04e02b8d2209b8d8231a8a3e272aaf22a54eef7879dee4029da12a5c1b20fc86d250b49cb09b81b228f825218f89ca4a340030949e1e77b9dc279684e60004a3f09b804e02b8d2237e84ae9ea8d8231b8a9617385ba232865a28f8f463664a9701380ae348826e12b8d829ea8dfa06c8a9648a8eed3d1c9624134eef0378d3134eca424a34d3302b804e9ea818337e81812a5ca9618f4ce732a88fa3394c832e7a86d09bc04e09b80ad290c0ae013a7aa34c426f35d8d3906cca4206c804e37d8c8209b41a706981727c1426f06c804e3bb8d7637c8df6269826d16ade1e7989dee37585aa768426f18f8dd6068826d3bbc04e37d8a4206c8c823bb4ef71e787ae1114eef0138eee37d8a4206c80ae2e69062348a75a037aab240fa9ca9f185813bbc04e31780ae3488d3a3604eb3177995134ecd22344d88ea2995c1290ca4206c8cf233d80dd290c04e02b8df634e8cd6290942e0138d760a19b1a3444d3b0138df634e4dd77879dee0db9dc134ed9ce6de804e50b8d760a180ae2fb8d132e7a856a298f86abe4bef6d79b861219b2106cc1b20138df206641b337d804d066cbee066a11206c9d1d066c19a0699cc9331c19e2a04b8f2e388592fbde1e06c9bf92e3cd22aac81021434b2333d8cf20354acb758986e3f249b306a9bf902bc0ae63349af68489ea68d48c775889ad218dd622b247eb1b683f115ec86232a44fb06284f902bc0ae17182860138dfa781857a01380ae17385ba171828637e937678140af02b98cd145e3be8a3446f7f99e5a11ba0d913de73e7f640af13d80ae0138dfa16f85ca0a19e0615e85165d9457b06888c5145ca0a28389fe5d69756a72975d13ec1a276844f7633804e37d8dfa145a1f10e7c39e13d93110e7d9ce758898109be11234ea071094c39e811a75284540af02b84b263180af01384fa02b825209b928e62987e909bc26e93da16613dd31a400932109bd2ee13da8a6623824e1fe42530138df609b825102bc04e37e8df613e857a02ba1f25d4457b13e804e1748d7a15e86335ef8a0a5ec457b0138df6145c1a218c4513177a48113ec252150804e37d8dfa16c828613e943e35ca30267385127818d72145931a5f98b8e28189f25f597fa229ab0a2c3988693a45173fc9afd144d7be5ec97ca282a1923e9a1c113ec04e37d826f1448fc6ab88271094c4fa09b804e09492eead4930685942530138dfa37d851687c825226c97727b142530138df637ea1f20948bc64db994285989da7c89929094cdf637ea1f214492721968b9e09c827e2f18072094a39e650426f16c828609b9ed27ad846e768426f0138dfa37d84fa34c8dd609ba07e8739fee8708086312a37ead18a0e281857a35c97e509bc4fa09ba0727f8a0d686e80863448c4aad18fee2c8426f26c826e5fea5a224397e628197d509bc9b23fc90022838bee477826e4218cc69f6a075375c4fa5ef8dd681c9fe2835a1ba0218c4aad18fea8708d122c84dd728289fe5eca59e5ed4d330138dfa37d8a972a5a1f1145e07e873837a7fb44db136912d0edc3b67e79cca0eaa1150c5c3161459cc933ac7826964c973d185e1060c1823754c830fa885d30feab22164acba428fc9143c50e4d04a8323f9cc9192d42e3709929145d10a844450f192817a7b644cf145ab45060c50e0668182768408f023923d0a6c4ce0a649a733c80dd23fc192787463f6cf863e3fd88fd260cba68a399cd23fcfde60448df3bb8ef623f80dd1edcf7e768817a6fe46333209ded146c1ae6fe44e32cfa50511cda326898fea68a43fb174852a50f42e31ed8eb60b843c714f85365f443673c48b0e03742e361b8fcd0a0e0c285884727f040af81ca0d613fa1c1029c0a64d5a059) (ReplayFast.packedGroup 6 0x32881b20ed89824a3824a63341b30008012094804d060c00200480d2217989a21640d3000801201380d206c83d221798ce5918d7635b942e3258635034c04e000801206683d294f809e02180d20948b022c38aa633d885e0da82ea6338d22591a27a1158d7a621a4c20c8803692f818286a93667f7425335d9646633419b1b6aa2d060c3ce23240d328b8ee902bc35e1334087004800215498cd004c0020138086060809202b819a0f292be8f980126f29b923738bfe32980d21748dfa12b818e0e7992a50b89ee40e91d20e986527bb418f037829a03340d30608002021819a0f2804e0248dfa17280d2063419b02b81820218002066a3e66f28c9e094826e64a942e136a75a3ed426f09480020608086066a3e63288ca632780926e49bca02b80de9d68b0e6338fb64ba8f124a3865a13a832e01942530008182021819a8f98c9e6f280ae95d825221f863e16590cd094e3e632880926e49bca1b28365066c0ae0608086000804e0f6826e3738e0e132831664a942e136819a406929e094419b01383da38383d20da8092a9493ce31e8ca2365845635e8a3622e890a433833e3848c4632f91be41a819a0b684b9132d8ce0138002021818202b826e37384ca02483d20f6aab60ba8d220cd91da93284e63c4845240f8b0260b8d7a1d6865a25688ca21d9f0286c84f284344cb0f4885263380920f482ea34891f60cda486184426f26c804d02bc002060808601380ae0f29bca35d8dfa174818e475864e27d418f0a184fa78140af060808601380ae06340d317980cd02bc0d202180020ba804e35c8d760a1826e37385160c581e202b902109bc04e3568d7606080020f483da03480863308dde132826e19998cd132c8523bd98cd034c182021804e034818f9d698ce35d903d034c00206080860ba804e0f480d23738d763568336139818d034c0920f683d23c182ea3458c9e33085de9a4803603441830138182143445b2ff8a81063d03e6334087021800206383ca116418f0218182013408700082ea02184ca063850e024856aa2b942e1f883622ff8a3e634456b01380020ba8086132818e35c8d761c5828667381e2167811e78744cb15d8001019c65601944bb05c9eb50cfde5a05c9f090cbd8b66e1425335b8d620cf418f00080860cb818e0c584ca192942e95f850e0f4a8ae0ba804e6338d22153a6e230182510cfc2ea0cf84b90c5c00215a850d063c00202183160ba804e14383d235c8d761c5828628f8852078811e214818e78a9c127878dde9cd85a22909e611c5cdc23738515021c002021850e116c0920cc4337aad91da411433303381a701c8271021c04e00082ea0c5850e0698dce0f48336272856a3c1aab60cc98ce348854e30d91da0218e52411895a1d684e6932845a21d88ca35e8d4e2c643cf38689590c5c0020138c9231783ce37d87160f38cf2037804e37d83151c5c91634043cf000804e0f383da0c5cdf20c5464f4758b1640f8f36194864e042871526bc9ae6894a833048d8115dc57663349ef7fb9eb61429f7d26bc9ae28089ee6834a433e99a6128fc54e63349cbaad9f31094cc6a7d041a715598cd021c5de3c14003021800236f8dc20138de209498ce7f281a526ccdde063498727c8a0a68d49170638916143451b39a9ecd144c5120688519218d57e1a69979210e9e643147eb2ee8fc23b745830bba27290e902a1fc45134a19e55133e1ba74788d68694473037a2960a6cb0e01dc076246419b77082da7944087069804e0008dde021829a378819a02284b21588f2a04084cd069c04e0008dde378818f06381a611c44cf9b281510a6c0860a680020138de20a19f760948086345a75a30f429b01380023788dda9f94253000804e3788dde06640870138002094808502bc11e9a840870138002021a79a02b425335d942e3768de209487ea4a3408701380023768de202183f20a686da50b445b384a10d107c86a21ba2c90a6c04e0008de20218ddeabd826f35d8d720788286047818f0639da102bcde26334087000804e3768de2094928e35d808609b8dc603680ad09bc286094928e4df8e5a6c68bee32040af013928e3598d160bb99ce36e8eb1021c04e0008dda37882524a38d760a18d7235999ce3778d16116829a4bb8dc636e80da9f38b9e7278511000c0ae0138d22000826e021a986133841e35b858209285aa89e9c8a1ef8df2094a69e4c7932e3fd9325160c04e02b8d22000826e021a9861338d6e0bb8dce2b244cf6b387be111408700080ae0138086040863635b8581021c4ce09b804e02b82ee348800237388420fd8e0e0218d6e35e9d623f28ce645a40870bb8d2237388420da841e0a185820429e2a2188c6a0218ec629648639818d81210cc5e21844cf01384ce35b800202b863637382ee3488ac918dc41e16aa8ae092c24a15697d116acd220bb9d629c4982e88444cf01380ae000858204084cd160d03e95f8b19133c28601380ae000841e09b85824de84cd160cdce0a1804e))) (q (q (ReplayFast.packedGroup 6 0x543958e0c485962e351fb35e84c5143c0022e2a60a22d815e14351d32f8920648291fa47491fa48396aa02da41a97da71a5a6969e5a98cb639090c9483c2b247ed5625578b8a982a41a97da71a555954e6c791f9482cff6485a6b9481cbe29cb920698d8b8a982a41a97da71a2f689e647482b25a796a25a696a6238c8a232d88e1481d56251c955e008a5f655451fb55488a232d88e255646df2f486de9f051e30b39565477c2ce5e751d72e097a9407d01e0b3a60d407d01e57a51d30ac96ad46fe61257951b30b0a67145fc0028754fbf67c99fa55799723ef991544fe1561bca0f1327d56a44f8c9e540513f55a8b82558513b8148f5e811512faa495ed449cf6276050cf68199f1421c59681591c6a05a81282ea1461429ee52f8e8a62f843834339086a9a8381442c02254351073a38fde97f465719595f52f8cc862f850cf4219c6e0db9c99429dcca3d79ce1421dce6a9a9fb941ad4c25328b82531504f26384c5331dd6292e4be341387a62f884227d84be31b5904e61a87a61b48cc647e8be290981caa3f8c0a30a931e4e092aa510927604d8e860c4ab4a02d9c95416cade297504f1b5902a1ea87469c18b922f8868241382b2402504f5c8972a5c98b825c4500b57995ea40295d540ed5e6522802256c502b9c184d289b500b2e095ed2f8cbe21e884229c0870e180a3492f8cbe240282ce4ac81c9402c2ce2f8900a1b5986a1a0a42607292764ae92a249e878e2e092ad072c7a607282712f8c6ba0b38be2407c2c25244be31b582ce1b4868209ca7060758b92134a89e89b868a1d18be254f95461ad95352f8d01e99b94c2523951e2f895f5407d48657894ba2f89515406c2c2525500b134a89d3f1c78e8254fc33a38f1e3f78e42a43a3a52f8c2129078be13efd8a21e390da491a4412a3c05200e802a0128a8d3edd9ba3f799b52a3e9b62a344b7188921e12d4f7f01c8621292ea5a3fd8a493d2c7461ad4f4733f92263a64ef3283a9f53bbc2f21854eeb2f09a0667f8fe26804eb33ac8ff63ac8fe2670447f1ee847d3b7cea29004eb36718fea66f468b2f0aa8e1a24e9b3a5878eac640fb08881c23ad8d0603e4e773f89985394c6da1884e1b5608fea5624d331f28d31384cb3e4784d3309990c28b085ea892467317c8671341cc0235ba87d340de4a3b39ead2a0e08285b489ba938a81218cb7222647eb63f88610f5c55e1fa41eb0f581e927acd3234148832ac8d011a7d25a62e469b27a8881132c69a132464b1a786490cbcfde0cb4dd71158ef1251cf4a2514d9b3149295359cc328744d4f52685ce53643530bb835134ec6da7914d33a189a95347c6de3a64d032a698f133fc78e7db4cef04c9385050c14e0368141339df762c68491331e8120d5821e9224ca733f9125328ce6291a4c9f1e395292cac9fe68845771d5857526dc77a1e094fd0a5c21228e82462b588a24048b2a41689b60a54c970b382d65614c931b68e6e33b47230bc82ee1c8938d320d63a15b83fd319c312102a03d316ce722c08f0130fce569284c3b85da40693c4b8f1a599ee32d80be48390920f04b1f0b295e92b6ca0e2829a092b2ca522a5e3c25754a870b2955d2a0e71e6cc8ac636540fb1f9a98203e4a433529ea5270c9f22704a3f3fe802127de0aa0dd9d8527bc87e00849db0b29479220c8762dc8881272c0be44a49c7828913d270d05e48189c126ce3b625e43672b58365169c5a68cd498370e9c0925bdd56702896a76143cf2b780ba0f3493f0de9c99245c2be51f4883228920921fc93627a896d214d3c28dc9162453816e8904847047a45d1e6c2be51e47873fe94911c5c71657d8ffa57e47173fb8fe657c466f3908b768e9866e9b7434b5a483490d7cb760d7464f19395f11b2c76e70546a3169868621146671e68be5195d49600895bd193d49200895b9192c6a21a4997d18dd54a8d8952d092ca8609245e73c989c5177e44688a45d3174a04a60d45d306a81860679be515dc7861e0966515ac0c24d744fb13e819e06a9bfd144d60a9fe979113ede220649ccd136c4da06781aa6fd44f393196bd0d2c34a6cd9985133c19e6fd434b0d284cd13ac2b257c44db7318192786447f097847d133db765a044cb3a48e7512ee8da52143db0b294710f3c3660edc16e44a439fa13a3b641743672dc88810d7cb7a56b433f0b294810cbcada3908b7682c43170ac96cd0b6c6a25de429b953947509bc2ca52542530b2a8d5092cb76a0f41b35b382b2560418f0b282be523410704189dd060da162819a29041c9da2a8a5ad021c0b602f959d017ea2a530404f8ee97e1004c05e000c04e000801202780868c9853a06083ca4afa3e66f28ca606c85d237e8d76063810658e942d06cc00202181820f2801214ea3e63299bca01392be37e81065dda7922d6907d041c53a057ab2e04189d1060c04e02180d337e8511021c002004809e034856e06080866e48e0e633893e28880dd060c00200480d215b809e06080868a79b92) (ReplayFast.packedGroup 6 0xc6cb6a140423f2da8b6656b41db0768b9e35d9b9d076c6d21b581d9084c2ce55041db17282129baaace61a8be2a3f84ea076932e5e9932a607978a5fb94c611f8f265db82ce6038b8a982a41a60098425f741db13a821261a8be2172aacea3fa4269ba845621f8d068d1865607695f266f9ade65882ce6289ad24388b8a982a41a4059aba7ba9a89076d86a909a6ea99881da671954266a999a6428f262bd8b721e0823e66d8b8a982a41a668a462663423f3aca935076e6ea61aa4261a087421b788e23c989b602d81da2e28bd622d885a2aa91568a0831216589ed076c0b62bd82061a088066569ac20c4859642198a200090e2437831a424823e0f083be0768cb226a49b7548900a56e8b8a982a41a573984256848e37579ad91d0c7423fa908644c4657559991a47880b616599f690688b66769cd113ac21261a8be2172aacea3fa4269ba868213a8656238930a4c397865e3977e11f974a2e048e33c8986a272aad223889b6606976a5fa82ce6028b8a982a41a5ff98425f649b726d8a627579811298cb8260195ae5d88b8a9828cee5fd49cb5d2877a359933211f49b70b388e341a94b9195cbe2172821261aa8fe13aa4269ba824e1a0887e26d865627288e22988bda2e399b12f6cfb62e3cb8a22d80b61658bd9298d86a29899b222d8f79298d86a2bd8b8e02d8a612e3c78242f8b8232d99a69069989298d9ba64388b635149cb2f885ca084a6eaab3a8fe13a887e26d86563c8a42609386821b789ca21691560c48b8e02d85963279ad66a79abe0008e966288f5e43590de4368cca42490b249197420f08cfe3ee9a7e32b9aae3618a61327cb8a22d8bdb93490a52e3c2121728be2a3f84ea21fa6ea26d865621691560c486de08186822bd921213249efa049c75272d86a42188e345588591b7c746216465761aa4261a088e261aa426093868219586de4028b8a2f5885a9348aaa455a2820c48596a04913926dd86a90982ce1a0868a1b788e3551953e54d89b62e046df19586de421951d21fc5ca35987ba11f9e2e0ba82ee637a2964d146df1a090865498b8254546571dc877a4ad95264ae847d13ad86a909a6ea093868213a86562e28bd622d827a934aad22168aaa075929a1d1a282a0486de5e897aa1ad97991b7c38202d8596429465713a91de0b393a24e7847e3ef44eb556927e4a0847e327421308486de1b484ea084850f66b962513ac2121728be21a086d213aa7c22f08b8a982a41a97da71a2168746143962258a8b8258644eb1b485ca2f884ea2f08b8a982a41a97d88b69c6885a9ff87be057850e585960e5b79612586960204c887670a450f14386560ac94c1195c2b252c94b652b89ee52e450f0ac94a513ac6d29f0422f33c8a61084c6d6084822e13a972d08bc50e084836a19597362ea8e8e21f8a4a5c98b8a982a41a97d8bd69c6970a5b996de52496fa2b3971a842a4de28e822e3b0487f2f896b2524887e1ae968d21fe5ee0b38cb65c9a41a5b94657143821219582b21a2aa962e2a60a906a5f69c695ce56895ba577812e27247430b395f9143c87e172885a1ef8fa2084836a11588062e3850e524874243e82ce2384b8f21f85ca21687be3e882120da8456201850e0b0900649590ee1d048e3440900521fc5ca21687bea6582122f886560da9676421968d195c5ca08482b20b091fa193421347485ca1a086ba47e865608488e221f968a5238a4a5cc96f65c8a64e02d8baa3a58b8a982a41a2f5a71a5c196e22b39716813903521fd1d217291fa19586821ae82122388afe46f8b8a982a41a9c68b8e0ac95ca567887e5764b8f0ac95b52bfc2ce1a248e33fd8fde2bf96fe5ca8b8a982a41a2f6a71a5c396ea27988e25c74aff3f78ff60ac912e56f8b8a982a41a9c695d2569887e5784213216836a1ef82122bf948e59c80b60b385965c88b8a98288b6057a31e7064aff0daa6162e2a60a90688b605799460219c1a0ac9205084c85a1ef87460da8ff60848afe5a1948a59b820602d8af60c484ca46b90e1084cff621687be1d1836a09182b20848aff2e2a60a22d88c305785d10a5c29692d421354e951a084a2d604aa6b1195c5ca47e86ba474836a2e38656230968a52397325bda64e02d8baa3a582ce5c88b8a982a41a2f588b69c697065b88ace6c0a04e3b048c30da82c29858b8a982a41a22da71a0219ce60ac819e56d958e576836657246571ae8f220da868219588c22bf8b8a9068bd622da71a5b7885a2b3a7fe1d19d569508b823b98cb65b64aff40e96865caa5f297b8e3a3748cb607d8afd230cf222db82ce2b9949651f946e9878a0a23046571a082c2008a5029c6885a56b87462e082b21954b8f17291fa1ae836a2f8885a1ef8b8e482968a4219671482c2c20ac836a579951e90688b616580867395207165951d2e3c85a1ef836a2e3920602d82ce4828b8a98288b60578982739520b0da9686421966d481c36a51a946e421c3124214b8f21687be0b08022940a41a0ac9532)) (q (ReplayFast.packedGroup 6 0x2198c22302804636094160478052288940221d9e85014c86650a4047036886621b8a1a8d3403707681ca30a815230281663a180da219803621b8c220158c3201480460f5845e515943a29e8fea190830285d8d825059402a61811e21d9ba67a0841e119445f07681ca0598152036886621b8c2221a8c0a3fd8fe250d945a0c0a09a4ff9412360844b0479e7d0f5c16605480da21b886a5109432512813629e830282693024fe940e2798845059d372059a22212f816643aa222176416788883d60118056059805200d81da6e981da072844a16f845e7e44657054944226e92f50f5c0da2e7a60a19586a6a1a865617683d51a9c1522d346570598b9e00d805601480460769ba6418844a16f98cd112c0da21b886a1124643036886621a8b96826945d054c65619081524a49d5e0b592a9195c64205489be4a446432f481520b29265112cbea609844a278459337e8de2722444b3778dee119441f37f9301054c152a1681da219886e3088c0a1128d822e68dfa26641530768c220148152119aab2a834153a1681da0368bb6308886a0148c0a0118d822e6a09a186841e054824e9b292c9117c45ea7e9e3512fc5924b7444b0728c22014828e12489b6112446711984be072461b0368a1a3719c89176c2be164c2d64bd44c320d8001107c0da286841d0f5cfae4f6428f1309222072424b0929662647876e644424b0928766a03424b5ad876a5a542431d4874e59e41cb07282ce092828e090a68253e42430908cb10a5cae69d8428757f88262e04243090824b53682d6072424309082c20724243090986a092424307282c2090824b4cd81c9090c3d609085da2534243090919a398824a0a1a46a0a5aad2533424307282ce0a181ca9e383d6090825a0728a0a27f926e49a94de538888653943d707283d60b394d50f5c24a3a581ca2b48b660a1877a9b189fe07282ce53981ca2d98ad23a582861dea6c628282ce09094e2537938a0728b662b48e960a1877a9b1818a0b382c2279a36249290b24908cca3e88b9a24ea9caa3a8d8651994ce0f5824e1488b0e2a7949a53c9ec21b4894e3898f4e1ad8e3218643d7a728d86a3a81ca2b48b66533926e49a85225269ec233e8d1e253973e91c94f1092d362072424307282ce090824a072424309088060728ad22d98286093907e0a594d22838bca46691a239891928d899ee535949a35387a69f842970b381c9090c1ca0b382420a3824e41f88060728ad22d982865348a0e2f2919a398a362535a6ca8c587a660a8d4e533a39a3f1428f4d481c9092c2c2519424320381cb0a181ca0908296536828e1648cb23908b7609c81d60928e8e1ad91064b987461a08cb6353884d092c1ca1648cb209082720758e3e45b91360f5828e0928b8a97da60a53e98ca4b898d5164c1ca2f494f20728bd21648f9d0f5c1ca0a38bd22bb8af253c42970af81ca0a58b8a41883d5164dd5e072425f097814278b43d72e2a28a594429709282961a983d6164987e0ad825a0728cb20928b8a090828659687ce09ea0ca61945930f582960728cb20928b8a09082b6428965a48d824e45ca92e09e43d70a586a6072824232c878a2048b810a5c29632181c90a5c24a072824253e94d61d5872a33f424b0728b8a41883d60a594da07282420a18592190965232c86a609296323a4a66e29481d6a639635092c24232c828607096361ca8f22092a16e1af949a32d828d190cbd207245930f5829674d43d70a594da07291962e28242693a3d653594d29c6a28a32794f2239910d0a5c1ca09085923c8a71a3278b76ade828e9a28bd20a182e20f594667b794f25348bae00882461dd8e925388a160a594e50f5c1ca0b8a68a2f49eca072a68a2f48f9e07282e29a283d60ac96310f5c1ca090a71a3278e42164892e2a98a9a2e282860818e92889a66e19b91fe07590d209e8b5a2d78fca3f383d61d187be132864245d83121bc949a1b4a0cd164c1ca2e28e7e9a28bd20a1987a58d802297d9871072c1caa3394ed072d4ee072859263b41cb19598e6397985a374894e53b81ca61d82860ac8dce593a4263274657397985a53b81ca61d828631898ee8d892464108a7609c8c9e0758ade195982a5264c639a08c61397d4ee61a9eb1072c1ca53b4dd38888c61373ce4297c41cb7aca8ce4d381c9186c1d61864d4735ca8a92dbcb6ea4c4cff09095fe32cc202327cc9e6369dba7579649327c2ce53a4be30bba6012f6dd7a0dda0a52e3e09e0dd9d6d298db726f883aa6c249ef7cb9d5a8e09c5d26bcef226b49cb2729d921299ebd272c49e1269da91c1d37e1c18a9d26dc53214b8dcd26ae02a88584a27ab4983894a8f9238cc02114487f64896dd1e0c16e700412b04a9b2d1d0e2ae740466b19786150d1c66a0d1a9cd1b7c78e8fc4657081aac1172c36a1a480c20c480de73d9c7a4718f8aa04962d140ce5e260817e0659dad076c5ca076885d13ac622073861511fcb0e3b743c33a88b0ea8c43bf807a1820e89d79) (ReplayFast.packedGroup 6 0x2c649bb26e81c93b0e2560724eb3115aa3d39fe6aa0724e5f115a989396c4564df4d7f35f81c9393e6260724ba32e881c919ec67a0724e4b8ad81c9077c4560774e337eb81c938ac4563964dd3115a721373c4569c74dcb115a799364e65a0724d83115a2d112bc4ae072442b10a81c910cc432072442710981c9110c4561104d6335881c9171c5c607245b316c81c935ecd7a0724d771158d81113c4561134d6f35b81c912cc4b20724713115871116bc5ae072442310881c910bc42e072497b24c8b568d48979131c4c60724d67000a16d354c3aa83a4d4f000a0e5347eab639a88028fa4a8b27ca3f22a298b133fc10a09f4cc77a99e9a3b19ea932cc5ea1854c9f52980be55340872c69c35017c0860174c678588ece8724be3000a1e11a2c68aaa5403700d8be10d1c0360d14c6300da70930dc03633140fb00d80f916ac03616a48c700d88c50cdc0360cd484300d8841145c036145458300d8581273c036273467700d867530cc0363644c2b00d8d51308c0367cc4c0b00da2652fac0363724baf00d9ac52e5c0363ec4b6700da3212d3c0364224b2300d985d0d4c0360d4426b00d82692bbc0364594ab700d9b8929ec0367ae4a4300d997528ac0364764a1700da4fd26fc03663449bb00d950926dc0368e1411b00d811926ac036911497f00da309258c036862495f00daabd253c03675148e700da895221c036393486f00da90921ac036a47486700d9219211c0363dd483f00da6e5203c036904480300da38d1ecc0368f8479700d90c518ac03618a479300d9d611e2c03645a478300da2e91dec03689a477700d8c35016c03601645db19085d91dac9365d08876352a4591d9c6aa3f0438b1299fce7da838a71943a312783a2741837272343a30e8837681847531d4849e70183a279047536fa9db20e29dbd1d3dc5273c87371269bf5195c656804846a83d4657127847a7e345ef0e39db1177c3a60de9de9172c5ca0e99d75172df5a0e39fc1162d08e162849e1299dc90efc3be17283a60ea9d11172dc927f5456b3ba90cd111c446072451f12784a676f44470a3a776124430b50b8591085c57664c96d5084c036177417b217aa4605e885e08481da2f481ca004830a1cb91b1084cbd2084844615a421307681ca2178bd219580120c2872e08481da072885e2f480121cb830a60a82160b394c5085c85e2f4830a0049156195a6321d182ce0c481da072872e102885e161982a0859b328a08126a04851e7d38c6680b90b612683a22f1903206e42172aa8ab62b1821e0859c6a4118f1238aa7665688dfe02f8a0e721456b47899f5111c1da0728f522f480121cb817b111885eab38179111c85e195880260ca6350c2c5c2195884a1d181da07285ce00484460c28cf22c3a4fa200430b17385c2195884a1d1817a07681ca0c28447111847339295e90c2ccf22ae90466a38ac628a84728a0417b1ee91562f48656212874607681ca4188b9205e828e18680021738dfa7818bc6978830a111c74e1cb99725e785ca675430b43f95b105ed0622e4827207587ba455884a0c28bd2195874607681ca39698be110a7221119b32164803a00a8aaa07f8ac22b1a2f6a988f1238e8cae15a8bc61738dfe2c882ce1cd963e05e878115ac1da072859200081da07285ce41185ee1d3872e65c99de5e799d667a869215a474f66d980e1729a81186c1da18681c9195c6561e787b22128ea61bca42a2c298511bcc1da07280021b7e6361cb901d1a9df961269e11195c79e07681ca164883e186c61a190c64211aa545190dff611d9ddd164c2a27fd9dde129a0250a8c5920a8a1e1164c49e164461b07681ca176de167e6849a83945931269ea9162e00a1269e8d12fcd76072445f9d781c9112ceb60ba82f21f9822219f441f3d0a9bd059cdfa0a341530bb897e7dd81c904dcf36a6f40db3a586dd015c0360bba5b9014cf36a8f40471269f8d00dc2020369b420598152036886e00da8ae014804601593e64f793ca4ee8e424da93b20c0a28636181350f5c76a91041370118052054816600da8ae30a8c0a3a180da219a20204da20e4038a22501413721981520598036a2b8c2a3028e8688089627ab40570b5805300d80522e68152510816604d93da03688669aa861a89181ca49d858a0154053054816600da8ae50c944204d93da30a8c0a3a186565038d6649d859a01580520368866880895e21da20e28893f9015c1520598036a2b8c2a3028e86164a149014c1520598036a2b8c2a3028e86885403701180360598052054944204d81da0728c2a3028e86308940e360811e7a9405351281da0728d4a011940d00dc05600d81da0728c2a0548c0a0598e860368c220f58a220118d82014941256b8e4226a43d701183d607681ca0598c223028d82107815221994361129411107ca0e107879656b441f0768c0a0598c22360931607243d707681ca30a815230281663a18c224ff87920118d824fb811e290405700d816650e81da07280da)))) (q (q (q (ReplayFast.packedGroup 6 0x712847a719406f01b83a6311451f3f59ef63f4446f147a475011c46e412804534adf7a347ddfa126a0c1340c6428334cdf774837277c4c878089ea6126a1dd2dbdbb26ca849a6d948c3042974521fcda25c3813259e476b7659d9211a9da11b4ce5a50689b5195c6564fc435f0d7885e076ab7a37f8dfa143464b1929e9e78f8eca7a8464b3408ec6544450f3218b6d0d7e2c69c686d2906a5f67579b422e2ab7a22d887e0d785be37f8dfa384815e3e3850e34a80be32d9c310d7c1da0d7864a16780be32d9cca7368df273784a66fc464b1b4a852143435f27986d2076835e19290b202f80ba5648bfa52d8e421da464b1b481da34f8df223080be5648bfa3908649230c1da21687461b48682379872e230a3161ef8cde1678cb67364cdf4758cdd21fe71a1b488b6ade8b8a6d09d5e8b1868290681da3478e1221f90b237c8de61cba7063504de77489d323b19d2d21fc85a1d181da5b795923908b8221f87be0ac95a521fc15e379887e1639ee1384c5be37e815e42c8de644795923909f167cf8f627d14d435a682b25534d1f757a41a34795a20ac96e5347e2c63849745337d4ba0ac9619059c1661694a9f2e18a9e5274c871649dce3b4851f1479e421269fcd2dbc592773a7363b4a46d2c8ddfa11a9dbd2a0c64278549c72a0a0828578ec685a49b73968eb24cf8441255cd2234440a70e280a5011c0467824947ad58a2605747532728d410e2c7520e88389014cb9e0148f9522fcdfe37c84910cfcc120cf489336b8e0521ac3aa6db482b0408f750cbcf920cb8f8d202cb0e97a433f307833d201c82a00047c730b8c8515ecea215e42973fa82951d9cb761d9470b3f88b6d1c1c70a1c1476f171a0151d5e77e11946cf33786cd1c5cb763f0468f3bd81d9193cd6225145e704da3a1169df7612c458339a8f8e6eb8eee34744df0768581135c5c62c844bb3708891065c562135417f255849105cc9f221d8172065817e271a25d0f6c1aa05c43d745b88be0d9d16e451916245388762dc8faa05aa2410cbcf2e26d42930a48fee2f484dd0a4cb8a4459d5e0af89da9c682be97d9d5e2e291160b29a7a497947e0a4832e3e88806949a4ee86da1f628994820d98f363cc94721d58726179a1ee51a87f69778a423358e490d9c67a3e585a237ea13d0cfc9b62008f950a4c292757825105cd12a05c83650cbc2be0b28b8a44580de0a49d5e97d94925189a7a51e96de1f185a675a8dfa37b8a26a8e9d8a5209472363872616c94690a4cb8a8a29d5e0638fe63d49d5e97d8bc20a4802208095ae193832e1a342930f68fe63d48b8a4459d5e3e8a5f62f082ca0a4871651f83d633b92420cf8cca28993c210494850f6dd5e06382be3a39d5e97d876e0f682ca51c947e1d5a8e22de84b90f6dd5e1ca83d91dbdd5e2e291163f9880a10882ca1db9052521480b1cc85a284985ba1f1d6de8bc449312484c51dbc7c68d6886a51b44df757818d12ec4ba137471f26e85b213146b72ce871d1a3c76e0ad95fe1ca9551193c76e19382b62e0868e54c432f1db8bc217a832e193c2b6193432f0cb8b820758682184464b047a8810cbc6b60cb880a44142db0b694a21929779430c37a720464b192958134ad4264fa9b25045cd2a0459469267cd7a26750bf388a44942de4226a642830a090b67de849e83150b711a847a7f347c71f190c142cd8e242c912676350b33d78f6a76150a71279dd9421d08678c81b67a45087068819e850507f0228055321c79617e4aa30ce8a262a8907e3218f2941fd07e2744aa34218aa22898bdd421ca2642189d51c5d46a5478716442486b1d88b8115fc0be15f41072898dc621a8105016c1ee0798059428dc6217290a20e883920ee9f55428c3a27189c520e39c45424d7ae28197b121ac14a2e28869422c1e607b805521ac2eea3f908a21a508f824a0020dd9d41422c1e601550872cda60941fcaa22f7506b5bb9a411b3c6ce82b494b460815e252a28613943870e192c1413c79260b5043067a8810fdc3f646a928d39dd98239d997940fd6ca3f896d540ec21609250377129f9a7e39f86235895940cca0aa0a47d71e487d5405c52e14a9e2d403d56e0b59599402cffa66c466389f869a4548f5a19841d30748059401c9aa0a74fcf32a87753f1c0026ef4c4731188ce31f91193efd0c210b8865115c7de09740871158085111c456111405311580513aec45669349831158eb9072c9820724ce71158ce51c1c4561c1403700d81c93ede6960724fb39a181c93ebd04e07244b712d81c92a3ca8e07241db07681c934cc45634c445b1158459341cd0607240fb03e81c9226c4562264d971158d953bdc4563bd489311588912c5c4562c5458316081c9344c4563444beb2fa81c9251c9460724f9f8f781c93e2eb3607241fb07e81c92c8cb220724d3b34e81c90d4c35207242f70bd81c909ac26a0724f7b82d81c93ddc45640f4f4f1159c2d3bac456a6e4ee71159b31098c4560984edf115aaf92c6c456) (ReplayFast.packedGroup 6 0xcb8a922a785b214a84760e482a22058bdd11dcdfa26b43bb2f4832e2a48a9e16c847612785460ee853638081ea14a8526423881627d41eb127846a0a0984e72d81ea0dda03914dc5b211a8df61ec881220588da14d8d5272a48db236a0360dd9cb1236c3aa0de9c71204e0fa0ea9cbd1ecc52a14988121eca08e0dd9d3d1ecc3aa430454716c849e11a85ba0378b0e33c854637887b20bb85263488a2a1fdcf02a5c87951ecc49a11a8a8201188160de9e0214d9de1151ce0214c854683f881683b46c7773837a77c457b127857a1498b8e0ea837a723457b127846a19583aa72d44772f4832e2a48a9e0e48d650f1c526a22439300085b216e8fc60e480de33c917e0de8a82149a0850e4d9d274c81ea1b1432f2f4832e310847a16c85ba1c987320e482d6603439339a91c20b5979d0cbc5b216f85ba310827207b8b6237d8dfa0cb80420ba8c2603389ee1ef8d2a0e48d761df84c223d8b210e4ea2635193921c990324ed432f2d88dfa3788df609c81e607b8a9e3108a762a485b216f85ba0e48d0234a88961ec83c61228a821838476a898b9e351832e3e48ab61fd857a1c9881614d89c671643c70f189cd1ecca7607b8d2a22587b23458e9e11dd03611d9e062a09bea2368959345cd163c44d2b2c3ab0a2af8d166a34d039d680de0338b0e38b891a29f8d5e2cc8d010e4cdfa3788df616f85ba14b8d220fea39e28a83920378b0e0cd8d171838f010e4c5260e489ee1ef9c4e2058fa6344da3e69643bb14f8dea0ee439314a85260e49ffd340ca2a0234c5b14b828d0e4df5e0e49c59310c0027fd463316f85ba5ef89fe28386325eda8ea5eb4a9f1a08a9d2fbccf292b4a9f0d38a9d2f7ce122f784a61279dc52f7d0ba7f64a9f16f85ba0b68bd22a74b6316f8a9f0a390161df494337f8f050d3c5be16e834e0bb852634882da3788df6966aab6201da8e28a8caa1e5434f37e8de237d851616c85be2a78b62aad9a8e90a834e1168d76308a49a2019e050d3cdfa2d88df66a3aab69668a9e3788d5e2e6833628a8c5a1e582722508caa07981ee0d348072a0880626188c92d8c5be16e82d92a7cdf614585b216f85ba3038c2635da5f60ba80462a085ca2019311145c5b216f85ba14582eea9188230b68489145ea46a298c421458bde37e85b22e7848a14a8d820218822012810a2fb8a9e2d88eca359849a457448b122a479310cbde14585b20a0852a8c08c42405a8a65a44c43856a1721279fc5145cbde16c851635c846d145cbde1459d5e8de85b216f85ba26b8df637e8d5a340a75a310844e14a852e9b04d033278c4214a852e0aa8aaa8ea4c9f00290b640c81e274449af11b85b11fdc9ae00245172f787f637085169d347f716f85baa29834a1fd8c9e8e2877d327c0de42d9cf5310cd0212280012fbcf8631086152f7c5be16eaa460b6447b16e85be11e4b2312e800b03790b60024adb2b6a82d1efe01e7dc839271b44bb3bcaaa111ed2d25ef43bb46a85b2378853219583ba0ea837a37943bb1ef83ba0e48c4671543bb7d3847a2c8438f0e383ba7114227370828e14a822612e4b2376783aa0de9c7d1efdf6a8048392719451f2c8851e124405f906805d147cb2247c884a147828e1ef8aa637b8bdd2c8e5f603f47bfa5081da3748fd61ef8d95271c9c63274a5b7379cca3d89ce5141c5062fb848e1269b4d1d5c75634b8d1611949c78ec9795216c0de057966a42d9c21213c4d221547bb8f5877d1dacd2e381464361a86dd142d6ee7bc906908ddb466e882366c1448b2c8847634a41af3b49f821268ecd03fc1ae03f8d2207685be1428642344898235d8c6a122464306b85be215850b03f81da38a81ae212902906bc0fe34881da34481ad141c9c62fb41af06b80fe34881da2608d7631a884e122c68e35341af03f8d220768d1221681da03f81ae2c682561ee97461bc9bd906bc1da03f8d2235d8c6a296825a40a87ba5d19bda0008f5e407418b04795b903fc5a603f81da09c85ce37e9e0606281ae068848a6fb418b0629e0503fc1da190850616f8de21738dfa1a9ab7a78180122f1846a11d85c213f850a76c876a53d80fe6238459141c1da3b485be1414ed313d84763b345077d881da1908de237e86a6ade9e0614180122f186ee6454ecf13d9e0211a9dc53b2db5a6d58b61271db161209b0d192c9c6192849a4988eca80a8ed28064ecb3b38eca8074f33844849a7ea4d4f18586fa7d047bb07687a61ee8e29102c40a78046a791986a611d8f312a0c6422a09f9a1268d4d3ccc46a775420f08399b53cbd80e1cb979d3bdc2ce4064d1b35d8b923464e4b01191ba39283a611a8d29392ce4a11d8b220ee9be9392cd2a0ee9c49098ceba098412b04a966e04c9701062c18a06887692c8cb2278e4e138009e6e126a199236c8da2349e79379dc8e71f847a71c45ef2e285ee5d14da388b917a26a4d432e6a60617be7060958441177c38e7da45cb17285de126847634a838e7d345df2c885de17b4c47)) (q (ReplayFast.packedGroup 6 0x3978eb2042843e8d9830910fcfda0e442630128492002881e10d9a4a0c2828e098877d012c28e124800a207843601284421be9a4a1fb404b2078492002828e10d804a10f8eb28d987ba0c2443f012828e042881e10d81c26238309012c04a124800a0a3884e10f8efe6928492002828e3bf881e10d87ef0c293f61df443f0a38492002881e10f87f21fb828e124800a226484f1be965e3bf482388d9a81207c492002828e207844204297460a38492002881e3978efe30785923e380021b7986a78b884a7d0449f2db849e1299b0d207c28e124800a6c4880609f881e89b884a185481f1be884d017c466173805d204cc962c79a55201cb3e2d4825a26d44371248436006c01a3c144371b586da0e8401b33c8cce33d880622f801a3c28492002858a96985920008bc60a384921858cb210d84423cbaa9e029401b22f88062048cf233d801a382800a0a384eaaa791e6185481337a8491006ccf23338cf6382800a0d6a42a20780a60068bfa2598589201c856201401b3e3801a42c97ee28197dd201ccf60e884910ecc13236389c10e3c38e0ec47f717184011ecc00a99e43b371883b276d9c510ecc3aa0ec47a77419cfa25a9bf5178ceae17882c51dadd668488fe63fc95e91d7ca4aaa6474b34b8c351c3cdae28aa6fe1dd46c784a8e7517cc6c21e585f218541af38a81ad0d7c44e3898d824cf41071da8465017c1da0d7805e22d810517ec5fa1dd46a71168d761e28da63f2436f0db9ffd195df528a8972918cd86e8b945bf35a89bd16ed38e1cb93e116cc7a61c3457f15fa95a5c4457f0b082b2575457b02d8b41151e60603f436f823836e84b45430b382d652a453f2ab8a463f3453b2619a250e3dc620e9838d14ccd9e6498cea67245270f783a1146db7e581451735c80fd143ce1a55f44f70968b9a2e544b381790023fe972511ee2b2100447726a8a150fec00a22443c7219867d0e8c00a4bf43931d19c3e1d742b712ca52e12441af06b84f50a0c2ee119423b3cc9e2507ad0b60a4804f013a3ba02d95a5060c392078414f5f58a0a5f341074bc8c46127846a72d401f2908d75002c01e2e2818214a800a9768aa607a8bcd002c01e060810614b852a2e29d5e97d85b216e800a0a4ab32047814e27c970e0ac95d1053c3a2445994a037a3ba6fe9bfe2059c09002c01e0608106149852e14a85322e29d5e97d85b216f85ba08e911600280de42d8dfa1d482b6047814e0a043a31d48dfa769423b00781820418b8a97d85be16e911608e42b7688812e5af423b27980de424823a15f89fa688423b68289f268341830078b8a757a5f616c85be16e828e37d8dfa90a91160119e0608e90920608cb6997423b16c85ba16f801e0a38dfa90a823a1f88b8a4459e06757a5f60a4ab3228195a60ad96e908ec6e2208401f0078749053dc061279be9007c24e08e852e0a385b2093823a150852e2a0800206b814e14e83a216f8df63788dfa01186a678186321728fa600787e2344401f16f85ba00782d21b843a316c83a21d2824e08ec23a903801d0e8c52e2a080020de854206b437b20580010a0de6a7709e4e77b9e567988dfa37f8fa6773837a5f24227803849a7a541eb37e822616c401f0079d5e07a4077371814e277401f007828207a401f0e8801e3038c022ff85be2aa8ac601d83c650b8ce21e58f010f1c59216c40772b18ac22aa80760e8801e16c85be16e8df637e8c6e35aa5629e180de50b86e20b683be7448c9ea7fa82501dc00216c859200085b237d8de28758076879428388a85428a041eb1d2ab7a16f85ba0a086e237f8dfa07a801e16c85be0f18a3297d8c762e2a71a1528bde8d283490f1c01e3038c022ff87950a0ca3237f8dfa0078c0e3008bfe16c85be16e83c60a085261e5850ea9d80de42843c737e85b216f85ba25082da11b42833038c022ff82821e582d907ac52a0f181ea0a3434f1e58f0507ac3a200785b216f8dfaaad834eade942e07a8d650f1c5be16e86e21d28b0a29b852a0a343a3977801d0e4c9f228289866ab8fee6ad432f2828a0640c9a7e3fb9a850a8c7261cc93ad01dde6a2a09ff614b85260188c4a7c69902821401f16e85be00782da1b8851601d41eb833846a7f5407726b8dfa37885b216f848a14b83fa3488d7697d942e85f9e4a05d9efd007c5b216e8a9e2a4832e2f482a211e83a20e484760078df633c80de07a401f16c849e11a801e378853e195837a80e401f16c849a11a85be16e851a14e801e01d857a37e89deac28b2101dc5b216e80de0f180922c38dfa01d80cd146c0460de9de111dc5b216f85ba0bb853214b852611d8df637e8d2228a853600284baa78973a1468d7514dcb0e1fd4477149852a14c85b2126849e16f85baa2a86c65f48cf23be90b60379d7e42c9d868dd908d0e8c5b216e8d6611a8d1e14c852611d853638089a60e845370bb8df63488806966447b0a88bd211e42a32f485ba0a882d60eec2ca52f42a30cb85b20ee8dfaa2283ba37e8bd2) (ReplayFast.packedGroup 6 0x97d80fe09f82620969c420d7401b0a380fe97da8760124013215801a011804aab7804e00481da01f85921d782b21a2404f0068046a8e8049011c01a029892e2c2805d006c0fe97d804aa29804a21587a21e7807e217801203f81da1738df6006863e35080463929bca172401b01288561e880fe0768d42176401321785ce217816a03f8d5e37e8df605e8aba076801a39c804a08a909e95eaab63028de2395877673583568a4a8122b380126a3a432254851638e86aeab7a7c20ef885609c81d6407857e3d98a5e45890ae013806e3bda64901bc1da1d3901e1d18fe298e812a170852258f9c0e70c806e70a404f15e8fe2013422b05a80fe3578dfa37d817a01282f20ba82ee16c838e9f0417b6a380de2c383362468042905416b012aadea8e81da006a57a164828e4278b16000849e11b8a9209c901e9f08f620e28cde08a88de12685de77340d73c18f123a88795029c1da215885e14a85ed01fc51e1ea8049006cf0637d8019014c6b69c1404b01485a601280fe076807e2c6405301280fe2e681da0148cfe2c6405318685ce01280fe09480520298afe01280a61b5885600080d603f8b9a0029f1d035c04a03f825219081d9029c04a03f82529a086f1014c00201280fe09481da3cb80521cb939e029856a3578df61b583360378e49029d39e000804a03f825207682e20ae80a616f80fd029c84a11c8692122405301280fe094800201280fe076aace9838471012c0521b58a920124053217800a21580a675c805207682720358afe00092222f186de1628ee622f8aaa2b18d15035c0a60009d7207687c21b740a716481d9014ca9202986d6012c28e06381da014816a01240a703581da0a6858205e885e173800a47184429d680120298f2d05ec466002817a21542bb66d872e65c429b2a4828e0768262217800a014816b3608169035ea3603587ae1ae8179035c7ae2a481da098828e3608052035868d094cd720a341cf144a7de14641c75eb97b25ee869a5ed41bf3cea33906cc08a653828d068c2823828e062538a35063c00a124417360e8e8505acefe035ceb21109c420429839015c16a0af816a2e2911675789da75780562e2911605aa9562ee81726ef800a035815e74c9f1a02e811505ce12616884c505ac0562e291169d39d5ea55851e97d8bc2003a90613c8d4a2de81a2849818e00896c25ae817205a418f1479d5e2f4a5f62f080560c58299015dd5e2f4851e01581b2147a9567578b8a4458056003a74ea41a5f613c8f5a063947655d956e41591523329742a2e418f147a9567578056063a8f5068c00a1718859063c00e757a74ea55851e2e29116015a90697d84f23d689f20ac96ba02e818e2bd851e1ec87e232b96828cba29aa2d418f14796ba13c966a44a816b9c696c5035c4e603785c61c4828d015e74e7578bd20638ffa094402f2e1a99d003c02e003a1da37ba1be0689e5d00be11a0679e5d003dfea05a800e00b8056749808a12481be0a340570ea839a0dd80d500bc49205a81ce0a38056120802d015cc8a31f805500bc00e00b8dfe872402f0719d267fa98f641e918a312816a0a38102073800e2f88a2697d8a3232fa1e205688d600b802686ba43687741cf3168169071c28e05a808a00381bf14b994e2898be1003c16a361832a749800e12483de0a3808a14b994e2f88a1e037400f05a9fea858800e0e583a60dc80d78468057872a32681e400f09ca16205a832a749808a7fa807213ba1ca0039066015846611183e603583a224482b9015c32a749807205a808a071805681e81be073a14e18b837e846831e42083068bb82e50dfc08a01c83e6033400f13ba1ca0ca9d2605aa32a00381c681e8072858816a13a860a853837e8a583e6846400f8bfa32a05aa0de11984468c983e681e83a200344eb02284ea14944ef86f9fea32b8c4a31f830641e918a32e8cbe31984ee87743077fa83060189e5d149c0560a344ef22e88ce3e0a1ad111c5ce13b416b7c384924698dfe7faa1ca05a836a0ea9d262f88a32037416b797816a12484460f284ef22d8be1111dfea8728c4a7978062111416b05a9d25123c8ba3e0448317b8be1111c4ee81e443f1f5844d10dcde23f2423b9ca823a120848e77243e325585a50decab214f430b0de9039053c9660538a0e5f9427769482ce5604263098804a20784920e8800a0a38b8a09d88be0f88bce1c1861509dc28e124800a0129d5e0c28752164843677382763218ec61bf430b3968102372894509dc436207804a3e3843e2f7830a2e29116757828e124800a6c48806396812615d85261398276192844602589e28c7430b1648f6212988160c29a5d15dc04a7578492002828e10d85760c286ff2a8a31d15dc4a2463443f098804a0a386fe5d1430b77385929c58ec64298cc5098c04a124800a0a3881e3738eb20989d5e5084263124800a0a38efe300804a39787520bb881e2f789be757824a15d8aa221f404b0a38492002881e10d804a2f782623738442))) (q (q (ReplayFast.packedGroup 6 0x4be817902bc05a1e040570ce8999003c1a201580d200380ae22f9dce164800228c817a2359e521289fdd02bc0d207181a201580ae164811600041a306881c637d81c6068805637e80ad068c1a20034057034800e01581a36fe84a27154057034828e08481c6034822a04280566d081160688b0628c892a3268e01068c1a200a807aa63844108ac52e1ed421300080d216441eb01e8271034c0d207141cf2498179071c1c67329bfa1219c55071c1aa23f41a394ea436098416fa70802a3dd411737d805637f841297d800a05b85c633e826205ea51e02e9b4275781160579f062349f0105be41a07a4143050a30e67c41433fb900267e40737b9816e78d40530148142073827201c81e6169907e054803a30a8045050c33201440a335b81a1014c0a20ad85d261b8256073815209c81e607b8602183814212485a689e882a36883064fd80520e5a50e07183f633389b9071c3820ee4103124a21216940a313681ce011810209c868207b81e61748152050864a0288491040c2721a081ee079821217481ce08a81c6027805242281020288465071c1ce07183ba0649b95071c2b6073827207981ee08a821261b81c67329c7616986fa0c18826730808218b82ce13a42b7073804508ac5d20548142011405309c809e0d5908a1978051071c5d23ec810339785a5028c27207b8b3207981f608485d209581ce05485a6040908a156809e028809a89e86faa1d861631a81c642f86760b684d9071c5a6174855a89e86fa1858c6a3488d3e2a4815208a8bea1e58a2a0e28cce11f8caa31883f60eb8d8620b81c5084c5a609c81ee17481ce05481020848045095d88e1b58d91073c8b65d18256054827201697462d486d60968b8a2ec8b5e0ad85a61249d5e17483223ca855a13e83463018c6a31791aa0738bd270f83967d0434705497461b580261698b520968b8a2ec8b5e0ad85d215684fa3ca9d5e0c8849209582722f585aa2a9834a0d186020f146d709685430958ce50eec5420ee85a102bc92202b81791b4c8d605e40c703181790d1e8fe0d143030c081791b1c8a605e4537a9e8179115c24ea828455017ccf26998e9e2c3933a0178e6e14d8c1230842770fa8395004c01209d41c700481c51aec0122b644f300484f106fc01206f46b700486c514cc01214c45430048541143c012143439300483911acc0124e6418300481810cbc0120cb44bb00484b9142c01214243f700483f50b6c0120b646af004a9051a6c01240f42170048215092c012092468f00487211a2c012325434b0048349073c0120734637004863519cc0124a3465b00487e9078c012078464b0048dd5190c0122e9463f0048659186c0124084083004808115cc01215c45f70048c1917bc01223245eb0049395177c0121d645cf0048769172c01250845c3004942d16fc01264a45bb004a3d116cc0124ef45a300497bd162c0124c4458300493d10e8c0120e8457f004928915ec0125af45770049a2515ac0124ed454b0049575151c0125b0453f0049a3514ec01255e452b0049a41149c0124f145230049a55147c012697451b0049571145c0125604513004958513bc01255f44eb004952d138c012562449f00494a9126c012552448b00499c9120c0124e3447700487f911cc012649446f0049505111c0125b3443f00496c9109c0125b143e700496950e9c0125b4439b00494750e5c0121b8438b00487fd0dfc01269443770049a590dcc01265e435f3a38e422dd8f1e2dfa4b10c2cb9a0c28b5a981430b06b8d7a26841af9818b3e2d48b462d7810a06b85a60968edd06bc492042c10a002a6062d184e227988060ca410b002810a981a5f635780122d18b522d78b3e3ba85da093825a0c287fa06b410b04282ee942a60697d85da000825a0a8410b042a6062d7835e31b8d5e1e484350d7c10a002a6062d78b462d48b3e1388dee3f486d20a3410b12481529818c6e35785a62d78b462d48b3e3ba810a370843d0a8c0120a885b90d4c012335886e200942d0cdc01220441eb00481e90cac166781431f24881790c5cb5625e8f9604784bd035c6da035430709987ca42542fb1d58dda33042e717189ba11942e31f9822217186be10086722d3426b1f986c2203417b004817a757826a40342bb1cc961d05ec26a1e681790a6c292130426b0b28179076c22220e81d908ac22a17a86c21c08c3e09a835108acfbe2fc41db1f782fa19c871d05ec012076817a0b3956d076c012757a65d074ccf61b687f5029c7d2a6d87d20968f7a3ed8e4e2d585f6a8280a611d417b0049a120b2959905ac0120f486e104ec6da93e412b2608c6a346a9a9041c42616940ff1de81d1029c13a109a261021c0125d3976e1ca975101fc01214e8a0a2ca406f3588105017da6636c8da61e5404f0b187da1d29f35012c54a31d4047004877d006c6b2416401300680460048b9e076804a2308085011c0460128013096801207685468b18261011c01a9c6892e2a68b8a2f4851e2ec81da) (ReplayFast.packedGroup 6 0x130804a1a28521012c046012803203580020218582122872e0378396171849235b89be04085d1021c03202140df1f88eb658e80fa0ff8dbe37881960a3405f00c83a60178445030c03214484ee3fd8515012c032035804a37080c20f78de20e5a75a0708e360a340c301280021248dde0cd8f5e09c860e421404b035803201280de05a83ea0f78e0605485a605384e60358032012816a0f783ea38180de030810d05ac032035839658e8045043c15205a8d6e26f817e35887920438fca3ce894d05fc3d2590416b38a85a5037c032035800a1f8a57e05482760e587b238380de03286b1037c4e628d8ce635e404b36f80de05a82760e583de054a6da38185a61398d22053a57e2cb8ce606f8d6e012871d053cd221148f7635b904d037cdbe1f886be58e80de252a089043ce0e23e88c5030c5b601140873fd8011017cff610f404b22c88c500cc0321b6805203598a60028dea37b8de2035863200c86da3998db236f8da60128a761b080020a382ee1148f2a043805e1e5802aaa7849605e888e31d8aee17580c2021814e7ca9cee04c80ba52d40c305e80be27b90b2030404b29d86da1b0a57e4de841e096805e3698db20148272981822a1e58962378804900cc4c200c40c305e8a0e2084033035817e3a7904605e840e00081a201082ea0a88eeea79858215f852638e81d6990916e44d80c200c858a9d9838d030ccae33d858a030965616c8e7e15a8a0221841a3035817e068895e2588dda3708755068c0d663e8f0639b834e3698c2105fc41e4de8db23a78da61f1862a0d341271c9873267d40d713080d61ad82620e281a218f85c200085223d781ba05f8cae33c8cf6333817a19c859602f83ee17790ca17b81260e89ce22968e5629e4127170817e33c817a33d867202f800209885223d78cae03586b604983ee17790ca39f85ed05fc1ba049800209885223d885c203586b63a981a218f85ce202817a05f80ba3c18f122c081e61ae85729479d4e7528dfa734859606c8671079c5c205f9a8e04982620e28a1a24ea49a9e4834d06ec0d61ad85c21b085c203586b63a9904603785c203586b63a990461398a2e85e827207b81e6182888506cc5c203586b628b8b02177812605e800209885223d78f62068863e1638e7e41085ed05fc5c203586c21ad412703586b617086c2049aace011412717080d61ad8ea6411817a17b82aa0fb85dd035c262068863e13080d614f813206c40d717081a218f82620e2817e08b800217182323a5878e13085223d580d60498cf61b69a8e0bd85de3d78f6280185ee047a88205e8a2232941b3035800205f822e171826213085220bd85de17081a21738ade0818a3a1b68f5608c8e962ea863e3638e9a270924617b901206b88a22fb8179049c6da3618dee0d28fba329853e492817a12e8132456a42d035c5c208b800205f85c609884c20e281a218f83ca09080d60d2853e06c813227240d708b817e0f2824202c800217182621308522170aaf23958cf632488821b69a8e0bd85de2a4872e1228f5e3d58f6208c85860e281a218f8e0203589e630484f617b81ba0498132a98853d06ec11e91581ba05e902e4e28e623a6853d090c5c208b8cf6000817e171826213085221b69a8e08c838a068863e3788dfa0358d5e92685ee0ec853d035ccf60359cd62eb42330dd87326b6422f19c8262068863e17080020bd85de1738ade0ac824208b833a62890d620d8336332aace08c8f662958872863857108bc26208b423309881a218f8002148853e3d58f4505fc62609881a218f85c23af80020bd85de05f88321638596148837619c8f5e1e38cf61b68d3a3048c7a0f092d60668cc205e8492169a48602ca4ca1398e0e35e845218489e617b85721be88620b79ff905fc26205f822f130837505fc33a068863e0bd85de1898262170800220d85223d98f5608b867233d86da330817e14f8d8e3a6a1064908cca1738232416422f0da805105fc5c219c8cf6383800209885223d882f617781a218f8ebe08b8a1a05e857205f85ee84da13aa208d8a04782de7e9434b36a8db62eb433b098833a00042f729d85c10aac262068863e148837614f8d8e19842431958241068c1a2098c2ce17341a30d281a2170800a0e282f60aa8e0635b826201442ab0eb82f6068842a0e2834a170800a15585621578dba0d38bae1e586c219ca1ea0aa90f20db838676642f700281a20bd80510ebc1a20028422169438b51185823f9944d0d2c5c233d834700280510cecf5e092c4c214841a317083220bb818e348833a3178df20928d76068844d0cec00a0ce83220638d220bb85c22eb80510cec3220638a920028dba1168e0e264850661ba7063b7432300285a50adc5221cb8489098c6daabc9a8e395870e34883f9092cc5e3338229084c4921698d220548cf608442431a683a5084c2122eb422b1e58a2a17e42171b68611084c6daa7441c70d6865219a41a32e681ae91f4117045821609241171b2824209240d3)) (q (ReplayFast.packedGroup 6 0x73c9c520879ca21cd84ad087c1e20878df6740421f7149cf211a9bf603cc062312a3da7149bf641d902603c81e274480022e28dfa0b98a0673f417708b828e7149d060789cf26fd806274480022e18f96a87800a8f19c1e05d9cfe37ba7ea74241e31339cc5073c1f629f40e30739d5e00080e288a821e0bca68e01640e309382a60ce800a75781ceab3a22a0878ac22aa824e056827e2e4816600a80020cf80ce07881fa0a38df6038433f17685c50cec5a6073e22a087908a78b40e303881cd099c18206f82650bcc2f20bba9b609a86f60ce86ee1baa0bd0cec2f20bba9b609a913e1bd40e300082fe0388a064614337171849102bc5ae02b8e523958842211a9d10cbc9b23dc42431f3826903ec24209a408702185ca03e432b05281790c5ca0e03842fb2aa8ac207942f72818a0e15d42df3148f6a8be98ad0a4c1d638e862109ac26a0b7829275782b20f942e704585350b7c2ca0a4426b0a482ce09a42b72dda4e10a8c18209d429312682a21268bc2757829297d947255a95522f482325588a3e55942af23581cd0aac89e8ff86c50a8c2d609a428ba48a66d09dc1be1b181e509bccae432818109aca86122424b1b385a61248d2209289b9099c1421b18179078c17aa3b81e1098c6c627542532b583d5012c9f2012405f01784ed092cc2e17c403f011803d04eccf604e42471128269090c0463b04233011845d08bc04612f422b22e8b11089c8ba222420f22e889507ec8ba223417b24a8179079c91a05e41e32478179077ca1205e41bf288817906ec90605e41b32428179068c8fa05e419723c8179064ccfa05e418333c8179032c0ca05e417f334817905cccda05e416b2408179053c8ae05e414b22a8179050cb0e05e41371cc800d038c0e275a41331ef8bda0ea893d04bcaae2d241273f7835d045ca3205e410f0118679042c9f23b640fb79c996e7c94047011802e0064047011832a61b80f9040c22687140fb2559099038e206235a1f5011c0462798b9e35c810a00289963968251011c04605e8a06283802e1ae82be88896f1037c7260034047888a38a01140c379d9c027a289221b440bb74e861d02bc42a16940a333d800a62a84222e881fa358a9d208a402f757ab7a028802e02b829209b82be02bc0ae028a41a8da8afa05e9d5e6d080ba03080d70ac8549030c12e415915245082b214e88762dc912a0648fa902ec17a0e684260f3854502beb7a028802e757a5f602b402f00b8dde0ab40af13c8292acc40a3080a41a05e8bd27579b4297d80a202e80ae5249482523885252140af02e817a0af853a15280ae25d40bb24584f102bc17a14686ae14e854a14583664f040a3906a5f605e8bd27579b4202e82b20b2844615e83a615184260eda371021c392045405f57a872a557404f14e82ce14a403339a8f8e12f8032abd83a100ccf8e12f801b6f68003000a85a006401f0e88051000c01a0008d563cd80320788b9e4708136a8e825a3e28e3a31a8d3e3568a92625801e142811ea20817a22a8cd272b8f160f8860a0028dfa118891a2a681dd00cc01a179800300680020138032942805e1c988e60bb856a1608a0a0ca405f0068032239939e12090024e940330178032021801a0138b9e97785820cf80a2113801a4888d720608329028e31a00640870068b9ea3e801a013805e17a8b9e6be850a28e80320dd8baa3c9a5de160833e2908db622c89ea0788b72021843e09180a216e811e113a8fe02b814a186847610240a3006890e278832e24ca52a0c54087888801900cc032017c04e0008726050404f38c8019012c936363ab0e04c988900cc2ce143401b006804e3ff804a00c8011013c04a00c84c2147404b0068ff61a2401b1308002013803e006805e03585820128dc2038a36e2cb8b663aa8f3e35f80a1012c0d60178002013803e0068086160824e030804aa048356009803a401404b00c837e035805e000804e00f801a021837203086421a5808216f804a165a041030c04e000803e00c801a34180d60178086160824e0128bba0be80c20fc8cd60d48fca3aa87927d082e634d8171030c002013803e00c852212280d6017801a021837216f8772341837e3a48f5e093804a0c3865a0308af613290d247f8ee232baa523059f428f08e85021c7e203e403f04982b5006c05e01280d6171801a3209fb5006c4c200c85c6190800a000804e017824e01280d60df85220dc80823d88f663d78696021803e07581f614a80c22ba820602d801900fe31200f40870028c163ce8eaa0d68436818403f18485fe00f8356819a9aa818405f130805e0ac80c1013c032037804e12c843d013c24a0358eba3d0826621e87da26f8d6e07085e20408032013864201280023d88086824a06220586960df410300c804e19080d695f85be0708312021820d013c4c203780d6070a57e01285820178eba1db804d021d00a0dc404b03784c202180d601286e6017868e3ae84d5037c28a011408700c80d601281c20e5404b) (ReplayFast.packedGroup 6 0x57795ba05d914221d811e25c95422c993a9058c016058802e0bf8ac60508cf663c4163005802e0bf81422798cf600c8a761b6906e048413f37e8591048c0ea902806a0178062144853a2b4870903fc0160178ae20008a0e08f8bca4678cca146853a5d08292913406b01a8062138857e03f810f050818202840ff005800201780621468a0a138806a29d853a9e3919a45380ea0b4846e913a3ee075854a901a275028ce9e3c08d163958e6e30e406b03a824e8f0801601780621468b6a0008a0a1458ae62f291a2464919e1388232144853a8cfa94a075806a13a8e92678a3a61278682171a846124406b01884e28f580e9018c2d6017c01603a802e00092a613b95b2018803257a810e54e806a57b82d2065951a017859a84980a252f83128219bca4ce9d3202f8141028c0163a7802e00c85c632486a60ae406b005802e043953a56c806200c95ea2de84ee0008be63c79242299816201a800a03f94be028866634f84c503fc01601a800200b806200c95ea3c784ee56c810e54e8be64908a660589252444876203a86a201780a501ac016000802e018803257a8f1e13b95b2043953a2f99242299816249190da33287622de92a603a951a16680da5718a7657580fe52f8cf61b68d3a17183f23308c7a22c834204f805a394821612d8e3a47d97427e8a12e01a9f4903fc7620c4868647a863a07fa28294da8fe175814601680fd043c0ea093a9c6005802e018803257a80ea09195ee3c795b24a980021d187de5468a8a5718222086a282a3f8c61018c06200b95e613b80ea093a56e8f5874657ba2228f095ea0a195d5018c02e01895ea2e7906203a406300b95e619680ea093810e1d1812201895ee2e08a95048c02e579953a3a4865a13b80ea0938ac9043c02e579953a3a4865a13b80ea038810e294a332575410f00b95e654e8e9219684ee03a80020488b92575a3a647f81ce043412308780e9043ce622f995ed028c02e00c805e02840f30b5851903ac02e03a82d60b08399035c3da84c40a31b680a1026c0f236f81b201881220708099000c0022f480d60a6810e0009d5e094949652382321e142530b280d704380d60008b8a0b99d5e0e68af29c68bd2005857a1098b7221d82522958e3aa1585f5043c2b20af8002096810e144425b00082be09684e23f78bd2145425b00580d60008b8a0b982be14690564548cca08c8bd214485164f0a71a14e410f61b810d035c25a0009b4203582be096c0027579b42151829a5c382322f4970a3fe9705024c4020fc8092ace409f0ba809e0d8856e779878a70f402310f8016000802215d420f05082a1008c0220df41af1538321053d856033814e0794017005820d015c2b210f401700581ae015421f09380e209e420f005830a267409b026826900fc6e600f40a3028826907cc6e647b405f1b9805d07acbea09a41e30c18269029c0a609a41df1b98531073c5b609a41c71938269070ca8e09a41bb34c826906cceba09a419f1b98635065d23a09a41877cd826905dcc8e09a41733e6826905ad89609a415f9c08269056c1c209a415772b826904cd1b609a41233d08269026d89e3ab809a056407301c819e0619dad005c1220058d7aac141230488dfa97d800216441232e6a6069c18541015cb9a015411710b826903dc08eace4017019801604540f30b18269019c0ee01983360ee40ef26381ce09c406703b836a000801606e819606c816a0d1836a01940ef00581ba06c800204c40eb52282be13b40670ef8a620199bde21a9b05019c06671a40e7089807b35b8491005c07a0058492021cc6e039407b0058dfa002808603a807a0a340eb021800a37e80160a380e62e480e9021c01662581ea07e4017021898a3eb800a37b85c639f800209f8b5e096824e615801503acc0294540870218c6e26380e70c981f20894087021848e09c408706390e60a38b8aa3ea706a3f8452300820d01ec1fa089802a23840631f6826900dd3f609a40170578085001c74e0789c5200d9ca20019d0637d9bf603c9d01001c03672881e21d385c60029cf20059d0e7148c563da8d0e88e82de47291ce36680068bfa2da106a3ce1b986ee73d806271e838e13f8dea7424063185865e0718c167d0403773c80167439c52315874e07884ae7419bf63da80620b7a3da2fd8d0a41c9d0a8d08dea1d08e45005dcf20879d0600584a66fd401709c82f241d9026419a3560a99ca27149bf601882ee05d9aee6b980ee31c807a29a848e3c5860a2549cea04880e600580ea70780f61b984321058e163a180360508a2a05281720ca873a30c81de05540f70a99ca26fd9c5201882f241d902603b8f16254812203a9c1e0879d060cf9cf103bc1d60bc9076448902641c90f6419a3560a99ca27149bf6018821e7418e3a73c9ae26ba9cfa1e98c4e10e812200580f603b80ea707860a73a833a1b9833f3ca9d0a9fa9d110cec4161cf8e1e3db881a4d242f37149bf6018821ea069d050a9c21e101828d087c1e2))))) (q (q (ReplayFast.packedGroup 6 0x5800a014803a00b806e168806614a8576a15852200480020dd807261580620df804239087663a392ce25a9ead01cc012014803a00b806e16880b6019852aa1585220008072507837d01cc00a0188072020408b004805200e802e0154083005803a00b8052019852a15d8876004806e16880b6a15852200090b235b8226755401f0298471002c08a007805200e802e01b85a200483721a480b616082b2a3f843e0938086001800a0a78c2a2aa81caa3e8112134897e137400b004805200e802e01b85a2a3f82b210f80861608002020800a09785660e0408300b805200e801201b85a202d8002020a812726408b014803a00b806e16880120dc869202d80220e580063df8087ad2a4d6033401f01b801d01cc05200e802e01b85a216783a200480b60009856739406f00e802e0148012015803a00b8052019852aa1585220048002abc837e390806e11c807217180868f5809a0dc865a1dc82063a4a22699b91fe07590d202e4087005802e00e80520dfa8fe01b8472a158522019852a39085760008376852a62a33b81b606a853e8839d8e051ab3a06f4073005803aa15802e0148522019852a39080122b785760008d4a01c83763c7a95e1c54073005803aa15802e014852215d8d4a019852a000a3d606c8372196803e082406f005803aa15802e0148522019852a39085760048002a34837288991fe4808e62299806e4b6a84e073837501bc02e014803aa3483721608002a3f80a67eca3620dd406b00e802e0158011019c1f62e4803a00b805223aa3f6008406305081823c3405f005803a00b800211c85760dd8a8a14f40530b38011010c03a004802e16886aa0df403b0b2801100ac13a05086da33d85c662a809212485a608481ea00a81f1009ccf61b085c662a8249006c5c61af8479004c026017801a005803a2e7822e01180122b3802601a805e03a824e00b80023a38062146857e2da8a0a9c3919a4538e62013804211b810a1c6854a05c816a04c81c638e8e7a08a811a0c6a34606f817e36d9cd60b68e0e0f2831d00ec05e02a801601a803a3a380122b38aaa01780ea018851a282a40a1c2403b009805e006c2d61454013005802601a805e03a802e004803a08f8aea006919e332827207580e21d1805208b8b9e018851a14e85162828a5e0a58e3a05c405300691a2464802e0098aea32b806a01780020b5851214e8516390a571010cb9e08b806a03a800200280fa0188282010404f2e7aa0900ee42603a401303a824e8f0806a03a8002006919a398803a2e7806215f801211b80fa010c4560674013005805e018851a2828026145853a00e80ea0938b9ea82801a466914e08f801201a80021c6810a05c854a38e8e7a4daa34609d403b01782d6006919e3328026144853a145a92238f401b005802e0098aea017823e00081022f24013005805e01a802608b8012080800234f823e00b8aea2798bca4678a660b5851214e85163c7aa05004c0123a28abe2b1822e017801a0798a0e9398121006c01601780122af801a03a824e00e401b00580c20218179004e8fe005805e004801a0308202a70401b00480ea2ef800237e80ee0068272140873a4228165006caae6c19bd60ab9bdd004c016004801a2e481f63a0869e29c401ba3f801662180ea2ef8012377805237e802e054801a01b8d6e010804d014c01600bab3a0bf80f6022812d010c2760688041013c0ce6f4837a023404300b801a05480ea010a6fe1c781062918c31010c5a60009fca01c4013005a8fe03a824e004803b8f09885004c03a3838d86939822e34f802601a805e00b82d6004804e049851100ec016080a9c205380de171402702580520cc805203a802600e80420228c29014c066025805102ac2d6144406700580960e8800a00b805e03a8bbe02f806603c8142060826605e8ac22af8aae02a80fe27b8a0a27f95a903fc2d612740f3005805e29d823e0008a0e2b8822607e8bca39ba2ba4668e62002802e00c806a00086c2018851211ba46a13a40bf29d800a025805e00080fe2798dfa03c896e04d919a45382d601a846e127810a02f81be1524137017802e00082d69e3804d03cc01603c805d03fc016025805e00080fe0608df62839d6a50a80be52c40ff01780c300083160c74097005802e00c805e33d809604f81621718a761b6816e0c78a0e03f80c204d818905bc01605885c629d800a00085da05b8591058c19a04fc09603a80de04f80af171815233d86da02b83f206b80e104fc09603785c633d813e06986da024413f03a809603785c603181620548cf609385a61249fca04f82fa0a7413f005813d058c016054820e124813f20f9885037c01601780de08e810328280f1037c00200285da3968102005805e2828a0e27f95aa1b18f4d025c02e025801a000813d025c0de06980ea093816206f80de171827e2cd8152ace8096022834a27840df0748016017816206f8ae2279802e00c806a03a800229d86da08f80fe2f28136037919e) (ReplayFast.packedGroup 5 0xf801e01f853e94489360e792020cba2263c681e20dc403f005803a00b85760118522352811e0028e3aa20820214a401f005803a00b800e008857601185223528b7a0028e3a00081be1b180760078f72a138f1e0dd81863968301007c01600b803a11c858e00380220df85760118522352811e0028e3a004800248b923246490aa889837206e803e12a400f00e802e011852229d852a0078f1e0038375007c01600e802e15d80461488d4a0028e3a047a8820048ade2de80023dc82b648d8872452820e417853d003c01600e802e15d80461488d4a0028e3a0478a7614aa882050800602c826e16080a1001c01600e802e15d800a38e8012000800600c85222de801e352811e003803e29d852aa20826601f853e24d832e3c782b20dd819610f401f001800a39c801600e802e14a800600c852200783763c7858215d800a38e80120008e6e39581d216880b609b806e019a8fe8d19d56018887636b8266034805e3268746077815d01bc01200e802e0938055019c01600e802e15d800a38e852a001801207485a202d826e39b8a921608002a82a3466c19d56018887634980d20528795018c01600e802e15d800a38e800600481d216880b609b8e5639b801e0dd85820009d56762887609980d214f814a36389ba00dc3fa11c401f005800600e802e160857600280120008a7639b8e56074852a85d862a168a4f230880b62ce8b5ea82a346755887605280d1006e3c214a400700e802e001852a9098021001c01600e802e0df85760028e3a004800200183763a3801a0078372196a5f262481d6055401f005803a00b8022093837e004857600080060dd8e8e006804e293800a39ea3462e78af61608e3a04c84560778f26a30805e490924633291925d08ed606f8cae0c7401b005802e00e837e004857600080060dd8a4e008824e2ef800a148801e00d8682010805208d801a04a8d4a6f340530758f4a038403700e802e00880060dd8522007837e7838b81007c01600b803a0df801215d8002008800a38e8372196a5f22e087161e38d4a00740070058a4e00e802e008837e15d800a004823223b852201483721968036168839602d800500dc00a38e8002004a22647f90d23a492ce21c92028d78206064831e279a94a1718f9e100830e18184ca19180361ba866d014c03a00b80220df82221f983fe056805216882e200f800d014ceb600280120da80b61aa8006181867e53da29e027855231a8465002c00a022a3d6)) (q (ReplayFast.packedGroup 4 0x8837e160806200f83760868052318a97e098402700786c606f803a00b8002008824e004837e2bd80060028e3a07b804e032a97e14880422748302361a6fa0dd4003005801e001800a29d8e6e000a5960834003005806a00e802e29d852a00c8522003800615d800a38e8002615974200980ae00a91620dc84723288375007c03a00b801201580160118d3e00e802e14f85760078522019837600d837e33b818e11c4037005802e00e80660dd805a0118d3e14f858215d800a0008e6e395818201783720368035017c03a00b853e007852201983763c7800e09086c23a981da077805d019c03a00b853e00785220168582043806300e802e080852a0dfa3d600fc03a00b80020dc865a0a2401f005800e00e802e15d800208c803e0dd80a604c801e11c4047011805b0808016003800661585c600b82fe00e853e01f857614a80e6035404b6238521011c03a00b8012080852a01a8ade0038006160800a38e8002a3f8086888827217180c614881d6169805a9248f22045403f005803a00b858215d800a38e801200082322e780320dd837e3a3a5f201283721158471007c0da0dc400f005803a00b85760028e3a0048002011811e1488b7a352800e0df8022) (ReplayFast.packedGroup 2 0x120b3803a00b8002008824e0068016293801200b803a000837e2bd80220078bb6003800602c85760028e3a00982f6615974208a85c645b807a09591363a185220aa8a46388a3ca00f402700e802e0008022093804a009801e06f803a00b8002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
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
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z639:=zl 12 0 [13,14,8,4,28] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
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
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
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
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3178:=zu 61 0 [53,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  intro h8 h16 h70 h76 h78 h82 h90 h94 h120 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32665 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 63 0 [59,47,31] (by decide)),(R (zp false [17,30,53] [] 0 0 (by decide)) u82 82),bk1.1.1.1.1.2.1⟩,⟨(R Z1041 u82 82),(zp true [35,61] [32] 0 1 (by decide)),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1624,(zp true [19,38,61] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 5 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1162,(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),Z1162,Z1162⟩,⟨Z1874,(zp true [22,26,31] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2678,(zp false [3,27,51] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 59 1 (by decide)),(R (zp false [33,57,63] [] 0 0 (by decide)) u128 128),bk43.1.1.1.1.1⟩,⟨(R u90 Z1336 90),(zp true [14,19,22] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2060,(zp true [28,59,62] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R (R u120 Z2887 120) u128 128),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z906,(zp true [14,62] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1507,(zp true [14,38,47] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,63] [40] 0 0 (by decide)) u128 128),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3099 u128 128),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 11 2 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1089,(zp true [47,59] [32] 0 1 (by decide)),Z1089,Z1089⟩,⟨(R u16 Z1645 16),(zp true [21,22,62] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.2.2.1.1,(zp false [3,9,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z343,(zb 37 1 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),Z343⟩,⟨Z1182,(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),Z1182,Z1182⟩,⟨bk109.1.1.2.1.2,(zp true [22,38,47] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2742,(zp false [3,30,53] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨Z618,(zb 62 1 (by decide)),Z618,Z618⟩,⟨Z1383,(zp true [14,21,37] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [31,41,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2958,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2958,Z2958⟩⟩,⟨⟨Z972,(zp true [21,35] [16] 1 0 (by decide)),Z972,Z972⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [19,21,31] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [6,63] [40] 0 0 (by decide)) u128 128),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [6,53,63] [] 0 0 (by decide)) u128 128),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 18 1 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨Z1106,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z1106,Z1106⟩,⟨Z1756,(zp true [21,31,35] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,18,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u8 Z360 8),(zb 42 3 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u128 128),(R u8 Z360 8)⟩,⟨Z1199,(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),Z1199,Z1199⟩,⟨Z1970,(zp true [26,31,61] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨Z2785,(zp false [3,53,57] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1413,(zp true [14,26,31] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.1.2.2.2.1.2,(zp true [35,47,61] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u90 Z2992 90),(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z995,(zp true [26,47] [32] 0 1 (by decide)),Z995,Z995⟩,⟨Z1587,(zp true [19,26,47] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk109.2.1.2.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3184,(R (zp false [17,20,30] [] 0 0 (by decide)) u82 82),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z161,(zb 24 0 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z161⟩,⟨(R (R (R Z1146 u70 70) u82 82) u94 94),(R (zp true [11,19,59] [] 0 0 (by decide)) u76 76),(R (R (R Z1146 u70 70) u82 82) u94 94),(R (R (R Z1146 u70 70) u82 82) u94 94)⟩,⟨Z1841,(zp true [21,37,59] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2652,(zp false [3,23,24] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 51 2 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.2⟩,⟨Z1238,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1238,Z1238⟩,⟨Z2020,(zp true [26,59,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u120 Z2822 120),(R (R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u82 82) u94 94),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [14,21] [16] 1 0 (by decide)),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u90 Z1443 90),(zp true [14,31,38] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk107.1.2.1.2.2.1,(zp true [41,47,61] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3057,(zp false [6,18,23] [] 0 0 (by decide)),Z3057,Z3057⟩⟩,⟨⟨Z1014,(zp true [31,38] [32] 0 1 (by decide)),Z1014,Z1014⟩,⟨Z1608,(zp true [19,31,59] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨Z2435,(R (R (zp false [29,63] [46] 0 0 (by decide)) u94 94) u128 128),Z2435,Z2435⟩,⟨Z3252,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u82 82) u94 94),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 0 3 (by decide)),(R (zp false [17,51,53] [] 0 0 (by decide)) u82 82),bk1.1.1.2.1.2.2⟩,⟨Z1064,(zp true [37,59] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨(R u16 Z1628 16),(zp true [19,47,62] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,6,18] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R Z244 u70 70),(zb 31 5 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z244 u70 70)⟩,⟨Z1166,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z1166,Z1166⟩,⟨Z1879,(zp true [22,28,31] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk49.2.2.1.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u128 128),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 59 4 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u128 128),bk43.1.1.1.2.2.1⟩,⟨(R (R u90 (R Z1354 u82 82) 90) u94 94),(zp true [14,19,37] [] 0 0 (by decide)),(R (R u90 (R Z1354 u82 82) 90) u94 94),(R (R u90 (R Z1354 u82 82) 90) u94 94)⟩,⟨Z2076,(zp true [31,35,47] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R (R u120 Z2892 120) u128 128),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z941,(zp true [19,31] [16] 1 0 (by decide)),Z941,Z941⟩,⟨(R Z1514 u94 94),(zp true [14,41,47] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2294 u76 76),(R (R (zp false [5,17] [46] 0 1 (by decide)) u70 70) u82 82),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3103 u128 128),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 14 0 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1094,(zp true [47,62] [32] 0 1 (by decide)),Z1094,Z1094⟩,⟨(R (R Z1673 u94 94) u128 128),(zp true [21,26,38] [] 0 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u82 82),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z347 u72 72),(zb 38 1 (by decide)),(R (R (zp false [24,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z347 u72 72)⟩,⟨Z1186,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z1186,Z1186⟩,⟨Z1943,(zp true [22,41,47] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2757 u56 56),(zp false [3,33,57] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zb 62 5 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1391,(zp true [14,21,59] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2175,(zp true [31,47,59] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2975,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z982,(zp true [21,59] [16] 1 0 (by decide)),Z982,Z982⟩,⟨Z1575,(zp true [19,22,31] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [17,23] [46] 0 1 (by decide)) u82 82),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3158,(R (zp false [17,18,23] [] 0 0 (by decide)) u82 82),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 19 3 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1110,(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),Z1110,Z1110⟩,⟨Z1780,(zp true [21,31,47] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.2.1.1,(zp false [3,18,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(zb 44 4 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1206,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1206,Z1206⟩,⟨Z1983,(zp true [26,37,38] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R Z2808 u56 56),(R (R (zp false [5,6,17] [] 0 0 (by decide)) u70 70) u82 82),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1421,(zp true [14,26,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk43.2.1.1.2.1.2,(zp true [37,38,47] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z999,(zp true [28,35] [16] 1 0 (by decide)),Z999,Z999⟩,⟨Z1591,(zp true [19,28,31] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [23,54] [46] 0 1 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (zp false [17,20,53] [] 0 0 (by decide)) u82 82),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zb 26 0 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R (R Z189 u72 72) u76 76)⟩,⟨Z1150,(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),Z1150,Z1150⟩,⟨Z1850,(zp true [21,38,59] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u120 Z2660 120),(zp false [3,23,33] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z455,(zb 53 4 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z455⟩,⟨(R Z1248 u72 72),(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2043,(zp true [28,31,62] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2833,(R (R (zp false [5,17,53] [] 0 0 (by decide)) u70 70) u82 82),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z796 16),(zp true [14,26] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u90 Z1450 90),(zp true [14,31,61] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk43.2.1.2.1.2.2,(zp true [47,59,61] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3070,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3070,Z3070⟩⟩,⟨⟨Z1023,(zp true [31,47] [16] 1 0 (by decide)),Z1023,Z1023⟩,⟨Z1612,(zp true [19,35,41] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R Z2483 u80 80),(R (zp false [30,63] [46] 0 1 (by decide)) u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3261 u128 128),(R (zp false [17,27,57] [] 0 0 (by decide)) u82 82),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 5 2 (by decide)),(R (zp false [17,53,57] [] 0 0 (by decide)) u82 82),(R u1 Z18 1)⟩,⟨Z1070,(zp true [38,47] [32] 0 1 (by decide)),Z1070,Z1070⟩,⟨Z1632,(zp true [21,22,31] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zb 33 4 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R Z272 u14 14)⟩,⟨Z1173,(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),Z1173,Z1173⟩,⟨Z1886,(zp true [22,31,38] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 61 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R u90 (R Z1359 u82 82) 90) u94 94),(zp true [14,19,59] [] 0 0 (by decide)),(R (R u90 (R Z1359 u82 82) 90) u94 94),(R (R u90 (R Z1359 u82 82) 90) u94 94)⟩,⟨(R u120 Z2081 120),(zp true [31,37,38] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z959,(zp true [19,59] [16] 1 0 (by decide)),Z959,Z959⟩,⟨Z1518,(zp true [14,47,59] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [6,30,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 14 4 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1098,(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),Z1098,Z1098⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [21,26,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,17,51] [] 0 0 (by decide)) u82 82),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z351 u72 72),(zb 41 0 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R Z351 u72 72)⟩,⟨Z1190,(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),Z1190,Z1190⟩,⟨Z1956,(zp true [22,59,61] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 Z2764 120),(zp false [3,39,54] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1398,(zp true [14,22,28] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨Z2179,(zp true [31,59,62] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z2983,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2983,Z2983⟩⟩,⟨⟨Z986,(zp true [21,62] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1579,(zp true [19,22,41] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 Z2328 109),(R (R (zp false [17,29] [46] 0 1 (by decide)) u82 82) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3173,(R (zp false [17,18,39] [] 0 0 (by decide)) u82 82),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 20 3 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1114,(R (zp true [11,19,26] [] 0 0 (by decide)) u76 76),Z1114,Z1114⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,35,37] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(zb 47 2 (by decide)),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u128 128),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u8 Z1215 8),(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1993 u70 70),(zp true [26,38,61] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2812 u56 56),(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1431,(zp true [14,28,38] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.1.2.2.2.1.2,(zp true [37,47,61] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u70 70) u128 128),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z1003,(zp true [28,47] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1600,(zp true [19,28,59] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [27,63] [40] 1 0 (by decide)) u128 128),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3211,(R (zp false [17,23,30] [] 0 0 (by decide)) u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(zb 26 4 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R (R Z193 u72 72) u76 76)⟩,⟨Z1154,(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),Z1154,Z1154⟩,⟨Z1858,(zp true [21,41,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u120 Z2665 120),(zp false [3,23,57] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 54 3 (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u94 94) u128 128),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1278 u26 26),(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2048,(zp true [28,37,61] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u120 Z2870 120),(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,35] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1464 u76 76),(zp true [14,35,59] [] 0 0 (by decide)),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,27] [40] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3076,(zp false [6,23,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z1033,(zp true [31,61] [16] 1 0 (by decide)),Z1033,Z1033⟩,⟨Z1616,(zp true [19,35,62] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [51,63] [46] 0 1 (by decide)) u128 128),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3267,(R (R (zp false [17,29,39] [] 0 0 (by decide)) u82 82) u94 94),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 7 4 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨Z1077,(zp true [41,47] [32] 0 1 (by decide)),Z1077,Z1077⟩,⟨Z1640,(zp true [21,22,41] [] 0 0 (by decide)),Z1640,Z1640⟩,⟨bk113.1.1.1.1.1,(zp false [3,6,51] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R u8 Z310 8),(zb 35 2 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),(R u8 Z310 8)⟩,⟨Z1178,(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),Z1178,Z1178⟩,⟨Z1890,(zp true [22,31,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z577 16),(zb 61 3 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1365,(zp true [14,21,26] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u120 Z2092 120),(zp true [31,37,62] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z968,(zp true [19,62] [16] 1 0 (by decide)),Z968,Z968⟩,⟨Z1534,(zp true [14,59,62] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [5,63] [40] 1 0 (by decide)) u70 70) u128 128),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [6,33,63] [] 0 0 (by decide)) u128 128),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 17 3 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨Z1102,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z1102,Z1102⟩,⟨Z1731,(zp true [21,28,37] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.1.1.1,(zp false [3,18,20] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u8 Z356 8),(zb 41 4 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),(R u8 Z356 8)⟩,⟨Z1194,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1194,Z1194⟩,⟨Z1965,(zp true [26,28,47] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u120 Z2774 120),(zp false [3,51,54] [] 0 0 (by decide)),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (zp true [11,22] [16] 1 0 (by decide)) u76 76),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1409,(zp true [14,22,59] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨Z2203,(zp true [35,37,61] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R u90 Z2988 90),(R (R (zp false [5,30,63] [] 0 0 (by decide)) u70 70) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z991,(zp true [22,47] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1583,(zp true [19,22,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [17,63] [46] 0 1 (by decide)) u82 82) u128 128),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3179,(R (R (zp false [17,18,63] [] 0 0 (by decide)) u82 82) u128 128),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z141,(zb 22 3 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),Z141⟩,⟨(R (R (R Z1142 u70 70) u82 82) u94 94),(R (zp true [11,19,37] [] 0 0 (by decide)) u76 76),(R (R (R Z1142 u70 70) u82 82) u94 94),(R (R (R Z1142 u70 70) u82 82) u94 94)⟩,⟨bk107.1.1.2.2.2.2,(zp true [21,35,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2643,(zp false [3,20,51] [] 0 0 (by decide)),Z2643,Z2643⟩⟩,⟨⟨(R u8 Z372 8),(zb 48 1 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u8 Z372 8)⟩,⟨(R u120 Z1231 120),(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2006,(zp true [26,47,59] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 Z2818 120),(R (R (zp false [5,17,18] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1435 u26 26),(zp true [14,28,61] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk107.1.2.2.1.2.2,(zp true [38,47,61] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [6,17,18] [] 0 0 (by decide)) u82 82),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z1007,(zp true [31,35] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z1604,(zp true [19,31,37] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3235,(R (zp false [17,23,53] [] 0 0 (by decide)) u82 82),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(zb 29 2 (by decide)),(R (zp false [20,30,63] [] 0 0 (by decide)) u128 128),bk1.2.2.1.1.2.2⟩,⟨Z1158,(R (zp true [11,21,59] [] 0 0 (by decide)) u76 76),Z1158,Z1158⟩,⟨Z1864,(zp true [21,59,61] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R u120 Z2671 120),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u78 Z503 78),(zb 57 1 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨(R u90 Z1284 90),(R (zp true [11,59,61] [] 0 0 (by decide)) u76 76),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2053 8),(zp true [28,47,59] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 Z2878 120),(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,47] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1471,(zp true [14,37,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3087,(zp false [6,27,39] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨(R Z1037 u82 82),(zp true [35,38] [32] 0 1 (by decide)),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1620,(zp true [19,37,62] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3274,(R (R (zp false [17,29,57] [] 0 0 (by decide)) u82 82) u94 94),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (zl 63 0 [62,61,55,47,31] (by decide)) u56 56),(R (zp false [17,39,51] [] 0 0 (by decide)) u82 82),bk1.1.1.1.2.1⟩,⟨Z1042,(zp true [35,62] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1625,(zp true [19,41,47] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 31 0 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1163,(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),Z1163,Z1163⟩,⟨Z1875,(zp true [22,26,47] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2681,(zp false [3,27,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 59 2 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u128 128),bk43.1.1.1.1.2.2⟩,⟨(R u90 Z1337 90),(zp true [14,19,28] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2062 8),(zp true [28,61,62] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z907 u26 26),(zp true [19,22] [16] 1 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1509,(zp true [14,38,59] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,63] [40] 1 0 (by decide)) u128 128),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z3100 u128 128),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 11 4 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.1⟩,⟨Z1090,(zp true [47,61] [16] 1 0 (by decide)),Z1090,Z1090⟩,⟨Z1647,(zp true [21,26,31] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,17,18] [] 0 0 (by decide)) u82 82),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z344,(zb 37 3 (by decide)),(R (zp false [23,54,63] [] 0 0 (by decide)) u128 128),Z344⟩,⟨Z1183,(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),Z1183,Z1183⟩,⟨bk109.1.1.2.2.2.2,(zp true [22,38,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2751,(R (zp false [3,30,63] [] 0 0 (by decide)) u128 128),Z2751,Z2751⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zb 62 2 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1384,(zp true [14,21,38] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [31,41,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2968 u26 26),(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z979,(zp true [21,38] [16] 1 0 (by decide)),Z979,Z979⟩,⟨Z1572,(zp true [19,21,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.1.1.2,(R (zp false [9,63] [40] 1 0 (by decide)) u128 128),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [6,57,63] [] 0 0 (by decide)) u128 128),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 18 2 (by decide)),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk1.2.1.1.2.1.2⟩,⟨Z1107,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1107,Z1107⟩,⟨Z1769,(zp true [21,31,37] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.2.1.1.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 44 0 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1201,(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),Z1201,Z1201⟩,⟨Z1972,(zp true [26,31,62] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2787,(R (zp false [3,53,63] [] 0 0 (by decide)) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (zp true [11,31] [16] 0 0 (by decide)) u76 76),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1418,(zp true [14,26,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.1.1.1,(zp true [35,47,62] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2993,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u70 70) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z996,(zp true [26,61] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1588,(zp true [19,26,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.2.2.1.1.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3189,(R (zp false [17,20,33] [] 0 0 (by decide)) u82 82),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z177,(zb 24 1 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),Z177⟩,⟨(R (R (R Z1147 u70 70) u82 82) u94 94),(R (zp true [11,19,61] [] 0 0 (by decide)) u76 76),(R (R (R Z1147 u70 70) u82 82) u94 94),(R (R (R Z1147 u70 70) u82 82) u94 94)⟩,⟨Z1843,(zp true [21,37,61] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨(R Z2653 u56 56),(zp false [3,23,27] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨bk1.2.2.2.1.2.2,(zb 51 5 (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u94 94) u128 128),bk1.2.2.2.1.2.2⟩,⟨(R u120 Z1240 120),(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2021,(zp true [26,61,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u120 Z2823 120),(R (R (zp false [5,17,30] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u16 Z787 16),(zp true [14,21] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1444,(zp true [14,31,41] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk107.2.1.1.2.1.2,(zp true [41,47,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3063,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩,⟨⟨Z1020,(zp true [31,41] [16] 1 0 (by decide)),Z1020,Z1020⟩,⟨Z1609,(zp true [19,31,61] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨(R u16 Z2455 16),(R (R (zp false [29,63] [46] 0 1 (by decide)) u94 94) u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3255,(R (zp false [17,27,30] [] 0 0 (by decide)) u82 82),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 10 (by decide)),(R (zp false [17,51,54] [] 0 0 (by decide)) u82 82),bk1.1.1.2.2.2.1⟩,⟨Z1065,(zp true [37,61] [32] 0 1 (by decide)),Z1065,Z1065⟩,⟨Z1629,(zp true [19,59,61] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk113.1.1.2.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u8 Z251 8),(m.conC 11 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u8 Z251 8)⟩,⟨Z1167,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z1167,Z1167⟩,⟨Z1882,(zp true [22,28,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 59 5 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u128 128),bk107.1.1.2.1.1⟩,⟨(R (R u90 (R Z1355 u82 82) 90) u94 94),(zp true [14,19,38] [] 0 0 (by decide)),(R (R u90 (R Z1355 u82 82) 90) u94 94),(R (R u90 (R Z1355 u82 82) 90) u94 94)⟩,⟨Z2077,(zp true [31,35,59] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2893,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u70 70) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z954,(zp true [19,38] [32] 0 1 (by decide)),Z954,Z954⟩,⟨(R Z1515 u94 94),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R Z3104 u128 128),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 14 1 (by decide)),(R (zp false [18,23,63] [] 0 0 (by decide)) u128 128),bk65.1.2.1.1.1⟩,⟨Z1095,(zp true [59,61] [32] 0 1 (by decide)),Z1095,Z1095⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(zp true [21,26,41] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [3,17,29] [] 0 0 (by decide)) u82 82) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z348 u72 72),(zb 38 2 (by decide)),(R (zp false [24,30,63] [] 0 0 (by decide)) u128 128),(R Z348 u72 72)⟩,⟨Z1187,(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),Z1187,Z1187⟩,⟨Z1949,(zp true [22,47,59] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2759,(R (zp false [3,33,63] [] 0 0 (by decide)) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zb 63 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1394,(zp true [14,21,61] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2176,(zp true [31,47,61] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R u90 Z2976 90),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z983,(zp true [21,59] [32] 0 1 (by decide)),Z983,Z983⟩,⟨Z1576,(zp true [19,22,35] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.1.2.1.2.1,(R (zp false [17,27] [40] 1 0 (by decide)) u82 82),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3162,(R (zp false [17,18,27] [] 0 0 (by decide)) u82 82),Z3162,Z3162⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 20 0 (by decide)),(R (zp false [18,30,63] [] 0 0 (by decide)) u128 128),bk65.2.1.2.1.2.1⟩,⟨Z1111,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z1111,Z1111⟩,⟨Z1781,(zp true [21,31,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,18,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u8 Z365 8),(m.conC 4 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R u8 Z365 8)⟩,⟨(R u8 Z1207 8),(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1990,(zp true [26,37,47] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R Z2809 u56 56),(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z750,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),Z750,Z750⟩,⟨Z1422,(zp true [14,28,31] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨(R u43 Z2225 43),(zp true [37,41,47] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u70 70) u128 128),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z1000,(zp true [28,37] [16] 1 0 (by decide)),Z1000,Z1000⟩,⟨Z1592,(zp true [19,28,35] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk109.2.1.2.1.2,(R (zp false [23,63] [46] 0 1 (by decide)) u128 128),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨(R (R Z3208 u94 94) u128 128),(R (zp false [17,20,54] [] 0 0 (by decide)) u82 82),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(zb 26 1 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z190 u72 72)⟩,⟨Z1151,(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨Z1853,(zp true [21,38,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2661 120),(zp false [3,23,39] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z459,(zb 54 0 (by decide)),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u94 94) u128 128),Z459⟩,⟨Z1254,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1254,Z1254⟩,⟨Z2044,(zp true [28,35,47] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2839,(R (R (zp false [5,17,54] [] 0 0 (by decide)) u70 70) u82 82),Z2839,Z2839⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(zp true [14,28] [32] 0 1 (by decide)),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u90 Z1452 90),(zp true [14,31,62] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.2.1.2.1.2.1,(zp true [47,59,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3073,(zp false [6,20,57] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z1024,(zp true [31,47] [32] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1613,(zp true [19,35,47] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R (R Z2484 u80 80) u128 128),(R (zp false [33,63] [40] 1 0 (by decide)) u128 128),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨(R Z3262 u128 128),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u82 82) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 5 4 (by decide)),(R (R (zp false [17,53,63] [] 0 0 (by decide)) u82 82) u128 128),bk65.1.1.1.1.2.1⟩,⟨Z1071,(zp true [38,59] [32] 0 1 (by decide)),Z1071,Z1071⟩,⟨(R u16 Z1637 16),(zp true [21,22,35] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,6,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z300,(zb 33 5 (by decide)),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z300⟩,⟨Z1175,(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),Z1175,Z1175⟩,⟨Z1887,(zp true [22,31,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 61 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1360,(zp true [14,19,61] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u120 Z2083 120),(zp true [31,37,47] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z960,(zp true [19,59] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1521,(zp true [14,47,61] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [6,30,63] [] 0 0 (by decide)) u128 128),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 17 0 (by decide)),(zp false [18,27,57] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1099,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z1099,Z1099⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [21,26,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,17,53] [] 0 0 (by decide)) u82 82),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z352,(zb 41 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z352⟩,⟨Z1191,(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),Z1191,Z1191⟩,⟨Z1959,(zp true [22,59,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u120 Z2771 120),(zp false [3,39,57] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,19] [32] 0 1 (by decide)) u76 76),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1400,(zp true [14,22,31] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨Z2195,(zp true [31,61,62] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨Z2984,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),Z2984,Z2984⟩⟩,⟨⟨Z988,(zp true [22,31] [16] 1 0 (by decide)),Z988,Z988⟩,⟨Z1580,(zp true [19,22,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [17,53] [40] 1 0 (by decide)) u82 82),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3174,(R (zp false [17,18,51] [] 0 0 (by decide)) u82 82),Z3174,Z3174⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 20 5 (by decide)),(R (zp false [18,51,63] [] 0 0 (by decide)) u128 128),bk65.2.1.1.1.2.1⟩,⟨Z1115,(R (zp true [11,19,28] [] 0 0 (by decide)) u76 76),Z1115,Z1115⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,35,38] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u8 Z369 8),(zb 47 4 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u8 Z369 8)⟩,⟨(R u8 Z1218 8),(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z1994 u70 70),(zp true [26,41,47] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2815 120),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1432,(zp true [14,28,41] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.1.1.1,(zp true [37,47,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z1004,(zp true [28,59] [16] 1 0 (by decide)),Z1004,Z1004⟩,⟨Z1601,(zp true [19,28,61] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [27,63] [46] 0 1 (by decide)) u128 128),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3220,(R (zp false [17,23,33] [] 0 0 (by decide)) u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z194,(zb 27 1 (by decide)),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z194⟩,⟨Z1155,(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),Z1155,Z1155⟩,⟨Z1859,(zp true [21,47,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u120 Z2666 120),(R (zp false [3,23,63] [] 0 0 (by decide)) u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(m.conC 3 (by decide)),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u94 94) u128 128),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1279 u26 26),(R (zp true [11,47,59] [] 0 0 (by decide)) u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2049,(zp true [28,38,47] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u120 Z2872 120),(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,37] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1466,(zp true [14,35,61] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,27] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3077,(R (zp false [6,23,63] [] 0 0 (by decide)) u128 128),Z3077,Z3077⟩⟩,⟨⟨Z1034,(zp true [31,61] [32] 0 1 (by decide)),Z1034,Z1034⟩,⟨Z1617,(zp true [19,37,47] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3268,(R (R (zp false [17,29,51] [] 0 0 (by decide)) u82 82) u94 94),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 9 3 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1078,(zp true [41,59] [32] 0 1 (by decide)),Z1078,Z1078⟩,⟨(R u16 Z1641 16),(zp true [21,22,47] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2521 113),(zp false [3,6,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z320,(zb 35 3 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),Z320⟩,⟨Z1179,(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),Z1179,Z1179⟩,⟨bk45.1.1.2.2.1,(zp true [22,37,38] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z579,(zb 61 4 (by decide)),Z579,Z579⟩,⟨Z1371,(zp true [14,21,28] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R Z2097 u72 72),(zp true [31,38,47] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2942,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z969,(zp true [21,26] [16] 1 0 (by decide)),Z969,Z969⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [14,61,62] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.1.2.2.2.1,(zp false [6,23] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk109.2.2.1.2.2.2,(zp false [6,39,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 17 4 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z1103,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z1103,Z1103⟩,⟨Z1742,(zp true [21,28,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R Z2574 u82 82),(zp false [3,18,23] [] 0 0 (by decide)),(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩,⟨⟨(R u8 Z357 8),(zb 41 5 (by decide)),(R (zp false [27,30,63] [] 0 0 (by decide)) u128 128),(R u8 Z357 8)⟩,⟨Z1195,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1195,Z1195⟩,⟨Z1966,(zp true [26,28,62] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u120 Z2775 120),(zp false [3,51,57] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1410,(zp true [14,22,61] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2204,(zp true [35,38,47] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2989,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),Z2989,Z2989⟩⟩,⟨⟨Z992,(zp true [22,62] [16] 1 0 (by decide)),Z992,Z992⟩,⟨Z1584,(zp true [19,26,28] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.2.1.2.2.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3180,(R (zp false [17,20,23] [] 0 0 (by decide)) u82 82),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 22 4 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),(R u8 Z158 8)⟩,⟨(R (R Z1143 u82 82) u94 94),(R (zp true [11,19,38] [] 0 0 (by decide)) u76 76),(R (R Z1143 u82 82) u94 94),(R (R Z1143 u82 82) u94 94)⟩,⟨bk107.1.1.2.2.2.1,(zp true [21,35,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2648,(zp false [3,20,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 48 2 (by decide)),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u94 94) u128 128),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1232,(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),Z1232,Z1232⟩,⟨Z2012,(zp true [26,47,61] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨(R u120 Z2819 120),(R (R (zp false [5,17,20] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,62] [16] 1 0 (by decide)) u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1439 u26 26),(zp true [14,28,62] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk107.1.2.2.1.1,(zp true [38,47,62] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [6,17,29] [] 0 0 (by decide)) u82 82) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z1008,(zp true [31,37] [16] 1 0 (by decide)),Z1008,Z1008⟩,⟨Z1605,(zp true [19,31,38] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3236,(R (zp false [17,23,57] [] 0 0 (by decide)) u82 82),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.1,(zb 29 3 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk1.2.2.1.2.1.1⟩,⟨Z1159,(R (zp true [11,21,61] [] 0 0 (by decide)) u76 76),Z1159,Z1159⟩,⟨Z1866,(zp true [21,59,62] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u120 Z2672 120),(zp false [3,27,30] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zb 57 3 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u128 128),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1286 90),(R (zp true [11,59,62] [] 0 0 (by decide)) u76 76),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2054,(zp true [28,47,61] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u120 Z2879 120),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z899,(zp true [14,47] [32] 0 1 (by decide)),Z899,Z899⟩,⟨Z1477,(zp true [14,37,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3092,(zp false [6,27,53] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R Z1038 u82 82),(zp true [35,41] [32] 0 1 (by decide)),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1621,(zp true [19,38,41] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3276,(R (R (R (zp false [17,29,63] [] 0 0 (by decide)) u82 82) u94 94) u128 128),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(m.conC 0 (by decide)),(R (zp false [17,39,53] [] 0 0 (by decide)) u82 82),bk1.1.1.1.2.2.1⟩,⟨Z1044,(zp true [37,41] [32] 0 1 (by decide)),Z1044,Z1044⟩,⟨Z1626,(zp true [19,47,59] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u70 70) u128 128),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 31 1 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u128 128),bk65.2.1.2.2.2.2⟩,⟨Z1164,(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),Z1164,Z1164⟩,⟨Z1876,(zp true [22,26,61] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,27,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk43.1.1.2.1.1,(m.conC 8 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u128 128),bk43.1.1.2.1.1⟩,⟨(R u90 Z1343 90),(zp true [14,19,31] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2064 8),(zp true [31,35,37] [] 0 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R u120 Z2890 120) u128 128),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z908 u26 26),(zp true [19,26] [16] 1 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1510,(zp true [14,38,61] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [3,63] [46] 0 1 (by decide)) u128 128),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R Z3101 u128 128),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 5 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1091,(zp true [47,61] [32] 0 1 (by decide)),Z1091,Z1091⟩,⟨Z1656,(zp true [21,26,35] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,17,20] [] 0 0 (by decide)) u82 82),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z345,(zb 37 4 (by decide)),(R (zp false [23,57,63] [] 0 0 (by decide)) u128 128),Z345⟩,⟨Z1184,(R (zp true [11,28,31] [] 0 0 (by decide)) u76 76),Z1184,Z1184⟩,⟨bk109.1.1.2.2.2.1,(zp true [22,38,61] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2754,(zp false [3,33,39] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R Z639 u14 14),(zb 62 3 (by decide)),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1385,(zp true [14,21,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [31,41,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z2971 u26 26),(R (R (zp false [5,27,63] [] 0 0 (by decide)) u70 70) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z980,(zp true [21,47] [16] 1 0 (by decide)),Z980,Z980⟩,⟨Z1573,(zp true [19,22,26] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [17,20] [40] 1 0 (by decide)) u82 82),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [9,23,30] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 18 3 (by decide)),(zp false [18,30,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1108,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),Z1108,Z1108⟩,⟨Z1778,(zp true [21,31,38] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zb 44 1 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u128 128),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1203,(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),Z1203,Z1203⟩,⟨Z1980,(zp true [26,35,41] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨Z2805,(R (zp false [3,54,63] [] 0 0 (by decide)) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z724,(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),Z724,Z724⟩,⟨Z1419,(zp true [14,26,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.1.2.1.2.2.2,(zp true [35,59,61] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2999,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z2999,Z2999⟩⟩,⟨⟨Z997,(zp true [26,62] [32] 0 1 (by decide)),Z997,Z997⟩,⟨Z1589,(zp true [19,26,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3205 u128 128),(R (zp false [17,20,39] [] 0 0 (by decide)) u82 82),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z183,(zb 24 2 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),Z183⟩,⟨Z1148,(R (zp true [11,19,62] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨Z1847,(zp true [21,37,62] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R Z2654 u56 56),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 53 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.1⟩,⟨(R u120 Z1242 120),(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2022,(zp true [28,31,47] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2828,(R (R (zp false [5,17,39] [] 0 0 (by decide)) u70 70) u82 82),Z2828,Z2828⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(zp true [14,22] [32] 0 1 (by decide)),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1446,(zp true [14,31,47] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨(R u107 Z2241 107),(zp true [41,59,62] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3065,(zp false [6,18,30] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z1021,(zp true [31,41] [32] 0 1 (by decide)),Z1021,Z1021⟩,⟨Z1610,(zp true [19,31,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2456,(zp false [30,54] [46] 0 1 (by decide)),Z2456,Z2456⟩,⟨(R Z3258 u128 128),(R (zp false [17,27,51] [] 0 0 (by decide)) u82 82),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(m.conC 11 (by decide)),(R (zp false [17,51,57] [] 0 0 (by decide)) u82 82),bk1.1.1.2.2.1.2⟩,⟨Z1067,(zp true [37,62] [32] 0 1 (by decide)),Z1067,Z1067⟩,⟨Z1630,(zp true [19,59,62] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z260 8),(zb 33 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u8 Z260 8)⟩,⟨Z1168,(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),Z1168,Z1168⟩,⟨Z1884,(zp true [22,28,61] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(m.conC 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [14,19,41] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u120 Z2078 120),(zp true [31,35,61] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z957,(zp true [19,47] [16] 1 0 (by decide)),Z957,Z957⟩,⟨(R Z1516 u94 94),(zp true [14,41,61] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3105,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 14 2 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨Z1096,(zp true [59,62] [32] 0 1 (by decide)),Z1096,Z1096⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(zp true [21,26,47] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,17,30] [] 0 0 (by decide)) u82 82),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z349 u72 72),(zb 38 3 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R Z349 u72 72)⟩,⟨Z1188,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1188,Z1188⟩,⟨Z1953,(zp true [22,47,61] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨(R u120 Z2762 120),(zp false [3,39,51] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zb 63 5 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1395,(zp true [14,21,62] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨Z2177,(zp true [31,47,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2978,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z984,(zp true [21,61] [32] 0 1 (by decide)),Z984,Z984⟩,⟨Z1577,(zp true [19,22,37] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.1.2.1.1.2,(R (zp false [17,27] [46] 0 1 (by decide)) u82 82),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3169,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u82 82) u94 94),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 20 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1112,(R (zp true [11,19,21] [] 0 0 (by decide)) u76 76),Z1112,Z1112⟩,⟨Z1782,(zp true [21,31,61] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.1.2.1,(R (zp false [3,18,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u8 Z366 8),(zb 47 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u8 Z366 8)⟩,⟨(R u8 Z1209 8),(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1991 u70 70),(zp true [26,37,61] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2810 u56 56),(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z764,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),Z764,Z764⟩,⟨Z1423,(zp true [14,28,35] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.1.2.2.2.2.1,(zp true [37,41,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z1001,(zp true [28,38] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1593,(zp true [19,28,41] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3209 u94 94),(R (R (zp false [17,20,63] [] 0 0 (by decide)) u82 82) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),(zb 26 2 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z191 u76 76)⟩,⟨Z1152,(R (zp true [11,21,31] [] 0 0 (by decide)) u76 76),Z1152,Z1152⟩,⟨Z1856,(zp true [21,41,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2662,(zp false [3,23,51] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z474,(zb 54 1 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z474⟩,⟨(R Z1275 u26 26),(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2046,(zp true [28,35,61] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u120 Z2867 120),(R (R (zp false [5,17,57] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,31] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u90 Z1454 90),(zp true [14,35,41] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk43.2.1.2.2.1.1,(zp true [47,61,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3074,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z3074,Z3074⟩⟩,⟨⟨Z1025,(zp true [31,47] [32] 0 1 (by decide)),Z1025,Z1025⟩,⟨Z1614,(zp true [19,35,59] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R (R Z2485 u80 80) u128 128),(R (zp false [39,63] [46] 0 1 (by decide)) u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3263,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u82 82) u94 94),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 5 5 (by decide)),(R (R (zp false [17,57,63] [] 0 0 (by decide)) u82 82) u128 128),bk65.1.1.1.2.1⟩,⟨Z1072,(zp true [38,61] [32] 0 1 (by decide)),Z1072,Z1072⟩,⟨Z1638,(zp true [21,22,37] [] 0 0 (by decide)),Z1638,Z1638⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,6,33] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u8 Z308 8),(zb 35 0 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),(R u8 Z308 8)⟩,⟨Z1176,(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),Z1176,Z1176⟩,⟨Z1888,(zp true [22,31,59] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z559 u76 76),(m.conC 7 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1361,(zp true [14,19,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R u120 Z2087 120),(zp true [31,37,59] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z962,(zp true [19,61] [16] 1 0 (by decide)),Z962,Z962⟩,⟨Z1523,(zp true [14,47,62] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨(R u45 Z2312 45),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk109.2.2.2.1.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 1 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨Z1100,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1100,Z1100⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [21,28,31] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,17,54] [] 0 0 (by decide)) u82 82),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u8 Z354 8),(zb 41 2 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),(R u8 Z354 8)⟩,⟨Z1192,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z1192,Z1192⟩,⟨Z1962,(zp true [22,61,62] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u120 Z2772 120),(R (zp false [3,39,63] [] 0 0 (by decide)) u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,21] [16] 1 0 (by decide)) u76 76),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1407,(zp true [14,22,35] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2201,(zp true [35,37,47] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u90 Z2985 90),(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z989,(zp true [22,38] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1581,(zp true [19,22,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk45.2.2.1.1.1,(R (zp false [17,53] [46] 0 1 (by decide)) u82 82),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3176,(R (zp false [17,18,53] [] 0 0 (by decide)) u82 82),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 21 3 (by decide)),(R (zp false [18,53,63] [] 0 0 (by decide)) u128 128),bk65.2.1.1.1.2.2⟩,⟨Z1119,(R (zp true [11,19,31] [] 0 0 (by decide)) u76 76),Z1119,Z1119⟩,⟨bk107.1.1.2.2.1.2,(zp true [21,35,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2626,(zp false [3,20,30] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(m.conC 10 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z370 8) 16)⟩,⟨(R Z1223 u56 56),(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z1995 u70 70),(zp true [26,41,61] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2816 120),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1433,(zp true [14,28,47] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk107.1.2.2.2.1.1,(zp true [37,61,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u70 70) u128 128),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z1005,(zp true [28,59] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1602,(zp true [19,28,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3232,(R (zp false [17,23,39] [] 0 0 (by decide)) u82 82),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(zb 29 0 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1156,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z1156,Z1156⟩,⟨Z1862,(zp true [21,47,61] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u120 Z2667 120),(zp false [3,24,27] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u90 Z495 90),(zb 54 5 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u94 94) u128 128),(R u90 Z495 90)⟩,⟨(R u90 Z1281 90),(R (zp true [11,47,61] [] 0 0 (by decide)) u76 76),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2050,(zp true [28,41,47] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u120 Z2873 120),(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,38] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1467,(zp true [14,35,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,27] [46] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3078,(zp false [6,24,54] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z1035,(zp true [31,62] [32] 0 1 (by decide)),Z1035,Z1035⟩,⟨Z1618,(zp true [19,37,59] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [3,5,17] [] 0 0 (by decide)) u70 70) u82 82),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3270,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u82 82) u94 94),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 11 0 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1083,(zp true [41,61] [32] 0 1 (by decide)),Z1083,Z1083⟩,⟨(R u16 Z1642 16),(zp true [21,22,59] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2522,(R (zp false [3,6,63] [] 0 0 (by decide)) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z340,(zb 35 4 (by decide)),(zp false [23,33,54] [] 0 0 (by decide)),Z340⟩,⟨Z1180,(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),Z1180,Z1180⟩,⟨bk109.1.1.2.1.1,(zp true [22,37,47] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2731,(zp false [3,30,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z582 16),(zb 62 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1381,(zp true [14,21,31] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [31,38,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2946,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z970,(zp true [21,26] [32] 0 1 (by decide)),Z970,Z970⟩,⟨(R Z1541 u26 26),(zp true [19,21,22] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.2.1.1.1.1,(zp false [6,30] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [6,51,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 17 5 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨Z1104,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1104,Z1104⟩,⟨Z1754,(zp true [21,28,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2575,(zp false [3,18,27] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 42 0 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u128 128),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1196,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1196,Z1196⟩,⟨Z1967,(zp true [26,31,47] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u120 Z2776 120),(R (zp false [3,51,63] [] 0 0 (by decide)) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1411,(zp true [14,22,62] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2206,(zp true [35,38,62] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R u90 Z2990 90),(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z993,(zp true [26,37] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1585,(zp true [19,26,31] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3181,(R (zp false [17,20,27] [] 0 0 (by decide)) u82 82),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 23 1 (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u128 128),(R u8 Z159 8)⟩,⟨(R (R Z1144 u70 70) u82 82),(R (zp true [11,19,41] [] 0 0 (by decide)) u76 76),(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z1837,(zp true [21,35,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R Z2650 u56 56),(zp false [3,20,54] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u8 Z376 8),(zb 51 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u8 Z376 8)⟩,⟨(R u120 Z1234 120),(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2017,(zp true [26,47,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u120 Z2820 120),(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u90 Z1440 90),(zp true [14,31,35] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.2.1.1.2.1.1,(zp true [38,59,61] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [6,17,39] [] 0 0 (by decide)) u82 82),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z1009,(zp true [31,37] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1606,(zp true [19,31,41] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [29,63] [40] 0 0 (by decide)) u94 94) u128 128),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3237,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u82 82) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 29 5 (by decide)),(R (zp false [20,51,63] [] 0 0 (by decide)) u128 128),bk1.2.2.1.2.2.2⟩,⟨Z1160,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z1160,Z1160⟩,⟨Z1870,(zp true [21,61,62] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u120 Z2673 120),(zp false [3,27,33] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u90 Z505 90),(m.conC 2 (by decide)),(R (zp false [33,51,63] [] 0 0 (by decide)) u128 128),(R u90 Z505 90)⟩,⟨(R u90 Z1287 90),(R (zp true [11,61,62] [] 0 0 (by decide)) u76 76),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2056 8),(zp true [28,47,62] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u120 Z2882 120),(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z904 u26 26),(zp true [14,59] [32] 0 1 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1503,(zp true [14,37,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3093,(zp false [6,27,54] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨(R Z1039 u82 82),(zp true [35,47] [32] 0 1 (by decide)),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1622,(zp true [19,38,47] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨(R u49 Z2505 49),(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3277,(R (zp false [17,30,33] [] 0 0 (by decide)) u82 82),Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 2 (by decide)),(R (R (zp false [17,39,63] [] 0 0 (by decide)) u82 82) u128 128),bk1.1.1.2.1.2.1⟩,⟨Z1063,(zp true [37,47] [32] 0 1 (by decide)),Z1063,Z1063⟩,⟨Z1627,(zp true [19,47,61] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,6,17] [] 0 0 (by decide)) u82 82),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 31 2 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.1⟩,⟨Z1165,(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),Z1165,Z1165⟩,⟨Z1877,(zp true [22,26,62] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,27,57] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zb 59 3 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u128 128),bk43.1.1.1.2.1.2⟩,⟨(R u90 Z1349 90),(zp true [14,19,35] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u8 Z2067 8),(zp true [31,35,38] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z936,(zp true [19,26] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R Z1513 u94 94),(zp true [14,38,62] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [5,17] [40] 1 0 (by decide)) u70 70) u82 82),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3102,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 12 4 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1093,(zp true [47,62] [16] 1 0 (by decide)),Z1093,Z1093⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [21,26,37] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,17,23] [] 0 0 (by decide)) u82 82),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z346,(zb 38 0 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z346⟩,⟨Z1185,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z1185,Z1185⟩,⟨Z1939,(zp true [22,38,62] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R Z2756 u56 56),(zp false [3,33,53] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zb 62 4 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1388,(zp true [14,21,47] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2155,(zp true [31,41,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2973,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Z2973,Z2973⟩⟩,⟨⟨Z981,(zp true [21,47] [32] 0 1 (by decide)),Z981,Z981⟩,⟨Z1574,(zp true [19,22,28] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk109.1.2.2.1.1,(R (zp false [17,23] [40] 1 0 (by decide)) u82 82),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3153,(R (zp false [17,18,20] [] 0 0 (by decide)) u82 82),Z3153,Z3153⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 18 5 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1109,(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),Z1109,Z1109⟩,⟨Z1779,(zp true [21,31,41] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u8 Z363 8),(zb 44 2 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u8 Z363 8)⟩,⟨(R u8 Z1204 8),(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1981,(zp true [26,35,61] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2807,(R (zp false [3,57,63] [] 0 0 (by decide)) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z729 16),(R (zp true [11,31] [32] 0 0 (by decide)) u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1420,(zp true [14,26,61] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.1.2.1.2.2.1,(zp true [35,61,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z998,(zp true [28,31] [16] 1 0 (by decide)),Z998,Z998⟩,⟨Z1590,(zp true [19,26,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk109.2.1.2.2.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R (R Z3206 u94 94) u128 128),(R (zp false [17,20,51] [] 0 0 (by decide)) u82 82),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(zb 24 3 (by decide)),(R (zp false [20,27,63] [] 0 0 (by decide)) u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨Z1149,(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),Z1149,Z1149⟩,⟨Z1849,(zp true [21,38,47] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u120 Z2659 120),(zp false [3,23,30] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 53 2 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.2⟩,⟨(R u120 Z1245 120),(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2032,(zp true [28,31,59] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2831,(R (R (zp false [5,17,51] [] 0 0 (by decide)) u70 70) u82 82),Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(zp true [14,26] [16] 1 0 (by decide)),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1448,(zp true [14,31,59] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨Z2242,(zp true [41,61,62] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3067,(zp false [6,18,54] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z1022,(zp true [31,47] [16] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1611,(zp true [19,35,37] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R Z2482 u128 128),(R (zp false [30,63] [40] 0 0 (by decide)) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3260 u128 128),(R (zp false [17,27,53] [] 0 0 (by decide)) u82 82),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 5 0 (by decide)),(R (R (zp false [17,51,63] [] 0 0 (by decide)) u82 82) u128 128),bk1.1.2.1.1.1⟩,⟨Z1068,(zp true [38,41] [32] 0 1 (by decide)),Z1068,Z1068⟩,⟨(R u16 Z1631 16),(zp true [19,61,62] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.1.1.1,(zp false [3,6,27] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u8 Z263 8),(zb 33 2 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u8 Z263 8)⟩,⟨Z1169,(R (zp true [11,22,59] [] 0 0 (by decide)) u76 76),Z1169,Z1169⟩,⟨Z1885,(zp true [22,28,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(m.conC 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R u90 (R Z1358 u82 82) 90) u94 94),(zp true [14,19,47] [] 0 0 (by decide)),(R (R u90 (R Z1358 u82 82) 90) u94 94),(R (R u90 (R Z1358 u82 82) 90) u94 94)⟩,⟨Z2080,(zp true [31,35,62] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨bk49.2.2.2.2.2.2,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩,⟨⟨Z958,(zp true [19,47] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R Z1517 u94 94),(zp true [14,41,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [6,30,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 14 3 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1097,(zp true [61,62] [32] 0 1 (by decide)),Z1097,Z1097⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(zp true [21,26,59] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,17,39] [] 0 0 (by decide)) u82 82),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z350 u72 72),(zb 38 4 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R Z350 u72 72)⟩,⟨Z1189,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),Z1189,Z1189⟩,⟨Z1955,(zp true [22,47,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2763 120),(zp false [3,39,53] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,14] [16] 1 0 (by decide)) u76 76),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1397,(zp true [14,22,26] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2178,(zp true [31,59,61] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R u90 Z2979 90),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z985,(zp true [21,62] [16] 1 0 (by decide)),Z985,Z985⟩,⟨Z1578,(zp true [19,22,38] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [17,29] [40] 1 0 (by decide)) u82 82) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3171,(R (zp false [17,18,30] [] 0 0 (by decide)) u82 82),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 20 2 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1113,(R (zp true [11,19,22] [] 0 0 (by decide)) u76 76),Z1113,Z1113⟩,⟨Z1784,(zp true [21,31,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(zb 47 1 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1213 8),(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z1992 u70 70),(zp true [26,38,47] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2811 u56 56),(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1430,(zp true [14,28,37] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.1.2.2.2.2.2,(zp true [37,47,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z1002,(zp true [28,47] [16] 1 0 (by decide)),Z1002,Z1002⟩,⟨Z1599,(zp true [19,28,47] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [27,30] [46] 0 1 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R (zp false [17,23,29] [] 0 0 (by decide)) u82 82) u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(zb 26 3 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R (R Z192 u72 72) u76 76)⟩,⟨Z1153,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z1153,Z1153⟩,⟨Z1857,(zp true [21,41,59] [] 0 0 (by decide)),Z1857,Z1857⟩,⟨Z2663,(zp false [3,23,53] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 54 2 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1276 u26 26),(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2047,(zp true [28,37,47] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u120 Z2869 120),(R (R (R (zp false [5,17,63] [] 0 0 (by decide)) u70 70) u82 82) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,31] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1457,(zp true [14,35,47] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨bk43.2.1.2.1.1,(zp true [59,61,62] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3075,(zp false [6,23,30] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z1032,(zp true [31,59] [32] 0 1 (by decide)),Z1032,Z1032⟩,⟨Z1615,(zp true [19,35,61] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R (R Z2486 u80 80) u128 128),(R (zp false [51,63] [40] 1 0 (by decide)) u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3265,(R (R (zp false [17,29,33] [] 0 0 (by decide)) u82 82) u94 94),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 7 0 (by decide)),(zp false [18,20,27] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1076,(zp true [38,62] [32] 0 1 (by decide)),Z1076,Z1076⟩,⟨(R u16 Z1639 16),(zp true [21,22,38] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R u8 Z309 8),(zb 35 1 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),(R u8 Z309 8)⟩,⟨Z1177,(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),Z1177,Z1177⟩,⟨Z1889,(zp true [22,31,61] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z566 16),(zb 61 2 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1362,(zp true [14,21,22] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u120 Z2089 120),(zp true [31,37,61] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z967,(zp true [19,61] [32] 0 1 (by decide)),Z967,Z967⟩,⟨Z1528,(zp true [14,59,61] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [6,33,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 17 2 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z1101,(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),Z1101,Z1101⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [21,28,35] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [3,17,63] [] 0 0 (by decide)) u82 82) u128 128),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(zb 41 3 (by decide)),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1193,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1193,Z1193⟩,⟨Z1964,(zp true [26,28,31] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u120 Z2773 120),(zp false [3,51,53] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [11,21] [32] 0 1 (by decide)) u76 76),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1408,(zp true [14,22,47] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨Z2202,(zp true [35,37,59] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R u90 Z2987 90),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z990,(zp true [22,47] [16] 1 0 (by decide)),Z990,Z990⟩,⟨Z1582,(zp true [19,22,61] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp false [17,63] [40] 1 0 (by decide)) u82 82) u128 128),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3178,(R (zp false [17,18,54] [] 0 0 (by decide)) u82 82),Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z139,(zb 22 0 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z139⟩,⟨Z1125,(R (zp true [11,19,35] [] 0 0 (by decide)) u76 76),Z1125,Z1125⟩,⟨bk107.1.1.2.2.1.1,(zp true [21,35,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2628,(zp false [3,20,39] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zb 48 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1228,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1228,Z1228⟩,⟨Z1996,(zp true [26,41,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2817 120),(R (R (zp false [5,6,63] [] 0 0 (by decide)) u70 70) u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z776,(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),Z776,Z776⟩,⟨(R Z1434 u26 26),(zp true [14,28,59] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.1.2.2.1.2.1,(zp true [38,47,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u70 70) u128 128),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z1006,(zp true [28,61] [16] 1 0 (by decide)),Z1006,Z1006⟩,⟨Z1603,(zp true [19,31,35] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3234,(R (zp false [17,23,51] [] 0 0 (by decide)) u82 82),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.1,(zb 29 1 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),bk1.2.2.1.1.2.1⟩,⟨Z1157,(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),Z1157,Z1157⟩,⟨Z1863,(zp true [21,47,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2669,(zp false [3,24,39] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(m.conC 9 (by decide)),(R (zp false [30,33,63] [] 0 0 (by decide)) u128 128),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1283 90),(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2051,(zp true [28,41,61] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u120 Z2876 120),(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1468,(zp true [14,37,41] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,27] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3080,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z3080,Z3080⟩⟩,⟨⟨(R Z1036 u82 82),(zp true [35,37] [32] 0 1 (by decide)),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1619,(zp true [19,37,61] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3271,(R (R (zp false [17,29,54] [] 0 0 (by decide)) u82 82) u94 94),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 11 1 (by decide)),(R (zp false [18,20,63] [] 0 0 (by decide)) u128 128),bk65.1.1.2.1.2.2⟩,⟨Z1088,(zp true [41,62] [32] 0 1 (by decide)),Z1088,Z1088⟩,⟨(R u16 Z1644 16),(zp true [21,22,61] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z341,(zb 37 0 (by decide)),(R (zp false [23,33,63] [] 0 0 (by decide)) u128 128),Z341⟩,⟨Z1181,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z1181,Z1181⟩,⟨bk109.1.1.2.2.1,(zp true [22,37,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2734,(zp false [3,30,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z589,(m.conC 6 (by decide)),Z589,Z589⟩,⟨Z1382,(zp true [14,21,35] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [31,38,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2949,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2949,Z2949⟩⟩,⟨⟨Z971,(zp true [21,31] [32] 0 1 (by decide)),Z971,Z971⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [19,21,28] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.1.2.2.1.2,(zp false [6,54] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [6,53,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z88,(zb 18 0 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z88⟩,⟨Z1105,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z1105,Z1105⟩,⟨Z1755,(zp true [21,28,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z359 8),(zb 42 2 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u128 128),(R u8 Z359 8)⟩,⟨Z1198,(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),Z1198,Z1198⟩,⟨Z1969,(zp true [26,31,59] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2779,(zp false [3,53,54] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1412,(zp true [14,26,28] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.1.2.2.2.2.2,(zp true [35,47,59] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u90 Z2991 90),(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z994,(zp true [26,38] [32] 0 1 (by decide)),Z994,Z994⟩,⟨Z1586,(zp true [19,26,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk109.2.2.1.1.1,(zp false [18,30] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3182,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u82 82) u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 23 2 (by decide)),(R (zp false [20,24,63] [] 0 0 (by decide)) u128 128),(R u8 Z160 8)⟩,⟨(R (R Z1145 u70 70) u94 94),(R (zp true [11,19,47] [] 0 0 (by decide)) u76 76),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1840,(zp true [21,37,47] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R Z2651 u56 56),(R (zp false [3,20,63] [] 0 0 (by decide)) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z406,(zb 51 1 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z406⟩,⟨(R u120 Z1236 120),(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2018,(zp true [26,59,61] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u120 Z2821 120),(R (R (zp false [5,17,27] [] 0 0 (by decide)) u70 70) u82 82),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [14,19] [32] 0 1 (by decide)),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u90 Z1441 90),(zp true [14,31,37] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk107.1.2.1.2.2.2,(zp true [41,47,59] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3052,(R (zp false [6,17,53] [] 0 0 (by decide)) u82 82),Z3052,Z3052⟩⟩,⟨⟨Z1010,(zp true [31,38] [16] 1 0 (by decide)),Z1010,Z1010⟩,⟨Z1607,(zp true [19,31,47] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [29,63] [40] 1 0 (by decide)) u94 94) u128 128),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3250,(R (R (zp false [17,24,29] [] 0 0 (by decide)) u82 82) u94 94),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.1,(zb 30 0 (by decide)),(R (zp false [20,53,63] [] 0 0 (by decide)) u128 128),bk65.2.2.1.2.2.1⟩,⟨Z1161,(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),Z1161,Z1161⟩,⟨Z1873,(zp true [22,26,28] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2674,(zp false [3,27,39] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z512,(zb 59 0 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u128 128),Z512⟩,⟨Z1306,(zp true [14,19,21] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u8 Z2058 8),(zp true [28,59,61] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u120 Z2885 120),(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z905 u26 26),(zp true [14,61] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1506,(zp true [14,37,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3098,(R (zp false [6,27,63] [] 0 0 (by decide)) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z1040,(zp true [35,59] [32] 0 1 (by decide)),Z1040,Z1040⟩,⟨Z1623,(zp true [19,38,59] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3280,(R (zp false [17,30,51] [] 0 0 (by decide)) u82 82),Z3280,Z3280⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
