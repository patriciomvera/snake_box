import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s37089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 792714902036152340) (lf 57349)) (node (lf 105014032031887) (lf 927848736225869854) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524816023593) (lf 1008893184392282140) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 9150512907644345892928) (lf 1777753) (lf 1777753))) (node (node (lf 79791760605869319544422404) (lf 3227941) (lf 114359947362360) (lf 79791760605869319544422404)) (node (lf 31339370061863) (lf 1144021520219095098) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823350956079) (lf 7822194193255813709854) (lf 69823350956079) (lf 69823350956079)) (node (lf 942183) (lf 1071972721200316458) (lf 942183) (lf 942183))) (node (node (lf 7600770206283894702214) (lf 3457353) (lf 846767993437749286) (lf 7600770206283894702214)) (node (lf 59927477755949) (lf 7379454313390888255504) (lf 59927477755949) (lf 59927477755949)) (node (lf 15503794375) (lf 9371810772940340330536) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899561) (lf 8560136001704948105224) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14295441557) (lf 3219847) (lf 127550597431352) (lf 14295441557)) (node (lf 11879686313) (lf 6346436649659320827928) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412361) (lf 1116994970222805038) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040053) (lf 7674512145478718750734) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1204363) (lf 3350935) (lf 90170691354660) (lf 1204363)) (node (lf 123708011454609) (lf 1116985077504344104) (lf 123708011454609) (lf 123708011454609)) (node (lf 67624193450035) (lf 900814488306286620) (lf 67624193450035) (lf 67624193450035)) (node (lf 15101272217) (lf 9371900865823608832078) (lf 15101272217) (lf 15101272217))) (node (node (lf 7379454317793767399558) (lf 3326251) (lf 1044949473497514064) (lf 7379454317793767399558)) (node (lf 89464347826477860678582280) (lf 1008919579315667022) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200686117023) (lf 9371765731446508404766) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 7010393326728413020168) (lf 1876069) (lf 1876069))) (node (node (lf 10035244958226898321416) (lf 3539287) (lf 792727000153718826) (lf 10035244958226898321416)) (node (lf 97318390243469) (lf 954842291477266448) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485861384) (lf 1116987273641312300) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 792721504743063564) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282224791) (lf 819744752043212816) (lf 12282224791) (lf 12282224791)) (node (lf 12282388627) (lf 7822194189957278826520) (lf 12282388627) (lf 12282388627)) (node (lf 14027399313) (lf 1008922871206674478) (lf 14027399313) (lf 14027399313)) (node (lf 17114783987) (lf 738668411462385678) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 936839992696242214) (lf 4630814725)) (node (lf 10773096719422698307588) (lf 1116987276527599660) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7010609527555859234970) (lf 864793387331960860) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056415) (lf 950373879711924232) (lf 2056415) (lf 2056415))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 8560054952304818077732) (lf 7453250302387237781643)) (node (lf 1400875) (lf 1144050655733727352) (lf 1400875) (lf 1400875)) (node (lf 4362592305) (lf 9371900839435329765406) (lf 4362592305) (lf 4362592305)) (node (lf 15369543845) (lf 846764700003172360) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316510998665) (lf 3309923) (lf 6936777509209513541680) (lf 97316510998665)) (node (lf 34637904994319) (lf 7600923328666862616592) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769480) (lf 7379562415175108132908) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911055) (lf 7010501415318493364236) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520954912905) (lf 819744752580083736) (lf 88520954912905) (lf 88520954912905)) (node (lf 134153036513444) (lf 9150404799263056248856) (lf 134153036513444) (lf 134153036513444)) (node (lf 64327672045589) (lf 8265069186607118663734) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905708437736) (lf 936826793187803150) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 846773497706807344) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 1008906383028650038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685107373) (lf 1117009263874179100) (lf 12685107373) (lf 12685107373)) (node (lf 1827023) (lf 1004406082002976804) (lf 1827023) (lf 1827023))) (node (node (lf 1171471) (lf 3375425) (lf 846766897147379748) (lf 1171471)) (node (lf 1053944578863022218) (lf 900799095143366672) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1630403) (lf 927833887449923624) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 6936741458422261956616) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422773267) (lf 3482023) (lf 9002866888664269963312) (lf 3422773267)) (node (lf 35737416622125) (lf 9372062961325334003728) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 9150539918246993887276) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 6936777489418304241676) (lf 16846332147) (lf 16846332147))) (node (node (lf 837756402512576650) (lf 107215269134364) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015642841239) (lf 9150485864056349065240) (lf 105015642841239) (lf 105015642841239)) (node (lf 680007) (lf 7822347331036307374138) (lf 680007) (lf 680007)) (node (lf 16846332093) (lf 882793497827508244) (lf 16846332093) (lf 16846332093))))) (node (node (node (node (lf 155655) (lf 8120967233) (lf 936830091722686484) (lf 155655)) (node (lf 8191210140627843104910) (lf 1116979577059827742) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11511308769138242404392) (lf 92362064068636) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510288969) (lf 9371900858127027437632) (lf 6510288969) (lf 6510288969))) (node (node (lf 92918464454791) (lf 3162407) (lf 855787294031331388) (lf 92918464454791)) (node (lf 57728185999399) (lf 1008911880586788928) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823216705591) (lf 819741997224280094) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 122607358541872) (lf 1892581) (lf 1892581))) (node (node (lf 927828394254614662) (lf 3440975) (lf 7010609516003201613862) (lf 927828394254614662)) (node (lf 59926403915789) (lf 774698303832293392) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 9150539916047970631720) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 7674728314962298044424) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1677910035) (lf 3408255) (lf 882808888305942588) (lf 1677910035)) (node (lf 106114751733905) (lf 7084306412609045069848) (lf 106114751733905) (lf 106114751733905)) (node (lf 1513262256791076880) (lf 954868679756480558) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007269) (lf 792721504877281294) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597587) (lf 3178761) (lf 936838893184614436) (lf 1597587)) (node (lf 1008911880453079184) (lf 819749701120606252) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 94905178124558541550600218) (lf 1116987273641295900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187708924056) (lf 9150593983432754987092) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 1812045835) (lf 3178801) (lf 134151156957292) (lf 1812045835)) (node (lf 97318121824393) (lf 1008922875703066708) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551833759) (lf 9371783745845017919518) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258149) (lf 7674485120582419595272) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035389090457605734408) (lf 3490139) (lf 93465736577066) (lf 10035389090457605734408)) (node (lf 846773498580123812) (lf 6863008529720864587792) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128107132035269) (lf 7379517379178834346028) (lf 128107132035269) (lf 128107132035269)) (node (lf 1639370194860933164) (lf 855771899526365196) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 31337759301653) (lf 954852740864573456) (lf 31337759301653) (lf 31337759301653)) (node (lf 8929061901273685835922) (lf 819738698689396760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101206729) (lf 1144037459110920238) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 8781397854696597929998) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3440913) (lf 801734202898137130) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 107214597963822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9224218816401005428890) (lf 900825483422728220) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056395) (lf 950352989393338382) (lf 2056395) (lf 2056395))) (node (node (lf 9887580933094851559428) (lf 3211577) (lf 7010555471708161441828) (lf 9887580933094851559428)) (node (lf 58827026554891) (lf 6346364587667236257808) (lf 58827026554891) (lf 58827026554891)) (node (lf 4362543153) (lf 774711497971826728) (lf 4362543153) (lf 4362543153)) (node (lf 7449927751) (lf 1098966279136378888) (lf 7449927751) (lf 7449927751))) (node (node (lf 114910844559501) (lf 3260777) (lf 855780690384846896) (lf 114910844559501)) (node (lf 25841409253391) (lf 9371810759746200797200) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 9150449846254446313516) (lf 1925323) (lf 1925323)) (node (lf 16040927409) (lf 6936723446222775697420) (lf 16040927409) (lf 16040927409))) (node (node (lf 972865490711134356) (lf 1008895936929988632) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1499191) (lf 7600896311467144855576) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 9150593966940080570422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905574121688) (lf 7674692289463813898254) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 1044931881311469616) (lf 11208351879)) (node (lf 127005875314855) (lf 1144014371850010678) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581245) (lf 1144050653250650140) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517712) (lf 1004406082137194534) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 25840603750411) (lf 3506497) (lf 8781587017975575740452) (lf 25840603750411)) (node (lf 26941055131661) (lf 1116971880478375952) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681115941660810297348) (lf 1144006672784932904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004648) (lf 6936768480020026228744) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 8560136024794692288562) (lf 7748434236364146507923)) (node (lf 35737416622097) (lf 864774695634042904) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929465414) (lf 9372062976718496792620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 76973062160396) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606868) (lf 116559171977244) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 855784546461073558) (lf 8265096191712208519192) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777875) (lf 9150539925943575281722) (lf 1777875) (lf 1777875)) (node (lf 16779215036) (lf 1098966279941685268) (lf 16779215036) (lf 16779215036))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 8781532965983954173972) (lf 1138821)) (node (lf 106113677910169) (lf 1144003926154002462) (lf 106113677910169) (lf 106113677910169)) (node (lf 11511308769138242289688) (lf 927833887449874460) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 5973286937) (lf 9371873840927309676616) (lf 5973286937) (lf 5973286937))) (node (node (lf 92919001325701) (lf 3326247) (lf 103364831313980) (lf 92919001325701)) (node (lf 57727649128485) (lf 1144019869408149568) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638307647519) (lf 1008893184392413214) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990887) (lf 122608163848252) (lf 1990887) (lf 1990887))) (node (node (lf 44531361898509) (lf 3375445) (lf 846767996659007526) (lf 44531361898509)) (node (lf 90673421238059478307602444) (lf 7379472327789397770256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 9372062974519473537064) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 9002947931467330224136) (lf 7315742763) (lf 7315742763))) (node (node (lf 3691241495) (lf 3539327) (lf 1044938474891575356) (lf 3691241495)) (node (lf 864788446778294416) (lf 9150341748868272947224) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14027448465) (lf 954873077803057198) (lf 14027448465) (lf 14027448465)) (node (lf 8523817079) (lf 936836692953399310) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 1098968479770247204) (lf 1409359877)) (node (lf 352291) (lf 864785697394393132) (lf 352291) (lf 352291)) (node (lf 103916399648939) (lf 113254932529180) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007709) (lf 116009886015530) (lf 1007709) (lf 1007709))) (node (node (lf 9597722763) (lf 3162419) (lf 8781397866791225835556) (lf 9597722763)) (node (lf 128104984289445) (lf 1144030864524427348) (lf 128104984289445) (lf 128104984289445)) (node (lf 1144019871287689374) (lf 8265006123018195828766) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7852564549) (lf 7674512142180183867400) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697059469) (lf 3408225) (lf 8560136020396645777450) (lf 114908697059469)) (node (lf 846773498580074636) (lf 9150404794865009737744) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128106595131529) (lf 9150404810258172526636) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 87970326347788) (lf 1957999) (lf 1957999))) (node (node (lf 10330428896601853558792) (lf 1116982327450206224) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12013838485) (lf 954846689523777560) (lf 12013838485) (lf 12013838485)) (node (lf 1728595) (lf 8264979114614571089974) (lf 1728595) (lf 1728595)) (node (lf 66528440295481) (lf 765690009226657806) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074183301) (lf 3227925) (lf 882798996190953514) (lf 11074183301)) (node (lf 15369314469) (lf 123158389325870) (lf 15369314469) (lf 15369314469)) (node (lf 35738222026781) (lf 1116998268757737500) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321749) (lf 122606553661476) (lf 6510321749) (lf 6510321749))) (node (node (lf 95117487743115) (lf 3391803) (lf 846766893926121508) (lf 95117487743115)) (node (lf 90068884532266470469812234) (lf 8264825971336519286800) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 106115691323553) (lf 7379472340983537303592) (lf 106115691323553) (lf 106115691323553)) (node (lf 16577798375) (lf 8781388844198808289288) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844690577) (lf 3195245) (lf 7010609521500759752752) (lf 114910844690577)) (node (lf 61026049810447) (lf 7822347307946563190800) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027415693) (lf 8265042159511796252716) (lf 14027415693) (lf 14027415693)) (node (lf 15973810352) (lf 765688906225369100) (lf 15973810352) (lf 15973810352))) (node (node (lf 1269787) (lf 1144003925751349272) (lf 1269787) (lf 1269787)) (node (lf 34638441930791) (lf 9371783742546483036184) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098997070630109380) (lf 7600923351756606799930) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8255332411) (lf 738678309751390228) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1122313) (lf 3359007) (lf 846774597218435122) (lf 1122313)) (node (lf 1035920284480454790) (lf 927848738104918074) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356244535) (lf 9150341752166807830558) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958062240) (lf 950362886877184042) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 81605370651179753903570950) (lf 3195205) (lf 6936741474914936373286) (lf 81605370651179753903570950)) (node (lf 59926403964965) (lf 7084261372214724771856) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490495621) (lf 9371765736944066543656) (lf 13490495621) (lf 13490495621)) (node (lf 13282196222757233557544) (lf 7674647250169005228040) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 15944596496389) (lf 3375481) (lf 855787287454646328) (lf 15944596496389)) (node (lf 35737416572945) (lf 1143997876691763224) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644899552838074382) (lf 927841584031383598) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724918087124272316500) (lf 8560136003903971360780) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10551960965571011592206) (lf 136352529055772) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1107989974220062870) (lf 9371954879332323426328) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777815) (lf 9372062984415078187066) (lf 1777815) (lf 1777815)) (node (lf 115457101795695841518534718) (lf 6936723450620822208532) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 747687708834709540) (lf 1138823)) (node (lf 123708011454623) (lf 819747502097350696) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064487979) (lf 94561087356956) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885013) (lf 9371954905720602493000) (lf 16711885013) (lf 16711885013))) (node (node (lf 110512261243017) (lf 3195179) (lf 936856485370658884) (lf 110512261243017)) (node (lf 31339370061833) (lf 1008916280780783688) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691405495) (lf 7084369466302363254814) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925315) (lf 720652915320127496) (lf 1925315) (lf 1925315))) (node (node (lf 26939175837705) (lf 3359063) (lf 1044926380263669798) (lf 26939175837705)) (node (lf 103915460059301) (lf 9150359758868735950864) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729796874249) (lf 900814488306303020) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846282987) (lf 6936642381429482881036) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282175639) (lf 107212047613968) (lf 1071971067906326608) (lf 12282175639)) (node (lf 11289920815357227327522) (lf 6862963498122637312024) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085573265) (lf 954876376337989678) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712130803) (lf 6125057700878335901710) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2483134469) (lf 3260685) (lf 91270202982438) (lf 2483134469)) (node (lf 1400995) (lf 954857689941966892) (lf 1400995) (lf 1400995)) (node (lf 105015911276715) (lf 837769590141796380) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007691) (lf 74773166489608) (lf 1007691) (lf 1007691))) (node (node (lf 11476787339) (lf 3309875) (lf 6936741473815424745508) (lf 11476787339)) (node (lf 1044931881915957412) (lf 1144037459110920227) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 35738356260921) (lf 9150512888952648220702) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241477) (lf 765699906710355976) (lf 15638241477) (lf 15638241477))) (node (node (lf 97317584773263) (lf 3514795) (lf 936842188229836842) (lf 97317584773263)) (node (lf 61026184060971) (lf 8264979093723850162192) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769540) (lf 7822257251347178405932) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13503516619794991923246) (lf 6493992581253686394892) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10330573028832560988168) (lf 89620398440472) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16443220133) (lf 6863008534118911098904) (lf 16443220133) (lf 16443220133)) (node (lf 1990867) (lf 9150449851752004452406) (lf 1990867) (lf 1990867)) (node (lf 8121032761) (lf 6936777490517815869454) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1071950180540858410) (lf 1006706695)) (node (lf 1368103) (lf 864791194952532022) (lf 1368103) (lf 1368103)) (node (lf 1423172670715281452) (lf 1144024264971190300) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 778319) (lf 14161281132) (lf 778319) (lf 778319))) (node (node (lf 9731940485) (lf 3195197) (lf 7010609514903689986084) (lf 9731940485)) (node (lf 837764100167843978) (lf 774698303697944592) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 106115624206496) (lf 9150359772062875484200) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911047) (lf 7674593206973476683784) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638256168252850312) (lf 3342701) (lf 846773494217146416) (lf 7674638256168252850312)) (node (lf 61027123585039) (lf 9150539902853831098384) (lf 61027123585039) (lf 61027123585039)) (node (lf 114362766885004) (lf 8265069181109560524844) (lf 114362766885004) (lf 114362766885004)) (node (lf 15570960560) (lf 792710503989641228) (lf 15570960560) (lf 15570960560))) (node (node (lf 10671579283) (lf 107213926793244) (lf 10671579283) (lf 10671579283)) (node (lf 93696104730989123407855638) (lf 8265006119719660945432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 9371810782835944980538) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056379) (lf 801728704534691860) (lf 2056379) (lf 2056379)))) (node (node (node (lf 40134926082057) (lf 3490079) (lf 1044932980823097394) (lf 40134926082057)) (node (lf 26940786663461) (lf 1008913531397734458) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356211759) (lf 6862963501421172195358) (lf 35738356211759) (lf 35738356211759)) (node (lf 876645) (lf 950373881993625642) (lf 876645) (lf 876645))) (node (node (lf 113810124972175) (lf 3342661) (lf 7010555472807673069606) (lf 113810124972175)) (node (lf 33538393350181) (lf 9371657637358869921808) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 9371783751342576058408) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1098953083654176776) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10182981044251920580612) (lf 3473785) (lf 103361341259832) (lf 10182981044251920580612)) (node (lf 11215908654132681342992) (lf 7822131139562495524888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8781650092566125297806) (lf 1144014369366392878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662549) (lf 1044912086612508684) (lf 16443662549) (lf 16443662549))) (node (node (lf 86441664369572064459407374) (lf 878296495940796446) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772715033) (lf 819741997224149020) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023623) (lf 9150485886046581620800) (lf 2023623) (lf 2023623)) (node (lf 1148555360443678942) (lf 7231889370199221420052) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 90117) (lf 8523817057) (lf 6936768486617095995412) (lf 90117)) (node (lf 105014031999119) (lf 954852741804097566) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524816023577) (lf 1116979577059786780) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288981) (lf 9371873836529263165504) (lf 6510288981) (lf 6510288981))) (node (node (lf 79791760605869320014209030) (lf 3260709) (lf 127554087092280) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 927847087293972544) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823350956063) (lf 8264916051025648255006) (lf 69823350956063) (lf 69823350956063)) (node (lf 942187) (lf 1098994318964588586) (lf 942187) (lf 942187))) (node (node (lf 927820697673220230) (lf 3539273) (lf 855775192826708006) (lf 927820697673220230)) (node (lf 59926672416781) (lf 8264898028930557345808) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503843527) (lf 7600959370658021179432) (lf 15503843527) (lf 15503843527)) (node (lf 16712016073) (lf 846751503984590856) (lf 16712016073) (lf 16712016073))) (node (node (lf 14295408773) (lf 3416479) (lf 8560145037491505184828) (lf 14295408773)) (node (lf 106114751766673) (lf 756688303369289752) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523123217) (lf 1144016568389681198) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641205973) (lf 738678309348737038) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1335435) (lf 3416479) (lf 846766900637040676) (lf 1335435)) (node (lf 864779649745617040) (lf 1116985074618228776) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 94902964506261946789871642) (lf 927836086473162780) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711885001) (lf 9150593980134220103758) (lf 16711885001) (lf 16711885001))) (node (node (lf 7379454317793767399556) (lf 3457325) (lf 1098992669026058320) (lf 7379454317793767399556)) (node (lf 97318121824421) (lf 1117005970372755534) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015911309471) (lf 7084387480700872769566) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315726437) (lf 7674476113383164837896) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389073414974177288) (lf 3359067) (lf 801734199408476202) (lf 10035389073414974177288)) (node (lf 103915728511117) (lf 1008885487811018768) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147973) (lf 1144008871808188460) (lf 128106595147973) (lf 128106595147973)) (node (lf 1126030764498567338) (lf 801728703997820940) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12282159239) (lf 878304191582781456) (lf 12282159239) (lf 12282159239)) (node (lf 16308953267) (lf 8264916047727113371672) (lf 16308953267) (lf 16308953267)) (node (lf 1843409) (lf 1117009263874179118) (lf 1843409) (lf 1843409)) (node (lf 16577880247) (lf 8781388847497343172622) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 3326223) (lf 1044926383753330726) (lf 9463472261)) (node (lf 10773348923201055662114) (lf 1116999921515298860) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 9224227824150620029098) (lf 1008908577555300380) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728715) (lf 936823495659749384) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3473719) (lf 765702103854563364) (lf 1155085)) (node (lf 32438747504683) (lf 1144050657881211000) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738222010417) (lf 9150593953745941037086) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892455) (lf 882793497022201864) (lf 1892455) (lf 1892455))) (node (node (lf 114908697043081) (lf 3178857) (lf 7010564485504485965872) (lf 114908697043081)) (node (lf 61027123601455) (lf 7822284257551779889168) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443753096) (lf 7600923344060025405484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17114718415) (lf 8560027917512914272268) (lf 17114718415) (lf 17114718415))) (node (node (lf 119307817394313) (lf 878304192119652376) (lf 119307817394313) (lf 119307817394313)) (node (lf 134153036513428) (lf 9371765728147973521432) (lf 134153036513428) (lf 134153036513428)) (node (lf 64327135043605) (lf 8265096208204882935862) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437720) (lf 1071934784022183950) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 10134560903) (lf 3522841) (lf 855780696961564720) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 1008913531129298998) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548475) (lf 1144030862041055260) (lf 1548475) (lf 1548475)) (node (lf 2089183) (lf 122606553235492) (lf 2089183) (lf 2089183))) (node (node (lf 25840603766799) (lf 3408193) (lf 8781496945983028166692) (lf 25840603766799)) (node (lf 1417261) (lf 927820693310242832) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 954855485616799784) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 7010528434717234380808) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3178869) (lf 882802291236175920) (lf 10134659219)) (node (lf 26941189365777) (lf 756688302966538264) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523106831) (lf 9371900847131911159852) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662515) (lf 801717706734059532) (lf 16443662515) (lf 16443662515))) (node (node (lf 33537050976269) (lf 109962102112284) (lf 33537050976269) (lf 33537050976269)) (node (lf 100617327796375) (lf 7822347312344609701912) (lf 100617327796375) (lf 100617327796375)) (node (lf 581655) (lf 9150512904345811009594) (lf 581655) (lf 581655)) (node (lf 2048244) (lf 936836693356052500) (lf 2048244) (lf 2048244))))) (node (node (node (node (lf 155659) (lf 211114689232960) (lf 7231970434992514236436) (lf 155659)) (node (lf 8191210140627843072142) (lf 1116982328389730334) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11511308769138242404376) (lf 819747494782369820) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 8120967257) (lf 9150593972437638709312) (lf 8120967257) (lf 8120967257))) (node (node (lf 92919001325703) (lf 3211559) (lf 882808891795603516) (lf 92919001325703)) (node (lf 57727112241161) (lf 1008913531800387648) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576082975) (lf 837756396002197534) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925349) (lf 116011093688376) (lf 1925349) (lf 1925349))) (node (node (lf 1187857) (lf 3457359) (lf 7231970444888118886438) (lf 1187857)) (node (lf 59927477723149) (lf 6715389541134645952528) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729259987013) (lf 9371900844932887904296) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150634525732254580904) (lf 8560226073697495678984) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2080579607) (lf 3441023) (lf 8781532987974186729532) (lf 2080579607)) (node (lf 12953460905) (lf 7379454317788934766616) (lf 12953460905) (lf 12953460905)) (node (lf 14027448521) (lf 1008911876090232878) (lf 14027448521) (lf 14027448521)) (node (lf 2007253) (lf 87970460139534) (lf 2007253) (lf 2007253)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 1044925284241702948) (lf 7158066364012550996100)) (node (lf 1008911880453030032) (lf 878301994438541356) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 94905178124557991190806554) (lf 1144008871808172060) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778333) (lf 9371954912317672259668) (lf 778333) (lf 778333))) (node (node (lf 2885787659) (lf 3211569) (lf 6272640672762163413028) (lf 2885787659)) (node (lf 128104984289447) (lf 1008922877850550356) (lf 128104984289447) (lf 128104984289447)) (node (lf 864796144299327646) (lf 7379562407478526738462) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7852630117) (lf 720657313366704136) (lf 7852630117) (lf 7852630117))) (node (node (lf 79724190736521) (lf 3539291) (lf 7010609518202224869418) (lf 79724190736521)) (node (lf 792728653582860428) (lf 7084369458605781860368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912455598217) (lf 7600878308063751618604) (lf 114912455598217) (lf 114912455598217)) (node (lf 200118431989804) (lf 882793497290637324) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 31337759301641) (lf 954870333050617872) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685041829) (lf 837753097467314200) (lf 12685041829) (lf 12685041829)) (node (lf 123709085524113) (lf 1144050653250650158) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372063017957968363702) (lf 6936741461720796839950) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 93469226237994) (lf 10000375941)) (node (lf 11611218085) (lf 105564055535662) (lf 11611218085) (lf 11611218085)) (node (lf 9224227823600260169882) (lf 927847081589604380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1663131) (lf 950352989795991572) (lf 1663131) (lf 1663131))) (node (node (lf 9887652990688889487364) (lf 3277113) (lf 792723701618835492) (lf 9887652990688889487364)) (node (lf 90067113590792198824411146) (lf 6862873421732043227152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 11806208975238779568176) (lf 6715389554328785485864) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927719) (lf 6272631650169745866760) (lf 7449927719) (lf 7449927719))) (node (node (lf 97317584773257) (lf 3309929) (lf 936845484885475376) (lf 97317584773257)) (node (lf 61026049810471) (lf 7822320286348798918672) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 9371810775139363586092) (lf 1663115) (lf 1663115)) (node (lf 16040730801) (lf 7010510422517748121612) (lf 16040730801) (lf 16040730801))) (node (node (lf 972861642219094152) (lf 1008913529116033048) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638441930803) (lf 7822257240352062128152) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974708232082422267924) (lf 9371954895824997842998) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056315) (lf 8560136005003482988558) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208417415) (lf 3473693) (lf 96767761547312) (lf 11208417415)) (node (lf 127005875298439) (lf 864793393975787578) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953559213) (lf 6346436652957855711262) (lf 12953559213) (lf 12953559213)) (node (lf 123709622460577) (lf 950356289807319082) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 25840603750407) (lf 3522881) (lf 1044925280752042020) (lf 25840603750407)) (node (lf 59926672416811) (lf 1143993478645252112) (lf 59926672416811) (lf 59926672416811)) (node (lf 11953940565910645915652) (lf 7084369471799921393704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282128667113555558440) (lf 7674638242969750470664) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 3309941) (lf 846774593728774194) (lf 1220629)) (node (lf 35737416605737) (lf 900803493189877784) (lf 35737416605737) (lf 35737416605737)) (node (lf 100948774286038799349235726) (lf 837769590141796398) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528306159701) (lf 7010609501709550452748) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10478164998020038606860) (lf 123156241842204) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1107989974220161190) (lf 9150539907251877609496) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827033) (lf 9371900854828492554298) (lf 1827033) (lf 1827033)) (node (lf 1999036) (lf 738671706507608084) (lf 1999036) (lf 1999036))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 8781587009179482718228) (lf 1204357)) (node (lf 123705863954585) (lf 1144021518340046878) (lf 123705863954585) (lf 123705863954585)) (node (lf 1531963) (lf 1008898681950502940) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 8265096218100487585864) (lf 8120901657) (lf 8120901657))) (node (node (lf 92919001391241) (lf 3424553) (lf 1071960076145508412) (lf 92919001391241)) (node (lf 31338833158153) (lf 1144021520621748288) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216672815) (lf 1116979577059917854) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892547) (lf 1071972722408276028) (lf 1892547) (lf 1892547))) (node (node (lf 26939175854089) (lf 3391829) (lf 8781496947082539794470) (lf 26939175854089)) (node (lf 97318390292645) (lf 7600833256674315042832) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 819749693805674540) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 720654015100207116) (lf 7449960523) (lf 7449960523))) (node (node (lf 10268893331) (lf 3211649) (lf 8781695117560772362300) (lf 10268893331)) (node (lf 1466419) (lf 9371702677753190219800) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 1008916274136809518) (lf 14027448521) (lf 14027448521)) (node (lf 8121147447) (lf 87970460565518) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 765703206855852070) (lf 2483101701)) (node (lf 417827) (lf 878307491996762156) (lf 417827) (lf 417827)) (node (lf 103916399648923) (lf 123151745138716) (lf 103916399648923) (lf 103916399648923)) (node (lf 761883) (lf 950352988990685192) (lf 761883) (lf 761883))) (node (node (lf 10403029131) (lf 3195187) (lf 6494019616045590200356) (lf 10403029131)) (node (lf 128104447385737) (lf 1144030866671910996) (lf 128104447385737) (lf 128104447385737)) (node (lf 1144019871287656606) (lf 9150449838557864919070) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852564517) (lf 8781316786604770230280) (lf 7852564517) (lf 7852564517))) (node (node (lf 88520417992841) (lf 3440993) (lf 846770195682263082) (lf 88520417992841)) (node (lf 26941189349415) (lf 9371765723749927010320) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013001) (lf 9371765739143089799212) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826438094895) (lf 1071944681640542220) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330573011789929414664) (lf 1116999919636250640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16443138213) (lf 1008889885857529880) (lf 16443138213) (lf 16443138213)) (node (lf 696403) (lf 9150422830154240180278) (lf 696403) (lf 696403)) (node (lf 8121131113) (lf 792711603501269006) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 936842191719497770) (lf 13221666949)) (node (lf 11611185285) (lf 136350381572142) (lf 11611185285) (lf 11611185285)) (node (lf 33539064438813) (lf 1144019866924613660) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321693) (lf 116009886548010) (lf 6510321693) (lf 6510321693))) (node (node (lf 9731940491) (lf 3473723) (lf 855774093315080228) (lf 9731940491)) (node (lf 90068884532267569981440010) (lf 9150269686876188377104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 106115557105825) (lf 7600833269868454576168) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638257863) (lf 6494001586253917896712) (lf 15638257863) (lf 15638257863))) (node (node (lf 7674566190327676371080) (lf 3244397) (lf 7231970450385677025328) (lf 7674566190327676371080)) (node (lf 34637770711055) (lf 9150512881256066826256) (lf 34637770711055) (lf 34637770711055)) (node (lf 13624713357) (lf 9150485875051465343020) (lf 13624713357) (lf 13624713357)) (node (lf 130857454665904) (lf 6936741460621285212172) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 2080612379) (lf 1144021517937393688) (lf 2080612379) (lf 2080612379)) (node (lf 65425170178103) (lf 7379562404179991855128) (lf 65425170178103) (lf 65425170178103)) (node (lf 972894631594852500) (lf 7822284280641524072506) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2089211) (lf 747685509006147604) (lf 2089211) (lf 2089211)))) (node (node (node (lf 22541666230281) (lf 3408159) (lf 855781796473192498) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 954865386523361338) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356244527) (lf 9371702681051725103134) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709957996704) (lf 1004406082405629994) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 81605370723237347941498886) (lf 3227973) (lf 7010528451209908797478) (lf 81605370723237347941498886)) (node (lf 33538124898317) (lf 7822131135164449013776) (lf 33538124898317) (lf 33538124898317)) (node (lf 15369674949) (lf 7084387486198430908456) (lf 15369674949) (lf 15369674949)) (node (lf 16712016103) (lf 846751500763332616) (lf 16712016103) (lf 16712016103))) (node (node (lf 46731190542357) (lf 3408249) (lf 882808885621522488) (lf 46731190542357)) (node (lf 91880723694654925561987088) (lf 6346391613663047041048) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 131405666967695) (lf 954863182198259758) (lf 131405666967695) (lf 131405666967695)) (node (lf 1675403390463279188) (lf 846753703007846412) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10551960982613777399830) (lf 139648916504604) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953558569) (lf 9372062965723380514840) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728711) (lf 7600959383852160712768) (lf 1728711) (lf 1728711)) (node (lf 140204578889919) (lf 7674593213570546450452) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 765702107344224292) (lf 1204359)) (node (lf 106113677861009) (lf 864783498371137576) (lf 106113677861009) (lf 106113677861009)) (node (lf 33539064422427) (lf 819749693805658140) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368537) (lf 9372062992111659581512) (lf 14564368537) (lf 14564368537))) (node (node (lf 6198790635083801870468) (lf 3244331) (lf 1044942876427747396) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 1117002671837872200) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691405471) (lf 7822239229252087496734) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925283) (lf 6272523563778688778248) (lf 1925283) (lf 1925283))) (node (node (lf 44531361882121) (lf 3424599) (lf 6936768498711723900970) (lf 44531361882121)) (node (lf 95119232770189) (lf 9371720687753653223440) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877828) (lf 927836086473179180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943819) (lf 738678309214519308) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 878288798419763216) (lf 1071984262045859944) (lf 10671546515)) (node (lf 11289920813158002606098) (lf 7084324427007554584600) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14027448465) (lf 1008919572671741998) (lf 14027448465) (lf 14027448465)) (node (lf 17114800375) (lf 6272631653468280750094) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630618117) (lf 3293453) (lf 846768000148668454) (lf 4630618117)) (node (lf 1466531) (lf 954870334929666092) (lf 1466531) (lf 1466531)) (node (lf 105015911211163) (lf 864791188308672540) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 950362884595482632) (lf 614427) (lf 614427))) (node (node (lf 13624270987) (lf 3326259) (lf 7010528450110397169700) (lf 13624270987)) (node (lf 1044928033423917192) (lf 1144037461594194016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4362592317) (lf 9371873817837565493278) (lf 4362592317) (lf 4362592317)) (node (lf 15638241445) (lf 792721504474628104) (lf 15638241445) (lf 15638241445))) (node (node (lf 114909770817679) (lf 3539297) (lf 8781587021274110623786) (lf 114909770817679)) (node (lf 34637904994343) (lf 9150422809263519252496) (lf 34637904994343) (lf 34637904994343)) (node (lf 7969930299079227113608) (lf 8264979109117012951084) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718443) (lf 6567779557548658819084) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573028832560971784) (lf 734173610880778264) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16443220117) (lf 7084369463003828371480) (lf 16443220117) (lf 16443220117)) (node (lf 1728659) (lf 9371810780636921724982) (lf 1728659) (lf 1728659)) (node (lf 113643491687329514818043960) (lf 8781451897892126474254) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 1098971778305130538) (lf 2617319431)) (node (lf 30239724216359) (lf 927848737836482614) (lf 30239724216359) (lf 30239724216359)) (node (lf 1423172670715166748) (lf 1117005965339246620) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1040479) (lf 950352990869733412) (lf 1040479) (lf 1040479))) (node (node (lf 11611021453) (lf 3244349) (lf 7231970443788607258660) (lf 11611021453)) (node (lf 1053944578930204834) (lf 79167924437008) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 106115489988768) (lf 9371720700947792756776) (lf 106115489988768) (lf 106115489988768)) (node (lf 16040911015) (lf 8560036922513145774088) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252833928) (lf 3162479) (lf 8781496952580097933360) (lf 7674638256168252833928)) (node (lf 91277957943850287122169870) (lf 9371900831738748370960) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13960298636) (lf 9150512896649229615148) (lf 13960298636) (lf 13960298636)) (node (lf 1990771) (lf 6936768482219049484300) (lf 1990771) (lf 1990771))) (node (node (lf 10671579275) (lf 100060054863900) (lf 10671579275) (lf 10671579275)) (node (lf 93696104703966975552176150) (lf 9150449835259330035736) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778329) (lf 7822320309438543102010) (lf 778329) (lf 778329)) (node (lf 17114816755) (lf 87970862792724) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79790579942186610048679940) (lf 3522847) (lf 103364830920760) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 1116994973108994106) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356211743) (lf 7084324430306089467934) (lf 35738356211743) (lf 35738356211743)) (node (lf 942181) (lf 1044951123436044330) (lf 942181) (lf 942181))) (node (node (lf 113810124955787) (lf 3375433) (lf 8560081975002093977638) (lf 113810124955787)) (node (lf 26941055082509) (lf 6346436645261274316816) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302198343) (lf 7379562412976084877352) (lf 5302198343) (lf 5302198343)) (node (lf 16712016101) (lf 7010609499510527197192) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268876947) (lf 3506553) (lf 1071960072789655608) (lf 10268876947)) (node (lf 11215908654132547092496) (lf 8264852997332330070040) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8781650092566125265038) (lf 864793387331960878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007283) (lf 720657313769357326) (lf 2007283) (lf 2007283))) (node (node (lf 105014166282395) (lf 837759151492251678) (lf 105014166282395) (lf 105014166282395)) (node (lf 66524279136297) (lf 864777994168942620) (lf 66524279136297) (lf 66524279136297)) (node (lf 1630359) (lf 9371846814931498893376) (lf 1630359) (lf 1630359)) (node (lf 1148555360443547838) (lf 7674611227969055965204) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 155653) (lf 8523817025) (lf 7010555462912068419604) (lf 155653)) (node (lf 8191075032088930599054) (lf 1008895937332641822) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 66524279021593) (lf 1144001175226662940) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901717) (lf 8265096213702441074752) (lf 8120901717) (lf 8120901717))) (node (node (lf 79791760605869320014209028) (lf 3309861) (lf 10738303032) (lf 79791760605869320014209028)) (node (lf 57727649128487) (lf 927848738507571264) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638576148527) (lf 9150359766565317345310) (lf 34638576148527) (lf 34638576148527)) (node (lf 942147) (lf 950362887279837232) (lf 942147) (lf 942147))) (node (node (lf 927828394321764490) (lf 3359055) (lf 936839987327336486) (lf 927828394321764490)) (node (lf 33538124849165) (lf 9150341744470226436112) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893165191) (lf 9150485872852442087464) (lf 13893165191) (lf 13893165191)) (node (lf 16712016041) (lf 8781496930589865377800) (lf 16712016041) (lf 16712016041))) (node (node (lf 954846693886673028) (lf 3359103) (lf 855787290541670460) (lf 954846693886673028)) (node (lf 12953460909) (lf 6715371531134182948888) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412305) (lf 900825483422728238) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114389) (lf 747685508603494414) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1597579) (lf 3547567) (lf 855774099891798052) (lf 1597579)) (node (lf 1008894837821472912) (lf 1116999921246863400) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 94905178124558541550665770) (lf 954857684640038940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564270233) (lf 9371954909019137376334) (lf 14564270233) (lf 14564270233))) (node (node (lf 1138699) (lf 3359023) (lf 127554087125096) (lf 1138699)) (node (lf 92919941079177) (lf 1144027565989544014) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866551) (lf 8264979101420431556638) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852597349) (lf 720654014831771656) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035389090457605750796) (lf 3391835) (lf 846770192461004842) (lf 10035389090457605750796)) (node (lf 103915460010125) (lf 1116971880478523408) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 6863008545114027376684) (lf 110514274869385) (lf 110514274869385)) (node (lf 200118431989860) (lf 87970325921804) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 1253401) (lf 864780748316999696) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 9150359763266782461976) (lf 12550824083) (lf 12550824083)) (node (lf 15101206673) (lf 1144030862041055278) (lf 15101206673) (lf 15101206673)) (node (lf 17114783975) (lf 6936723447322287325198) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000343173) (lf 3375377) (lf 1098969579281874982) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 1144008874291871788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227824150620029082) (lf 1116994970222805020) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056403) (lf 1004417075240370184) (lf 2056403) (lf 2056403))) (node (node (lf 24740957921293) (lf 3506487) (lf 8781415881189735350308) (lf 24740957921293)) (node (lf 25841543503883) (lf 684626310076760080) (lf 25841543503883) (lf 25841543503883)) (node (lf 4362575929) (lf 9371954882630858309662) (lf 4362575929) (lf 4362575929)) (node (lf 7449944167) (lf 936836692550746120) (lf 7449944167) (lf 7449944167))) (node (node (lf 97317584773261) (lf 3211625) (lf 8781451916583824146480) (lf 97317584773261)) (node (lf 61026184060943) (lf 8265006115321614434320) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 7822284272944942678060) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983758) (lf 738667311950757900) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 720660063086346376) (lf 864780748853870616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 134152365310100) (lf 7084387477402337886232) (lf 134152365310100) (lf 134152365310100)) (node (lf 102762974726248130400632900) (lf 9150539923744552026166) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521933528) (lf 7010609502809062080526) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 882802294725836848) (lf 11208302727)) (node (lf 88859811120685952352403462) (lf 1116992774085738550) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12685107373) (lf 1117015860944044060) (lf 12685107373) (lf 12685107373)) (node (lf 1826975) (lf 950352991003951142) (lf 1826975) (lf 1826975))) (node (node (lf 43432789811215) (lf 3440961) (lf 855774096402137124) (lf 43432789811215)) (node (lf 26941055131685) (lf 954842291477118992) (lf 26941055131685) (lf 26941055131685)) (node (lf 1613893) (lf 1008898681950552104) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 7674611221371986198536) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403094675) (lf 3195253) (lf 1044931877821808688) (lf 10403094675)) (node (lf 35737416622121) (lf 774702701744455704) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806735) (lf 9150593961442522431532) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846315699) (lf 846753699786588172) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478020865789331144716) (lf 113260637044764) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015642742935) (lf 8265069170114444247064) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 9371873833230728282170) (lf 974871) (lf 974871)) (node (lf 16779215036) (lf 1044923084413141012) (lf 16779215036) (lf 16779215036))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 846758101054357524) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 1116979577060089886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11511308765289750265880) (lf 864783491727163420) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510288921) (lf 9371954901322555981888) (lf 6510288921) (lf 6510288921))) (node (node (lf 110511187370119) (lf 3227943) (lf 936852087324147772) (lf 110511187370119)) (node (lf 31339370061861) (lf 1116998271643877440) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216705583) (lf 864777994169073694) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876163) (lf 122608163455032) (lf 1876163) (lf 1876163))) (node (node (lf 9346855575561) (lf 3539279) (lf 7674692302657953431590) (lf 9346855575561)) (node (lf 90671650296583557193433100) (lf 6862963493724590800912) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 40136939708425) (lf 9150593959243499175976) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 936823496532164616) (lf 1925227) (lf 1925227))) (node (node (lf 3691192343) (lf 3473791) (lf 8560226102284798001212) (lf 3691192343)) (node (lf 11879653521) (lf 7822176175558769311768) (lf 11879653521) (lf 11879653521)) (node (lf 15101206735) (lf 1116998268757737518) (lf 15101206735) (lf 15101206735)) (node (lf 2023543) (lf 846764700405825550) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 3260681) (lf 90170691780644) (lf 1089541)) (node (lf 303139) (lf 837764099630121004) (lf 303139) (lf 303139)) (node (lf 105016045559987) (lf 105557411610652) (lf 105016045559987) (lf 105016045559987)) (node (lf 761939) (lf 9372062998708729348180) (lf 761939) (lf 761939))) (node (node (lf 2885804043) (lf 3244337) (lf 6936723459416915230756) (lf 2885804043)) (node (lf 128104447402121) (lf 1117009266760155220) (lf 128104447402121) (lf 128104447402121)) (node (lf 1144019871287689398) (lf 7600923336363444011038) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7315693637) (lf 6124985639985762959368) (lf 7315693637) (lf 7315693637))) (node (node (lf 88520417992845) (lf 3318163) (lf 7231970447087142141994) (lf 88520417992845)) (node (lf 846773498580123788) (lf 7822239221555506102288) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 128107668906181) (lf 7822239236948668891180) (lf 128107668906181) (lf 128107668906181)) (node (lf 1639370194860933164) (lf 936836692819181580) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 31337759285257) (lf 1008895936393117712) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685041813) (lf 864774695634190360) (lf 12685041813) (lf 12685041813)) (node (lf 14027399313) (lf 7084387493895012302902) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 7010528438015769264142) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3522833) (lf 846770199171924010) (lf 11074117765)) (node (lf 125905692598437) (lf 116559171977262) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548349) (lf 954868679756480540) (lf 1548349) (lf 1548349)) (node (lf 2056347) (lf 936830091924209684) (lf 2056347) (lf 2056347))) (node (node (lf 9887652997285959254020) (lf 3326265) (lf 6936777502612443775012) (lf 9887652997285959254020)) (node (lf 90068884532267570048622626) (lf 7084234350616960499728) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115691421873) (lf 6862963506918730334248) (lf 106115691421873) (lf 106115691421873)) (node (lf 6912794663) (lf 6936714436824497684488) (lf 6912794663) (lf 6912794663))) (node (node (lf 114909770817673) (lf 3342697) (lf 1044931877552980016) (lf 114909770817673)) (node (lf 34637770743823) (lf 9150485859658302554128) (lf 34637770743823) (lf 34637770743823)) (node (lf 15772278987) (lf 7600959372857044434988) (lf 15772278987) (lf 15772278987)) (node (lf 15638077617) (lf 6494019602851450667020) (lf 15638077617) (lf 15638077617))) (node (node (lf 972865490711134344) (lf 1116982327987077144) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 31339772796967) (lf 8264979098121896673304) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 9372062982216054931510) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523833451) (lf 846754802519474190) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 1098975076840013872) (lf 13356032135)) (node (lf 819747502366670982) (lf 878307492936286266) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1548461) (lf 756691601904173086) (lf 1548461) (lf 1548461)) (node (lf 123709958062288) (lf 950357389318963242) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 43433863667727) (lf 3547567) (lf 8781695104366632828964) (lf 43433863667727)) (node (lf 33538124898341) (lf 711647909048991760) (lf 33538124898341) (lf 33538124898341)) (node (lf 14295834821) (lf 8264961092519480180776) (lf 14295834821) (lf 14295834821)) (node (lf 108807751456828358694338600) (lf 8560081958509419560968) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46730922074131) (lf 3342709) (lf 8781496953679609561138) (lf 46730922074131)) (node (lf 26941055115281) (lf 1008889885857382424) (lf 26941055115281) (lf 26941055115281)) (node (lf 100949364644900102929465358) (lf 864791188308672558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1675405039932162148) (lf 7231970430594467725324) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10478164998020038557708) (lf 123158389325852) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1107989974220161174) (lf 9371900836136794882072) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777863) (lf 9150593969139103825978) (lf 1777863) (lf 1777863)) (node (lf 2089087) (lf 6936714443421567451156) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 9002947938064399990804) (lf 1335429)) (node (lf 106113677910161) (lf 774711505823563816) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638710399027) (lf 1116985074618007580) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272277) (lf 9150539933640156676168) (lf 15101272277) (lf 15101272277))) (node (node (lf 110511187435657) (lf 3457321) (lf 1098981673909780540) (lf 110511187435657)) (node (lf 57728185999397) (lf 927851487487967304) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823216672799) (lf 1144001175226794014) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892515) (lf 1071979319478042684) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898505) (lf 3424597) (lf 9002857875967457067046) (lf 44531361898505)) (node (lf 103915728511147) (lf 7822194185559232315408) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933166948361) (lf 837764092583591980) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960491) (lf 6936615359831718608908) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671562903) (lf 734170311808974864) (lf 1071960072790048828) (lf 10671562903)) (node (lf 63225610002451) (lf 774702701878804504) (lf 63225610002451) (lf 63225610002451)) (node (lf 114912858284177) (lf 1117002666804314158) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523800679) (lf 1071944681774759950) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 792724804620124198) (lf 4630585349)) (node (lf 1351843) (lf 900814494413422636) (lf 1351843) (lf 1351843)) (node (lf 103916399583387) (lf 136347495284764) (lf 103916399583387) (lf 103916399583387)) (node (lf 680011) (lf 950356287525617672) (lf 680011) (lf 680011))) (node (node (lf 11476770955) (lf 3227955) (lf 6567806592340562624548) (lf 11476770955)) (node (lf 128104984289417) (lf 1117015863829921888) (lf 128104984289417) (lf 128104984289417)) (node (lf 1144019321196298398) (lf 9371810767442782191646) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6778560549) (lf 738678308946083848) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316511015049) (lf 3473761) (lf 8781496949281563050026) (lf 97316511015049)) (node (lf 34637904994347) (lf 7084387473004291375120) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035209) (lf 7084387488397454164012) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503584176538450182222) (lf 1098966279404814348) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10330573028832560988180) (lf 1144003925214478352) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16443138197) (lf 1116976278525034520) (lf 16443138197) (lf 16443138197)) (node (lf 1745107) (lf 9371783759039157452854) (lf 1745107) (lf 1745107)) (node (lf 8121131065) (lf 6936768483318561112078) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221798021) (lf 3293461) (lf 1044928582776586282) (lf 13221798021)) (node (lf 15369347237) (lf 136352529055790) (lf 15369347237) (lf 15369347237)) (node (lf 35738221912093) (lf 1008916274136809500) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241820701) (lf 122606956314666) (lf 6241820701) (lf 6241820701))) (node (node (lf 11610988683) (lf 3506491) (lf 936838887815708708) (lf 11610988683)) (node (lf 102815948431499) (lf 9371630615761105649680) (lf 102815948431499) (lf 102815948431499)) (node (lf 106115624304816) (lf 7822194198753371848744) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638257831) (lf 747672308692598792) (lf 15638257831) (lf 15638257831))) (node (node (lf 7674638247921714299016) (lf 3260781) (lf 7674692308155511570480) (lf 7674638247921714299016)) (node (lf 61027123585063) (lf 9371873810140984098832) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027366541) (lf 9371846803936382615596) (lf 14027366541) (lf 14027366541)) (node (lf 15973613744) (lf 7010528436916257636364) (lf 15973613744) (lf 15973613744))) (node (node (lf 3959660571) (lf 89620801110044) (lf 3959660571) (lf 3959660571)) (node (lf 93694038668630720082395158) (lf 7600923333064909127704) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098997070630109332) (lf 8265006138411358617658) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056435) (lf 765699907515662356) (lf 2056435) (lf 2056435)))) (node (node (node (lf 40133852274697) (lf 3440927) (lf 882803394237464626) (lf 40133852274697)) (node (lf 1035927981061849222) (lf 954870335869190202) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356244511) (lf 774706000413687838) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976446263456) (lf 950363986388828202) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 87420906365067) (lf 3260741) (lf 792724797640802342) (lf 87420906365067)) (node (lf 59927477723179) (lf 8264852992934283558928) (lf 59927477723179) (lf 59927477723179)) (node (lf 15369543813) (lf 8264979106917989695528) (lf 15369543813) (lf 15369543813)) (node (lf 15638257865) (lf 936823494652919816) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190509573) (lf 3424633) (lf 936852081955274808) (lf 46731190509573)) (node (lf 11215908654132681343016) (lf 6862900447727854010392) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8781650092566125297862) (lf 1008906378532012078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1675405039932047444) (lf 8781496932788888633356) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10551960982613777399822) (lf 139651063988252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953558553) (lf 756691601501437980) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023635) (lf 7822320312737077985344) (lf 2023635) (lf 2023635)) (node (lf 140204578824383) (lf 8781397857995132813332) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 792723705108496420) (lf 1335431)) (node (lf 123705863905425) (lf 878307491728326696) (lf 123705863905425) (lf 123705863905425)) (node (lf 67624059232299) (lf 837764092583575580) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101272265) (lf 8265096221399022469198) (lf 15101272265) (lf 15101272265))) (node (node (lf 7379382255801213173892) (lf 3260715) (lf 107762877825092) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 1144024267454660680) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691372703) (lf 8264961087021922041886) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990851) (lf 6567671468958578475016) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398541) (lf 3473751) (lf 7010555475006696325162) (lf 44533509398541)) (node (lf 103915460059277) (lf 864770297587679248) (lf 103915460059277) (lf 103915460059277)) (node (lf 99135164195684672269221896) (lf 954857684640055340) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 747685508469276684) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 756694357259911184) (lf 12282159251) (lf 12282159251)) (node (lf 11289920815357025861650) (lf 7379472332187444281368) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101206729) (lf 1117005965339246638) (lf 15101206729) (lf 15101206729)) (node (lf 16712130791) (lf 6936714440123032567822) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 855775199403425830) (lf 2483200005)) (node (lf 1351717) (lf 1008900885470511148) (lf 1351717) (lf 1351717)) (node (lf 138001528610987) (lf 1116992771199516700) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 1004406080123928584) (lf 1007643) (lf 1007643))) (node (node (lf 11476885643) (lf 3359031) (lf 7231889378995314442276) (lf 11476885643)) (node (lf 1044931881915957384) (lf 1144037459110920259) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 35738356228145) (lf 8265096195010743402526) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443547845) (lf 801728703729385480) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559503) (lf 3162467) (lf 1044928579286925354) (lf 114910844559503)) (node (lf 26941189316623) (lf 9371783738148436525072) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 9150422824656682041388) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943823) (lf 738667308461096972) (lf 16040943823) (lf 16040943823))) (node (node (lf 84122774184073) (lf 774708756306296856) (lf 84122774184073) (lf 84122774184073)) (node (lf 16443023509) (lf 7822239225953552613400) (lf 16443023509) (lf 16443023509)) (node (lf 1744981) (lf 9371846809433940754486) (lf 1744981) (lf 1744981)) (node (lf 136905775554793) (lf 846754799298215950) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 801737501433020464) (lf 2617368583)) (node (lf 88858040197222780681601030) (lf 954863187500105782) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559227) (lf 1144027563506122780) (lf 12953559227) (lf 12953559227)) (node (lf 778271) (lf 1004399484933111844) (lf 778271) (lf 778271))) (node (node (lf 11610988677) (lf 3277117) (lf 7674692301558441803812) (lf 11610988677)) (node (lf 1053936882281627786) (lf 837748699420655632) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 565315) (lf 864783491727212584) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 747672312182259720) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3285391) (lf 9002857881465015205936) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 9150593946049359642640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13557596300) (lf 9371873825534146887724) (lf 13557596300) (lf 13557596300)) (node (lf 7986913395) (lf 7010555458514021908492) (lf 7986913395) (lf 7986913395))) (node (node (lf 12550660251) (lf 107214866432028) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407757334) (lf 9371810764144247308312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729159) (lf 9150485882748046737466) (lf 729159) (lf 729159)) (node (lf 17114816747) (lf 846764700808478740) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 79791760533807327459983364) (lf 3178789) (lf 104464342564920) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 1116999922454822970) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956087) (lf 7379472335485979164702) (lf 69823350956087) (lf 69823350956087)) (node (lf 827459) (lf 116009886122026) (lf 827459) (lf 827459))) (node (node (lf 113810124955783) (lf 3408201) (lf 792724801130463270) (lf 113810124955783)) (node (lf 59926672416805) (lf 756683905322778640) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528711) (lf 8265006128515753967656) (lf 4899528711) (lf 4899528711)) (node (lf 15638241481) (lf 7231970428395444469768) (lf 15638241481) (lf 15638241481))) (node (node (lf 14295408787) (lf 3539321) (lf 1098981670956531768) (lf 14295408787)) (node (lf 106114751766697) (lf 9150296712871999160344) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092016033906830) (lf 954865381221548078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 6124985643284297842702) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282391) (lf 864780749256523806) (lf 105014166282391) (lf 105014166282391)) (node (lf 66524279136281) (lf 900806791724777500) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023575) (lf 7822347334334842257472) (lf 2023575) (lf 2023575)) (node (lf 1148555359906676926) (lf 8560054943508725055508) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 90119) (lf 8523620417) (lf 846758097833099284) (lf 90119)) (node (lf 8191210140627843104918) (lf 1008913529518686238) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11511056563710617518104) (lf 774711497837576220) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5973385241) (lf 9150539929242110165056) (lf 5973385241) (lf 5973385241))) (node (node (lf 84122371432583) (lf 3326245) (lf 134151156957240) (lf 84122371432583)) (node (lf 31338833174537) (lf 954868685058244672) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638576148511) (lf 9371720695450234617886) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 1004406082808283184) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 927828394321764486) (lf 3408207) (lf 1044926379994841126) (lf 927828394321764486)) (node (lf 59927477723173) (lf 9371702673355143708688) (lf 59927477723173) (lf 59927477723173)) (node (lf 8486430125394151096454) (lf 8265096200508301541416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638012073) (lf 7674701293364533772296) (lf 15638012073) (lf 15638012073))) (node (node (lf 1237015) (lf 3383707) (lf 8781505966376422457404) (lf 1237015)) (node (lf 11879686289) (lf 6862945483724127797272) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 927847081589604398) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443547861) (lf 765699907113009166) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335443) (lf 3383707) (lf 882795697656070180) (lf 1335443)) (node (lf 1008911880453079192) (lf 1144006675268616232) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 94905178124558541550665754) (lf 1008900880973791260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 9372062995410194464846) (lf 16711884953) (lf 16711884953))) (node (node (lf 1006739467) (lf 3457327) (lf 1099005863165591656) (lf 1006739467)) (node (lf 128104447402149) (lf 1144027568137027662) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551866527) (lf 9150422816960100646942) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047258181) (lf 6936615357632695353352) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389090457605750792) (lf 3440987) (lf 855777391849963562) (lf 10035389090457605750792)) (node (lf 6936768500368374268044) (lf 1143993478645399568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 7084369473998944649260) (lf 114912455614601) (lf 114912455614601)) (node (lf 1639370194860933164) (lf 846764700271607820) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 13745439023113) (lf 878307490117713936) (lf 13745439023113) (lf 13745439023113)) (node (lf 133603213631667) (lf 9371720692151699734552) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712273) (lf 1117015860944044078) (lf 1712273) (lf 1712273)) (node (lf 17114783927) (lf 747675610717143054) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074084997) (lf 3408145) (lf 792727003643379754) (lf 11074084997)) (node (lf 10773348921001831055364) (lf 1144021519279570988) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9224227824150619963546) (lf 1144016568389681180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728667) (lf 950352989259120652) (lf 1728667) (lf 1728667))) (node (node (lf 80999653353768227677749252) (lf 3178809) (lf 6936768495413189017636) (lf 80999653353768227677749252)) (node (lf 32438747488267) (lf 6198790635077291409424) (lf 32438747488267) (lf 32438747488267)) (node (lf 4362575921) (lf 9372062969021915398174) (lf 4362575921) (lf 4362575921)) (node (lf 7047274535) (lf 1044923083607834632) (lf 7047274535) (lf 7047274535))) (node (node (lf 114909770817677) (lf 3228009) (lf 846773490995888176) (lf 114909770817677)) (node (lf 34637770743847) (lf 9150449830861283524624) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695947) (lf 8265006130714777223212) (lf 1695947) (lf 1695947)) (node (lf 16040927441) (lf 6272640659568023879692) (lf 16040927441) (lf 16040927441))) (node (node (lf 7969714099905612644488) (lf 927848735823216664) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 134153036398740) (lf 7379535382582227583000) (lf 134153036398740) (lf 134153036398740)) (node (lf 102762089264516544363790356) (lf 9371900852629469298742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905708339416) (lf 7231970431693979353102) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 936845490254381104) (lf 13355786375)) (node (lf 100616656707719) (lf 1116999922186387510) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559213) (lf 1144037459110920220) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 950362886608748582) (lf 1843297) (lf 1843297))) (node (node (lf 43433863553039) (lf 3473729) (lf 8781532974780047196196) (lf 43433863553039)) (node (lf 33538393350187) (lf 1008885487810871312) (lf 33538393350187) (lf 33538393350187)) (node (lf 11953940559313576148996) (lf 1116985074618056744) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757368004680) (lf 792708304966385672) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12013707411) (lf 3228021) (lf 936846584397103154) (lf 12013707411)) (node (lf 26941189333009) (lf 819738698689249304) (lf 26941189333009) (lf 26941189333009)) (node (lf 61028197556295) (lf 9371954890327439704108) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 855760899175546892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164980977407000588) (lf 113262784528412) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 135802505322663) (lf 9371873814539030609944) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038938879508502) (lf 8265096210403906191418) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2048188) (lf 87970863218708) (lf 2048188) (lf 2048188))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 7674701299961603538964) (lf 1106053)) (node (lf 88521357598865) (lf 1116999920575774750) (lf 88521357598865) (lf 88521357598865)) (node (lf 94300641436780481776779288) (lf 900812289282998300) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 8120901705) (lf 9372062987713613070400) (lf 8120901705) (lf 8120901705))) (node (node (lf 84122371432581) (lf 3309863) (lf 1044938478381236284) (lf 84122371432581)) (node (lf 26940786647049) (lf 1116999922857476160) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216705567) (lf 954849988058660894) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925351) (lf 116011094081596) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854093) (lf 3342673) (lf 8560136018197622521894) (lf 26939175854093)) (node (lf 90673421238059478307651596) (lf 7084324422609508073488) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 9371954888128416448552) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 8781587002582412951560) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080563219) (lf 3506559) (lf 936852083834486844) (lf 2080563219)) (node (lf 12953460881) (lf 8264898033328603856920) (lf 12953460881) (lf 12953460881)) (node (lf 1712335) (lf 1144019866924613678) (lf 1712335) (lf 1712335)) (node (lf 8121147507) (lf 855771899660582926) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 872488965) (lf 3293449) (lf 1071946882005975076) (lf 872488965)) (node (lf 319523) (lf 878304193461829676) (lf 319523) (lf 319523)) (node (lf 105016045559979) (lf 109955994992668) (lf 105016045559979) (lf 105016045559979)) (node (lf 761931) (lf 9372063005305799114848) (lf 761931) (lf 761931))) (node (node (lf 5033517067) (lf 3326257) (lf 7674593222366639472676) (lf 5033517067)) (node (lf 97318121808009) (lf 1117009268907638868) (lf 97318121808009) (lf 97318121808009)) (node (lf 9371810785588751548574) (lf 7822284265248361283614) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7315693605) (lf 6272559592575707807752) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316511015053) (lf 3375457) (lf 7674692304856976687146) (lf 97316511015053)) (node (lf 846771849111306380) (lf 8264961079325340647440) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502109321) (lf 8264961094718503436332) (lf 119310502109321) (lf 119310502109321)) (node (lf 200118431940652) (lf 1044923083876270092) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 48932092846101) (lf 1008913528579162128) (lf 48932092846101) (lf 48932092846101)) (node (lf 16443220147) (lf 900803493190025240) (lf 16443220147) (lf 16443220147)) (node (lf 15101206673) (lf 7822257256844736544822) (lf 15101206673) (lf 15101206673)) (node (lf 66528440393785) (lf 7674611224670521081870) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 855777398426681386) (lf 13221601413)) (node (lf 11342749829) (lf 123156241842222) (lf 11342749829) (lf 11342749829)) (node (lf 35738222026797) (lf 1008911876090232860) (lf 35738222026797) (lf 35738222026797)) (node (lf 1126021966727823514) (lf 116009483894820) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 9887652997286160605188) (lf 3359035) (lf 801730900873592868) (lf 9887652997286160605188)) (node (lf 90068884478223274941366282) (lf 7822104113566684741648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115691421857) (lf 7084324435803647606824) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040927463) (lf 7674584199774221926408) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559497) (lf 3178861) (lf 96764271460400) (lf 114910844559497)) (node (lf 61027123585067) (lf 9371846788543219826704) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893197963) (lf 7822320301741961707564) (lf 13893197963) (lf 13893197963)) (node (lf 15973810384) (lf 6567806579146423091212) (lf 15973810384) (lf 15973810384))) (node (node (lf 972865490711117960) (lf 1116999920173121560) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 65424767508531) (lf 9150422813661565763608) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470204565) (lf 7379562422871689527354) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833403) (lf 8781496933888400261134) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7305658333200028598407) (lf 3522845) (lf 97867272749106) (lf 7305658333200028598407)) (node (lf 1035927981128999074) (lf 900827140340645946) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1564735) (lf 8264898036627138740254) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 116009885696042) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 81604190059559036492267526) (lf 3178821) (lf 1071946878650515492) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 6862900443329807499280) (lf 24741897609229) (lf 24741897609229)) (node (lf 15369576645) (lf 9150404808059149271080) (lf 15369576645) (lf 15369576645)) (node (lf 13282196222757367775272) (lf 6936777487219280986120) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 46731190509587) (lf 3252619) (lf 855781792983531570) (lf 46731190509587)) (node (lf 35737416605713) (lf 1116976278524887064) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929432590) (lf 900819985864507438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675405039932162132) (lf 7674692288364302270476) (lf 1675405039932162132) (lf 1675405039932162132))) (node (node (lf 1302559) (lf 136350381572124) (lf 1302559) (lf 1302559)) (node (lf 1107986125593821334) (lf 9150593950447406153752) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023641) (lf 9371954898024021098554) (lf 2023641) (lf 2023641)) (node (lf 8523735103) (lf 6272640663966070390804) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 8781695095570539806740) (lf 1597573)) (node (lf 123705863954577) (lf 878296496611885096) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638710399019) (lf 1144006672784883740) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368585) (lf 9371900862525073948744) (lf 14564368585) (lf 14564368585))) (node (node (lf 110512261177481) (lf 3162411) (lf 104464342941758) (lf 110512261177481)) (node (lf 57727112224777) (lf 954873083104755784) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216607263) (lf 6863008537417445982238) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990891) (lf 5460866824533992112136) (lf 1990891) (lf 1990891))) (node (node (lf 44533509398543) (lf 3539285) (lf 936839989206581286) (lf 44533509398543)) (node (lf 97318390292621) (lf 8264916043329066860560) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 864785690750468140) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 720657313635139596) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268893319) (lf 89619861569552) (lf 1098981670956924988) (lf 10268893319)) (node (lf 11289668611578869858322) (lf 6715389545532692463640) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15101206735) (lf 1144024264971190318) (lf 15101206735) (lf 15101206735)) (node (lf 8523800631) (lf 1098966279539032078) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 801732003874881574) (lf 1409392645)) (node (lf 1368227) (lf 900827139401121836) (lf 1368227) (lf 1368227)) (node (lf 138001394393259) (lf 139646432821276) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007699) (lf 74772361183240) (lf 1007699) (lf 1007699))) (node (node (lf 13624254603) (lf 3277107) (lf 765702100364902436) (lf 13624254603)) (node (lf 792726454291169416) (lf 1117015865977405536) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1581121) (lf 9371846796239801221150) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 747685508200841224) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059465) (lf 3490145) (lf 855777394937020458) (lf 114908697059465)) (node (lf 26941189349391) (lf 7822257235954015617040) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906121) (lf 7379535393577343860780) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503584176538450182190) (lf 6272631652368769122316) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 84628054252196339615170568) (lf 1144021517400522768) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12684927125) (lf 1143997876691910680) (lf 12684927125) (lf 12684927125)) (node (lf 1728707) (lf 7822284278442500816950) (lf 1728707) (lf 1728707)) (node (lf 66528306077753) (lf 792711606990929934) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1105927) (lf 3326229) (lf 93469226663978) (lf 1105927)) (node (lf 8412490009117514285188) (lf 878304194132918326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11658630518499585654812) (lf 1117002666804314140) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 794719) (lf 114359947386960) (lf 794719) (lf 794719))) (node (node (lf 95117487743109) (lf 3178813) (lf 90167201693732) (lf 95117487743109)) (node (lf 129205167038635) (lf 756683904920027152) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115624304800) (lf 8264916056523206393896) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577847527) (lf 6936723444023752441864) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674638256168252850316) (lf 3309933) (lf 8560136023695180660784) (lf 7674638256168252850316)) (node (lf 61026049777679) (lf 8265096187314162008080) (lf 61026049777679) (lf 61026049777679)) (node (lf 13960298692) (lf 7822347323339725979692) (lf 13960298692) (lf 13960298692)) (node (lf 130857454665904) (lf 765688909715030028) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 3959676955) (lf 94568939094044) (lf 3959676955) (lf 3959676955)) (node (lf 93696104730989123407855654) (lf 7822284261949826400280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 9150449853951027707962) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056427) (lf 792721505279934484) (lf 2056427) (lf 2056427)))) (node (node (node (lf 40134926016521) (lf 3473695) (lf 936846589766008882) (lf 40134926016521)) (node (lf 1384489) (lf 1008908582051905594) (lf 1384489) (lf 1384489)) (node (lf 69823350956091) (lf 6715389548831227346974) (lf 69823350956091) (lf 69823350956091)) (node (lf 843877) (lf 950367284923760682) (lf 843877) (lf 843877))) (node (node (lf 87420906365063) (lf 3293509) (lf 6936768496512700645414) (lf 87420906365063)) (node (lf 59926403964941) (lf 9150296708473952649232) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670170696942895236) (lf 9150422822457658785832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257833) (lf 1044909887320424456) (lf 15638257833) (lf 15638257833))) (node (node (lf 10182728842672787832836) (lf 3449251) (lf 1044938474622779448) (lf 10182728842672787832836)) (node (lf 11215841098488869093392) (lf 7084261376612771282968) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8191291231262545068174) (lf 1116992771199516718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114419) (lf 855760902262603788) (lf 16712114419) (lf 16712114419))) (node (node (lf 10551960982613777367054) (lf 774708756708950046) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524816023607) (lf 774706000279355420) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728663) (lf 8265042170506912530496) (lf 1728663) (lf 1728663)) (node (lf 140204310388927) (lf 6936741465019331723284) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 801730904363253796) (lf 1597575)) (node (lf 123708011454617) (lf 1008898686447255592) (lf 123708011454617) (lf 123708011454617)) (node (lf 34638576115755) (lf 864785690750451740) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711950553) (lf 9150539936938691559502) (lf 16711950553) (lf 16711950553))) (node (node (lf 7379454313395251101828) (lf 3309867) (lf 1098986071956291652) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 954876383787122766) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200686117047) (lf 9150404802561591132190) (lf 140200686117047) (lf 140200686117047)) (node (lf 8929278100447367282850) (lf 6936606350433440595976) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398537) (lf 3490135) (lf 8560081977201117233194) (lf 44533509398537)) (node (lf 103915728511141) (lf 900799095143514128) (lf 103915728511141) (lf 103915728511141)) (node (lf 99135754527527676485877768) (lf 1008900880973807660) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 765699906978791436) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546503) (lf 878294295977984016) (lf 10671546503) (lf 10671546503)) (node (lf 12550856883) (lf 7600833261072361553944) (lf 12550856883) (lf 12550856883)) (node (lf 1712329) (lf 1144027563506122798) (lf 1712329) (lf 1712329)) (node (lf 16712130743) (lf 7674584203072756809742) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 882796797167697958) (lf 4630683653)) (node (lf 24741763391493) (lf 1008913530458210348) (lf 24741763391493) (lf 24741763391493)) (node (lf 138001260109995) (lf 1144014369366392860) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 936823494854443016) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13624500363) (lf 3408183) (lf 7674611236765148987428) (lf 13624500363)) (node (lf 1044931881915941000) (lf 1144037463741677664) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 4362592313) (lf 9150539910550412492830) (lf 4362592313) (lf 4362592313)) (node (lf 16443547813) (lf 87970057486344) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417976457) (lf 3195235) (lf 1071950177185398826) (lf 88520417976457)) (node (lf 61026184060967) (lf 7379562399781945344016) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 9371783753541599313964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114718439) (lf 6936714439023520940044) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520954929289) (lf 878296495538143256) (lf 88520954929289) (lf 88520954929289)) (node (lf 103366039732372) (lf 8264961083723387158552) (lf 103366039732372) (lf 103366039732372)) (node (lf 64327672045637) (lf 7822347328837284118582) (lf 64327672045637) (lf 64327672045637)) (node (lf 1121531563521933528) (lf 855761998687174670) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4764852231) (lf 3473689) (lf 96767761121328) (lf 4764852231)) (node (lf 88859811120685952419553314) (lf 954870335600754742) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559227) (lf 1008922871206674460) (lf 12953559227) (lf 12953559227)) (node (lf 1843423) (lf 950362886474530852) (lf 1843423) (lf 1843423))) (node (node (lf 774698310208405636) (lf 3350935) (lf 8560136017098110894116) (lf 774698310208405636)) (node (lf 8633913990596238000266) (lf 864770297587531792) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1614019) (lf 900812289283047464) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 6567806576947399835656) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 3342703) (lf 855780693471903792) (lf 3422724115)) (node (lf 1450033) (lf 9371954874934276915216) (lf 1450033) (lf 1450033)) (node (lf 13960249484) (lf 8265096202707324796972) (lf 13960249484) (lf 13960249484)) (node (lf 7852679219) (lf 792710507479302156) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550627475) (lf 105564055535644) (lf 12550627475) (lf 12550627475)) (node (lf 105015642841255) (lf 7822320290746845429784) (lf 105015642841255) (lf 105015642841255)) (node (lf 729111) (lf 9371846811632964010042) (lf 729111) (lf 729111)) (node (lf 17114816699) (lf 855771900063236116) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 79791760605864921497911300) (lf 3195173) (lf 107762877497400) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 1144016570873266234) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356146207) (lf 7600833264370896437278) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 122606955888682) (lf 876647) (lf 876647))) (node (node (lf 711647915559436422) (lf 3424585) (lf 6936777503711955402790) (lf 711647915559436422)) (node (lf 33538393350157) (lf 7084306408210998558736) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893181639) (lf 9150449844055423057960) (lf 13893181639) (lf 13893181639)) (node (lf 15638241449) (lf 7674692286165279014920) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268876933) (lf 3187075) (lf 936853181466918968) (lf 10268876933)) (node (lf 97318390276241) (lf 9371657641756916432920) (lf 97318390276241) (lf 97318390276241)) (node (lf 1712209) (lf 1008908577555300398) (lf 1712209) (lf 1712209)) (node (lf 16712114389) (lf 6936642382528994508814) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282383) (lf 878307491057238046) (lf 105014166282383) (lf 105014166282383)) (node (lf 35737953443865) (lf 927828389891653660) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002143725928598) (lf 8265069192104676802624) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1148553160883421374) (lf 8781415872393642328084) (lf 1148553160883421374) (lf 1148553160883421374)))))))
set_option maxRecDepth 524288 in
private def p37089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c413686d507920f7c7858ef10d4e057c91b84191dfe0ee478885c30f6e1d7c91e839aa46f482410192131dca0a8c42a8f07046a48ac12b800f04e21b6c787871504da0f7c778804d1d4602ac1e49243240a3c2490d8eb1246e48bc1dc88b51dfe205c179889b05a12156101924310a948ae90d8eb10d7e3c4490482030546481435d853d24563bd478587b70d421a249098ee524863c2401f84dd046a09bc138805700d23aa4056923f24723c1c1ef8ef102be1d7c00687712476203291fc3c924363ac435f8f112412080c15192050d7614f49158ef51e161edc350924310aa3c1c1ef923ea4270a8c11a924104ae1a243459212a4870a8c9048235046208cc7728ef12482095c344868b04de0e7c16d5241801e0044138868f05b948e620b841f1de2488e1d58efe90ab486c90482030546481478488551e223bd411a9239009a095c35d8f0b0f6e488a91fcef10ebe48bc91ec771116248ee4bf8962a4473ac42e186b1007e137491145438a86116291cd20904060a8c902855ea46f3ac478885c30d6200fc26e8ef1245e22c440788ef09d5215610182a324363ac49048ef5046a1afc12b804d07660ee47518ef11dfe078c0af8415079612e41cb88b1101e235c22b830b1e19080e42a8f11040648d61dc8efea45f057c1cb51f5868e47d4772420384063c1c42a8f11245e1054919c3b31de148be9048ed9040648bc772921b1d6248cc75181e3246922de40c88b6a46b08d478391f51e1a0c2c60c51f586aa0d4c8fa52339db2482477a82031e0e0f4442a8f110d7e08bc90d8eb1046a013405a825704ee0ac41d98f0b1de21b1c0af83971166204c445825f06aa48c616e871d1e1d48be9048ef504063c1c25c8ed907a2215478886bf045e486c7588235068e105c4088ea3009a095c13b82b107663c2c77886c702be097c90f83969023078c05582f308ae150e16582c9a44e235a101d22f10aa3c441dc8eff1e1a080c77282f50e221afc76c822f24363ac49048ef5046a095c13b82b107663c2c77886c70d46057c1e68419072e22cc45a8813102e222c44d825f05920b42101c8551e221afc76c822f24363ac49048ef5046a48bc12b827705620ecc7858ef102be0f3410180a5017202d47548ea300ba00dc2a1888b10262044459800d0d0a0e6a101ceb11de2057c363822f1c82391416e82d90d321c8438e841308763c3c1cb88b31026222c12f854306ae015c754802b02d217ec1018575021148be02680550abd48b6458897f118d489668b838b1991215676c921b1d62482411a88551e160ac435d920504ae3c2401685c32449215677a87b70d4a0a2436388550dd148ae2de85c31e1248a626f80550d8213da42acef50f6e1a944a2881312a225943b686830e4a3c322ebc6190bad207640e8854a44f25fc44b52258d62137477a87b524471dd44b4881911ea13aa910c7b50ee1486e90d8f0ca43f222c90ec9811165486e02892091dea08d490e8ea3076e0ec41de8eff1de23c44119875f0d56486c12b86890d161aec78587b70eda258c40788891162486476c921f0732104c20c8ee5016a0b7a90fc3c904dd48661198289079a486290dc75f0466486c77a521da4123bd41d883bd1de23c44119875f0d564854902921b84ee0a8c1588ed91e160f343db876d12c6203c44488b12433150c90bc00907354856061855ea42709c4908c01905b9483e40b89530e5948362a5855aa41707fc11152099e1a0c7c77f83211d460c4c77280ab0e220b8c9048eb124163bc41d98f110d563ac401b81e301561c44171872d019a255c41dc92d1075482e01b81e3015608c420c82d1112e203c41980cca4131c4411883b1077a3bd47788f1108321aac3af82d1112e226c407881711ae258c45a84590eda0fdc1cc520792de23ca902c23500aa1b0412b42c98d8e0b24786872912a2204c4a286e90f723bd2901c4d11d8948061e68ef4a3ff254c8fec96f110147ee357803d049147e639080bf05bd47de2188efea3eb3aa478780b923e71c7416e51f1912e25fc4a751ef846201741a48260a3db21148f5c98710e1041e2f3887512ee246a082c1050032041a5c2c40107ee100c5c251e99dfe131477a51e780b61b1c1304ef98f721ecc77c51e58cbe19ac3fc86490ae9478e17384191a2947864b08900a3bf3b6477583331dc9477635e84f6a3b7197c30f8670a3b3197c2c685470aed14b605a831701bd148e29685230bfd475e21c83a90d2e0b828eac69705b5474e8d6820d23a3076c01545438d8e098a29ec5430bda14f238dc71b0e32193a8e7c6250395473631281cc8de3260c48946ef8de219dc37751cb8caa171c0f391c9922a25dc43451c78ca6079c33491c590ce260c498454f8a9e15f28e1c7d70d3d1fce33185ff0fe6193a8e0c66109fe151c2c58576a37f13fc2bd51bd8fbe1ff28ddc5470aad46e67698ee705123bb28dbc71d05c146d632e86130316100c0fb91b3837246c6438898710b1110e3d384b0886f189c0e641cf88860b7c21b864e838b073c2f881c4888710d405e82de8883110c3268440a35f1c4439351ad8336076410651ab86d245228d4d1a91886113c61351a988a2115469d51a78cba074c31551a583ba081a315c47b2345176e2d985db0c5617228d1c19103e5468605980b70c9d467e118834f082e0b328cec22d0489) (ReplayFast.packedGroup 6 0x10d4754805d1e123bfc1db83b907563ac47888ef102be1d7c1e691d58736487c12e4f09885e3b941018eeb089a478c7788e4387661faa406c80d001910d677a842f1dca073c68a92391e0e080c77580b11d46132468b84351dfe478c77883b11d62078c60c4435899e3b12217c00304ee080c77582351dea10d426184bd1dfe3c1c1db842f07720eac7588f111de2057c3af82331c863b6492a83cd073622cc409888b04be0974365805d24a5390e77a82031dd610d425e8f0709863bfc2178e3f000608d41538f0905b510d671f81cf04063bac11a84351e0e390c76c91d5003202d405c8ea302aa3aa40878b09161e0d14787871d0db60b6c24c8274a3ab390c76c8003054e38fc101823505ba3c2638e87529c8710d47838e3f1dea08d472183cd1de210e416c84351e0e3bd472183cd1de210e41e48e3f046a00848ea83a89c8738fc0e782031dd6390c05a80b91d460554754810f067a2c22721c4351e0e38fc0e782031dd608d416c82dd0e3a3c3c19f8d170932344a21ace3f039e080c7758435016a02e475181551d52043c1a08b08886b390c4078889086a3bd4001827704063bac38e8f0f0ea60d0c1538ed9045e0f44365825e9c8738fc0e7800304ee080c77582351152390c1ba83432461390e0e7800304ee080c77580b501723a8c7548341021e0dca720c34306e910d621a8e3f8496000a576c43d0fcd255611783cd073122c64b788da90c707fc76241cf84063bac0e78eff06023c3221ac23505b9073e17182031dd60edc7588435006e00fc7518f091e1a0bac77282351c82391405a81ce886b0b8c1db8eb104063bac786830305d63a8c21a8ee48aa71c7c327443587563bc41dc8f111dea02d411a8e411c8a218c2e18f09039f154c0e7871f0c9e10d416c48638ebe3c3435580b5046a3904722867b10463c242a981cf0e1a1dcc428c72512ce209e4b78952904b19ec411c4dd0d62170c27548118f6e1bba350c6170ba9000e1018eeb046a000c17186a104ae013475183031e191a8600182e3240a3c2426e82031dd61a8435f8f0d1e220c0477f83b707563ac47788ef50b8600fc408481992fe22c22ebc82510c5000e0018ef48b8319242ad4457903a25aa20ec7b50ee90c6603685fe8007080c77583191dfe130c22b8f111e1a1aac0018ea30b823bc41d88eb103c6116c20e88dc8b83115c7888f0d0d561d7c2e08953102e259c20d45c188ae3c4478686ab0e5d107640c89550e5d106e3da876c859323d4057c95d12d1000e1018eeb06323bfc261804d0bae0c6c77292450462000c75883b11de2106490d82c908b1000e18c8eff009a175c22b8f111e1a1aac18d8ee50e2208c492280c31c8638fc00185c101b61cb44a7880f112e486c16784170836107405780ad1e0e18fc7548ec5124624940ff882710462114439812303ea2bb2001c2031dd60c6477f84c3009a175c22b8f111e1a1aac18d8ee50e2208c492292350e4e253c4a9880f102e225c4288967059e1dd4001800b080a05e291ac4571e223c34355871104063bac919c72706ea236692889508baf080c11a82570d761d6218cc4571e22080c77582351c820edc7588ef5063201341928257240a1aec7848f0b0b860a6c3db8cd50bae336218ccef507563bc41db8eb108ae3c4475180370632481478484dd0d62170c408c4eb0cf7057c3af823311de23d440788191162214c4b4881107350c661d58ef108ae3c4411983191dca4914786871101561aac1678897101e253c33d48118ee20ff40bc467b8e523c3222bd235102248cc18d8ea30cf648fc1018eeb077a0ecc7588ef51de2078c01b84c30466057c22b88d711b2236c4078813102e22c44558851245e0dd41fc8176a47f104c33d8203102248cc18d8eeb046a495c05c91b705c23c3c34792591db208bc36583b31dea3bc42618281249e48fa92cc06904e1495e75182031dd63aa408780a7077a3ac477a81e3006e130c0638379106a49464c088aa8cf720441018eeb046a19ec20992551db24944138801900d246dc75483451e1d49561018eeb046a0cfc19e92539e1e3aa405c91b6a4a3080c77582350d1e1b6c1708f0f01720d14754524f87920f34926ced9249709b413780190d1e0b8233dc81124660c6c75182031dd608d41de83b31d623bd477881e3006e130c119815f08ae235c46c88db101e204c40b88b1128a2144917839d02ee0f241e6867b0d020fe41fe8ed90dd2492613792418daa3c2a919c8110d7e080c775823504ae0ef41d98011009a3ac477a8ef11d46078c26182332466115c46b880f248222c476c83cd245d48ce11a841305b1204635f82031dd608d47728231248a48cc12b83bd07660ee40268eb11dea3bc477f8ea3098610644085233a48a3b941188f0d0e220ee477f92332436225c44d83bd0766203c40b8eb11de2253c45a815f073a19ec39452339dca106491952459dca080c77591df066e49140348ea8a48f131c40852459dca080c775823523be0ce413886db1e1d25664108958a47f48fc1ba524392fe222291fc8ad04be223640b888ca3ef47dc772521b85c6486a91ec88912fe22a291dc4e30c9d48de34f802b04d61a7c01587a92457068c1f8521b859a48263888f0c90ab260444c4203a4363ac49048ef5046a080c15192051e12490c9098ee510aa3c1c9158257001e)) (q (ReplayFast.packedGroup 6 0x21f443f897f1302225c46487350476000c767822d23c609bc00d80690d221b6c1d48ea91e1e104c056871506a20b4a431c0031d9e3bfc171822d04ee0dfc3e0887d12fe225c46b86db10c63c3c7548ef98e2a0d4405682ce91af10740d28eff04ee0b8c0018ecf0f8221fc4c088c90e6a21f44bf889705563c2c11d822d04ea006c0348ea9015a203c209920905a1203e001823b07521d8c1e38ef911ad1cd677a83c907be101c25c8f06883b0b8c11d841d1dca482c76c880f00d21cd477f91e306fa0dfc8cf886304e91cd639a841d1dca0c8c93580ab1d45467e39a920b1db210747728ef507be3c1c3e48eff0972105c1cf8d7a8e6b08ec9058ed9101e49b478580692482107477282e31dea000c76787351dfe478c1bf886304ea0f241ef8f0709724992431c06923c649043e0887d12fe225c34882690db63c3c38a919f1e0e49bc0108862a4df08ec0018ecf045a0ea420982d1014a218a8f1d2410f8221f44bf8897047609c413686db07be478a936c6d505564962920cef50476000c7678277052a49041384735883a3b941918ea30156000c76780391e1a1c44357920b1db2203c171823b045a091443e887f12fe260444b88c905a21cd47838485069e11cc78786db24b20aac7858ef5075e10243db8f108e6b10747728f0d0e220b8c0018ecf045a0c8c75180ab112e0b44209895b24163b64407806904760f7c266826d04ea12b41bf86910d861b6c3f683a91e1e008439a85610205203e9058ed9083a3b94754880f069a0d447838f0f0db60e0492f480f883a3b9405682e300063b3c116926d0f8221f44bf8897101d1f060018ecf045a1f02936cef500063b3c9358eff24163b6420e8ee505c608b413b82951e161b5492f8f070a8712e420b8542a4d7107477282e300063b3c11683231e1a3a8c357871100720b3c44d896f11020922905c41d1dca0b8c77a80031d9e09ec934920b1d52491602e8349045a49ac13086770cfe090c9229262a4d708b4444888b12fe260443e8899048619e4931526980063b3c13d82e3045a3c1c1a383d10f923bfc918897f10fa1f063e082428f930b8c0018ecf045a0c8c78687c91d45482e901920b1d89488e2f685ef23c923764ae88dc91af059c11d80031d9e0ea43ad87631e221acc91188d6a4cf1f4c3f25265845a1aa43dc8243081221fc4c088c8a4c702b41a482cea3ab0d2c36591d4a4c347a422c525f84760f7c137520b8272482a92ec1ff0955495e3cf86230e121f1220ec41d249f0c5c75183151dfe3ac40f182e31e1a000c767822d0d5e00e477f8249110225bc46d91e908b510760018ecf045a0b8c78686af062e3a8c01c83151dfe0924927888112de254c11d83b51e22495c20e51d784760f7c1d491d70d22006413a441d82ce000c767822d0d5e00e477a8249110625744b481850b7a107292dc22d04f60d5412f525780063b3c35780110e5a1c34170525588363c42927c0031d9e08b435780391dea0924440896f11b6104c21c8f0709721162923c0b905b948c64448897246113ae26e84ea90c7218c07f5245a44e21f247bc92d11ed47de0018ecf05de0c148fb523fa48621f23e4c71101561f2491382cea4731b1c3765235860e3c32918c347082e0b34165867f000e0992911c883243f25744b4876ca43713742e184e8a42f1fb4256520184761a3c34b827500360ea28f1cf0f1e0e467e38a919e9e1321fc71fd25106e9204e11d881312db006401082750d220ea2409c23b12da09d400d806907523aa434b8337102525b634786db05c23c3c19c8ee4928f000c76782fd1e19235e11686b3048522ce38787269043029c08780c6902f22044b788db08b1204e1708ee4901f482416747c990fa000c767803900063b3c11682490f831abc7864435904225b2101c7c10bde1f220e7c96f128d000e00181cf054e080c3ac442f80d209d20e7c42f0406477c76c8ee50462073c00182771dea205c21a8ef1079a097c4458813113222cc4078eff0832255434182cc901f10bc7728231076e3ac40af839b0ebe0ee4788443584063bd477584350986488a21ace3f102e10d4217820323be3b6477281cf000609dc77583ab1dfe093c1d88eb11e1a1c448ea880f1152235c1b98f0908b547561188889112e098400382ce906b260441a48178d02000c101842f23be3b64772823104ee478c9008eff07560edc7788eb1102e057c00391d4a403478c00182031db219fc77a842f23be3b9411881cf04ee3bac2619201059e001c12e8889101e22a41ba520184063bac77a84c323c6000c76c842f23be3b941188277112e22644078813118e222c204825d000e205c77883b30f6a3c428f1c00304063b6433f86771dea10bc8ef81cf04ee3bac1e68ef107563bfc26192331e193c2608581e301be3a8a40bc42f0406477c76c8ee50462073c00182770cfe1a0416788991136204c40b8ef5111622d41e6921704b910d6001824b014a10bc10191df1db23b9411881cf1dd610d420982cb112e226c407881711ae22d478486811dea255477883ab1dfe130c22c4f09814a10bc7728231039e080c8ef843508260b2c44c881311163b64001827704be47bc75480b124023ac47848eff0756478a900c3b123c748047784f099d4610bc77282310406491c77544358006080c21791df1dea3b64772823104ee) (q (ReplayFast.packedGroup 6 0x480443184bd05c23aa477280ad1df20b3c78786790d061b6c13a801b07521d8c92a44bd80d210bc15f826c887f0aec4a38eea86e73bd40018ecf05763bac1468372866b3bd415d8eeb097a000c767828d06820cd477243419dea0aec77584bd00063b3c146834109723aa421f80b51d460dce17d810f062a10c41b9443f85963bd40018ecf05763bac146823b087d12e61658ef500063b3c15d8eeb051a08ec05c843f85b20b8c21f4431a4a221fa1a0c2cb05763bac11d83430682494a165cef500063b3c15d8eeb08260b2c78384bd09723b942188eff05f2205c18a469187a21b2c92d442f8daa10ba25ccef505763bac1658f07097a000c767828d066b0b9419a843f9e120c521f1ce3f11310c5677a80031d9e0aec775828d0f810b2e2098439085a3bd40018ecf1dfe0aec7758ee505ca130c146843e8577000c76784b91d4600e41f182cb045a0aec209842d23ee0904440896f11b6498477f42bb8f923bfc8cf83e30f8221f44bf887f1302251444486971dca25b478787490d221f2477f919f07c647a4165831500060aec9018cce8d2308ec3e48eff233e0f8c3e0887d12fe21fc4c0894511121a5c772896d1e1e0b2c1ef8691101d25b6165889707c63bd411d80031d9e08b438a91d51df23b6475483df0d2201a413a8f0b0d861aa4458c7b90dd11a5e1f182cb062a08ec0018ecf045a0b6416d802101721a5c38e83a923ae3aa478783c91db20d5c02e825c8f9312e475183e31dea000c76783af24163c4444088830d661ed44b7895d12a625a478683090eda1a0c39344b9862a08ec0018ecf09721074772924d04760c5425c841d1dca1f247864863847625b2407cf0b0db609d400d880e8f931c440018ecf0d5e0f8c39a87c089730f8c16580031d9e10e42168ee51dfe0bb43e0888112de254c78686af235d0f8e1658ef500063b3c13d82951db21a4478542cb87c60b2c0018ecf09723bfc218924d1dc912e616580031d9e0bb477283e30596000c7678431246a3bfa165c3e3073e0b2a219c8b111010b2e21984b904ee0f8c0018ecf05963a8c01c87c88597218c21984b9071209dc1f184131e0e0c5477a80031d9e08b429680df1dca02940588ea9069a344c16583d111363b644b782ab11023c2c354824290c710cc25c827707c600b43e4c4b70826000c767822d08ba090440b8efe897310cc25b83e30826218c22e8eff087f205c3e044339e0e0c5477a823b00063b3c219843f1c8a0eb477f84b91a4e333c1e887c89c8b0c547838433087e3bd44318ccf19960fdc23d83f519b231ac5c0819511af189c0e548639dea08ec0018ecf04f61f2614a92491db110fe1cf83e288670f8c78383151dea10cc76c83d1073e3bd425f8d26886709dc15580031d9e3c2c354843f1dca0f8c18a839f08263c1c11d80031d9e08b421982750db63c3c38a834f059a226c4b78881048510ce7838ef51c8a01a40358ea9069a345c68984b908f63bfc63a8433041910fe1f18f07062a3bd411d8e45086210fc77f84b9073e349c1e88ed91a2e124c6a585431e1e20041ac86dd23c5150e36d871d242209d21f1cf07062a3bd411d80031c8a1f2443182bb0a863bfc25c919f071634d451984171dca0b6c16c8d172402006400880b909160f8c8e98c7a8a87150c3e48f0710c60ebc77a8f0b1e221edc18a8203097e35242698ec48a8708ec18a85431e19218e13b83151dea08ec0018ecf05563b641e891f511ae218c77f84bf08121ed41d78f1090c708ec18a91f51dea0f440018ecf045a467c3e0887d12fe2224918825f1dca1b2c787871d05b51f2678383151dea08ec0018ecf241209ec14a87c91db23c2c772926d1d520d344318eff233e105c68a48639dea000c76782951e16218c78652099e0e0c540018ecf24123b949078eff248249361788f0ca4830c5477a8ec509a612fc667520fa33e105c66652099e0e0c5411d80031d9e482416c80b51d460c24786520b80063b3c11683af075a3c4475886b3007a091a904c3150476332416c82db23ea006434782711db11f2618a8ef50476000c3e48ecea3c710bc75447c984f60b6c76c868f0f91467e00192351d9d235e11688c7119625fc4ae88891106097c12e86770002091a431c0031d9e0c5477a823b045a09dc13d8ed90daa49b475485430f923b9438880ad069a0b3c44d896f110247ec1d68eb08f930b6400c82708a87000c76782f106123b94751841d816a0b6218ac41d062a3b941918ea305c6000c767822d1e1a00e43578ef50a863c2c14a8245110225bc4a991ae8a87107418a8ee506463a8c0018ecf00723c3438886af05c63bd411685430d223b6413d82450e6b483c440469184760f7c36a82ab04dd150e20e83151dca3bd411d8f0724d21f2476c834d0a850f860ca83e10955150e9368ea8883b150c77282e31e1a0c5c751841d034a1cd43488f108e6b000c767822d1dea3bfc3578039049222044b788db10fe2604464823b23d21ed422c84110816104c13b827b07924932348c5431dca0ed4927454387020b8c77f8ef500063b3c2a18ed904f61f0443f8981119210740d2869106963c3c26284110f721d24785469180063b3c77a827b24d247a49018cdc8a873bd40018ecf1dfe0b8c11d822d10c61a4414a8f0b0daa49b492f8ea91e0e02b41a685428d2310740d282e30f82) (ReplayFast.packedGroup 6 0x1d40828ea487d7185466a43e987d217f41f552d78caa05cc0c58f06a5ab4b249568cd6a5a71e9c92052d18332186c0e452cf82d605cc66a92cd8b6a1e2c2ea519f8cca467a788ca15251e33644028f10a593333c9478cd925922e0420192c7259a2bec94c861d19a2028403a8ebea59b4b0496352cb8ae60412964d2c70cbe4ad2963cccf251e33644048cd6a58b12948ea52c3812a4732960c65f142d023e047808700554afe1c784daa57b198c3e987a7093e1fea95dc625039123464c188d0a573261c45e52b58c4219c2959c9871232179a958c7a10f4a1a7a953c65f0b521874336524f931a49364b0890a9997169c2ad4a159996301c50a924f251e336495385eb0bde18049598afb249a31ac32e81d303224ab466b861d0c4218546688b8119aa01d41fe865502e63c1c95881b8a49b4a3c66c821919ae200c9268cdaa567085495a8c6aa54f4a9c63592b515f64ab466b821f17024a3c66c83fd0c264ab466b865f0322074c32e866d25664a3c66c83fd0c26064432e8495234621c42d4898719a2216495bc07503714ad60c881d30cba4a3c66c82210436335c5c0860b10060ff4959ccdb0fa64acc0da8859130e21c48d1849119914ace0b98cd508d24abe3c587e4a54f4a3c66c8665042a08641088afb19ae2e0432b860b0ca6200c0c683fd19b61f4c25087fb0ffa17d439887431992334c2c280e70cd224bc499898712ee241442e856f036a13ec0b5817319a21f2466a524f942a301c6658ccf255e4a9c6358ccb251e336466783f71012335c30e8621042e33440508b8115f60e4492780751dcd4abe9478cd9199e202466b92258cbe49ea50acc0719964a3c66c8a1518d619740e98191244a18049538ccf255e335c3108615170233541fe81730caa06d478392b190b21da44c38871234649e42438ccca55f4a9c66792ada51e33644018cdb25571f4c954c4690fcd4a9e3008191251e33641fb91a710e2261c42c880919ae188430a8b8119aa4a960b981b4a44b489466b92998cbe19c2912cc070ca64a3c66c860b2532333c0e9865d1006336c33192a5071e489457d8491234621c44c3892f0cd24a242bf858519a2334c3a184ff0a8e15d2952d299199e4a7e23484daa5334a3c66c929d19b6198c4049298a53b4a3c4028cd8942b301c9478cd9199628542f88601253a335c3108615170233540c683fd0caa05cc7838769253e4a8623487eaa53f332c5c0818d251e33641fe81b510b6260c4338ccf24b633348d2880519b54a762f885ef251e336494f880324ea336a50bc5af0ce52856950929d19b612843328a15142e1f4c3fd87fd0f424844951c7890fc54a863329299253f4a3c66c8809199d4a763329299251e200c66c529ba51e33644028ccea53319c466b51a58cca129c8d252978302175294ac0c302494a4e2cd857aa5231e7c3e1527988be49e2947c781142a285c946c2030df61bcc945d2870d3e1f543f152858cca4a12944c6090b0e19a28e1c6fb23854a1e3eb87e2a50b126c8d248818b6a220243dc8ed10f54a0e2d2866ea387470c3f148c192ee2302940c93324ff25dc42e527d8f3a1e6434f527b8b4619b293cc7d90fc9259e4b78966a4ef1d0c2ba52758cc61284103864d0ff5482632b81d70cd224bc4c3818b09164822939c6692417482c43852718fba1f6c34f526f8b6a17522e8c4ed0ba149ae0c88f0aa4d323a471f81f4a4cb030c0f552618b6a174292fc939126d496e0ea845103d149560f4925392da216a44bc1d30316225c0f95251a36206d2051c18b1e150286050800f01453aa637d8ea8a49f0da4664521791da24ea3bbc79b0cc61ddc3be87d3242d49362509234a49305cc76cc5b31db149163cd92418cc648d63e987faa4630e7c22252178ff2484639d873f0d3d483e31381c8a417261c497520990e207ca901c665093a068410352018f1a1f1a751c6271d4547de0ed80f504093c1e30385b31e0d47d649b91f3927223a28f4c16b077d478e3cf91df8c461c0c3e34985930e26128ebc7d90fcd47561cf83eca33f128c0d091a49e23336c291c4a50a453c3e27f85409e17197423a81d703e53c26489898311f924564bb89149e0f17240da8eeb9226260c42d4ed98b9224544bb886903d13aa63cd86630de61a7c3ee873b0ff13a8e0cc81c89c8b1ddc3be869e9c7f24e443c496d9306219a4b4c871130e23824a3c1990f4e0fb246dc3f720f922660e991a7112f07a4444c871130e2192440c6190ba9218e3cd88178f0a204e30c87c2901f18343344245808209123e4c4ed0ba51a6e201861303711a5e05a91f28d071b7c36e85fe8a471f7c25ec7a70ff512e635287b30dd110fe34d868f00ca09c21b9c93910c10d0640c887c866b1ae4291870a863b08e405a831d05bd0c563f78736859704bc06f42bb866a10fc18a8ef500063b3c15d8eeb051a0b2c8ef887f130222ac264837485970dcc75483351db20b2c21f831510fa25fc4ad88891dea000c76782bb1dd60a3411d822d068202e478382e1236e1c34787833f0d9612e412f8737096e0f2490b4373866a3b64165843f062a21f44bf88891dea000c76782bb1dd60a3411d822d067a491402e8ee504c21b2c78791b7016a3a8c2648372866b0b2c21f8315110625744b4887d12fe225c15d8eeb1dea08ec0018ecf045a0cd478383df1026)))) (q (q (ReplayFast.packedGroup 6 0x4b3c45e83ea92271e6c98e48bd973634d40ea88bd1a96198c3e9879b0ff21d0c6a191cb0c32188c6a28d410b02244a8e5c79b146628c48f248bd973618340ea88bd1a4e4c7c30c86231a8a35042d98173122615fc2c08d430a8e155c2ad84e50186472a489c1730b6618343298657101e24c44c18867122607a42e49301889a4ba63b487ea917b2e6c1fc88bca5cf1e6c939c627263947963bb87c29233246407e4e398e06334271bc79f0f8d33463c082029233189c5188a3312031e04430ccd70f86080c3cc91c28ab3083c0ca866501f208140ec81db011e10da07ec3eb259e352407e92731a8e197c5cd84050c264a9c6a080790ab2352c3e9886118f612f450b8d27161e02843c9818d1c7238dc6688ebf10b2217c4c38961123224042f39325252e13e43368d430bde1d0c8f24559a59e352407e92731a8e34d40ea865b0f9e2e6c1f592a71a8201e420286130b46197c33686151a8a16cc32a81730362216442d89871306248c43389130c7e079c2e38545018613942ac4a178cbe085c50b52739736184c69a88031a961f4c32981d512f71f9c3f1844d0ed21e2c9248d4481fb03f46a492cf12f64be46a351bf80ee4ba24bdcd3503aa194c63d88031a961f4c305865d237e2c3c4858d430b0a49cc4bd51bf8fa6198c63d865d146228cc4858d4312f621c44c3892f0cd216046a087e7012a1f8c3bd8789077648448e785fd0ff125ee3e986630cba4c0c69387a70ff611bc98081f49217198c3a189058ff21ff43d384aa81fb03f495a8d4681fb35244858d4b0fa612f4693879307d60fec30586530cae28c45198905161e4b9c6a080fd1a8616143348937127225ec3f187690ef61e243dd92110dc6167c3a740fd961e12f4693866514620fac3a18593237e1ff407e8d17072207fc136836704b640d2973c60b0cae1f4c3729289126e24e44bd92e6920b065410792c3041e35243058657032a350499b85a71209441630d9310920b1f4c6a484bd1a4e1e4c1f583fb23ba241225ec665095212f2482c7d32672350c6a084fb1a920fac37291050e6215a4482898712e24b9a8eeca330a8a156c2ab87e301b21e2c8ee510587d61f4c3328a310ff21e9c3d28d271a2e09bc12d9104a67319943a180f90ff217e494953378afe19945188a330b02350c07c8547040a15dc2ad81d903b6141406c802aa66b16cc2e3490b9a924ad448553338cbe19c433693318b5e088a997c40107fe2e92996c655265705cc783532980ee04a2982c96d11c54ba694b812711fe25dc42452e386e20394934d269099521865cd818b03a619740f78613260a216442d885f10c2261c4c18961127221c4433890112f607cc2378b9b080a184c974865f265217bc30a87fb1a8a352c32a817325c611340f453299736197c338866d044615fc2d585991a82350c03c932789f6147a992d2a70b2e350494b8d42a64705ac6034ed98caa3b62990c6270f854c7e3cf931d8f021f0a98dc79b0f854c660288184a60f0f0498383c2a62f125c68b531590ea23041ee481b801a24b440d4947894a251a989c44d0fcd4c463c59234a61f062c0da530d80e606e22eac7e50baa11340b581e8a617197424a91a28a47198c29152fb8fb24bea984c5b302d61722983c05104ad4c160c5840519a14c0e97e8d16a60303b468b52ff8186079a97ec65d0922468a93bc4ff24ed211e4b68846a5f71da423187e4a5f3197c310927a909b23b442652f7a4fe212297ac61f24494bce4c38904a1f70e4487d9148a4631f642319230a1f743ec24084791a654bc61f580a11dce01cc03b8b9ca5df010c06f52ed962201e456452eb8fb206ee3c087e2836306ec2ef81b0a5d31b949538d40a5cf1eec972c7690fc528562498a14a5c71e443f28769254e1eec3728d40a56b197c10992b4a59f118c8eb52c9831a4b1e12d91b907ba4ae447052ada4fe239294ec37106ca2c22666c5b519994a6e2bf87588ba316d42e847c98b6a1f2294bc6e50c1e01dc27d85830a3d46e61b28479099543ee689847d1a453c464028d6699b7202466cc8071ad1335e3ce86f30f7d33564018d4a928f0e7c4a34cd38cc61e6c3fd4cd1836a06e40b5817300f235146a086a18b6a1e2c3504ccf84b643d2666c77f0ba9332630392a497030654332820f040a07340e480f5170131ae87d829f237122f668b87970926096c0c6860d07ba22f44c38859036a05ac0b98d45180f1e044404b8182f6023a50ac25b07b926361ae898d114f2584453490b9006351a1f5c90b08d20faa485cc07199e335c32f8a151e2231ac66c8ccd253a11d466d87a70fa61fe4664873103a619741f5844d19ae4a9c3a18cd119a613ec07681f510e221dc4c3896110ca242c91285710c2a18843178cd517024a3e0b981e8a46b16d494b4f11999e335c32f8a15253a336c3d384a9246933666678cd70cbe3c421f5c3eb19b62bee3e987e687d7335c964928f19b2196c94d821f044208646038b8115f631ac309818b03a6475c666848f03e621c44c38859254e334403a81b302e60fac9674cd799ae4ab4963417d830605f401552e18cca06840ee820ca5bf17ec2fc83eca5bb151c32752db8a8e156a96cc17f00554b5613883eea5934b5423492c8a5ab4b2426b8a152592332424e8c6b25aa197c50b8afb01c619c495386210ce633440508b810b2e) (ReplayFast.packedGroup 6 0x194c51681d508a2217425e8cdb1a9a01e44828d1d1aae32042c0920890bb0cd404386010c4e186407e861f07d64b3c31188790ca6219c3e985ef0bd61fe451684510e8623ac42e8a391e2228d242ec3eb0c02186431186270fa617bc2f587f90e86194c22888eb0e761cfc0ea885d117a09bc3f582030c46189c30c885d0bde17ac3fc85e90e923aa43b383ad0756244c6968d1d06ca333a489c173120a3fac147900091ff25dc47f45c78b6605cc92d91c90b8d23ae32b8b9d172e2e545cf91b90b0223ac90b8668917b1da47228a39249226f243ccd511a76357c5d1887180f20ffc482486790ce0ffc4038ba690cf22f440391e4810f0cd4489808690bb26fc51d8f11146d156626592ad0371021e0438e390669021e19a80fd259e0fac043887910e224642ac80fd066a0fac42e93330cca49ea42ec47708a2075443c8d51174601e44828d5f0efe33340b581b110b621744c1897710ce23940f284cb01860dc458b89378fc6169c2e0491981fa0cd404383eb259e21e449b887190e222f243cc3f307fe4c7c5cb48718ca6201c6aa8ba723ca01e4666816b10e1021e19a80fd259e0fac48c808707e6489498f8d2e810f0fac96780fd066a24640438559a44a359a043c3eb259e03f419a8919126e114423b80870ab11f0e43c91f3099515661f584b1263e156432f866d0b5e4a7487d45599906347c697879703224b1a043c0fd07d64b3c19a8919126e4ad423b87cf010e4c7c1f58d1f06ca12b487d4087841e28fc51e85591ab2359c0ca83eb1a3e0d94399898d0f3e10dc3e387c31d46021c37983b525a9263668f8d670cb619942568d2f04161e5c12d80e1131a1fc249bd2251a75246648c83f3100e24da48cc8bd08a2075432b8919100e321c98f8d231a6618ac4b491b8926f4c7c6994919923211dc2398d229233246422886530cae18244038a47148a348c1b284cb11d224e449b92890cd22c6c2c085591ab922f64038d3e8bab1e043f5433581fa4b3c1f583350bd617bc2ea87d30ff611bc517861d0c4a185c99788bd265e194c4048ba51a7a3584690845102e60d9492d8b99a60a132a517c3eb259e03f419a85d50fa617bc2f587f90e861fec23791a3254a4cbc5cc8615145a07542288a2f19b6353403c89051a6e35826a6cd4f1a9a31f432a81730cb2225a69bc905190234746ab80ed2369336e5ca8b9f16e60d9432c9268945f0fac9978a171a6d28b65168a2f11d92e669978cdb235235940ea8b99268212f464152a58fa617bc2f587f90c4228f451f88ed8fa64cfa2eac5d50c3a3362437c8ed10dd336e69e88091a7517562ea8cdb266e4c7430a932f23ca20145d28d531e2235828f2cba71aaa358c788c079120b19540b988718362494c92d45d58c42336219ac0fd259e0fac19a932f10e24a9c78887d30baa22f669d91a91aca075448284bd1731175678887d3265e195c3298809174a34f430681d508a217544858c8508ea4b8a2eac45103aa1f4c25e8d3123ca063447188e5130625dc433885d254a35842da878b0ba9224e22687e490e30fac07e8335265e4b3c438889323464ccc6a88d3b19062e8c3088079031606e48d88f0a9127336c999931c90e30fac07e8335265e4b3c43887d3097a22f444984511a6e285c5cc8d649a6f0fac050929d07224bc49768ee697332e8c68f8d2f08e61e4c964489387d62e6469b8d3b1a2a01e450b836501420e44773487181fa336c332927b26390cd607e92cf07d6224c788833510e24a9c69d91a903aa24142008d64920b4a9c69d8c8308ea1f4c3319341120921c63e986570ca6202469e8c851216075422884751ab64b8c1f98d3103324c446b08603264a21c44c38865125e496c334816b0b0a072c04a8b18a5c74c94690887106ca261c47084ca866b4b3c07e88931e221f4c33183eb032a4ad425e92e31a7646a46b28a3d147e34bc68f81d5080246e4471898310ce4c446af865506694b8e96780fd11263c443e984bd032a198c1f586531012290c5208d3d1a6234840ea845107e646e4471898310ce0cd692d81eb02d6030c97183910b3e1d543ac855b0abe1cec39f86fd0c864ac419a52e3832a083c04a81c69e234a9c66ccf1119b23592788c8091e21224e07e92cf07d64c0c99d8663112635446a98d370ce219b495a840103aa114410e859718fa2c446a6865d08ea4b8a449d33b0cc649ec99d87d30cc60fac96780fd260634ec8d48d6503aa100430788931906197423a93410ff21e343d38d2f24d6064443a897712364c444858d5f1ab216cc27d85e6a68319743a18d1f1ab20d94934c0ed24d1224e1f58d650dca10048d487d3032a12f46978d1f06ca096c8dc88e512ee224c1508077162e083c3e987e70fc60eec0e4533f8fc64cf63bd878924214cee1f592cf01fa4c0c07e922526394cde69e88051a7d4c767888d64a607336c8d1c7d3117b22f44048d52917b202445e81d508a24cdc3d386571a6211c49818c85234621c44c3892f12164c72981c6530cae4c0c4748939126e4a2498e933916314cde33186570ff61fe42378743263a24bc49b8987127221c44749303097a2024992cc851a42356c07681f4a63b18243298657101219a42c08d5aa60720248f2cd211a62472e1f991b89233201c6aa48b592de22d245ec8091a7903f607e88bd25ea351a45ec91901fa)) (q (ReplayFast.packedGroup 6 0x35145cd8c1f1a8e495c499927f125e4bcc11383d31a92184c0da816b0d421e2c93785ef1a82200c6a587d326721fe46a1873109f647742b44981834212a43d3922b130203d607a817ca1ab2e6c60f8d4724ae24cc93f89310de224bc329865700e20f4c6a48613021603f42d98173266a172427280350ed60e3486a81ab0f5e4acc2868d410e0e14f286acb9b02e603f413b8cc9031a0624804914b06f622b48fe88b504820e6c86a83b122cd4a0e77581b2a50349ec6a2522b84ce48aa93dc6150cd949de3da85c8a4db1c7416f524b8e8648be3e987f88b431f4c48543d3a45e49b42d083d3183e2e6c3069257126623fc93f93232495495e3299212a45f0f4c30c927b183e0f4c94085a117361834909893311fe49fc917924ba4ae06ca917d32307a51c2604b8709249615022d0d22f0b4249b62d28d46a4af03f45cd85e3031a349c3c2925724ee35022d0cc1f07a648bc5cd860d0ca6484c49988ff0c3216842c88d411a8613ec93652778c321e7c3c292610f8a1394371851aa45f307c1e9928100e203f45cd922f1a82184493b52818c32194c93d527787a6186493b927b8cda351a93bc07101fa0f4c9178d410cce089c9348b9b242624cc47f861924db1e1493084e50a361b8c92c526989f213ec6a180f924c7151c2bb52598efe080a917c4ed23cd0f4e2d3922f07a6307c5cd8d4502e6195430380fd242624c449986f111fe49fc2e481b30ed2178c0c68d2724ae3504800d0010a3d492e2fc87c4a49307cc68b8491092e122c6938d4b0a4634d21e9c5a707a648be6a3900f8c3e19b21e9c071183e2e6c6a281730caa181c2d980fd0cae199c9098227125e24c449986f124fe4cd427291e71a82143491780c301b204b44bf81d51a6a4724693818d19924acc1e987971a96129c87d8185201d48be60f8b9b02e6181c32a921312621bc499a84e50abd47ee19a87f8a3cf1c2429e51d389fe14e207ec0fd183d34de1fc8d36a38f019c2ff51c389e649828dfc19d0055353637991c2942b19646a649878b0646fa485d3391215225e32e88969307195492449818cca474a4bfc657238d25de3cb8a14862b1b1418a49758b2649da4b7c6612525259632b9288848b1ad412249618472492a4afc6a31165107618b841c92bb08bc931495b8d5a13aa2a1c2390a852546119922e929b0a2c8f342db846e0b6a49cc22d23f507d632e81f484bb08bc12e439b84660e6a1ccc23307310e76119839c872f08cc1cb4261845e0982132c22f04c9097e117825e859f08c416742d184620b42166c23105990b4e11882d289cf137427344e989ba13a22e5c5b30b95090e1168242849308b4124456b8cb215aa2e4c5b30b9117162d985c483f319740fc41f18cba07c20fbc65d03ed1fc632d87f08ae319642b8456f8cb215ba2b4c6590ad115b632c856c848f08b41234241845a0902491c9391245207e49c881e90db24e4436481592de2052493c981124d25064c0896491e32604478487f930221fa49fc98112a1228e4b088a290972584425489592c2225248dc977123524f64bb8974923b260c48e4921930e2482467c987119d22964c388a491bf237c4af492d91be2532487c8df121d23e646f88f8908324b4420482f925a20ba465c95d1195214e4ae88528d0f25fc343480d92fe2032495c97f12b520f64bf883c8d0f24f4343492992821a1a493c93f0d0d18fe495863e924b249c31f4923925218fa490c9230c7d2476492863e8bcf24742f3491f9242179a48dc91b0bcd207e48f85e6801b207c0064815902a0032923c6c704c708bc1315217832207ce32e81f2a4271834334c6570cd1174630b85d08c57197431552098cbe4a0a71bc6271c6d47e611092c08ce3198c3384823807e208a217c237085d3be61188ef8a3ef08e492351f3846e496234bc2390d2d46f633191bc8a9f19842a751b7847246da27bc4df09ed1d9e2dc876682d316ec0b44257846a095a139c23704e509d611b827485b308e416c46738cbe19ca336c65f0cd909c611b827084df08dc137426d846e09b22ecc5b50bb1174e2da85d28aef19842bb46758cbe19d2283c4e10a0d0b8611c82e0a3cb08e416d42df84720b7a16ec23905b915e633085788aeb19842ba457b8cc215ea2bec6610af9200633188008ff3198c3fc47fd8cc61ff2767c0031d9d3bc615d8ef0875308ec1d44437833210da105c665041508163328204840f199410342098cca08223fdc6630ff51ffe33187fe8cdf187433751c989464b828dcc23724d946b611c91f8a3470c4c90950fb8cca46b2800c6e304053fae30684a918f6482468b420d8cca0832788c46f10f13aa628085fe9a9b07c431d856a8b2b13fc2ca85409a6f0634407c60d0cae06e4940880e99b7188c38187be99a7010c04d4ccf8fa612f2666c6d10e1528be3c487ea945b234443949bf8cca47da4dec4a303420fb2337c65f0b3a19ba479c729104f209c479498d8ed2080a48cc1990395244e07a80f7005523b60ca91a491d749540d848bd8426467a0c0c18125a121e632e818b03e5219e32a817324b521760b581c8866b1f5c3ea869e810f03f496783eb066a021c2f585ef0c4e186430f862310f2219c3e987f910ba0ffc4de89bf11d921761f592cf01fa021c30083350c4e1864311861f10f2219c3e985ef0bd61fe43a18cd308de) (q (ReplayFast.packedGroup 6 0x1d9e22681ec8c2f121c0eb92168a4318ec0f841a788de1fea07ac1a701ea0aee2d1867281fb019415c40f581ea2c3c6a3898d1a8a03f42c391d30c2e350207ec0fd1a92307c6a38b9b0c1a03d45879257126623fc93f82bb0a42350403a81b30362178c778452181ea26346a284ed8c2e167c3e484ed0ecd0aee5cd8c1f01ea2c3c6a39257126623fc07e8d49131a3514329860d02d60aec30b878b1a82176403a84e50a3a14842f187b9101d03f64c68d4501fa1c1492c498d9a8e03d4587898d0afe161c2c28d411a8647042a3855b0aae349e0588cd589e2037a4c6c98d1a92307c5cd9257126649fc9648d271736307c3298cd50fa61e9c29187fb1fd634d24c6cc1f173605cc32980f5161e03f4382898d109224cc92b89650afe16146a08d430c4613fc8e085470eb2156c2a080e106be030c0388120a59306341fe8cc8a58f12a410351d381ea2c3c07e857f0b0e16146a08d430e0e13b48e952a5891e21e268bd27f1a2d4a7638282028a3f13ec072851f1a2d4a0e94185c88a3f23fc28f41a781ea069c2d1822aa527178c0dc52898c9215724c6cb9b0c0e24544c685c8a4ef49dc0d8528180c20272934c18b01ca28528dfc4a71f031f7c3fd4c7b866a193a3e0c7692611069e07a8c7b237e19b42f6927b17362c3c9538d4100ea03f413b87c1034e3c3602480430abd069e6a28b9b183e05cc07a8b0f013a006c030818523b23e040d38d428f833b3c78686af0e5e254c8fe87c0a49313942ab522b8c92156c8f3c557009e13da8dfc66d0bda4a9c6a08b0f0b06350c2a391d90ab6155c058804f01bd224e44981e88ecf155c2af854b0096037a1d1c7a307461d9a2f3c5e723c2147a8b3c70f0d461bac3948f09927e25121d0c1dd041906760ce83a09caf4bcc2b74d1790ea242450a4c7b81ea08aa4bdd2b10ff11ebe19a87e68e1306341fe81b889fb13ec2b541a781ce345a0d1c1a3237d03d627e80f50afe19cc07a857f09fa403c6a492811736184c27e821718f6062c60f80f50afe1ebc0b981a7036513f607e838d09fa35246a380f50afe2e6c3848d410b02350c2a38f09183e25ec2ad812b1cad40060c581d303e125ee329860d02b203e463d81d31006352c3e9897a9e1303d46a387091a8216046a1854709fa35242bf822701f2395e2bc874319a91c2607e838d01ea15fc38387588ad324bc8f581f089fb03d42bf80fd0e0a10261c687588307185494c417d833600aa0b8c20503ba12b20a9c3350fd103d62d380f50ce605c42048d451736351c3068f0901ea03f47f1817d1a920ff46938c1f24ae24bc49991eb24fe060c63d818b02a601c40d94183830628c4519856882fb05c407a8fe3081235145cd8d470c1a03f45188a33183e495c499927f09fa3b140d98089030e062c63d89bf02f913f65cd8d4701ea3c242048d4502e2307c92b893311fe24bc8f5860d0cae03f403881ab02a631ec30c87850e12350472b926109ca13f4959851b0f1a233637187c489fb49a46a041719736351c30686571e1203d407e81ad03523b1404b8d41119a0ff460f925702e224bc27e88ad021609dc1c6837b20cd13f672b827723fa2234120902905660a9485090410f62491c27e92b287430e840b448cd82d610246a28c071a9110266a38b9b0c1a459c2048f090ca219a449886f124ed10266a38d490812459c3288b9b0c1a03d407e8ec50cd2025c49889331a821d7637888ff24fe17240d987690bc64002204cd4922ce351c32885b31736183432b8f0901ea03f45188a3300e206ac3348fe3125e24c437885c9266a1da427286b123ce35042868517256642843ae86f90e020cd420483cf20ee0eb43f2440981fa09dc3b68409086a23320a9c1d312fe07c406180e102a547762a38574a2cf2e6c0b98c1e88634674218837aa1ab18ec2b54f0981ea4202726cf090a391dae3c5926087a71f4c3fe42bb82d64b3207ac5a7183e2e6c1e98d490c2603d415d821718f6074c0c5876b07fa349c726887910ea49fc0d9816b02e6351480ac61525991dae15d8c1f01ea0f4c6a4821718f62e6c0c58613034e06e215dc0f5183e2e6c1e98d490c2603f46a382270ca6495c497893112664bcc4b686f111fe49fc80a83fd1a4e43540d985e303121dac6a285b50f16459c69a81d503d2113415d80971a823bc63dc851e85770aec00183c08ed709dc2e4876b0f6e147c6a080971de21f041a0839aa1ab2e6c1e98d491a8e307c92b893311fe089c07a861302d605cc6a2878b24de176430b84e51a8249a428e50159736307c92b893324fe23fc32980f507a6352430980fd101e06c42f1816b02e635143c585d91dea139404b851d1a8103d660f83d31a9203d410b8c7b25021ebe5cd818b03a6197430985b30caa05cc0d38cc907fa349c4c08d411c9a21e4439887b0de24cd42e4850d0f5e247a726c46f262e4b4c6a549818c3a19b20d3c1d310b247ac92440f5983e2e6c1e98d4901fa28c45198d47044e195c92b90d51a8a03d41fe8d270f16069c0c18569930233520d3cb9b035606b449786131c9a1a8480a8d410f5e49a495940f581fa0e3486a8d450b6a2e6c60f8d4724ae24bc979822700e20f4c6a48613146228cc2b485e3034e063469391671a6a07544bf80c302aa402407b80f4a2cf19940ee87d92392193c07080f90a8a15ac6a14569a1aa) (ReplayFast.packedGroup 6 0x4c2c32a93670eba085423487eb0ed2172437889310cd2200c2bf8a4314822c644b285850fce354c6ad8a2f26c11d769b38225071e11a43f587691e22200c642456382e6195407a85631a5e06343ae87671ac91d760c6875d07f2307c1f5475d947a28fc0b986551e0e1da4946456381ea158c3ae8215132605cc32a8a35146e202c1fc83fd25420fac3b484690716172494184d5122e1bc424d886f126234f49bc8668946f05cc32a8cc91066200c42d844d08be25b40f481d51a7928d64018b1893270634405c8031a611d7607a8563044a042c1c793110eba202c7888c8507fa31da405c99301e91d76664880310b234c464291eb2611158e0b986550ac6085440593110eba1e0451a480b82e61954405875d146a1da42e492830de201cc49883eb0cd20e2c382929a946b080c38186f30df628dc51a928a90171e0458582030e0a0fac1fc880a8ac7089408593110f02080c38286f30df60fac2b183f91849158e66488590ac630965148a2b2515202e664885925722c2c4bb8b088ac74ae48f5930912ee31d202fc98f02e64c2c32a80f51016017c95e8d671ad2158c10a8b1b1326172437889310cd225942bf85851aaa35742a391c12376156c07d8cd48ac70894643838f03a6062c2b18f1080bf05cc32a805f1a5e35940c6876787fa309202fc1730caa017c8ef87670bc6063469987d309421ff468992e10e621d0c3b48d2b0b9216140738e5712211d9e32a817323be4b942e49283122e1bc403985d710de24c41f5933b0cd20e2c250811b0ece1352972c76925c234cc6b483fd08d220ca8efc21526224dbc612cf0713271da4950483382e619549748f0680bf05cc32a822502160e3c988805f190e321463b87d307fa4b94783405f83a63c4402f8d310ac71ed466484691326216202fc655184a19a4788876925c2074c32b81730caa16cc99d8d6910b2216c9bf879323d64acc4b6883303e24bf402f856303ce20f405380f2984b074c497936b132747ac9a3480b81ea263c98581730caa1eb49b18c25257a1e7c8ef8d550eba2c6c10a838f26fa062c788880b0ed2264c10188350e0a4dfc9bd5363947e28f49b18d66984b03d44c7930b02e619549c08215184a2c6c3ae8e391aa94e0607a898f26161eb40b9822502160e3c988937d1e22202c3b48993040620d4382870307d64dfc0d98cc900f20fe4694537f83a6195442c885b23d625b437881f103ce4cd4053803b01954df664389f713f24d8a9bdd37b07d51d7603a89650b0e1d729bdc07903654de608d81d503cd4dde112838f09a93c460e981730caa17244c18911089a47ac78884d4a6eb2484432489390b61f4c3b4896d11254dce47c800ca6e3013406f53198316074c0b9865519923c1c42c876923d621e4952846f263234ea9b5c93324fe24c44b681730caa113422f81e903aa4daa9b7cb0b07fa2c629b5cd3d2592349299dcd69259234ca71fc49909a930962509244983b1c7416e498f81ea4dac110821915b22fdc5b28c250c0e4a9c61092f518524cec60d92bd18561e444c793651839263e30385b3031619743e792a5091e21d471f891b131e13e427d87f118461cc49b6c59723b94cee9538c2100ea062c384885923d64cec60c536b81ea309c9b392ab26a94da692087fd0f4228bc908536788d217529b2c7d908be1f9a9b1c777248a133c3f5535fa6be2e9a9aed35d1ac54d86324833509fe1d042ba475d92621d74499535f90062e929aec8031ac14d6e4018d3ea61b101498653599a42200c6915357816a0b729aacc29100630aa9a9d2b910b14d462c7857899a70194669534fa4221fe29a6c38b09a94d2e28587baa69324b4006534783e611bc26a5339892e4ce29a2c6510cd14d0e3a18574a68319444b2533fa3d624bc4b2533b89224ce607181f6a3ab17c42f7849923a94cde0eb932f891607d2918c1dd24614c661cf923107860f040b29318a64b47ac952531da3461102494c92911ee139a222c7df0889148607285210ad94c5e07281f0a54b075c9525311831a062c585821518ed4c2e9858ba10c1a357a985c6070c062e8a69bc0731a6d102647c888681eb03d497c8408a5db1fe43fd873108de4bb42b7530983a64c2a981c1d303e54bc628385fea5db243443d81f4a5c747ac0fa52e18fa61f8a204c409220a03d296ac5490e454b4e2a5855c9a97065c04f4d498162037a6a3c7df1001351627f85749a87074c0f441c78bde17f40e34d418b4e1d62518c5fd039110262048a311a8d307e3828cd0946335046a286510c06307c9698a31126219a42bf85811a86151c8dd855b1a6b013c519c6bd09ed28c63b486510c0628c4519896d0de2171427287810ef61e246a488031a961f4c90887e70ff2113423192b11a6a15240ea92650ab94b4e07a8a3114661f8c3e98d4b100635243138860a5a303940fa52cd8c4e1c143e3525980d209d28ddc58f2375485e4a186e8a3a7482c3344feb81260712778c7d30f361fe2587c093039917ee2f685fb039510266a38d45183e021c587840901ea02640e24b0f983e021c38380f50132351c6a28ef11fd610260b5870701ea026431286510c06167c2a0853d09fe13946a193350de224c4334858508122c3a7f5c0f50132473a778c6250bf606542a085ad04512e6e0ca81cc8f931f242e4498da66a1f2637889310cd1))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec327547da77e0ca2a3dc7d90c9d4b4624792d0a8f3163ca3a54778afe51d626f84e30aad51ce26f84e1012a189429d54718b3651b2549ca931012201c5614a93951e200c549546f89be138c2ae546d89c613849a1546b88da1faaa34c651219e4f723aec1730eb9519e313931ea8cb0ac4a2545638ac607caa31cb9910cd514e23484d68b9f1f4c33181e189c616dc014802503c106d620181b4884b173c27b4423884a18f421149838c0e260a38cc6cf0e321a7aa03c0b918394d163019345241607d2744c113280d398e24a848f1a493976a298e5d05f20c1c7444e5d9cba0c04731546195262a2c4018a8ea8bf382470288031c0d51766ec8dd51006375aa2dc00f00220422a2cc6d505461aec12b800f04e1514616c91e50022514273fce7f1ce60bc47484e7f85da0c1c73f47238e461a7a9e8c05d27a12536117894ca8af0e7c2594cd38282334aa2ac06501354e1e9c386e8a8a73a4474382fd1cc151463458256a89f02d416c544d97e6201c5f7544b8d7651260268256a7eb4fd41145447856e0faaa22c1390209510e36a826ea8831d7c1ce43418682091aa1fc8071a1921e60eb8878a87b1aec159943b808e095aa13c2ad284d50e6442882f00f550de03f882f110950d623184b0a86714d404f54318ef61a7aa17cae915d650b64018ae6a857313c628880318a54fc69f88cb4a853123c6d654278daa50960328272a8471c4416754219b16363c4018d8ca83f1b6c137419d82f60672a0ec06904d9506e24b8dd89b0f361c0728b1ca7f31b549fc541980ca09c2a0bc06504d9505642a8378a8270194a08c6d504e1503e23693daa81b043c1bd540b9006304aa04c10d280f016403d540599ca33a44018ce6a80748fc9f554018d664ffe3af876ca7fb120c23e8477192d4fee41d80caa7f309c400f869ea7ef09ac1f753f58266072a9f9c4950912328a9f3c05b27cd4fc62438dd8a7df1b6c13853e980b6098a9c4c6610cca4fa2121c6a90d8a4e2412153ed8d8a1baa9f5c05d06ae4f9a9f4c12b02094f9e3658260a7cb200c59253e38e3a1b6c3a253e1817246da9efc92f27bb180c9a253db8c821f9a9ecc92d11210f5e36d91f287ab0f5c2f283d4a7af00cc8ce53d580da01a42bb53d3807246729e8c33d06ee48f413053cf8cee19fc39452098c42087490453cd8c321dfc93053cb8e82140c2ba44f389e6155a9e4c5310d72012427b53c780d220029e2c5dd0bc619a490581f2a7871e4c37287baa7833d6c863830922b14efe8f282e1016a0cc24c3c0e5130d4ef600a802301bd4eee35e87eaa73f4eec9cf8f5305e23cfa9cfc2f7273d4eee7b990e105de44ca9dcd3b905e60c1486153b99eae0bb47a253b78ed24cb29dac00f003606129d9d3b3276a44dc1798f76a76b0bd41858f54a767461489582f71ed507860f0864ea763070404d53af803a007c95853ad86fa13529d5c6a30e491f2630187c8a753039c4c353a78f723d929d2c84d1275081e10882068ac7180c2b153a388d213529d0c58d0cd94a6610f9298a73f0c2485c50f3858643ca936c0b524d94e7662280c516754e6e8e981f0a7334d4c1ee53979e9e1ff2867d1c503d542d6045802aa07b0bc47f34f63890a096c81e4f4f8e3a479279dcf4f1e760bc41778f629e77433c17b8f3a9e9f448c85a83091e9d496636d925883db34ec0628b3883cb079431981eca72b15b49c9c62f0cd14e46161904e9caf1c1c72b538f8eb215cc3a8480184ea1e9436d880087b7167c3ac4233845e08cc1ed537b90ee493443a865d01ca13ec48d86358c6a15aa0dac6130369244e9bd891323a34dec1058209033e47429c6d2b10ffd4e2e0588102901f161c40747578b261d0c3ab53898dd64e1e4968886a70b19242ab538383ba08229c0c5570c921f8a9bfc2fd21754df65168426a6f707640cd8206a6f31024273536f8dd601fc9b5c82f12954d8e4018dc6a3bf06348ef417d833e05f29b0c07503614d2e302860f17bd49d694c85ef0be249d29a3c4a10ff5179e32c84fb0bcd4cae32a818d26554cee30980750e114c666bf88031b05494617282fd05f244ca369c2ed05e245622edc5db1b6637342468d768bb7176c6c084871925176e2488485092632a2287c60b0da506de2d985db1222245c37892b30bae25cc0db850f0f7525f64018bc292e3062c9288878901f01d440745db8b66176c2e58971036e21642eb92b312fa4d2a4b8c50d0a2e4acc4b887ba8da718143098be88da31b4c36885fea62319442e4530b97d6183471452e5866a116e35b87ea8867090c219845aa53706340da522b8f221e4c6e551df8316327a788c5970ce53c1e19c923290ab21544554e5789fe164c2a0405f81ea017c72b8cd501e9395e72b8d5e9c7f117c71f4e57a6ce358495588031ac5017e07a805f19ab11a4612ca2f254e168c91587e6946f13948dd47e583164a9443a87b524fe33223aec7e5089a225a02fc0f500be1d745d1498f8de6080a3aec4690eb9202e43688d48ebb4aac5d387eb10061e045d24563a4164d1202fd30b131e03d402f85630eba4a843b4880b089a117c4c181d51a75202e0b9865526164a843b485c9122e175c3ae87671aca202c10a849d162e4d341f58993880a01cc0d8480b8eba1d9c6b2930b044a320c1c793190f6a3c423b3c781147a28fc946475d82e6) (ReplayFast.packedGroup 6 0x18f42b8924f0fe118ce4978632aad31f7c3fc55679116559647884e6aac700bc3518ea38a2e139a5c0c439236d10de3138199086e3a8c3cf8e3725220ed415a941307dd023e5c081d9011d1c8639082dcaac305cc4b8554780ca0aa4138553d82e6225a9fec1990f3e525a8e1c77725c118ce0fb81f50bbe18ca290d2f323d614822eec8772a7a49342ee856e8f071e0c30c91c2a7e74ff49f94599842e16629e1c60f27854c463019310a993180caa352638b5a498a042c12b01094f1639094c8836f18440db537b8b064dea941c60725054b4624781d701ca161496893c5114d555e304858701ca555aaafc77f0ba1557630c877f2521556e07280e31b39556623d847f1aed4f7e2c2955527bd47763a191dcaaaf13ec45355558b0a4352aa9c59f0ab555463818202942b1614072860912ca13ec49788a725e6285279fc3031e7d1a1e343876c92ef0fe44bb554f80e60fe40dc554d803e009427080ff0aed53e637d8202a1ab4bcc8f580e503ee07d42f190d4a3bb19842a3858f29f24772aa5c6fd0dea1a7a91dc5b7247537ce2c28df2aa93167c2ab54a5847652920dac18b03692ee62018bb8aa8f19442e255458a8e163c2ad554386de0dc41f545398e0e14e29a8c54726a14b7633092dcaa831544327553f91e22512290c0e50a42178c2b7532f83ae4cba2c5c5470b1635129c9c075024d229e43b91eb249a24bc9c9856a86b707d41ad88a710ed18ce31986688fff1e9c24f87feaa7b21dc8f5924d125e4e529a1c5470b1e4d0a997c0e3265d54ee0a381450eb1140e28185feaa73114c07a533d8fa64b8499e87f8aa6f05cc2e4553581860792a6dc0db08da536aa99d2710ff554c6468842899fb33f44018d00aa5f0bc4826552d80661abc123552b87ee100c5df442580a61092a94c30920d5541623d9504aa4f1b0427b55258e7a1d0434f552391be2242a90c0790d35077e0bd81deaa3f21fc12353fd89064ff2a8ec5a70ea9546e33885ef24814f9e14193e69e1747ac785551981c24702a8bc73123ba37f2248c19109224bf412d9314aa2b012c0c254db84960dfc19852638bf217bc38394da8b23164493155138916363a8d9c18b236607c2a88c0610055543e98281ea874b00cc12341df83be0e92a86c09102fe0712343c68712c547b68f681f4aa17169c2af550989620fb2a83c5870251541623f8d6aaa07075c968550196ca092c5b154ff818a07aaa7ec06901fd53ee2fc87f8a9f317cc3275429880625c2971d2e311c13026604837115b5125624a9428a9ef52740154e578132395aa7ac7a91d5153ce8828e2a9a8f10041fb8cec894b1e9c2528d46a9e31f4c25587faa9df1b946fb54318f1250c2a76c59724f553ae1258381066153a62cb8d5ca3db47b409252238e86165c78892230cd9539e3d387f88113092c1bf8088a9cb120c23d8dcaa9c733941b083eaa9c3120c23f8da8a8af1124a2b8446a9bf1e1c93754dd88fe11ec6ba54db812e1502a6cd4d91baa120c6f754d988ea123c70654b38e8652ca8c0c6db0579446634182728f5743ac8c0827b2231035e349869d0f56035aa6bc4b509ad535605894cea9a70abca5c54d1832600aaa67c06101fd4bde97b8126a99b02c407f54cb84da09bc0358682a99302fc17040898112099c15b54c7a98e123c2438dcaa98f37bc24a8db0a98b17bc2f883eea98709d415c54c1870a136aa5fc5ef0be20fb24bac5f10bde0fbca4b8974a97b03942b554bb80c2026aa5cc6bf06425122a5bc18b262d17ae2f5864ea96b52d424784971afd52d66f7848b1b5152ce2cd85788eaf1d0c3ab530d90ea49fc986497b86521f5c9df497584ce00aa3abc9750eae19242a686fd12f503f607e82bea963122c43c54af870a1352a56c49f09a903f607e809ca9571da4a3554a981c60d8c09254a780ca027a98ec499073e13541f4931d077d529611a83bea947038c0fa54a1858610a29fec47b08ea36d29f9d3fd27e632a28d8c00f002203fa34dc475031621e48d8869aa93f432c36991209f433f347d082ed1f6145be12582b6a247448c89b916f08324612891d49f22661054891549f883e105c8b540d789c216dc2ff40d181a2035c01543a5874a52760c98168a93717a42fb81c8946317bc5185499832e01baa4bc23b046e0fba8aed15322ba170c80153f388ea4fca042c0610086027a041c08300020212587c199161d4fe61e383bf0ec60ea233ac47708e230fa2ccc5990cea17b42f885770c9608129f9c47108ee3282148c23727f1090e1488242a7870fec9e1530d8c264c329d8c47d27e54eb602293b0a617119c9d647c98ca21f22369c2e50da5350e287930a8e13184c38446bd8ca6350a212c6bd0849334e1548cd2840f0654103534b8c264d2aa4ac0b905b14c6e30f931aa58f06849635231894648c24bac66312e909161168244883b08e420e54938076256a4c6c6030ca22632942c1952509174e30a85d2a533188494c5275843249d2a48c7d908c64aba942c211250949c63d287a124e248443fe52c58f4e4b12a3dc1dd0cca51eaa47c1dd0409023e1078195039a26fc0474a4988e611c452452618c2a4982a46c0170d1a522e1578256a91319343f354738b5a51ca1c1c46b0706136aa43c017004a037ca42c5a728e94c969928910a90706445315481847a4e7c18393b8a8ff)) (q (ReplayFast.packedGroup 6 0x2c243b08d210b3a4a9c68c80750c2215fc07a861f0b1a346c0d98d1d10be240c2eb92b707ea5574689485f9a3a13ec28e84e5279906ce27d86590c2216cc0b98655250606cc3b4885910be4acc8f0878d119a4c9a2cec1a5057612dc02f927b0b3a1d8469081a5057612dc02f927b0afe306410c8c7503a6088430f858d161201d4308818b1a364c5c28f937b0dc648022cec59d1a311d8615d8761096e55e23b0c0f5100a348c3b08d1512f3118c57d4761983203d49538d19100a348c9118d1b09f6196430981d50ec2344c3c9818d123e55dc68e491f8b66219c3d5c86f123d1d8607a88051a461f4c30981a50f4e12f49208c75266611bc30a942902e63472369c5232ada3d3c3fc457b828a04bc102449f893e4944369911a893f431c87082eb217103f607e8da70f021d820c0d0d1224a0bc48bc40fd92f203f41c78b2281fb1ee41c5838509a2339420283fb176635d40c08da101fa127c6d484991afe1f3c23787911a3e042c3d587f10e6213442668761093a32443c485e70332294452783bf038a28c40e483df0bda18946c993b905b2533c2bd86e10f5d15ee3a6857b1b3603942c18fa11f920c1c7cf47ab89a213343b0849f1b52127464884991afe06046d087890bce075c3e7819919ca042c4c4898b11a223fc07e81c503921eac3a685ed0c4a1d246c993b9252e533c2bd8d9a8f5711bc1df839307be109c21582f50f55179e1de85e692f30e142668d1f09a20e246194761899a1faa2f3c4db038a0e2c1c2943a8b971cf46a240fd82d611a45288a4f23ae2bec3f38a2f0fd64d9c6bf8da90f9619243b087d7066a1da41da83bd1b4e1e4430280fd19ca179c2cf95492a961d3c27287310db6172c48889850fe211bc24483e91ae9179e30287690b6605ac6c984250dca46ec2ab8d9b0afe169c27d8b2300ee4a5c2f388fb11fa47840c392f30de225e42e493c30c5e35d4a5e87a907da127464840fd87161bdc26d82bf07b635040e0804501f93c2e2ef8f0b10c923b610788eca45b07fca2251cd881a48b4ad24f8191962522163c0310d4a145c2e184e92a7e1bb2132c007058e099266ac03327d248fc8ce4b5b8d5e0c249e94b59867e1ce25abc1950426523a5a1c4fb0c26179c48f87b90bae4ada59bc46729812c8612d9108935326a45a18b2119aa2d5a516c48b296228b44d54b2196422d6c4d492ab16852c864d48b4310064d9c5ac4af388d652ba4d5c1d508a652824d4c63716ae26ac4d4880710122d6c8e18b588c6f18dc5798b2105752c562f78731245d18de97a8b59100a2d6c31b8b3715cb129c7c08acf8bde489231bd2f516b220145ad92b5159e2b9422881d50c6e2c545a8c46d15f501b60368270811b065c04691cc969703b41ad4b2d8fb211943f34b21896e07bc97c82228c6f4a9c5a58611080620145ad8ccf24462c845968b5108e60d84161818d0f26196427d84cb11c2233c9598637085156ee06a80dd005524a626e89288a5b0dd4456888d27d50e2683d838920be0c048424389871240841839084871356f41c48f25061642121c4c04d2b76095c1518389207235242968f8b0692412aaded5bd1fb6078c792804d2b76095c1c4852d20960bd484255bd80a20ef484395bb04ae0ec415182af056241bc81c8ebf21061d7c4a686a5111625043d9876cab771a2c84282f50616412c9ab8f24aa731144a9c55b98daa47ca391c5b70b72190c322872285931ac416446b98d7213daadbc51309cd500e01e94028593170c90d82c90ee956d67c19025069a406aad9c8bb086a1db2ad8d5af2112105420f904c92730c1c49c54038d5e500aad7c4150832413aa01c307116609268ff8248930314c44c044b3a806091a0b8c171096556b678b84571e4556ae06f80b3040956a66fb85831bfd4ee600c8011013d4e7e00c801101353cde9cf93b906160bd479b500bab5200f4020900aab533fb401f90daab4f057c0bc55a58ebe0e6aad1c6b3007a091aad0c0ad1df2227e0798841113d567e3548246aaff0f34abf559d84f6091aacdc891114256661308007059d565e326820cab2b120c44b529b87ea4a6a4c0c6b90e1516ae2d58980a56f184495b559380c24e2aac8c1d90409352e0e48d4b0389563e192944aab1b0bc48d7445782be170c3af817908ae1dca0bbc15f02ed562e00d80210205562611a8237056d561e05c82e0a737074c3058653273556169d28124ab070afc15c806504e9538ea71836506d6347aac0c4a703ba3e048de85fd280e0832abfd24310324fa4340839aaafb0164017810d00fd55ee35186c70a321baa79fc6a72ace253279cc061013a004408148019e7e3ce20cfc801278e067c10652358c3648d2992c78b25411f9630386550fca4c94a9b557981ea087c02f95778c2a489216fc71f05bd55d624e84d6a9f31e743cc869f1c8a53e22bcc7431de114162ba85790a0a03faab9c01904e1031e01b81e3018d4f0605380ca9e8b017419e82609e7f3cfc7a282f905f63dca7a2cf3f1ebe0c149e04f3f860e0c2417e8f5a9e733d1479f8f3906164f0279fc3011e7d3d168658f4505fe4382ab8d0311fa2170c81352f18d064bc2ab7c79707b955b638f91e4aad7065410891cca72711b42ea45e18b0e4e4a2b3c5e10ace247231ec5230f4e0b8438f87f88b3303e42cc41f783ee07d42f185e50c76) (q (ReplayFast.packedGroup 6 0x1edc16386ed1faa25141d8894127fe412233dc3b707723f5482d867b2435215e11f8eb902c6406c171920520a21ab401a885720aa1aeca2582572bae01441dc8fd520b619ec411485782c6406c42b83bd076e1faa42bc23f1d72058c80d82e3240a414428b80350d5a10d47ea87712bae3c7cab1867b8772416c2e1867a8ee3481482886ad2972416c2e1921b11ea02bcaec8774886b08fc75c816320360b8c835904723e20c0482684352b1e481482a9051076e145c14e8fd5209607140d68b8a886b058c80d9047060241341db84348a5f00d4751443584ee058c80d906b23e201348238301209a0ee482d86ab047e3ae47ea80310a5e4144a9385bd07564124825815f0ebe06b40bc884f10ae55fc21a90330ee20a9cae9467ba09619ec1d590488a5f00c40b1901b208e0c0482683b920b61aac82583ab035a115c824423f82c6406c1718047287a4154351823f20d6411c8f88301209a0ee482d852f04ee0a94819904b0d8e1edc374894324863d147c385d182563522297c2e30772416c902905107560edc8248fd520960f8601f85c3104908fe0b1901b05c650f482a86a3008e522c15786bf0d82416c82881bd2bae3c7c1d583b72bbd06f60a0942682c70bf4178904706123c7c0b18eb90282010c72a8e592a5e08f417195e907c20014020803d047e42747ea83bb075a037caf29049003200843af9059214a1edcaa385090ba214bc3778185128606940de8099248620648e6921907924464819554780324ee404e82a9034a40cca00c3cd2399416615a853127710f8617e82f1208e0c2478f81631d72050402182e301be152c1f09055056a4ee429885350aad0f86a9782f107c23f541dd95e5075a412411e95e90d5e0a543db8247110602bca0045378a124ee21f0c23d2bd20bc40b18eb906123c7c17e90470d5e54bc171816b0a6e21f44439243125a4164852829507c21424aa386ea87c3050402195f507c20274afcc01901bd0f8615490330282010c06f80b301623e1c02e924707920f341e89049209e10b426683e1040a12aaafbc3c9075157d60a095eb8086509e9dc80dea0b31abc17882fd208e0c2478f81631d7208f4af48537110a23dc0a08043056a509c04f808500ca3e1c819827b09661d2482c542785e2058c75c86af047a142429884e72bd514de0a08043048e567413b829520664154a13806519a6066404f85370391551e36186c72a8e40caaf8c0df0a96155aaf7c0df0fc246820b1c23d2bd20a4c0b195eb00660bc417e90470d5e54b444288f72b6e414c751874d20a940f6413872482c70bc4af895ef02c640f4af9c1ad209548860af944082c70b8ca9782fd05e20c2478f95f12bde013c01990470d5e08f4123887d110602bcaf481630776416a0b1c819034a0eb4824875f244216f40c2802102ba05940b180df2b4a0e742bd83c90796104c82784cd095548863af9220abdf0bc41848f1f05fa411c357804f00660b8caf78246abe30a4c82555ef910a20bcaf7807b0216013c6a485551f0e045482955ef80b23e1c165c0b1059557b6040808300b2042c6a48f86abd7427481355e9a0420bc482555d7abae3c9c78f82f51e61579e80d902d05ea408aaf2d05b05e242a272cce5305e2396284ed09d05e2414281ed03d1fa9429682a82f1214954beaf283072a5d579682b82ed2121578e3638d18abc316f43b855df9faa412482595dd8b8600ec33d9492a917011ca4555db8dda4dac04053d9a7b21bb2ab2d565128957663db904aabaf575c82b82f32121575e18582f720995756aea90870f72429aaeac7b50f66420aae9c7b720a95746ae88f1f05ca3c6aae8c2fb05d2406aae7d53f0ddd41ae835830305ee411a835d05705d241aa8f8cf211e620bac78f42d185a21abc8f8958cab9b4ab426554a1889e5282a1fd43f1a21572e0348102ab9311ac3f355c7a58e193425e55c5845608a40ca83a0ab8719540b9847508a2225aae0c17d0bfd1f0e23a83f70f86185aadfc4fb0b0615ba1d1c7d507454f4e1b193d2ab7b11541b084caab3305cc99a55798efe1f8a98dc7812635541e24689aaa4c31954a9b501582d64052275c78b24c1102620484ea83cf19540b981e689fb160c27e55058e661fc29bac65b0caa16cc0ea88670f9e4dd2a60c627011d52f643681eaa6530db499454af8122072aa51c0e328891e163c29234a88b125c0fa542986063c0a0d3c7d3034d4f4e0628128a62f024c0e5528388fe528a900c4cb12d2028a8f0c0752a0d46ce2f0835f09b5440e24687330f9e1fc2869c6230a81403e869910304f245221f4c23b046e0fa2751c6a71d453e7e0ee87df094e111a6cdc00b000e0f341cd8d938d02098a6a2c6cb0e2a0d2cacc4d1fa486489c8f7867f12b9346e898910f06923f2a68cc26127b21ba268ac1d301ca46ca689c4a72489325e5fb8c971832320a64bc18308d212dc644c05f18eb1e2c3f54c19983203d42348c75190a200c57d8c8698eb4d9c07a4c19896e20246428b95983e021a584c47b08ea36ca466c23b0472112a3b0c761119a325c2398c88919b11c423c8c8a90bf065c8e3476188ea5412293d01d208e0bbc79045078a4e019c28343a58d660e920d9cd1f03664be45ca41b39a3e30640d987611a42187c2cec5a50cd906ce3b08d210c3e06cc0c6931f1a2506ce3b08d21201e) (ReplayFast.packedGroup 6 0x1424356823f05ee0b2421a8e991e5a0abc0a780a1034a56b221ac7b70b86013418a83951d7a0abc04f80a11a9601940cb920f0c36250481b43958b8600fc3568824862b05040a48ec48593170c01f86ad047e0bac412905c858b1dc411f82eb02c60b1480e83b9076e41b47eb892920bd0b162e88771047e0b1418a4273828201946698273013e066495d42c585ee0b141db83b91e2e3cd44948f24858b0b1411a86e30d5a139426e823105c60134a5c8257076e0eac3468395028204bc0a481c51caa14f416480ad1d7e42047ed906f006a016421a43958dc60b8c1c884cd2baa080c6a48b251b2a39548e891c12ab6324a162c2350dc6139417b82e305860e5402694b904ae0edc1d586890d1a0b141c884cd08ba57541018d49167639548e880e3194d0b1616286e30d5a139426e8231028204bc0a4853d038a39541a48ea304e2015c1648ebf21023f6c8378035086b56dc0af937285930b247f48ec9035a0a7c5c542c98f6e0b247558fd90ebe10d2751d0391fa624a48224e559f2e3dec7c589298f6e0b221cac3950abe3ca426685a707210e561a3834f069a3c7479983d71e250c5611f81630dc6174417b8f1b072a40644948f83062a042c0a08eb5006a016475188f9106201fc14f9020862b0b8c3b886e30ba2058c11f82f71e360e5480c89290d5a1c441c884b7099a57a481295b50f72395406f801904e21b0c36d86e7205e250c49583149cab003c016804b008609b42738fd11d6a0f2447a81ad053e232c2074929816204bc034810307ae163c3a74395847e0bdc38882eb0462058c36389291e3e3ad41458e55110247bc162834707293c7e4948163047e0bdc78d814120420bdc78d80430d8e0b8c1448e5523de25ae6a48f8292531b1c0b1823f05ee3c6c3b886ad05c600b401a803f1d6a3f440a08d491f0657a41448f1e8ba31dc4356823f05ee058c171827712d600b401a803f0ba2396436389291e363ad47e881412bd235247c18f1fa3de224449686ed0f6e0eec81849298ba2396436382770d5a0bdc17582af07723afc4948ec923de1edc9ec45d184ee1ab417b82eb203a3aec1dc82a50ba241b481a905f0f6e1b1c9ec91ee92d71dc411f82eb02c625ac34086c71e7e407481a82a50772417c78f8eba9e7f25ac36386810ee2058c72c8f3f054640e41dc843520893cfe0b1823f05d61c4417b877112d63cfc3638e5900b21a0413b86ad2bd2139c47c8831010206b47e883bb086a40c279fc6c50d8e1ab479f8e591f123c6c7c19019205e04bc034938b0ae640a481e95b69f131b1c17182a31e3a1e3c7c24f3f8d0240742e889290772417c78fc43520d93a9615190390f6e0ee48224e599cb23adc1518eb49cb30aa415790189cab1ab4ab345d185c640747908f89008e17424b5c2770d5a5594375492985c63ad475d8e991d4a1e3e02682ca872b0e544a288f11d450e5602d86ad09ba1bb4abd8ea3125223bc47c878f2486203441893e9010201fc0c6839507fa04941ec88c110911dc6356823f05d60bd40b195e720c21dc413b82af05620a8c83d8ec1211e40ec01a851700b61b1c75188ef11ee23e4921894b10624fa437683fd0101220628b80351e7d1dc60b195e72bae013411f82f505d64184171944b2972423c3b88fdd20f6425417187b711020b2601f82c892830a24684477185ea0bac83094b9212a0b8c02682570d12512c84783b120f641c43b888818a12145c0de8ec08ee31d7c3db82f5086a3b043b886ef0512506481d47718ebe1edc356867b928a25043b644358f6e1ab401a84e7243e23d211fd04b086a4144356823f0a12058c80d867b02c6406c11f8509086a414435688811caa416c17195d7209a0134a25830104ae415482386890f6e1dc47ea83b120921d7c3b6896312d6490c40c88f7243240cc2738005006a569475c83c928491dc6a259055007e1dc272ac2e30d7e19ec12b804d2bad220621a9051047e14240b1901b04ee22048268301208e0abc1518eb9206600d402d8f1f0fd6220621a90510d5a08fc2848163203619ee33d83b7007e3f5221ac23f0a12058c80d82e30d82481413b904b086a3ae4a1e948b054a415482390330d461b1c18086eb209a250c1dc83ab2486206482d90490ebe486221ad04b02c6406c171920504ee08fc284843520b60ef41dc83b31faa41348248031035a0c040af9047054640cc02d8e58886b058c80d805505c6481413b823f0a1210d481982a3054e41ac823905523e20c043db904d0dde0edc4a58fd5105e00c40d695ec886b1aac0b1901b05c6481413b823f0a12016c21a8fd5006206b40408829106224b442b9049075641341809047056241543db923890af057cabf44358d56058c80d82e3240a09dc11f8509076e0ec4826904906020f3482382b120aa1edc36393d9248d08fe0b1901b047e3ae421a885704ee0ac415190552066412c35186c71caa4144360805509ee16f484e905b0f6e22041d89049079a1dd49f4924312c5220602a86c1213a416c3db84f7246a3f5444081ad17c2146482985552bae0eac824815f2801427602a86c109ee16f421283b31faa412401881ad02be569cabf884e9cab10d40b1901b10ae0ac482a82a320661b1c11f8eb900b6412c13b80350a2e395482d8f1f877a0ecc7ea9049035a057c72cc0812afe20a272ac5170d46)))) (q (q (ReplayFast.packedGroup 6 0x210444740f38aee1d1203ec163047e0bdc1648f1b02ba409c02795e905d64074af387110aaa40a4139810b028204bc75a8f83015a01f4161823101e640ac35185190e4a254c0e781798f721bba079c5552052050475a812f1f060164056810b02f2210c079856505a505e6388817905a71d24817417991be25642b2817884630164118902f0aca03cc41f8843127e237c0bcc7390cee1c9203ec0590e2201f4818839505a640bc0bc800500623f441d69441203d0b4e05683510aca227c1694179846205e43a4807f205620c43db892d0ddd0e560568711117622dc496889d05a60d44817823102f21d24408902a82f314640bc4231853e05e63a4902a80fb02b402c8231075e0eec80f8fd102be06b401883c511360b4c1a88349205e40641ca88b9105e207403d807d02f20a7c28485bd0d7240aa1cac059072e0e741e48685283e0e5413b882900f50f1645a88150d0a0e72139c163047e0bdc1648f1b02ba409c02795e92bce394472782e304e6037c8d087e10f6a40c218ac6c7051201741a48d1884e70b8c0b1823f0592579c175901d05ee3c6caf4815d204e09cc0278e511c9e037c8d0901f0e220c541dd90310d561d7c428876c862b1f841e242738aaa0eb41d7827320563f4411d9029009e137c7288e4f0596037c7c1905923423ad40e28765035a04546a68ad284e7155481483af20621aac1d6804f0e22037c3928953039e259c139876d04ee0a7c3408eb50a6e1b9a139c6ef0dd2146436186c71d6a396413990188593057411f82f705d60b8c18a82c920ca3cac83f83b9213e519484d87b7086a42640a483b71fc20eac83a846902be1d7c35585112b660e6a288c3cd207e115e1518390886b0edc17182eb20ca0bdc7959465213601341dc909f20fe1edc3558fe1086a095c1d5868920ea1d7c0af84571d8609cc81f86c70512144222bc29f08ad10d617182f71e560ee4175906528ca426c13b82af05463b0c81f83ab08690b2618a823f05ee0bac0b182e300aa48141db83b904ee0eac1648f2120be41b47eb905d02be1554833853d20d20acc1538ebb206a06b4018885700b620a4427808102f214242de95268a7b057c3af86ab04ee1edc22b8ebb054a40d43638511879a1ba41cd921d1289115e3db845685930b8c36083ab240a09dc1dc83b705ee522c15882a3059214f42aa8e991e4a3cbc79a8f171e46144478e453da142420483b90a31d9e3f8c8208511879a1edc0d6815f23990b26171920505460ac4360948b075609dc1dc83b70e220b247f290a720f23b1c84190430d56215c4a7872485930b8c90282a30d82522c1d5827707720edc35182c91cb23a94822903708af1464377875f0cf50b2635182770d8e10d475f8eab1d923af43db82c9242d10d6363851900b655ec4a1894b24862064417894d04c60b0c21a83cd1fb648848434435a0de0b147ec431582ba08fc17582f505c6575c845906120f61b04902948b04ee0ac41518ec1211e40ec363805b0aaa423428c957b1286252c921882f04c60f3483883b11fba0b160d68031010106f636286eb1286490c1a5894c82bb0b1403881bd0ee208fc0b183152bd240ac0ae81c51fa20bac80e80350d5a137421a83af203e057c22b88ef2b6e1d348144457872a3e0c8dc9019050e55fa21ac4e52ae210d4272957120623f440d686ad0bb20bac80e88f5015e23bc921846908c61dd43b98bd717961a041fb84010586097c5c682ab203105760de8163062a40acaf4823f058a1dc41d683bb20620b8c175901d05ee3c6c02582cb1f0601640ae901f0ebe115c06f80b70e9a492222bc04b006a1ab408581492052144cadb88f511f202bc418807d00fe069420295e1030910d601a895a872b08c405680591019057601a86ad09ba08c4010815d01be04bc0a48f83205202b402c93732b6d0c5616281bd0ee20c541db83b9214e420c01a8fe5035a0e541d59078872b1ab422b4315858a00d43b886ad047e0bdc17583b7062a3c9478b81ad07720eacad68f34862b0b8c1db80350d5a512c1dc82b10756417c7eb906d20ba06b422b42c5837a1dc411f82f705d60b8c16283151d763a64a328ec6862b0b8ca1e90830772429c1db83ab1fca0e5483c42c582c63ad40b181bd20560b8c11f82eb203a0bdc78d82c50a6a010c0a084e52be10b1615a95f4837b1dc435684dd047e0bdc38882eb02c60b8c16285090a2e14440de8231076e393c728901d1e363ad418a804b01be35249dc8f8304ee39641a4805d0d8e098444589272bde40c43af83ad203d06f616285170a121dc411f82f705d6058c0de8fd11d563f6c78b8fd7055e011ca6981410142027c6a583ab1fd228c403281970c4e3f643db8fd307de0a241e68cee837b0b1428885170a121dc427284dd047e0bdc1758163007e06f480e8f1b1d6a57a418a8043086a407c1d790312ae217643db853d0142027c6a580650c4e250480c453d85ee3c6c75a804305d6407417182771cb225ac36391ef111623c4411443585c6057c75a80430462037c6a480a527723e0c13b8e5900ba1b1c40d888f23dd0b2640c924304ee396436383cd04be0b0c4a841bd858a145c2848771047e0bdc17582e307720b248368ec9037a3cd2164c2c50a2e142411f82f705d60b8c1648ebf20be3c940dec2af008e06f2164c771075600fc16285110a2e) (ReplayFast.packedGroup 6 0x22da428c8f1260d1c2621b8d2f0ece3594282929f07160fac1fd8469145e28f44b988bf07aa0e4c98387692786162c6a84505811e03d43848cd8886f06cc21b9365011e14140934437824e023c21b850581ea336471b870510a110de0478d671a7612343e78127086e086c1088b1719064cbc43d899126ce35943c887f122061cc46ac85470b1e4d442ad80b10a090d761f7825906b910de21b83931a761fdc6418c27118a2c5c51e8127265e21cc3788469220a4a7ca338a2f1abe0e2c6b293070caa1814478c7690bce47a42e44437886e2c5c09388ef843623161c7929e886f309c69d88c50fee320c0478d67091a1f3c0ea94a310e62344213843706be4a7a3fbc49d28a510de69d81d5024e06640478d67089a136c26b8437093a44146b283731abe0e2c3c8860501c60faca22887310ee21ec378884b13221fdc88188b71ab123160478d67091a1f3c32d81270d0a08440ea8c832946038c439887710f62344378884b1322109c21591051abe16cc32a891d0a8a519c6b287910c0a440c3f88d590e620ce445b816b03c604848f680710afe17ec2ba48b78caa28dc99a47f782d6078c090807100ee473c6a84773a0860a5480c463381ca555caaa86328ee31e7437987c68bb306344bb4127811e049c07a8cd90bb21c265ca8c268bb3049c1e2c0f5011e201c66c8b9518550dce04785d91909049e25b83c5024e023c23484db0ee2359c5d1818d257e0e2c2ea8b1707d606cc6b2807312ee23141b987088ee311a426d81270792023c95f838b07d617543b8935907f2096c32880730cf73afca0b90388ca328d458d4127811e049c9b38772824f19ec093865118322fda328c4b70ca113661c7821509b119ee09384b71a5e320c328c4692aea0f16992805e824f049c9b38469011e359425b83c51912136a1e2c38f071619ec1f54127811e049c1e28651264a358a328c3c5100619449928d608ca312dcaae91e300be2e846a7868d1a724a9443b884b08d24afc68e89a901c646ca1e2c4b70b7a017c346808f26ce1dc423493590fd61da41e286510c06023ca5888730de254dc40e468d88be126426b4127811e1dcc5148a2b03f234b49b2812683f318643bf8860824f2e5c6998d25254a21cc3788e630c1a194460d953d260254da047c08f0fe5049610d92be811f07e4404868d011e1cc43a185e11ab634840938b190b0a039c1b493dd125e24ec979884d0ade15b409284fb0a8a030caa98d528bc31e0497041279012290c52081270f4e4cf2093c80914862904093933c8a6f47fc12241279012290c520873f096e1fdc9388c29010e0e3437f82512b05023e0fc8809096e1f4c3468ef1245e539c3fe8127011e15fc3aa838d0a6d023e4048d311a42180c2d986570bc24f74047892e8bc3129c614879b1909023e69885ef1486290425b87d3121612ac6ad85e1031a023c5d245e18f1a12dc95984fb1aa6498c29b412783f21a344048ef1163212dc093857f0b0e1d543a78d530e0e0e42093cef110122c6491785f9024e4d0c6ad4127a7ba24ec4268ef1101234841b4922f0fa6539c69885f90bfa17bc073812700e217846a988b711771da497048b7a7ba24c437886510f9253240b584e5239e14fc5d287071a6e0faa2f0cef110123484073893b109a0da491785fd0bde17845d28afb25c20eec0e5481387fa4caa346c1f90d1a4b843c58d6110121fce95580f48f37194c0e991d325f91a363cd8781102628ec51c91c283f31a346b2879b116e1a346b287d303f212f469792ab01ea25e469d92e71746309c3aec3f50fe51a363e981f9097a34bc95580f512f234ec51f8a3d0f2606cc34680870eba0da458b85a11ab2196441f8d5f0c0a22ec2f79263011e35445d184fb031a247a45dca3d147e4cf23aec75d107e357a3aec1f9255603d434687d3097a34bc1fb89791a7619543ae8ba30fe706343d2c86724a633223aec1f9032a25e469d92ab01ea1a34a9c87d3097a34bc1fb8471147e28f426588e312da496c0b5933d25c217bc2fa85f90f4a28c43c4943124e215240fd87f283f3320c3e981f90f364914973878108de2e8c61388131abe19543ae41f9947e28f499e89791a76320c3d38d2f090e3594613883f1abe07e45d183fd111d20fe3c592e083f3309c8828d5f0caa320c3d38d2f032225e469d84870bfa17bc0eb87d3036620fc0fc887312da22ec95480f4917712dc1fb925b095605ac83e93f51f7d22e6ac084631f3d22de40b8d5e8dfb1bf43ac48b583e224bc44fc5df0cd122762658969234d226e87b8fb50692446a447c1d30c0e5582428c087184d213e3068843831a553a3f0c7e11ec521065238803148520fe07080e301da2c5c6ac88318e8652cc4b7864929f52096137941f0f4a48ba40ed355184d204610582090bfa19349a347e184de50741368693001e4742169c2d314811dce1ca8d2e8ee34d7c5d147658ed2499a346c809184d1a1610f8c268cf7359c5d18b170366062c98693388bb3321c4018c828ba312dc02f8219192d14f697184ca8a6f021c61445118c1a01cc1b3858501ce049c422884b25e624d49ca44358caa54f21e2d35b1a790e5669888031a650b4e51e880314890b260e9897084e7060c998927a847f132c8fa93dc846301d495b836901ce4bda0b1c5ef266505769b586ee81df0d2402e91ef01de)) (q (ReplayFast.packedGroup 6 0x4c646c045d1842a23122b3c5450acd0e8e40183a28b3335e44018d768a3f30dc4018c3489f336944018da287474a6461942318ef60e8a0ddd2612b321ac434341b58ed2498205bc17f0bf5023e04780b7036a201407a92990d0906d604781b503764a9c6aa41b5816e06ec28f88051856023c05b81bb0a3e06d44028d5d0b2e19b42f494ed1ac608c420187090cce174458d8599190e13e40d945d1896e069408580750446241469f854728f5147e3b38231836a02dc0dd85d1174e147c40282308ba302dc0dd808f0c424a6433680f5100a53a228fc08f0b2e2e7a139c0750c1e062c28f87b904e506d627d80b70c1e023c31b862f034a06d42c180750a3a23ec8f592f324d21c0407a85d105751c060da85830c6e13ec05b860f0c5e01d428e89030bae06ec0478805080630ac1ca81b1202a358a2e8c5d1011d06d60dd87b3163630ac3178637016e183c04785af24f6358c32a81732b32245c2eb8701036a285c643470183761ecc0478b1b0b5e49ec380862e8f6702dc402862f0ecf0694342808e8c5f02dc0dd808f0c5e2e9c40286858b4608c231bc08f2aee02dc0dd808f0c5e18dc3428c2a8c6f02dc0dd808f0c6e1a145d34637816e06ec04786371ac61a1640286848c6f19540b9863700ea144c03c83eb0ece017c3844767816e06ec047880508062c6c2d7838d184a285c8a5844d190e130444b4637816e06ec04786370afe1d9c02f88050806241469f846318491d9e339808e8c6f02dc1cac1730caa183c1ca93270f721ecc0d88eeb2a6d0e5647e89030de2175c93b40b7811e18dc1ca87090432084c10b80f5174a30a458c92a71aa6184403a92250b4617a430a8d6102e61d9c6ad858309f61dcc272855f0aae02dc06f804300963ac23b9c6550c223934acc47678caa46ec2a384e528f6171c69e47098576023a31bc395011e321431b95771ac118de0dd8d69011e1c24614863725f22e92384c0f5011e1c2494c8ba48e1316f4380c08f034a1a1602f82ba8c6f19540b984832b2a131444744f988fe223a139c0e50b0613ec0c58d17256d06ee0dd87f28463023c93d805f0ce506ee04787ed037613e4139863725f2488c61192a718422b642c1866716ca100c03a8685199e306c0d9818d04611a165b28ad9096e088c5fb951b01ca11bc8da463784e6023c4eb89d9096e285c90493330bde4cf2139c7ed037613e40478667254e488c1398a17256a333c0d9863706d21a145cf8b97173a160c07383f708f20aec2d1914b1f8248b48bf46858fda06ec27c808f04e6285c95a8ccf0c6e488c95384030d0a1c043848d570df234aa384c075011e199c0d9858301ce168c7e08f391de91c062018d291a9e1be645d932a8d0b55dc0474637811e488c9538b1116262c2c564860f0cb213ec3c9818d15f6118c586891f107e18da139c7ed037613e4139808f096e4be4047867b84460aea317d2f9011d09ce139844d15f509ce0478667096e482499985ef03664904237827324461a1431780ed0cf518be04785ab241212dc911827326664d2c2f7922f0e621a1437c862f09f618ec0e981d50ae232045b98c79121205cc291927f253631da37ccc7d173a10d46a74685973e31fc21a8d568c5f1a1427d862e8d0b241c486896d10f607d46408b730ca31954947462f8ae218bc2a2865110ca47ac0fa867b93ee27e499e465183d6159e0618cca89f3023c6148567190a13e49124567811e488c6ad92a71aa6199c50b92b5199e2c645d28d31036614162c1818d07ea08c227cc08f0bde185431092411ac22e9423783d5911e131421a41bb811e4c6c6158cd107aa4d9c0438a45148e1c0437c833503750f5698d808e878b07fc0824395a5ea023a18cc31925e10dce1fa932a85a7074c4c142a1a90e51ba093c1d30d7a22240f9412581b21ae2047c2a1024e023c1ca81250422086c1e2881d06e619440e983d526b2038c16993dd125e47aca51933726ca34fa169c39508d2023c1e28a2f0542049c092821b0ca22104169857f0b0a1f9c32483352796356c4018d5c87ab0f1409391050542023c9ae43c5a6ce0e561e282a0824b049c88282a1011e11a426b846f07aa4a843b48781072a04940cc957526b219441b9881d03a6038c32981f510e647ac378892f12ca14144018d6309f23552282cd611aa613e6988862510b90f56234929f07aa4d9c21bc3c90542049c0478d69024a0e2c58d935907d6096c9b283fb29ae19ec03880772ad635521eac3c9024e4a7c23482a1011e200c95087810ef61e2416988410716179c69083eb04b64d943f394d70c9219343eb8195040a507481c90190ee60a4c3a6954b1d6e02142ad42a18a0a4d943b38d650a0a023c6b384371a5e1e5c32d81271a761f3c24482a11906064423481d7220a357c2d9860529ae1a14984865510e621d443d863f123626442a284f90fe21cc42b38d590b1e15d2150cc270a0a049c10881b3086e34bc0478d671a7612243e787671aca1e5c51e8469220a4a7c5178d5f0716181432a83eb07f6096c15087f11312262c37888c110a20e4c1ea42a1886e34bc2828127042206cc0478d670ece35940ca929f07160fac12d83fb220a357c32a860506be11a45178d3b091228f439887331ab21c24378885107260f544618895116e07240e2862500e2354437282a0916f1d9c6b2860502d6) (q (ReplayFast.packedGroup 6 0x9400f81b5156e040c5ab41b5805229f40ca81dd004a007c0da8ac3094e040c10641b5805229f49428807151d00a60da860f0fca060c01484d9139e27c42b18ac3254a47ac497876b08be2ada2b1c1ef0ecd136694c8ab70b9e136453392bd158627c43299105155e180c96888fa89b34a6455b81d7090e06442b19105155d00a630781b50fca104c34e8029141e4aac561890909b20ea45338841290a223c4d94841924e081a26cc49d09b22102484c1b50fca183c0c189cf1212299c4869203124f1934ae482a0921b12744f88219042a2adc4d9858511862bcc52149098fca06d40c1860f13e24aac56184130d3a00a41e483a91212086410a8ab71366194c2c288c31a6e290c512888f2615242624487970f9e2954881898911a226ac59b8a428b9f16142c089b328e62a6a1cac653251d06d62e7845f036a272c4f6860f0306137c00b84e3004a52144d7946f01be51d4aa4846b0fd615fc54c80750f160e5455541b5a90a183c0da92ab124d06d648485cf0c1e060c4018941121a194c30585850cd224c437888c32556291c55981b528d525062c2890d11864aac52389298f1651aa486d2ab13a52426307946f290e11ac57d895a8b9f52142e748119356023a2e7c60f1212009400f845f0b9e26bc10888110206183c10881950826060c34c80250d26007c10582e10e8a294424e80e704ea2502484c45f0b9e26bc0c18a070ece2afc3c8950310f626448818a508b9f183c0c1890d1252173c237946f15e6521a2e7c5850c16104c4b586530cd224bc86a85cf121125ae20985cf12b7200c4fa4929921a183c10888111252183c108841303061a640128693003e03f424e80e704ea0b84081874512833e147c3834b1f2924a6420860e921b183c486899b04222044493c803136d2046012801f1021243620981ef1006173c4db48118942040c408490b80fa3e4a484c8031425241e4018a0692071c24047460f8c1e137c271954891fb201455f48f9841e0654961460f88be183a3d9c47329411e362d380db0abd183e47c87e50306183c3c68809100a2a6455f8ccf13da29245288a6307ee11444049485135e160c1b480e70996239c425929528dd1e3655b8a9b0c1216044f8845103aa194c334893112da1ecc0f5460f91f21f940c1860f11f6060c3f288f90c1e2024a4289ae8c1f23f440488051532281c55f87d30c1e13ec2c1847503ae03940fa92ed0f1a1e9ca41937a91fb2adc5078a9b0b0a11d431948fba90a26ca47cc8f9290a269a47cc7e511f2117ca30453989be138429c48f991f2117c54545398c3a16a429c48f98fca2a3c0c185850c1623e44f081d50cd224c44b68afb28de113493248f98ca6278247ac4a9097a0684acb48f1925e4bccadf48c383aa194c92b80c508a6433a45fd0892b5e41ca447c10b03061a640128693003e03f407387330e8a040c13a888e916f13ec2c088a6912b456c20c9144911f3eec7e183cd1f5121760478851a9023cda420c025003e08440ca8103041520ce8e99302903b085c8ed47f3a726023a3f2d39305411ece061946e8ed751dc92b47678fa6198c20981e08ba7137c9e68aaa87870fd43d242c98fb20b220c1c9e703062a141e189c709be117c550860d100e20243298aa715464f34a3b8a9f242605cc498893312da49fc92d929b14e2148c52d445f8b4651d21e1c3c325f22a821e1c183150a0f0c551880725ce2a9a1e1c18310122a12164c66503ba48ea0c1c1830fb24d9c55182c9138e0f0c52d83fd08be2a7c2e987690ece2a8432f923b13ce077496b8a008ba749e40c1445fa922060a1e1c18309be47543b581830592117c00b8029030a4c72164d2ab154e4d9c551929910062a820c1c7671542197c0c18aa724ea06de3e981e083074d9c551876715424a644e386130f66296c0c683fd08d21e4c014869d075229c400b865b0912279c2e982c9140208640c1866f153e061454a81b70ed20f0a3b3d36715464aac3b347b38fca1ecc55047e5a532271c53893671546279c2758a9f08d24af455387e514020864aba44eb89be13aa3d9d367257a2a9c4018aa28ecf200c5534709aa5e579a2e9c4df02d605cc2e98a9e8e03191432085fe8d0f1c3c342c6af0e4e47fc9eb462f9e7a3d441788f688ba35614334459988a653fa28fcdef08e636a221bd2e50fcd107626a84db02660e8e0ff94ce81fb03f4188c219057506ce0d98b8300ea337a0d9c07300ee2eba07ec5d10936127407e8211062235d46bf8b23176630cc0d993671b4d06ce0ea818d07fa0e8c42d896d264a368499681e70ed20314a3581b287474b249928da0862303f426782110ba212742509367086e147c2cc818d062236ac1fe8833264a3692188d3e5100629545298a2f06224c943f38da30fd6192419a87690f9215fc2c293cb1b390c460b993251b4503f624d84a126ce18bc07e93670d0a174424d849d09420c4461a83a3186d0c4632981d50d0e2c94234929f06be0e146908453018a07ac793886b083a228c03e952f06211a1e4018d7908d24a7c1c5838519d2348c1fd83888c6f52f446a40fd88d203f221bc687176d03f69b3849d094203f431b8d79186e36ac5db83fd09b641ec1c28453086d18de26d838b070a200c6bb86371a4103f607e84da8d0f200c5da468581fa4a7a31bcbb519ce30d41fc83888c5f) (ReplayFast.packedGroup 6 0x2bc11684cf060a206c73683b51c96078c26284329037113412c86470c8a16d42dd85f50bee0e4c1f784491036392c02281850382394a40dc44d0b7605ac9fc44cf9ce2394c26e88f7099e0c9c725881b075e208c741481b84b217d42fb83ef1cda0f346cd815f12a2206c209805d24ba3922193c5b50b7601144d140af8296118473b88851076220c057800104f60964719805b135e25dc7258e53064e0eec1d68e831cda1d7c20d43279c6626bc0618041047a39c418283270c424f047244327864e511a230c885105e118472389dd110e24b413d85b51116279c71993c90a5639ec51986c709723a0a4f3c039000209ec2da85bb00b626bc4bb807b1c9606940c249af821a26ba4eec00104f601240298e331c96016c0d68977117a26be08c8e491ca61884735488b88c21a46321855a88c3221c4968885105e09ec2da804f08c239ec9e486b91c661424019805b010214e433bc1a51316392a230c5b5009e1b1c37586e90a121edc5198e8282970e640a5400180020e663578e7c80030004445887f029756740168033007a38cc72589af1ca5000673a83d104f616d40a5881910fa000492382631cf619dcace8041006639dc9e48e32800309ec2da800100b65674acf8e330d6a39ec9e48e76829739d41e8827b0732097c19d8e6b0296394a1ccc3991ce239d43488e8107a209ec34086c71cf61184736839b0012097419d89d98e9239aa230c5f50bee09641f885b90b76118c1d4414b873239c42698e7507a217d42fb825907e209ec2dc85bb04be098c9f480091c66052c4ec8e6d07520eb41d784611c963a0c1c895a3056a221c73d892d0971276673a83d10bea17dc12c83f10c8a0e5c24684730ff636ea1ccce7507a217d42fb825907e209ec32386450b7216ec2268447075239b420a8397073200246c949d7808616dc2dd89c7816254424e1c4c508b1266e1c882b5133639ea4d7c5b50b76268e0e0818493371aa4363827b1163567c443892d1161262e2da85bb2a2917ae2f485ea92ef09f401981ad287256724b9c6cb27d6548c39c497190ae20a24b7c2e71ee525ae4b5896f1e9a0bd47ad496f86160bdc88d496b9ebe4484179915884ab09541e0495b803e009407f4941a4164cba493c8051c2d24360c182288c4307fc09c84d1044608a431093a12459242625594e709610b3638a834b0599110e22184aa862309141889188887b10f4a3f4907805e046c03f44d985521362293cf7521c60c248ca4525aba2149a283c5010a4a141c2ab444583ba111247ec0b1026215ccae548fb86a25682464c7e5267913ae02084ea917b00bca0446338b0618ca45ac6072b311b4e3d386d2914f1f948e148938d5e5632164c2eb0591223e14983a48e4304aca6a45cb8c0e49822a6c54d0b951a76271869c817f02fc3904841a8da005a419d471002d1f96a3c80168ed70da41b180f48ecf0fa491b469daa9a005a24ac483092900163db86a5239a1034002951f119119ce92795be89e3162c3a08547238246ec2ad84f109de352419a95c88ce3194c419462b88aa53fa30ec0431a91183e4008331011d177602180b50286037a2e7c4c11c8114e60d6808089d71ad49bc824489b301949f7445f895a03f425a43118d5e4672164c337015a508a150c2fd06063c6a14ec2a1053a31ac14d82991db50a761508ed521ea0a7488342a185420b2414182851ded0b261508ee705164532150c28105120a1c7764209a92a0822139c6af27ad0826104821f83b60b620e8c375247a097a0dbca5d14be201c4048dc7238637120dac5f921a5035e076847f03e9005e0da80d7002e06dc59680f4836f4d9400b41b585c60a8206bc45f01ad060e339866d0c42088a06bc1b501ae202447e40d7802e035c0da8523101227b45318a5129ba074c31583f723d62384ade8a3f08ca2bea014c7d92625005e06b81ef036a00a400b8a6d030629e432f8805036e2a020c1c029002e29b440481b4802f035c0da80290306005c53c948513462774072858509b24e6c398819114ae1ffc4018a80802f47e400b80d7036a00a40c1929914de268c2c182731385035e014821f0a720b2453c80d7062229b206bc0d700520b2429c8a79036a087c2e789dd138649d453684030cca138c2db84eb0fa612f453a864f14ae19540b981d12592224c99545cf900a2a02164c2c9043d084e2fe91be81af087c33281b50f5a065410985cf0bba188445e80d68bbb173c10f8213250a14e40da88fd1515173e10f8213032a009400f84a711da040c1d04213843e14e40148a790c42084c3388029150206d494c880514d914e629c821e8b531e4c0c692b28ad357149c14539836a00a427185b7101214e4a3d8a6c8a7306d4401802905924aac540421f836a117c503890714264aac40489fe802f187426f801709c2007c33785390b5214ec110821f0135158e04a91ce83ef03b439984970bba07da0dac7e5036914860769444894b05cc94d41b5a90a117c0148a7d036a0b2450741b5936606d44e78ab703061614072818b13e2074c2b49256836b00a453e8183004a007c0da810108be283c25293650451129655b89f10ca626cc2c280e51f22129450a859f153512964d9858501ca27c426c873103a6177c2f18191114e299c0fa84a50fde2b0a26cc65303a6161407285dd0a4222d20dac02914fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf340af89db102a20dc06640538c8a1fa2022ce4b1cde000472d82af0b6a17d42f4948b287a481434486bf1cf639dc74187c50b861edc684828928323992020c6c71e8900e605380c680170cfc9f340019cde0004004c6450fcd001636288b08003002c2da85bb0072012c0c2800906460b2c1dd8e83075a191c32285f50bee0004269845d099a08149908e750ff60fb43da85da800300e4005804b00120c8c2da85bb030a010406f8019034a0eec74186b3075a39b40008e65072209dc15482ab1c6639ec44787b7000a221c1e4892d04ea1b0c37440418bee17a40a081450399002e72980011cca002401c8323028a134c2fb85e907220aa40e5800a807300240008e650bea17dc2f48e47007201047198293008a39ecacf8883110a232c41780531c96072c0d688bd1c92394c26986211cea02a41d78e830f8a1edc208840d08f22ed2054ce750c8a17d42fb8e6d07da0f2c9e38bc3175212045dd40539cf638cc2fa85e907760eb474187c50f6e014c7248e531cda191c32285f50bee134c3108e7507da112c1e58db31aee11cc6dc40538b6a16ecabe88bd0a2e069473b8053030901160208e330526391c01c8009000239942da86d5055646e47248059014e011445e81a5035a392c9da8270808b08b4414882b10fe091c1d2867d1d0620341d783bb1cda057c7254041801200047328065055202bc00480011cca13647408e47008239ec73e80392b3e221c4ac86a9061222ca020c6430b6a4f242ae40099ca639ac0048041008a0c9c725803d051a16d41208887125a02a40658e7b279213ac73b40cb851a05e2054c3271c9600f414682411106232c0008e6500ca010c09f8509013e027415681a504b901060048e6b047a38cc02280411cf60afc05485170a3239dc2aa8e78815300cc1468241110a20bc0008e650486012474083d71c91011617e8e7c808338cc019828d0002399411b85b70b76090444288f7105e01140248e4900d202c4015804b1c9602a40d68040815316dc2dd823700d202c4015804b1c961b5473e86af0aaa23f473b872309d21adc2e18e8280930164089807e808b38cc019828d0482221441780011cca16d428480451c96262c02581a50d7239dc2898e791cfa1a1c74088fd1d123922022ce3300660a341208885105e000473285f70bd205ac0d681cb008a39dc2898e790092044c72488fd1d021a1c73e40498a2639e40a385e91592119c005d22504550026735828d000239942da8e4700720bec120887d110a206441d882f009205b47198119001214240058e770d72014c0548e4a801700e41208885105e23dc41d887d1032002c054c1ad00f6001c065400b889a38c42d88e4b019e0eec1d68e831cda002ca498e7c8017143428a85bf0196001c00580a900f656940f481ab079e1eaa004c1192afa020c03f8e49035a002472583bb075a3a0c73695a5079210ba0b6ce6b1c8e0bec11e82ad06560faa024ce47007239ac14682fb0482220c4658e7b0092052a099d3cf0dd1012673d8e6b051a08f42da85bb0be617d42f481a5009238cc15f81ad1c960eec0c28e830f8a014c3db8e770a7e029628b8d048093069472380011cca08dc32386430b6e16d42dd8065014a05b473b8049005603040999281135214ac08e8e7882db1aa47238039051a0bec2048240814b0c9c72581a9035e1aa401c828d05f6090443f88ab110e24b4442883b10fa206422680011cca38c42d8817302da20847248133014a012473b85c31d060ebc736825f1d021b1412186e90a160ff420187b1019a0e5c1cd8375103e02a43e8834311aa10a212fc5f50bee49641f681ff2361029601c828d05f60904442883b0002399403282370b6e16ec01580a50199097673d814b8f72132420840af852a504473d40458b6a013c35c85550a12010673c811f010500061cc8001008201143108e52808b09ec0228e47015e0f34736823b0082275c00085b9079216ec1d4842d1ce2096411e8e6b056e0be419483ea80830114723825d008204fc72940419ca6052c00080af079a39b42dc83c90b760ea42168e710826220c46e80411cd6130c17c8458808309740a584611cee010400080af079a39b42dc83c90b760ea42168e710826220c46e84d104be266a12ec27b0296118473b80411c9212cc740805d008a391c442882f1c66097408a81131cf21d2c735425f85c6270a12ec27b12ee19dc03d40af808a391c0a584611cee0104442882f10fa2064921800104f6096411e83c71ce210cc12f8e3300b64fa412e86cb1d02133c0578e48899f38cc73b84cf13b20d7c15b853b10364b2a29dce331cee17cc2f48e790a76144c08f8b00899f042c098807f0a2639e212fc4cf1cd61c8412f825d0d02002402e839b1c9239b411d89d68e430cf47248721103707fc72944cf899a0c8c0a082b5072110ce12c86470c8a17d42fb8e7b0d8e491c9f48057001201747198e490162275c09581030476525c7368a19072e0ae420984cd23ba12b21e3c44d008a391c0a584611cee010444188cb10fa490c13d84c5080e06944c58e4b294a06b471989d71c920174259924704ba3a0473d80af867a2762022ce53015e08b413d80010296221443e92431032118473b8041099e113411e84330b760f1c02285b5134510ce11e827b0002052c43e9243103222142308e770082) (ReplayFast.packedGroup 6 0x16ae29494308b1b25f45e0405f80be16322cad3631b891636235838f09b6085426a87eb047212d441987770b1a1afc2ca92b1245e1cfca18459588d61fac35f838f0e761d543a8922f049616b4666458d88d60e3c19893bf028e1cec3aa453faada1f9a294c7550d9e1d6202fc46918ea017a286c4e10a1a005a02fc469145e08c4295805f002e0e3c3f385a70a52350229dc80317d514e66608803197d017e4628469071e12dc51782311c7e017c295c015004e0614a5244c3898652d4648848d1989017e2cd87590eaa1b3c39e869f004a138427182e10a1a04b419682ff00bd14a638c87548a3b1e044c7415582aa4f843aa45158c924f2c19a42ff92d6145417f82e912dd0bfe28a913305fe3d5a28ac30106060bac7a941598b4e0562287c33d21e114362cd85768a17189c3b88e4529f24c82261d4b519490b9617284c285f701f482b42a18a160a8481682fb1e61142e80e95291e4113ce021861d2b5502f616c9495017a0812274c199039617bc1f64435891e10d2261c4c32191134e3e781d7091e4df495244cf90062f3a266c6d10e150086010801301bd130e8af82f1223912ce630880318bd0b9625990e505ca44da259c2eb26fd11864018c3288bb0b04a9844599006310a225c04f0d71111e4018c02888b200c59e4433a0f63b0414f908e885b062c3068670882f1a0ca0c4241917e56c41208417209110363ef9532881318942ca43eb818a4ca21f0c4e5299107c6422884b23d624d444f81f0879f543c26543cb973218aa1e3cb09193e11c465343ab87560f1c85d82f71e810f1e18482f11ea90eae7bb90e505de44da1cccc0b080230f2167c2cf170a0e621d2c62f05ee0c2485b439987fe0fcc5e043978c2223fc93f92930a390c9e2538444864b01842b9813705f100ee356803b09cd0c7e1e883cd22850be605c8102859f0b3c5c48b8517210b3e1678ceb07fa33fa167c3f5170a33ba163c6a9052e467215fc71506960b3a097c12f2715098e03e8f3120ae0bbc816425fa40a217212ec2eb02260cdc164885506ed09266a1850f0c06181c5f742438c9213ca120d5b120e108f63ed87dd24224e32116c851039b3524007938a835f1da44c141ab928205da052c0a51dad06a60738fce819b03349484179a38a05de329896482db07fc7de40cf80ba1b1c19e8d18819b1adc3e340a5814a443a065c5ab0445031e1a4835122250306194849f011d02be12683288153233c47040a5852e42b204bc58d0a8e479c96d40538d5e09243944045868a0dda020c285008100de00c91b6806311b40474009854a5062000c5b50002396c0048031006e50f49e4832507720edc1d58e771c8e39f47418e6f1c9639b435895dc806f39ec01b8e770d4e000472d800907723a0c1db83ab1cde392c1f08e6c806f39ec0008e5b0062011c00480371cd608d42da85f50bee17a491486c10a5639e4029832513ae095c1dc8e4907560a9404b8e830f8a045c02240538b6a000472d9229006214ac34840459cde39b41f78e650f6e0f345984031806239ba01cd53f0dd500c60188e7b1c66000472d8009076e392c0d685e90bee072c01b8e6b053216d42fa83b91d061f143db8beb1722170c1258e77174a48a401c8e47060639f2018ce330002396c00483b71c9606b42f485f7039600dc73582990c8616d40188e47008a0a9c5c683b91d06170c73b92290a52156a022ce6500b600bc01b8e6b02320a640d6807b105200dc73582990012000472d83ab10ae39b2018c0011cb638cc01b8e6b053200242fa85f70bd20c94ac783b7054e0eac72581cb1cca0fbc7368031035a215c02d83cd1052231c5cb807b06de101a01cc5f30bd214fc2aa8540806f000472d8045063e19143f48e6f006e38cc0008e5b008a0c84723802f063e39c417185f70bd20ef472581cb03c606b4a8083b3050e0a7c7368e651cf605dc8dc88531c9220e40868038808b00dc71980011cb617dc2f48053077a392c05283b9297239c472381e31cde072c0d6804516c5029601b8e330002396c02983bd1c9600c413b82a3056239947378e7b00b61b1c0528e770a2e14e4414924304c60f341d98e6c814b016c0008e5b077a392c01885b5245214241d9853912e239b2029c0370002396c2da85f30bd23a0c02980a504ee0a8c1588e651cde39ec35287b7015248a42a083b70aaa39c473e8e470616023a054ce7b0d8e38cc02d80011cb639dc28b86ed1286490c13183cd076239b2052c0011cb601447418e330be617d42f4920504ae39dc73786bb1cf61f1429f87b7053e0292029ce6f006e38cc72580310002396c2da85f70bd206b40e5805304ee0a8c1588e651cf6016c36386a50f6e0b1c73b92290a12576a029c0371c6606b40008e5b0b6a481473b85c3171a0116143829f1cca516473d40378002396c11a8643055e00dc4eb8045240a1572022c03700c2000472d8047055e04d404d80532936188473a8e4b046a275c7238e6f0c8e19142fa85f7063e39c422381e3008a0ecc73683ed0796105461c40458002011472d40538002396c01b8061055e04d49d68e52806f000472d8645006e0ef41db87e8808b191418f87e8806f392473780011cb6011c11a86470c8616dc2dd85f50bee392c02282e306420c7c72380c11ce2029c01b81e30056015c0328e65045e014c1d983ef1cda)) (q (ReplayFast.packedGroup 6 0x6341fa847d0ab121562288403267611c4ae6416382c653c2429d45f108a211e402880d1c55211671488071c592046204808e8fbb039cadf406f841e2c3c2f68feb012606644df950d02f6244c4ba802b07be03dc03746fd83aa11440f54569894e15a2352d30503c919be22a808e8197032c33744f9900a2fb2278c8051c5506de0db8dc283e352a407181f0845b14043a2421b90864d4c2ec405fa6ca4d9c221805f2532317c5558aa9043613c465e84f9011e06542fb8469145e1f9c3f594890bce14fc28a822d040913c694c8de703aa4aac71585f71352123c3ee81f510e623443e78da113562cdc047421b8886017c94c8e2918be379c0ea8aab1552084410d8469197a26a495587e70fba38ac28a8791091e38740fa887b1322440c6d0405f80be0aec9b2936708862fa462f8aab1552017c71482491022384c2cf86a5135213c470e87071a0e10140398d15197a1994422838508d65724a4486fd0a5219143248c7a908b379c04784690a7e0c646d0483b90d249fc4c947078e0e0e2c1ed48118886379c02f85090d4a204470e85470b1e112c2ad8385289e368418c808e9023110c4d488111c5120e6596808e80bf4d942348c2500bd20de07284fb0b064bb202fc4690886379c5548aab00be32f410a92ab135238ac3f385151c3a20dc709881126ce38a241bc44308d22aa455587e70a2a38743ea87d70c9226a462f859f2a96156c1ed838509a2368404781cd091a039c2298fc48a2b163c8dd93bb0a2920469558e2b0f223684339d1030e66039c339405f83de017c11247f78a8a156a3eec0e31b411e3624e84d488971d642ab844b0ab508f611e95328967079442381288887033422140a981525282221c8370cce110c9558c6288874d9c25943e587164a7a129c0dd04a60cc20adc8f102ed03363ee80cd02b60f920abc1950b4e1e3406d820f02ad056e209815b0bc2110a195c7a7292e087a0abc3872586055c1954753845228c20adc80d0c4e1f944808a87100e2ac20abc15b02ae4f249f08752819b0f9406687dc8b3308443fb44f9870a084494f432ba4520caa066d2ab019a0654108936709f22cdc29cc413011e02f418cc2c305f503363298413019a14e43f285f7135216640cc84f9265e21cc8f5896d125e14ec047838515e6572423586450c821f5c3f58a2f28fa08d41d983350f5214a41f7857f0b1e167c18c86010cd1033631387710b324ff43cf80cd0fca11a43d745998ca6104c25a85f715e626a4047853b10ca47ac46785991ae64cbc64d45998c2e323c66087cf090914ee0ea859887cb0f9429d87dc8c9f20146d2453b882614ec10184428c6f169c3c680db070e35049e4815a84071e7c3f2931f04621e042f89497040517d6239848d1c1114ee29d93671b46200c95e8da48a7714ec95e93670fca17dc4d4846904621f9c51794890a561f2c3eb869f0f5217d40d0849d041a0fc457984d5269a46e41eb808f0e9e15fc46145f58cce14e411294b109164a7c439838511a2204229dd367257a14ea2cacaf3011d0f963ee841307ca1654221c80d043e2a1c4048aac843f2bec23692e10ef61e243e986630fca2324a9992110bea4ac4221854925aa087c32745958bc216522d8c3f52b7916560db84130cce12b43c093930fc6023ca9c87cb0c9255b42ca822b00fa0bec84b82c308e236222cac1d50ca6332c06181eb10ca233c2428d89100e3692242c485135506de0db8db687cb1f749b392ab00be14ec2ca84690fce1f5c3e587eb0ef628bc3f289a90ca606341f28da5156238b419a83fd101e385c2cf954b09e214a43a78e2107161cc42888d0a87cb07543298413100612245568da30b620f940478453018a18dc4d543e5870a0f94294824b0afe34dc684453b8a762fb241bcc4d100e318c4f48809114e3182411d33f2945024604882b6824b169c66581250aad15f62be801690430db41fd914684073534101480d9042201c40648219c0e200c70446fd8b3e1bf21f5c58707d5207e9bb84d69037062c23f9302902b49f42ff480d9c12202471647e9818a07923eec7dd0fd220349678dd3101237a2406d2eb14e6229c6f547e98fba11a49b28afb1bd51f7640388030fba374c9758e068fbb4d949b38de88fb724ec42683ea8427084c8d2440988da1f9a04ac09508111f164b495bc8ad70314090446781ce15aa1f3c3e708ce437c1858f4288cf0c1c1848f7087cf3de4875830523210f96233947c86330f941f383188f6f09e488047b181f24d423d5cf19201a0bdc7fb47779c8a1faa391d12506923ef2390c6b3287d1bb63768809100e36aa376cda9100a369a317c80710122b021d2ca1b144e201c50f42ef874a44a431782ef21ad1b0667e8cfe8d6720244028d0e8bef23bc02fc38f00be17dc23580db06591a961c185f788d20e3c2fb8d408d2300cc340c05b0d8e4dba33ec13f09b519de89a83451f55190e3ec84488a1b138c28645f78bee08d422d86432896521c323c6f70f5d190e1c7808f00be0bfa2fbc05f071e176a2f9c45319e915d627084e30aea005a2edc08f093f127c2ed85f305ce0c0486145f3a1960bd485945db893e4944183949e8b6f0bfc047405f80be16da2dfc0b505be1f9a2ddd4c7193a32942448cc48b731f64ab645b7871e4d942d391ad0eaa49b4665405fa6ca017a2d8caaf2861) (q (ReplayFast.packedGroup 6 0xf4a254cb510bc212dc04788b90cb212a431682c3043e08ec11b8023002a08d411c89b114ca037c17780c51e761a061e68f468953178425b84a88cb3023c0fd81950bc212dc10780bd09520c64316ca53043d12a653d821e8787369c1e18361011d0f0e2de8da706d2055c5ae417f82fe52ba167c7d304624a8c9a741fb859e07ec25b8523111e333c167c1fb096e0b3c1e1897902c50f0e2f081fb139a12dc572821e859f0b3c1e185e10c590f0e25482cf83f617841e182cf0cb236cc0ea88bb130519660b98607031a0fd494d87a524fe3604472847909960da450b8b3a87872b940fd42cf8bc211342288db307ea1d9499541fb8bc20b3c0fd85e1096e0f0c3d385230fa61fec23783d50bb7282c10f43c38bc2477c25483c707aa327c1e18ca68953178423184a9193e55641ea44a987ea4ba499541fb83f6178425b8213095219644e6821e89531e9c25481a10ff6193496385db0419196625b81fb0426178432c84b703f6084c34046358a46087a0fdc5e103f60b3e4e684b7259e087a0fdc1fb0bc20b3c3d3924108de0f5450588c8859f07ec2f082cf0c5b0f1c1ea8c9f07ea1be2167c1fb0bc20b3c23783d5193e0fd497d932a859f12dc11386350c5907ee2f084b703f6273416784a7043d0b3e2f089cd139e12dc309821e83f7178425b82cf08de129c25481fb0cb30fd433541fb8bc21be46d98d7703aa1144433898312da1da4471946b03f50b3e66781730bc212dc2de86590d020b3c26283f5099212fc5328a67200a454411e93b5076e1a2437f94c28d03178425b86f90cd7299410f46598fbe07742d888cd0e86005c309c7df0c25193e0d092c48c6b132425f90628c5b417c260907c8beb19546648eeb116917ae23c91488bb704e41154213842608ac09c83a08b63129c8de45a98caa16a21d0d1bf094e17f41d045a983ca1bf40b98bce8adf15bc83d45718652176a2b7c4c920c1035e07688b701ad15662ac8bbe8ad71d0c00b455987e62e3a282d3bf018113e61f984ca89e347fc449444383a619540f48f0b1db1067e0cf9244881b4184236808f1e9e0b0c82340f981f21642111c5190d0107eeade808e833f4bac255413b833e04ec5f5856b1b4632fc23f881b23d623840fd82230a4637142d88b2d1ac1088e0cf84430276227c0fdc19f17d615ac6d1813b197e11fc5578aad00be38b44229333259e12c46f484510f9e28b46b0846d0fce28bc8448335044619ac1c38528833f04ec2b5805f033e2de45d881d3100a2fb44048be924461f4c9538be326662f7c06b80ed0bde13ec43b88370ff24bb492689a90e6215fc2b892c10a8a332c0a2844a833f04ec2b58403033e07ec4048da1197a1f4c40d847f23d62384ade881083f7067c27c856a833f15ac201813b00be067c0fd889f0a4610345969333011e17bcade88e123d6206c50188c8881b11e423f8c9a83f7017c52693330bde23220cfc4030c9e067c4028cc1165a206c23f87c5011d067e2018635100a37ac66092a729621a6c49391eb2a4201d44708d0b135256f4a6d8d62827715ac02f81fb02762fac6d18443033e2b94716419f942e2cb495389a91ac21dac70a84550c2201d42ac92311b8904ee0fd856b027615bc4028ae517d904ee0fd81dd0ad6017c20184f10a0a1f7c25388cd0b5220241098523237e2aac6e1822b033e17f42068479074204e409d87590dfe1aec8078d068b5307ec2b584f10b5114162b581fb09e213e602f884689e32b9450b8b2d254e26a4047864f100a385c27892311b8d13c623c85b1255a4cea0fdc56b03f62fac6f484f10887110c71444f19b4613c471692231c3e333c50b92a71b8a26a42828e1489e3368c3e78a1713524a9c70a807506d211cc61292250bda11b46b089ab018a234c42593d30242160c07091d91c3d07ee2b584f103f62f2c5d884f90adf20245f444f988e611449118be3199e285c9538bbd13522f7c1fb836901ce13ec2c184cb11c24bcc9128b150add07ee02f856b09e213e40fd856b10122aa402f821e83f713c49118ccf142e4a9c4d481fb1bc236bc2fa8dda83f7285c4d492a70fa6333c91182bb244a17bc920922f03f61cc42f585450c5a2a5c10f462d86d2114420184730996239493f88e125e6215495b8dbf0bc6039c2b844f98ad613c46be84f90b5320246d044f9a446366432c8ccf142e4a9c6b989a91b2206343c9807510aa4cec2d485831686216c087862d12da1bf2278c4f90c9e222c40484f09117285c4d48635184a222c4028dea91170da4201844d0996238c4b688e1119e20142368d63135618c429d463588e612046f5456b80be381c2b592cf00be36246e9888b1c1218d444fc05f02c6223e99985f10655222e02f8bd7195e52c443d899110e62344245879110061f3c3f891031c0a26ac3988dfd01ea3c442cb8223070e1d522b5c05f0ad618d62218e048c27118c9b4456b8ad6017c6c48e0717ae488c6fe8ccf254e285c6db8df5135217d607385a98cb2184c99d858309f6216497986350b5115ae02f945f00be36247038bd70bea07749538a170fb22cb46fa89a900ea15ac424927f267648c46db456b81ea15ac9e980e70afe37f433685e925b915ae07a876b0ad517d602f8e091b12374c2fa805f0f22222c07a846d1849222e3e789ab11a226242d1922522061fc42f695168ab3) (ReplayFast.packedGroup 6 0x6a60f08023026a08c49188ded01ae1f3c23b83c316ba1bb411986550bea3594236946b0f120f1c55a8ab70dfa152406184090c9214542ad8e230e961ccc0d4454983c2008c32a80d7026a48c46f6847707862d743e786ed0bea359423685bd0dfa030c20486490fae156c2ae95870b3e48a419743c783aa008c55a8ab722a241840ff8fb501ce388c1e38865119e10a421383510726549444a43c78caa1bf4088858f22a90f0e01181e1026a48c46f681a10dda0f0c5f7820f02c214e21e1c0d708ee1f3c0ea802310ce260c4328769119e51ac4d58d648467008c0f086ed026a48c46f681d507860d845f78d652956260a09ac0d7100e035c0118dc908fa078432a84b704662d749678135198612bc11483c7211211b46b2413581ae008c9678ded1b9204d45f781e1096e08cc23e81950a9211b4a4486ed095a0f0c106915107023434a0e8b208a931f3c0118b5d08fa19546b285f51b4d08ce06b80231b92196c32a85b3259e37b40ea87cf0466330c8d3887312da24741f0c56703d508ce06b8023259e37b46e4813517de078425b847d041e06540b08d650dda12b405e939082c3083c33841358eba058206bc02303c2152409a81e1004638bc5608ac304624b3c6f881d501ae2d841198bf307c235a406294690afe161c2c28e1b1c4e18948e084ff0a9a552c96d861d0a810f863018ac1158619541f042338c06008c0f0865502e6171c11984e50b0a110e8dd8e2681af078401192cf1be204d471784b70cb206643b88cc708ea12c43cc81e1004635a46d58df108ea075430185bd01ae158c0b586bd088621943b4851d919e147206bc5a71ad236ac6f88e1b01ae389c2a392db024a513ca9d83188f330e1c2369151099245c23b8c1991be2083c6d585390ce30e1c236856e8cb3078401192cf1be207545f98867130621943b488cf28d635a46d584730a3b26ac3e587e283f7166c1c381fb0eaa14a428e413583c2008c2a4802303c204d45b08dcd1c5e180c5608ac30caa4b3c6f881d50eba11c45f986591ad20f8623687e728d6192428a87691c4e161433494691262030c37883e10ab9196601181e10caa03141b794690796161c2c283f31c36389c68886251cad04d60f08023026a1526226845123ae37c228ec73d286104d60f080231b9a38bc3018ac1158619549678df103aa11c409a8cc7234e064443991eb0ce225b4470857f03d6030c6d591cb1a220e3466583738a5219242a494310fc504d601181e11b9a37c43ae8bf3158212dc107813502d63fac6888dab095a1f8209ac02303c237346f8875d17e6083c23881d50c062b045618655096e3b6492d876912da51ac4718d6909f23444a86865880470dcca3392eb026a07842de84b7095e4fcc60f87812726334428e80870e061bec01147658c920492011c7e50fc64a2c3248023002a08d411c812501be0eaa292c09312310f568d3831f92d213e211fc17307a908ce30186550cd21f244c689310ed213944b68764826b07841b986270ee204d408592b5096e4e4c9398cd1263e307c9759543010e1e643818455018a12b41378391046608fc240847d08ee35aa11fd1511eba563ca2782e48467042c25b8391095a550c32a82330a4a1efc11f90f91eba0c7c01083a88f7f11e42388d828f4b11f423b8db08a4b36d46de81d50b0e51a211fc655079e08fc0ea85871bbd08ce6878dcb1bde11c41f9823288cb11941c8420b86123c9a09ac627263e12dc60f9393010e11546688135183e4c7c9c987e51202008c00a8235047226844ce80df07e60bba09ac195096e083c5cd943d0f4a12b405e820b025604d429247a5a91e118c09a856e8ea73c9c2b780c50c5b0e0404745f583aa14ec40594a089bb0dc41b48ce4894b12941b4836f1a45129658d8361164d020e377936b01050f666e58d0f04b636a21b9d2f50c5908ce0ea83ce82c3196c30385b306e6063425283f50f2e11f42fa885910b649fc95984dd0d624ae44c286f12ade08cc0b083d88c5b07849678753100e18b23cfc64d0faa08146a685f10bfa1efa316c62d0f02272c4e4928c8ea718b43c089d313a24a32316c62d100e1d4a3b2c7e30fd6192422687648ea7080c3a9476b8ed24e023a9c6070caa1e0494e87e30fd61924226876b1b6a33c42e3887109ca55246de462d8c5a080c3a9476b82e60dcc0c684a507ea1da42fa885b0fc613944b686490ecb54d42ae4753896e1e049c9929d2352021c3a98db119da11dc43383ff06d62e623a9c4a50eba11f493f875319e918b66f781d508a21d744c18dcb0ed21e7c316475391ca13e2389d3fb12ad1b3624084771afd18b666d929d0c591a6e914855e8cd70fd41f98b9282c31b340b043d587aa12ec0e9865503d221a493f8607112e12fc987439d8f820efa036c5ff0d0601b20b0c75f0c0e196c32a85b303761db43e689630fe22064389839d02c22492331c66f0fd2023a32cc4ad122518b66f78bf11c3221c468741078f2e196c9848191020d129630384a483f711943f541e183f607842edc199128e12a625b832a83c3078497c81fa878f074c8d388890c5507865a885e1096e4b3c33584b70bc207ec254808f08aa4b3c2ed83c70cc619548d3889923d605ac47087d309f24a8c0f084ab0ff618b430987528c5b288411e44f986d613e2309c5ef0bfa4c5a2b5c6130ad6)))) (q (q (ReplayFast.packedGroup 6 0x107605c841c837b0a2c0de438985c60e22269c33d0a5912ce366851e88f70a1c42b40ef815a03ba233c6070b8d110e3629166885b43fc7dc835722d90fd69b08dde87ab2f4423a8b7e878f15941ab897284c71b5c1f740cb900a008a043c0cb196d008e1e380230062098c04343c7aaee021a1aed55b1926039c65c42e980ea160c0944263a5f204ea119c7330fb906a61b486ec824f16d430d8199024e166c330926f29be14943bc869f0e7a1534266874e82bf169c90641278cc21ea42814087810e44140188023019a38a2043c03105d25134093880700620f1c1ae8127046606a425b822705d2008c09d8cc31bda028c22887cf10e6134c4b688d108520b043c5946b011e01f48489097215212bc04383c912c62064ad2815f03ca3f9c06183b704c5049e1ae83c705d2008c018813b1c5e331c6f886530316028c23a845110e610b4093896d0afe05ac37e86a10186386c2c092db1c4d0f1e1748031078e5132054c1d5015256f21e3c023006204ec25b82e929221e2ca35808f078e201c549862f1be21bb41ea83f507fe373468881a1088608ac29c4443871a090a1eac4732b7a147447043c7804600c409d84b705d21e2ca35808f250e524455b8ab51bda1bb48f287e3063219241158ccb028a090e2d387e3048614a4945408988da02221aec0230062524409d42e9804600c40fcc83f0275078625b821e837724a4047419f89c2138c2be4121a2f644941a88fbc80634bd401840878ebe1dba018c0310376186498f81f90242194c9e684df180e05ac25b9393183e067c04384551132201c0f041f98242218c0fc8807142107e69e684df03f1048688282e9096e089c60f9491033e0484a6384af20f90ba69e684df140a07e20ddc0230062080c25b9393183e021c0668455197a370c683847b07a9060e23d889c8243060c2ac4031a5ea00c207cd58b21f500c607c802300624bac4038121220a2aa431385d3120104862e984b7045604840dd955d14c207e20ddc4b71bce06dc0d08da1272614e2090c4b704560ba42e987ed079211f40908c07088605ac1fa81bb08a212b460f908908da023caa180c50d4a132a0ddc6190f0229dc430412188fa1e042e98de715522fa42289393183e357caa18d07018a13e403988e7109604840dd87e285d3174c4d489ad03f106267de835722f500c607c8023031200c20ddc0e10f3d00c6018910510c60ba41ae81bb279a137caae81e08377218c32993cd09be06ec9c981d508a211c460f808f0cd6550c1e5435d8ca6218c603816b167a2b5492d886924fe0d74aae8b3285d3218c603816b1bde2d7c5f8955f1c3201d430882e92aba372a174c45103aa11c41fa929b11d6216442d927f0c62233c4b688e50852079426582e92726359a018c5e1006106260118189078d109e36c85fe878f344c01840f9903a03e401183c7084e201c221d105279a137c4e481f8884f008c07c84270886201c9c991a88887201c1e38c07279a05ac3bf87ed096e55743d28c1f030612b4a359287011e538c90291e50996238c4b681e501860eaa213c02301f206241e3c4b7078e080c0db43c7900e0f1c5558aa929822fa21e3c80708fa4bac6f384510f0251ac60f808f1a0e13e447092b90bb236821aec60d253507863bf861914d221820ddc77f0c3229fc430418387ea0ffc67640f9804620740c180310c321e0c3f2877f180e557c3f18cd702d606243248335199629fc55d8a9d01860754304897f0b02205c55285f901f1060e40e818283131f64abc4183914e218c0668aa881af37bc6d482c31acd00c60668e2a8047035c97c803101ae12dc01185a30305008e0dd818900464b3c5e787cf08a2035c0188b7d03a62ed41ae865b0caa16f42d98c2508da023c4d588d510da248c2b385a8831300c411f92cf031106ee018802303c2331c11f8bf28063035c21392cf08864ad401183c701ae19542de8c25089a12cc0dd8ad3179e2ed43e785f5006106ee06b92250c024a9c2d1802303762cec6c08ddd1bc60da423344b3984a48942f692a70b4646ec2a391d925b6025c27a844b064635220ddc6550375110e06b92b5084e008c0f08b611b560da49678df108a2035c32a8bf30c0e171c2728b610b464a9c70d844308cf01d40b984fb0b061dcc25984e52429109e50b80d68377171c9ba813589ca04d20c4c467004628345048b7d194e1d749ba84770f9e0754228886710ca233c21487171306109c3af8869122a261432a86070b8e1ac432d876d0376258c3ca88190fe256943648189123d119e01181e11be22fccae18cc6878f120423b8d80826b15142ab40d781ae201c09a43c38b0a119a1cec5930a9a4f2ca1842d5873a0f0212ac2d705aa1a7c01587a927ed03463c4825481130e1c044824b01a20cc209ac023026a11440148dec826b035c403813486bb12042418c92846711dc2418ca68353074c0ea8ca6826b035c01181e10caa12dc09a8cc303a6120c0d48b5d04521bb4a51887312da18ac6b2846d165a12c484441a98046035c09a8cc30906074c0f084b70cb619542d986ed259e37b425887cf0f323594a5088d510da248c2b386fc826b0784011813501ae19540d092311bda07543e7847707862d7437682330bea35940d48865114a233c213839328d61e242368ab5156e102428a83351c461ea439980e706b9) (ReplayFast.packedGroup 6 0x56404741b783a6021c25b8db11aea06dc69792830caa222429d41c7805201bc0438cc5010e01bc6528451140e281425b810b0452008c6488369038e1f4ca73840d0e7e1cec3a494312ba9071e6528c9108e612dc64e84ab11b500a6014806f010e12dc085822902c6076c0ef84632a1a441483d81c703324b146628abb157e36a4a7080e321123e340488d490ea5071e01183f700de021c25b810b0452058c6e18dcb193a35d430281d301c60da47c690610f6a1ee40828ed9211e492c0b582b5038d076e04384dd00de12dc0858229004600c40ed8523198a1bb468794e103a6038c200853c83b712dc6a3905f08ca41ea037c023100a01ba048c24b08da0e041988329016a092c04883df04ce4b641df417f9dd204347da406f89ea01ba0b0c1db041903de38a805b0d960d2c06bc2612a461cda05bc47108f235fa037c16102c601bc05b820f2b8e083c07b8195041e23b404380231a8e0b8c05e807d210902de037816102c602dc667808702b21154011817f01ae2c8c5978b39043a0fdc0ea80a90c620f3a06bc0d7010e008c25b83f705d3298410f40d7a20a035c22a80871aea35fc6d0847103aa195417440d788aa0b3c0ea847301ad0b3e04384b714ee087a0bfc087096e03144d6821e816f01bc0b0816302fe02da15bc51f01624dc415b417f894e1f7c32782e30ff617bc25b80870ad206540bf8d4900460b3c1fb81b0859f129c3ef87fb0f42077446682e30b625604271825105dd02de253864f096e021c2b48163010e008c6a382e3096e0e440ac9149043a03147ac851f039a352405b9342843b2c8c23c8b2e82b30d841b78b2281af02a431882e880df05840438da906c22afc55d845505c6058c01192cf1bde12cc06b81d502b210041fb8d0f1b9601bca798b5f0c0a195406285f50a761f444328869061a21aa0acc2e3010e4b3c06b84b31bde36a40ca95bd0152238c318896d0a762d7c10780bd05f503de7f5817b012654340ca89bf10660e34ac4802b01ee05620b0c4f502c107862c28de48123092c048916e82c3058c0b08ccf1072021c6b38da91bde12cc2288087157e2aec011846d29e607845af820f00de41ec2008d0e83c31954011860508da0754228808706d207840f583cf10ca21a420088cf122a1acc1c0824b01820b5416083930845078623680870046030caa28e2501ce05b420094eb1a1d05b68b8816d20f505860b181e1041e023c0b084c50ce10586107838702c2131c82f41e19072058c0f0821396a2023a0f0c195010e008c25b8d671b5212b46e58def09660fdc228840908da078432683d9041a507488441e19ace2d7c1c091aa8363372c53085388123024485a41638046201427a808717e2021c0f08b7b0fa6074c0b18ba303622ecc3d3852329ce0d8423f924b179a1cc45f282c3169507860118805010e087427a8213010e2fc404389c903c1084e1678087004613d425b8bf12a56084c2538bbf17660d842f542cf82c6023a10ec4f5199e2fc20d8c163010e2e8c5df8bb316f611541b0818282c7008c4028087004620245a88bf0810f008c40295770062021c0d89209027608fc10e81b124120b3c337808f0362021c9048163096e07bc99985f10bda4b04047832b01a62f440f783d5096e12c45db82d905860d8488e813923b23eb40768be682c7008c25b8087036248240f7816307362f443e18361176d0e6e0b18bc2859f11b42d78b510fce0e1ca3589d313a21f5c2d5421d88c615220c1c02307ee060a0d8d2f9010e07bc25b867a810f032c0d884b70b5e285c33685ef0be20b3c209830f059e104cabb803103624b0410e813b0b5e19b42f885ef142e008c25b8b7f010e05cc201875d08ce241465085132a1230941d69008859f06c42d7866d0be217bc50b84b7059e4b3c187c32b29e10b3e0d88a17259e32a20d8c1b1259e4be41cd82cf03aa1144abb8031061e04ea167c39b059e55dc018813b096e0f2c3ae89a1043d0f2e25b8995043d0e6e1679577006204ec3e9802315962bbc20184bd0df22ca2174c36f07950b3eabb803102760b3c22881d505d20c3e91180170fa6333ca73873f0e761f8c3b48983137650c2174c1d508a2488c9539577006204ec32a8023096e2d44047836f018a14ec435884b05d20f2c1fb84031382087a174c47108e635bc6b882e917510b3e167830f06832d4433742cfa446005c3d38ccf13f60b3a187d223254e008c5a8808f06de0c3c1a084cb08de2b3c920434187ee2ee2187c08f2aee00c409d865511c2238c979896d0cc618ac0b9863b17562f1c5e480e709f906c697c92cf2aee00c409d854d0cde129418792a703610c3e0118b3d164e141c56a41b1894a19bc0479577006204ec011830f02e6100c331886912da49fc47181b107ea132c03a84731b2d0c3e0628655004618145db8bd108e607542fa86fd05860f2c3e8886510d221ac20083f7061b1ed4467891511463b6421185c5061a0c3c0ba816f07361ab41a0454d88da1526abb8c248a73129c2b5450788e6100ca3143f587ea2f4227fc4ff0a0d14b63658b5882bf09f466a40d381a6057a068c46d01a1119e32a84668a4b17dc2d042c780660b1a28fc12b0c39147632a88b48a07017c62644f59012008a018c7ad0061138e39f873b0e86005c34f44e19de21cec39f8579002e391226fc6bf0bcd)) (q (ReplayFast.packedGroup 6 0x5ac85641dd811e3974060860f016a0bf47478045222205ae0b5856103990116a4a91f729fa07742a940238c1e15442aa80c1016a0b8c06d800b232a438c8c586af04e6221c43f895911561ca438680452226008c0f98fce808b3a4c74a823f230e10f417040238c1e008cadc400b85c6030430780b503f2398472f90e121b61c3c3568729129e256492188af001601142e790ad1f3a0ab486c41f985c6030430780b500660c4443e888710fe490c4ac88ab001601142e781f904ce3a3c7489111230a0ab6a7e843d0403080405e42678d5e22ca01ac5170069096608f81131f9109568ca82fd21c505ae04780c104aa46540b5870d05b9095617e90e30e1e05aa11fc4c106760dd20fdc1fb215908760a3909084173ed417e8fcc83f743dc17e911083f33f1c7e78fcd0d6a22ca0f9c113048a21fc45586b50066011421881df899245ea011c6ff0e0a1bdc06080b5026201a4217938b01fe18f42cb80230e3e1f9a011c239277e128c01184d50d3e2a4c4f641db8e3a071a01cc0390a5d071e18b9356836f209c27341b1807e139a09bc061026d06be08b833d27a20ddc46c93ce831f0194156818e83231b6c38e857327c249642918744809323cc2974035806a1a9c024936b27d9063e0218143286505ae00595230a5901160898044826f04dc04f416395ae2d8c03a8c0e81d730b40758c4082b3056433a8c4708fa30e20accc4118a6122461d4135959a2f4c03b8b88824f049c6c380e301da2d02093caf1195a039c64640eb858603d2072c0d115c603b456d40d181c6039461840cb819631042478c528197120c23a8c46817b0ca4a3e93c50aa502de35195e2815346b42ab855b009e13dc345831c8127068405e40898b66147409a863e810f01f4848406fa122082c811403180622bfc03c8b3e806301d40398cfa80471e8c1d389bc801b01bc33784f5001a02240c5806f0046100c04384b7012600c43e987a7011e148c3fd846f260647ac47095bd149e087a018c08900de00340118403034a021c01884b7100a023c11f8abb157e04ec9678def29b2028c8f5878b11c2132c1af836f04862d7a044c4f5015202240118087096e28144028635198902a60448023010e202464892cf016d0226037800d0046100c0d2808700622024402808f012648c466786ed096637bcade808911c61f2c4b688670151024e0118809010e12dc96780b7149e087c04940b780de023c0118809010e032c06880b708e636c2068c00d0046100c04384b72b7a239493f82e9001a008c0d28031259207e2065c06f011e008c4028809001a100c0d28087006237bc6e580890eba1f2c054c13b0f161f8a049c087019636a2044c473015101be27a800d034a00c4037823f011101be037823108da03440438023140a20146628a2f0fa6024a074d09306964132068c4f500de48c4667800d034a021c0118031100a51ac6f787690f16114404ac1d5130604ea049c4e329cd01be0118809001a01bc06581d508a2069404380310126372c41f946b035e04ea049c00d00de0694018875d011324a409d406f801a008c20181a5010e00c4404880500de1f4c23692af027608fca358769265636c40d88c9c80df008c4028809010e2cb46f74029845640ea006c4f50046201400683410046021c006816308a237bc0ef84551ace00a45af8abf157602540e9844d00de53840688d0f01260dfc8b782590112021c0118dcb24560fdc0c89315234d03466d481df0fb22afc55d84b708020d941c380e903320e7c11880d103f65224712945701da0954a2d8fb281d3372c9158490812b003422a806f010e076c662400d82b206dc0438da902b2058c01481c7001a2d7c55f8abb012a0d840758d66812b021c0e380951c56008c302802916be058c0ac800d071a53840e9819900de12dc07487b51db205ac30992cf096254248b083af22a103ae044846d29120672074d147286a452204ad10502c500360438d0f004610040438b5f157e2af455d8ab903a606646d494e106ca14f426580eb01d203b447088e311ca38948f5896d127a23fc0f985df0bc617940c780950f76049c715865503d205ac0ba85c30ac6003470c890f0b12146a093c59b0062049c0b581e501864b6a04ac6e30dca025470c41c782b201bc0438cc5036f176c0b14183a262460c1a3910e82b300a40db81c700de021c25b94dd02b2087496784ab05d2058c3e9802307ee060c8b8835f08da1fec3fe808f0c263d3c1db82e4843b021c0e98023043a351ca6e8d7519da0d9429e80e101da20c46e0421d810e060c5a894e282b3021c597818302b2084a0e3c1b70052058c043802300622d7c6e5922b29ca0fdc0c891a7030621d446083dd04b20d7c37683d906c2024c8b78d66836f00a40378087198a2bd4011806f010e32741fb87d3096e324423c81b7038e12ac652917108da320c1619397224d071e6488463038e0d840edcb511905071e1c69146836f008c043806f193a324423c83f7096e31bc1b2825b104a06dc2558ca521f20f4c1c38f4f21e6320a0dbc463220100a60438029036e11441678dee836f071c0148163036e076c0cc84a883b701bc01481c702c6021c25b810b0452074c26184b11b5253cc6f79089250619542368873011e25b429d41b780de021c25b810b0452058c25587612112441423681b70306) (q (ReplayFast.packedGroup 6 0xfd2079c20101e60cb62d1875884031fac3c0832c8347475c1b493c50346080220bcc33080330dc4038c2c865b2bec1fa85f7285e0f3c196836707950cb61fa80f30fd6002c20086bf065a4d32200c3cf07ea17dc079800b0802097420686db0e820dc4ac982bc881b1f9408b87ae831f008c3dc818e88030fd400581a90fce4d94125956c87ef070c0df85fe804b1f9c9b28335004a0b821fad42b06cb0d94404880718d10d96632880518cd045e11a8239018103ce079800b022e17542fb845b0d9e1c2c95383d515f60d921eecc15181a2024609436587960d94a1543d5986a30b44048c32822f116c00586cf022e030411a81558fce1f9419a411780161d1c079811705660e648eb8154822f002c079860f01b61a5a079c0f32556116c00586cf0fd6045c3c083d487b308e438e877687ab1c2c953942f07960d9c1e7cc3508c230da1e5cc15056f502c60b411788b6002c367811704720adc4cc87ae822f03cc005874708b61b3c0608235054e0acc26a84db022e07fc1a0c69d0f5d0ade3a381a905660e6408e41a9a3ae0da2079c00b0e8e0d043828afb0682002c3679489079606a432f866d0bd217b43f3871b0c921f643a2850501e615dc153825d04960ada0d4c1a928550da6060871d0a090d061e78c0906d20d9456b432d81821c742828499065904761a0811c822f0dc408b8ada879f30b4606836715bd0f2e5748aeb100a2b7a1d1c2bd09aa0e8c26d43b79b1a200c6c543ad8dda50821d3c52327c1049e0938f8c873f1994ae0439b810e023a1ccc31b0d2d0dfe36b874486ef04b40434371866e3eac1998fa486c33a441758e72868b043c19e8f48866f0cdc2874341823e04647b743399d1e0bac00042598d9e1aec38540f3a7c21c749e280f2822f096477f81171d4d0cb615c86db2b050cae3748f0927550c76023945483470c6c2df405583460fba005c00b046a1d543a886bb00aa1bcc186c58f002e1eba17dc6cb063901563aa859f0b1e002c3a886bb00aa45648ad9147061a0bec38586c30daa43dc18e87e7264a1924100431d8e1e512c2aa82e30636454c88d86ad06961ca44a78959244e566c77c82871f6a0214774430d80aa451c3aa85a70b3e168c00587510d760c343858ccd0daa1fac57d90f7076650ac8a0856f079a08a41158399032a0fba186c58f05f50a3e5498abf1516201455b40d78d96035a100d2290ab9065e9b685ed274101563aa8751001608d42c7801700aa1aec37987ae80ab002c3a886bb0eaa169c2cf858f0b460a3c26d84d505f652243f587e70c8a190432481970aba015499284f6832f0ef435d870b0daa11bc00b8235009a512c1d980d506360404112949d0056065c26681c30402303c6098c1117ea18cc56b410181fa07fc08042fb802e0bea147c7550b4e168c147830d15f650ac1b886b318290c363aa858f002e002c3a882fb8d7608d432342e9805e01fa172c5ed0bde1b848fd42dd817253f2167c063013606fc26d41dd83ba444c19e8fce855b2c14583880316050a6688a910b0b863fc2147cae915be2024573427384ce56e400b81191e923d94793828309920f1411e86c0823b3a7c08e800284cf08fc74f810f1d4d097619685b684ab50a474f423f8226046478a421d813e0284313885e8403080476b820b85023bca100c28303f30a6488041f38a2e110a0efcee11e0a3b5c1998375115a22a444692271a89064e6368afd19ca33849ef8ce2831f3bcc7de917904ba4492080c67706720cdc7e74023a2623c048c8825d1f95002e0058023218e04040c790f704f6451a080c101004604c4307418f82020194307804300463a14743800b04ee030405a82390136027c312858b002e00ac0c984168203008c863800b1dd20a4c8a340238016008c080818f215a076614090d0831f0a343db41018ea209dca0940238016008c766829921a1008e005828f051a3bca005c00b00463ba4080875505c6183c2ee80c0826304fc83041018eaa183c0118035a2b2456c38790c70d5e1554394853722a5008e3aa800b0c1e1554011919521c60954782918b0d5e023c12284eb110e14244ac892d279e00d47e781df23261ba4022c7b922f500d6307855101821d442c780348047183c00580c100460b8c02285dd1d990116171860f01820bf42ee8f028047183c2a885550016030405a808f01b6008c7308e5f21c23b3486d870f0d5a1ca44a78959248622bc2e790d9087a01147ce93eb215a063c3a840458402533a011c00b0c1e15540f9808f0aa203043a8858f0b3e063c01a804502621abc1338023129e091492193eb1f8d00d600b80db01ba02d411c803527120184042810100561bdc37f81d918f507ce7818efd0a6e099a0efc555031e462c8898245067a21fc45581df06e9077619f83451f4905ae36286cb221d04c67e6918927d648fc1224045a2163e94122834510fe22ac1ba84c9220100d64eb8e3a80471c3c39a400b8eaa002c863915922b61c3c357952d110e2564392400b8c1e15442aa80230016023c02282550262437c86d80351f3904c617e820b232200d48c4400b8c1e15442aa82e301b6002c8c990e32316145c27540238c1e1544011808f04aa01140988f9d02263e741a285a715b504c6047820b0c1e023c17e821d068a044c56d4045811e3974060860f016a04c40ee8e5f008a) (ReplayFast.packedGroup 6 0x29419780bb070e060c275808f046a1fac35f84e10ef60f74271800d19ba10bc09c95d6830702ec1c3808f014a0cbc3f594890d7e0ecc3c0948b0c86060c57d83ad07ea0b0c006945c830743c489282871dc102ee05d80e995f613aa05dc1bd014a0cbc11a87eb291213fc35f83bd01d2011ca5d80610766527404f877b0176138c91783d30c4228c205dc6250f020cbc11a828f005602ec1ce8105032a072431084730e96156a074c0a5065e1fac35f84ff037a08d41a380e90e921d2c420823d03061146310903a81d303a41e94347814a1fac27f81bd08a21d243a5878107ea00340c18f491dae443408d828b968e2d244018b448307131431083470516060a262d08f05163b02228c4ff098a06f6052832f046a1fac35f84ff085e1d243a58d1b0ab206f43bd878105121ee427183f508a200345a344ff95f61fac3c083ac89d7175426e44a98452575a252d3650b7d0e9605a834c814b029405a8317069b1f9c8eb82de814b0294116d4b90fd506f6886917505124632052c597037a1d241168385011e00e4252834d014a2bec1d240a5870a023c254805d0a9a154427540398a3e35240528539009e00e21d2c1bd0e9608b41c2808f0a261d242b793bd0fce521c32286490a2a15742ab81cd0dae1b6402784a501be14f49cf83f70e1108b657d81bd0b360e443a587490fd61df406a80dd0fce15f43f286490fae188c11684ff0ad61ebc23c83a4845b188c8698f0f0459166e0de874908f213722aec7af0fce4eec9c241bd837a0e3c1c2808f0b361d342c7855d039a10ba2cdc1bd070a1d3c2ba838f277a1fac3f3845b0f5e192437a8557009e1e2c35c41bd8b2e06f2263cd8b001a30ca0dec4c70722166c3a682e327b6167c3f5877d0efe34d40de8043013e02843f287e7003a018c03386270c8a1f5c40a459b898e1d3c381857c8b2f05141c38902898f2bec2634589a45e116c66644c7898e0eb22bec7e70fd61dfc3248d350aad15763a7859f0aaa0f3caf5855c8af314d49dc45778db6507c13880190a4646da2b9d16b1ec20c24866456f9cfe39820a0c1410086529a178cff71fda0bc480642f980d20be2275c7ad08f2578a1a6c4eb069915ae34a86d70e02018ca68809a8ad315341c5874f0b1e15540f983cf094a145c1498cdf1a06039c58044eb89a21c221a3cee1068e3bea022c54d079e154428b852f11ee252c37586ef0d8a011201cc54d09520f3c2a886c70a2e00e223cc47909d645dc13d90de8acf1a2413841119dfe3a7c0888ea68acb1ee418a4563929e254c91391fd08fa158c85c9131052e09122b1c563058e438c77c8f9c8ac7464c77c8fca88fb11f478241f380d204ba0dec0a503e606f48c4918b0d0e3bf20dec0a5048a1ad44438959052a158c8c885170379158e23891af226915762a684a90aba06f428b8f028abb220429bc5371d990f3e1e791888a5b464489882f71ee10d361a6852c8ab31c8c880455389b21d241494223805e088a2a8c6a30d5243822a6c4a72321152625484a51a36146c1a486a91dc2045428c869087370e1c0a2839a869b0d347d283471f550d361a9834d21e114f605282ad022a14e67668f030a6f0bc4770452d9f8a44241a4912a8a3742e485683491f3913ae27584788a270cb48c74507a2620d3c8c142959e063c144af8f0083e7438487190df1d9a07cc86d42938526437c766829f21a10a4e2838293052a3c02287ccdd19d2201c6724507a2ee0a5c7794505a32644c41a88fca89fb19043228cd3282e5064032809f033214cca7a44f5a2564364178918489d70a2413f90d089bb1c8436044cba3e646c43448256899309bc1368689001e095a263c42f098b11cc074c62101d113068c48f6d05ee44b216bc96104da09bc16b95690d124eba13ec6c50921029613e80a4897b464c1ab8fca89673f3478a83091f39119e86c918506123daa230c46108ce0c248ca83571f9912ae310806e8953080488844a7a1be0bc4898427d84fa09fc1458ecc837b46548c890e122663c0c88886a9037912967e684a39f3a0bc47d544918d520a5c9c382c688fb3b8477c8ea684fb437c780827d221d03a6074903a88e711f42399113068e44d223ed12b230e0d2c8844085810a164cac94479a21e42b414a910088e70d541a790f088e31c3c393895f0d5e437a233d0e306ae3e72232cf49061242b2230cf7506ae3c52197c32f10b9115686e83091edd11467a481111f49110e8dc86d528323f3478180590aca045447d4431a21a3b5c08a8fa4885f10bc88990f106a23e92217c42f018e0d2c7e7442fa26a0d5c7d543cfa1b60bc4896432da25e0bc486e4201a15a0bc487840258faa116c38c400b804a0cb40058025254e1f9c324874724f6112a0bfd48918f500962ea802481e705fc7ad40d1a2ae0a248a3402595f610bc10080f31d0a3a1c00583cf0fd617dca1780d11eb6097438e80250eb2163c3a286d70db20f6c8eb81a305c24f84969801900223ed42e6810d0bfe3ba483081bf01390096005871d0fd61afc08b86cf004903463f586bf0bee03cc8ac8117001601341cc87e522361c4421891570eb21a8c2c780d101be1ebc2aa82e30db61ca48a9889b12a6564c903852f1dd1034688d801901623ed444d834d01a2039c36d827522a212745ff44318fd61afc36787ae885f06a4005420195f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3bcc3dc80cf1d4e04069c783c480cf029401d8067007e030426a8aed06d101fe00587eb007e456477491570d4601fc95583bd20060ab4363805b09b6451c3dc81ad1a1a1ba4af18d111722194c4a58211105e31c408e82c480ff4564351860f0182431c25282e300fe0b1a033c003014a1d42001c5d5014a00ec0018ed721ee04043a3910d023e1b3c3a3811700ce267c2ae41018baa04042fb8003222602943aa911121ee3b5c01d800b001a1fac09683bd22023fc40d68131055a2b1c91785890bfa473a098c70f02323d242aa944b22160b8c18d86ad1e0e43c2096d11103f61a1c8564101814a00ec08b800b001a040401d803e80071754001411d83a6208a080c6fb0de628743d74003800600ec03340d7a45e1372001c00301631b3c0528013822e04aa001c00301ae004c35d803b014a045c005800d0eaa02c408084d509b604742c783c4823b08fc0ee8afc8203287426e8aff0b121d5c13940b1814a035c009803b28960c6c07484d509b60404112846f009a02943aa803b022e1faca4487e50f160ef41d9949d0bf602c4015858f078a5262058c0b10a9e0dc40c9400381ae004c01d80a5001600347818ef3025a1d1c001813104aa047457f82ad035e135426d8743078a3a9a098c6cf0e8e1aec08b944b063604c477084d5066603f41a0412d9e063c1419f86cb0e1e04b412e825506ea074445483c907a20f344958efb1dde1cdc21c87ed08bd04b6a2582e30636077a06bc0d7002604b405286bb0076045c2fb813189ba1fac3bd84e2825b0294a8e40d7814a3ba4009803b022e035c3a3812d09aa136c09c874722aa1b3c774944b063604c40ff895b0ab904c67da889b022a2bf2096c6cf022e002c0068a1d09ba1fac39d943081af451c02d915922b61d5438780d122a200fc26d812d1eb6163c1e28fb5021a0d5c15687ed01ad04b62cf82fa8257116c0aa40d18e1e1fbc1aa80d680cf17dc01f4013814a00ec009803f09aa136c052803b007e03043078117001600342fb8067094a0374307407f910e2564397406788b602d43f387e501be1ebc28a802505c61b0c1e281dd06ea22b444682611e8a016c75340138182183c08b8ee9228e00fc26a84db0fd6456486386af0066016c05a800b001a1adc0098067021604b40a3850d0a521d54385871d17021424aa593bf228201fc3ad8413105220644aa40678d5e02d406f82e30d0a19fc387815f22b60f345c09140802700cc009804b200606b4123887d110611ec4659141080e1d8c21c95f6807f2bec26e403b80ce00ec01f80d10b4e1754052825e81a304fc81d4067814a00fc87b81f91dad00fe13d803b014a002c00681c9007e0a14140917721a245e4a1e80d10baa019a068c2e302160c6c095912506e23ef4a0a82c880cf097c0a6907a807f1754098825f029a418201dc1d90076034476b80471cd2399c05290f72222045c880829b221e1aeca1e82e3007e1eb438180a1013e08743c2801f0f7a49f49e491150e1a1aac393895312ce106c3ba875f05320ec487f403f8fd602940ec803b01a23b5c88090f70536443c01f8047059e0ef403341698142070c26640679fe20ecca1e82e321ee444408b800b29121e2c0b4805f279205d488586ad00ce09747a4841d1f4a1cbc053810f0e25019e171804706361f9487891af129e489c16489c71f4900fe01f823d1fe100fea1e82e30d76029488880670636060c87885290e222604385910b0a1200fa033c6bb008e39a473380a504be14d4050809f199a40ec03383f681a3029401d81f921ed00ee0ec80a5036200ec10580d1050a0a0402384db1d163a348bb8703014208743c281c10f7a017c9e4900722fa170c8b940d19d0a3a1c105804709b6451c14491570e06028410e878503821ef402f93c922b900ee0d881d9014a09ec0688279050a0a048bb825d008e0b3c35d943d05c6503c005800d09aa136c7b291791d1610747de833d021e03f41bc8225115a070c90384cd0a1214c401d917281a306c413d80a503b20344142828122ee029402382cf28961aec171831b281e135426d91791d164494199871101fa08940e181c10da2133480389810a1245cc01fc6ad007e06dc39440d181a24564a25831b22361c4417186bb008e136c8a382590a52260438591530a121ab4394894f12a6489c903895d09ce3ed401f94bb0382400a13dc0a5041506c62ea81d9014a082c0d8825f04f60a141409177008e1aeca1e8535281e028404f8ccd00ce3a2c1fb907a84f7082c13cc25f01a23a1474380470d7614d4050809f199a019c1fb906084bf14a43ac89810abd06c605281d9041606c412f8285050245dc0c1d44b0636060c27f425f8362082c8ac914704b30a248ab87470a6a0bec8ad41b1841614a43aa875913020964a25850905c60c6c12f8281224a45e48b987110d5a41ec394822b0382254c80392070361097e3ac944b06360b8c284915922a6446c35687110e52254c90384e7007e400c11ec3bd0fd5082e11e8283041508f67748287228d076605281d921ee42b4146910083b302940e481d9218d072613d8279228d06f602d82e88307011c3a38535026e10ba05dc35506a6149ca0384b2814b02ec1c280a50fce475c944956d04bd02ee05d87eb03060c4c35f825700220d320c1cafb09d6029409c874d08f104e62e087e68177) (ReplayFast.packedGroup 6 0x22b4454888d244e00e468f8fcd1f96508c363800704c100e689880411f55008e3ac800b001a00e42aa804900b60cec199802280b7016c1ba88ad1156223449f894d04c24f3c8c84049a2b2446c8ab91530d461c44024404d802601ec026802901be352405a803b02d102dea1887ea814f00a403fc2bd000501ee01482b900050186005800d06d20e8409340399dd23c0c770833306ea22b445488ab111a489c49f9423000e4f3c130401380061bdc009802980060e2c014402f8a2e573c29740298072444403f910f0d46000c13b838d0702023c03084651e920abc17b8ed7220243c43dc8029005e3e94a03911302d61ba44a488cb082212fc2289108805f00bc053810d117a20ac41688351196104400680c880530694014406180060e041d2800307020e34047807f0072443c8888277040243c4157804d1dae44046a487b91f4a021c11581a502d2031c3a5910d08621464041403980060e3401c405586424dc201cc07f00060e0401c805500c2464403d91d7292901ee7b98e8f1d220e0405f838b1f9a01ec1578f03021a052c1ab8353232a461421e8f4e80f70e0413b80f722f10186001838100aa00e403f827700f6501c8fb870d00c20abc05c80d10d8e1a8c05b805b0226188483d40d180b6464c06891830177188484740b9a3ee1c347808ef30d8e1a8c05bc7b9065502c60988efa80c3501c047827707ce149c05b85510d8e023ca03852723ee1c3405c827700c2047c08187b90ac21ba44a1892b0e7202ec058407b80aa00e4001838b070201fc13b812d055e05743a58f4f0222016c08d814b02de1b1c35181750f721ba44a1894b248620bc9f483d1079a05fc01781bd0a3201ec0d2822b211905fe7b084391ed505d67b2822322e905be7e5917706a6460c8478439045245a419391c9079a2cbc5958807166504467808ea71de6044436386a300ba1ee40a586e906a6250c77d92430872491c1e68eee82bb000c03f803900aa04b4157838b04ee05740b784bd0d8e1a8c0c487b90dd2250c92193e9079a390c216416f833e08e40a581470fd608ac11486bf077a06540e588d705ca0eb20aecf011d4e3bcc78286a300ba1ee41ab95e2825b0e04047827707ce047c07bc08f096601742a886c70f72578c37480bb08c2250c2338f4f248610e492383cd0ae5015601c80030702023c1c5807f04ee0cbc29682af00aa44cc7818f7322f2016c3dc80f7232a1d2c8c7851902ba241a07bc34b01ee052c3f680c5082d015602a803900060e04047807f0a5a1b1c19782af04ee1a8c08086e91286490c07793e9007a0f449d986212bad00f601e8f6481df3a7c17b8ee080ab000c1c0808f071600e425481ef00fe14b4363832f055e09dc02a91331f9a3c0c7b9810d01dd04063dc93a7007b0bdc892403980060e041d280030702023c03f803d0f1e00e201ec003071601fc13b8055232244cc7e686c700ba0d248f7814b112224b446f84b9232e04043a5918f022a3c0ca698551007904068c886c70e9e46542aa87150e6e46243f686a7020101560018381011e0e2c03f827702de1d2c0ba82af00aa016c043822b034a05a468d85590d8e1a8c3dc86e91286252c921882f248e0f34096851901060b1408a8fb907623dfa02acf011dc23a9c02a8ef282eb0e04047838b04ee1534251832d0d4600f429b8549022a052a01ec05d0d8e0e04047838b04ee06043dc95e30dd2146c4a2887f0e1208ac0e082f1007a567a0b7c003071601fc217816995f633441d64101abc61eb41d6407f800601fc08082390e9a1d2437b85750ab904061589111040218b203fc00300fe18b2078c10d014e08ac11481a503de03c445e407f80060e341718003056201fc197823902023dcc15a8f0302d247dc05f868b0d1e1a647478e9102fd05a615884b3021a0e2c15887490e0a11841ea800d163901fe001862d020201fc0afc145212101fe17180030e9a1d2403f41018202000a078c0f1107a20a20a6c1a50455052e58e800d15b5051e793810d1f19046e08d8f6f021a3f2208dc11b022a3c52098c6211d8104b67e48349225d047e86883091ec9047629c81db1e09044e8bd80d122e1040615a82b104ee0e341c0874d0e92023c03f84550a4e1c3c1e384b3016f029402d80d1016312ac23340a59d9a0c2474f407f8aea1bdc9de855c80c7018c8e340038baa000a01dc3711135000e57d80a500061d4401d800b09ba1fac2fb82ad09aa06a41de84db0f16040402f940500fe0e6405883451f963dfc7d28fcd1f7a1b1c35181730f721ba47c0814a8163456487b9157228e400c7da8f5b045e1b1c35187b902ea05bc02e80a70dd2288c9a4407f86e2019e8ac90f722ae451c7da911b00ab1a8c2b240038162000c05287550a6a162400180a50eaa14d401d811709ba17dc3f5845b0af202843858ccd00ce1a4c02383b3253e135402a821123ae12d2033c45b0bee183c02187e7059e4f6c322816909b5000e2ea8002807f128426a402386e24134080912a8007000c05287590b4e000c01d80a5007e008c76b910f00ce2c143dc910080cf43dc089903b1f4a4e3c1e284d4804700ec01f92ab00ce029401d800300fe00fc156811d00b6044c26d84d5016e008c0808fcc816f040413340238fd61afca24831b0202008c0c78371016d047603f803f1e063c0435184db09aa)) (q (ReplayFast.packedGroup 6 0x51641718442807b1b6c138801f0e96000c11b855c8013000c0048029065e0a8c36d8271003e08dc3f586bf0f5d0026004800300520cbc1c3808f28b21d3c0a880868013000c01e8029065e0a8c0098009070a010c070807101d213fc028829f22f644941a7843302da08a2028d1930176141a021c0e909fe141414f81208013000c014832f0546010c032831d008e027c3128009014e505a026c1990131010e01e82e3002600a47808e9f1dc202ac0218ee1052a253c913804d2845010e782847d114225644af403d8052023c001832f002600bc077852d0546010c264803d001f09c40078a2f04ad00f61e484b7011e0cbc90284c10a2e1a8c34486c304ae01443d5803d020206b42058f810dcd010e014800308ae0cba017c237291a522c344868b016d00a6014815f0052000c01782e306424384021827705560aa41be919122f23c0c16387b900662214443882f125a015404188fd1f9a016428b85552311016602c8081034a08ac8484083a322463c28c86ee80ab464413e9194808700a4017913306424384171800300861d2436d84d90e960f5c8c882711e06463c7e68057058e00cc14b8519022a50da021c385064243841718e8f1d22000c8ca804323221d3c36280451e06334c0a08049a832505c0cc85330d05011614b84910f5a137406b87a71049010e3a68443231d00be01d800300861b6c13882a3071600ba021c0290086023c00180450716015402440458052010c00180b1008901261c5874f0b3e05042b48f02805f00a487080432322023c00180450e6213643a5811d231e0a5c28c81810f7200bc84883cf0456013c0d282cb010604547e64045811e1d3c2aa839104ee0aa40228f028087000c11b86d50e9a0122014c0030052022c02140b1854608b2053c1990dbe1b7404cc7010fcd022e1c5838f070a015404586db007609c202ac055289200642b3408b87161d3c2cf8141070a023c1c785690a6d019e34587ae8087000c02186db046e1d2c03391f307020122033c39b00861d2c00184d90052019c13b82a30702023c2538537094606041968519022a1ee4041814d0e11019e021874b00061b6c11b8271003e1572026cee1009a3c12021c02900061d3c021827705460aa41c0808f0aaa011429c404380521d3c00180430b1e07ca026c34f0161010e014874f0292000c026832100ce010c27e87e680cf1d3c57d806680ff000c13682710f5248ba033c2e300ce15542cf807f0116464c89a918b0d461c442b1872881171c3c04c83511f96022c7ce4099a17244c4045c2970d0901fe0a5850f082e01dc0068d8480f70a4c287406788fa3c14450805b92b211c2026c0290e9e05241c8403b801e57e201cc237086d00d600186d5046e04aa014c7490027000c8dc874d0daa08dc0cf855c80071754001400781b6023a001c007222200a487b800b001a000c13b8013006a09747a483030072443c351803b220210743dc8fa5281a22b445581cf127e04ca01dc007000600a401a82bd0073444487b8f490606183c005800d04ee0acc76b811900cd00d60098007222200a4005800d000609dc02680350eb2050c15c8041007243dc87882eb1f4a00ec1f182c8802700a400390f700160034001804d002609743078f490566443c3ac875122020c943dc8fa5021e169c5a34013818601340388007222200a487b800b001a000c13b8013221e1d64351857f028601ec02d910121e21ee41758711168e382c81d822b013237e40bb893b109a048c19b923280cf0dec455893f0045016e05a831b0699008e39586790e5d001e01185f700b600a43ac800704ba1d44307802300ce011c26d858f002e167c08b87eb26ca1f9c0d18787066a46dc32286410db21b5c00c83f70139019e02d80a680bb099c079405b80061bdc01480070c1e1aec20640358052000c15980c1016a010c26d813f01be0acca4487e7165a191432080bc800f008c014804d0cfa01340148003006a1d6415c800706361772003c0230052000c026800b001a00d415c827700b60b8c06a83a3000d016e01487590b1e005c2cf84db0ea2010c08b808f0a3e4dc4033803b003202cc19c8361013a550438d81bf00b61a2405b405b805213543a887f501fa00a426a8751022e1fac9b281550766098c25a40358086008c014800b001a000c13b82b30182136c26a80b5083a037c171805b0e8e155401a81dd01fa0dd411288ad038247f480583111f3a134c871405b8182045c3aa8b8106d210ec24d869d044a022c0e094f6809b00a400180130579010605a831b26e1008e02080230b4e04e2020c0290046183c12e81170016000c13b80410eb21d442bf871d009a0c9402d929d0ed21afc2c7801724fa1f1c96686190456418403f805d021e3e3202ec00d168a2b344d481730f91016e3a8825d0eb20c94398800b001a167c2c7805b00ba01fc0878fcb1f7a1ee47058df902b6380203fcf711ee63c549d386a3019d01765a28b4710062bec5a4405ba2b2451c8ab8fb50d461ee402e8b472bc6039c700404d805201fc020c0030052008c37f86f7022e0c3409c40238046036c011802900821d640a180a680830e9400186ff0dee023c0118029022e0ddc0204049a90e1572020c50d0f5d008e014800b001a000c13b801300f60134171831b0046001c01cd38f2b25001e01d806706ea) (q (ReplayFast.packedGroup 6 0x62c32e92a7189231042ce86010196314c43c87910f9e21d443d891b132213ec3f88035189500b62ce85f10bde4b0410b82210b4a49ec9538055061e00b440289f513e6311ca908c17071a0dcc22540558b3a17bc960821713aa20144648c0480a704ec63040358e62065a014d2f5005100ce3da8032805311a495392250b460aec2f68615121a00a42a391bb2a8a4764225804f01f60c8c06f40298b46489430a85ef254e11340148019006a4b3c02989c5159a2f6c5e98bd5178a23245ee804d1759014e0b98051122e21bc32881e503aa030c6e78dd10abe139459a84fb00ea160c3b940518a3a172c272876a806b31245b48adf189601d42c192cf08da02a461680eb01ce00d2026c7910ce500a62d192250c2a4a9c006802918ae2ba45b78c5b00ea160c9678c4508da023c0548c3501ce0b0c01acee51e723eba014c00d244a17bc01489b9100a23245b84029801a48942f78035132e2324014403588064b3c00692250bde4a9c0268051006a2794464405193c62322026c403259e4a9c0168805001a317401ac58308da01d491286150b464a9c04780a906de00d42ad8557018613940948397109100d62a58ef525de00d2016c00d005901264028b70808f1f3c2144045966a003456e4043995600345fe403d967e003457040399c1e10d46eb4037891e1234646402f805e4fc46dd402f892a00ba01ac69b05dd00ce0c581d30caa05cc92a8cc8805f4ec464c401f803e4a3a016c80518b100a6006880515d5007e434886f122a022200cc13b0a05005e00b807300ee2f8200bcb4d00f22b4a009c00d06c900466fd88031bf1002e00589ea801f382c0068c6480170034544400983365642002c28b001a0fd2001c0090bee000c00786db0012001411b802f00261354005825d002209340aa40118a8612647a7400b800a002c0048003001e1d6436d8237003252b42c78017002100660178041000a000c009800f0db608dc13a801f007602bc3d74013800a002c3ac8003001e1b6c138858f003e09bc0048237295a0042005c02f00060a9c35d800f0e8e1b6c0048005046e1354a0f849d0681002600280090eb2169c00780190e860014004875900061b6c005800d0026064401488f5074200dc13a4013801e00643a18013000a00243ac80030db6002c00680c104ba23f401488f504ea092c01d4019803200140048d408033001400487590006003c016819100261b6c005800d005e0a94020805d134e0062017c00f000a06a2016c003000a003c06086db046e1fac35f81548027000c00786db046e004c3a1873b002e02da014c229024d00661ec828a80270014001800f00121d6436d823704e2007c2c7801180ce1d12004c003001e001400982a70c1e030434b80db001e004c3828011000a000c15380c106d200241d0874304520182008c0030db608dc00840138006504400f800f0db600e2008c28f086d003e00280350ea100261d39258800b0044001800923460e041c6838b011e00140ed8543280e3d3c8e48018800b004400182a9055609dc00491a3001e43848c891791e06465401985510009003e001801105561d3c1c68009001e163c17c400f800600240088381001e1b4c1e482ab011e0e2c1c682a904ee468c0cf80290a4e0f9c08f80a50d461b143dc86e91292232c0168e37002500b61fa800d168e103c0a681468053000c004801104d208dc03381c6803308a4037400f80220e0400480030032003c13a40198012000c0088381005d004e115806e802300640018009234600440ed85530db613642bb93e307ae1d2c0218f7304e23c0c2b083851f9a4f541c3805700d600b432580f104090046008804700220e1c014401180220e1401e4011803246540018009234643847478e9107220b8c00991910e9e1b140228f0300920194a0c843f0dbe1b7401681a1009a01b4008853305c202841fb919e805b08a48484019800600248d1803d070a00642a986db0aee1374138801f07b1006601e802d00a20024029863d003201fa029c07100120e14009800323460a4c9c984dc80a3002400191d712c100b6004803d070a0e1c0098003009200b416e91f30d1e48c4ac3402d807a002418b801305c6000c8d1802d28320142016c03d070a0e1c004801300921d3c171800323461a3c36f86dd04d601540268011005a0b848e482292046424c3878052809b027c04d85330099015601e8009062e004c17180032346014674f8ecd1e0a014402d888680a30024009800323460a4c5ad4049800600248d1941d282e09b416b8e3d1e0a38ec753806b299601ec1ac8efb02e208ac313829309b9011e2d3874e80871b6cab98c1c807b000c004802f001e09c2017c68f23ae0b6a014c00900065044007c019069900260018029065e0a8c01e800f070e0e14004800300520cbc899804323223a3c74882a30e9e00bc78180e9053e45e2017c065063a011c024809e801f000c014832f054600bc36d800e805f023c0148003065e0a8c90284c1001244cc0219191232a1d3c017838f029e16b409e8f031f9a145c1a88d85001a30ba017c00300520cbc15184c9001244cc021874f232a023c90284c123223dcc1c8802f0ffe3c0c28b80511f9a01a48f984cb0d12127412b93b300220d3c3f781030b26365a028c351021a167c58f404385461d243a69195231e) (ReplayFast.packedGroup 6 0x310400c8c53003e2fec11381d70086200c628401f88d200444ef89e1003201dc1fa401188d211b407a846300321134329805d0022328c0e9801f0452011406281eb10ca25b48f58931005a2f140158088805b05dc6e781d3296e4004a8c8dd0803f11a4231801114d6087c23184690022007c00c807528b9007e2348463002229ac10f805d003211a4113801108da03d423180d328ba1e0410187e3095e00bc16f807d212d004602e8469003200dc1148011003e00ae231846925c20eec51894f111920664a4b401f802200dc0ea8088802300443f6803708d2118c2f080830071004602e801908d200dc11481d50ca611b407a844d003e010c01584ed000a00b4008402b83aa03d4066802b010e00cc002402b8fca03d48dd9545277a00ec010804f005602d418c9420808711a423680f508c611343c082030fc612bc01780510f96425c439845d00f9007e0ea865301ea195c5788b77196a230c3e7857f0b0e007c02184ed019900de0ea805d08d211b407a846301a600dc29292e1043e01ac16c83b9003a27f45258a830e620424161848b01da3e6c7d882fd06b500de01b8075220a03343f281d500ba194c234846d01ea118c00c844d00de01fc03d80c303d621948f588cf0c2e36eca1084b10586122c99b842301c203b41c9808725be164203dc5a708da118c2348ccb0b8201ec8d687e3075e0ee479d842109620eaa03fc1d50ca61f3c247807b018607ac43288cf13560eb203dc5b30b4e195c66585c12a1615143f184e5124a1da448a94c880eb44143c08cd11c721d943f1406f80ba11a44fe8cb5100632cc036c627120100de2318469006e1fb42f0806d0073271410f4037806e01742318469007221948f58051040601bc0368bdc80df11a4401807f17b5014630b802f00e900e62d3865308d2113401c8bdd00de200c3c08bda806f169c02e846908da03d45bb803910ca21a4467891500a203343c5883f0fc632d43e58c8d006e26aa03ac8791775017603a807b00ba118c2348a6b00320054040405d88c601ec234807514d6006402e808080f701d40ea807b0112333c234846d01ea118c970821f075e0ee411b8239277a269452c8a4b1e760bbc06282c30d010226882846908da03d400c844d019a005400280c528d216142c38011010e46ec8e08d272a89021e70188031c0100563f2910508da189c3c08cd112021f8c38186fb002a4ef427b928880f701d410788f9220a11a423680f508c600643f285a701520c64525821f2982508203ac46908c601d4535821f00ea11a4231807b008a00645e2860d1bb2517460f820319e636b410d8d7a80f711a4231807514d6006403d8081843e517203dc46908c601d45368a6b00ef1e042d380d30fc619342e087d501b235340be857b1a8101d603a807b00ee0204041c46d08d2113404192e1107e1da404a40838ca603d45a4853b1186161c434857f1bf6245402884ed1c11020603b807b00ea01b62d3803910d22454028806d107e0332036c5a70fca11a423680f508c600645488e090f16090c3f185c12ada50840a2831880730754329844d03d600e4061878b00d901de03d8075089a01dc43288cf0f0211a423680f525c2080c3f18d8f1b761f2c242407b80ea194c234846d01ea200c3e7807b00fe2d1c040853a80ff1f3c40187ed00fd020643288cf2a0e363203fc469151a006414781d50ca611b407a865708c611342d380d3003e20343c587e30486170416f81450632363203dc0750fda194c234846d01ea113403d807710d225b493f8931242601fc60f846900322c74287884f040635b203fc57f0f02118c23487e51496080c3f184ad0b821f5406c8d4d2a76244a03bc1d50ca601da03dc7cf03aa194ca8388d510da01de0f49323007101d62348463138a01d410f8bdc80eb194c234846d01ea11344018bdb0f0201d4566853b12da24c40bb955117a501d63e7865300de21944679507175901be0ea81eb018624da036c5c10fc501ae3e9890907a501a63e792a503ae21cc46887b280cf27b40068a8a80cb30140068cb480c32b2c5e38061274a2592030cb8715960fac5e3405d94d629b4a60405b8412413a02cd49502c20b6202bc477006d01564018ad280a711d418f926a809311d41b583ff240100e606681d5072900d6823944f28a20a82019c0c50b0a51a2016c1790a7500a6014816300ee2daa014c1a500e6058a00cd2f900524b042ce82210c3e00640168b6f001a2f6a016c019005216742f792c1044200b400689c5119200a42d2927b0b3a187c016813b0b6600649608221254e085c3008463001a2f4c5bb8bdd00664a8c3f18097075e2f5427d8035020e2eea01ac4b1297d00ce32485c1024a54ea016c029258208842ce85ef003226e4464804916d10066014859d0c3e169493d801900a6167430f85ef2582085c110844d08da118c047802d001a19540b98cb30072069c44b402d8b3a187c2f885ef2582085c1108c51188a300c051887311a200b41878c68805b4b0410b859d0c3e300c0eb822118a21f3c3d98c34803300a42ce861f0be217bc96082170442169493d8463003204ec18784632582088410b844d005a00cc169402d8caa00342d28ca3196a075432d87cf003d00660148463258208842ce861f0be217bc10b85a524f600b400c85b3061e4b0410b822117f6)))) (q (q (ReplayFast.packedGroup 6 0x24c449988cf25e61bc447f803500dd01fe03887ad005a199c00880032a72104c00b8b5102ae001203dc58501ce0d9c2e84071805a199c00880032a72194c0068071272651ac703877b0c0601ec5478075006a1f9c2cf835f1c0217046c685850186039c2e8407b801a4e4c00886671bf205dc49792f316a200d47078e0104660eda038c02d0cce00440019539001a005c0169393168e083c31b406f802237ec7018d8f09f64a5c07383c31a0256fc31c824b070200dc194833107260b04061842b06861742022c23b046a0112016d2ab002e084459b808f00de01c49428011253e0e241c5802d100601ec6da402d802e084459b808f250a17dc9b3802d018a004426b80fd253e0e2c0378071032a36cc67b825b00fe3774ab584f3282e3c7203fc6530b0e1f6c4b2406f8cce005c1088b3700dd01f62228b3a80c34f94593402d8cce004459b8003011e00b4229806080f70fec67c40778f3a3aa2038c599002d01be00a808e80ab165400ac469002900fe3cb84932a09005e00b803f16a2199c00680110ca64e4c02a860d28d61da43c5813b02e617243e489170afe21bc8eb87e728ba17040ea92fe80d3036c09c403f80b600fa02acbdb10062f7201fc01123ae003400b80f50022199c02880030057114ca2e4017802e0e2c015824b15e6126c017402b8022005c1c5803f0cce17dc60f84d5093603f4015805500d2023c0628363002a01dc3838dde80d30044333802d000501560088c1f0bee015403488030bee34f49ce836300ee1c1c6ee40698cce0054047405580220154030c803167501563338803002a2c62015c667005601c45d3402b899e199c40180151749005e0308385002e4aac2fb939328d6007c3b4878b00be01ac015865302e6172c03789170bae4b246788993166500ae1c2806b272617dc5c98ad5176e2fcc5e1836704b60fec87a401780c2005c24d8af2802f0184a35878b00be16cc3b48385003e4e4c01586530cae005c0b985cb10061f2448889170afe175c437806903aa1f3c0f3892101861fda00bc061070a007c57980fd272600ac3f6866500aa4e4c333946b0f161dec3f68011100616344e689cf1722096c1b3801700eb1f9c1ed87d72a95005e0508629002e38d4a658ed280d7507ca218750805700ac030d2cf011e199c008806b071e0184401807506be4aac00a8a7f167a33e40628077080a377c1c484d1264a01ec3f5805f030e4eda03dc38f0fce00d42cf94890b82083401d812e80eb023c9558071802a2f42035c0610c160044333806b00e2023c01f85f70f1a135423780fd002a36d459e8cf9031a0ff43c9825b2732210a038c08f00224aac2fb878d17a22e4c56a8bc308a62082035c80300c3023c035806109420044333936700e1018604780610c1a01ac24e80fd0022199c03a800308a64d9c03d40758022199c2fb9367002a2cea030c08f0022194c33385f70006114c5e78e3900c101ae035808f0022199c02892ab00e3000c2298df080d74e8c038806b00ea023c30680110cce4d9c00184531b0201ee67b821b1b6501ae9d1807107d201d404780110cce000c229805119ee360403580351bc501de0bb93a523c101d61c78075011e0044333801480eb4d9c59d40718022199c001808f08a64d9c5e7406f9a2236ac6e68b6107f2096c0c6836700e634dc4078ed30afe161470d8e2723823c34a5d406b8e661442034c0691675015602a8ad480d336cc4278cf680cf050c0424035806a1f9a02ec01127f1016e0088afa80a70044295405180221752027c2a9028101260088a2e808f0064612404580220f02021c011077d00e600894a4806f004416a40358fca1452019c01104a500be008897b081100b659e8453163500ae10a8382803f00443c6401588a6000a008c0190022118c234800b043e00640088463005611a4627846d005a007c00a8364803f131c6218c4f18ce11dc6138b6d045601a400f8c00805b11a400c80110056313c0168b6d00ea0d92016c0190022118c0158c4308da309c2348c4f0016019c2268365183e01dc6098049180100ae234846d001a03d4008801900564414702865508c637540168b450a76219446781d50016113426382c3005e1234023402d81a611b423182d908d2003400880190056441470286550b66118c6ea846d01ea002c22684c705860c641078cb10cba122c016802f843e3832016c1d50f9e011c46a886d07c2248a015c019002211a4231800b043e00640088469098e00345ec84631baa11b407a800b00ce38343e7848d2a0e28b44688cb11312007c11580771c161e443f891030e621ec46ff401f8586016c18c8093095900460158011001a20244f7846908c6087c00f402b8bc2007e236808f0022201c006846308d20064226836513e627d46238781183e305c00f8159187e13e41f9805311ca23a4602927f24be00ac5b891051c7253046318c5926822baa015c60d031a210c0dc8aeb00e201e462c8cdb0e0616b40da401f8022003400c820306c90046008846913be118c10f84690022007c0158c5310060054628402b802211a401589df08c6087a015c469002200641fa84690032007c115801108da118c60f8adf01ea30341b680eb072200d200fc4690022118c00f89df043d007e008801f08d2006403a83f4803f11a400889df08c6087c008846908c6) (q (ReplayFast.packedGroup 6 0x5124a1d83b3077a11a40018f271ea63d847b28f191d3e4a642688221043206b495584411ed6107c5e88acb16ea4a9c24b81b2810b11a404280470005026e26895d6810b011c00f808f05e6026404b92a10d7e50ec3c083b3077a11a40428eb91d5e3b7c26881e325563b8c220841500f9021600f808f05e6026404b92a10f161e041d983bd08d2026c04f84d125561104035802508a603141c78b3880d70f2c1c7807300d650b4042409fabe63f5204dc01f011e0bcc04c92a10d7e50ec3c083bd013607147ea904b03c62dbc5b68b6307f600cc5b3409b8132025c00f92a10f160ecc234808f09a211041c7809b004a114c0f6409b88d2007c95087810766134422092ab011e0c2c891807c813311a48eb801f28a1025e00f936528a2007c95086bf289211a412e4053803e023c02985f30795025601285f2812737b42298c6480a7089402983ca810f024c043916481270b9c180913c805b16ec029802d00f902465b680151799021e17a911e80ff1f9403f40838fca56ea03dc7e5286101d63f2954a80df1f943b3406180c243ac176913c80c30c1c17a90c080af015ca898cb480b3004412e405580aa322c6c184831af5015602a847f2835015665484811945014e8828024807f375c0068c44807700ec85583511f3100ee1ab834b1f3500ce01f84690066066400f808f0fd600ec35f83bd00a60154a1d92cf0766514427484d104b9015600f83bd269a0e2c24c82ff07663d3c3a8943d054e531448c40538fd61afc11a9489003e521ca2483b30fce0e2c3228641066a024c13494c48077199c2348003006616642fb92bd003e023c029948700764ef4a6693650fce00d4a2787d70a164414012809501ca3e8418382f51f35014e967801f011e11a429f8850807f00cc00f808f0cce1a34008800309b60e2c01f944f28a2014c18383051e61014e78d830b205900fe3f584df0e1100ce9b38033259e4af400f808f007e12740d08059093a0fa40d080490bee004400f80350fce1f9432683350fd608343d481cd07da0ecc428403f8cce17dc008801f011e0254112932500a600d429f80e5020a242a019d325004900be400944f093d007e2fb801e805b01bc61f84871809007e9b3804700662cb41c28b3715e651ac955878b005e07bc043801f042203f40458249005a38bc6e4821b00c20152016d46b0f1600bc02f838508d601ec57980fd003e00cc04392ab005a31a461e803f012101ae574802516b900ce0238385165a01841c2802f003e51ac3c5805f25561da459b8033056e005c041881319d900ce1c2802f003e01ac235807b166e2bcc0fe821128d61dec3c58049070a503c23587e50fce1ebc03a86450c520284368829c805f0e14235807b255652245798b37165a089425a8199033a51ac3bd878b00920e14596846b0fca01d43f38033005e1ebc51983b30f524a241f7826b2b75024e32487e518f6024c3d484270ea1025660284471801024e32286410da20cd2023d577008d024601a8c5a81172fbc5be802d16dd02265f8802d16e1021e574801716b90216575802516bd020e108802d171d01de3118076810305cc41d81e680ff191419a86d9073d01f66238459188901ee11a8239065101be247848917f101566868017182901160088002804b4d94037808f28d61dec1c2805510060044022802500be4aac3f2802f046a00d403a8af308de4f7c6cf8de503563842037c055008a074c01286530cce031400a88030022199c955931914fe07c401a81e080ab4aac02281d326ce009402f801700aa023c0089489070a503c02487e50fce00bc3228649046a31ec01a8af30a520d74237857f2689015602281d326ce00943298667018a00546c08a7d1be229ec0f888230b0a37740378de2808b4d94955807b008a200c00b8667096a0154654407b808a200c00880250216005c33392bd046228445098ca9192a00540478385166e2bcca448225033a024463983671426284403a8035196e4ea465d4045a55601ec333801726ce329c00a804480f70044333801726ce329c00a808f29120e145078a0b004a042c02f86030ca62cdc26a8225033a0244638946b0ef60e146498a0f141600443f3802f00ea00d49148cb92512030c03d4061849600ba022c08f096a2bca012d2cf255600949b385f700f900960088afb008a4d9c0ea805f0cce00540478af308de0044a35877b070a17dc0308025100626d44db807f16aa03b40fa91eb125e4f742c08075169d01fe4da806d802200d2012c5f700222d844d889b300da47ac49793dd0afe1d543ac80250fcd01b64d880110a4200d45a9404580224d9c00b85f715ee200c57d8af8802f4b3c3338017008a00b40068a6b0101005e9758045005a01b40068dd925ce005a036d2cf0fda011401680170cce00345358a6d00da5172037c0110b1646ec2a3874109de0e740a9403f8b0a039c39993dd125e4bcc4c2856d0c7200fa022c06f005a00343338071008a2a344018b51152101160378781008901be00b910500dd01c60089539000501be01686670022000ca9c807100fe01bc57d80170c4a51ac3bd804902161eb4008802d15261f9c2cf80750c921f5c19a855b0702552c28080dd01aa1d3c2b5854080df004457d802d0cce0044001953900e201fc401860b0f5a0754329800d101a37ec2c38177125e) (ReplayFast.packedGroup 6 0x20244038001001a278c62c88a70141000e0008df7001a3152000c00323f2007c003808f0012014c00c801f000202cc04440018032010402380010042002c1d980788043011c3ec800080330e2c001801f00320162008c01100d10076008845a801700442244003a6ca0006001800100a5000e008801f005e004400f808b0015000600887eb003e1f9c3c585f707161c1c01792292512010400080110012014c1278251003e08d42fb932507ca4d3401a87070fd6006c1e28a3300061bdc17a82e7010e1d448a78fb722c61b6c3dc86a7062a43f2000c01100160024029824f04a208d40008afb0fce17dc992936707ca00d405287070036190437b875106fe1b6404a83f700c6027200dc01102a9002e004838b00a5002600880050e1200441978011000a15c400381450fb20084004804b00160172004c011000a15c40a280210012134405387eb000e1f64326936715f6002c02e80b52532081c016400b802200142b88145012200243f580070fae01ec268936715f600cc02380110f52029c04f87d90006024c3dc80610daa0fc40d084c28013001400885d515f600aa003c0110fcd001602380110fce1f543eb87eb15f6001441c8009065e01cc02f8007003e002c01a801b01f2010c1d4878900dd006e00880030452015c84b8fdf204a006c827400b8022007c00e823b001601542ea80a8800b011c0048005002200e401a400580221f9c3eb86410c8a1fac57d8839065e01cc02f8007018615c400f802306fe1d1425884ad0d121a540d0862d0e9601fc9c285cd1a6a01dc31283f50026214c00284dd0136517401481d50101008e0088afb1072007c2588023098e005c20040238022007c57d8839095a12c419780270012001c2b8802300620d441a580030c5a167c01b803b004a3df4a018fa6804b004400180670c42013c0e28024809f3b74a018eac807700ec3109018806f0f7c021403180222bec2aa80730c5a167c3a6803121ce43b487780970e22253c4a99227240e14bc7688137009e3e8c4ae90b08063004400f862d000600c401b919a8063224c4a991fd1272405c80882c7048a3acc13f804f1fe9008e0088009000600c47ff90c5227e24e44438959004500c60088003065e155457d800900e615c4316859f0e9a00c486090bd21861a8c387872d12a6481c2978ecb026e013c01d4031803e18b4018913d006f1fcc1fa801309ba005ca77809a80631abc387872d2806254c7fe8ff923fa0914163827f1d5e013c7f7402780221f9c3ea87d70fd62bec41c8009065e001c00f9385004e1d3c258803107ea004c00b8099001601d2013c01127761fac2b8832f003e18b43a784ad05220f2401390e9217e42bc1a583ad0063301c3818d34804f0044001801f004e44e48cc911706961fcc1d640278d5e009c4a789532486489c8fe89391ff63fcc80982cd057e1b2c1324027912600c4396401b89e224e2004c04700f200443f98afb0012007c3c583b507ea004c42983ad1072005c544809b1c1a375432a8605006a1e4401b8dff01462442004c011065e002400d8083003e001c023822900e6009c03c80b5011a1092013c0110ae20cbc0038047002246ec01393850fcd009e00887f30c5a2bec00f822906be167c41c87eb09620ed4120807d001a02c200dc011047600741978007008e017c109883900a90026023801115f600440b281670c86006c197805f000e007c02a8027020602b400440278022009c01a40ad82f608aa02ac011003e08a407f84b1048201548279025212e3e3c38880ad05a102d63c58184815f2a3400689ee80af0044057805680f300443f5403d807e114c2278c5080631c3c89d402996d2005c5ec4025805200c4012803d001a01e40b140b19946375c6798b351b9e261c6e840af8976000a04cc0af013100ae023800307ea004c8eb802a815f56a42c38df2802b00545a440ab801a00545754025815600940238ad0804b005456a883f004a2b12055cacd001a2b1200ac0150fda011c0288004802b4d9c95080ab008e1e2c0128015003d02ae57480472859005600a9365167102a600b83f480c718a4031406f846201ba053c0a909e9006600c80a680c301842a640a981520bd417690e4815342ec1839136814f023c3f340a58d1e0552034c5a700d1028e4c29102812b02543a24029821600c40068028814337e40068c56806300c409a409f8302027c85b83072251027e17682f521ad026e62880171c1502665a2801715bd015e02b8054812f1ab48d740958dee4602047c2e30b7100be171802e80e30b8c03840838106023a00fc01f011d01a6034808e81230b8c9de408b85c614fa044c2e326e100861718020810b0c84047407381ba023a035c317011d017e06a808e80a7007c95086bf289250ec1de8097010a014c02f84d11e4a3a640d68f1680bf014c023809f010a026404b801f25421e2c02f86bf289250ec3c083b3077a11a404792ab08820e3c044806b00e60252044ce9d1d363a5c20c817300f901ce00f808f00d601cc01284531671014e023809f010a026404b801f25421afca24943b0f020ecc1de846901364aac26b8441071e022410884e900a600b42648f671d420a1c7a54089803e023c40f81ef0112022c40180908137026404b801f25421afca2484690136023a04fc0850132025c00f92a10d7e))) (q (ReplayFast.packedGroup 3 0x16c0558001002900b600088528057000403840298002131a013c00100c9009600083f480470004a2e402180022a2200fc0011bfd00660008a90801f00046c7400d80023832002c811000a01ac2e0400b8002004c1fa949128ba01c40dd40078c92001a004c05b0012011c0094009800200245a38047008a4b3c01e80108013000400480af00d900260008d8d008e026c65980e3021608a4004800b020a16147c8859f000236340058c51008e026c65980090b0a07dc70780030c1206ac3cd803f0a4636e2005c00118b6003470040098002003a001c003008e0022001c0470002000c02880a11006016c6fd40098006) (q (ReplayFast.packedGroup 2 0x156c00b85288003016c00180110001000e03c801300461dec0048019000e002c0068029001e01b400f804d0006554c2cf807507b6005e0428004801f004c004804900321a3c00d400b804a0024005802d0c0a19540098803002e19a4013892f23d64cbc00740198032200c0104015804a004c01580228003) (ReplayFast.packedGroup 1 0x4700a24b3c02d801500b6004c02d80010afe01e4001801d0d7e00143ac40038afe002400c80070036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37089 : (runProg 6 (evenMask 217) (s37089,get4 s37089 0) p37089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h87 h90 h92 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u102 Z2774 102) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,(R Z7228 u92 92),(R u1 Z3 1)⟩,⟨Z764,Z4228,Z764,Z764⟩,⟨Z1431,(R Z5068 u78 78),Z1431,Z1431⟩,⟨Z2242,Z5771,Z2242,Z2242⟩⟩,⟨⟨Z165,Z3491,(R (R Z7356 u16 16) u92 92),Z165⟩,⟨Z994,Z4552,Z994,Z994⟩,⟨Z1581,Z5216,Z1581,Z1581⟩,⟨(R u49 Z2496 49),Z6438,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z348,Z3656,(R Z7522 u92 92),Z348⟩,⟨Z1110,Z4790,Z1110,Z1110⟩,⟨(R u107 Z1818 107),Z5381,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2669,Z6851,Z2669,Z2669⟩⟩,⟨⟨(R u90 Z501 90),Z3868,(R (R Z7759 u92 92) u118 118),(R u90 Z501 90)⟩,⟨(R u120 Z1240 120),Z4937,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2054,(R Z5539 u87 87),Z2054,Z2054⟩,⟨(R u126 (R u90 Z2985 90) 126),Z7047,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,(R (R Z7297 u16 16) u92 92),(R u65 Z28 65)⟩,⟨Z823,Z4302,Z823,Z823⟩,⟨Z1479,(R Z5093 u78 78),Z1479,Z1479⟩,⟨(R u107 Z2275 107),Z5842,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z192,Z3525,(R Z7383 u16 16),Z192⟩,⟨Z1014,Z4656,Z1014,Z1014⟩,⟨Z1608,Z5257,Z1608,Z1608⟩,⟨Z2522,Z6723,Z2522,Z2522⟩⟩,⟨⟨(R Z374 u16 16),Z3724,(R Z7574 u118 118),(R Z374 u16 16)⟩,⟨Z1133,(R Z4820 u87 87),Z1133,Z1133⟩,⟨Z1863,(R Z5428 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2726 113),(R Z6920 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4002,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1283 90),Z4960,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u102 Z2088 102),(R Z5572 u87 87),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R u107 Z3037 107),(R Z7078 u118 118),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,(R Z7314 u16 16),(R u1 Z45 1)⟩,⟨(R Z904 u26 26),Z4358,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1513,(R Z5138 u78 78),Z1513,Z1513⟩,⟨(R u109 Z2320 109),Z6006,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z244,Z3575,Z7418,Z244⟩,⟨Z1042,Z4726,Z1042,Z1042⟩,⟨(R u64 Z1634 64),Z5302,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2558 113),(R Z6770 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z391,Z3773,Z7634,Z391⟩,⟨Z1156,Z4861,Z1156,Z1156⟩,⟨Z1888,Z5464,Z1888,Z1888⟩,⟨(R u120 Z2819 120),Z6938,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z602,Z4074,Z602,Z602⟩,⟨(R (R u90 Z1355 90) u92 92),Z4999,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨Z2174,Z5688,Z2174,Z2174⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7131 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,(R Z7334 u16 16),(R u65 Z115 65)⟩,⟨Z959,Z4494,Z959,Z959⟩,⟨(R u90 Z1550 90),(R Z5180 u78 78),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6316,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z300,Z3614,(R Z7457 u118 118),Z300⟩,⟨(R Z1094 u87 87),(R Z4759 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5333 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2626,Z6809,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z423 1),Z3830,Z7665,(R u1 Z423 1)⟩,⟨Z1203,Z4902,Z1203,Z1203⟩,⟨Z1996,Z5496,Z1996,Z1996⟩,⟨(R u113 Z2924 113),Z6983,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4152 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1398,Z5026,Z1398,Z1398⟩,⟨(R u43 Z2216 43),Z5732,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z3191 126),(R Z7181 u16 16),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3283 64),(R Z7251 u92 92),(R u1 Z9 1)⟩,⟨Z774,Z4241,Z774,Z774⟩,⟨(R Z1435 u26 26),(R (R Z5074 u78 78) u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2247 43),Z5778,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z173,Z3498,(R Z7362 u16 16),Z173⟩,⟨Z998,Z4570,Z998,Z998⟩,⟨Z1585,(R Z5223 u87 87),Z1585,Z1585⟩,⟨(R u113 Z2506 113),(R Z6480 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3683,Z7531,(R Z352 u87 87)⟩,⟨Z1114,(R Z4799 u87 87),Z1114,Z1114⟩,⟨Z1837,Z5405,Z1837,Z1837⟩,⟨Z2674,Z6863,Z2674,Z2674⟩⟩,⟨⟨(R u43 Z516 43),Z3882,(R Z7778 u118 118),(R u43 Z516 43)⟩,⟨Z1244,Z4942,Z1244,Z1244⟩,⟨(R (R Z2073 u38 38) u56 56),(R Z5545 u87 87),(R (R Z2073 u38 38) u56 56),(R (R Z2073 u38 38) u56 56)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7056 u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R Z7301 u16 16),(R u65 Z32 65)⟩,⟨(R Z827 u78 78),Z4322,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1490,(R Z5099 u78 78),Z1490,Z1490⟩,⟨Z2294,Z5854,Z2294,Z2294⟩⟩,⟨⟨(R u1 Z199 1),Z3545,(R (R Z7393 u16 16) u118 118),(R u1 Z199 1)⟩,⟨Z1021,Z4674,Z1021,Z1021⟩,⟨Z1617,Z5267,Z1617,Z1617⟩,⟨(R u49 Z2526 49),Z6742,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3739,(R (R Z7593 u92 92) u118 118),(R Z379 u16 16)⟩,⟨(R Z1143 u118 118),Z4838,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1875,Z5445,Z1875,Z1875⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z6924 u16 16),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z568,Z4026,Z568,Z568⟩,⟨Z1306,(R Z4967 u87 87),Z1306,Z1306⟩,⟨(R u120 Z2092 120),(R Z5580 u87 87),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 Z3045 107),Z7092,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3394,(R Z7321 u16 16),(R u65 Z65 65)⟩,⟨(R Z908 u26 26),(R Z4376 u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1517,(R Z5148 u78 78),Z1517,Z1517⟩,⟨(R u109 Z2325 109),Z6118,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z269 u38 38),Z3582,Z7426,(R Z269 u38 38)⟩,⟨Z1058,Z4736,Z1058,Z1058⟩,⟨(R u64 Z1643 64),(R Z5313 u87 87),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2587 49),(R Z6777 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z395,Z3797,(R Z7644 u92 92),Z395⟩,⟨Z1160,Z4867,Z1160,Z1160⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5470,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u120 Z2873 120),Z6950,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z614 u92 92),Z4102,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1360,Z5005,Z1360,Z1360⟩,⟨Z2178,Z5699,Z2178,Z2178⟩,⟨(R (R Z3104 u92 92) u128 128),Z7139,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,(R Z7338 u16 16),(R u65 Z126 65)⟩,⟨Z971,Z4510,Z971,Z971⟩,⟨(R u126 (R u90 Z1558 90) 126),(R Z5191 u78 78),(R u126 (R u90 Z1558 90) 126),(R u126 (R u90 Z1558 90) 126)⟩,⟨(R Z2457 u16 16),Z6368,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z314,Z3618,Z7476,Z314⟩,⟨Z1098,(R Z4765 u78 78),Z1098,Z1098⟩,⟨Z1755,(R Z5339 u87 87),Z1755,Z1755⟩,⟨(R Z2650 u56 56),Z6820,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z455,Z3847,Z7700,Z455⟩,⟨Z1209,(R Z4911 u78 78),Z1209,Z1209⟩,⟨Z2017,Z5507,Z2017,Z2017⟩,⟨Z2946,(R (R Z6997 u92 92) u118 118),Z2946,Z2946⟩⟩,⟨⟨(R Z694 u16 16),(R Z4166 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1407 u92 92),Z5042,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2226 107),Z5740,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R (R Z3209 u110 110) u118 118) 126),(R Z7186 u16 16),(R u126 (R (R Z3209 u110 110) u118 118) 126),(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,Z7275,(R u65 Z20 65)⟩,⟨Z809,Z4250,Z809,Z809⟩,⟨(R Z1439 u26 26),(R Z5081 u78 78),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2251 43),Z5801,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z181,Z3506,(R (R Z7366 u16 16) u118 118),Z181⟩,⟨Z1002,Z4586,Z1002,Z1002⟩,⟨Z1589,(R Z5230 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2512 113),(R Z6588 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z357,Z3707,(R Z7535 u118 118),Z357⟩,⟨Z1121,Z4804,Z1121,Z1121⟩,⟨Z1849,Z5416,Z1849,Z1849⟩,⟨(R u49 Z2688 49),Z6872,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3886,(R Z7787 u118 118),(R u43 Z531 43)⟩,⟨(R Z1248 u87 87),Z4949,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u102 Z2079 102),(R Z5553 u87 87),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u43 Z3005 43),(R Z7062 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R Z7305 u16 16),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4330,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1497,(R (R Z5108 u78 78) u87 87),Z1497,Z1497⟩,⟨(R u45 Z2300 45),Z5903,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3553,Z7408,(R u65 Z221 65)⟩,⟨Z1028,Z4690,Z1028,Z1028⟩,⟨(R Z1622 u87 87),Z5272,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2530 49),Z6758,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z383,Z3759,Z7600,Z383⟩,⟨(R Z1147 u118 118),Z4846,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1879,Z5451,Z1879,Z1879⟩,⟨Z2787,(R (R Z6928 u16 16) u118 118),Z2787,Z2787⟩⟩,⟨⟨(R Z586 u16 16),Z4038,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1341 90),(R Z4973 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2102,Z5658,Z2102,Z2102⟩,⟨Z3061,(R Z7103 u118 118),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3415,(R Z7325 u16 16),(R u65 Z69 65)⟩,⟨(R u90 Z924 90),(R Z4404 u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1522,(R Z5154 u78 78),Z1522,Z1522⟩,⟨(R u45 Z2330 45),(R Z6236 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z276,Z3591,(R Z7444 u92 92),Z276⟩,⟨Z1067,Z4746,Z1067,Z1067⟩,⟨Z1659,Z5318,Z1659,Z1659⟩,⟨(R u113 Z2603 113),Z6790,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z399,Z3811,Z7652,Z399⟩,⟨Z1164,Z4883,Z1164,Z1164⟩,⟨(R u102 Z1973 102),Z5476,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),(R Z6961 u92 92),(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩,⟨⟨Z618,Z4118,Z618,Z618⟩,⟨Z1365,Z5011,Z1365,Z1365⟩,⟨(R Z2202 u110 110),Z5710,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u45 Z3124 45),(R Z7173 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨Z141,Z3460,(R Z7344 u16 16),Z141⟩,⟨(R Z985 u87 87),Z4528,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1573,Z5205,Z1573,Z1573⟩,⟨(R (R Z2484 u110 110) u128 128),Z6414,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z322,Z3633,Z7492,Z322⟩,⟨Z1102,Z4774,Z1102,Z1102⟩,⟨(R u102 Z1770 102),Z5362,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R Z2654 u56 56),Z6833,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z470,Z3858,(R Z7733 u92 92),Z470⟩,⟨Z1218,(R Z4920 u78 78),Z1218,Z1218⟩,⟨Z2022,(R Z5525 u87 87),Z2022,Z2022⟩,⟨(R Z2970 u26 26),Z7004,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4180 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1411 u92 92),Z5050,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2230 107),Z5751,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3237,Z7206,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,(R Z7293 u16 16),(R u65 Z24 65)⟩,⟨Z813,Z4266,Z813,Z813⟩,⟨Z1471,(R (R Z5088 u78 78) u87 87),Z1471,Z1471⟩,⟨(R u107 Z2271 107),Z5810,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z187,Z3519,(R Z7377 u16 16),Z187⟩,⟨Z1006,Z4604,Z1006,Z1006⟩,⟨Z1599,Z5248,Z1599,Z1599⟩,⟨(R u113 Z2516 113),(R Z6715 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z365,Z3716,(R Z7557 u118 118),Z365⟩,⟨Z1126,Z4810,Z1126,Z1126⟩,⟨Z1856,(R Z5422 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2718 113),Z6908,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z3980 u78 78),(R Z7837 u118 118),(R u107 Z548 107)⟩,⟨(R Z1276 u26 26),Z4955,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2084,(R Z5566 u87 87),Z2084,Z2084⟩,⟨(R u107 Z3028 107),Z7068,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3376,(R (R Z7310 u16 16) u92 92),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4346,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1503,(R Z5127 u78 78),Z1503,Z1503⟩,⟨(R u45 Z2309 45),(R Z5991 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3560,Z7414,(R u65 Z232 65)⟩,⟨(R Z1037 u92 92),Z4705,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1626,Z5295,Z1626,Z1626⟩,⟨(R u113 Z2551 113),(R Z6766 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z387,Z3763,(R Z7619 u118 118),Z387⟩,⟨Z1152,Z4854,Z1152,Z1152⟩,⟨Z1884,Z5458,Z1884,Z1884⟩,⟨(R Z2810 u56 56),Z6934,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4050 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1351 90),Z4991,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5669,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z3070 64),Z7119,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R Z7329 u16 16),(R u1 Z89 1)⟩,⟨Z936,Z4474,Z936,Z936⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5164 u78 78),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6278 u16 16) u118 118),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u102 Z286 102),Z3599,Z7453,(R u102 Z286 102)⟩,⟨(R Z1089 u87 87),(R Z4753 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5324,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2613 113),Z6800,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z404,Z3817,(R Z7656 u118 118),Z404⟩,⟨Z1168,Z4891,Z1168,Z1168⟩,⟨(R (R u102 Z1991 102) u110 110),Z5489,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R (R u120 (R Z2892 u118 118) 120) u128 128),(R Z6972 u92 92),(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4132 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1383,Z5016,Z1383,Z1383⟩,⟨(R Z2206 u110 110),Z5716,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7177 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨Z161,Z3465,(R Z7348 u16 16),Z161⟩,⟨Z990,Z4536,Z990,Z990⟩,⟨Z1577,Z5211,Z1577,Z1577⟩,⟨(R u49 Z2491 49),Z6426,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z335,Z3641,Z7504,Z335⟩,⟨Z1106,Z4783,Z1106,Z1106⟩,⟨Z1784,Z5372,Z1784,Z1784⟩,⟨Z2663,(R Z6846 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R Z483 u26 26),Z3862,(R (R Z7737 u92 92) u118 118),(R Z483 u26 26)⟩,⟨(R Z1225 u56 56),Z4931,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2046,(R Z5531 u87 87),Z2046,Z2046⟩,⟨(R u126 Z2978 126),(R Z7027 u118 118),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z750,Z4196,Z750,Z750⟩,⟨Z1421,(R Z5061 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2238 107),Z5758,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3258 u128 128),Z7220,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3270 64),Z7229,(R u1 Z4 1)⟩,⟨Z767,Z4230,Z767,Z767⟩,⟨Z1432,(R Z5070 u78 78),Z1432,Z1432⟩,⟨(R u43 Z2243 43),Z5773,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z166,Z3493,(R (R Z7357 u16 16) u92 92),Z166⟩,⟨Z995,Z4562,Z995,Z995⟩,⟨Z1582,Z5217,Z1582,Z1582⟩,⟨(R u49 Z2499 49),Z6442,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3660,(R Z7523 u92 92),(R Z349 u87 87)⟩,⟨Z1111,Z4794,Z1111,Z1111⟩,⟨(R u107 Z1827 107),Z5383,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2671 120),(R Z6852 u118 118),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u90 Z505 90),Z3875,Z7771,(R u90 Z505 90)⟩,⟨Z1241,(R Z4938 u87 87),Z1241,Z1241⟩,⟨Z2056,(R Z5541 u87 87),Z2056,Z2056⟩,⟨Z2986,(R Z7053 u16 16),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,(R Z7298 u16 16),(R u65 Z29 65)⟩,⟨(R Z824 u78 78),Z4303,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1487,(R Z5095 u78 78),Z1487,Z1487⟩,⟨(R u107 Z2276 107),Z5844,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z193,Z3531,(R Z7386 u16 16),Z193⟩,⟨Z1016,Z4664,Z1016,Z1016⟩,⟨Z1610,Z5258,Z1610,Z1610⟩,⟨(R u49 Z2523 49),Z6725,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3733,(R Z7584 u118 118),(R Z375 u16 16)⟩,⟨Z1135,(R Z4821 u87 87),Z1135,Z1135⟩,⟨Z1866,(R Z5430 u87 87),Z1866,Z1866⟩,⟨(R Z2731 u118 118),(R Z6921 u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u107 Z558 107),Z4008,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1284 90),Z4961,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u120 (R u102 Z2089 102) 120),(R Z5574 u87 87),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,⟨(R u107 Z3041 107),Z7079,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3390,(R Z7315 u16 16),(R u65 Z62 65)⟩,⟨(R Z905 u26 26),Z4360,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1514,(R Z5143 u78 78),Z1514,Z1514⟩,⟨(R u109 Z2322 109),Z6007,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3577,(R Z7419 u118 118),Z247⟩,⟨Z1044,Z4728,Z1044,Z1044⟩,⟨Z1636,Z5304,Z1636,Z1636⟩,⟨Z2575,(R Z6772 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z392,Z3793,Z7635,Z392⟩,⟨Z1157,Z4862,Z1157,Z1157⟩,⟨Z1889,Z5466,Z1889,Z1889⟩,⟨(R u120 Z2821 120),Z6941,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z609,Z4080,Z609,Z609⟩,⟨(R (R u90 Z1356 90) u92 92),Z5001,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨Z2175,Z5693,Z2175,Z2175⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7134 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,(R Z7335 u16 16),(R u65 Z116 65)⟩,⟨Z960,Z4496,Z960,Z960⟩,⟨(R u126 (R u90 Z1552 90) 126),(R Z5182 u78 78),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6336 u118 118),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z308,Z3615,Z7458,Z308⟩,⟨Z1095,(R Z4761 u78 78),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5334 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,Z6810,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3842,(R Z7669 u118 118),(R u65 Z434 65)⟩,⟨Z1204,(R Z4905 u78 78),Z1204,Z1204⟩,⟨Z2003,Z5498,Z2003,Z2003⟩,⟨(R u113 Z2928 113),(R Z6988 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z688,(R Z4154 u78 78),Z688,Z688⟩,⟨Z1400,Z5036,Z1400,Z1400⟩,⟨(R u43 Z2223 43),Z5735,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(R Z7182 u16 16),(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R (R Z3286 u56 56) u62 62) 64),Z7258,(R u1 Z12 1)⟩,⟨Z775,Z4242,Z775,Z775⟩,⟨(R Z1436 u26 26),(R Z5076 u78 78),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u43 Z2248 43),Z5780,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z175,Z3500,(R Z7363 u16 16),Z175⟩,⟨Z999,Z4572,Z999,Z999⟩,⟨Z1586,(R Z5224 u87 87),Z1586,Z1586⟩,⟨(R u113 Z2507 113),(R Z6534 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z353,Z3684,Z7532,Z353⟩,⟨Z1115,Z4801,Z1115,Z1115⟩,⟨Z1840,Z5407,Z1840,Z1840⟩,⟨Z2678,Z6869,Z2678,Z2678⟩⟩,⟨⟨(R u43 Z519 43),Z3883,Z7779,(R u43 Z519 43)⟩,⟨(R u120 Z1245 120),Z4943,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u102 Z2076 102),(R Z5546 u87 87),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R Z7058 u16 16) u92 92),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R Z7302 u16 16),(R u65 Z34 65)⟩,⟨(R Z829 u78 78),Z4324,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1492,(R Z5101 u78 78),Z1492,Z1492⟩,⟨(R u45 Z2297 45),Z5856,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3546,Z7398,(R u1 Z200 1)⟩,⟨Z1022,Z4676,Z1022,Z1022⟩,⟨(R Z1619 u87 87),Z5268,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2527 49),(R Z6748 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z380,Z3741,Z7597,Z380⟩,⟨(R Z1144 u118 118),Z4839,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1876,Z5447,Z1876,Z1876⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R Z6925 u16 16),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z573,Z4028,Z573,Z573⟩,⟨(R u90 Z1338 90),(R Z4968 u87 87),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2093,(R Z5585 u87 87),Z2093,Z2093⟩,⟨Z3047,Z7098,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R (R Z7322 u16 16) u92 92),(R u65 Z66 65)⟩,⟨(R u90 Z920 90),(R Z4382 u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1518,(R Z5150 u78 78),Z1518,Z1518⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z270 u38 38),Z3585,(R Z7430 u118 118),(R Z270 u38 38)⟩,⟨Z1063,Z4740,Z1063,Z1063⟩,⟨(R Z1646 u16 16),Z5315,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2588 49),Z6780,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z396,Z3799,(R Z7646 u92 92),Z396⟩,⟨Z1161,Z4870,Z1161,Z1161⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5472,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u120 Z2876 120),Z6951,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z615 u92 92),Z4104,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1361,Z5006,Z1361,Z1361⟩,⟨Z2179,Z5701,Z2179,Z2179⟩,⟨Z3105,Z7140,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3455,(R (R Z7339 u16 16) u118 118),(R u65 Z128 65)⟩,⟨Z982,Z4514,Z982,Z982⟩,⟨(R u126 Z1560 126),Z5193,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨Z2479,Z6402,Z2479,Z2479⟩⟩,⟨⟨Z317,Z3619,(R Z7479 u118 118),Z317⟩,⟨Z1099,(R Z4767 u78 78),Z1099,Z1099⟩,⟨(R Z1756 u38 38),Z5353,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2651 u56 56),Z6823,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z459,Z3848,(R Z7701 u118 118),Z459⟩,⟨Z1212,(R Z4912 u78 78),Z1212,Z1212⟩,⟨Z2018,(R Z5521 u87 87),Z2018,Z2018⟩,⟨Z2949,Z7001,Z2949,Z2949⟩⟩,⟨⟨(R Z695 u16 16),(R Z4170 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1408 u92 92),Z5044,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2227 107),Z5742,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z7192 u92 92),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,Z7280,(R u65 Z21 65)⟩,⟨Z810,Z4252,Z810,Z810⟩,⟨Z1466,(R Z5083 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2252 43),Z5802,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z184,Z3510,(R Z7367 u16 16),Z184⟩,⟨Z1003,Z4588,Z1003,Z1003⟩,⟨Z1590,(R Z5232 u87 87),Z1590,Z1590⟩,⟨(R u113 Z2513 113),Z6590,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z359,Z3708,Z7536,Z359⟩,⟨Z1122,Z4806,Z1122,Z1122⟩,⟨Z1850,(R Z5419 u87 87),Z1850,Z1850⟩,⟨(R u49 Z2693 49),(R Z6885 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3888,Z7788,(R u107 Z542 107)⟩,⟨Z1254,Z4951,Z1254,Z1254⟩,⟨(R u120 Z2081 120),(R Z5554 u87 87),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u43 Z3009 43),(R (R Z7064 u16 16) u118 118),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R Z7307 u16 16),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4332,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1498,(R (R Z5110 u78 78) u87 87),Z1498,Z1498⟩,⟨(R u45 Z2301 45),Z5978,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3555,Z7411,(R u65 Z225 65)⟩,⟨Z1031,Z4692,Z1031,Z1031⟩,⟨(R Z1623 u87 87),Z5274,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2531 49),Z6761,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z384,Z3760,(R Z7601 u118 118),Z384⟩,⟨Z1149,Z4848,Z1149,Z1149⟩,⟨Z1881,Z5453,Z1881,Z1881⟩,⟨Z2807,(R Z6929 u16 16),Z2807,Z2807⟩⟩,⟨⟨(R Z587 u16 16),Z4040,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1342 90),(R Z4974 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5660,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z3063 64),(R Z7108 u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,(R Z7326 u16 16),(R u65 Z70 65)⟩,⟨(R u90 Z926 90),(R Z4410 u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1527,(R Z5156 u78 78),Z1527,Z1527⟩,⟨(R u45 Z2333 45),(R Z6242 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u102 Z277 102),Z3594,(R Z7445 u92 92),(R u102 Z277 102)⟩,⟨Z1068,Z4748,Z1068,Z1068⟩,⟨Z1665,Z5320,Z1665,Z1665⟩,⟨(R u113 Z2604 113),Z6794,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z401,Z3813,Z7653,Z401⟩,⟨Z1165,Z4886,Z1165,Z1165⟩,⟨(R u102 Z1976 102),Z5478,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u120 (R Z2889 u118 118) 120),Z6962,(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩,⟨⟨(R u45 Z622 45),Z4120,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1367,Z5012,Z1367,Z1367⟩,⟨(R Z2203 u110 110),Z5711,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7174 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨Z158,Z3462,(R Z7345 u16 16),Z158⟩,⟨Z986,Z4530,Z986,Z986⟩,⟨Z1574,Z5207,Z1574,Z1574⟩,⟨(R (R Z2485 u110 110) u128 128),Z6416,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z323,Z3635,Z7493,Z323⟩,⟨Z1103,Z4778,Z1103,Z1103⟩,⟨(R u102 Z1774 102),Z5363,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u120 Z2659 120),(R Z6839 u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z472,Z3859,(R Z7734 u92 92),Z472⟩,⟨Z1222,Z4922,Z1222,Z1222⟩,⟨Z2032,(R Z5526 u87 87),Z2032,Z2032⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7005 u118 118),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4186 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1418,Z5055,Z1418,Z1418⟩,⟨(R u107 Z2232 107),Z5754,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3250,Z7209,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R Z7294 u16 16),(R u65 Z25 65)⟩,⟨Z820,Z4274,Z820,Z820⟩,⟨Z1474,(R Z5090 u78 78),Z1474,Z1474⟩,⟨(R u107 Z2272 107),Z5815,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z188,Z3521,(R Z7378 u16 16),Z188⟩,⟨Z1007,Z4612,Z1007,Z1007⟩,⟨Z1601,Z5252,Z1601,Z1601⟩,⟨(R u113 Z2517 113),Z6718,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z366,Z3719,Z7569,Z366⟩,⟨Z1127,Z4812,Z1127,Z1127⟩,⟨Z1858,(R Z5424 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2719 113),(R Z6917 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3984,(R Z7843 u118 118),(R u107 Z551 107)⟩,⟨(R Z1278 u26 26),Z4956,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u120 Z2085 120),(R Z5567 u87 87),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u107 Z3031 107),Z7069,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,(R Z7311 u16 16),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4348,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1506,(R Z5128 u78 78),Z1506,Z1506⟩,⟨(R u45 Z2310 45),Z5994,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3561,Z7415,(R u65 Z233 65)⟩,⟨(R Z1039 u92 92),Z4706,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u64 Z1629 64),Z5297,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2552 113),(R Z6767 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z388,Z3764,Z7620,Z388⟩,⟨Z1153,Z4856,Z1153,Z1153⟩,⟨Z1885,Z5459,Z1885,Z1885⟩,⟨(R u120 Z2815 120),Z6935,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4054,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1352 90),Z4992,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5671,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3076,Z7125,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R Z7330 u16 16),(R u1 Z91 1)⟩,⟨Z941,Z4488,Z941,Z941⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z5175 u78 78),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6298,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u102 Z289 102),Z3601,Z7454,(R u102 Z289 102)⟩,⟨(R Z1090 u87 87),(R (R Z4754 u78 78) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5326,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2614 113),Z6801,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z405,Z3818,Z7657,Z405⟩,⟨Z1172,Z4893,Z1172,Z1172⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),Z5491,(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,⟨Z2893,Z6973,Z2893,Z2893⟩⟩,⟨⟨(R u109 Z659 109),(R Z4143 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1384,Z5018,Z1384,Z1384⟩,⟨(R u43 Z2211 43),Z5719,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u109 Z3143 109),(R (R Z7178 u16 16) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z162,Z3467,(R (R Z7353 u16 16) u92 92),Z162⟩,⟨Z991,Z4542,Z991,Z991⟩,⟨Z1578,Z5212,Z1578,Z1578⟩,⟨(R u49 Z2492 49),Z6430,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z341,Z3652,Z7507,Z341⟩,⟨Z1107,Z4784,Z1107,Z1107⟩,⟨(R u43 Z1789 43),Z5373,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2665 120),Z6848,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u90 Z488 90),Z3863,(R Z7738 u92 92),(R u90 Z488 90)⟩,⟨(R Z1227 u56 56),Z4932,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2047,(R Z5532 u87 87),Z2047,Z2047⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7037 u16 16),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z753,Z4210,Z753,Z753⟩,⟨Z1422,(R Z5063 u78 78),Z1422,Z1422⟩,⟨(R u107 Z2239 107),Z5760,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3260 u128 128),Z7221,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3271 64),Z7230,(R u1 Z5 1)⟩,⟨Z772,Z4234,Z772,Z772⟩,⟨Z1433,(R Z5072 u78 78),Z1433,Z1433⟩,⟨(R u43 Z2245 43),Z5774,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z167,Z3495,(R (R (R Z7358 u16 16) u92 92) u118 118),Z167⟩,⟨Z996,Z4564,Z996,Z996⟩,⟨Z1583,Z5219,Z1583,Z1583⟩,⟨(R u49 Z2502 49),Z6458,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3680,(R Z7525 u92 92),(R Z350 u87 87)⟩,⟨Z1112,Z4796,Z1112,Z1112⟩,⟨(R u107 Z1828 107),Z5387,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2672 120),Z6853,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R Z507 u78 78),Z3880,(R Z7772 u118 118),(R Z507 u78 78)⟩,⟨(R u120 Z1242 120),Z4940,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2058,(R Z5542 u87 87),Z2058,Z2058⟩,⟨(R u90 Z2988 90),(R Z7054 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,(R Z7299 u16 16),(R u65 Z30 65)⟩,⟨(R Z825 u78 78),Z4304,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1488,(R Z5096 u78 78),Z1488,Z1488⟩,⟨(R u107 Z2277 107),Z5846,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z194,Z3536,(R (R Z7388 u16 16) u118 118),Z194⟩,⟨Z1018,Z4670,Z1018,Z1018⟩,⟨Z1611,Z5263,Z1611,Z1611⟩,⟨(R u49 Z2524 49),(R Z6732 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3735,(R Z7588 u92 92),(R Z377 u16 16)⟩,⟨Z1138,(R Z4823 u87 87),Z1138,Z1138⟩,⟨Z1867,Z5443,Z1867,Z1867⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R Z6922 u16 16) u92 92),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z565,Z4010,Z565,Z565⟩,⟨(R u90 Z1286 90),Z4963,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u102 Z2090 102),(R Z5576 u87 87),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u107 Z3042 107),Z7086,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3392,(R Z7318 u16 16),(R u65 Z63 65)⟩,⟨Z906,Z4366,Z906,Z906⟩,⟨Z1515,(R Z5145 u78 78),Z1515,Z1515⟩,⟨(R u109 Z2323 109),Z6008,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z261,Z3578,Z7420,Z261⟩,⟨Z1045,(R Z4733 u78 78),Z1045,Z1045⟩,⟨(R u64 Z1638 64),Z5306,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2576 49),(R Z6773 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z393,Z3794,Z7640,Z393⟩,⟨Z1158,Z4863,Z1158,Z1158⟩,⟨Z1890,Z5467,Z1890,Z1890⟩,⟨(R Z2839 u87 87),(R Z6942 u118 118),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z612 u92 92),Z4082,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5002,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨Z2176,Z5695,Z2176,Z2176⟩,⟨(R Z3102 u92 92),Z7137,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,(R Z7336 u16 16),(R u65 Z117 65)⟩,⟨Z962,Z4502,Z962,Z962⟩,⟨(R u126 Z1554 126),(R Z5184 u78 78),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6350,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z309,Z3616,(R Z7464 u118 118),Z309⟩,⟨Z1096,(R Z4762 u78 78),Z1096,Z1096⟩,⟨Z1731,(R Z5335 u87 87),Z1731,Z1731⟩,⟨Z2648,Z6812,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z437 65),Z3843,(R Z7678 u118 118),(R u65 Z437 65)⟩,⟨Z1206,(R Z4906 u78 78),Z1206,Z1206⟩,⟨Z2006,Z5500,Z2006,Z2006⟩,⟨(R u113 Z2937 113),(R Z6992 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4162 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1403,Z5037,Z1403,Z1403⟩,⟨(R u43 Z2224 43),Z5737,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R Z7183 u16 16),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,(R Z7261 u118 118),(R u1 Z18 1)⟩,⟨Z776,Z4243,Z776,Z776⟩,⟨(R Z1437 u26 26),(R Z5078 u78 78),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2249 43),Z5782,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z176,Z3501,(R Z7364 u16 16),Z176⟩,⟨Z1000,Z4578,Z1000,Z1000⟩,⟨Z1587,(R Z5225 u87 87),Z1587,Z1587⟩,⟨(R u113 Z2509 113),(R Z6536 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z354,Z3688,Z7533,Z354⟩,⟨Z1116,Z4802,Z1116,Z1116⟩,⟨Z1841,Z5409,Z1841,Z1841⟩,⟨Z2681,(R Z6870 u118 118),Z2681,Z2681⟩⟩,⟨⟨(R u43 Z522 43),Z3884,Z7782,(R u43 Z522 43)⟩,⟨(R u120 Z1246 120),Z4946,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u102 Z2077 102),(R Z5548 u87 87),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2999,(R Z7059 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3355,(R (R Z7303 u16 16) u118 118),Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z4326,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1493,(R (R Z5105 u78 78) u87 87),Z1493,Z1493⟩,⟨(R u45 Z2298 45),Z5861,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3547,Z7402,(R u1 Z206 1)⟩,⟨Z1025,Z4682,Z1025,Z1025⟩,⟨(R Z1620 u87 87),Z5270,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2528 49),Z6750,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z381,Z3756,Z7598,Z381⟩,⟨(R Z1145 u118 118),Z4843,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1877,Z5448,Z1877,Z1877⟩,⟨(R (R Z2759 u38 38) u62 62),(R Z6926 u16 16),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z579,Z4030,Z579,Z579⟩,⟨(R u90 Z1339 90),(R Z4969 u87 87),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u120 Z2094 120),Z5653,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3052,Z7099,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3399,(R Z7323 u16 16),(R u65 Z67 65)⟩,⟨Z922,(R Z4398 u87 87),Z922,Z922⟩,⟨Z1519,(R Z5151 u78 78),Z1519,Z1519⟩,⟨(R u109 Z2327 109),Z6209,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z272 u38 38),Z3587,Z7435,(R Z272 u38 38)⟩,⟨Z1064,Z4741,Z1064,Z1064⟩,⟨Z1653,Z5316,Z1653,Z1653⟩,⟨(R u49 Z2591 49),Z6784,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z397,Z3800,(R Z7647 u92 92),Z397⟩,⟨Z1162,Z4873,Z1162,Z1162⟩,⟨(R u109 Z1930 109),Z5474,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2885 120),Z6959,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z616 u92 92),Z4110,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1362,Z5007,Z1362,Z1362⟩,⟨Z2195,Z5706,Z2195,Z2195⟩,⟨(R u45 Z3119 45),(R Z7141 u118 118),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,(R Z7341 u16 16),(R u65 Z130 65)⟩,⟨(R Z983 u87 87),Z4516,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u126 (R u90 Z1563 90) 126),(R Z5194 u87 87),(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6406,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z320,Z3620,Z7480,Z320⟩,⟨Z1100,(R Z4770 u87 87),Z1100,Z1100⟩,⟨(R u102 Z1768 102),Z5358,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2652,Z6824,Z2652,Z2652⟩⟩,⟨⟨Z463,Z3849,Z7702,Z463⟩,⟨Z1213,(R Z4916 u78 78),Z1213,Z1213⟩,⟨Z2020,(R Z5522 u87 87),Z2020,Z2020⟩,⟨(R (R Z2968 u26 26) u62 62),Z7002,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4172 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1409 u92 92),Z5046,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2228 107),Z5744,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,Z7193,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,Z7281,(R u65 Z22 65)⟩,⟨Z811,Z4254,Z811,Z811⟩,⟨Z1467,(R Z5085 u78 78),Z1467,Z1467⟩,⟨(R u107 Z2269 107),Z5804,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z185,Z3512,(R Z7368 u16 16),Z185⟩,⟨Z1004,Z4596,Z1004,Z1004⟩,⟨Z1591,(R Z5234 u87 87),Z1591,Z1591⟩,⟨(R u113 Z2514 113),Z6592,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z360,Z3710,Z7537,Z360⟩,⟨Z1123,Z4807,Z1123,Z1123⟩,⟨Z1852,(R Z5420 u87 87),Z1852,Z1852⟩,⟨(R u49 Z2694 49),Z6892,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3974,(R Z7791 u118 118),(R u107 Z545 107)⟩,⟨Z1270,(R Z4952 u87 87),Z1270,Z1270⟩,⟨Z2082,(R Z5556 u87 87),Z2082,Z2082⟩,⟨(R u43 Z3016 43),(R Z7065 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,(R Z7308 u16 16),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4334,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R (R Z5112 u78 78) u87 87),Z1500,Z1500⟩,⟨(R u45 Z2306 45),Z5982,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3557,Z7412,(R u65 Z226 65)⟩,⟨Z1034,Z4698,Z1034,Z1034⟩,⟨(R Z1624 u87 87),Z5276,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2532 49),(R Z6764 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z385,Z3761,Z7602,Z385⟩,⟨Z1150,Z4849,Z1150,Z1150⟩,⟨Z1882,Z5454,Z1882,Z1882⟩,⟨(R Z2808 u56 56),(R Z6930 u16 16),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R Z588 u16 16),Z4046,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1343 90),(R Z4976 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5662,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3065 64),Z7109,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3418,(R Z7327 u16 16),(R u65 Z71 65)⟩,⟨(R u90 Z927 90),(R Z4412 u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1533,(R Z5160 u78 78),Z1533,Z1533⟩,⟨(R u45 Z2336 45),(R Z6244 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u102 Z283 102),Z3595,(R Z7447 u92 92),(R u102 Z283 102)⟩,⟨Z1076,Z4750,Z1076,Z1076⟩,⟨(R (R Z1673 u92 92) u128 128),Z5321,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2605 113),(R Z6796 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z402,Z3814,Z7654,Z402⟩,⟨Z1166,Z4888,Z1166,Z1166⟩,⟨(R u102 Z1982 102),Z5480,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R (R u120 (R Z2890 u118 118) 120) u128 128),Z6963,(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4122 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1381,Z5014,Z1381,Z1381⟩,⟨(R Z2204 u110 110),Z5712,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7175 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨Z159,Z3463,(R Z7346 u16 16),Z159⟩,⟨(R Z988 u87 87),Z4532,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1575,(R Z5208 u87 87),Z1575,Z1575⟩,⟨(R Z2486 u128 128),Z6418,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z328,Z3637,(R Z7502 u92 92),Z328⟩,⟨Z1104,Z4779,Z1104,Z1104⟩,⟨(R u102 Z1776 102),Z5368,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u120 Z2660 120),(R Z6842 u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z477,Z3860,(R Z7735 u92 92),Z477⟩,⟨(R Z1223 u56 56),Z4926,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2043,(R Z5527 u87 87),Z2043,Z2043⟩,⟨(R (R Z2972 u26 26) u62 62),Z7006,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4188 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1419,(R Z5057 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2233 107),Z5755,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3252,Z7212,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R Z7295 u16 16),(R u65 Z26 65)⟩,⟨Z821,Z4276,Z821,Z821⟩,⟨Z1475,(R Z5091 u78 78),Z1475,Z1475⟩,⟨(R u107 Z2273 107),Z5838,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z189,Z3522,(R (R Z7379 u16 16) u118 118),Z189⟩,⟨Z1008,Z4618,Z1008,Z1008⟩,⟨Z1604,Z5253,Z1604,Z1604⟩,⟨(R u113 Z2518 113),Z6720,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z369,Z3721,Z7570,Z369⟩,⟨Z1129,(R Z4816 u87 87),Z1129,Z1129⟩,⟨Z1859,(R Z5425 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R Z6918 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3986,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1279 u26 26),Z4957,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u102 Z2086 102),(R Z5569 u87 87),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u107 Z3033 107),Z7073,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R Z7312 u16 16),(R u1 Z43 1)⟩,⟨Z883,Z4350,Z883,Z883⟩,⟨Z1507,(R Z5135 u78 78),Z1507,Z1507⟩,⟨(R u45 Z2311 45),Z5996,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3572,Z7416,(R u65 Z237 65)⟩,⟨(R Z1040 u92 92),Z4707,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1630,Z5298,Z1630,Z1630⟩,⟨(R u113 Z2556 113),(R Z6768 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z389,Z3765,(R Z7623 u118 118),Z389⟩,⟨Z1154,Z4858,Z1154,Z1154⟩,⟨Z1886,Z5461,Z1886,Z1886⟩,⟨(R u120 Z2816 120),(R Z6936 u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z593,Z4062,Z593,Z593⟩,⟨(R u90 Z1353 90),Z4996,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2155,Z5679,Z2155,Z2155⟩,⟨Z3080,(R Z7128 u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,(R Z7332 u16 16),(R u1 Z100 1)⟩,⟨Z957,Z4490,Z957,Z957⟩,⟨(R u90 Z1546 90),(R Z5177 u78 78),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6304,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u102 Z292 102),Z3602,Z7455,(R u102 Z292 102)⟩,⟨(R Z1091 u87 87),(R Z4757 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5330 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6802 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3823,Z7658,Z406⟩,⟨Z1173,Z4895,Z1173,Z1173⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),Z5493,(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,⟨(R u49 Z2895 49),Z6974,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4148 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1385,Z5020,Z1385,Z1385⟩,⟨(R u43 Z2212 43),Z5722,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3145 109),(R Z7179 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z163,Z3488,(R (R Z7354 u16 16) u92 92),Z163⟩,⟨Z992,Z4544,Z992,Z992⟩,⟨Z1579,Z5213,Z1579,Z1579⟩,⟨(R u49 Z2493 49),(R Z6434 u118 118),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z344,Z3653,(R Z7508 u118 118),Z344⟩,⟨Z1108,(R Z4785 u87 87),Z1108,Z1108⟩,⟨(R u43 Z1793 43),Z5377,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 Z2666 120),Z6849,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u90 Z495 90),Z3864,(R Z7739 u92 92),(R u90 Z495 90)⟩,⟨Z1238,Z4934,Z1238,Z1238⟩,⟨Z2048,(R Z5536 u87 87),Z2048,Z2048⟩,⟨(R u126 Z2983 126),Z7039,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z756,Z4214,Z756,Z756⟩,⟨Z1423,(R Z5064 u78 78),Z1423,Z1423⟩,⟨(R u107 Z2240 107),Z5768,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3261 u128 128),Z7222,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3274 64),(R Z7248 u92 92),(R u1 Z8 1)⟩,⟨Z773,Z4236,Z773,Z773⟩,⟨(R Z1434 u26 26),(R Z5073 u78 78),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2246 43),Z5776,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z172,Z3496,(R (R Z7360 u16 16) u92 92),Z172⟩,⟨Z997,Z4566,Z997,Z997⟩,⟨Z1584,Z5221,Z1584,Z1584⟩,⟨(R u49 Z2505 49),Z6460,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3682,(R Z7526 u92 92),(R Z351 u87 87)⟩,⟨Z1113,Z4798,Z1113,Z1113⟩,⟨Z1833,Z5403,Z1833,Z1833⟩,⟨(R u120 Z2673 120),Z6857,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z512,Z3881,Z7773,Z512⟩,⟨(R u120 Z1243 120),Z4941,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2067,(R Z5544 u87 87),Z2067,Z2067⟩,⟨(R u126 Z2989 126),(R Z7055 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R Z7300 u16 16),(R u65 Z31 65)⟩,⟨(R Z826 u78 78),Z4310,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1489,(R Z5097 u78 78),Z1489,Z1489⟩,⟨(R u107 Z2278 107),Z5851,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3540,(R Z7390 u16 16),(R u1 Z195 1)⟩,⟨Z1019,Z4672,Z1019,Z1019⟩,⟨Z1614,Z5265,Z1614,Z1614⟩,⟨(R u49 Z2525 49),Z6739,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3737,(R Z7589 u92 92),(R Z378 u16 16)⟩,⟨Z1142,(R Z4825 u87 87),Z1142,Z1142⟩,⟨Z1870,Z5444,Z1870,Z1870⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6923 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z567,Z4012,Z567,Z567⟩,⟨Z1293,Z4965,Z1293,Z1293⟩,⟨(R u120 (R u102 Z2091 102) 120),(R Z5578 u87 87),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,⟨(R u107 Z3044 107),(R Z7091 u118 118),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3393,(R Z7320 u16 16),(R u65 Z64 65)⟩,⟨(R Z907 u26 26),Z4368,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1516,(R Z5147 u78 78),Z1516,Z1516⟩,⟨(R u109 Z2324 109),Z6050,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z268,Z3581,Z7425,Z268⟩,⟨Z1056,Z4735,Z1056,Z1056⟩,⟨(R u64 Z1640 64),Z5311,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2579 49),(R Z6774 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z394,Z3795,(R Z7643 u92 92),Z394⟩,⟨Z1159,Z4865,Z1159,Z1159⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5468,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u120 Z2872 120),Z6946,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z613,Z4096,Z613,Z613⟩,⟨(R (R u90 Z1359 90) u92 92),Z5003,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨Z2177,Z5697,Z2177,Z2177⟩,⟨(R (R Z3103 u92 92) u128 128),Z7138,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,(R Z7337 u16 16),(R u65 Z118 65)⟩,⟨Z970,Z4504,Z970,Z970⟩,⟨(R u90 Z1556 90),(R Z5186 u78 78),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨Z2435,Z6366,Z2435,Z2435⟩⟩,⟨⟨Z310,Z3617,Z7471,Z310⟩,⟨Z1097,(R Z4763 u78 78),Z1097,Z1097⟩,⟨(R Z1754 u38 38),(R Z5337 u87 87),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R Z2649 u56 56),(R Z6819 u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3845,(R Z7691 u92 92),(R u65 Z440 65)⟩,⟨Z1207,(R Z4909 u78 78),Z1207,Z1207⟩,⟨Z2008,Z5502,Z2008,Z2008⟩,⟨Z2942,(R Z6993 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z693 u16 16),(R Z4164 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1404,Z5041,Z1404,Z1404⟩,⟨(R u43 Z2225 43),Z5738,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (R Z7184 u16 16) u118 118),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,Z7266,(R u65 Z19 65)⟩,⟨Z808,Z4244,Z808,Z808⟩,⟨Z1438,(R Z5079 u78 78),Z1438,Z1438⟩,⟨(R u43 Z2250 43),Z5787,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z178,Z3505,(R Z7365 u16 16),Z178⟩,⟨Z1001,Z4580,Z1001,Z1001⟩,⟨Z1588,(R Z5229 u87 87),Z1588,Z1588⟩,⟨(R u113 Z2511 113),(R Z6586 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z356,Z3696,Z7534,Z356⟩,⟨Z1119,Z4803,Z1119,Z1119⟩,⟨Z1847,Z5411,Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6871,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3885,(R Z7783 u118 118),(R u43 Z525 43)⟩,⟨(R u120 Z1247 120),Z4947,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 (R u102 Z2078 102) 120),(R Z5550 u87 87),(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,⟨(R u43 Z3002 43),(R Z7060 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R Z7304 u16 16),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4328,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1494,(R (R Z5106 u78 78) u87 87),Z1494,Z1494⟩,⟨(R u45 Z2299 45),Z5867,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3551,Z7405,(R u1 Z213 1)⟩,⟨Z1027,Z4684,Z1027,Z1027⟩,⟨Z1621,Z5271,Z1621,Z1621⟩,⟨(R u49 Z2529 49),Z6751,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z382,Z3758,Z7599,Z382⟩,⟨(R Z1146 u118 118),Z4844,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1878,Z5449,Z1878,Z1878⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R Z6927 u16 16),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z581,Z4032,Z581,Z581⟩,⟨(R u90 Z1340 90),(R Z4970 u87 87),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u120 Z2095 120),Z5657,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3056,Z7101,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,(R Z7324 u16 16),(R u65 Z68 65)⟩,⟨(R u90 Z923 90),(R Z4402 u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1521,(R Z5152 u78 78),Z1521,Z1521⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6234 u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨(R Z273 u38 38),Z3589,(R Z7440 u118 118),(R Z273 u38 38)⟩,⟨Z1065,Z4745,Z1065,Z1065⟩,⟨Z1654,Z5317,Z1654,Z1654⟩,⟨(R u113 Z2602 113),Z6787,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z398,Z3810,(R (R Z7648 u92 92) u118 118),Z398⟩,⟨Z1163,Z4875,Z1163,Z1163⟩,⟨(R u109 Z1931 109),Z5475,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),Z6960,(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z617 u92 92),Z4112,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1364,Z5009,Z1364,Z1364⟩,⟨Z2201,Z5708,Z2201,Z2201⟩,⟨(R u45 Z3121 45),Z7142,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z139,Z3458,(R (R Z7343 u16 16) u92 92),Z139⟩,⟨(R Z984 u87 87),Z4520,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1572,Z5203,Z1572,Z1572⟩,⟨(R Z2483 u110 110),(R Z6410 u92 92),(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z321,Z3632,(R Z7483 u118 118),Z321⟩,⟨Z1101,Z4773,Z1101,Z1101⟩,⟨(R u102 Z1769 102),Z5360,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R Z2653 u56 56),Z6830,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z466,Z3854,(R Z7708 u118 118),Z466⟩,⟨Z1215,(R Z4918 u78 78),Z1215,Z1215⟩,⟨Z2021,(R Z5523 u87 87),Z2021,Z2021⟩,⟨(R (R Z2969 u26 26) u62 62),Z7003,(R (R Z2969 u26 26) u62 62),(R (R Z2969 u26 26) u62 62)⟩⟩,⟨⟨Z724,(R Z4178 u78 78),Z724,Z724⟩,⟨(R Z1410 u92 92),Z5048,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2229 107),Z5746,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3220 64),Z7202,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,Z7284,(R u65 Z23 65)⟩,⟨Z812,Z4256,Z812,Z812⟩,⟨Z1468,(R Z5087 u78 78),Z1468,Z1468⟩,⟨(R u107 Z2270 107),Z5806,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z186,Z3517,(R (R Z7373 u16 16) u118 118),Z186⟩,⟨Z1005,Z4598,Z1005,Z1005⟩,⟨Z1592,Z5247,Z1592,Z1592⟩,⟨(R u113 Z2515 113),Z6714,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z363,Z3715,(R Z7553 u118 118),Z363⟩,⟨Z1124,Z4808,Z1124,Z1124⟩,⟨Z1853,(R Z5421 u87 87),Z1853,Z1853⟩,⟨(R u49 Z2700 49),(R Z6901 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z547 107),(R Z3978 u78 78),(R Z7792 u118 118),(R u107 Z547 107)⟩,⟨(R Z1275 u26 26),Z4954,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u120 Z2083 120),(R Z5558 u87 87),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u43 Z3018 43),(R Z7066 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R Z7309 u16 16),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4336,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1501,(R (R Z5114 u78 78) u87 87),Z1501,Z1501⟩,⟨(R u45 Z2307 45),(R Z5989 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3559,(R Z7413 u92 92),(R u65 Z227 65)⟩,⟨(R Z1036 u92 92),Z4700,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1625,Z5284,Z1625,Z1625⟩,⟨(R u113 Z2550 113),(R Z6765 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z386,Z3762,(R Z7608 u118 118),Z386⟩,⟨Z1151,Z4853,Z1151,Z1151⟩,⟨Z1883,Z5455,Z1883,Z1883⟩,⟨(R Z2809 u56 56),Z6933,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z589,Z4048,Z589,Z589⟩,⟨(R u90 Z1350 90),(R Z4978 u87 87),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5666,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3067,(R Z7114 u118 118),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z88,Z3420,(R (R Z7328 u16 16) u118 118),Z88⟩,⟨Z932,Z4472,Z932,Z932⟩,⟨(R Z1540 u26 26),(R Z5162 u78 78),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6269 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z285,Z3598,(R (R Z7449 u92 92) u118 118),Z285⟩,⟨Z1077,(R Z4752 u78 78),Z1077,Z1077⟩,⟨(R (R Z1674 u92 92) u128 128),Z5322,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2612 113),Z6797,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z403,Z3816,Z7655,Z403⟩,⟨Z1167,Z4889,Z1167,Z1167⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),Z5488,(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z6967 u118 118),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4130 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1382,Z5015,Z1382,Z1382⟩,⟨Z2205,Z5714,Z2205,Z2205⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7176 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z160,Z3464,(R Z7347 u16 16),Z160⟩,⟨Z989,Z4534,Z989,Z989⟩,⟨Z1576,Z5210,Z1576,Z1576⟩,⟨(R u49 Z2490 49),Z6422,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z331,Z3639,Z7503,Z331⟩,⟨Z1105,Z4781,Z1105,Z1105⟩,⟨Z1781,Z5370,Z1781,Z1781⟩,⟨(R u120 Z2661 120),(R Z6843 u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z480 u26 26),Z3861,(R Z7736 u92 92),(R Z480 u26 26)⟩,⟨(R Z1224 u56 56),Z4927,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2044,(R Z5529 u87 87),Z2044,Z2044⟩,⟨(R u126 Z2973 126),(R Z7012 u118 118),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z749 u16 16),Z4194,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1420,(R Z5058 u78 78),Z1420,Z1420⟩,⟨(R u107 Z2234 107),Z5756,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3255,Z7218,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R Z7296 u16 16),(R u65 Z27 65)⟩,⟨Z822,Z4294,Z822,Z822⟩,⟨Z1477,(R Z5092 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2274 107),Z5840,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z190,Z3524,(R Z7381 u16 16),Z190⟩,⟨Z1009,Z4652,Z1009,Z1009⟩,⟨Z1605,Z5255,Z1605,Z1605⟩,⟨(R u113 Z2521 113),Z6722,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z372,Z3722,Z7573,Z372⟩,⟨Z1132,(R Z4817 u87 87),Z1132,Z1132⟩,⟨Z1862,(R Z5426 u87 87),Z1862,Z1862⟩,⟨(R u113 Z2725 113),(R Z6919 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3988,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1281 90),Z4959,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u120 (R u102 Z2087 102) 120),(R Z5571 u87 87),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,⟨(R u107 Z3035 107),Z7076,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R Z7313 u16 16),(R u1 Z44 1)⟩,⟨Z895,Z4352,Z895,Z895⟩,⟨Z1510,(R Z5137 u78 78),Z1510,Z1510⟩,⟨(R u45 Z2312 45),Z6005,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3574,Z7417,(R u65 Z239 65)⟩,⟨(R Z1041 u92 92),Z4708,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u64 Z1632 64),Z5300,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2557 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z390,Z3767,(R Z7627 u118 118),Z390⟩,⟨Z1155,Z4859,Z1155,Z1155⟩,⟨Z1887,Z5463,Z1887,Z1887⟩,⟨(R u120 Z2818 120),Z6937,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z596,Z4064,Z596,Z596⟩,⟨(R (R u90 Z1354 90) u92 92),Z4997,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨Z2172,Z5687,Z2172,Z2172⟩,⟨(R Z3099 u128 128),(R Z7129 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3436,(R (R Z7333 u16 16) u92 92),(R u1 Z101 1)⟩,⟨Z958,Z4492,Z958,Z958⟩,⟨(R u126 Z1549 126),(R Z5178 u78 78),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6314,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3613,Z7456,(R Z294 u78 78)⟩,⟨Z1093,(R Z4758 u78 78),Z1093,Z1093⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5331 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),Z6807,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3825,(R Z7663 u118 118),(R u1 Z414 1)⟩,⟨Z1201,Z4897,Z1201,Z1201⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),Z5494,(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,⟨(R u49 Z2902 49),(R Z6978 u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4150 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1397,Z5023,Z1397,Z1397⟩,⟨(R u43 Z2214 43),Z5724,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3147 109),(R Z7180 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z164,Z3489,(R (R Z7355 u16 16) u92 92),Z164⟩,⟨Z993,Z4550,Z993,Z993⟩,⟨Z1580,Z5215,Z1580,Z1580⟩,⟨(R u49 Z2495 49),(R Z6436 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3654,Z7513,(R Z347 u87 87)⟩,⟨Z1109,Z4789,Z1109,Z1109⟩,⟨(R u107 Z1815 107),Z5379,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2667 120),Z6850,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u90 Z499 90),Z3866,(R Z7742 u92 92),(R u90 Z499 90)⟩,⟨Z1239,Z4936,Z1239,Z1239⟩,⟨Z2049,(R Z5537 u87 87),Z2049,Z2049⟩,⟨(R u126 Z2984 126),Z7044,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z758,Z4216,Z758,Z758⟩,⟨Z1430,(R Z5066 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2241 107),Z5769,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3262 u128 128),Z7224,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37089 ok37089)
