import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s35905 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131407411798191) (lf 927853681478058060) (lf 90117)) (node (lf 1302559) (lf 954870333587488792) (lf 6789203537927871021070) (lf 1302559)) (node (lf 64325255864341) (lf 711652312061558808) (lf 64325255864341) (lf 64325255864341)) (node (lf 8781650092566125297806) (lf 7822239236948668891180) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 79791760605864921497911300) (lf 2048244) (lf 1826876) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 123158389325876) (lf 127554758180906) (lf 57727649128485)) (node (lf 34638710399019) (lf 8855337958876459368472) (lf 34638710399019) (lf 34638710399019)) (node (lf 1098997070630109380) (lf 8855274920576303972398) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 113809185431687) (lf 3457321) (lf 7010429355525432049672) (lf 113809185431687)) (node (lf 11068316686594672459788) (lf 116561319755860) (lf 7231925407792333471780) (lf 11068316686594672459788)) (node (lf 1581121) (lf 7527091324072197799966) (lf 1581121) (lf 1581121)) (node (lf 2056347) (lf 112158642372660) (lf 2056347) (lf 2056347))) (node (node (lf 10182981059645284720644) (lf 3359067) (lf 114358605185036) (lf 10182981059645284720644)) (node (lf 26941055115281) (lf 783705508455759888) (lf 7674701312056231444522) (lf 26941055115281)) (node (lf 99135754527527676485861384) (lf 900812289283096616) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 7822347331036307374138) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 1335443) (lf 16175194345) (lf 1008919574282502222) (lf 1335443)) (node (lf 417827) (lf 107212987891742) (lf 6493992585651732906004) (lf 417827)) (node (lf 105015777091763) (lf 7527046284777389129752) (lf 105015777091763) (lf 105015777091763)) (node (lf 44535388905489) (lf 864785694911365164) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 110512261243017) (lf 3162371) (lf 122606687060006) (lf 110512261243017)) (node (lf 128104984289447) (lf 107214598553654) (lf 130853829984306) (lf 128104984289447)) (node (lf 855786745484361882) (lf 1008889887468552216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777815) (lf 918829989548884014) (lf 1777815) (lf 1777815))) (node (node (lf 1187857) (lf 3408183) (lf 738665109706276872) (lf 1187857)) (node (lf 61026184060967) (lf 6715299469142098378768) (lf 8560226089090658467876) (lf 61026184060967)) (node (lf 106115624272048) (lf 7822284265248361283614) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958062288) (lf 7822257256844736544822) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 10671546515) (lf 3211625) (lf 765688906493804556) (lf 10671546515)) (node (lf 106114751783081) (lf 7822257235954015617040) (lf 1044931877553012784) (lf 106114751783081)) (node (lf 8560262142083443769480) (lf 837761898123837480) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 7822320312737077985344) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 13221568645) (lf 2007157) (lf 1004393985495842824) (lf 13221568645)) (node (lf 30239724216359) (lf 1008900885470511148) (lf 855765297222090772) (lf 30239724216359)) (node (lf 9076653869361651826838) (lf 918817891967991832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178595473) (lf 927836089694666796) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 13624270987) (lf 3440913) (lf 1004410480854859824) (lf 13624270987)) (node (lf 8560081976655523119240) (lf 918841539252813888) (lf 130854635290686) (lf 8560081976655523119240)) (node (lf 35738356211759) (lf 774706000816341022) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288969) (lf 900819985864507444) (lf 6510288969) (lf 6510288969))) (node (node (lf 10035389090457605734408) (lf 3342661) (lf 801715504489578504) (lf 10035389090457605734408)) (node (lf 105015240155307) (lf 8855148803294062952464) (lf 7010564480006927826982) (lf 105015240155307)) (node (lf 117111478853765) (lf 927828393113272350) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 8855355989767643299894) (lf 1925315) (lf 1925315))) (node (node (lf 84122774184073) (lf 3473785) (lf 1044912086343712780) (lf 84122774184073)) (node (lf 8855301943827497320616) (lf 900799098364952592) (lf 7674701319752812838968) (lf 8855301943827497320616)) (node (lf 12248998395249496195084) (lf 918826691014000680) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449960491) (lf 8265096213702441074752) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 13355786375) (lf 8121147497) (lf 122605076447246) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 107214061633582) (lf 134151425392676) (lf 8486322024707362447522)) (node (lf 66524279119913) (lf 7527109335172172431384) (lf 66524279119913) (lf 66524279119913)) (node (lf 8855446076609772716176) (lf 927837185984856110) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 13758472325) (lf 3440927) (lf 130856849883196) (lf 13758472325)) (node (lf 8633913991695816810658) (lf 109964250038344) (lf 7010528450110397169700) (lf 8633913991695816810658)) (node (lf 106115691405495) (lf 783713204634501150) (lf 106115691405495) (lf 106115691405495)) (node (lf 778315) (lf 927847081589604404) (lf 778315) (lf 778315))) (node (node (lf 936845489248239752) (lf 3440975) (lf 8560172030501967134728) (lf 936845489248239752)) (node (lf 131404458746023) (lf 7379472327789397770256) (lf 7010555475006696325162) (lf 131404458746023)) (node (lf 13893165191) (lf 7822194198753371848744) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 8265006138411358617658) (lf 15638241445) (lf 15638241445))) (node (node (lf 3959676955) (lf 89619861766160) (lf 130851414065166) (lf 3959676955)) (node (lf 8929061901273685835922) (lf 1008885489422041104) (lf 7674728344649111994430) (lf 8929061901273685835922)) (node (lf 100949364644900102929465414) (lf 7379481350381815316524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974445) (lf 8265069196502723313736) (lf 1974445) (lf 1974445))))) (node (node (node (node (lf 1106053) (lf 8855513644349823500462) (lf 954875279242330188) (lf 1106053)) (node (lf 10551960982613777367054) (lf 107212585287704) (lf 882783596854083598) (lf 10551960982613777367054)) (node (lf 64324987297813) (lf 7084306412609045069848) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523156041) (lf 819749698637578284) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 110510650499207) (lf 115457101795695841518534718) (lf 1004396186398179364) (lf 110510650499207)) (node (lf 31339370061833) (lf 10939727924) (lf 11811651632) (lf 31339370061833)) (node (lf 33539064422427) (lf 7822338305145354944536) (lf 33539064422427) (lf 33539064422427)) (node (lf 778329) (lf 8265006131814288850990) (lf 778329) (lf 778329))) (node (node (lf 96217938911371) (lf 3309867) (lf 97865662087176) (lf 96217938911371)) (node (lf 11611234469) (lf 123158389522528) (lf 828752495416639524) (lf 11611234469)) (node (lf 35738356228145) (lf 819742002056183838) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 113258154016820) (lf 6241820749) (lf 6241820749))) (node (node (lf 10268876933) (lf 3318163) (lf 6567779557548658819084) (lf 10268876933)) (node (lf 62125695672337) (lf 918813493921480720) (lf 8560226092389193351210) (lf 62125695672337)) (node (lf 128106595147913) (lf 1008898681950601256) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 8265096210403906191418) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 872488965) (lf 132507191877809) (lf 113258154360910) (lf 872488965)) (node (lf 1466531) (lf 92369915904040) (lf 9002749779680795328532) (lf 1466531)) (node (lf 105015777091751) (lf 8855211858086892765208) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192777) (lf 8265042159511796252716) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 1004407181917274154) (lf 7379454317793297612932)) (node (lf 101716705222821) (lf 918836589504331834) (lf 107764488110136) (lf 101716705222821)) (node (lf 1126002723126591642) (lf 83571340410904) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827015) (lf 927837189206294574) (lf 1827015) (lf 1827015))) (node (node (lf 26939175854089) (lf 3522871) (lf 6494001586253917896712) (lf 26939175854089)) (node (lf 25841409253391) (lf 7600743184681767469072) (lf 6789167522324991524902) (lf 25841409253391)) (node (lf 1614019) (lf 7822320294045380313118) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 837769594705231926) (lf 843877) (lf 843877))) (node (node (lf 12282159239) (lf 3285391) (lf 6789194529629104635916) (lf 12282159239)) (node (lf 132504104607919) (lf 7527136352371890192400) (lf 7674728336952530599984) (lf 132504104607919)) (node (lf 7181279307) (lf 864783495485456424) (lf 7181279307) (lf 7181279307)) (node (lf 132506789404841) (lf 900825487046672448) (lf 132506789404841) (lf 132506789404841)))) (node (node (node (lf 11074183301) (lf 64328208916533) (lf 122604673794056) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 107213927415852) (lf 1098959680723976212) (lf 88859811084653856798556166)) (node (lf 31339772813353) (lf 83570937200664) (lf 31339772813353) (lf 31339772813353)) (node (lf 132506252353741) (lf 954857687458938924) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 24740152582155) (lf 3178773) (lf 1044957720908464176) (lf 24740152582155)) (node (lf 1400875) (lf 1008913531800387648) (lf 130857453863016) (lf 1400875)) (node (lf 69823350956079) (lf 7600833264370896437278) (lf 69823350956079) (lf 69823350956079)) (node (lf 5973286937) (lf 1080963973643681844) (lf 5973286937) (lf 5973286937))) (node (node (lf 97316511015049) (lf 3375433) (lf 9002839845076273135624) (lf 97316511015049)) (node (lf 97318524477583) (lf 6420223621556246741008) (lf 828753594928267302) (lf 97318524477583)) (node (lf 8412634141899923931268) (lf 954849990877544478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 927841586850152502) (lf 1597603) (lf 1597603))) (node (node (lf 119307280490633) (lf 3219847) (lf 8560145011103226118156) (lf 119307280490633)) (node (lf 8855301943827363070096) (lf 8855355968876922372112) (lf 1071961172301299772) (lf 8855301943827363070096)) (node (lf 14027432139) (lf 927833890268758056) (lf 14027432139) (lf 14027432139)) (node (lf 1925291) (lf 8855446067257749012544) (lf 1925291) (lf 1925291)))) (node (node (node (lf 11208417415) (lf 8121032793) (lf 1071979316391034894) (lf 11208417415)) (node (lf 1384489) (lf 105564055535668) (lf 101166210285606) (lf 1384489)) (node (lf 66524816023577) (lf 837753101628162072) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728707) (lf 95665565106222) (lf 1728707) (lf 1728707))) (node (node (lf 17043571204107) (lf 3178789) (lf 5239505895649074839560) (lf 17043571204107)) (node (lf 1417261) (lf 1080976073842098252) (lf 8781415881189735350308) (lf 1417261)) (node (lf 106115691372703) (lf 864777994169122846) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007691) (lf 105561169854516) (lf 1007691) (lf 1007691))) (node (node (lf 10134659219) (lf 3375445) (lf 6272532573176966791180) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 8264916043329066860560) (lf 8781442906086034505770) (lf 8781505959783715651750)) (node (lf 44535120453701) (lf 774711503340535848) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 7527172404258653405242) (lf 16443547845) (lf 16443547845))) (node (node (lf 1532059) (lf 900827137522073616) (lf 7010501416418004992014) (lf 1532059)) (node (lf 64325255864371) (lf 79173293899792) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858300615) (lf 8264925065921484406828) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080992568731861164) (lf 8855392028460266979400) (lf 1080992568731861164) (lf 1080992568731861164))))) (node (node (node (node (lf 1597573) (lf 1974385) (lf 1008918475173527628) (lf 1597573)) (node (lf 999886538786652302) (lf 89620801290270) (lf 8781505941087655018510) (lf 999886538786652302)) (node (lf 34638441930803) (lf 8264898033328603856920) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750412361) (lf 837764097147093036) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 84122371432581) (lf 8523751521) (lf 116009483075620) (lf 84122371432581)) (node (lf 89464347826477860678582280) (lf 13087260724) (lf 127555160834096) (lf 89464347826477860678582280)) (node (lf 67623924949035) (lf 8855364980474223640600) (lf 67623924949035) (lf 67623924949035)) (node (lf 974919) (lf 7600959373956556062766) (lf 974919) (lf 974919))) (node (node (lf 113810124955783) (lf 3457327) (lf 107761266884616) (lf 113810124955783)) (node (lf 11879686285) (lf 131949449314371) (lf 855774093315112996) (lf 11879686285)) (node (lf 4362575921) (lf 7822257243650597011486) (lf 4362575921) (lf 4362575921)) (node (lf 778271) (lf 116556688949300) (lf 778271) (lf 778271))) (node (node (lf 954846693886673028) (lf 3490145) (lf 7674584201973245181964) (lf 954846693886673028)) (node (lf 62126769446929) (lf 1080943082922737680) (lf 7010564485504485965872) (lf 62126769446929)) (node (lf 128107668971721) (lf 7084369471799921393704) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500754985) (lf 8855446063959214129210) (lf 66527500754985) (lf 66527500754985)))) (node (node (node (lf 2483134469) (lf 132506789224625) (lf 1080980466855444564) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 918841537642201128) (lf 6789194534027151147028) (lf 88255274378863047984037892)) (node (lf 105015642841255) (lf 8264925054926368129048) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912858317001) (lf 8265060173910305767468) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 2885804043) (lf 3547567) (lf 801737496265637936) (lf 2885804043)) (node (lf 128105521160357) (lf 1008908582051905594) (lf 12751192124) (lf 128105521160357)) (node (lf 33539064504365) (lf 7527028273677414498334) (lf 33539064504365) (lf 33539064504365)) (node (lf 1630359) (lf 8855446057362144362542) (lf 1630359) (lf 1630359))) (node (node (lf 44531361882121) (lf 3375425) (lf 765686707470549000) (lf 44531361882121)) (node (lf 61026049810447) (lf 684626316653428752) (lf 8560054953404329705510) (lf 61026049810447)) (node (lf 46734412161093) (lf 900806795349000222) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 864791192469504054) (lf 1990885) (lf 1990885))) (node (node (lf 31337759301653) (lf 3195253) (lf 8560081960708442816524) (lf 31337759301653)) (node (lf 106114751766673) (lf 8855301925681393827856) (lf 1044932977064640562) (lf 106114751766673)) (node (lf 13758980235) (lf 7822320299542938452008) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 8855355995265201438784) (lf 132506789159081) (lf 132506789159081)))) (node (node (node (lf 2617319431) (lf 16443547861) (lf 950356287794053132) (lf 2617319431)) (node (lf 100616656707719) (lf 107214061076526) (lf 97867541135396) (lf 100616656707719)) (node (lf 66524816023607) (lf 7527091320773662916632) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709085524113) (lf 1080958476622889004) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 11610988683) (lf 3375385) (lf 950373882933149752) (lf 11610988683)) (node (lf 90068884532267569981440010) (lf 107215269593152) (lf 6789149506826970382372) (lf 90068884532267569981440010)) (node (lf 69823216705591) (lf 774706005379743774) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564368537) (lf 918836583665713204) (lf 14564368537) (lf 14564368537))) (node (node (lf 114908697043081) (lf 3539273) (lf 1044909887320457224) (lf 114908697043081)) (node (lf 131403519221903) (lf 7600815242275805528080) (lf 936839987327369254) (lf 131403519221903)) (node (lf 5302198343) (lf 1080950780041494558) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 954863184614424630) (lf 7047258181) (lf 7047258181))) (node (node (lf 972861642219094152) (lf 3408255) (lf 96766553096206) (lf 972861642219094152)) (node (lf 92487031319406406267060242) (lf 8855364976076177129488) (lf 1071964470836232252) (lf 92487031319406406267060242)) (node (lf 14027432133) (lf 954855488033030184) (lf 14027432133) (lf 14027432133)) (node (lf 16846250155) (lf 1080969472141819968) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 13745036271623) (lf 8523833459) (lf 11811840048) (lf 13745036271623)) (node (lf 57727112241189) (lf 109955995164724) (lf 130853024677926) (lf 57727112241189)) (node (lf 101717107875993) (lf 7600923333064909127704) (lf 101717107875993) (lf 101717107875993)) (node (lf 51132995510293) (lf 8855256906177794457646) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 43433863553039) (lf 3309861) (lf 7010393326728413020168) (lf 43433863553039)) (node (lf 33538124898341) (lf 1008919579315667022) (lf 792723698397610020) (lf 33538124898341)) (node (lf 105015911243935) (lf 954849988058710046) (lf 105015911243935) (lf 105015911243935)) (node (lf 1827019) (lf 1008916274136809524) (lf 1827019) (lf 1827019))) (node (node (lf 7748434236364146507923) (lf 3490133) (lf 81373255860236) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 783705503489703952) (lf 7010591503803715354666) (lf 8781505959233624260750)) (node (lf 57729259986953) (lf 7379481348182792060968) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 8855337977568157040698) (lf 7449944167) (lf 7449944167))) (node (node (lf 12550627475) (lf 107212048367632) (lf 8560036925811680657422) (lf 12550627475)) (node (lf 29140480991253) (lf 6715326495137909162008) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858267791) (lf 837764092583641132) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856700463) (lf 1008916275747618888) (lf 62129856700463) (lf 62129856700463))))) (node (node (node (node (lf 1597575) (lf 7584210993) (lf 8855392031758801862734) (lf 1597575)) (node (lf 8191210140077751713934) (lf 954870333990141982) (lf 101165002326036) (lf 8191210140077751713934)) (node (lf 93696104730989123407855654) (lf 6420241640352802766872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750412305) (lf 7822284272944942678060) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 110512261111941) (lf 8121098305) (lf 1004417077119418404) (lf 110512261111941)) (node (lf 92919941079177) (lf 1008913531129298998) (lf 104465550524466) (lf 92919941079177)) (node (lf 105015911276715) (lf 8855392002071987912728) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777875) (lf 900815591442022446) (lf 1777875) (lf 1777875))) (node (node (lf 7600842263877932630150) (lf 3227955) (lf 6125057697579801018376) (lf 7600842263877932630150)) (node (lf 26941189349415) (lf 13087260792) (lf 1071946878650122276) (lf 26941189349415)) (node (lf 106115624272048) (lf 837756400565698590) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 131949449314356) (lf 1843297) (lf 1843297))) (node (node (lf 10268893331) (lf 3195235) (lf 747674507984289804) (lf 10268893331)) (node (lf 91882494649641645356941328) (lf 8855256889685120040976) (lf 8560118009296671146032) (lf 91882494649641645356941328)) (node (lf 8560262142083443769540) (lf 7379535391378320605224) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 1080966173606936634) (lf 62129453998121) (lf 62129453998121)))) (node (node (node (lf 4630814725) (lf 111830139851395719213236274) (lf 1080987064327864416) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 1080971124227833896) (lf 7231925398996240449556) (lf 8412490009117514285188)) (node (lf 7010591510958326464662) (lf 819738698689445912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178595529) (lf 7822347323339725979692) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 11476770955) (lf 3457291) (lf 122607358148656) (lf 11476770955)) (node (lf 128104984289417) (lf 107214866939962) (lf 15972810812) (lf 128104984289417)) (node (lf 35738356244535) (lf 8855193846986918133790) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288981) (lf 1080959576537169966) (lf 6510288981) (lf 6510288981))) (node (node (lf 10035389073414974177288) (lf 3195205) (lf 6567833598545164107784) (lf 10035389073414974177288)) (node (lf 91277957943850287122169870) (lf 6715326490739862650896) (lf 8560081975002093977638) (lf 91277957943850287122169870)) (node (lf 97926681115941660810297348) (lf 918821193455861790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 900819989085880374) (lf 1990887) (lf 1990887))) (node (node (lf 10330573028832560988180) (lf 3375481) (lf 7010591487311040937996) (lf 10330573028832560988180)) (node (lf 132504104607913) (lf 7600959357463881646096) (lf 936849882932019256) (lf 132504104607913)) (node (lf 1679437) (lf 900812292907139112) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 8265069192104676802624) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 4765048839) (lf 8523800631) (lf 14966439950) (lf 4765048839)) (node (lf 127005875364007) (lf 1008901984982138926) (lf 107763145932836) (lf 127005875364007)) (node (lf 35737953542185) (lf 8855256894083166552088) (lf 35737953542185) (lf 35737953542185)) (node (lf 8265082710607389065360) (lf 837765192095268910) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 11611021453) (lf 3490073) (lf 116012436029500) (lf 11611021453)) (node (lf 129205167038635) (lf 927851487487967304) (lf 6494019616045590200356) (lf 129205167038635)) (node (lf 34638307647519) (lf 6862972508620426952734) (lf 34638307647519) (lf 34638307647519)) (node (lf 1008925627771322520) (lf 102262634922036) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 936828446616682632) (lf 3457357) (lf 7674701293364533772296) (lf 936828446616682632)) (node (lf 105015105904783) (lf 756683910288834576) (lf 8560145025396877279270) (lf 105015105904783)) (node (lf 13893181639) (lf 6715389554328785485864) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 1008906380545622070) (lf 6778560549) (lf 6778560549))) (node (node (lf 972878684850651272) (lf 3539327) (lf 104463134605326) (lf 972878684850651272)) (node (lf 837769598262853778) (lf 8855391997673941401616) (lf 1098992666072973372) (lf 837769598262853778)) (node (lf 1695823) (lf 1008898683964227624) (lf 1695823) (lf 1695823)) (node (lf 1925293) (lf 8265060189303468556360) (lf 1925293) (lf 1925293)))) (node (node (node (lf 40133852274697) (lf 2056379) (lf 11946057778) (lf 40133852274697)) (node (lf 57728185999399) (lf 113262784528436) (lf 101166478721066) (lf 57728185999399)) (node (lf 101717040758936) (lf 864774699795087384) (lf 101717040758936) (lf 101717040758936)) (node (lf 102762974726248130400632852) (lf 7379535394676855488558) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 96216999387275) (lf 3227943) (lf 6272532570977943535624) (lf 96216999387275)) (node (lf 26941055082509) (lf 113262784872526) (lf 8560081973902582349860) (lf 26941055082509)) (node (lf 864796144299327646) (lf 86869874737182) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2056403) (lf 927853678659469364) (lf 2056403) (lf 2056403))) (node (node (lf 46730922074117) (lf 3424599) (lf 97865930522636) (lf 46730922074117)) (node (lf 26941189333009) (lf 7822203192758487072784) (lf 1044928579018129450) (lf 26941189333009)) (node (lf 57729796874249) (lf 8855220874082240544808) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 8265060181606887161914) (lf 6912794663) (lf 6912794663))) (node (node (lf 1261716) (lf 878307490654584856) (lf 7010528438015769264142) (lf 1261716)) (node (lf 33538930286613) (lf 7526983234382605828120) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405532717199) (lf 1008900880973856812) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090799) (lf 109959619477576) (lf 132507192090799) (lf 132507192090799)))))) (node (node (node (node (node (lf 90119) (lf 131407143362735) (lf 927853681880711244) (lf 90119)) (node (lf 10551960965571011592206) (lf 1008913529116033048) (lf 7010564466812788293646) (lf 10551960965571011592206)) (node (lf 33538661720085) (lf 711652312464211992) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125265038) (lf 8264961094718503436332) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 79791760605869319544422404) (lf 8523833407) (lf 12751364158) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 131952334995508) (lf 130853293113386) (lf 31338833158153)) (node (lf 33539064487979) (lf 900803496411463704) (lf 33539064487979) (lf 33539064487979)) (node (lf 972894631594852500) (lf 837765196256067630) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 96217938927759) (lf 3162411) (lf 90169080578056) (lf 96217938927759)) (node (lf 97318390292621) (lf 1080987066810892384) (lf 8560090981101837107236) (lf 97318390292621)) (node (lf 35738356260921) (lf 8264961087021922041886) (lf 35738356260921) (lf 35738356260921)) (node (lf 1126021966727823514) (lf 1008919572671742004) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 10268876947) (lf 3391835) (lf 127552744914956) (lf 10268876947)) (node (lf 62125695672361) (lf 837748699420852240) (lf 8560145027595900534826) (lf 62125695672361)) (node (lf 114912455614661) (lf 918826688061014056) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 8855364999165921312826) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 1597587) (lf 16175194321) (lf 1008919574685155406) (lf 1597587)) (node (lf 1351843) (lf 107212987940894) (lf 6567779561946705330196) (lf 1351843)) (node (lf 101717107957927) (lf 7600833261072361553944) (lf 101717107957927) (lf 101717107957927)) (node (lf 62128917192781) (lf 7527172396562072010796) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 1044957720237375526) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 878307492936286266) (lf 134152364916786) (lf 101716168335497)) (node (lf 1126004372998078634) (lf 1008889887871205400) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728711) (lf 918829989951537198) (lf 1728711) (lf 1728711))) (node (node (lf 9346855575561) (lf 3424567) (lf 7010501413119470108680) (lf 9346855575561)) (node (lf 34637904994319) (lf 7084234350616960499728) (lf 9002947946860493013028) (lf 34637904994319)) (node (lf 12953518256) (lf 8855301933377975222302) (lf 12953518256) (lf 12953518256)) (node (lf 15101313240) (lf 8264979114614571089974) (lf 15101313240) (lf 15101313240))) (node (node (lf 12282159251) (lf 3228009) (lf 7010528436916257636364) (lf 12282159251)) (node (lf 97318524493969) (lf 8855274904083629555728) (lf 1071953475719888944) (lf 97318524493969)) (node (lf 8560262142083443753096) (lf 7379562412976084877352) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487591464) (lf 8265042170506912530496) (lf 108807751488355205487591464) (lf 108807751488355205487591464)))) (node (node (node (lf 10000375941) (lf 66528306159701) (lf 1004399483054063624) (lf 10000375941)) (node (lf 30239724199943) (lf 1008900880973979692) (lf 882786895388966932) (lf 30239724199943)) (node (lf 9076653868811560468630) (lf 954846689523826712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085556937) (lf 8265096202707324796972) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 11476885643) (lf 3457297) (lf 950373882396278832) (lf 11476885643)) (node (lf 8560118005452542083208) (lf 927848738507571264) (lf 127556503011396) (lf 8560118005452542083208)) (node (lf 35738356211743) (lf 6715389548831227346974) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120967257) (lf 918834384642424884) (lf 8120967257) (lf 8120967257))) (node (node (lf 79724190736521) (lf 3162439) (lf 8560090965708674318344) (lf 79724190736521)) (node (lf 97318524510351) (lf 711647914015047696) (lf 7674647266661679644710) (lf 97318524510351)) (node (lf 117111747289221) (lf 8265096195010743402526) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 918834387595395126) (lf 1925283) (lf 1925283))) (node (node (lf 101715094462613) (lf 3506553) (lf 1071933684510588940) (lf 101715094462613)) (node (lf 8855234388183685070992) (lf 900799098767605776) (lf 882809985133166652) (lf 8855234388183685070992)) (node (lf 12249052440094493458444) (lf 918826691416653864) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1958123) (lf 8855392024062220468288) (lf 1958123) (lf 1958123)))) (node (node (node (lf 10134610055) (lf 8121131113) (lf 950363984509779982) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 95668451393582) (lf 93469628776486) (lf 8486285992611741450374)) (node (lf 66524279119897) (lf 7822257240352062128152) (lf 66524279119897) (lf 66524279119897)) (node (lf 696403) (lf 954858784151732270) (lf 696403) (lf 696403))) (node (node (lf 13758734477) (lf 3473695) (lf 1044951124778221630) (lf 13758734477)) (node (lf 8633859947400709554314) (lf 927853686511222860) (lf 7231889378995314442276) (lf 8633859947400709554314)) (node (lf 106115691405487) (lf 783713205037154334) (lf 106115691405487) (lf 106115691405487)) (node (lf 680011) (lf 954868679756480564) (lf 680011) (lf 680011))) (node (node (lf 1204243) (lf 3457359) (lf 8560226073697495678984) (lf 1204243)) (node (lf 131403384938639) (lf 7527046280379342618640) (lf 7231916403891613597738) (lf 131403384938639)) (node (lf 15503777927) (lf 8264916056523206393896) (lf 15503777927) (lf 15503777927)) (node (lf 2007269) (lf 8855301948771138011194) (lf 2007269) (lf 2007269))) (node (node (lf 1302683) (lf 837759150552727568) (lf 6272631653468280750094) (lf 1302683)) (node (lf 33538930286643) (lf 1008885489824694288) (lf 8560172060188781084734) (lf 33538930286643)) (node (lf 100948774286038799349235726) (lf 7527055302971760164908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1876173) (lf 8855365006862502707272) (lf 1876173) (lf 1876173))))) (node (node (node (node (lf 1138821) (lf 1080995317913600174) (lf 954875279644983372) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 878294296917508126) (lf 936826793187835918) (lf 86441664369572064459407374)) (node (lf 93091568025198314593337364) (lf 7379454317788934766616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412365) (lf 7379535393577343860780) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 92919001325703) (lf 8523817073) (lf 950356289404665892) (lf 92919001325703)) (node (lf 57728186064937) (lf 8053612596) (lf 104465416306736) (lf 57728186064937)) (node (lf 67624059232299) (lf 8855355973274968883224) (lf 67624059232299) (lf 67624059232299)) (node (lf 729159) (lf 8855301942174068244526) (lf 729159) (lf 729159))) (node (node (lf 113810124955787) (lf 3326251) (lf 101164197019656) (lf 113810124955787)) (node (lf 11611234445) (lf 123156242088032) (lf 7010591500505180471332) (lf 11611234445)) (node (lf 4362592305) (lf 7084387480700872769566) (lf 4362592305) (lf 4362592305)) (node (lf 794719) (lf 1008922871206674484) (lf 794719) (lf 794719))) (node (node (lf 14295441557) (lf 3375457) (lf 6789140486433576091660) (lf 14295441557)) (node (lf 35737416572945) (lf 927820693310439440) (lf 9003056036550084984874) (lf 35737416572945)) (node (lf 128107132035269) (lf 1080956277062271016) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 8855392020763685584954) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1409359877) (lf 16175145169) (lf 8855446078252865290324) (lf 1409359877)) (node (lf 1351717) (lf 837761900606865448) (lf 765693304540315668) (lf 1351717)) (node (lf 105015777091735) (lf 774702706844860440) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750363153) (lf 8855337969871575646252) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 7379454317793767399558) (lf 3350935) (lf 1004417077522071594) (lf 7379454317793767399558)) (node (lf 97318121808009) (lf 918841538850160698) (lf 114361557975096) (lf 97318121808009)) (node (lf 9224227823600260169882) (lf 6346436652957855711262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023647) (lf 8855392014166615818286) (lf 2023647) (lf 2023647))) (node (node (lf 44531361898505) (lf 3391803) (lf 747672308961034248) (lf 44531361898505)) (node (lf 61026049810471) (lf 7822104113566684741648) (lf 765703200144965670) (lf 61026049810471)) (node (lf 1630403) (lf 8265042151815214858270) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 8265006136212335362102) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6715326495144419672198) (lf 3342703) (lf 792710504258076684) (lf 6715326495144419672198)) (node (lf 132503030849681) (lf 7600923328666862616592) (lf 828760191998033970) (lf 132503030849681)) (node (lf 5167996939) (lf 864783495888109608) (lf 5167996939) (lf 5167996939)) (node (lf 128108608430249) (lf 7600977398250670227520) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 13221666949) (lf 13724918087124272316468) (lf 1044957718224109576) (lf 13221666949)) (node (lf 100617059377319) (lf 94568939765804) (lf 91270471270436) (lf 100617059377319)) (node (lf 31339772813337) (lf 83571339853848) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709085556881) (lf 8855446056262632734764) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 42334217707533) (lf 3195157) (lf 122607492366386) (lf 42334217707533)) (node (lf 32438747504683) (lf 1080969474624847936) (lf 134155988795496) (lf 32438747504683)) (node (lf 69823350956063) (lf 7822194193255813709854) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120901657) (lf 100063611633716) (lf 8120901657) (lf 8120901657))) (node (node (lf 114908697059465) (lf 3408201) (lf 855758700152324104) (lf 114908697059465)) (node (lf 131403519221927) (lf 7084306408210998558736) (lf 8560118003799113007142) (lf 131403519221927)) (node (lf 8412670170696942895236) (lf 8855446048566051340318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 927841587252805686) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 119309428007061) (lf 3416479) (lf 7674728317161321299980) (lf 119309428007061)) (node (lf 1466419) (lf 918813496874467344) (lf 1098982770468175932) (lf 1466419)) (node (lf 13758980293) (lf 927833890671411240) (lf 13758980293) (lf 13758980293)) (node (lf 16846282987) (lf 1008911877701107776) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 13356032135) (lf 8121032761) (lf 9932890132) (lf 13356032135)) (node (lf 26940786663461) (lf 107215269134388) (lf 11140562982) (lf 26940786663461)) (node (lf 66524279021593) (lf 837753102030815256) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990867) (lf 95665967759406) (lf 1990867) (lf 1990867))) (node (node (lf 17043571204103) (lf 3195173) (lf 6272523563778688778248) (lf 17043571204103)) (node (lf 26941055131685) (lf 112163273244748) (lf 9002776810074652622884) (lf 26941055131685)) (node (lf 106115691307167) (lf 900806791724957726) (lf 106115691307167) (lf 106115691307167)) (node (lf 614427) (lf 105561572507700) (lf 614427) (lf 614427))) (node (node (lf 10403094675) (lf 3391829) (lf 6493893502061884063756) (lf 10403094675)) (node (lf 8781442908838841073806) (lf 8855211853688846254096) (lf 9002803834970951778346) (lf 8781442908838841073806)) (node (lf 57729259987013) (lf 783718697629237288) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 7600959380553625829434) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671579283) (lf 918841536031588368) (lf 8781388847497343172622) (lf 10671579283)) (node (lf 33538661834789) (lf 6198817661073102192664) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405666967755) (lf 8855220876281263800364) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 954873080219074632) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 1138823) (lf 7584211049) (lf 1080976068808933452) (lf 1138823)) (node (lf 999903581552459926) (lf 878304192522305566) (lf 90169885884436) (lf 999903581552459926)) (node (lf 31339772796967) (lf 8855193843688383250456) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843434569) (lf 7379562415175108132908) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 92918464454789) (lf 8523751489) (lf 122606552842276) (lf 92918464454789)) (node (lf 89464347826477860678565896) (lf 900819991971561526) (lf 130853695766576) (lf 89464347826477860678565896)) (node (lf 94905178124558541550665754) (lf 927825094175735832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 581655) (lf 8265042160611307880494) (lf 581655) (lf 581655))) (node (node (lf 113811198828687) (lf 3178801) (lf 114358336749576) (lf 113811198828687)) (node (lf 11611185293) (lf 131954482544752) (lf 882795691481989156) (lf 11611185293)) (node (lf 4362543153) (lf 8264979101420431556638) (lf 4362543153) (lf 4362543153)) (node (lf 1843423) (lf 1080987063388209204) (lf 1843423) (lf 1843423))) (node (node (lf 2080579607) (lf 3514795) (lf 8560027917512914272268) (lf 2080579607)) (node (lf 91882494649641645491191848) (lf 79172890689552) (lf 7674647272159237783600) (lf 91882494649641645491191848)) (node (lf 119311039013001) (lf 7379517376979811090472) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500738601) (lf 1008908579166224442) (lf 66527500738601) (lf 66527500738601)))) (node (node (node (lf 4630618117) (lf 1085498367650955440) (lf 1080980467258097748) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 927848736896958504) (lf 792714902304587796) (lf 88255274414891845003001860)) (node (lf 135802505322675) (lf 8855220865286147522584) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085573325) (lf 8855355984270085161004) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 80396297311661228071944203) (lf 3178761) (lf 950360688256548912) (lf 80396297311661228071944203)) (node (lf 128104447385737) (lf 1008913531397734458) (lf 13153894460) (lf 128104447385737)) (node (lf 35738221977645) (lf 7600815249972386922526) (lf 35738221977645) (lf 35738221977645)) (node (lf 2023575) (lf 1008901982096457774) (lf 2023575) (lf 2023575))) (node (node (lf 44533509398541) (lf 3473729) (lf 7010528434717234380808) (lf 44533509398541)) (node (lf 61026049777679) (lf 6198817656675055681552) (lf 6567833615037838524454) (lf 61026049777679)) (node (lf 55531042086981) (lf 7822338308443889827870) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 7822320307239519846454) (lf 1876163) (lf 1876163))) (node (node (lf 31337759285257) (lf 3277173) (lf 9002803818478277361676) (lf 31337759285257)) (node (lf 132504104607917) (lf 864770301345923088) (lf 1098976173398392882) (lf 132504104607917)) (node (lf 15772278987) (lf 8265042157312772997160) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110461640) (lf 918839885153534016) (lf 1080992019110461640) (lf 1080992019110461640)))) (node (node (node (lf 4764803079) (lf 134706416615636) (lf 1004399483322499084) (lf 4764803079)) (node (lf 127005875314855) (lf 837765199141748782) (lf 101166076067876) (lf 127005875314855)) (node (lf 31339772715033) (lf 7600878297068635340824) (lf 31339772715033) (lf 31339772715033)) (node (lf 132505178546321) (lf 1080958477025542188) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 13758472331) (lf 3408153) (lf 1044957721445335096) (lf 13758472331)) (node (lf 102816082665643) (lf 105564056043584) (lf 747687702123823140) (lf 102816082665643)) (node (lf 34638576082975) (lf 774706005782396958) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101272265) (lf 954865381221548084) (lf 15101272265) (lf 15101272265))) (node (node (lf 114910844559501) (lf 3375437) (lf 1071931485487333384) (lf 114910844559501)) (node (lf 105015105904807) (lf 7822176171160722800656) (lf 1044926379994873894) (lf 105015105904807)) (node (lf 6912811079) (lf 1080950780444147742) (lf 6912811079) (lf 6912811079)) (node (lf 7047258149) (lf 954863185017077814) (lf 7047258149) (lf 7047258149))) (node (node (lf 972878684850667668) (lf 3441023) (lf 97866064740366) (lf 972878684850667668)) (node (lf 102816619585683) (lf 927820696129224720) (lf 1098986069003108412) (lf 102816619585683)) (node (lf 14027432077) (lf 954855488435683368) (lf 14027432077) (lf 14027432077)) (node (lf 15772246187) (lf 105561572966464) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 13745036271621) (lf 8523833403) (lf 14161412144) (lf 13745036271621)) (node (lf 31339370061863) (lf 109964249595956) (lf 134151559610406) (lf 31339370061863)) (node (lf 106115288604825) (lf 7822284261949826400280) (lf 106115288604825) (lf 106115288604825)) (node (lf 64327135043605) (lf 819750797746552878) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 43433863667727) (lf 3326245) (lf 7231754255613330292744) (lf 43433863667727)) (node (lf 24741897609229) (lf 1080977171206242382) (lf 7010555471708161441828) (lf 24741897609229)) (node (lf 105015642808479) (lf 1008893184392462366) (lf 105015642808479) (lf 105015642808479)) (node (lf 2056415) (lf 1080973869248479284) (lf 2056415) (lf 2056415))) (node (node (lf 1220629) (lf 3539285) (lf 90169349013516) (lf 1220629)) (node (lf 1450033) (lf 6862972500923845558288) (lf 855777391849996330) (lf 1450033)) (node (lf 57729796874309) (lf 7527055300772736909352) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 900822188109135930) (lf 7047274567) (lf 7047274567))) (node (node (lf 12550627467) (lf 107212048416784) (lf 6494019603950962294798) (lf 12550627467)) (node (lf 64324987412517) (lf 6862900447727854010392) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405666967695) (lf 864785690750517292) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 1008916276150272072) (lf 69826438094895) (lf 69826438094895))))) (node (node (node (node (lf 1204363) (lf 7584161873) (lf 954876378753957966) (lf 1204363)) (node (lf 303139) (lf 1008895937332641822) (lf 9932603412) (lf 303139)) (node (lf 93696104730989123407855638) (lf 774702702281457688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843434513) (lf 8265006130714777223212) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 92919001391241) (lf 8120967233) (lf 1044957720103157796) (lf 92919001391241)) (node (lf 128104447402149) (lf 1080963977066709046) (lf 107764085456946) (lf 128104447402149)) (node (lf 105015911211163) (lf 954846691940007960) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827033) (lf 7600977388355065577518) (lf 1827033) (lf 1827033))) (node (node (lf 7600842271574581174410) (lf 3309875) (lf 6272631650169745866760) (lf 7600842271574581174410)) (node (lf 26941189349391) (lf 6198790635077291409424) (lf 1098968476816998436) (lf 26941189349391)) (node (lf 106115624272048) (lf 7379562407478526738462) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510321745) (lf 131949851967540) (lf 6510321745) (lf 6510321745))) (node (node (lf 10671562903) (lf 3228003) (lf 6494019602851450667020) (lf 10671562903)) (node (lf 97318524526761) (lf 819734305072136208) (lf 855780690384879664) (lf 97318524526761)) (node (lf 7969930299079227113608) (lf 8264979106917989695528) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 102263038083130) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 9463472261) (lf 16577896691) (lf 123153759010912) (lf 9463472261)) (node (lf 1026913085091496068) (lf 107213658980392) (lf 9002812830075578630164) (lf 1026913085091496068)) (node (lf 9076653869361651925158) (lf 837753097467363352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912858284177) (lf 8265069181109560524844) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 13624254603) (lf 3293455) (lf 950363986791481392) (lf 13624254603)) (node (lf 128105521160329) (lf 102265521160250) (lf 16375513148) (lf 128105521160329)) (node (lf 35738356244527) (lf 756691606870229022) (lf 35738356244527) (lf 35738356244527)) (node (lf 5973385289) (lf 95665968316462) (lf 5973385289) (lf 5973385289))) (node (node (lf 82209907429028706310520840) (lf 3227973) (lf 792708305234821128) (lf 82209907429028706310520840)) (node (lf 91277957943850287122137102) (lf 7084261372214724771856) (lf 9002803832771928522790) (lf 91277957943850287122137102)) (node (lf 97926681115943859833552900) (lf 918821193858514974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 900819989488533558) (lf 1892547) (lf 1892547))) (node (node (lf 84628054252196339615170568) (lf 3408249) (lf 855760899175579660) (lf 84628054252196339615170568)) (node (lf 132503030800529) (lf 7822320286348798918672) (lf 1044936275599523896) (lf 132503030800529)) (node (lf 44535388872717) (lf 7600977385056530694184) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110232232) (lf 8855365002464456196160) (lf 1080992019110232232) (lf 1080992019110232232)))) (node (node (node (lf 9597689991) (lf 16577880247) (lf 1004396184921784334) (lf 9597689991)) (node (lf 127005338427527) (lf 1008913530592428078) (lf 114360215797796) (lf 127005338427527)) (node (lf 35737953542169) (lf 819738703118647320) (lf 35737953542169) (lf 35737953542169)) (node (lf 8855378520966094717072) (lf 864786790262145070) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 13758505101) (lf 3522841) (lf 122609505796156) (lf 13758505101)) (node (lf 102816082649227) (lf 954873085252239432) (lf 6567806592340562624548) (lf 102816082649227)) (node (lf 69823216672815) (lf 7084333437505344225310) (lf 69823216672815) (lf 69823216672815)) (node (lf 778333) (lf 102263037575220) (lf 778333) (lf 778333))) (node (node (lf 7674638247921714299016) (lf 3539277) (lf 8560145008904202862600) (lf 7674638247921714299016)) (node (lf 131404458746027) (lf 756683910691487760) (lf 6567833617236861780010) (lf 131404458746027)) (node (lf 15503794375) (lf 7084324435803647606824) (lf 15503794375) (lf 15503794375)) (node (lf 1908965) (lf 1080963974181027894) (lf 1908965) (lf 1908965))) (node (node (lf 1269787) (lf 3178881) (lf 107761669537806) (lf 1269787)) (node (lf 1089973376620322978) (lf 954842293893496848) (lf 1071984262045827132) (lf 1089973376620322978)) (node (lf 61028331806791) (lf 1080956277599633448) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974501) (lf 8855355999663247949896) (lf 1974501) (lf 1974501)))) (node (node (node (lf 40134926016521) (lf 16846315707) (lf 14966734898) (lf 40134926016521)) (node (lf 57727112241161) (lf 123151745187875) (lf 11408998442) (lf 57727112241161)) (node (lf 105565532782744) (lf 7527172385566955733016) (lf 105565532782744) (lf 105565532782744)) (node (lf 102762974708232082422267924) (lf 7527109347266800336942) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 113809185431691) (lf 3309863) (lf 6493893499862860808200) (lf 113809185431691)) (node (lf 33538393350157) (lf 113262784921678) (lf 9002803831672416895012) (lf 33538393350157)) (node (lf 864796144299262110) (lf 6863008537417445982238) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1728667) (lf 1008918473160097844) (lf 1728667) (lf 1728667))) (node (node (lf 46732801155093) (lf 3473751) (lf 9395732492) (lf 46732801155093)) (node (lf 35737416622097) (lf 8264925050528321617936) (lf 1071950177185005610) (lf 35737416622097)) (node (lf 99135754527527676485877828) (lf 783718702192640040) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 8855355991966666555450) (lf 16040927463) (lf 16040927463))) (node (node (lf 1261708) (lf 900803493189935128) (lf 8560054940210190172174) (lf 1261708)) (node (lf 64325524332597) (lf 7822131139562495524888) (lf 64325524332597) (lf 64325524332597)) (node (lf 131405532684431) (lf 1080958476085526572) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192058063) (lf 7822347340931912024140) (lf 132507192058063) (lf 132507192058063)))))) (node (node (node (node (node (lf 548883) (lf 1080995317913796814) (lf 8265096220299510841420) (lf 548883)) (node (lf 10551960982613777399830) (lf 1080971123154092056) (lf 828740400788733966) (lf 10551960982613777399830)) (node (lf 64325524299813) (lf 6346436649659320827928) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781650092016033906830) (lf 8855256905078282829868) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 84122371432583) (lf 8523800687) (lf 12751462462) (lf 84122371432583)) (node (lf 57728185999397) (lf 131954482479156) (lf 97868346441776) (lf 57728185999397)) (node (lf 33539064487963) (lf 900803496814116888) (lf 33539064487963) (lf 33539064487963)) (node (lf 1098997070630109332) (lf 837765196658720814) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 113810124972175) (lf 3195179) (lf 93467615510536) (lf 113810124972175)) (node (lf 11879686315) (lf 1080987068958376032) (lf 8781451909986754379812) (lf 11879686315)) (node (lf 35738356260913) (lf 8855256897381701435422) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321749) (lf 1080977167783411764) (lf 6510321749) (lf 6510321749))) (node (node (lf 117108257235091) (lf 3440987) (lf 6272631652368769122316) (lf 117108257235091)) (node (lf 35737416605713) (lf 864770297587728400) (lf 7674728333653995716650) (lf 35737416605713)) (node (lf 128107132035271) (lf 927833887449972776) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 927843785873408058) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 7158066364012550996100) (lf 16175194289) (lf 1080977168320561230) (lf 7158066364012550996100)) (node (lf 1368227) (lf 783718705078321192) (lf 6789140490831622602772) (lf 1368227)) (node (lf 101717107957911) (lf 7822194189957278826520) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750395921) (lf 7600959372857044434988) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 7379382255801213173892) (lf 3260675) (lf 1004399485335765034) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 900822190994817082) (lf 12348522552) (lf 128105521160359)) (node (lf 1126004372998078618) (lf 1080947481506611224) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023635) (lf 8855364992568851546158) (lf 2023635) (lf 2023635))) (node (node (lf 26939175854093) (lf 3473719) (lf 8560027915313891016712) (lf 26939175854093)) (node (lf 61026184060943) (lf 7379382255796850196496) (lf 9003056033251550101540) (lf 61026184060943)) (node (lf 565315) (lf 864777997927317534) (lf 565315) (lf 565315)) (node (lf 15101313232) (lf 8855274924974350483510) (lf 15101313232) (lf 15101313232))) (node (node (lf 10671546503) (lf 3309929) (lf 7674611223571009454092) (lf 10671546503)) (node (lf 132503030849705) (lf 837748703581650960) (lf 1098975073886765104) (lf 132503030849705)) (node (lf 1663051) (lf 8265006128515753967656) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 8855337980866691924032) (lf 108807751488355205353373736) (lf 108807751488355205353373736)))) (node (node (node (lf 11074117765) (lf 64329148440629) (lf 1004403881100640264) (lf 11074117765)) (node (lf 56628540203047) (lf 1008913530458210348) (lf 936830091722719252) (lf 56628540203047)) (node (lf 1515577) (lf 1008889885857579032) (lf 1515577) (lf 1515577)) (node (lf 132505178579145) (lf 8855392013067104190508) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 13624500363) (lf 3522833) (lf 1004417077924724784) (lf 13624500363)) (node (lf 8560118009301034123400) (lf 954870336271843392) (lf 130855037943876) (lf 8560118009301034123400)) (node (lf 69823350956087) (lf 7379472335485979164702) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288921) (lf 954863182198259764) (lf 6510288921) (lf 6510288921))) (node (node (lf 97316511015053) (lf 3293511) (lf 9002812823478508863496) (lf 97316511015053)) (node (lf 131403519221931) (lf 711647914417700880) (lf 8560090982201348735014) (lf 131403519221931)) (node (lf 8412670172896167502018) (lf 8855392005370522796062) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 918834387998048310) (lf 1990851) (lf 1990851))) (node (node (lf 101715094462601) (lf 3539321) (lf 1098955282677465100) (lf 101715094462601)) (node (lf 8855301943827497320592) (lf 7600977371862391160848) (lf 936853181466918972) (lf 8855301943827497320592)) (node (lf 12249052438445024641036) (lf 7822347321140702724136) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2056427) (lf 954868682172563520) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208351879) (lf 8121131065) (lf 1004407180038225934) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 107214061682734) (lf 96768163708966) (lf 8486322021408760414342)) (node (lf 35737953443865) (lf 8264979098121896673304) (lf 35737953443865) (lf 35737953443865)) (node (lf 942163) (lf 1008901980485484590) (lf 942163) (lf 942163))) (node (node (lf 7527046280383705464964) (lf 3490079) (lf 1044957721847988286) (lf 7527046280383705464964)) (node (lf 8633913990596238000266) (lf 954875284275494988) (lf 7674611236765148987428) (lf 8633913990596238000266)) (node (lf 106115691405471) (lf 819741997224329246) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007699) (lf 1008911876090232884) (lf 1007699) (lf 1007699))) (node (node (lf 3422724115) (lf 3490127) (lf 78074720927756) (lf 3422724115)) (node (lf 131404458745999) (lf 7600833256674315042832) (lf 7674638261661448142890) (lf 131404458745999)) (node (lf 8486430125394151096454) (lf 8855211866882985787432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876165) (lf 864793391090106426) (lf 1876165) (lf 1876165))) (node (node (lf 1269907) (lf 878304191582781456) (lf 6493992582353198022670) (lf 1269907)) (node (lf 31339638579237) (lf 1080943083460100112) (lf 8560226103384309628990) (lf 31339638579237)) (node (lf 100949364644900102929465358) (lf 7600842279266732589100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1876141) (lf 927851482454802504) (lf 1876141) (lf 1876141))))) (node (node (node (node (lf 1204357) (lf 1080995317645164718) (lf 8855446073854818779212) (lf 1204357)) (node (lf 105014032031887) (lf 878296495940796446) (lf 1044913185855340558) (lf 105014032031887)) (node (lf 93091568007182266614972436) (lf 7527028270378879615000) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 62127843434573) (lf 8264979109117012951084) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 110511187370119) (lf 8523817057) (lf 1004399484933111844) (lf 110511187370119)) (node (lf 57727649128457) (lf 13087211572) (lf 107763951239216) (lf 57727649128457)) (node (lf 34638576115755) (lf 918817894920978456) (lf 34638576115755) (lf 34638576115755)) (node (lf 974937) (lf 864786794020339758) (lf 974937) (lf 974937))) (node (node (lf 113811198697611) (lf 3440941) (lf 9127297032) (lf 113811198697611)) (node (lf 97318390243469) (lf 123158389571680) (lf 8560118002699601379364) (lf 97318390243469)) (node (lf 35738222010417) (lf 7379535385880762466334) (lf 35738222010417) (lf 35738222010417)) (node (lf 778319) (lf 1080980466318344244) (lf 778319) (lf 778319))) (node (node (lf 117108257235077) (lf 3408225) (lf 738667308729532428) (lf 117108257235077)) (node (lf 62126769446953) (lf 954842291477315600) (lf 6789203556619568693296) (lf 62126769446953)) (node (lf 114912455598217) (lf 92367030222888) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 954865383637680186) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 2483101701) (lf 16175145137) (lf 1008922872817385556) (lf 2483101701)) (node (lf 29140078370853) (lf 878307491728326696) (lf 7231889370199221420052) (lf 29140078370853)) (node (lf 135802505339063) (lf 774702707247513624) (lf 135802505339063) (lf 135802505339063)) (node (lf 62127843385361) (lf 900814491527741484) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 7379454317793767399556) (lf 3482023) (lf 1071979318270083114) (lf 7379454317793767399556)) (node (lf 128104984289445) (lf 927848738104918074) (lf 127555697705016) (lf 128104984289445)) (node (lf 35738222026805) (lf 756691602306826270) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826967) (lf 954858786567913518) (lf 1826967) (lf 1826967))) (node (node (lf 44533509398543) (lf 3244349) (lf 8560036922513145774088) (lf 44533509398543)) (node (lf 34637770743823) (lf 8855121781696298680336) (lf 7010528451209908797478) (lf 34637770743823)) (node (lf 1663171) (lf 8855337962174994251806) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 8855301946572114755638) (lf 1892581) (lf 1892581))) (node (node (lf 1253401) (lf 3482023) (lf 7010555458514021908492) (lf 1253401)) (node (lf 106114751766697) (lf 7822284257551779889168) (lf 9002839868166017318962) (lf 106114751766697)) (node (lf 13893214411) (lf 7527172394363048755240) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 7822338327135587500096) (lf 132506789388489) (lf 132506789388489)))) (node (node (node (lf 13221798021) (lf 13724904574675183108148) (lf 950349690724188172) (lf 13221798021)) (node (lf 96218610196615) (lf 107213927465004) (lf 93469494558756) (lf 96218610196615)) (node (lf 66524279136309) (lf 7084369463003828371480) (lf 66524279136309) (lf 66524279136309)) (node (lf 132505178579089) (lf 1008900882584829996) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 9731940491) (lf 3277077) (lf 950363987328352312) (lf 9731940491)) (node (lf 58827831894059) (lf 1080971125838446656) (lf 6272640672762163413028) (lf 58827831894059)) (node (lf 34638576148527) (lf 8264916051025648255006) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272277) (lf 100064014286900) (lf 15101272277) (lf 15101272277))) (node (node (lf 114910844559503) (lf 3424585) (lf 882780298319200264) (lf 114910844559503)) (node (lf 105015240155279) (lf 7379454313390888255504) (lf 855775192826740774) (lf 105015240155279)) (node (lf 8412670172895966150788) (lf 1008893186003435550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 8265096208204882935862) (lf 1876069) (lf 1876069))) (node (node (lf 119309428007049) (lf 3359103) (lf 8560226075896518934540) (lf 119309428007049)) (node (lf 32439284441139) (lf 918813497277120528) (lf 936856480001851452) (lf 32439284441139)) (node (lf 112713566560397) (lf 8265096200508301541416) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1008911878103760960) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 7305658333200028598407) (lf 113643491687329514818043960) (lf 14161313828) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 109955995041827) (lf 104464745218086) (lf 31338833174565)) (node (lf 106115288719529) (lf 7379562404179991855128) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728659) (lf 6863008546213539004462) (lf 1728659) (lf 1728659))) (node (node (lf 25840603766799) (lf 3227941) (lf 6493884492663606050824) (lf 25840603766799)) (node (lf 33538393350187) (lf 112163273293900) (lf 6567833613938326896676) (lf 33538393350187)) (node (lf 105015911309487) (lf 918821190502875166) (lf 105015911309487) (lf 105015911309487)) (node (lf 1007643) (lf 918844280247222324) (lf 1007643) (lf 1007643))) (node (node (lf 12013707411) (lf 3424597) (lf 639588116927201292) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 774698308798349328) (lf 801734196187250730) (lf 8781505959783715651726)) (node (lf 40136939708425) (lf 6862972514117985091624) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 7822320309438543102010) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671579275) (lf 1008913528579162128) (lf 6272640660667535507470) (lf 10671579275)) (node (lf 33538661834773) (lf 6346391613663047041048) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858300559) (lf 783720901215895596) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 954873080621727816) (lf 69826572574799) (lf 69826572574799))))) (node (node (node (node (lf 1204359) (lf 62129856913457) (lf 1080976069211586636) (lf 1204359)) (node (lf 999903581552459918) (lf 900827138461597726) (lf 96766955749396) (lf 999903581552459918)) (node (lf 34638307680295) (lf 756688308335345688) (lf 34638307680295) (lf 34638307680295)) (node (lf 44535523123217) (lf 7527136367765052981292) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 110510650499205) (lf 8523620417) (lf 1004407181514620964) (lf 110510650499205)) (node (lf 97318121824421) (lf 927848737836482614) (lf 101167015591986) (lf 97318121824421)) (node (lf 94905178124558541550600218) (lf 927825094578389016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 974871) (lf 8855337970971087274030) (lf 974871) (lf 974871))) (node (node (lf 6420178585566483398790) (lf 3211569) (lf 127552476479496) (lf 6420178585566483398790)) (node (lf 792728653582860428) (lf 131954482593904) (lf 936838887815741476) (lf 792728653582860428)) (node (lf 11806208975238779568176) (lf 8855274911780210950174) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827023) (lf 123153356161076) (lf 1827023) (lf 1827023))) (node (node (lf 3691192343) (lf 3539297) (lf 9002749775282748817420) (lf 3691192343)) (node (lf 91882494582086001678942224) (lf 79173293342736) (lf 9002812845468741419056) (lf 91882494582086001678942224)) (node (lf 128107132035209) (lf 8855256902879259574312) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 1008908579568877626) (lf 66528037642313) (lf 66528037642313)))) (node (node (node (lf 2483200005) (lf 1990771) (lf 116556689244244) (lf 2483200005)) (node (lf 774711505958748292) (lf 954870334661230632) (lf 6789203541226405904404) (lf 774711505958748292)) (node (lf 105015642742935) (lf 783709906099617816) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912858316945) (lf 918828890037256236) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 9597722763) (lf 3293449) (lf 1004403883784994864) (lf 9597722763)) (node (lf 101716705222793) (lf 1080966176089964602) (lf 13959299132) (lf 101716705222793)) (node (lf 1423172670715232300) (lf 7822176178857304195102) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 9076798002143725928598) (lf 1008901982499110958) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 44533509398537) (lf 3547567) (lf 7674611221371986198536) (lf 44533509398537)) (node (lf 61027123585039) (lf 6346391609265000529936) (lf 6789194543922755797030) (lf 61027123585039)) (node (lf 46734412128261) (lf 8265060166213724373022) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 8265042165009354391606) (lf 1876131) (lf 1876131))) (node (node (lf 10330428896601853558792) (lf 3309941) (lf 801717703512834060) (lf 10330428896601853558792)) (node (lf 132503030833297) (lf 864770301748576272) (lf 855785088431390776) (lf 132503030833297)) (node (lf 13893197963) (lf 8855337967672552390696) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461608) (lf 918839885556187200) (lf 1080992019110461608) (lf 1080992019110461608)))) (node (node (node (lf 2617368583) (lf 8523817079) (lf 116007872462860) (lf 2617368583)) (node (lf 127004935774343) (lf 878304193596047406) (lf 11006345252) (lf 127004935774343)) (node (lf 66524279136297) (lf 7822239225953552613400) (lf 66524279136297) (lf 66524279136297)) (node (lf 132506252353681) (lf 94566456688684) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 9731940485) (lf 3424537) (lf 122608297689148) (lf 9731940485)) (node (lf 96218878664843) (lf 107215269642304) (lf 7010510435711887654948) (lf 96218878664843)) (node (lf 69823216705583) (lf 783713200071098398) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101272217) (lf 1008908577555300404) (lf 15101272217) (lf 15101272217))) (node (node (lf 114910844559497) (lf 3391821) (lf 1098953083654209544) (lf 114910844559497)) (node (lf 96218744414351) (lf 8264898028930557345808) (lf 1071947978161750054) (lf 96218744414351)) (node (lf 4899528711) (lf 86869875294238) (lf 4899528711) (lf 4899528711)) (node (lf 7852564549) (lf 8855446061760190873654) (lf 7852564549) (lf 7852564549))) (node (node (lf 7969822186296669536392) (lf 3473791) (lf 101164599672846) (lf 7969822186296669536392)) (node (lf 133603213631667) (lf 927820696531877904) (lf 1044949469739221052) (lf 133603213631667)) (node (lf 13758931085) (lf 8855446054063609479208) (lf 13758931085) (lf 13758931085)) (node (lf 1974507) (lf 7600977402648716738632) (lf 1974507) (lf 1974507)))) (node (node (node (lf 40133852209157) (lf 2056435) (lf 11811938352) (lf 40133852209157)) (node (lf 26940786663433) (lf 112161125400628) (lf 96768432144426) (lf 26940786663433)) (node (lf 105565532897448) (lf 8855301930079440338968) (lf 105565532897448) (lf 105565532897448)) (node (lf 102762974726248130400632900) (lf 819750798149206062) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 81605370723237347941498886) (lf 3162407) (lf 7674476113383164837896) (lf 81605370723237347941498886)) (node (lf 33538124898317) (lf 113257751363619) (lf 7231916400593078714404) (lf 33538124898317)) (node (lf 7084410014100092207262) (lf 1080950779504132126) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1826971) (lf 109959216431156) (lf 1826971) (lf 1826971))) (node (node (lf 46730922074131) (lf 3359063) (lf 93467883945996) (lf 46730922074131)) (node (lf 26941189365801) (lf 7084333429808762830864) (lf 882798990016872490) (lf 26941189365801)) (node (lf 44535120437257) (lf 7600842277067709333544) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 900822188511789114) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403094669) (lf 878288798956634136) (lf 6789167509130851991566) (lf 10403094669)) (node (lf 64324987412501) (lf 7084261376612771282968) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405532717255) (lf 900814488306352172) (lf 131405532717255) (lf 131405532717255)) (node (lf 110621361578709332567834670) (lf 1080973869785677896) (lf 110621361578709332567834670) (lf 110621361578709332567834670))))) (node (node (node (node (lf 1335435) (lf 7584161841) (lf 954876379156611150) (lf 1335435)) (node (lf 319523) (lf 1008913529518686238) (lf 104463537258516) (lf 319523)) (node (lf 93696104703966975552176150) (lf 7084324427007554584600) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750395977) (lf 8855301941074556616748) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 110511187435657) (lf 7584096321) (lf 1004399485067329574) (lf 110511187435657)) (node (lf 101716705222823) (lf 1080971125167358006) (lf 114361155321906) (lf 101716705222823)) (node (lf 138001528610987) (lf 954846692342661144) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777863) (lf 8265060175009817395246) (lf 1777863) (lf 1777863))) (node (node (lf 7600842271574581174406) (lf 3391797) (lf 6493992579054663139336) (lf 7600842271574581174406)) (node (lf 61026184060971) (lf 6346364587667236257808) (lf 8781505953182282924068) (lf 61026184060971)) (node (lf 12953567416) (lf 7527136360068471586846) (lf 12953567416) (lf 12953567416)) (node (lf 12986944728738600517712) (lf 8456699956) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10268893319) (lf 3309923) (lf 6567806579146423091212) (lf 10268893319)) (node (lf 106114751783085) (lf 819734305474789392) (lf 882802288551755824) (lf 106114751783085)) (node (lf 8560226109437932765320) (lf 8855274917277769089064) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820840) (lf 7527172407557188288576) (lf 108807751488355205487820840) (lf 108807751488355205487820840)))) (node (node (node (lf 10000343173) (lf 16443662515) (lf 131949852033136) (lf 10000343173)) (node (lf 1026915284114751620) (lf 927848737165393964) (lf 828743699323617300) (lf 1026915284114751620)) (node (lf 9076653869361651925142) (lf 864774695634239512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353743) (lf 8855364991469339918380) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 10403045515) (lf 3375377) (lf 1004407182319927344) (lf 10403045515)) (node (lf 6789194545579406164104) (lf 107214866989114) (lf 114361960628286) (lf 6789194545579406164104)) (node (lf 35738356244511) (lf 756691607272882206) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901717) (lf 837769590141796404) (lf 8120901717) (lf 8120901717))) (node (node (lf 10035389090457605750796) (lf 3260741) (lf 8560081958509419560968) (lf 10035389090457605750796)) (node (lf 91277957943849737030778894) (lf 7379409277394614468624) (lf 6789203551122010554406) (lf 91277957943849737030778894)) (node (lf 117111747322053) (lf 8855364983772758523934) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 7822338321638029361206) (lf 1892515) (lf 1892515))) (node (node (lf 10330573028832560988168) (lf 3424633) (lf 882782497342455820) (lf 10330573028832560988168)) (node (lf 132504104607889) (lf 8265042144118633463824) (lf 1071957873766400056) (lf 132504104607889)) (node (lf 12249052440094493458500) (lf 8265060171711282511912) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1080992018976014504) (lf 927847084408291392) (lf 1080992018976014504) (lf 1080992018976014504)))) (node (node (node (lf 10134560903) (lf 16577781943) (lf 950360685974847502) (lf 10134560903)) (node (lf 127005875298439) (lf 1080959579020197934) (lf 127554355527716) (lf 127005875298439)) (node (lf 66524816023605) (lf 819738703521300504) (lf 66524816023605) (lf 66524816023605)) (node (lf 8855446076609906966672) (lf 900815587817979950) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 112711552868493) (lf 3359007) (lf 127557509644348) (lf 112711552868493)) (node (lf 129205167055019) (lf 1080973874818842696) (lf 6789167521225479897124) (lf 129205167055019)) (node (lf 69823216672799) (lf 8264925058224903012382) (lf 69823216672799) (lf 69823216672799)) (node (lf 761931) (lf 900825483422728244) (lf 761931) (lf 761931))) (node (node (lf 936845489248256140) (lf 3359055) (lf 9002866866674037407752) (lf 936845489248256140)) (node (lf 131403384971407) (lf 6420241635954756255760) (lf 6789194546121779052586) (lf 131403384971407)) (node (lf 13490512007) (lf 7379472340983537303592) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1080963974583681078) (lf 16443580645) (lf 16443580645))) (node (node (lf 2080595987) (lf 878285499884830736) (lf 114358739402766) (lf 2080595987)) (node (lf 1089971177395601554) (lf 954842294296150032) (lf 1099005860212703292) (lf 1089971177395601554)) (node (lf 61028331806735) (lf 1080956278002286632) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175112397) (lf 918844283200045128) (lf 16175112397) (lf 16175112397)))) (node (node (node (lf 40134926082057) (lf 16846250171) (lf 14966784056) (lf 40134926082057)) (node (lf 31339370061861) (lf 123156241842228) (lf 104465013653546) (lf 31339370061861)) (node (lf 1531963) (lf 7822320290746845429784) (lf 1531963) (lf 1531963)) (node (lf 134704738771093) (lf 7600896323561772761134) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 87420906365063) (lf 3326247) (lf 639585917903945736) (lf 87420906365063)) (node (lf 33538124849165) (lf 1008922877850550356) (lf 6789203550022498926628) (lf 33538124849165)) (node (lf 864796144030826654) (lf 7084369466302363254814) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2056395) (lf 1080976068271767604) (lf 2056395) (lf 2056395))) (node (node (lf 10182981044251920580612) (lf 3490135) (lf 104463000387596) (lf 10182981044251920580612)) (node (lf 62125695688721) (lf 8855220860888101011472) (lf 1098971775351881770) (lf 62125695688721)) (node (lf 99135164195684672269221896) (lf 783718702595293224) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 918836586618650682) (lf 16577798375) (lf 16577798375))) (node (node (lf 10335977612) (lf 900803493190197272) (lf 792711603769704462) (lf 10335977612)) (node (lf 31339638464533) (lf 8264852997332330070040) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297862) (lf 94566053478444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058031) (lf 8265069198701746569292) (lf 132507192058031) (lf 132507192058031)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080995317913796782) (lf 8855392030659290234956) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 107212585238552) (lf 9002839848374808018958) (lf 10551960982613777399822)) (node (lf 64325524299797) (lf 756688303771942936) (lf 64325524299797) (lf 64325524299797)) (node (lf 1712209) (lf 819749698234925100) (lf 1712209) (lf 1712209))) (node (node (lf 92918464454791) (lf 8523735103) (lf 1004393987374891044) (lf 92918464454791)) (node (lf 57727112224777) (lf 8053489699) (lf 101166881374256) (lf 57727112224777)) (node (lf 67624059232307) (lf 7600977376260437671960) (lf 67624059232307) (lf 67624059232307)) (node (lf 1098995421161226388) (lf 7600923345159537033262) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 113811198713999) (lf 3244331) (lf 96766150443016) (lf 113811198713999)) (node (lf 95119232770189) (lf 123156242038880) (lf 9002812838871671652388) (lf 95119232770189)) (node (lf 4362592317) (lf 819742001653530654) (lf 4362592317) (lf 4362592317)) (node (lf 6510321741) (lf 113257751363636) (lf 6510321741) (lf 6510321741))) (node (node (lf 14295408787) (lf 3539291) (lf 6493992581253686394892) (lf 14295408787)) (node (lf 62126769446957) (lf 900799095143563280) (lf 9002893906963499352106) (lf 62126769446957)) (node (lf 114912455614601) (lf 954855485616848936) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 927843786276061242) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1089541) (lf 132507192074417) (lf 1080977168723214414) (lf 1089541)) (node (lf 1400995) (lf 878297596123529256) (lf 738671706776043540) (lf 1400995)) (node (lf 135802102669491) (lf 8264916047727113371672) (lf 135802102669491) (lf 135802102669491)) (node (lf 62127843418129) (lf 7822320301741961707564) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 7379454313395251101828) (lf 3293443) (lf 122606955495466) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 900827140340645946) (lf 104465953177656) (lf 128104447402121)) (node (lf 1126004372998013082) (lf 1080947481909264408) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728663) (lf 927837188803641390) (lf 1728663) (lf 1728663))) (node (node (lf 44531361898509) (lf 3506487) (lf 9002749773083725561864) (lf 44531361898509)) (node (lf 34637770743847) (lf 7526956208386795044880) (lf 6494019617145101828134) (lf 34637770743847)) (node (lf 581699) (lf 864777998329970718) (lf 581699) (lf 581699)) (node (lf 123709958062288) (lf 837769594302578742) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 12282224791) (lf 3342697) (lf 8560054939110678544396) (lf 12282224791)) (node (lf 106114751783057) (lf 7379562399781945344016) (lf 9002866888664269963312) (lf 106114751783057)) (node (lf 5302231115) (lf 8855301938875533361192) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404873) (lf 900825486644019264) (lf 132506789404873) (lf 132506789404873)))) (node (node (node (lf 13221601413) (lf 66528305913909) (lf 116007604027400) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 94568939716652) (lf 1044916484390223892) (lf 88859811120685952419553314)) (node (lf 35737953558581) (lf 1080947480969248792) (lf 35737953558581) (lf 35737953558581)) (node (lf 114912724066449) (lf 954857687056285740) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 1155085) (lf 3391763) (lf 1044951123838697520) (lf 1155085)) (node (lf 8560118009301034107016) (lf 1008911880586788928) (lf 134154378182736) (lf 8560118009301034107016)) (node (lf 35738356146207) (lf 7527046288075924013086) (lf 35738356146207) (lf 35738356146207)) (node (lf 8120901705) (lf 1008906378532012084) (lf 8120901705) (lf 8120901705))) (node (node (lf 114908697059469) (lf 3342663) (lf 828737102253850632) (lf 114908697059469)) (node (lf 105015240155303) (lf 6346436645261274316816) (lf 9002812839971183280166) (lf 105015240155303)) (node (lf 7822338331541218279556) (lf 954849990474891294) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 8855364996966898057270) (lf 1990819) (lf 1990819))) (node (node (lf 101715094446217) (lf 3187075) (lf 7231979437793722482700) (lf 101715094446217)) (node (lf 8855301943827497287824) (lf 8265060158517142978576) (lf 1044939574134423612) (lf 8855301943827497287824)) (node (lf 12249052440094493409292) (lf 8855364989270316662824) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1925323) (lf 954868682575216704) (lf 1925323) (lf 1925323)))) (node (node (node (lf 13355835527) (lf 66528306077753) (lf 950373880114577422) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 102265520603188) (lf 97867675353126) (lf 8486322024707295297670)) (node (lf 66524816023593) (lf 8855274908481676066840) (lf 66524816023593) (lf 66524816023593)) (node (lf 1745107) (lf 1080959575597154350) (lf 1745107) (lf 1745107))) (node (node (lf 1171471) (lf 3522847) (lf 1071979319612260414) (lf 1171471)) (node (lf 8633913991695749628042) (lf 1008918479804039244) (lf 8560054952304818077732) (lf 8633913991695749628042)) (node (lf 106115691372719) (lf 837756396002246686) (lf 106115691372719) (lf 106115691372719)) (node (lf 679963) (lf 1080969471201902644) (lf 679963) (lf 679963))) (node (node (lf 82814444134824463330082835) (lf 3539279) (lf 6051171644292049518604) (lf 82814444134824463330082835)) (node (lf 7010555477762724118670) (lf 7822194185559232315408) (lf 8560081977201117233194) (lf 7010555477762724118670)) (node (lf 1646665) (lf 774711502937882664) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 864793391492759610) (lf 1876133) (lf 1876133))) (node (node (lf 1269899) (lf 878307490117713936) (lf 738668408241160206) (lf 1269899)) (node (lf 31339638579221) (lf 1080943083862753296) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929432590) (lf 7822203208151649861676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1679533) (lf 927851482857455688) (lf 1679533) (lf 1679533))))) (node (node (node (node (lf 1335429) (lf 1076488969238724782) (lf 1008918474770874444) (lf 1335429)) (node (lf 105014031999119) (lf 878297595452440606) (lf 1071934784022216718) (lf 105014031999119)) (node (lf 1499191) (lf 7822176175558769311768) (lf 1499191) (lf 1499191)) (node (lf 44535523155985) (lf 837764096744439852) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 110512261111943) (lf 8523817025) (lf 1004403882979688484) (lf 110512261111943)) (node (lf 57728185999369) (lf 10939777076) (lf 114361021104176) (lf 57728185999369)) (node (lf 32439015923739) (lf 918817895323631640) (lf 32439015923739) (lf 32439015923739)) (node (lf 729111) (lf 864786794422992942) (lf 729111) (lf 729111))) (node (node (lf 96217938911367) (lf 3506477) (lf 104462731952136) (lf 96217938911367)) (node (lf 11879686309) (lf 131949449314339) (lf 9002839860469435924516) (lf 11879686309)) (node (lf 4362575929) (lf 7527109338470707314718) (lf 4362575929) (lf 4362575929)) (node (lf 1040479) (lf 116556286296116) (lf 1040479) (lf 1040479))) (node (node (lf 14295408773) (lf 3440993) (lf 7010501415318493364236) (lf 14295408773)) (node (lf 62125695639569) (lf 1008885487811067920) (lf 801737494722134064) (lf 62125695639569)) (node (lf 128106595131529) (lf 92367432876072) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 954865384040333370) (lf 1908841) (lf 1908841)))) (node (node (node (lf 4630585349) (lf 16174948529) (lf 1008922873220038740) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 900827139132686376) (lf 6567833605142233874452) (lf 88255274414894044227608610)) (node (lf 101717107859607) (lf 783709901536215064) (lf 101717107859607) (lf 101717107859607)) (node (lf 62128917192721) (lf 900814491930394668) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 2885787659) (lf 3514795) (lf 1098994318964588586) (lf 2885787659)) (node (lf 101716168319113) (lf 954870335869190202) (lf 134152767569976) (lf 101716168319113)) (node (lf 35738222026797) (lf 7379454321087469649950) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023623) (lf 954858786970566702) (lf 2023623) (lf 2023623))) (node (node (lf 26939175837705) (lf 3350935) (lf 6494019600652427411464) (lf 26939175837705)) (node (lf 61027123585067) (lf 684626316250775568) (lf 7674611237864660615206) (lf 61027123585067)) (node (lf 1613893) (lf 900806794946347038) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 864791192066850870) (lf 1925349) (lf 1925349))) (node (node (lf 13745439023113) (lf 3391859) (lf 7674638245168773726220) (lf 13745439023113)) (node (lf 132503030833321) (lf 8265006115321614434320) (lf 855781789896507442) (lf 132503030833321)) (node (lf 15772262603) (lf 7600959370658021179432) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 8265060184905422045248) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 1006706695) (lf 16443662549) (lf 1004392886252634124) (lf 1006706695)) (node (lf 127005338443943) (lf 95668450787374) (lf 96768029491236) (lf 127005338443943)) (node (lf 35737953558553) (lf 7379517368183718068248) (lf 35737953558553) (lf 35737953558553)) (node (lf 132506252353737) (lf 1008900882987483180) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 112709673787531) (lf 3293461) (lf 1004407182856798264) (lf 112709673787531)) (node (lf 90068884478223274941366282) (lf 105564055994432) (lf 6494001601647080685604) (lf 90068884478223274941366282)) (node (lf 34638576148511) (lf 8855211861385427648542) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564368585) (lf 900822184887795764) (lf 14564368585) (lf 14564368585))) (node (node (lf 97316510998665) (lf 3457353) (lf 936823494652952584) (lf 97316510998665)) (node (lf 131404458762415) (lf 7527028265980833103888) (lf 882796790993616934) (lf 131404458762415)) (node (lf 1630279) (lf 1008893186406088734) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 8855392018564662329398) (lf 7852597349) (lf 7852597349))) (node (node (lf 828746454143238280) (lf 3383707) (lf 90169483231246) (lf 828746454143238280)) (node (lf 92487031319405306755432466) (lf 8265069165716397735952) (lf 1044942872669356092) (lf 92487031319405306755432466)) (node (lf 13758980237) (lf 8855392010868080934952) (lf 13758980237) (lf 13758980237)) (node (lf 16040943787) (lf 1080969471739166784) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1122313) (lf 2056315) (lf 14966620196) (lf 1122313)) (node (lf 22542605918217) (lf 109962102112308) (lf 127554489745446) (lf 22542605918217)) (node (lf 106115288719513) (lf 7527136356769936703512) (lf 106115288719513) (lf 106115288719513)) (node (lf 1744981) (lf 8264961095818015064110) (lf 1744981) (lf 1744981))) (node (node (lf 43432789811215) (lf 3260709) (lf 630578718649188360) (lf 43432789811215)) (node (lf 26941055131661) (lf 954876383787122766) (lf 6789194542823244169252) (lf 26941055131661)) (node (lf 105015911309471) (lf 927828389891833886) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608356753915930) (lf 954873077803057204) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 12013723795) (lf 3473749) (lf 7674485122781442850828) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 774698309201002512) (lf 828755793951522858) (lf 8781505959783715618958)) (node (lf 57729796874311) (lf 7084333443002902364200) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 8265042167208377647162) (lf 1892455) (lf 1892455))) (node (node (lf 12550660251) (lf 1080971122617221136) (lf 747675607495917582) (lf 12550660251)) (node (lf 64325524299827) (lf 711652307498156056) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405666967751) (lf 783720901618548780) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574767) (lf 8855446071655795523656) (lf 69826572574767) (lf 69826572574767))))) (node (node (node (node (lf 1335431) (lf 7584211025) (lf 112158642733132) (lf 1335431)) (node (lf 999903581552427150) (lf 918841536971112478) (lf 97866467393556) (lf 999903581552427150)) (node (lf 93694038668630720082395158) (lf 756688308737998872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192783) (lf 7600923344060025405484) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 110511187370117) (lf 8121098337) (lf 950373881590972452) (lf 110511187370117)) (node (lf 101716168335525) (lf 1008906383028650038) (lf 11945869362) (lf 101716168335525)) (node (lf 94905178124557991190806554) (lf 8265096191712208519192) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038938879508502) (lf 900815591039369262) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 7600770206283894702214) (lf 3244337) (lf 130851011411976) (lf 7600770206283894702214)) (node (lf 1433647) (lf 10939777144) (lf 1044925280483246116) (lf 1433647)) (node (lf 106115691389105) (lf 837756400163045406) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826975) (lf 123153758814260) (lf 1826975) (lf 1826975))) (node (node (lf 3691241495) (lf 3162467) (lf 6789149493632830849036) (lf 3691241495)) (node (lf 91882494649641645491159056) (lf 7822239221555506102288) (lf 828759092486406192) (lf 91882494649641645491159056)) (node (lf 128107668906121) (lf 819747499211669544) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 1080966173204283450) (lf 66528037642281) (lf 66528037642281)))) (node (node (node (lf 4630683653) (lf 7852679219) (lf 1080987063925211232) (lf 4630683653)) (node (lf 1026915284316102818) (lf 1008913530189774888) (lf 801722101559345172) (lf 1026915284316102818)) (node (lf 135802505322663) (lf 783709906502271000) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085573321) (lf 918828890439909420) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 10403029131) (lf 3391755) (lf 116010288382000) (lf 10403029131)) (node (lf 128105521225897) (lf 1080971125435793466) (lf 15570108476) (lf 128105521225897)) (node (lf 1564735) (lf 8264898036627138740254) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 1080959576134516782) (lf 1777753) (lf 1777753))) (node (node (lf 10035244958226898321416) (lf 3178821) (lf 8781415865796572561416) (lf 10035244958226898321416)) (node (lf 91276186993368266130636814) (lf 711647909451644944) (lf 792724797909237798) (lf 91276186993368266130636814)) (node (lf 97926681079912863791333380) (lf 8855355976573503766558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 8855337975369133785142) (lf 1925351) (lf 1925351))) (node (node (lf 10330573011789929414664) (lf 3252619) (lf 828739301277106188) (lf 10330573011789929414664)) (node (lf 106114751733905) (lf 7527172381168909221904) (lf 882806686598266936) (lf 106114751733905)) (node (lf 8634004080183119200394) (lf 900812292504485928) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855486620552901755048) (lf 7822347334334842257472) (lf 8855486620552901755048) (lf 8855486620552901755048)))) (node (node (node (lf 4764852231) (lf 8121147447) (lf 122604942229516) (lf 4764852231)) (node (lf 100617059360903) (lf 927848737299611694) (lf 104464611000356) (lf 100617059360903)) (node (lf 66524279136281) (lf 8264961083723387158552) (lf 66524279136281) (lf 66524279136281)) (node (lf 8855446076609906966728) (lf 819750793317351470) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 112709673787525) (lf 3473689) (lf 116011630624828) (lf 112709673787525)) (node (lf 102815948431499) (lf 918844288233209928) (lf 8560036937906308562980) (lf 102815948431499)) (node (lf 69823216705567) (lf 6715398556030482104350) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564270233) (lf 1080966172666970164) (lf 14564270233) (lf 14564270233))) (node (node (lf 792713258540826760) (lf 3440973) (lf 7231979435594699227144) (lf 792713258540826760)) (node (lf 131403384971431) (lf 8855193839290336739344) (lf 1098969576328626214) (lf 131403384971431)) (node (lf 98531217785703672605851654) (lf 6420241649148895789096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 1008906380142968886) (lf 7852564517) (lf 7852564517))) (node (node (lf 972878684850667656) (lf 3506559) (lf 9529950222) (lf 972878684850667656)) (node (lf 133603213598867) (lf 8265096187314162008080) (lf 1071971067906097212) (lf 133603213598867)) (node (lf 936861435992506508) (lf 1008898683561574440) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1925325) (lf 7822338331533634011208) (lf 1925325) (lf 1925325)))) (node (node (node (lf 22541666230281) (lf 2056427) (lf 14966718512) (lf 22541666230281)) (node (lf 57727649128487) (lf 113260637044788) (lf 97867943788586) (lf 57727649128487)) (node (lf 105565532897432) (lf 864774699392434200) (lf 105565532897432) (lf 105565532897432)) (node (lf 102762089264516544363790356) (lf 7084387489496965791790) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 87420906365067) (lf 3211559) (lf 78074452492296) (lf 87420906365067)) (node (lf 33538393350181) (lf 113257751363651) (lf 7674638258362913259556) (lf 33538393350181)) (node (lf 864796144299327662) (lf 86869472083998) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1728715) (lf 109959619084340) (lf 1728715) (lf 1728715))) (node (node (lf 46732801122323) (lf 3408215) (lf 96766418878476) (lf 46732801122323)) (node (lf 26941189365777) (lf 7527055287578597376016) (lf 936842186350624810) (lf 26941189365777)) (node (lf 57729259970569) (lf 8264925063722461151272) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 7822338323837052616762) (lf 7449927719) (lf 7449927719))) (node (node (lf 10335977612) (lf 878304192119652376) (lf 765690006005432334) (lf 10335977612)) (node (lf 33538930286629) (lf 7379409281792660979736) (lf 33538930286629) (lf 33538930286629)) (node (lf 113813078204559) (lf 954857684640104492) (lf 113813078204559) (lf 113813078204559)) (node (lf 110620845065368920025317422) (lf 1080973870188331080) (lf 110620845065368920025317422) (lf 110620845065368920025317422))))) (node (node (node (node (lf 1597579) (lf 7583965233) (lf 8855446074954330406990) (lf 1597579)) (node (lf 352291) (lf 1080971123556745246) (lf 134150351650836) (lf 352291)) (node (lf 93696104730989123407757334) (lf 7379472332187444281368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843418185) (lf 864785694508711980) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 110512261177481) (lf 1729448235124916288) (lf 1004403883113906214) (lf 110512261177481)) (node (lf 97318121824393) (lf 107214598504502) (lf 127555295051826) (lf 97318121824393)) (node (lf 138001260109995) (lf 8855446045267516456984) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023641) (lf 8855355985369596788782) (lf 2023641) (lf 2023641))) (node (node (lf 7600842271574514024582) (lf 3359031) (lf 6567779555349635563528) (lf 7600842271574514024582)) (node (lf 26941189316623) (lf 684626311687372816) (lf 7674728330355460833316) (lf 26941189316623)) (node (lf 12953567408) (lf 7600923336363444011038) (lf 12953567408) (lf 12953567408)) (node (lf 123709958062288) (lf 7084387493895012302902) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 12282175639) (lf 3342691) (lf 6789167508031340363788) (lf 12282175639)) (node (lf 132503030849709) (lf 7379535378184181071888) (lf 936845484885508144) (lf 132503030849709)) (node (lf 8560262138234951729288) (lf 837761897721184296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 7600959383852160712768) (lf 108807456308923179341512744) (lf 108807456308923179341512744)))) (node (node (node (lf 11074084997) (lf 16846315699) (lf 1004392885984198664) (lf 11074084997)) (node (lf 1368103) (lf 1008900880973791267) (lf 9002839851673342902292) (lf 1368103)) (node (lf 9076626847213796245654) (lf 900803493190074392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085573265) (lf 927836089292013612) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 11476787339) (lf 3408145) (lf 950367285326413872) (lf 11476787339)) (node (lf 8560118009301034123428) (lf 900827140743299136) (lf 127556100358206) (lf 8560118009301034123428)) (node (lf 69823350956091) (lf 6420241643651337650206) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973385241) (lf 864791188308672564) (lf 5973385241) (lf 5973385241))) (node (node (lf 10035389090457605750792) (lf 3293509) (lf 6789203534629336137736) (lf 10035389090457605750792)) (node (lf 97318524510375) (lf 7822131135164449013776) (lf 801731997163995174) (lf 97318524510375)) (node (lf 125908377215173) (lf 927828392710619166) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 8265060179407863906358) (lf 1990891) (lf 1990891))) (node (node (lf 10330573028832560971784) (lf 3449251) (lf 936825693676208140) (lf 10330573028832560971784)) (node (lf 7084346957107568115856) (lf 8855337954478412857360) (lf 1098979471933276216) (lf 7084346957107568115856)) (node (lf 100344237589254090412032012) (lf 8855355982071061905448) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 927847084810944576) (lf 1925227) (lf 1925227)))) (node (node (node (lf 11208302727) (lf 135805928259766) (lf 116008006680590) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 95668451344430) (lf 130852890460196) (lf 6715398561535624495238)) (node (lf 31339638497305) (lf 7379535382582227583000) (lf 31339638497305) (lf 31339638497305)) (node (lf 8855446076609906933904) (lf 918829986595897390) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 11610988677) (lf 3408159) (lf 127558314950716) (lf 11610988677)) (node (lf 6862972516324592599178) (lf 109964249989192) (lf 765702100633337892) (lf 6862972516324592599178)) (node (lf 69823216607263) (lf 8855220868584682405918) (lf 69823216607263) (lf 69823216607263)) (node (lf 761883) (lf 918839882200645684) (lf 761883) (lf 761883))) (node (node (lf 936845489248256136) (lf 3408207) (lf 7674728314962298044424) (lf 936845489248256136)) (node (lf 105015105872015) (lf 7084324422609508073488) (lf 792726996932493354) (lf 105015105872015)) (node (lf 15503843527) (lf 7600833269868454576168) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 100064014827574) (lf 15638241477) (lf 15638241477))) (node (node (lf 2080595979) (lf 878288798419763216) (lf 127552879132686) (lf 2080595979)) (node (lf 1089973376418857106) (lf 8855446040869469945872) (lf 1099009158747635772) (lf 1089973376418857106)) (node (lf 61028197523471) (lf 92367433433128) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974477) (lf 918844283602698312) (lf 1974477) (lf 1974477)))) (node (node (node (lf 79790579942186610048679940) (lf 2056437) (lf 1728572) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 123151745310772) (lf 114360618450986) (lf 26940786647049)) (node (lf 34638710399027) (lf 8265042148516679974936) (lf 34638710399027) (lf 34638710399027)) (node (lf 134704470204565) (lf 8264979110216524578862) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 96216999387271) (lf 3424553) (lf 666607515668217864) (lf 96216999387271)) (node (lf 11068316686594672508940) (lf 1080980471888609364) (lf 801730897652367396) (lf 11068316686594672508940)) (node (lf 860289795624386718) (lf 7379517371482252951582) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1663131) (lf 112158239719476) (lf 1663131) (lf 1663131))) (node (node (lf 10182981059645083369476) (lf 3539287) (lf 107761535320076) (lf 10182981059645083369476)) (node (lf 35737416605737) (lf 783705508053106704) (lf 7231979454286396899370) (lf 35737416605737)) (node (lf 99135754527527676485877768) (lf 864783491727261736) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 918836587021303866) (lf 15638257863) (lf 15638257863))) (node (node (lf 1212556) (lf 918841536568459288) (lf 7674638246268285353998) (lf 1212556)) (node (lf 64325255864357) (lf 8855148807692109463576) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191291231262545068174) (lf 94566456131628) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191861423) (lf 8855365009061525962828) (lf 132507191861423) (lf 132507191861423)))))))
set_option maxRecDepth 524288 in
private def p35905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222c6b295458caa1c92a9ec87b2a79550e2708518aa83078ca85553f8cd61c0aa9ec4ed094a129c1ea9502aa774fb40125539819a07eaa9bc6410c0554d63ea874aaa6701e40db552f8e2e54baa98c6c10c561c72a97c4e527f1239e49a88e6aa5b4a9495d83ff24a954ae0a581d6aa531c04440552791c2106c491c9bf124554964c788d5937e2352a91c879110154360ca84cf2a412376a8688dcaa431b1438581e129f20812a8fc331274554763338684aa3714f4340551981b6545e31a85ad0bad1436953850d251554560b981b8aa27199c3404991932626421ecc16d07b153e625181b8815b064ca7c40ab81560024056551180f215f29d7c3cd275d543e225841aaa1b273c4c5550b8e2e13a40d382129973069465c550983da03dc108496b88b625aaa78c6bf0cc653c2494c935125125ae33186bf032605ec0dc88d111a6273c4e588dd12d6081436f8678939b273c4e65507831607e2a82c1bd07f206daa81c2dd0e9513be27781a727f1540612c8442a9ff06240c18024a9fb1c4c39154fb8ab21682a7cc711097a0784102440b879a102aa7bc58129eb25aca79c9cb129525b64df896ca9e319e40dc94ef92d6272c46954ed81de04fa472c99311c953ae037813e926323744e789308e431c4c39054e98d8a1c72118c0390461539e3678682a9cb14f434154e388d21b2c0de48f5810223d44e388b2a9c31e2c3c486b4a9bf530c41e80230e9552ae112878b295553763a1873700be098a46cc99311b1536e3ad87e8a9b3221c40987f4a9af1f2405c830b05c953463c094d0a9ab1e1c40354d381861c0aa58c229296151be3c387cf28de099aa42c7c9290953460328266a99f20b43ad878105421ed2a4dc229293553363e0833101620b3aa65c22907b123b61a487810542527a25ac4b511d9532608a80630d69531e3bd8806a98302fca6054c58ec62202a61c229107a0f7249fc989127d53061a182e2a933526447454bf8b9e1c0aa5ec55b0b4117362e68702a9771df43a554b98aba0092a5bc5250ce614e2a5ac229002a0f72a59c2290e6e1cfc133801507c152c6009801b04ce1ce41f054af8d9e1ad2a56c75b0f6952ae0358264a847012ca1149a3922e26dc4d154a983e607c401254a790f212a2a52c73f100d22864508006a7d70c24a4b49b5841e045246dd491072d153629485d50a9914ee29287550ce614ea458c22327d522a645888da909b21340bf88a91369528e111876704755286294854c9367149429d884d127a24b64d489b2914701141898234896b228c49684b4a93f0194131549d8ed608de1118236a8bb088ca2e549b82da519aa4cc9c711e951c61118767061208da4cfc223009a1db411d48f9914623e2485c22328e122ae485872b1156267aa4bc223001651c2a4ac7c50f8e1c0aa49c393292323d44e38912a91f14b4381548d8e96009412e874b004a2174a45c1a9088108f6111876b107a08f400683dc920b27244825489852a520aa43c0090016098c39b82e2a90b0cfc1705483861e5192a40c8c902fd51fe3e482e2a8fb07a4252547b844608f2a3cc529009a1db42a448cf8a5201343b6854a915322a4467547784461d8411b4903938e240aa3ac30f28e7088c02494718ece08f2a37c01305c551b600a855d03221b5c2d0546ba83a07f2a34c6cf0d0924ee4db893aa8cf20f41ef546584461d9c11b4235844608d2a31c223009a1db411c5461936e23b2a2fc7d3018a0b92a2ec76b107a0f7c006823ca8b7241c3e0899b9146266c39547218d9a1c82a2cc21f00aa0ca41245457917a51564e788dca8a707a443c84a6823b1a5c47089bf12f1046e08d8013023951466a88be501de4092a27c22903ca07a41ef544d9fea2f9403c8ca4a8972e4c62480791de9512602887750491511e6b387991c5951167d38c8308b63bd2a21c75b0f65510634d869903ce50fe0628702a87b1d2c3fd87e8a8771a6c34c80bd01821c0aa1cc0bf0f920b9a4e0c7870f86203a457c3b501b205723dec7bd195e34bc3cb8d2c915b27044e188ad115e253c46c857f0d2606eaa1bc9ad129d50d638986d30ca21c8265cc0fd28591ef63de8cbb0f2a32e23dec7990f3635423ddc7bd0e5a1eeaa19c7130cce1b3435a543184ee09ac892542f8e2618cc2d685fea85b078c108542b8e2a503aa14c21d0436087c96654278f9a2012a12c4a910f721f443d874a8b4707b4012459d8b461a742ce54238a5219fc3b4854ca8431d3c43187a08f9b1f343e58702a83f1b5c0ea541d83ca079c01247a58dae075a3d1c9cb12d51ca63d287290f45506e2d385bea83316d43024965915e2592a0bc6d30e2618dc38f54158e2a15642d686310bfd504e43c941185a6129aa07c5590c0550362ac87130c6e17faa05c7130c861c7a406c7cf05cd202e40687371015502638886cb032611a41049407837a128e46e89cf11a1076616f82e303d21f443e98702839f076435081ce8943128c38084a0a80b0d8c13354038eba1ecaa00c7370e5a4ffe06d80d90fd14ff63eb87e30e954fee3ec87e50e954fe60f78212a7ef0f3420d46db8142167a344c6630d121b6c33c53f583c6084a9f9c6230c4a2f929f8d3f327e23cbc2258ee8a7e731dc62d844718914fc622d844f1d954fbe0cb8204a7db02dc05d8702a7d7012411e53e982da0f729f3c21b0461) (ReplayFast.packedGroup 6 0x537a4d6c77129b126ae20395a086ff0dfcaa349a98e2a54da4d3c70b2a6108c63ac8230933b0894a424999844e51ba4cbc2752861264e13d94489313089ca4342078e22081a4c3c22528090f4611083d0879f08841e74249843a0922123c21d048d0b3e10f82ce85a3087c16845378a4a14da29cc5250a7119ee331867a845f086c11745e38e1a178a33cc6630cf119d6331867484171c4410542038e22080a104c7110411222638788888bcf1c342f345e18e1a17822f2c70d0bc908ce10d82329287264c4a1497d939225f24c2c9c9136124e64e489389197272446548eb939223aa059c9ad016525664d68958918726b44614901935a24024a2c9bf128923fe4df88fe92f326fc4de4839939620e24bbc9cb12ed059e4e58166914b272c45249559396255248ec9cb123924be4e78978916f24bc45b4983925e26aa4c0c92f134d250649789409173262445c48bb931222ea45ac989116923364d488cc8e57271c3954557938e155a450c9c7114120e64d788388e57265c395497f933a1caa4bec9990e551bbe4c386ee92f72614377497993021bba4bbc9830ddd1a5e4bd8696928f25fc34b494592f21a5a4a1c97d0d2d231e4bb86968aaf250c2ab48b9928a155a45bc9470aad059e4638166816722e405948a5916e02ca003c8a5000d57460cb82058e220812ae7c6c50e3b1c2c38e55cd80360f7a0b7c83d02de10941ee55cb83c657260cd8212822718e408943d984520f62a73c66729cd14ee01b853aa9a30894a6854cd843e5332a60c2272981527e112949e99731c5c65c542d8e2e50b2a1cc2272871519e1149466a8331c54a0c480d844e203211dc2230475151629485448a9714a42a541718cda05c211cc22304710996112826484cf089413342df844e0b7a392c7130e49098e112826284c30894130425f844a097a343c6670d0d1a0e33386828b6f14b42db45478a52151a2a4c5290a9117fe38a85fe8e4f1c4c39345658a561592173c22705cd0b8611382e085cb089c17242e3844e0b8a300c7150c0117f638a85fc8c071c5430146058e2a18121efc22907bd0f8611483e087bb08a41ee43db84520f6a9f4c22927d1085e38b8216a7eb1c5c9fa42118e2e08429fcc71727f1084e38b8212842b1c5c10a54d7844e535a476c22511d9517e113945ea8171b4ca0555c781aa0334ae2c02529fe38860cc81d09c3b387c70e888b1c41570e02085d6ab83036c0fd42198e2e0862adfc70529e156f60f084b72b1556ee2ad86b4ab731c5c65c80cd028600940d0942cab6f036c0fb55b584061bac2f155b3802a0642ad8c19529d15496340857ca9d31b1438581bd2a4a53a2a90c1932a4156be01d80a2ab5b1ce43da4d5d8cce21446ae4e1b82f656226afce1b1abe387aad5c0d5031e07daad4c1f903f6063c0c395a4ab4f1df43dc55a5819a0092ad1c7150ab21ad2ad0c40108124c22acfc92b11bd542638b9508ab3b0654a78559b896e1292accc551283615f4a79d4f312a9565ea7a857a929f26b4348894f0afd5656ab1886cab2703dc07e8024ab231bbc4a489cf1301563e329809d03a2563635885a0ab171c440c98204ab0f05cc0da558191aa06f2a9ad5812b0e39526b2c87710ea1d2a4a6c9bf1299358e3ed953482271ffc08949b7936e358c72649b79136359248cc9b71231561603d9584a9cb1e3c436540f818e170a340c95d1291044e38b811281af035c01241138226503a33bc6630ced14fe34094e50a7e1fa2ac4c84729e1561e44c8e52ab0b359c09f894d137e2302ac0c88f2b01560e3cb879b1c5556064498e50aaff15442bf557d92ba22f2abdc5310af555e64708923083d246e48d88a7800e262445355778eb61d2aabac19303711a163338684aae70274329815eaae301dc0de53ef8e2213749f7556f8e2213649f7556d8d6207424b8d43711ad24d64c98970918b24d4462556b836a2354460495d939e2572aa3c38d07162daaa3fc07700f6307a0dfc22728fd06d60df868f0369546e26d8d5aa9cb199ca8d4d698cce53926b3c79b0d8e01ec2a886150afd35964478e4e9ac7225472a4d618e061f543ef85b69abf22347104d5d8a7e1a026adc241083d356631c942a922326b44884d5791a206e2357c6b10d5e10f2655c3a90a3530162d68702968f06140124723818e04e221dcd5b1ab255046558d630e26359c39186b70da61b3436a87251aba35846028663032610ec28e8d69088a21546af443b9ab2356c2738d5709d232ac6b48d630e26359caa3888b168e359407687230e3e1b543928d5d0156301431e8079023643da21cc4390d6610eaaa8c19329e1358eaa88d62aad3062cab3c19f0da2074a277c71709dd555e3899556aacb02743d255458e265512ab1c7a31375558604880850049557e1de8522a8d3199ca34555d8836124c490892b939624aaaadc6630a6219d2aacc03b01c9247e4e7891eaaaf1b543915555834a02d40124d599ace356442b95511ac61c4c39287230d6e1b4c36686d51aba35846028663032a115c6b48d5f8e26359c387954711162d1c6b280790c7a06f46af88d12aa715444bac9cf12ea1a5aaa8cd67111a35a2aa4c3cb08351a1636886849ab7359caa48d5a8e3f1c4c32786d30e3d553e1f59252aa9b27544b1c9ad12c5552e03c81bca7ef215c22693f6aa93223c6b455479ace)) (q (ReplayFast.packedGroup 6 0x5c2401180212e1a5c3c07295b909fd5c3e44088410fc25c3ab86c6c305821e3cb8680d90fc25c44b2a886d1e9e316434a94f0ae2326ec4e187a3132219e438e90070c4a2f62b87cca71eba5674819570d81ca5c2e0af810509fd5c26189947aae0f0f3494b9277091612244974f799ef25c1438485c518ca315c9338c30ae0b5c1464b4f799ef23cfc74e9267879a4a1493b831924cd5c163658f4d1f125bd40ca96ba8b8b1b2c33c94f112de25cc3d18695032a256445489bb10da3cfc2e281b50f1e15dc037859d1e695c0eb7b963511021d8c429873f2de62104b7e96ff1e163bec7638c452e031c24ace56ff911a3c443828c4b29e2065476656fd98923b2c7878f15032a56fab7cd6f92df7225c4468f1aadf33c4c4458f16adef1c5c27f56f5992e3d340ca93f6ade71c4c39287032c6a16dcb78c5ed285a13fab77c7092be95bb60ca81b8adab4aecb6a92a2add71e54acb46778a6219dab74c85510ae3d4ab73c85510ae3172b72c85510ae3d62b5bc0ef2d6d5b2e23696cb03d2548c43c84a52dc720f49f456e180160b8ab6fc8472b395b764239668adaf21e4b6b56db8326341ab65c47309c65b2ab6cc5312c995b5eb6684a8adab0fac93056d3880a4942b67d6cf252d5b4631e8724ad9f0fcc92a56cd861606fab65c1e903f6010c0c8816d2d9621e418584a8ad9707a40fd8043032205b400d8879037e12a2b64c6bf2d8f21640ca81b911a2515448f89cd0412107c1998888ad8b138ca084213842607ec0d096c380860642b60c92913b15afe3248724ad7b13449fb56bb924e23640dc56b9920a2452b5bd16521ee04bc8e856b58ab218e42d056b38a82063ca7356b191ba59eab57c88d16d95ab63c08266ad5719340ad56a9abfe128c70956a780160292b52c4e70a355a8e35d95f4ad431544b16569f86fa04fab4ec7cf06ae0b8ab4dc82f0e4d5a66b0d85e6ad2f1f7c7184cab89ce32aaa82c1b72a0a06f41f38492ad2b30b44468c2aaae311acab856939c6e223471a56919bda5a3e4468deead1b02e4171568b88965a261e681b90836247c468568780be56bab42d3e907ba07f400d800d01c95a0e1dc851aad0315ac436567f89be59cab3ec3a909c6146ab3dc7050e3959e61d080aaacef0df4076813ea917092ca45843907a60092b3ac4d92ce703b41045671899e07844c5966fa8aa5742b36c88b1c9d59ae2698206acd3064c0bd844b037253c446886df28aa4fbab33c7672ccb0114a3d566384960afab30c2c5011e026401247af8f561ebc3a5565f9bfa59764468dfeacb70e8428d46eb81de1bac2f2565985ba129ab1cc1e12c715126a248c250d8a390aa24c6bf0d72309a6afc077289125064a088f296bf357caab8b5eacaf1d942a4565590ae113443641ed83da042c10855fd81de57f2b29c6752ca357cc2e3564f8012045ab26c709283657cc33a4e159c2a080aaefc6630e22065c9f788df2bbe2382b25c7690a8959263ef87db0a91591e2ac85fcac8b06740e856438d3e1acc0e8564181de081ab1fc5512a3558f6080802484331d942a5410f84320426084810f0049261e0328986ac7750740fc49cb8aa2272aaecc5730aee444aae2c8dd0e39387e04d81ce9c3b066ca848cb929fd386642095229c2f1db4a504e158d26178a709c4cf03c257426f9c19d2b891bae3758202983b1f0c3f44b5fabb22d7c60e963b1c3a357c38f8e1f1c2653f439280790d9a181c3248e191c2a1c246f98e16a8db14f4a36563b983a1b2c70f54f78a621c24a7b8676ac73135cac55637908219e2b1ad4bf03f558ce0ca844b037558c60238548ac5f20fc9f4562d832603bc0db960591aa5812b15c111285956d605a80e49c2f192431e8e151c2e14c42a895b50ce958a63d18678ac4f154407796272c095686ad08678ac4f25342bf56258da653f2b11c69303795886129885d0f19587e0f488792c2d587602d80a4939703bc4e5561b92c6238ab0cc17b29e1585e44087030ec61f1c3f456158ba60392b09d4ef0369584616d84a6ac1f4fb4072560d8d2e50dc2bf560b83de0862b04c03d0149581e2c094f50ce9581647089611395580e349857cac0300ec072801301491f363e685f90b6d57fe0ca8457037957f62a885e2abf71e744be89a0834706a40d155f98d3a1c9aafbc76529411786aa685e0abeb14c433b85bd2be725644b755f1923e4fdaaf7c23f0581579e65c8147019a0354af355978e1214c4acb8676abb357646af86551c3957b640c85e0abd71b34a7e55e981aa07faa79c57b29e616f2af3d42d2bcb068401255e38d4250b2af0c94513a62222aefc7a3128a15b433b55dd8ed21522aedc5ad0bf957663928d5eabaf169c2f155d58dd6178aae9c1e903f156d6a7a857c92ff0f3494e48a7914e25fa45cc8b912fd56c63698726ab4353bc0db548b84a2522aac7c7950b01561645088c8aa8f21ac2c05537809a1db4a3d553190f21292a8dc5a70bc137ce4238df2a9bf012c2a454d9a9de19daa43c7ed0bc152163af8544a8df2724419546d8ab21662a24c4532b6150f601e80410d0550c60d4940580c21ad20d1c1a30049273e2de85e112ba254a4e5c70d2b6914fe333853e93931f0ca1e49c78c2a56124d9c755136522b636488ac937f0024a3641d9844e07624dec6d72b1d26c642c951a92d71c444b549af8452) (q (ReplayFast.packedGroup 6 0x7940fd866d0046008438a822f09d612dc23696cb07b205cc222878f054a1d6c47888810e06210442994d72c6a15342d2873906d61ecc2fa859b25371adc477929b1eef4b8c7bb8f8d193654846a352e3a54240ec650902d2cd2353294dc8ef2536220442084b7088a4b8c95097052caa1c24ab18678a5c712dc222925ea53712dc222925f122b4044445900c91e31bf46b288030c0117a623985f103220794336802300421c5411785170bd2200c2f583610e060b043ad8d648bd3181c23985f1032207940fd80c702d219b438a822f09d60c5c28b846d2d960f640b982690bd218142d286fd0b5a2204a11884129ae1d8c1b58853047e0a9441d86b50d6e23c448a913926023c044458efca2733c344458f10922b3c3c9808efe91e3181c25b844511e2497cb8048f183ca07ec38a866d2c2e036417488811082181c0638517096e111428092e311e224549808f8d205a0f3431b8feb25364a7c2bb9108922b402464690172cd234e2478c1e503f6031c982935b11e20f347bf888b1ef523c642b84191242247c48e87a31372103433d9655043600e43ac823111e223ac49f89150a6e1e542bb839322714d6e805888b200d4c1630393012e0a18dc8a1d2eb11163fb4b698bdd193a1e5403c9142a5d72f6464c8f8b1fd201e41e69108a5c7181c950863725c64bac98093039e9e222c7a953018e12170caf98678a5d73d044458f44a5c73ce47a896ef1e854a864968f568bd3181c23985f1032207940fd866d0e2a11b4b6583d902e61a742a785590bd253f4381887f0ba65b3c38d8ef11e263c2c78a8c451df61b24b75525f911a225c7cc8ca72a42354a8bccf271a0e548462d4f799f2e22447cd4f3da892391c72a8cd12cd230aa496cf5911163d52477c2cd0e375be478e88911e3117c61178517007a010c02481fb0dfe1c04440876310a61ce42f8835306b60d6416086010c0a1614a0145f188e6010c0fd870111021d8c429883b0e7e1ce442086ff0df60034236822f09d600240d58049009600f438a85172d960f640b98445062a1fa42eb95190c6618c436c87b30d6a17c42f788ef0e36145c79e929722f24a6c94292a1253e442417d892c9e7b145c79e9173239e495492f924f024a20642418ba29e7b0fac8bd92b325124ae495b910d05f224b640c85771c5523be38d88e9a4ee49ec1f5924c8e57225c6a9471b859a5bfcb7e42cd9e2e3c4c4458f14845f5b2c236822f008607ec0f184fe845f145c239846d2d960f6428082690322005400d8021004607940b481fb0e3621d443b82e709fe084443f92671e7a1cb4b78811927e63de4b6784b50a9a4bac166872b249a1d541348039046623bc496927b045e0ba417b80e526b6174c41b87252df2212a395d2e326ea4d8c3ab82f7045d0b3613482cd11d21d5c39592b291d34c4c2419300859b1d5416684830e564bb49818f131cce1c9418e85f326091cae178822e859b1d543b7872b271e4bc441b8039059a08ca395c76f0e5623a49be881d10324c5c3bd9318a6fb3c4c7338725063a17cc98c48e9843e0bac118472b859a20dc94b42cd91de24b447487550a4a087c395884b059a39ac4458e66a5d709a495192eb09064aea975d37d26d64bac9c382f70eb208ba25aced91db6222c76b422f896a08ba981c81d10324c0c3bd9304ad9f5b3cb6a56d39ea60f347c74f7988e6064400d81e503f611b428b80150042008c38d88752d9621dc27f81690422499c79e96f127e605cc2228f792df6225c4468f5d2066329c0ca88472b7d4fce3ef87e101c93de623684730a2e064400a801b0042008c0f281fb0e3621d443b96cb09fe1bf40b4821124ce3cf4b7881190abe21bc25b8173088a3de478e8c491d963c3c35f8859032a06e446888d5139a263c444967b0fd6181c2fe4f3d8e964ff479e4f7988e606440b481e508da5b2c38d84ff0422006c43b82e710ea1bf40fd8023004200541ec817327e6036c08c8517088a4ff493387df0ba6157c2fe87871ef21c1435c96f311a61e8c33c96cfad9e0fbcb6953f388e606440b481e508da5b2c38d84ff0422006c43b82e70dfa07ec336802300420054b7b851707b205cc22292671e7a3594b7880e502321f84b818f790d725bcc46a898f2cf64fcc80b889120255c0e2af94e10f0e1adc2fe86072e035bcc46a898f2cf61c743839008ade75bcc4488ca92dda3d7ab79cf5b2dda3292b78d5e7280256e408287a9058227044194f3d8e5a1f943ad82671e79499e3b397089e7b0b04adc80e48e3711cc0c881e503f605a4336801b002a11b4b6596f70a2e0f640b98445110221043b194d710a61ce439f82672de61c0cb1a85a52e065c2438d8f3d1ef21ae47bb4f799f1a3d449338eac9eef1c2c33187050cf225a43d1898d2cf63ddc31186250c3a3de45cd8f5b1e721ec404f82c09ef3198cb83959d18d13dde7be97071e853cf66508f57205a5c04807497f8e1253c238dc44508da11cc0b996cb0322006c33681e502d20f64b8188810ec6214cb7b87032c6a1cfc2db96f128461694b7980150e72099c0fd94d71082031c28b84b71ef25c3438287070e363ddc4bf8f3cae1b11b423981732d960f640c88169088a12dc28b81e503f6031c440884129ae00543b188530e72099c00d866d0e7e5bccb7b96350e061694a1185b72de25c0c7bc888d112e) (ReplayFast.packedGroup 6 0x57a5d2d29f2d9e06e442088d318fe3cf24c8c869253e181c3208af725362644493841b079a3e346348f73174a1c1403c94e89323264446c967b0372326a57bcf93207632846a694f92c711b6657b87250c9e18f436c4af79092216457ad03b239e3e6a424d1791ead1b66348868d0e4a551430385f510b23d2479c8d071092316a2fac6910d1a32a48148af51ff1171611784eb0a2e12dc239846d2d9605cc22285c50db253f439286b70da617d40b38af71952216462d4af782ce1a44303891510b240d48148ff915ea192c422901695eb355492f8be8922b181c7a48f391a0e3d444228f430c96212692f8b9a908b1c242d395f482cf4b8c0b38f491e723c9c7af8f5b1a0e3d44386855110e61fb40c986632bc1059e94f81671aaa3c747cd903520523fe438883cd0cc642c20b3c84902ce3c3c80d8f8d108a40c2424cef51ee63fd47f28845879a21cc48a41678cc61c3c0b38ed91e323c1c43987ed0aa71544af041678cc61c3c9818d3f1f0a2bdc57a81e1079a21cc20d8921124e248c982892b02ce2364472894313a6212442284972c66082c2a9855511121f040588075114d4c0e38786070aa2251c34b88a91252258cb19841b00f20f345d28f970c961fb4a8d8f7ca5c7326c6248ca918b631a46498c830cc61c3c94f83cd21631544858841a8beb1c940b98b9d0bea3e0e7c192e318b2222c62e52e38cc64c0c6258ca7190a300c64a88470f2a1c440cb855125c54c0e331930311163202981c70f1116311c6338bff1922065c2a893f7216324a44a34f839932222c64e45f582e61c945ce860707b217d498181951f0642c44458fe8a16342c44458f0ca1631c3c0ca888b1f1640641e693f70aa2249c83c89429f073c447c790331fda5b4c6a4901d27ee1c442a8892712ca250c37195ed216117d60b98725173a181c4e181950bea3e0c9ad8841108e220478d8f090e021e542a881fb2b2e174c780535b832a4c1434487a3137621b43ca8f1b27ee3e62344c6630d1219ec9ad81bb11a222a44ba89c52d014d6e2b6857725c54c163318921124e1e8c46c86890cf606ec2b689429f073bdc7ba884727ee248448e87a308163ddc71787e71fbd17d60b9888b0ad71c3c0ca866326b615ac4dc891f12ea154478293f71f0515ae38781950cc617d47828f83108e4fdc4368921124e1e8c4a1856b0cf517d638786630aa24c144a3886d11ce211c25a96390be94d6e77996dd1a594c1638786630aa2231c4a387a3115206ec2bb88630cf5270e3318f4b0e1e222c7648f371a0a3d1c42385510326231c4a389430f4622a44e1867b037615dc4364f4b8cc63b347ae8f3b1e96342442385510f2a1c340c992e392ea26e44364b9d8c0e1a4442b96e92dce21547a58d091eba3cec3ca95971e8a192c5ce925f80f258b236cc5c5045e13ac25b84732d9605cc236844511de1b6492f91791ef240ae94f83cd239e2164815841aa53f065c0ca8c00a39f3554a868ca8a057249c47288911c26354236cc4450db23d5c81b8f932076328481083cd10e621640ca89158fda106cb6088888db305cc22286d9108240ac496891510e6222c7c8502b992e5b9449689150e1e222c8158c9f1a963e4480f8663032a07849fb8927124623944a189d30bbf082c2ef8888922b325c6a7902f1f2a065c9fb8921123a1e8c2058f771c9e1f9c48a4c978d7a1b2c64b4f778e1219e22c2c5910b0a1ad236cc3d911021c040fd804324ce5b3a2f8c87710ea1bcc37c875b0f5e359436c85e98efe1df435a45c5845e13ac25b847308da5b2c1ec8173088a17c40c8801503ca07ec93385e91eee1714b6782cd239e4a6e76c8c492a4233da8e7c46d2d960f64b6796f88bef17dc2ff45c588e617c40c8801503ca07ec2f48f770b8a23ba7bbd4fd0e4a1b4c0a880a48b8b11cc2f8819103ca07ec33687150b8a036c06c887f2c2d31fe48e87a308163e34478c7050cf1102e258840a90d323c443486c30d961b1c63f48f18d721afc35d8c7e90d3326c362902c8b8b17a423985f10322005411780a50ab217142d694150c6217de1b285fc8b8b11cc2f88191002a17a405281690cda1d8c429883b2b461adc23985f1032200542f480a502d219b411781e503f6499c3b188531076568c36985930e2a21fc38185a52d96535ca11884105760a8c06384eb0a2e12dc23683d902e611142e28f768bd311cc2f8819103ca07ec93381690cda1c5411784eb0a2e12dc23696cb07b205cc22285e906b20d7c160878f0eb621a444087031082214cb1a85a50bda17dc41d872525361ad2434c4730be206440f281fb24ce145c11785e906be0b043ad878f020e0d9407381690cda008c010871509d612dc23696cb07b205cc22286fd10ea21dc6b288530f5e157c3be85fd0d6a174c30386b72d9e23c443484b491e33c3c77f8ef5289653da434c5f510d20784103819329f121a6625888b188d17d667a888b19f117a623985f1032207940fd80c7045e13ac28b846d2d960f640b985e90e4a17d4160836106a61804a1585a50dfa16b42a38881108223bc8e785c5896e1114478925f10d22454b8293010e12206c2e28c9ea39f145c0af88e911e24a7c8e7928522122074a2651cf87d6120c8e7924f24b604b45d2529fa57244349448819289923c695b929f07d649722fac5170bd211cc39285f10322)))) (q (q (ReplayFast.packedGroup 6 0x5514b5f87e1172e5804700807909624432627c1e303f12e760b395d308da2e74b1281f903fe1c047608c4f18a721044404c4f8e4a181c06386bd0ba6300c7614b9d908e1af40b3847308da11140fc81ff0e4a58940f280c70c0e532c2e98c4f02f62e7467f8d0118a31c2429896511eed313e6278c5118071c242989652973b07e4380888103fe1c942e981e7108e05ec6018c532a8a4fcc0228b9c98a7064c4bf8f40980705ec3b188530e7e20443f48313173b485c590d21b07d6484a57ac4cf27ed270e0f084cf1323065ca7c95d08cb31ec4329859c8b8b2124206c7c905c9102e205840d10d23d5a206caf509a2137468b440b8816103444684d109ba344a206c40b0b8a1964382840d19f25b7c601440d899e065c6358edb108e1032205c40b1ea631746848ecd1eb21c140c995888b8b17147ca440b88162c8248ace7f111a3a12474d36b10c64d9a424c849122a23a49af82fd2335245617582f905ee4682474c2f105e646aa424c84925e2461c17a92d8909321248c282fb25bd212617782ed231906ae0b481aa8beb1ce4429456b801256ca117c04904271daca3d416788e624b423696cb07b205cc222822f04262124a7e87250a3e1a7435b86d3075a0edc1dc82b5056e0e8448a8009008604540fd8701110221043b188530e7e1fa4a1785f502ce15ac47489911386137c26a8cfa9387335c26b8e6c9323325c26884dd19b123a64748c97132115ae2fa81671f06270c2b58b9d22724d6c77b4b9d9f06450c9ad8c52932339ac742899119c515ae2fa81671f062e74445856b1fd12e763878f83032a1a2489c888b25d5270e7c188e91386222c7a741679986059a2fac6070d222e742fa4915925a1c940c881e52c2a07ea2fac5f510b2245462d4cc399863c9c7af84d51ce5330e64b8e83099e338264bc4d9099a136c68c4c5397e6314c4c88f7111163dd2629cf3711163cea5f9cd2d111634c24c8c3cd099e4a6248ece671dae0b2c6fd48e99ea63d2c62e421383c6084a424c91d08e624b41d683a12d960b7c222846d02e60ee41178849055223a2496c00b00360642474c46d2d960f6449696f9111a225c4748e531d720b2c7cc492d97e626444964bf39f222fc64458f949323264426888ef174b0f3494c49919d6a393c78b82cb11d121264248f571f2640ec650902d1a9a3acc43984d12d912126434871b10923de248ec22f0a3d21a67938f5f1a0e135c8bc4849a39e134481546d98e0a554232ccf531f1e3524a868c9c8b8b133c6a7440b89ae2ce2117c4732d9611b42228517045e13ac2e286590db2102c2f8c6c3192d102e2f88841096e2644424840b10d23e244468f8e90d306540b9840d111a3b54b348d128d13198c344896912e61e8c4ba88a9137606ec2b8886c881b56fc7ca440b909206540b98869174a2fc4206840b1e2e4fdc49093050f463fcc7bb8f850c8a4042206c19502e633cc9fb8921260a1e8c6958f771f0a191469a440b8cc606540b981e108161034b378968881b05cc7bb86891df63bc43228f8488170784439870f27ee0f344908927123e248c41c891d125623944a189b913a6102c20684970416149c4368889299a086c3a9877328b52fc678596f51242247420587e11c852e960ca950d174a22346a44ba58e0a19e444689692be233e2424cba51092065c5f6cc03111a2ff25d2cc65111a31aa424c173174a31149fb8921123a102c3f08c268be3220442487db0e0207ec021926729ae0644010802302d235942f8824f0ffa0b040a1836a974b22346258c9d27ee1c14b14892093232c8459c899118ae2e6e4468c5c9673340c4468d0896433c8c4468f28932312dc0b995211e9a3b1c4238f4d032605cc3ef897f1e7d21a642b96e72dca215479495211a111b6632c85c5045e13ac28b84b708e611b4b6583d902e61114a7e87252a8a5afcb6886b71092210441587e124be0024005803d0086012408b81fb0582076c11f886910ae1b62434c86913222bde0c994f92b1526466728cc319f62ce468080cb096245ea434cb2118a65adc5f846d98db2065c0ca8bef17e62fb41e684b1252d1b6620f8921124e247446c88e5037257445f78bf308162fb232cc5c5045e13ac28b84b708e611b4b6583d902e6111436c89910cb253f4392864f2a8a1adc971882b24be0024005803d0086012408b82c1047e21a494f930290d33d2468396b717352126440925f0e02010c0fd465982e60f6425b84450db226444248f3d10d24b8c32c82b1253e2bdc94d87e117491966434929f02e6111432c806f055e00f40dd819111a60054010802303ca1e8c05281fb01b603640a888330ffa1f6c6b2888110824df47878ba520594df633c8f770e0a403a32cc869253e12dc0b987df0fb61f8432c947b058208fc981d6bb083d1966021804905820d7c1b081570cb220ca79ec44502e612dc424929f0f623e143298f3d0fc2497c021804903f60b040ed8701047e220420f88411242249cb7e891d11ca574468b840b19a1497e0c8801b03ca42c69f981fa9f0b1ec43ef87db1a7e167479ec03d0322006c0f281fb013e4fca69fc04b2941264622287ff2da221244c887b10c7220ca4c8d29f0ffe1114434899110661e3c15d82b10fbe1f8463f8af710d24a6c5d28c9b195231a46008c83165e323438281e10c56577ca7b4c7f820e) (ReplayFast.packedGroup 6 0x167a434c167004e21a42368ecb1e1e1c140ca8a89151a1b140bb84452ba6313c76c8cf7099e0784ae888df11c251543d188d5131606f4b3d8b9b0cea21044408f1d0e361f6c3808d6510b20ee46874b9b8c0e01bc29785751dea16743d88f190c4618bc30b8eff172654647834869804e21a44468f1090d3009c23686d910d22104362802702ee059c2228857111a574c5cd8d031db6220438d8a91151e1f6c70987011aca0ee44708d0f83fa1ea462d8b389167155c45980809737313c67c49a78ac204042ff4869973621a40ca88570e0a1b140138167088a2234ae98c4f17da3b6c67c8b951c26237c47094550f4625e446a898b0cea21b40de967b134e14bc3c7806f0c0e167477b4d03aba6340c2678eda9a07574c6278cf909a2339a5cdc869096e145c44688570d8a009c0b38445189e07fc67c8c5b173623844bc94e51671318e02281fe973757440ed81f89673065446a8923037a107c03795ee90d3009c23686d9911a3b32013c445004e21a463188470e0a2e6c0bd959d10d2009c222846d02ce05dc6318b9b108e05ec36c8c4f16712e6e687847302ee21a4013816708da313c5cd4bed876e147a5cdcb9b111a2fb45fc8c6a98cb1cfc4294659813e1962590cc6516420fc41f6925498cb485c94b840324a1318e2368869004e059cae98c4f111a3e3c7a98bf91a91316e022926690d3059c239846d10d2326c7a88195088a574c6278f8d1a8e0f3470984cf11c2248c20d8859206921a60b395d310d1270e06a95a490d3009c0b3847308da11144348c5b18d20f34627929f1802133c70988e11952248c42c841a90d311140bd89c3189e21a24e1c44503f2318c0bd921b032a05ecadf83ef242d009e0bb816708e611b422280271eae3284816817b0d7e313c6a695d313863e4a62bc9410a6d2ff63298160938b0f6c33dc83f107a220229ad36d05d64e3a205c4cf032e14d40f0892711ca082a0d0c1a12a5d009e0bb816708e611b40138c57189e2ff45fc95d318c9009e0bb816708e611b41348d112ba6009c6278d42806706849fa4027908e05ec2f884452dca009c90e8c4f0815009e2228517242a009c0ca8c4f1a05009e835866329e206e4344870911a2234c45489750f46271433d886d0ea21dcc40e879f134224e429b8027006600e48b892672425344623981770be211b422282010326343c688884702f653c40dc86df11a25154205958a9a233d345fc8f889a1f059cae94d079122329266bc79f0102328e45a89a4990f169c2f24c7b86ee46aa630c88d112e329a628cca31116327a5fdcbdf11162f8a5fcc535173b33847094b8383e20f7257ac1952db529c60d295e494db187c2d38551290d27f631f872493f71af43638c7c92ff1fcc8f048b989d6040c10b48a78e1a554a3bcd41b2c9a255c4a686e190c615ea2d5c70d0aa258322d4c6bd2b2a19e2299c64b0e4905de222847302ce313c5ce8c5110ae2fec35e86e102ee16ac384866303f207fc39296250e02031c30388810ec62104601885319d629c453688350e22065c2678e1311be23844aa8923128a171c2e1841f00b21de429985a70b5222e22d5c6e10d7a313c68381ff0e4a58942e98eed18822e2466b8cec82ef11b42398167173a31445fd86e1079a05dc0bd95d303f20794a65921682ef1b8462781768a6b065c57a4177908e1af433188571a0e07e40ff87252c4a076c38080c70c0e22043b185d310a620d44bf8bf713f627f45928c7b0e22065c267870927ee2484493891f12aa1e8c47289431372171c2e18f770416595429a85330b5216ac0bb80eb0ee6229a4bfc7250c0e211c35e866310ae300c5fc8711032e133c9fb8927123e250c4dc85512caa321c3ca96d119151b8635e8c4f2ba6111468381f903fe1c94b128701018e181c44085d310822e0c3708c5f18063182370c6bd10ae05ec0ca897f1a1a343c34486e1260125fe35e87110d1225fc7b44b838d7a2e0c61d8ecf1da201e438485312bfe53bc33a4bfb82ce2fec683d54503f207fc38080d901b63406440876310a633fe39f87e898bb07942db870297f7059c6278c5d17f63522631c1e529952fee2398167189e31745fd8b3f2ba62e7462896251a5201e40ca86cb1a2233c4b5e892711b257fa62ecb9d032e314442b81672ba61114b128c631eda31747774ce191ca249a631d4fd0d6e31445ce81672ba611cc6318b8d1da6310c66bc0792d51318ea7e86b70e4a181c5ce819718a2059cae9847319ae318c5d080792bfe2344a2a895d13963e04b688f8b11163e3a66bcb9d032e314442b844518bb0f340f084cf0836249c47295d098a33144222847302ce313c5ce8f0f2ba63e3481a8d47099e07841e68c9b253e216420d892711ca562a628c72508e611b40b38b9d18a2312435f95d31db2313c222860703f207fcb128701018e3bd462e88810c9618fc4208eff2db23c1a62eccf718924a7ca2594071c253156b4c820a98a3574ca7e81f903fe1c94b1286b70e02079406386071102532c2e9884118a2320c6018c8c98a3031c0bd8c551efa31447b94c5582f60f3490b4b9d82ce574c239846d173a3c9c62d8f511d9605ec0fc81ff0e4a589438081e51e72532c44087630ba615147a18531248648e4a6b848324592e76236847302ce313c5ce95d31e423b140ff96251e6631547a9888b1e9e)) (q (ReplayFast.packedGroup 6 0x222207ec0f112ca17943f98f168133015c25b8053171e11cc622846d1d8e065478a88570d96111404c841f124e236447281b92cea05cc6278cf28133015c28b802700b23bc4367805308e631142368ec7032a3c5442b86cb088a02644dc88d1037206f40b9806f01fa1e3c43688412a3903f65c7831701fa4a4c6278cf301da474408d85590be6168207ed291062e204c19580fd1e2649d4b5a811b09ca50e204cc0570a2e4a2425b8053171e0c5c2398c4508da3b1c0ca8f1510ae1114a2a891f139a59d420d8cf309ca3c5c76a81010906222493a943901f9016602b8517096e014c5c78473188a11b476381951e2a215c365844500f257fc46888d728aa247c4e688c32cea107c20d8cf309ca3c5c080870f11120c841999071220e04fc4ba82bb0ade4a4202bc053171e11cc622846d1d8e065478a88570d96015c841908500b23bc403c95ff221e234415a82a3057625d4945926d257e1544190831f0ade3c0c96091d90be64af202cc05700a62e3c2398c4508da3b1c78a88570d962a0453e8027088a0164019809927ea078cb5981a5004a02d40fd40998b46476410b854101322e6c88782b702524a2a02cc567210a420c5c78317032a29fc3378cf301da59d48ec88e10236235449189450bb206e40de841f083601640b28073048a155ca4042438b6a009207bc5e70bca15442d380f6841f183c30a80f79df63bc4059c6cf1ad1015e2368c3b1d8d014e2368ec7150229f476780b300a6136461f8cf280a702cc0298ecf076e11cc622846d1d8e065478a88570d9629fc5408a7d004e19bc2228269187e4a2c841908519e603dc20f926d124e0a5c15282a311ca250c92b92bf221e082402b802d0ea608cc3b9857101e622dc47940f786420c7c96091d90412051c0a585f311c645f48878f0312c600a42bd85a71a8502ce0298473188a11b478a8445016603dc78b41019daa0c5c2438491251249ec18f943923ad03de6798711096e0c5c763819510ae1b2c27f80f70dda1b94ae888e12a4625e446a8945108206f4b7c886d0ca615c477840f78d9622ccb6340b3896e014c76783b708e631142368ec71e2a215c3658a8114fa11142728f171daa21cc05980f72bce055a07ec23f0fd60c8476240f79e2e215c3658445055e0aec59c89d32df234ac44440b3828e03da029cecf076e11cc622846d1d8e3c54013820f096e014c67984e51e2e3b5443980b301fa24a2059cf1710ae1b2c222815f055e0aec59c89d32df222243f58d2880a7083c0298ecf076e3c542368473188a2a0453e80270166057c0438c42816712dc763819510ae1b2c53f8a7b088a039c10488df11c2238c47388d5124627640dc81bd083e106c015806f04860c8418c816502c2031c4948101114a11f478b88890dda1ba443880b312360f3a452cf03018e29fc53d866f1daa07840bf80db11923bec45085a711493b463e385b692532a0453e8c42841f3b3c2368ec7150229f461f8cf309b2014c2398c4508da3b1c0ca8f1510ae1b2c222820f03722344a2a891f04120c7c20f420f888a11cc622846d1d8e3c543658857076e014c10788b382e6574a107c317032a3b5470988e111aa248c0de841f00de0c8418c815f02c24b0493e80b51019083636785a080a70edc2398c451e2a11b4763805302c23b4494740539d9e11b47638a8114fa014c25b84d9099a33cc76a81a12a5e55542d140539d9e0edc0908473188a11b47638f1510ae1b2c53f8027088a09a4945907520e24a3c768815f220e02d47698ef10d9e08342a780530b42166c15282b10f6214f4932924f1e263bec122802d0c1a22ca106c0e7032a2a0453e8945128e23844548929041206e420d8cf302e60f2c07e820f041a05c40124ed38ace15d42bc928d25221d7c2ea85489da341c483a819510ae1b2c03782bb013e57fc9488ef111a215bc4ba4ecf9c02009a762d1d124ca0ccc9494ec38e6e1eca4d9c6cf0a821a0a2bdc70d0c0e3bec32686471e263bc43f887950aa2179c4b08979129a2514436857b0cca26ca760c4db0bc139b602180470d0538060c795e88bc31fcc2a885a70bc2222207bc4b7032a2a0453e80e701fa041407b820f041a3c0c01287f31112274c4ea88d51246258c20d83cb02e205cc0dd806f02c2181c6a185e70b4e154477d86471de1350e30385e50bc61fc42a88f130ca63bc269ac1e303f530fe0198c3e9a571fcc3208f029a53057c15d88329a2f258c34b4d03894e58bc2504c43a83a56a261fd5930b4700cc10b8215034a168a61dc4db1e2d03e607c80ff004921a6049808700491de605a81188be30354adc42cd911a312a0bbc4e50a3d059e29885510e0a1de2013c47302ee009c1668c490be211b461c8c43188a059cae98c4f18762fbc4348d0303fe07e406380db01aa1c04620888110821d8c2a68659187e18746014d03963e384ca2a898b0fbe59ec3128c4090d3312444b8c46859b009c0bb88691a060b32688d2852512343e24192749a0711b4013817710d23b1c0b38c4f19e6574c76a8f0b1a1e340c38487df1df5343e46f8e129a0711140b3802702ee21a453e8a8108da3b1c2398f150be2215cae98ed5189e33cc1dc8d0f1082133c78587a30cea07fc62d87df1df614c477887b11a05343e26788810fb61c046b281fd0f52316c681cb3911c2384a5cdc6a10d62) (q (ReplayFast.packedGroup 6 0x4324138909c9af735dc659cd7d111a35ea197c0f101da32ca196c32d20b60cd4856432d865e0cb4834521d8236419290ad4992285212e3ab8837109533ee26584c5097e33ea8ecc2d30951473e840851120ed46ce12e843ea34b13742688d0aa33b1c5c73b8cdb09ae3a3a8cdcb4b16aa22545ad4f8986aa3e228cbc0512251464e2678f66a3231e1c13151898e2a1c5c0a4811aa30f13ec27c8347087d45f638b84c9098e12ec68c51798f820b3a8b8c35f023d450e02a8333225144e63bd87150f86208440251298eee092273ec7150e2e336473e80ef16e544666d98daf0c1636b2869c0b5022d421602a87750491420e05f880ca0eb1ae4b3d507184921e7c835c98111f940ae02d81169fab1e1ca4f4f898e2a1c5c05f8065023d106620c90d3216a0a048474f8587f20ff498d441988324324142908c883309f4145909a882f106434a8416838307040d54f83817e0d5417143958f920c14a6040af815e0e52018c03127cd0e563e0831d072a5ae41674f7980aa3de27c0c35d05c53de63ba831f072a52441244f6d9eda48d420192fc9edb0fb41f592249eaf03640ff4f538aa218442f14f3f9e7e3f6c3088ffe9e9b0ff41f392ec9e93188c7a44f4b8c1a184c7ec4f498c2e18a47ea4f3f8c1618747f14f3d80ba070459c4c038ff6157c2fe416b8d76300a05ec16b017a009246ec68b0d261c7446e82049e67038c0fe4df38da202440c681d08a93062c36886832a3a1da4ad581f72b6e03342a4809d1be60742793c0410ebe163c2a44f218f921d9c18487e89e173c2c224844b18293c2e62484531b193bbe1d9839d100d3b661a282e29da7062c3414ecf877a147a0b3c61d02cd3b166c587951b01155e2ab828104ee0a3488c45578aae0a1c13891288aaf155c88e4d69a5f60bf48d94d439a564de498b82eb274134ae69582ed05ee4b9a695d2f905e24d9a694cc3f262e470417c93a0987f30fc8d882f7232530fe17e82fb25f130ee88a926f04de49725cdc43b2b06511c7284b39807a02a2545ca8b16724db417e919c96730bc417991b495174b6c97f82f523112a1e543931505e646fa543c2f505e2464253fd377234a0bf49724a7b82da0f824ebc14502a617fa4cac27104ee4bc24c3c821295925e62e9865c92cb4d8497982f1273524a61dc80270a35246e43591b69197232c246847f26f1232e9e38483270523264628994916f1ae4b5848b38c661c9a452d17505e245ca438c02708f11dce00384788dc737f41e68e0e8db3133c2668cd48af74b4462d91968adf0d5c2b745278596149a2b8ce6505963b522b7c7cf05c1155e13d92ce8a831334120926c8a4f0dd496c44879e2a3e4c1e68f56859b1e1c4c340538efa217a003c0070132014c166841d99ee223467c42cd8132014c20e82cd151a2234548441d8132014c1e7ca89111a2a3a166c09900a60b341e7809900a6139476c871b09d639a428b848717261f843ea8dfd05c20b2c20e44918dba1c72243c17f004d0f3e013809900a6225c44683cf0a2e13ac2728f1b1db639ac3f087d51bfe0b84165817f172a10761bb9274879f026402982cd8e3609161dc851e8443024c0b0420f82e602ca0efc6d91d9505fe0f195ab1972310a039c11102160092038c049009a1a0a003c0710132014c003888d1e021f7c38d40718132014c0038473059a02640298707004e001c361889700e21c74446871b0c4a182c30e8b951e123bdc36787b1013e5ad2038c09900a6009c0398197000e215c361870b0cde11144c5898f28aa247c4bc88d51c2601c407b81bd02e605fc03784dd09b23c6c5488edb151e39ac1dc95231082213c428886d0faa1e3c3a5824f0582316c0eec1e903f905fe015958b04121b9c0ef81dd009e25140bf85272b0901ce236800701321b640294071843a088420e4007841e001c1db809900a611cc62486c5088a11b41008af500e212dcac588e111aa06f403780271d9601cc0b9945513160914303815f15122a3470095d3188603fc27f42458d8a1c743838eff01b607fa107cbed000d01ce362899109ba3c72038c0070132014c2398c490d8a11b476584450dda078476c8bed2ba612dc27181731cd25b1c78e40078132014c2398c490d8a11b41008af5150e2a2c76580270cde11145c983cf048a121c10786df03be077438e94e9131e01cc03888d5000e06e4466817e890f1b3c36288e128aa23544c581b92b9e05cc3838d691dfd09166248201289653a436f8244879f181c312862f0c56186477f8f191dea3c1c3d886cf28d9091667b8c491dea512c36481bd11a25154107d3ef1e39040611482270942299a07ec8e312c6238438880ef0aa2251437185e281ef1b2c0dc4099abd6009a02bc1e903f5014e02b80531cca0e8428f4059849e1e3202bc0531cca11cc622846d1d8e065478a88570d96009c337844504d212dc27584e319e63c5c76a88731c26078447088e71322235449189d9037a107c20d8889005601443bb8165049223dc465817e80a711cc622846d1d8e065478a88570d96009c2228053171e015c28b80591de21b3c04c837d1e261ec407e88d1037206f40b9806f01ee5ad478140fd896e515448f89cd2cea107c20d8cf30642040207bc0f10d9e12dc6b4820f1df6169c07e89d7124e107c20d832101ee259c473967519e604062728f170202) (ReplayFast.packedGroup 6 0xe361c68387087547660f4887923b1386e3848e1aad97061c0c78024ad9307a42769412ad8f12f40c992bd0946538ab61c1f92d8607eaa08c1e928215b060f380d103f55aee29586690d69317600d866d18b95ae69f681fa9c431b440c28e20ad6f52b43ad9292ad6b3b4c36895dd2cdd5ac607f82572d3106660cc8170ad530eac3208c7ead3f08a4112843eaadb1a74ab656998aba01b2b1ac09d2c6a57c2684c4bd1a1152862d0859b0ebe5282b43c05b0076029a5e7c6270c4618345e756818cc61c244bb567b8c3e1e54a7b56758ffe591a6f9ced32cde37ccaee410d821a5062046c19d011a0742b37c18b2a394fe627893f89ac31c0c2968d6098cb1cbc6325669aa524272b2ad5d300ae010c43c9413094e0b6c07251a582f64692b29c1a709e64fd2b28c63f0e4e1a7435085ff0dfe084233bc7090ced06960d281690049565e3cb87951815342625c84bf1a1155c61d180ff010e055a7bcc2771ef1554e3659570a9ef1aeca7b51a58d76565a8cec7c92aa5096e112825a898b13148d2517da2fa467279fcf491e7d3d2e30b8f4a9f0b10047c24839832e59d2332c665107119fe3b4867ea0870a7c821517d862e45f24c3c77b130d070602e81c09db31f3c76c49fb8d9627ea118c21b04612676182899c93330d5c4cc5641833654ba6aec6cd0d0515863678d5c8487180c3008561048552be33394ae8f9b1c0c06087cc939f169c4e755ef83de0842286c0792d3d141628685030a0a4a1aa86d5ef03fe577c0088023032257ac00895df00461d14b2083df2abe1d043a4873b0e6659443f3947b0a460edca8694f12c9a2c4ab28d55f0e821cccaf687e8ac9b1d043a287490e761ccca78888d16295906aaf93ff00ad58d639d87330f7244b43da55efabde148ab17c1c70a4558b6a9481faac53031c0ff56178d9a544ab0ac5290a561cec39986d30ca216642cd809f0f69583638a95b6abff201c30255f5855608e2aefc5291da61d1439d873310a622043798701091e07ec9ff955f0396577a9ffc7410e664ffaaf9c48f1101558e4178724a25b194cace49978aae558c4cb92d704fe44b2af8c5290a561b5c2cf4a7f950e29faaf7c3110e821ccc06d83bd0fd157b61d88522a9d301dca74448f8e0207e2242c91f125e107c20d8485091e09bc96f45db8b4e1c3c46888d3139a25d44aa88890bb6170aaf2c3b90a45126e24d8702abc318840b555df8cd214ac23781c310be1ad2adfc4e70a3d54365598b09150228dc23080110046007c00c8a4525e612c411692df26124bfc24682cb08f2543498855b9aa86099aadbc52d0cd25542ad9c8790e052b8e26b964095b34e74904831b26e92b5e56b860b0c3a2b6256bcae30c222b5a769c6d11da55696296866903c61c0aacec5290a56565604e86d70b35564eac1889b2b13225458c558395a2223456a55638aae44f497c826f2671555615692e2a9e353c43a594870e96224458c48b7916e08128e9c0ef23a5386670c896aaaa70c143f4555190f2546e0f48702aa3351b4254550d89ce296aa7cd47b075a08eaa78c74b290e2c22a72c4e30a3d521e44b888b16195206560853115894bae12584ed088119fe33f854a8f971dec3e5874aa14f429c6f280ed16c9429e07980ef16b9429638a87130e2e333471d80f31bd13e0605f87cf1f01422685292eb214e0bdc84452eb85da4baa852d0b9211a0bc4852546d81725b3427194d6a8b7002400980e48a9b011c3b2854ca89b18847d150d5a12a435417b90bca18b431484c47f98ffa1fe43a5544b95aa2b244468ad0a8931744a3c54479f8e3f044468fc4a6c300449b04f679ece4262a0ac6f10b2a4e1e2c785d69ecf42ac17890da92f31c5438989789ec33d9c7b0888d1ec94df6004800b023d427e84f936b1d66222c758536b911a224475b50e78662439a9b0c78d0e954d6e253930581725b32981c361058942061148227095141de83b908105ee41ba4c9c21d1325410e0a79686a07f40fc82153018e6e0b8a862d0c505ee436a979c22705ca1d0401252eb85d6424a973c0b905bd4b8e3b0804504714b6e44d8f94a0af1e041305053a0b610ec827d2db20a6415c17b904ea5b74b6c84682fb21254b6e17c82fd21714b0644a8dd6a57b0784ac541678d8e059a159c76105664a7e01f8238a4730a9c91c51878d561ab438b9186a5371edc949c7370fd102be17780aea13720b41e4504b8dea1bcca08503fa07e412c13f909aa07f0a0481f528b8f0e099212dc73b04b60092821d08d20860a1c86452678f02099292fcd210a62346a82cc0ef20b1464e8c98d269e3f135c78f52398f0248d602f8264a2fb1c5c822917d09be1354685517d8e2e349c2698f669d133a24747888d1d1940fe146903ea16b1e1c130509f9d763ae444b8eb4a13b03640fd508f911a4092843c06504bd41168be9044a083137c7b34e879d0e4274821826f21193a1e743826b04ea40fa743d04104fe421a5bace8701de2dd2822c717208a3a142658cd8a08b1c5c25e84bf19c5106684990b904d64282144c4190512411485a826d050648d2144c41904d2423484782730512421c851903ea08b09a4135827d04fe427c8519044a46b09a420c909d2146410a916c05f04c542b602f825ea147017c834c78104c5416e82d9069210e0a04851506984ee09ac84d505ba11a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c49e4c4d9d7e30f42268c4cafbf13b4bef953cafeb11742348c4aafe71ac422047ad8f5a5fcaac7c5312b1d0c1e0228306afaf1b0cbeb57f38f4e1d2aa47c669291d5fc61c2813cafdf507438157ebafd62e9c3178fa4afdb1ccc3a28852afd718ac3148bb0a5d711c497557e987a60662bf3c1070c6a5bae2d686008db71b5c36d493d8e0a5baa466c8cd12795eae2d697ab0c095f963d88598980b1c5460256758b5a59d2b41c0072d055f8e05587bb132d52362b096b329195f862e985cf0bf95f7e12c836eafbb24e44d046eb81de1bac34985e6acd70784b3546318b5a18c4b2357db8cce5f663358852acb7139c236965aafaf118caba449191c651544b1898b0922178abe7c6190e0e1c744c5945512ba5f3abeac74b10f654fabe9c6df0e395f466708208af9f169c70ac0ef1c2959ae076966a841f083caba57cd91021f6c42949a98abe26a2bdfc5592f7d386e2318e1aaf971a9c0ce953aaf93157c35a5611a9525844012550189da5402be2c0c72f8942060f490809aff35fc6048461187935fe231846b1afd0866a1a8218af8f36944468daa8433036c32595c10dfe086233fc04b0cfd25ae423896aae23260c47e55dd8d065774a8e4c0789da5c42233c45d08ce11a460357c582ae058407386070bc5130e26584c28a1309d48cb45038a061424944569984a25a62be1c50525615ac604481a92d615f06114822709415efe08387ff13515ef62a886090af95e6e3ca85a72f355eee0328264aaf30b6c1b84d5b832e13646ad556f832e1364ab782412af125c60dd89712afd080e4b388e704053156309855101e63152747c4d31d1d5ee632985a0af6f07a4ae055c38dfe570ca0e57b58dfe07ea62ac4d30fe23152bd9c193280e080abd8d59f09295ebe02d8024843308642eb56d38c961c821c6d457027d0dfe1bf96d3071a2d5abd6c1e115c559169f685b6ac7f019408a45498c1258fa2a1c5490da2062c76981e703ca150c01295612c895eae3518702af075e0c7ed879b1b7d5e0e3cb87951b59576e31995f92bb55df6b59977d2d955cce07181fa9873192cb99452f8a5e5e0a228c45108ba11a461c4f1f89ba3c7abd4c53121a15e9e6cc87971ee15e9637f85fca1a31af43848674a1670e14727505da1a242cc096905caf4713b412583a506dd56ee42e95baac3703bc2d3961a860f0c1cb1e57a185d2583a046c6d703165acc0468ed30a525e82a0fc19f014211c4a0f57a1a83a1522bcfc63d0e415e664cb843aaba3092c160557b8c3e55ea4adc6270196256cae8561b8412586cbcc579d894e22863e985b681d703ac450579b8aa253cabccc60f0bc55e5e31085a72bf9109621286b4af2b1b34a8e54b98a5652e2bc9c6210281256e09e88c512b53afe23184571d7d5e4643c84a728260b743f4578f917a04fabc6d30509515e0e0b98d5cae8f3594bc155a383465d1cad155bda8aa56f2bc5c06f2e795e2606881a2aba3189c06585c2929f253c46b543fa87e076247ac99300a223d2a93c0cd01aa068a4c8c193132257441f69526af0f18eca1556d98c1a03ccb6c57858c1a03cc105961b2db15e0e440884f27f55e060b085f302ad5dfe38081fcaefb068c7ca577ba77e100c9874f6d9eda4c249d583f124795de6a708264aeef1cec3a2885f2d755a7e399873b0f65534615e94d1058d50c60f386fb033e5a7cb5d943129fd57fe39d852b0e8214b4aff57758a3a148c1d484feaee7362422a8ec6aee302d4bb7c05b02295db6220843910b60f7a5fec09d17f95dae607807b16555da60139767876e148abb2c027075a148abb1c07b22c15d862c6858b058e385e0268e16aebf151c2a2947900821d7c163575d80f23662badc94512f55d663b28544aeaf574cb9a8870aeab1cbc39b87b4aea7012411d57518ec64672b9ac87903d21384b9a96c2ae9f16543dd4c7f8c7631faba6c35928715d2e05a8114ae9305b41ef574790ba216c9fd57458e6a1d0c3f45743a1124fb2ba0c25f04c201a4a70573f83ea1c0ab9ec6cb032606eab9dc0c505cd3e562ae94ae9eb3088c11383148b8f11b416345c18b821b742e34f239e46135c2678f589e473e5426e8f22ae7301dc88a573790221e5c762573582da1292b99c63f0b6d5cc602d80a2ae5f32742988c84ae03215cb80572d860658f2b95c69b0e055ca6a338b20ae4f1d8c3b28686ae4b1fcc0788c86ae4715742d057218f920b82b1ec0b901c903ee07d963cae3f0b5c253571d8ed608eab8dc4450a355c6646f92bcae2f5c5c26b84df1cfd5c5e7ca84d31d695c569f693f2ade351a4b78571391c22354aa9571185a60db2b87c7150ab252bab86c0bf06dd5c2626992bcae0f05ec4238f76ae0b03b41bb813cae070ea428f56758c7259d2b39c1932ce55c0642a8f5cadff078c9fa8215016a0692b7ec2590f195bee02f80a6adeb180430285590cc15bce5ab80791b695bc6a3c8686addf18745df566f8da259bab75c8470cf15ba62ae94a0adcf12c416584948a7f1b3c29f5661844e0e8412582dd05b61ebcb3056dfa7d233fe3988cfeadbb5b74764c45708c63b22b6ecc47089a3162b6dd43d03a13ca60f4909c9a131e543cb8b4c8987130c25e8f2899f733ec6848d18adb31fc464356d58012002c08a54fb8da618dca7d56d386fe0e1421d56cd8b4e03bc101961b0bc5) (ReplayFast.packedGroup 6 0x5be3dd875d02de20f43da85e90d9e214ac1dc2e90fd158d62ee88172c69161641885850f756016350842f30755ffec1e92b108fe123493d56359f76407c44a90269f9b58d4bff9805112e222c7e6583d88fe120c93e583ba956099403486b4b0733c74775889b1e2d60de41694aca42b4854119544da89a2ebac1ac30905653b367668d8cae634a24135926aa47760d49d99731080a0fac91d5835b06a60dc98d83f525fd60de1f68407260d60d6911922707de48a2b98d3b3246e0fcc92453b38812100c1f893b29213004c00580a291774e74989826b269d1d5eb98805b2b96045a2c8c5910f7500d63ab8409006a08ca07ac0b1299a03d445d8908b0671d4c11942cf84da08ca001c24900060b3abb6d52310f23b3cae984e12dc65462b76c44f2dd9552e364954a817b05840ae81fb03fe025404480bcab9f1c1c31295ceada7038c69a4219ada60862a84c1050c825422ae4c859032e07842588873079a55722bdc05b0ef107ae27481a72b9211bc0f5857b2eda1a7ca4f843d0e720f7ac18c5b90cde14c4bac9110b05f441c40e9114ac27584c33b4df38da202342a18df2b05b062cae9582b905a1eeac14c55b0b3d609e00f801101c9609600e800f01c91da63b496308b6716cc3025821802a006c08c5635ac6a6084449889d2075608681b889520796016bff8fd1111a3f22bffc88f1132226c81c5635affe3f2aaf6cf2901b257b26c7cd8d1b16222c6c74d4d9a9a352c4458d4eabdb3d5caf684732c6a60841d8809d02ae06240c1980501f250e2af6c09d0f4a57b40e18f56b04752ac13287810b3d60861d88223044e036418a581d817e0b9ab9bd72f1bb6375c4488ddeae5f5cbc6ec888b1ba95cbe44688971bb92326464813cad0f0b1c15f805f04cd5976b43972ea653007c00e801318853b366c7888d1b1115ee0eb81d300b600f405e433dab965cdcaa0964109d65be419e851707720eccc0f965d265215ecc0e888d1d9a39ac1208d8eb03b3b1c732977384823622994d329111a5dca994cecd08aa363a2bdd34926520bc417a857aacbb59746fc433dadf213ac25b973701ce5504b20981d0fd60cf476684eb1cd6608412098231b1d6086b20852309d6001cc108d8e867b21544468ed51d8e3994439888913aa2444c12833d05961f846fc582584823624c11c0070a456076b7c84eb2e6e5504b208523000e608c4468ed51d8e39946c48241304a50e43f0981d264d60961bc8b8f020a3c0c3f99270b0475be47668d8f1cd60904c10c7e11cd63b6c6ff82cb06ea4c9cc0fc0bf05bd60761658df8ae6f5504b7c97373037001caf2573780ca097c1af95ca9d8b5cdc762879b1de55b6e368818d2db554260cd95090422057c0f59560b03307840cb84cf0415379eae581e3189e00cc6f358178ea2264c29bc537127223dac0ad25505d649eaba6d8152e9a0c52c0ac0492945604e097910cae1b016c052800b023137ae170970d05c906c66f7888b1bd65afc0d853bfad2237a23e8c7d105c94c3e987930727660fdc9d6530fa61e4c6c1f293bea61f0f8c1f5930eb023313c0cd81892fa5603e113822909620b2c9b657ef839e075c0c486a70d5a0674bf7551983d2546402b55a58e2e569299ec44904820f3499e580d89620f3411692feb01708b42589254afd3387462755e9831257a2ab4c46f2ad15f2e38081e52f955f4e0f18d352b6a084219dc24106755d7600982628ec31d8411d4031850200c2b9dc055063e0922986d2ef261a09dc968572fa49e494c145925c842b078c10a5687ad0e0a0413e92acad0f4a441429286ad0b138c276847688a3140422893f0883f216420f56518fa20b82ac2c1e3213905f6ac2817cab0f066c3d2556592ba515470a523fae5e323a286c62d0a1948f631295c51071489642b84551ab51dce3b984768343078c27281a12ba6379eb618d35031e5bfa376c1052ca11b962379564823b1bb4372811d04151a3e4c5868e9bcb15dc29b4de38612242a6f0d4cb07b6005439c8266997f01dcbae4b5d82425fac7d1862d1f91254691e923f080a48920d8c8550e1e1b2c6f1954516ba53f438f86cd1bc25b446f386210a6201e46f286630e125ef42a88949129625744ba87a32f2e19dc65f81b10aa201e4571857d018e254445481e32b0e07da3e9c7d305c51a3e10482070d1e5f4a375c95d28aa1baab26c063035533eea788b1290e321c423b44c3898633ea478c6b911e1581e0f897e88cef1aec33b517d82865a1a822d04522f952ce3e9973aa96310c41a98499296252cc173548ba89e5a12760c4ed29151a263648688908b184c42240fd8c2a03f22f0c6090bc1380642c8ec09887380462149cb8c2a272aad0c6bb2c0d566635f95a095c71824acc48dd8e325932248c4d703c203bc30c8ae311ba1242075c6c101d51a46348888881d718ac077980a81d303a407556d7b0065b5a2f2c4a509520d6427e420381de080c2f2580b8aa21242c04c6192ff1601ea6184a4b00b528c18a51ff96a601e46d8516fa2de04bc8ff4db796b201e46db58038cda19ac1ee58019d6e1fb475357ff9fa622447e749b188a626c2683cd07195105e6253870306860d14351860480eb01d40bc81b6affb42fc38157fb8032007c29581150bfd5fe64ae945501de575610482070d265752bfbc19304113afe4e1946a927b)) (q (ReplayFast.packedGroup 6 0x4042765ccb9138538160cf92ea9bbf55146cac89920292a7625e81e11539151eb5a854698b30d24b1f4c5392be237caea4a91a582377a539c7590a72250411841f7ac12029401d81f68677316433b419d94e21ad2085c18b0da20752084c5510b4e5f14a0d40fd832e216426e80fc80a7572c0cd942d096e039caab810b189e06240c18053150229f478181091c3a39945c7819d1dca5504b208ec71daa3c5c42c88730fe622244ea896312220cec6c480072c563bc4534c5510c2a179a0ced55700a63afc78b405380a638140ce805380a604846278189033650b444688911e3234d4478c0b527e5014e44a9557033650b40298a69067a2a22029c8f1189e014c5398e1d170d014e44a805314d722345c940538dae313c0cd8717013a3874af8874514d65aecaa0805291e3042c4788f09021623c44468f0691e3313c0c18189033650b47658895111a23c45488a6914d6042472d4a91ab9613ac73448f19d962a443088551189e05cc0cd942d01ce1fcc6ca85e710de257c3d18c5311e13b2eaab98391c0b555c0cd8e05285936563088551033650b407395cb096e225444687f30bce258c4ea888910b23ba4aa08eca9523313c0c58f11111a3c3a0ced5573071042eaab819b285a06740858a91150229f46ca4a919522066ca16810b033a22346278a8d151253fa792c18b189d3afe44a888f1e2939c6772888d1dd1381619e8f1c95232a44547819b285a042c0ce8d95a9fe313a682d17d03ed025604480951d7d31664b4895d0a912e669f484a4840f03b426f820696cf59ac31295c49263145449880ac953b116c54dc17b15ed0ce67ae83391e5a223c7ad43399eb60ce48fd8f5486730ce45cc94351eb63cdc29995eb1e825d647a797690a6236543dd879b25850ce619c8d0530b2316454e8f5d16ce238446a8a9a96cf064cb1c967f1c0a3c9254dd85918b22a6c7aa96251e6e3d6c19c8d0503262d9a702c4e31ce12d9eb6e954a953b3d6c7ae985918b204844468f550e261c94a7e96252bd6147428f86990d3e1a8479b802700f236542c280ab0f36445219cc33930ad2a6ec2a8f5c8673078cc2c8c5915362a747ad8f5d2e02617c792887330b63d04b69940b1c0a3cdc69a8c4f2b822d9c06380e101a62e6425b84eb034a01e4738942d06ee0b2c073833913aa47b47a388888673502c79b88c3122204ec19c86151e8f1facaed8f46b0b7616cc2e93f4b0b758942758e71096e3d7454e8a9b30be3c944398f5b2e023cdcc2d85e117321bb47a3585f83c613945b3585b989e3cdcc2d985d8d4253f2c2dc17330b2316403c86211eba1c3c7ad86cb2e022a6c54e952f285a4fd479284b709d621cc73885e11e8e042c08896cb1e9e14c433b94f712de50dc2be886310d61a4c3445859aaae615e7ae8f5530ab22347ad45438a860234b5a51fb911a3d728f6c4d50fe621cc44445f38be6202a87cc76b2ea510e61148225087137963a88de4a14709a41368285050647b48fd90a321f1000e3bb87c10656000ac29c6a90d3a1ac435185e9057216243db5851b0a2187c3048ea4b0a33a543068e90a70b132c0c9961aa26b4e142bb9134a63f15dc98f584da4ea4a24c25c2f1249d5eae38a97aab093600c9f4883f0e0558ae05087a486770de419d419d833a58aabe5d45f0f92534c17244ab8452089c255577b8cd60f7ab9ac19b285903f607e820a86ff0dfc5af97351b4e0e245a5573587020e0c5d8571f8f322f02b22d6450e0537a6112822706d530663f787f31c7906c66f49557183206c46f65719828a0842a03c0770d7e501c95e56e782e6313aad0c6d7039e074c0ff81f9012e1ab4be554778da2062cae98ed32a0e073c0e981ff2dee0104be5543d89ca13a41f049aba6a209b498a495192a226acbbd52fd880a4bf29d5c3ef261d443e88783e907fe4bfa887d30907e64eaa5eec2ad28ed2f6e0b693e909c20f7a5ecc02529525c7a5ebc621177714c4ad04bad86421fda5d0c19b2bdd2e362a886cb0b56251c43588a92a952d9e69a81f916a7010cb7f4b2b97ba2f6c595943d175a222c4468bd917ae21e438f95570fc25f343ed873916a6009caf24b5396ce2eec5c68bdb16a602ac63e94650f721e6c1169124972f5cd4ae94b79894a5dac2544b3f89d65c0a28cc4eb0a312cae5ed984917ae2e84c258b3f2aae2cac5ee84d72e322e5c5ed984917ae50f45d68bdd11162f6438f984b167e2e8426b88732aae07845c6892b309a009c63e80ab16f2139c8874b7997422de4b7387e116cd6136495943d175a2f74439984d16f25b9c5b3984f8766148ac26d43d19562eb2c25cb97287a55045d64b97972e612caab8bd6b0972f6cc24c88d17b92e5e5d09849167e2f745cb84cf03c22cac0ca8b8d08960f3442c841b124e23949f75849a87a2eb40f18bdd30922f5ca7e8bdb0d42222c9fa942d17b213acb6898212d8561260f1889117b2313c0fd892d00864fca08ec7110aa203cc08e85e0b08f18ccb75406b80d6098ac22c34d06ca20cac21c1a727e9610643c81e9297e015abe1cc5b058150f65ed888f17b91416a1e95dc8a075f0c2828503254960fe1c9891711f2450abb5c2e309c60b9290fc3550f02527a8ffd1ff24364aec20092a4a3ff47fc90c83fb243d47fe1fc8407255d31f663e91ff00fa01dc5dd4c7daed631f23dac6d50e4d) (q (ReplayFast.packedGroup 6 0x20421d844506f638a4a6d8e4f1c1a01f40c994e310aa0784439973d0fbe23447189455139a155c10588891c86429419283330662199c99481d9264d022623d954108de2644040843b088a58941bd854f29b60914210842b085a10a427385171366393c6fc8c27148a538c42a86530fbe02f471880d5019a08d4a7795150aae390c621977d01123a1a2abc6cb108e1c247bb85a912e6155c454978aaa2b29140fc923b0dea0794a0e8841012a3e542ab94b71c8553be522817302f607e472186f51f2a507254dcaf702e62c824d9c47b048a138421084b713225504b1294db08de020422296950d8a22346ff8e1103c2548454d81731c9226cc11a8b20848b264423d95412c4a536c1bd846f010210ec2228ecf0a3e0ea4a7196950d8a2234b478b6f01da01dc122935b90f207a49ad8056a9c7393c6138b690362064cb89967ea9b7334c4468ccca96f1c242d4447b810211eca6d8b5e932326445af94b71856536eaab89b6a96f02044c881ad08f52646a5b8ded08de30ac04089911c9a1b1472a843b088a536c5b680772a8233440c981bd094659faa6dd4b71bda11bc615808113220deca6d88d128aa5504bb68cd12e12383aa6dc46f1856264472686c51bfa1114aa08ecf19a21084aba817328ca2c82a5bc08113220deca19c3a92b7d26462378c2b0876264471f89fd16da01dca7e96d10e4a58942c88b9b015644524c8cc2b1bfa3954a19954513221fb47285433985637f421d8b6d00ee550466895eb29fa1c94b128e470d6e181c716817b2d411bae07786eb2f1d2646a1a95eb0a6638b472389911c694ebea7781ba9c1355147154ca380ee0822122ccd31c2208260f097b281030204651846d16be54d41048245111e610c6694245b0863342104cca308da11c412284450e3e082472a8c2d1bfe064ca7e86cd1c92386c3ef8e3684132d7c38c888f099630ac71681932a8a2db4aa588d128aa2574b1c82092cfe272c70780e7036238fc3ff97a299470914aab8ca2897312e49d74ca3848a57ac4384a4b9132224c72a49199ca2223c7294245953a0204122837a89e70784279433b9c0e2234704408181020cec003847308da009c04c8445096e0dec18b8a4b1c9a381c6158e550d8a065442c8ca309fe1b8c48c841a9497292c651d523109e21e43ef976d29165462525c317096e111427f8ca3184e380c70686cb1495328e222888d0d8638247088c2d149706549fb8919924e2364a8a8c4e8a9f29044468a4a86f70dec72a8e4d112239421bdc37b112e59b21bdce4b111a394a19dca9d12322a745af8081088a11c4215842d067622644478c2d16be328ca19854f0e42181c729871f2f3e19543248e2f1c822dbc71b837b00f203c42d3813f2afa178a651ce490e4a37fc0bd8e530e3e19543248e2f16de2bd471b433b96be37f46158ca31c8e05ec72a88931ca21c7c71687251126394431e86491c7e38d43f9833a99471c84a19854f0c0e39544498e510e3e18f432a8e2d1c7e2db403c87f301e2179c1bd957d027d2bd603c9612932305ec19d49078e0e1c72040c0812d2206c2040c081120e264454ec9b716bd2646003846d09d6138c4c8899b9c0633345fc8e0c932322347048cd312d72fe47084907896e11147268dfd136e2d7c239846d09d6138c6158e0719a239543718e0f15ea1b1442c81e110e613ce4c8955c810302645af8907111e224c728871f1c5a13cc66895571bfa1114b428c2b1c1e1b240c980ad153a238472388d501021c82279c4f31233555c23b4907896e1404aab968508ee13cc6ff8e55185a334c708889912d65b1c7298e490e3e1c84717865500f22dba1e8d54516d9020632a864f16da552c716404f809e15dc0408ca30e51001610f82d1120e24644cd800507a151663e188250fd14fa63af9630a5d70d2c8c8402b836600ac041506b8eea1e7c83594588b9b011c2e6960ea5831b44a8947578076053c05a917d06a21d5c31880e4a3f700dca5b507185d254da29dc03f0469060629d80370ce6060202ec05d038a028a3abc34d0ead3dfe138877500aa41c22a3c58d0a8e02927aec82d29b53d6e01f95f49eab0104b2b4f419e823d3e7a7924d05fa49ea7a7c2f505e649527a3d75303fd3d16a3981fe9e830ba4a3996289e6f0ba4a394f2da5020bd495b4e199c324abc43592ca9c33219443192ac926723344998e1905f60bbc93d4e19a2f60bb48ba4ddf85d2242a499c8cd126649d26cad7dd0e5124ce8bb82f52511233662d8933309a0bb4c0a4181919a06024e3c567014924ce62d9275249a213617b927a8a2b1fa443b93ec87eb20fc1ef41658ce600dc0b2883707ea2132260cd951e5a377c5e684c11a761c7caab8fdf191e01e40c9851529c63dfc468887903d2548ca2a895d1396400cbcf900b1e025f3470c883d2b3514562608d3b11365b1c80880790e3e3f7a260cf37191e1b2c23481e31e823a8c28a887909de574c02b8f4502e6065442b84c12dda234448f841b07965e3228ac89b2022377c5e68f411d460dec79b8c8f08d23dfc25d96251fbe01e444c901529fa5b443508725200650b430380f12e1a271c09f91072216370c46088c30552235449991031e0206d420185149e83377c0f18f411efe13c4b2a4f41aca63cdc64784690a023c0423b84ad2549377e44d8ddf20213cdeaab8f2d9136) (ReplayFast.packedGroup 6 0xcc61080810876022472680690bc21e5c7258a45148211ec27f8df72a4501a6040843b184202240198e03036209042f08e4d0f2e392c3cd8e2910c211ec3c7844500d22da41de865310661fac72784db0a3e139470688731112274c4918417079a37e2034c081087600cc0d88379024230840448e030482178472687971c96218c5228a4108f6313c69a80432dfe145c6fb87df2676306c034825e8067308404480810876111419d85411caa216407a8b6d006637b42a180bd19a1150e6ad8ce1107102f6610854101ea2db4044833b06f6020421d87df2d26604438380bd184900ce2a08e550112308419d837b08f6357c707854309a213ac01994cb0dc64a622a1c54108f630841bd8d5f1c1e022419d8e5510b21114668819709ba384c47089230dc6106a07acc2106f611ec4de8d5f0a82383c23d808918420cec4de831706f60ef42f0878f0fbe5a4c3838e550c22153c38580810876111423c86e30b4638b436084d110e6048442c97e92bd233442a1819703c2391c20d86631242249c491892b12ee23944a189d3092e169cc0c855501ea22224dec6111842153c044837b08f60204bb689bd2fd211e24dec4ff1d9d15060448c2106760dec23d808108761b0c44685411abe5a444b5976d16dd25ae1bd87df2d261c1c91e80bd19a6590461245a38fbe1f6c329847928ca1b5c4de809d011a34fc4df9823132d1506610837b111a1784040843b0f3638bc23d85411bde0ea43ef969310c6168cbdf86531c82182c94792c70502527492d45a398420dec446808108761f7cb4987071c22022419d8b6f017a30946ff8bf93022334a2a0c88d1c221784040843b0f3638bc43186111842153c044833b06f611ec18b824112d61c5c2a08b6f06f2292428b85a294930cec1bd843b0fbe499483996932e821c1c05e86d71849150612083170f1e0ef43298833216a15046fb927292d7223470885e1010210ec430808918420cec22294db03c255ba2d1c5a30a811786044808108ea30842f08a450c2329344468a488bc330842a7808906762e744b580810876184472781b1184e09042f092bf0a2e37d46fb952311023834b7b84ff0fb61f7cb9086f910ea359469a8e0b14f620cc85a9353268a120c99845e19056415c0d88e4d2dca393c21d85e11bee49b22f0c75b11021f543ef886f0dfa21d46b28e310f5a300c71485e11c751846610854f01120cec5ce896b010210ec660952311021f543ed87df2e421be4379886f0dfa1c0443a8d652d2607ec0fc8a7b1bf612dc28b84ff2d220904704905710561eb46018611111a216471f85e11c5918467088e2f1c8218449a8934309064cba704ce091c17208caf38c1b0d421ac435997410f19382641990b524dd37ee440870103f207ec02187db1aca1bf43ef843b1d9e147cb7f80e5105e20b49df8a47002602d4601824104be429c8f84cc19842153c044833b173a25ac040843b1bee147c6fd95d3189e4efc64b8cc09bf73084040843b011225ac5ce854f1bee147c19d84791bce072c9df8a470482136441690e521c65d049ac4df78a2e37d423c94650312072c0c581c70306070c6fb899710fe098439c97cc9bef415c3ad8e8710a61ce4335887510761ee435a855d29725074b5c4df5aba6313c27f4df183861ad25cecc2106f525ae610837b0752147c27584e3096e3084044833b088a25ac72a8cd11c1e1b8c4cdc859032e2e7420d496b811213ac2718c210676536c4b5899b1bf125ae446896a948f536c66845a384c2421c12f873b0012168a2a7c54f148d1336266934092d725ac6ff4d5f87525392660c82d257d309e25b84db0a3e0ea40d8433b8676380a612d695184d308604480812aae11e260fc43b185238cc03e89909837078c69a97d3008607e25ebc07d0b552d8671b888b1c652c76717888b1c5526ce724888b1c892646298860722c253dc055894f82e605440ff45578a62458205ec6251abd0226040847b28ca0224aa0846f132210ec22280bd0e325a54362888d06f6536c6ff8e2f032601f40de88d111a651543d185571c9209140b9818f129e3844270976d10f207a43ef80572c7a129a4a7d5212e1212dcb81968e8aaf05ec49e40bd811211ec2378991010210ec05e8c2d1836307c613888b0f3657ac6148c252a8a5afc4238b1d184251fc3848bd6817b022423d954108de2644040843b088a1b2c05e8df51bf237fc660879b00fa57ac392888b10aa064cbab8df70c0e37ec6f886632a8a5b4426b94070b562d9205ec08128ca02f40b98245aba607e438081e52e52220205ec08108f65194aa0846f132210ec12280bd06f6536c28f8ecf0752538a122c9910d96022423d954108de020421d84452bd61c9412297570c0e211c2ab8711032626cc717879b00fa1a244a7973c9367064c38880810876111444588550d12382c70484d7280e2d822abc6cb136502f64c886cb011211ecaa080810876111425b84290a2e138405e87250c0e091442385571367334c66288550f3601f4456c8ad10d9155e040843b088a064c2ab8e2f1c221e6c03e940729ee2dbc2998e368aaf064c3888847010210ec222888b10aa155c3448e232d7e38aa122c7250c0e57ac3658081087611147248e271996222c3cd807d032639144b896d11c7102f623d84e70362138428b8429096e0224aa0846f1322)))) (q (q (ReplayFast.packedGroup 6 0x57ac2b38ccb03d614c4b5f8cc68c23154409d80890e3200cc3088cd3111e222c5af8ccf0a465afc1d48cc703621fcc2a44611811253f4350871927ea50b407385e30bce169c28c86e3036213ac30846e38bb230643f88e528a3304ec044871900665afc71b888f0fe62d7c28c81b08c2354d45af4109af7a01bc08443d181125514b5f8b6284272d8409dc0892aae0224af58e47185604ec5258e512a8a5894b5f8b6d1c5a38d403c84171bf904ee1098c2b011239545af83d11ca20ceca7e86a12c4a38b4a978e0f10e618445b6860700f2084c72a808929fa1a84a978e0f10e61c64019954127ea50b42918e07096e13ac0738d3506e621640d880c70275184630387190dda192c45c8e3f1c6a06c470095411c0d0f46044871f1c5a0f4404487190066084c5af851903625afc71a8e550c421844350952f1c1e21ccaa096d11c0e380471f4611a9fa022209dc7ef027622244e688bc81fb03bc07e45438dce251220bc45b082d075e044854303ad153e22d817b2ae9150e38f863d1c49084e0448cd1042657ac723450d8d9254ca109ce5501121434728955718560cec0c986bf2c4a181c71682131c6a192c3198b6d1c7e01e4b1387ed103a1baa109ce550a1a3944044866f11262d7caab94fd0d3258947168c2b0e261c6401985b90a62148cb0f851d2eb2383c25b81e10a862db403c8213222259e40d845439caa224c5af80330112148caab8c2b03261c644fe83a71c7e5e140d845218aa24e12286c50d16da0224aab94fd18561c7cb6887250d6e5afc7168e3f0c0e38d403c85512f2e14c4a92450daa8a022222ac0ef0c2a15440c996052a950dee954964b0a8a1d7c70c4213832603b4286820a80e301c4109433b8e4a0222103c6c900f2589a0f5cccf19a21e5466241d7811238aca0b8e3c8393333c38f8cc4811307244db8b5f01120dec019955f115618940eb41c9936e2d7c044837b00661e441bd80890392075e3ef9692839316e409089b716be0224b2f837b0dc600cc0e4888d0a460ea41dc96910876075c19d88590892150cc088cd083af02244db8b5f06f600cc29183a92d220dcc28e81c9111a1c1c371819f0cca13a47078a4703c203b41038b6711c61adc46194eb03ad07260f5833b0112395436189b716be00cc0e4852283d7022401989b716be395436187072cbe18442a786e30e3a26343d181eb2ad239220f5c8472f5224f471781732b41072620780890dc600cc1bd8e552abe0ea41dc8b6f2d2210ec120896b08aa5dd4490806f00f6561c717408986f62a740448e031c9e291452086e3006639340e488792c82557cb3e8ccd16d206c426f819701da14742918373077210ec9128241124e2494472891104160cdc0ed82c928ee073ea9184a9107a5f320e4ca9d011200ccbba8e0d1c9a2a740448e030dc600cc0cd85190362313ca16852307b20cf41dc843b210e4cf2044ca9d011206c401984e70a39022601980890cca2a72044ca9d03920f2c706831703d60dec0e78e4f0dc6067c01995691c86148c72686bd077210ec6fc946508c2211c7b681730a4227443d180888a43215435e84d510e60c5c44491ed0fd638ec04487a3137621b43cd8e290c7235643d2964701825dba0e4c1c916d2073e1bd80332abd072618b86e3033e00cc09081eb199a03b4ab48e430a460dec72683b9087637e4423846103921e940e78e29030601ec89f946722910726ab487df0a4207fc0fd81c90dea1c04a18885b2f99148601d977101ca481c900801b28cd07ae371819f148a290401984e90a42085c1bd83b903d51a3e9378285249503ae07780eb30121a3a4dec4e7245902062258080936305ccb144519875214624a1d50306d91b8e3718a9c8f23557c45546e38066148c371840f06f63094aaf83b9075210ec229879111565a4403b824112411e461dc843b032a0ea47278df91c9a2da40d886cb0f2201dc4d88ccd124e2364b7396329243442c856926891575abc5b746e38dc60cea3c9d2952a9e4a92371c6e32a82291a371c6e30f26380a286d4570a191e4e726837b006632ac2918791877a0ee4a71843a8dc700cc19d837b0dc632acb4887910cca38423c8cc2d2e12238446a8c2d1caa00cc6ff97d702e6148c12291ff07725272371c88d06f630940198cab2d22137c3718e0f2a8613843ef83bd077237f4b498b6d087620bc22f862527811b8e6128193111a0784b1c887311be238449588d50d8a00cc291955f07722db421d80772a0a37f2332c4e10a3917860178de48b474d2c14093348b3f4cdc8fe832926bd15562988ae2899b09042664483a64e4cdc24193328a8319b433386fb2d8513ce1b090b489b7078457b4497885242d223dc1952a95105e0bd961281eb071ca11859e817b066ca1681e31a0a0742044cf772d2d020626e8859032a21cc1e684f280d3493c1f592848067020421d80891842178423d80331c9a380c5218a3f0f261e4443188610f2e392c0348e4f1abe383443984d1017a13ac666819703c237e41e696bd08162484491892b0cca274c24b88890f8222aca6640bd8066308423d8069010210ec2f08e4d0f2e5c0c7254069810210ec61080890066380c72681b100d2333491289251222249c47284d9032e09042f087971c9611ec05e851f06e60ef45b480ed3032082c19b8e0d03b60b2468195d2817b) (ReplayFast.packedGroup 6 0x211c008930f12165d94a51475fab9650b427581188e9f11bc28d471d8c0e567456b46ed8df21bcc35a46eb8f923e0a370c3c504960f2234bccbf18d51a065f38d5301de409a308c8c90e3917c623196188b5712f47cc44858faa544c294874a840f064c10341098e9e15dc8fd4105820a042427584850b0b3ac475b888d1d71121608284eb090a3ad444b8eba890b2244445810509d63aca20bcf2d23050416b128417020a04242758e9511163a6220bc4eb020a589474b41b18e1a169c49781b0820b13ac20b8ebb09d6042420b8eb9020a2e0424285851d46555c61b80792dce59ea2c2c4eb082e1614aab8c368b0b13a427584171cea215c0848eb90f2a04145c0862d090a1aec331819500f216ac75485538c661c9220bc4850cc6042408284e909d61c3c20b833916fa216475b955718661c940ca807908ae181c2a98e9f0c662e34752455380f25b9c0dd441789d613a44458e7310b2105c439870f090a1aec33195eb021212dcaab94fd186a1a8439281950b0a18ccc0085531d4d1616275888b020a2dfc61a8079032a3a846278c1b02e65d9478581ba890b57ac08484eb1d563abc4458eac882f13942758e8502123a044458e8283771aec9d7867682130424b6881e3021206ecc2e82108377041427598210212555caf596c2834b154429885a72f7a1a042f1410989ca13ac1ec8109033650b40828c4f1a6a010c478410989d213ac25b8c4f02123ad47378c31032a3acc22b86cb10b205ccb448e648213313c0b984e909d612dc0848417034a06543628859111a5a2c73441a5911a30d2084cc4f02e613a427584b71cea3aec61b86c308ae06540dc88d1123e4fdc7354105834a041427484eb037639d475d8eb5032a215c36586ed29fa3aa436986cd0a661c3474c8eaf1d46161408441bb820a13ac0dd848511163aca242c10509d606ec2748e6f14b629647588cb9090a557c229cc43004d042630485510cc61c2429888c712ea1a5c4aa894912c604220ddc533286a57ac376870f034a13a427594fd2a8a1adc392860703760ce475b8ea51d563a5474f819510b2198c2a88531118e25d43d189490dc25ea20ddc70f111639cc74b8ea11d4e3ab40ca88590aa229b43318d16834b04140d284eb186e30c4aa28c35111630ca082c4eb0be204140dd936b09d63aea0ddc88d112e3ae2082ccb90a4613ac0828027037622345318a651885041622984e5020a3d5c06c974d115e50b40ab86531e7917c62c284528bb739ac4468e688b0b0edc1d88104890b5614082445389d213ac20b8e7487b3245474141a589d213ac0d28e751ce6555c4468e6e834b069427583d914c25fa21ecc1a509d60f6453297e887b3066c272942d07b2145c239810501b25d347ab43d9911a0f620d2c4eb034a298a20bc88d1ce50f660cd84eb285a577c1ec8a591c3a387c7ab810487b31b54a9587b48377009c52f8a61188505a6890827525a5041627284eb006605a4082822904462894529980d149d069652f888d11162964aa28a5c82d313ac01987330022289c11c84eb09ca29540118745287a60345284105afd2078c082800d2b565b0a082c40f09d632e412f81e309ca1c5c0828d6d189e5704ad482351a6a5b0c2a085f102d25c644cb94950eb61fa423c955e820b313c0f18cb92b52570411a841710e62164387840f09d6139425b803302e624b41ec81a505be04142c28d6b185e398c72f8e6108a6065433187090d7e169c69a80c7037612146ab41bb896e176c0dd448384de09fc241458589620f3497f936d15160bacb8c938e882f13942758033081e35f47428c4f1cd634d41ec84b1079a08b4021823525fd0dee15e96ad058d0cee03c8416842709b49cc41eb832a0f34a8741d78a625442082c105285907261a883c48363254c2e1413b83364fe2044c1ef0f9900ce01980890e3204ec0f58213111e222c5af833b03ae17641bd86492a8a53f4350852318360ea441481c90362046c853897e86f702240f5813b2c4a2c72109c08903d6589471741eb811257ac0f5813b2aae1c94308837b1c92390431f86330c7a2dbc1098e5300f259ec0bd8dfe86f707ac04495570e4a1844a7e86a10ace04ec019888f11162d7c2c2837b2d7e5b445b2852300f2306c1d483b91992046c85380ab21ed0dee09d888f16be222c2c281eb0112555c39286112bd6159c0198b6b136638f403c85230c665d64109853130620dec05582b910d64b0a308c13b011230b4611888b0c7a30a20f5c13b011200ccaab861103d630b4447888b16be0cec61486e3905e148a308c08907a3181c39241eb811204ec3638719006607aca7e86a10c222d7c3718855111616145b585232d7e0f4460d851d07522cd425b81b1032604722c2c08929fa1a8434f86990e4a57acaab856702761c4c01995450a6626cc29197692eb216145cd8c1e8dc702240f595eb0aa204ec5b78e492a8a14cc72982130f2a46946ff461182760224525888f123255145b741eb827607ac28cc0790d8e064cb13886b08a907ae04495eb00f21544386813b0d8e18444b08963129a27546b3857f0afa10ec430879503d614644d989190cc62d7c4a29541032a0ce228cc0892bd604ec01985190a62392444795e516bd146604496bf29fa1a849fa84b7285a078c34c85d90e26146471b888910de50ec6b041eb8112)) (q (ReplayFast.packedGroup 6 0x7c00c8a61023e03ccb6c91dd0ca62c4a23dc7ef16122bac0f4860b0e0e281c36285a7118e26344aa940f03f507ae0f58a210e2e03acadb8ab883d709040758ab9003e0064100811713e24164adb40eb8e821d143a4873b0e6603ac0f58b1329e2090407581eb16262c643f687410e762014aab94fd0da65a7c56f95eb160214a40088019258a4b24298857715d6445c29980a483d703ac120847b03d6124450385e316122c64362963928aa262c46387df15d51246294955716122c6476995df160227c438286b9092107ae0758a210c8a03ac23d8241140e2c64aa08b3f153e298442c84d123da274c49181eb1519178e075824111ba551438f96bf0bc62b7a348c19b117111fe0c99406842b2124bcc40eb842a11fc3f880eb0482215c5018a092bd65afcaa288730d2227fa42bc47b08fe03ac23e8741003e215c39288c905ce20bc493c933144d23261d485230a3e0264273847890af08540c9847b08fe1fc4100847d04821d0400f8019161a21cc42a84d72c722384473892313b247b44448a5b0fd60ea4464811710ae1f8417248c99d9e139c49e485786d60db411f84e71532115c20f47f188fe03ac10a86c3111a282423d82410fe21f7c57647f183c25f3c46389f3131656f4767447f8fe211ecb12821501d611fc4358857013223243ca879b1471232656e8797145d215e10082410a52004400f80192a1a4aa408b80a523aa442c077857713d111feaf596252d3e11fc3a2873310a64b2a23fc7252c4a2104440870103f6174c9ff865a81d703acaab87f081d711ec42b80eb2bbe27ca075c8572aae2c3400c82150402007c0908117102214a476981e104821b0cbe780eb01de11f43a2802307be474c23f91d681d7090430c82013012262c83a80eb15c9215eaab82150482249c42b888d09ae21ccaab85291da6078457e88c901de1c342d3860f2d02314a493d5df08f5215e44689ec842b085442b955711d328744468a2290af085442b847b144623a449395451321249e4938991911a2872493c9df13ea14a439d8733124e57acb5f85230e4a285450c8a17013201e450587b90f362642474ca2313ea11ec23e824100221d0400f873b00320ef41d983b90752277c05182e5141a282c507880f00ee0b2c3f99136842b215c46e847b08fa09040088741003e1cec3998b3f1a6a0b9c40782150fbe23a476795852a1a0ef4082803310660b2c4ee82b1047127764b589d50fe62c343058aec93ab4dec9b482f725d125ae9bb936505ee4b92474c011003e4fca10ac47b167e007c69a88dd048200444b5942d042a1a8408293f31a6a031c3a0847d003e2cfc17395a50fbe194cac281532a1a00cc165882b0e8a1d2439d873310fe1214474802706ea28dc5188a3502ce28ba4b5c01f0032051c08c48dd88f61e9600c87a490af11ec00c87f110ae1e96a7e87250d421e9242bca1f1116288a3f8c7410e8a1d2439d873329e21d7e46e8b048c931fc48f0464588f6577c3af447b8c8a192442b889b10ae11ec324871f12d526fe3679512924f14a4008852b00321b4c493864f137d215e42b864908f61c7c4578b12924b2c4c44d8b0488f711ec322c6490c8a2c4c4478b148c8b192432288af91262c62322c8990c9111ee32489d513ba55143ef847b2aae28b4503447b848211ec2f18469115e182432248af93d6115450b464594021544492888f1445178e2a88aeb13e22884304892488f71b24120864529fa1c94af586a10c0e50b4073847b15d627c44578b0088f7154423d85e30b4e289223dc46912c2235444789f308f62a82516c88f1411289e3f08032944b223c5764a01911e27ca4eecadf0c92223c57049d590ae19244ddc89b12d7223c586493d95322fe45404857ab262c22324c2410a52004439d873300322b4442b8a2d12d6279c4dd8abf014e1ee430a879b00f6458c8b0893d28961924af59480937f028c2cd49bb927a564c38f8ac8936f1b2c2358ca292d7564c5648ad115aa222caa28acc90af215c4f3896b159a560caa28ac892d7215c4f385290e821d143a4873b0e6620444b594f12c2a5a7c55f95eb0a66520496149b39aba08bcb0b497f83c231524b5c81110ae279c5688795157e5854a43485790ae24f65668ad111162b5242bd44b124e1f845af8abf024214a4008801f003253f43ef95570d9a2b0407289f9014a52040658856924f14a429586d30c9e5f92492c1e103265b32490d2b1307a4a6248cc0ef10e6186c2f3475f83361d7a48ad30f122a4bf48874915a61e0fec887475f803e00643af4907a14647d2472c9530b791a462d381e10e1a28044ee8a092d02237cbd645e791ce276447189630fda135c34885e691931f7c5734645834e007c00c9653023250b2075c241003e0064090861901de03ac08b907523ba2b6c3228afe918f182c48348af80f20692455c71303d2523a3c8c8790f2109061208ac315f6223c57c485780f243ca3c8c71703de523a120c2410f222bc43f7c7132b6d1e969fa8d35285a13ac0a38778848329e41208aef0f2257ac578479195f6223457c424180461d141ef8aad15f2004439d8733003219bc42397ed0f222a5422683cd275a009c519826504764d1c983824104d608b452b9395073a28f23c8c0230e8a0f7c33797ed0022008c3998791004e11bc11d819124751e4633797ed15f2) (q (ReplayFast.packedGroup 6 0x295c3c989bd07660eb4af5955703d2574cb61816d07d2363a3c9c9bd07660eb43988d8e882757acaab8190866f104c19b473187d21cc4522949b08051cc639883e98f260fa494b8a5d07ee0fec92890f925450fa61f283e907c60f9c95d925521f2486a3c9d2a5252a1e4c1f683ef243243e49574a5da52a4a5c1fc921694b71ce4a52440388064a9492a83fd2435100e52d92530806486252dc3f707f2484a522d52d148a10141fd9252948b4abc1fb92609243496c95583e525391cc639891ff28ce0034b8e473180925d24398823a89032484bff8a45090249da4dec9bd0a2e295c1d683b307620e74aab95eb10e253f434e869f0d421b4c39288810fce1f643f2865b10a61ce441e8eef0886527c1318605002a1bfcb6149bd8a2e295c1d683b307620e74aab95eb10e21bf4380962529fa1c94a85869d0d3e1a84b6181f92e6600540b689bd0cb6110c8c8860494b335e46bb88911af9295e1d983ad2e6d2956b798c1294a70b8c3e982e103e61c0a528d7412f312936b0b94df2f2915f6364894d11aa588c2be4a4b8ea60a1c9f34a498e5a4a4a47ac715101500a601488f4936b05143bc406380c626d2521d14b226212348a046d98db2290c6724a47893a5d2448a4a45affe4a5a521c4cf09a6395a120d28704824a12517ca2f225528fe1439254947b094c22040f788c603da51dc00d014d1b960cf86e494730ed40194a2f945e4d4a465c8cb276128de194833126a928d618a8a33909200ca518d13b04f64e82517c28725a528b6336977a944b5834075410f89e2043a511c359303d287e113866b0cd2287a510d0910502437250fc7c92aed287613b8a1284270afc109843a8083199c35186992bee5d6402085a0943310a41af9086942f0c748bc476185621d8250ac6fb03f9284e3ba973a941f0104afb479f90261e7a284c3210a11283621490ac931715dc4c54a099412210437c888094171a64b4d4a09a15e1d8cbed4a03807619a433680b52f5d280634c972a8fef5c443fb49ff89823ed2232c4651b1927de396872f100d27d6315862f1fb527ce333870293db006400f811493d71aecaad49e98cce56ca4f2c42b085a1bb24efcfa11c363b724eec9dd0c4e188c5de49dd976e18bc7ec49d38ae65112260c4c1202d2546310915e893b254424e8f85244e0ffc9244915922a443c98749bd802a006c08a4915a75624524ddc75d10a512764a88f8507ee0fec914449b893a126a145c29f0515216e42d94ba9323208c302498f80f2458229cc5770a712636789822d1ba91ace3599804931700bcc0b48b9899e57223aac61f117105963aa816492e300e4539484b87e6212a018c2f90061125e1b0849692b7050cbb8493d8eaa47ea3f8c52d0fe11e960d487a4924757fc075430d861a5552450c0c511411f4e06287d291d30d54a4f87371f0510e621c948c91bb37a4bef48c988da5982463c6c912e122e635e958e91570e244ad48458d76211203ac6bf00e9215ebb0975e90131c24b5147f1aff603aa3f7c85d2a01119e2338d7e8f4b023cb4c479189963c7a38ed1d1303e49d2382d54d14d11b1e3c082a7137a48e22d1c259088113de44588991dd50a2e02f92ea84fb13dc08284fe841b011c2a685d5041a595a139c3631fa9084e13e8213261a09cc13c92f884fb0a2c2d1827d050a4ce2145d2d1259e0a2c96b421384d609c410946b98c162f42324c237046a1cbc00582e48c8b3c6c78c888d1e25178eb978dda86bb0d74841454387265244123447b88f649c418e926288f70c8418c928284830f949274219a4d64a2419092b882771cc4ad640eb8482289c10c813b048203ac23d82e90022007c3ef80e500ad11eebb6944a827703ac43c88ab137604ea120c21902761d7c2f182198fde03ae09d80eb04322acc4468abc84330864aa282190e3e150c09d80eb0482555c55389e50c2a14644fb42198a86080409d80eb0482007c00c8ab7043205cc3228aa72d3e1e5423d8649022e279407791de8c932a9c3638ab72bd614cc5578845155519160758ab702765894a4345e3a90e04ea10cc0eb156e04eca4380eb156e150c09d82410a5200446ae8aaf2aae53f44fb86d30e4a2a9cb4f86070f2a4b0c28c853113ca08645554543827603ac32285431546223c55e45438a8603ac2f186450f4a2aca322c7910a85178e2a1813b111a03ac3c88abc8a8704ec47480eb0fde284a268d04f006512463a895fa88f703ac3a087450e921cec39994f1156d07ae3cc957e827704ec0f580eb2f6e2ae209dc1eb01d62ae43a087450e921cec399847b0922134409d8a210a862b7c8968cfa8a871344120847b03d6124457580eb15722c243a087450e921cec3998cfb07562c6436085510ace169c38688c71316263ca2a895d1ea6152407387eb0bc62a7c0cb88590a864fba2f1c0110e761cccbd18c0714761ee411c965d08de564a268d55708f5124623d8aeb03d603ac55c824109222c2438986d509a22b7c30485e31442066c27797768bc707ac12080eb157229842f18741003e1cec00c8201023e477432a8b1310121922268d12d2c29124612080eb157207ac23d8a610bc62bac294801f00321c74268811f1da62c048ed90750a62262c56f895d09211346b2084d08bc7039c0798ba114411346ac48ad088f70904075847b1571124651081eb0482) (ReplayFast.packedGroup 6 0x170cbb685a88b870ef451981472e6916a61de88330c8203ac30380692abe11bc3ea87db135e21fc42087e108e651943ef84450a3e0f3caab84ff042a0894bdd82650e96004c042866b153e055c06380332112350c6b081f502ce16a42e1879b0d2205ac81a871d1ea23c3c45c8f8c8d233bfc7be980d1e85170e2e1888d1dee3dd4c068f3a8b8734bc79c8ff91dea22e47b945a98b521e6c807816b205916a679a8ef1301a3dba0b3c1671b6636f40b58dcc82cf2c840b3421586d6051c0a5821482cf36046c38d831b0a059c6c644f3952e4c5220fc83b10bd102e1de95090d22203a1e7c7df00d20ef4ab980e717fa194c372912d2aae57b4aaf8ecf2eda0354a6b84731216023420583cf00662bbc2588af1045a28aa046c0d5013a1b5cae3808d2dd1102e520840b14f901a63f08068848b118c70d817b0d2a16a2034c76b2cce091403483bd249d09161228ac300d24932122c03300d20bb492a4069958600cc03482eb109901a657b83bd158601a43b582450066350c3a987db018e1f7c408812110d227542fb802d09e6181c32a86530c8258c4291851f088a12dc2e185771426107a2e1d39d05e24d8a20fcdb31b5e302c6d68d930b4e1c1c0ca85c312a6247c20f8db889e70ef4561806915ee1dac122803313aa17dc0168d4310d21d4c3ed87df102204844198a9314261fe42798ece9527159c2bc85772c624ea2509c0510eea335a4eac06915860ef46a188690fb61f7c40881510286148c28f8833092e1fe493a875305e247f450d906b0ace15ccb18939c90d30ef413882870ff217dc0a890ad0a3e0d8441945f7a2760bc489742458ed62bdcaaf8027048a061c01980692abe009c54f976d07b63b3c99495eb000e0ef43ef8ac31022350c3ed85f70582284c0a8809f028658c43e6886913aa12c41788aa512d527563a98a1b154a275454982eb05964e748fe85731efd2a4e9b69375079a15cc54945f7844a17dc6b182551885284e1de8d4304d21404408812105822a6c0a8809f02861f344348b3525e2479c5098b6111b52cd62588a97154b2ac4552861d15510916aaf8245000d14d659a83f10a692d868f392f106364b7a59ad23305d648aa3b5cac3077a28cc59a876b28f600fc008946504462bdc1de87d50a460584013829710462a7c038874b0d3a1a7c3c64b5fa6f60c948fb4b35aa6e51cc59a404f805e013a5abca9f1ac52cd6a328687004e557a2fbc0190e7614ac29680eb04ce19042fb47cd8a5a1f3258ed36723620bd49d049a393460e5a57ec2ef05f64de257bc3bd10562bf457b4b19a2624dec58ac50926552c0687791c30a12466257dc29b15f52bf6159852315ce058257dc7812f752a5e4b582ed25ed286e9bb82eb273d102e5588a97160e102c1e68a1b301e041257bc3bd158600cc577803315ee0ef45618af095ef0ef45618af695f32bbc5788af785e20bdc93a4af1a49e0bb49264aefa4aa49ec175928895db14ac29685fd01d52b9e15892e295cb0b8c6af82e495c702e41724ae19f021ffc3e985fe95b7283c2cc4ad7953e1d2a561c3bd0a3e1f843ea946d157b5dac559c0c303f52abe82786b4955b46ec8d682f7231d2aae804888d20152a9e05c976a93d71c244f54aa395464c249b782eb272d2a8e551935d05ee4b72551c2f105da4bba54fc875109e220254dd2cd259e0bb496947f98ff2275699582eb266d1fe617b82f1264d1f362958aa301d51c766a4888d1a8d15ae3ff80eb0ff1125654f971719ba13546a744838c8251ba1ecc7a91ac9088637e8c031ac902a662d8aa7121501a651383bd0a4611b47678429084201a427084e709d212dc1748aad077a0ba40548523088a551411083d91af6120c24a8d9b09620b2c2cf8527863e4caa241c5270906305c4468c148a4f32f44468cba89071b1454d81e11b3e22346d043d9845a0f641ba924e87b3602c1ec422185d202a476682210bb60dd42cf984b24e9088673285711daa0dd4293932723e64d7c13883331a5620849b440699d9e289c174822109c2288c07384e709d255141de80691092148c84480b5028610ac210842d085211b408f80670a821ad42418ecd132e208438e8e650ae23c5c78187f313a9120e122856b0cfa5b3a034d55f1d9e289c174822109c2288c07384e709d212dcaa283bd084210a42368849028601a4766899710421c7473285711daa0dd42938483225d1c7617485db06ea086492782f10e3901a61de954501ce21240a185410fbe1c541228aab2d9e07d424a887f0f9a32cc10c847b00d112566cd8dd9182232dc6bb84b103c221cc0c982cb092a567c105422189ce13a41de9465155e19043b39665044251ea557d37d12152ab62369464955708b4881924f04ea492a553c03f02ad02a697382df303e05740ab80130016194c0544aa38c8217fa550c03f12152a7eb8b8d12953b1b440384a998c3e14c42e04a95940253f2540c381220d077e0ef8ec680e354dc038951294f71f0c41094c694f321d4ae687d08e571cac6aa4a7394e629e491883f1271929e61fe83e5245d29ce9778f4d2441299630c8d8494c70e048464a61ab9a0b9252fc1e12f62384a52ec3db29961cfc00d82e494af169c404468f86e604d4094916e84f309e4347926884f309e4956826d24b909e6138827924a5291603c8cae937b2d5c4458b5a8f27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x583a3b4c5a70ed116ae60c8c170b563f4260ccd231aa612fc68a4c178996135c7b14ba1a4be34724bbc0790d92253446a8ba08ed31c444bb88df12be38522d7c5af28be5dac3b44c1185f24952605d1b726120bcc9b74289851201aa603c22d20dd168e42e85a298073b7c2988edc97fb4c648e182f326f521a63f68868975b604c8bd4b4b975a2d2c03e8ba6975b01e403b8da29743580c2864b9d876205da5cdd39705f24c2251ec85d14792e3695c832b24f52e0e89d939f0aea4e725bec7eb28312dbe9bc93c7064e4d4a5b6c09d2f711fd689d812323f909263e080510eee0cac12497110fe92dae26484bf19b12da64478be696cf01e403d8c1696cb1ddc5d641a1ac820682121caed0485119628084648beb1cb42fa4a79893e29e229cc7510a711ace35386b296c757acbb44a4b805a292a018c753006105e638a81788a2b034428a4b61af82584259ac5673061179e43985e681eb072c07a4af7863e60fa578c8792a312b96a5c85a0958732944498ca8821f29c40874aaba04a224c8144aa597ca224c5f44a97830a581a549c45b03692a4644a8f9a94d31c5442e97c894a324cc01946958a5614b434a4a41a77a4dbc198920484a306a4128843e945701dc88549438ad6250a255c4a11706129a087c1ef09e212ac08742d98bfe03aa0d2c6bb0c12069216bc2d905ae1d2c012885d2365286e28993b489231dc42928490875f0ebc0194a13908205aa3f9c80b02361fcc908406b8d6a538403549d58aa218244ae95d6870f0e1c1c88b6c935314c469749a78eca1672282c9970a0925ae171800b047123168fe951f26bd184e952851325110e6e1cd803283db5dcc76341eb8c2607aa088c1ed0222009245cd56b027121c6a238871111e035c8174871a05a225481a48698c1a321a426c26b2629047642a84df023920ee7f6888b1fd5203e46181408ed75bd432e47698dfa1bfc252471d8dfa2202103c7e7006504fe31686c900f203bc09f82068e0b47b43f980f10e0904fe409862d0aa229a44b08967129a23142bf881d027d1b963728897112240d2372d033111a40c234ac60501d5035e06b88950d29035e7e2888d1f8d033e06780d68d2b3f1c44d90348d230c441e145a98b522aac80245a98b52402228cc6150a3116a6aab8c890d2234cc2d48fad0d2a401c0348b2b0e3e3f5cb6887251ff6181c28c4695a016222c8044691a012402c348888f1f591a46aab8691200e5514aa094fd0d4221c4c278c1a8d23222c80545a98b5240222e1d4c3294d16a6447900a83d71b2403e81ea8acb228438141a183421394be0450590920c5421d448f8ff626a2241c03f2945119610a846708b6116460a416782ce2a42203c4071136225475d44079d6a223c75943cfb0723afc738433d912a226c58b421588ce31242328ee8838708544468fb31f4e070c7e242159f523f1c7da81c38c3a05aa0c6d7c71b51059e44d888f1bb101a61de8069079e557c23987df0fc21f6ca3281671056569c3dc87390efe08540b093e90906101c0c6923b0386072c37695132f99063603483bd0a3e059c415821502c251b424183cf0fbe557c23987db0f721f84a328033080e548c279846f2aae3b3419e818d0d210cf61de80692abe11bc23981671056085428f81612aae20841e787db0fbe1ee4203952302be02d49f4873d0e722bb419e84ff01fe4b04be694ff091d125e3fc826b04de17da241c06902ce557c23983cf0fb61ee439c846f2eda0f6a203c7db081617d210ac16700d2557c23983cf0fb61ee43bf87392b4e1f7c04881c7038a073437695dd2f99059e3f0803302ce1f84034955f08e60ef4a3287d510922acc57241f183e2085417b82f9238908566b493a483e34c6c97d82fb23290746910840725f5063677a861d1e29059e034955f031a22040b381cb091d059e0c6888100d2557c0b381c7091d059e0c6952300d2557c23783bd0a3e059c32096a92e15059e0c6888110ea1be403483bd0a3e51b43f0955f08e65194237803321120f3c075816710be358c00b85651be2123a0b3c069031a0f3c3ed87df2c624b04aaf846f077a548c440887507b61c0437c87e108e6519428f946d00664224aab8167132e53840e1848e82cf51946a1908902ce20cc27987830f0a170c35a81c32475059e06394650c0e208c0a381d10386059c91d88631b190746a708211042a13fa0c6c7e100d2557c23983bd28ca1f543ed87df08de147c1e7887f03e21ce439d873d10a6120c20f818d207e10ec844946d209d063671086d10cce1cf439d840b02c2055c41181d1031a03e4529884914a1074636895dd2ada590c0e8800900161e340cd9170883f1b4420f41f180d2557c1de87db0fbe0f3c2d4882303e2214c368840b02c2107e0e3850488171da476941f18b5201a41de83cf2abe1f7c3f087db0faa11cca328823083e1ffc38a851f092e11bc4d7887f2aae1d1c33587450816294c27f84a90dfe07cc0f889a72ac200940b08997008600cc2798b210b8736246c0861d1b0513ce4b584f305e2286a20fc46f083e0ef428f880f308a0d6c0af8033010a071c0e281cd2112159428297d90d6916a643f87e100d2557c23983bd28ca1f543ed87df08de147c419864101d616a4113946d15ca22843a58013018619ac13290530e0516a61de883300d2557c3f0847328ca) (ReplayFast.packedGroup 6 0x9bc0a78ddd9e9e45ea136d355263209b49de431d863a35f261ad74f270d0c7618e8c351bb32e3484f4c35863a125c61a826f2e9e60ac1ce80332d6e2ff453f8631102e32fc6839039110e37b428b92b09bab4ed49a6826d2621341e30c908f204d31866308d069a2732fc448889717d130d618e831104de30d46f64bfb97f62f825afc0d329fe58ea20cd73124a90c7624b87df0faa1f8403487db063a28d420c816919f66094c13945b0076507405393f30f4e1eb405d8d652a7d125e7e6816716be344c24b8da58636101a6c9d33726be0cac9d14d139b26059a426d39f109a4d4267dccfb266e26549d041699a2605a499b4d9396be0dac24bc7df0fc200cc42480b5092e050caac44979a26125c9694cb9862205141df4b5f9f9a0c740b3489d9b4a2d7c44e88931bb12d7e6ea88951bb920c63ad9853106216542e48df8941b1d6cbf3978725350c764168d7c80030c741c98917122651844818000838b017c0e2846f039a5de22f1c5e3118a266428f852306a62832462c781295916165af88c486f316142f18cbf06f223125bdc05f16f656ba65bc5850bc632fc1bc8cb925e1266665b92f122760a1c9d0456f933213842b74335866a4e6a027d13b23fa4e5c9ce93a110d6013a682cc891a0a44ea6adca1d2219167e2cf8d9299930cd46f74283850610a46ad4ca38f0e5d74b4e4b81852a3d6c396922c96f711bc8564a3fa21a28fc95b48db96fe2dec4468b808feb33243fa45099946236c8778509238537fe09291d69bfb01e48864dfb9bf64482682cd05273d334e9c78cd325e132ee65d92889b2b15dc6ca85e09bf708c48a64a1da2f6048c8eb459f8b3e46fc091920a8b3f04c4095916c863f0c7ca498a1c86370c6c2cf4a31a71e10549cd4275946209dc13a915083330664ab04d1382d2344c9784dab9b5649aa6fcc6050cbd37de886917b02624ad26c0cd81233137c6809900d111a40526f7c8871d7137b692a926b04da4a9211bc237046a1cbcb704de99f6a3ebc4468fb29bcb2ecc5da888d175d36ae95b827b221936966d38da5112236aa406c0572d8220326e6cd5b0a2e0a0a6dec14f00765bea4d5c9ab277109be935910d04de49526d9c19d2991368e1ff93d893bb18b44ee4d9b838e07e26c9d14f21de049c87e4d179a2e4d426adcd5b27b6483419a93c69b1f53348f349b580ca26d26c2cd85279e15e48a64d87a23236162b9857522a136068c68271238135fe9ea9315050e453a6bed25524d609c495b43e79af24bfc1f392269af30f941fe92369adb516c05a974b01ca35a60218c4e87b31d6c1ec428385064c5c890828f26110a0e6b48283050a45426b5c46708ca117c63b4d69a7760a1c8a3418da7b64de4198920c82cf059c0c64d2b9a5646626b0d1c323320cac8d04d5b9a7e0a1c8a990fd066a452a69fd31923ce0cd49884a2f9a7e28ba6abc25f04c2004c9804d3f9a7e09c413d91209a9f44c48a9833121f934fe98b915104de4d4a5c6cb8d24d515ee8be86390af534ae8e1833322d928de51b935526560cc48f74a379a5628dc699c32b241d34ae9bd833323ed2dde74d8b770c323a7268bd3d70666482a3e5c8750eb61f2a689c26f22751a1ea7394030d0d1fd63fa91aa9a0b04ac8fe4cd387e248ca666ccd319992496a7889249a07376c4478ddc99f733ec1358277262d33ee969828126a5101e2038e8899cb03640194ce185d20b8266ed2b724d63de48eb419d8e2e067266bca7128590c6e18d91f7063247ba566d3030a35149e20a8acc86370c6c2934cd3826a04bc8df4c899912453c09690fc99a30afc3c39686997732ec8eb4ccf893e20fc1f04acd8eea150a492c92515992b26ac98b0d1592223c5844b6996d22f92651d1c3064246625adc0bf1945017602e852296ab2d645ad888d16a9162e70b858b0e412ca65a88b2900fa2ee2666d0ef0266444a664ccc921de049487e4ccb8d3a1812664c129025e45b2663c12f22a5286e38a83590bda126cc0e450b8a16286a662d5572c4a02aa660c28d04ea4d4a65fcbdf17ca22345f34003a262454c89583190726245c48988f91206000a65ec5090642524a65dc12922192d7e5af831d0636483a65cd3a1050a4e5a65bccb722420a3498b4cb7850209fc8a8416982d209fc135912a8eef1dc43bb93529967450ca4c823081c7038c0194ca386aa58fa644c1350252482a3fbc7770fee465a643c22710f61f4262ac4e90a35314eb90887914a50d461a888290be530de1a287cf186114de3ac803904de01442ba8537225130d60a783c307921d5c28b837098630c0cb464c2d86b2129256bc75b044e4c1402f923915ae237601d94d72952237256bc2a7243d288e24d8a22942f1d9c1118ad68a2b20b43ad85148003285c00093e6821300d44a08108984f208c60e48319062165461346298c5227d631289f48d731ae45e44b658a125c445b24c2b8ece0c3c7ad46298c52188cb774c29838e07fa613c1550cc118a65e48629176d30963b29630984742cc5f14c218d7e153a60fcfaf1f8214c47d14c0985d203925fbc2e907912fae7a58fe10c3e3ff25bac61f178d29165918c6d00f63022079c0f317ee01ec5f540f380ee2912078c0f116ea03b40798baa81e32cec68f80f119b526a669c89a91a8d306669d8d490a6234c2173c7c92966534c1734c178076)) (q (ReplayFast.packedGroup 6 0xe0ae82f902d200043e482b9060a3d7417f8003074e05543e985d70b1e1eea001c001060a05740b482b907860d041ca87c91eba20c4b7582f905fe1eecb9b8b570b1e505400185d70dee16c42d7816f1baa26ac13688171a0e221c81c42ff860a00cc1b982c9018e535ca3682ff121e243446c88ff05720dcc037878f2e6e147422282932ba608b40b981c72df206d4624415d8fc20572309c133024a482a284d1ab238646641358af722d9057617c816902ba0aec416852282bb0be4309882b000220b447c8169044e2bb40ae85089217138427382e091bb1f243d7d76b0a3d184e284882d05f205a400088f91a6a184cb1781fe8c271f2448480ab2ed606fc318902b06dd142617c8169000201a415e848f8f9210660fd805701860b920aec15d2b82016cae142f982d200041138fcd159220b420c82bb0f521ec450f8d63153e123c04385091f9a1f84019904f05f20002284cfcd0fbe20b4564875b0f1e089c06394d7260a050c46e95232ba621040b983cf0c2637a40e18fcb1f823cacb72844d296d123e7e687e100661f7c15e904f05f110667e6882d0832059a135d1ab233209ac8c643219ab2123c3dc431984de0be6b16805710fe5f2a15ec0b92ab109be84890b705f241520b4c75b00021f2411383190a1209bc0b49737057a009c3338a9f1216249c19087e713d21ebc50dc51f1436055a3d7c0eb0f5e195a4f4c6670f922d5c32e87f51436147a190c1692e6e0af40138667121600043e480330fd2413c2e483210a3e288c0ab432180021f245ab83211bd607a44f44927937e05845ab490b8002197ea36851e84df142418c875b00021f241138305072a3d7434a890b124e172413783b70742427cb9081bf10f2030cbd5865f0f565f5485090e106664182493c59f02b22d5a485c50900020c6498283a104df09bcb9b450986321d6c00087c9044e20ac4168aed0a121ea415e874b153e009a47cd4d71abe4c12284c82d02d20c6400080690fc22d5428f83218f9251b4bb580bf0fe90c6600082271f9a2b24415882d02d2059c3d483d9143e0c640b08fcd0002089c5648d6329ae4c14ae981f52a4620f4616815e86333f341138ac91ac61f840198881079e20f418c904f00ae5f2a18ccfcd0fc21f7ca6b93052c7a07a402184a519a60d646448de504ea226c4478c2284eb2fa444a8be081ff142418c407184ea01c499b40038e3a175a000c00101fe000c4938fcd06422066157852286430004241800286334e8c40993a080072b9c49380ff00023f34280800302424a240388c5b06420c64284c819103a4f6a18cc07106321422038c27511f1000e4938fcd15ce03fc000876704462d5c5808269058a009c62d8a9f137e4a2451b881900061f9c3eb807112161a7434f936086430c8440c937b05de470a573c92701fe00047e68ae7072e5cda573c00101fe249c7e68ae70ece09a47a34a37998e470a2ecc2ef2261000e7e6850116ae19742ec8a37025e35c40014b158a463f32580c8a316ae2eb494448f9998244aa1cbc2b10a450c661cc8003122e23e41cb935526f64f6c18c8992872f02bc58a432186420e5c48b88f916020bbc58c4ae786262b9c2914a59824a0bbc8fb4a37a38646648d090ef0f822d924dfcccd227646ac098939e924f23c400043219b26358417783208a1346ac284919891e3316c23dc7e11e890dae02288f0863b1f84a32424998a2328207fc24901fe3f341d08dd8849328dc07fd483000103760a888328003092452c8a3500020374493400194b2344c23d831d1c0e296451a82491a260dac29180270286051c576850104d203fc70482e9197a26fc0004cbda73e4d449eb9113103232f2704d74518850dae18d836b213d0c86995832126f5381e6898fcc9c0728d406c89269c033e8c3048fb89a27296462ec7e1124d2fee62e89c28d0f00ec9f942498d0e092452c847b88f6427a5abcd1317f51a1e52c86870fce249e57780328d0f09245ab8a59146a0dac05a831d1c02009c34382e9124e0002343d82501ca516cc138a492d96011c01d8687058138065ab8a590a45151e4df854696af09247e649bf902e207c9d14547a73e20649eb4249863a29642a3824888f711ec6c94547946a1f7c3f08b5700666094a2d98270016422424b960f10fe0f6415f88330582009c2398547137e0292124ce0114b228d412480b51b49380618e8a59146a0dac05a8b571c01000628082690a464a2495c926b24aa49ec65e8001221a1d4c15d92b696af1f7c3f093f3304e609401d82c1057a1ea45ab80269c03296451a836b016a09264088a59146a0c7413487df0fc24fccc1298270066011c021803b05821ea43d8882b07b2358c2798881107a0f3c669853525a6448496f9319262604d412485751bca223c5e04d71997e032c6f84a5994b235c46ec4df99036205c9ed4b8d8ba61dac5c68def8dfa53126b8c31d074229647e64b8d8fd21f1c3b54a59863a28de1d283b9171a101a040c6c501010c7618e8d70924f4ae440c9288892f424485b82eb14110c76493831d092e28dc1de83a7171a29626f6d31723820bcc9bc4d75a6224dcc17991ba946f28dc6b8c31d2e6d28de24b83b300660ea4417831d171a35dc5a48a3714fe189431586191ae635c43188d74946f0ecc1d487df1ada28dc6bd431d88320c7424b83b10066) (q (ReplayFast.packedGroup 6 0xbfc32e89790bde198440186cf0b1a217c34181c1295d0f5e7e6850102310e5e0188327000200cc7e6851f06b62bba0aac36f064e00c47e6815500e10dbe193803100e200041b782c118b61fd40ab8b5686df1f0c53d877b100a510c65d8c7f16ad0c9e0188fcd00e200043e183ad07420edc019880b100e27dc5ab878514920dbc2f98327185659946fb4327800201c40188fcd07420eb4019880b076e2d5c3e188070f0a29241b783950e7a1cec52d89f7064e0ad46ee805b016a00ec4ad8025189e05b4b658853122a23ba193c00100e200c47e683a1075a00cc53d880b213e0edc5ab87c3100e1e14524836f0be60e5439e873b11ea0b0c28b846d004e2dbc333832710360e5a193d35126ee0c9c9e243978672379cc208c9725610dbe2d685ff0ba60dbc6158d5a86df0eb43e184191bb90c7e9ea914f0aee4f3217fc2ff103e206c9d042ffa73e20749ea42e39e922faa16cd13105e6448211dd199238243bc4c591bc80e300044c380312e6e08ec67d876700e108eeb9b8fcd130e1f0c11d83b1074e202c403855f149218d42d685ff13ae0524a8b9463145d08eeb9b898704760c3c6be423b80660f0c1a2823b05b230ac6d542d99e9e360211dc8a31af900c63f0803082ef4c5c11893ce800705dc309800282334adc8eb9289063e49aa038ccfb00e200fc11d403182322a8401842d382ee2964001403180022094019803110921f0c20c4031823200ec0008821104a33ec01980310fb61f7c03493f3057a609405a80bb016e422424b955106361c0c43a856b1af60afc236827d0a3d0b2617791be85634de417791c082330ac40008825104620840188c5b137e1d9c11187c30fbe01a418e82c5004e51ec54f8009001615ac17188db063600444e48118856300044108825058201c4018882300d20ac44df8b54856300c403487df0002208441282c100e200cc411945b056235b4982831b09e635dc6b9862516910ac603488250ffe2cfc5aa8169a1a632ea018c7e1006200044128f8102d108f60658c7a82d305a45508a35016a050c3434169847a0004412882302d2316c0b040d785f214c406b8c1e847b0004412882100e20b040b340318fc200c210cd49705c500c60188aa100620004412882302d2316c0ad416982de316c4df40318002208c049803081530bac9ba40938a5614b416c40318fc200cc0008825006202a46d2408790fe1c0a018c7df0fb6000441088250062208c3e187ff0ffa05a4113835b114215ac33587db044e35943f080330fbe0b040ef8093010e086482782272f9652a4bea4219844e535c4e181e907ae12920efc2f9006605bc15e80cb02ef149c8b64169800205763f08033104a2bba054d305013f1f4cb90904f04de5542018c001104220940ef4003a3fa049c9cf400180021f240ae839700060c2401880bf0f5d00c601880010006057418480a880630004001839728e20c243e48031017e5dac0df840d2cb621e4a91823d28f900c6000800302ba05a462d8b5705fe1fd2001c3970a02000c0ae80ff02d200041b7830b096a0afc236802706722a7c04f80310432427a04fc36f096a057400187e7058205dc049809f2cae04841748cfb01fe3374164417786de05a41cb84b502ba000c15f8027153e03fc236833905820004185850116ae0ac405f8031287205dcbb7403185d233ec18b82d306b20f6c2848031233246ec20a91b48a1328c499b42b186de0e5c0ae800300020c2c174850101fe0ac4284436f872e0574000836f017e23721b7c7c906de09aa2a3c7c918a50dbe982946d06dd150e0f48b988a4f46ac09691be82bb00042938767072e0c140ae83a1037e002ca7c415d8002316c3b3830502b9149e0008397096a0c141d087c91862106225ac169000635f4b9b439782d23f32183c7632a4505a60008169018b0c243b38c5b1bc622c400580c485ff0c2455042f99bd227fc4478895201d05a63ef816885c3004cb5342c9a66e4bc49d191fd19664e72018c393122e5184164803125a64c4429392fe85934f6c9a993c727621ddc20a8542856337fc944426b957a147a0b4c169000609ac41982b100010ae613689f285630b043f087c90562054420c42b18fc21f2416082bd083109ae3f0826b000223e4247800084eb5544136c5ed114109ae001816903bf33ec0b34169800600041ca882f0fc21f240b483b9074a0eec6188407037e5c840b78d2b1a2e030c43c812720c2417ca1f4169872a20bc3f087c902d201a41d48c310fa606fcb90860103be2424b208d7d16aa35ec19791d683bf28bc2cf8b5482d31f843e48167145e10640a782bc80070004001816903be1f7c7e6839728e1077e0b48001000660d4184875b1e4220ac0ef8c5b02b602fc20688b103b9077e000800302d23c843e48309060e077ca3882b10a36525cbb541dfb06a20ac4df816f9bca09d4447889b17c505a6000800306121d6c156830d02bb08e40058049018b0774206400385f2000c0b480c502ab0aec29140c5818a1f9c000816905f20574001865f1e4e5d3c2a397371be209ac42685bb11750316000816905f20574001865f0f920b24019904f04de055415d851b096e5dac485801b018a030c24d870305c221bc43f8ccf09d62454b7c81df096a297c67b415582ba1d6c00087c90fd2000c0b482f90cbe23740628c350f75) (ReplayFast.packedGroup 6 0x1a5411c87b902de055468288a315ae48e42cb858906da10d421b87e11ac600cc33590890d6908e61ae88210d2a20b4147875b00021e0406e82250fbe1f843ea8d63006619ac3dc82390d8e0acc91c85970b120db428d885b057a10bc557423986ba0a3c00080dd105a1f843ef823928b656fc933423990421d6c3c0882d0d2a08946b1866b0f7235643f080331aca1f7c11c84e728ca0db482788a1072d08e63ad8781105a08946b187b9153e1f843ef882b2956499c00480130472528451a86d706a61034bab851a86bb0a3c462800086331ae45ef428f81ba000415082a7051e0c6441583219a0a05ba18cc28f1f990c2e1ed913a851f000415082a50a45095e2e9866081bb000406e828f1146095c0a7830b260a533c18c8825077a101c2ca818d1a9e0a1c0b34319800203741478257029e0c2ca67831111460f0428597371b9a427a185c28f04ae053c06e88a307560e9c44e8a3f051e095c18883ab074e00041a5815301ba283495a92b92c6a475a12bc319051e095c9828585061601a4203425786320c2c06e828f1146095c419815106dd095e3ad80dd06160c64190882b00021e043e6828f114608941ae83b50fbe1f843ea8d65006612d412b83cf045a424c5fd44b5a472057a1dac06906150c6618580dd051e228c000878710420c64916836f93320d760348166863300041ab830b01ba0a3c4518c5c86170a3c18593050002248c1ae836e86170c6401980dd051e228c00088c5061603fc7e685e315dd0c6606c828f81ba12d429385af06320ed41d594650066000414785d9080e059c2ca822d079d17664ce8d57037e21e42148423018612922ddce930c163a42147c5270faa037425a85af06320ed41d58033105a0004203816708320a3a04fc09f146916c62ec90ee863303742d89465146a00cc82783188b631f8429345af80d2149e7e685af0a4e12d406e83b1074e145c0199737213e519469f822d11dd16be2d78fcc8b2b165498c45af8a4e12d406e800107620e9c01994cf2e6e427c147899d0cca355a147c18d14820a3c1428d4f17022ff42cad1e706624b7a293cfcd0a4e148c25a80dd00025cdc84f85850612231419143098f920c243b3896a864703fc4cc90ad085234fc19191fd05024832293c0010a4e14e61a9851e8a4f037451a87671e8d14264858d56896b03740008787096a2094411815b245a0d5c2418a34896b00043c387c30a1212d2285c7870f8614261a58806896b3f3400087c30a3e1e1c1b08806891f16e42ea8d9505e50f5e6fc881327ad0bce9e8920906624dd216cd1f705e6479a06ec0dd07760edc7e6424d800208663e194d482bb0b6487740dd849a057400080dd054a20cc329864d096a309410c83d70c821f3411287db0a124c14a6b88a1049e0d4c4a1866b153e4acc06b91cf091d142600080dd07ae00cc14b8aee896b0f5c019824d02ba000406e82a51066190432682970f9a2124450800100660a5c827826f10921f6c247c2252aa2151cbe5824f1ac90866034824c81bb057412680010432123c15380dc891f08642478c5b058d123e126882b02bd114e700861d0c163e7a1edd13105d64482054d31301524e7210cc3d70002086414c8033091e212210cc24d02ba0f5c03480330f9a2044134812102b65aac4158653058e51e402780af0f9208643e494790002093c1a98a170a16035c9e893cf276e4f0c4358327910e3f4a057c04f0b0a0ac419380af10d6144c4d183da81af307c06b84159f5222347d343db8ea21ca43ce85770ee2454a193c32723790f5e3f0824c815f4ef48db80af26dd08c648b891328c2240c1eb823127a24824a66937487af4c646c792de864f4f44057937482bb09340008823064e05720bbd461127637ec0bb8a4b26260c96017853882bb00040ae89c10e2a09343c387cd044a1f840348d630cd6101c2a382250f0e1f346b18a9f0fc200cc410806910460c942a6865915b2316c1638d43154613cc04d886b13a505760008357049a0574126800110460d5c3f0803318b60c96424829902b50936000824d12460d74192930506df161484f43259f9a000429182a302ad0c8e19193a319924e6a191c32506464f221b2c9150c890d7611287c30f0e27dc52d874a849b09347e6431b89f20db2126c00106161a54126822506350c9e151815e8637114c291430b80020d8428f8fcc85833f3400082970a450afe3ef960e855f183c3128fb882ab000c2ca87f482330c2c15e40899e7e3fbc8068609203d01c60f28702806328d43f3803304de294a000c071006200043e18fcd064e04640aa88f514f6202c40385fb0bf21cec39e87830582022429182bf055e5e0215fc523004e199c51a835d0936147a044c07100623f34193811902aa000447a8a7b101617ec3e188070e761cf43c182c10be62d5c4df8819057e28d40138f8106ba02fc33387e710f20224bb742c18582050cbe142c1816a148c239802718b6199c160805b007602943678db282ab046419380311f9a00041b2851e823300c47e6832700e20dbc40c8155064e00c47e6807100020afc0138667023223d484f831b260a20342a3411980623f341938001023228d41ad851e872f546cbe5411980623f34038832702aa0afc0138a9f08da0dbc280826900020e5c17487e706160d9c27583d702a20bfc08c43d787ae)))) (q (q (ReplayFast.packedGroup 6 0x27c916872d253e42b4a6e805f012628d428489890a3611bc051409396f6148a018c0ff2e6e0de484f8309064632da001c05d01ba000c3ef87e1006600c4049809f82de0be42038585260a08f2049c001009e000c01882250d2a1f843ed82a30532017406e851b012600ec98280b70b0a21e46b2825304f9024e0198299013d00c600187d50fc21f7c3ed804f00020a8c14c82a700ba0374112878719a2208c0498d631aca00c43f080330fbe05bc0ef82d3007602da018c66b0066146c4858a352112305a001cfcd009e0004151851b015e0a9c07f815d0532017406e909f0b0a1f2498294b100060d9443f81c10fce134401841c185460a64153876b0cc21bdc37894b30b26086c272968729c207040ee415d81ba32fa0aac1e9094d013e02e80dd000205543ef87e1009e05744168825077e20bc12693051146516c131825f2a821e2c301820d0b3a0afc18d828305e60cbc6c3920a863720b4417859d1af635fc6c285bb16ed0afe5aa828311b509360aa815d105e037402e804f0fc20efc412882d0b3e2d5446d94651b99057602781550fc21f7c02e80dd0002057412688a328b641a4158c99902cd09360ae80dd0fea05ba0aec04f02aa1f843ef805d01ba00040ae93051146516c834826313321e1c2c28d7a82bb013c0aa87e100661f5402e80dd00021fd40ae8b5511b60dd42c291fd2746142419a415d99465194424404f82aa204402e80dd000209a4027930502ba0a844128295053a20bc1dc84071a9e06342ca8a410ea600b4435824d0ede1e2c129879d041a26842ce82f311d615dcc198fa7088e3ce2126c7df0fc2609c3ed8001044a358c6b2866b11020f3c41e83e51af2432c02182be82bb013c02e930502ba09342c28406849b057406e815510460c820aec15501ba013c02e9305000205742c28cbb11b505763ef87e128b61e1c4108c5b0b8e099a027c15501ba013c41783b90b3e05ba027c0dd0fea05bc3fa81550fc200cc02e80dd0002013c46d85852e4206fc3e988790026002c061815d049a0a5c013904f13e509366f182c6843711b4aa1415d8f020a94adc404f8fea09a40aa87e10066204402e80dd000208943c388211046024c6b18a9f004e24a4163856f2a6e167402782b111b62b64aec8bbd178622345e0415580ba03740aa8b571ab61a441b7415580ba0374000826902aa0dbc150829d06220f1410c8b8d260a427c6a7818d148221ac1eb848f149240dc5ab909f28b637c413395410c4a3544076920a82ab356c06e8b56815f093402ec00100ba0d2c112815d053e1a5402f8c2b015e0cfc1a3815501ba05bc7e6882f073e1f6c3ef803305f2086c8218dbd00761b5ca0e831b0b32541c507431b844a1a8c354878b1aca583a10dc0cb1f9a46fc6ba8bfd0c1e18943108887051e3564811415d82ba017410d83a5114620bc05780010696055406e87df02de059c17c8d7f0c42183c312828f1ab2408c7dc888f20410a3e7f88ff3111e3e8a0aec0af000201741a5833f068e055406e821b105e0e941cf859f0066466ca32859f1bda29fc0ae8d7517fa0a1c2bc888723ce2f0c2ee8d5917a9086e7e680af800201741a58695068e055406e83a9073a0e84057828f000236f482186d7044a086c2ea85d30b321a8c354878b295607149fe867b0d5d086e10d846f0a390a3e000805d015e30ac1ce8033067e377211cc7c1135902be02e83a10752055405788a3046328fcb9b421b9492516c13240af80ba0e7401983a1075200041a5833f068e055406e946502ba37b46ba8bfd1026221c50e8be680bb0554057821b11460004112805d02ce266406e805f2b5e00ec1ab835d1f9a4fcc3ed87e1057e007c05c887910ea3594b9a856b04b20c6a10dc0dd00ba05bc0578fcd0fbe1f84019816705f20e0406591aa80bb02bc0aa80dd000208c411c805f0436228c01d95af2df6017419386d71066174c2c3811906da139c13287890dda02de3f093f3006602ec05b9089092e1c0a10dc231000202bc11c87db0fc24a7c10d423982aa02bc11c88a31332037465d8b54847308c4057815501ba1fd43f0828f16a908c6057815501ba0004b9b8b570472017c11888a3007656bc1ae96fb00ba1b5c1ab81c52d4a5de21abca21216d0c9e1b0874f251508c60008155015e5cdc06e8b570472120c10dc539146902be000824f02aa037411280af05320a8c10d87db0fbe1f8401982310a3605bc56482f90196358c6b2866b064e00ec15e9089057d0c9e28d80031a522ab48d5882312360e1419391c284631f8401987db044a0d841a98695146a422424b8d6500760afa10dcfcd000202bc1518299049e092c1348155062e0894280851b096e0d841a984e309d603fc19c821b0066350c551886b207a35447cb887303c2384c46f892b09260f3478c421b946a03fc34a82e927f620d454f854d04620e4c9d193a125e24e5c9ce935f0ee2086c3a9886b0a4a1f04afd40af8002055406e836f015e32ec0b740af8faa1f843ef87db049e089405798270e96316c54f8027058d02be3ea87e10fbe093c11280af052e009c51a8a9f06ae1a546b140af8fea00cc408824f04d20b1c566851b0d2a20cc1a98a1710ae02ba1b7c0dd19762d5a1aed0df21720a04849428fa8ca266211cc7f5114626620aac0dd000208943c0875b051e0d7441688211056) (ReplayFast.packedGroup 6 0x35421b6c8532475000e317800286d718647dd43659a125c7a1b1c9970bd252b21b0d74d02ad0bfe19c8891112e3d7a169c2d311220bfa1afceff111a3c021aeca6b17290d5e38c871a86ab18e42ce43358cce3012197c71900010b0631282c0857f1a6c15f43278e122eea09ec60d02790a6e307829a84330ba410c41c588e60712191c2691ad50b8e35d957a848b1c24122408d81b60232141c609050505de228817681130b8c044432182422772038c66d00e10c7e1fb8d78863b162ca3c431b8dae2db2188c6ad0d650c2e2ea8c2485af089c16b4245908e0912046d59d011909ee3fc8a9a805309ec0144309895a12e217fc8971f350bce43e965885a73e644468f96859b18745d3414b897e052a160c7070196184215fc69903b25944a2042b9908e17c209ec389019603bc2d3813d115622f436f95648563146477c42a7897a24c2141c5310e120a0a152c9d512a50a7e2d385510c1225d447240af8d7602ba14dc0ef2ff222f406597f084fb1b2413e4299908227aa145c95328350a1e5618c76850715444e7427d8e1205ec29894d90a9d09ce78d863d1e11099e349954a84c725dc460824f80f25e4a126d5f90c05092e7d4888b1f4d037626180dc847b3e94118c88f1fe907ae4a681ea844b319c4458c6a843f2154382421b869a0f1210cc387070a2f920e9c19f08e2074a02cc80300b1077e2658b6a8013078c004801903ed00260f181f705c2002400b805b19ad070662b8232834f186ca76415d82ba31d20c6cec918e905de62693f082bb3f3c2318ee68297135c26a8cda82931cbc761414380fa06ea099d10725220a1c927413182a60f1206ec0dd23263cc208fcbb31656211c5c240ff83c2179c10540dd8f22131467e40d78c5a01e488940b78d965c1a057c7090aa902a6883928d0aee4a42051c17b0d11027e096813321d1024e098916a80bb578c393403d807a01dc03d8c82807b2f0403e8b2e80632d9c6dc40038c462ea2000c001000600c41a4803d02920a7c02e8065877e018e3f083c680bb0004018803d053e000c1a4922d0f1642b4145814900ba20bc031405d8002000c018803d02920d2414f922d0f1642b4145805d00c755041a4811b18b203042fe405d8002000c018803d02920d2414f83c30fce0194856805d245a1e243c587390e5a46243308593295e1bb402fc853110101760d3819f2daa028a01ec05d007a000c018839500020d2402f87e10066018c65c8ddc80c7017c018882f00020174001834900ca0eec0b780a91bed017e7e6805d807a000c018839500020d2402e83bd07661f7c019809f1bb9017601e8003006200044768231007a000c018839500020d24032829d076e0eb4019805d1bba5d2c274851c80bb00c41d68033000200f400183950692019416682670f1629246ee97e1136900f60009489006300040018031007a018c241806520d209cc02e88330fc2052c474857b146900f600080310006018c0329069007a017c45182b080bf0004018800300c60194834803d00be28d44cc86eb0fc22272031c001000600c403188a306aa00f462e8fcc80c7000c0008355146a017e018831d00bb3f3401ec001000600c42918a190a3d00c600080030062017414c805f00c600f4057405f85462c5202ec0310002000c02e805f0126018c057c065146a02a6ba580b51ad24fca04fc7e11ad9024e02f805d0006000470180638fc21baa02fcfcd000200c4001806500ba017c049974b013e11b413387890f161cec0138667000e1c5c3bc80b5044a0864bf080a90cc217f438e851f00c61394a708de10cfa2c82054d70f0d9e39b4538409f98aa5342049cfcd0006017c0a3812100624c1402e8269000201942808523054a11b401382ff04ce19bc3c5820d15de05dc48b839925e22e0c4b8939c80bf3f34001803100ba28d4a1c800100be2d6c0f788790dd61f9c7c4806504362d5c1bd89bf0572009a02fcfcd0006000402e8a350dd602fc01894390f9201945ce821b023e0dec01386671436058202ecc5b08f60b02027cd85063d00c6001800106aa0d7c027803105320a8c51a851b007602d49f98fcc8063013c000824f0496000c1af83550062017414b8003146a02d47e68001044a1f6c3f087d527e62b240b780330086359444083cf135e334c29a84a125fe0e1496f9311091a3d8202ec00300020d8c0188fcd009e093c1aa822500ba0b1c51a882b016a2bb40b787e127e6358c1ec8033008622041e7830b09e620f409a8a7280bb09a4000829b0ece3f344088003000208943ef87e10faa0dac564816f05f200cc3a58a17019620d470b91a1238246f48e1891b043e1f042484031800200c4001404f8002000c1b183550062013c1528297146a051c4198fcc809f00040018355007a00c47e6804f11e20b1a027c001000600c41aa8225049e041c0758fcd1ac62a7c3f080330fbe092c1af8afb0f625214054850301ad00f60a18299146900c61af851e80070004027805f00ba0374001829f185648b485690690f1600c43ef87e1105e0efc049803d133a17643324093853e410c6de95690dae2b6a01ecddd006500c6000804f00060a7c02e828b00be41a48568c2b01ba0f1c1e18311060a5cdc84f8595031a0a14520846f014600f40ff40038002013c02f805d01ba000c91690690f0e00c43ef87e10066)) (q (ReplayFast.packedGroup 6 0x163c341416788de11c4173871302cd0c863898a9d02ce3a1c82d841f0fbe1eea173c2d30cce1b440cf95bb10ba1ad42b1966f0e7a1cec43f82e706164fb45a3868285cf0b4c181846f08e2199c368819f2b7617a442e86b50ac659bc43f8a9d06420b9c20f850486432a7439e873b0fbe51ac0e39557132e227218fc563062b1cf439d818b2d6a507479943038fce1f84169819f0da2199c18195bb2d690c0e01882ff8e263f32173c6d10cce067c53488a110ba1cf439d95bb0d6a1c0caee856301862d1a169c19f2db50a4e25983ce850b46148cf8285234d0a461a183c2841345dc8bd82f722e502067a788a51bb900c601883b1010104ee1048629177a2dd45ef41119eda0c7c1fc83e32445036631e87f1044100f639296250cb500c63f087e700620444aab87252bd6589406c86072eca5d6409d80ab0f760a4401e82931456117c1bd42938f7612445f2429181561eec2358a2b07b104ee05587bb080e04ec1c7959711160a4a088c8ef06060442124c88b19ea311c13f8d8a841327d4104423f871a5fda104c3211fde188480640df81be5e220dcc07912a1066e54c89b10ced05c607788688277329401e8392822300c429183ad0e61023e047972281e706140b8406ba17a42ec03540d98f26020629180318062427437a83b101b23d647ab9585060603cc013846d08e62fb4b34867d09fe55c40408c4281e700c484e87010dea1bec7ab80d907620c0cb34851f21f20d8418a847909ce0b9a040c1ab2eed00c63f08031189e34d406f96c103c65b4caa08717060602040138007075a57ac0c389c50a3e04145ab80f30fb20c4c08896cf10fe56944f985b7027601cc66b413b9606222c5854111a06e403c2438b09160e0df43138a7119ae044432e939281e70c0c01895412da6313c0408027000e11cc1d695eb138a147c0828b5702e6078c69a8717088a1c2c18994d704921b1400096cf01e621fc16982ff06fa27cc0ca83cd1be216940dc927720f21c1c454848b09121bba040c0312a8211e40188c4f1a6a550438b95cb1e4a555c04040f389720b4a040d7350336072c0e3851709d6316c84380810276265cb9b408191021be41b1973680631f8424a8303088a00c4013846d000e1f9caf5808106de3532040c0f316ae020422892a11e4640ec243899a81030b4c1048891194a020419c42099952405c25a8f5e81e703cc2288bf9254103ce44b8339111a2fe47cc4031892a1f9c01882092bd653f439286d30b223314bac87bd076603cc8b08c191352222c5f98d370a623512104c0311a9a0dbc018c7e7092a0c0c1b2823f2bd653f439286b70da61644662829104121e4c1b38031092630521b3cdcf090636fa018d82f111600c2104d759088a0d9c01e8209202640c459a8ff484130e4c1049115305e03b421a4393991a326c64187990aad0d9e1b3838f04fe01dc7fb9015166a40ca1c7cc8b1932320403d879b0aad0d9e3cb888b2e720a4e91f976319090a461488da11b3a222c6cf42918526123c1bc888b05210a4e6338f8b1ef63dc403b8b3485231a5c88a423fae6e12541b283030fce130c1c98445047e40ec81b8b071942403c584887309ae064cb1c80770c4e11fc47088e311ce246481688d5118627648108667037a552cb3b86b70d1a3fc475988890ab25acc23c87eb021a568a11fc49506ca0c0c3f384c3072607842228249032609fc4db8077092e554c81c8b0b161a404407380ef096e3c8cb8b88d311ae0e3c3cb9023073a1e8c48082912df20a4c11f80b704560d9c81797e305aa199c36796b32b450e4e3f384452e6e0f1c23d8891194a0e4c809447b99520e4c80b43c7912e31841c98df086cb12545ab95eb29fa1c943f38b2b0da616443038cc52eb20d941e343d996560d961b28be5007a12421b2c365165a2e44423847a86cb0d941ec888b172a2f345e1817b00fa53da25ccd0f250912563f096c1060611bc4e295570972145c1ce8793098623bc25f92a1092a0f345ab8d4d213e03b42668c59240512fe25f8cc3174a0bfa25fc4c505fd12e625c9557060623bc239846f2aae130c4e284bf25420f34268903717c2375c1c7928489a34a845fc8d4c897f11cc23795570986271425f81c703160bfc1e68b5706de1b940f08197099e4a148848135116d13165fc836e89870b4c228c4511f2112fe4e284bf2e3a2c8225fd4a3247512e606f8189831207fa1b0cf5701b20c0c0e38360896b59c4ae744a38326183cbfc961b11a21a2c0de44978326554c2518204891f3e3401e848e892736dcc17449196562f2c5e083650aad123e7b98b351ef9120e52a8b351b6911ee5e48bbf0f3601f4193445197e23e4a21bcf43202e404c7ee9001032a21643cc8bd6886b0e743cc8e9686f70e1c88a437984d20dea13fd63903265c4a09dc13b137504ce099827f22060a3492e430390f207a41bc9523086a129c28f830300ad10d62708df5085f5b8c578440787b22cba124cc6104910f66596888b16610f5e2ad855f0cb50ece1d98b40878f26f45ac43b58f2e30ea1d9cb4511162d0a1ccc713282e15921cbc6bf0cf10986130825f0e7252d21c9c1930e0e1894a74427f82660a0413f9114870f3b146c68f190f323bd21bad7c117b10756a4d946706ea07521bdc79b2f4d0de643c96c486df0dbc3954375802a28ea1b7c88d1122) (q (ReplayFast.packedGroup 6 0x2a3c4458a88802f00c4019801d002e01a40d089e10426299c0808a4f0fbe139453a98251422045406580ed22c9084e4f080310066089c111800f003a0ea442480e50ba65afc2798a7d0c3218ac53b967514dd06860188033044e088c007801d00d2068452783a904034fcc42441a180d227840188033044e088c00e8017062e0b2c1bb81a11422045407684d323f247cc8f183b90a2e241c51441a180d2003c00e81e32161042e4778053030903ae78d810b01d63b9a085c213021633d41ab8f1315060616af5801129fa1a84392803103c634d46f3942d2d86579c2758c1b0c666082085c10b1dce03ac78d410b9e360d5c7898f1910aa084c62381930d96099c06381ff02162e44af5943503423c3477989690cc6229c4fe8f048217084c6238267018e015c76b81ff1e363c64018803304020924085965b2e420612133c3571e263c6436581931e362154b1287252bd63bcc3038f0d0cc6099c5c8853313fa3bf478287090a62229c145426786ae3c4caf58f0d2c4a3bcc39281ad1e3200c409080790a323c143198efd2eb214c459a960122fd08fe0c997f7047e2384289958084bb5044019421386ae555c78941a182e60d5c78995eb1e1a0d5c78994350a663bcc33b8efc830b51cc040410b800e3b5c19c8e1311c624442678031138a148c1b983a11cce5c8448e80ed24f20cdc93b40eb911e3c6204dc09d013614ec1c387bb1a85006600c871900d223ba00fc1e72a710066aab80191e2601a41e740199022555c4774011803200445128ab9151a007c0188033004712c4000401f80322b22008c011003357ac00c40118e821d143a4873b0e6653c43af8ac90fbe03ac03480110ffe208c00f87f0802303ac38a852d0cd2554457687df006201a4c13803300221ccc011401f83c6004400f803101ca07ea00cc10b01d65b4400c8ac8804751ec0c24019944a042c3ef80110046007c3998019006201a407292f31a6a06841d4947b14690686075852d0a560682085c10b04262ba451287e7156e00cc12e800109622a1212ec55301d5084e39d87490e8a1ccc3a094f101d6505c008801913fa555c052821304ba18cc1338adf13e2035c50342679116226456a425d95d62264560421381d61d0439980310e4a18cc3f4410b81d61d043a287490e761ccc2dc810b29e2505c3d989fd2aae099c109825c84cf2264457425d80220064052852915a22b1455f89f913ce1e54298898e821716e408580eb160a2bfca0b8add0a621ccc39d87b316261af40758529002200644fe955713de0294502862100f24584431886b21a225bc4b994371152099c0eb410b8e821ccc38c810b042700c43f441d58ae6456a0e9c17b152506863f889ed1321061600f882f0b89059e92b82f124f9045e9da930b05e24dc2085c7410e8a1d2439d8733124903e607c8cd91d0a132c73b40f981f2131c82040f99a32132468540f5897a12ec67140f389da168ca9e40a1944a0682045c4e316c101ae21684270941019630d86151f49018e169819f0da2199c03580632b761bcc37a80652ad20284238808b060a02f62538421294d022e54b855b0e7a1cec39c87370116096427680bd0ef61e9c1e496b101f255e401240bd8e6e1ce439d873d0ab6022c27682590cce1b440cf95bb0dea1bcc42e878d068a129a050d56900ca2a5c33386d1033e018cadd86f30ab601ac39e873b0e721cdc16980bd09da0c0c54e808b04a602843d582c281170f043d6808a817b156c42e873b033e28f422085a304ba1e041ba808b877e0c6c1e04065aad2018c2ad86670da2067cadd806b10ba1cf439d87390e6e01943d687df2cde022cba480f5230e10f2045c06500c6156c39c873b0e6e1cf43d6831b00d6507c42e87e1104a5bf41df40658cce1b440cf806305fe56ea031c73905a6019405e806307be005418a4063817a55a4045816700d60b4c0cf86d10cce2a5c07984ed00c503ce43c885d0e760dd42b186b52096018a05ec06501161b4439c810b2e9202f4079410b8e7a1ce4396806b2ad2022c0b383c9077e15ac12c885d0e760b4c43c8a9709da2d842b1909b0f1903ce39e87390e5a01acab4808b02ce0f241df856b04b201943688667033e29a439b974907be1a1400a801b03aa045c172842106e10196045816700d655a40cf885d01e6110c12c806481e755a4045816700d60b4c07983c92c923b4a079c0f30852022c035885d05a6042c1cf834f0f760c7c3c6410b80d655a4045816700c503ceab4808b02ce01ac42e873b0e721cb4169819f0da2199c21f94e104b21bd48c383bf01e60b5ca53408b90ba1ce40cf847104a628f421f808b17b6559a045c2d3030a042c0458314821711c40cf810a830b11c442e819f04a610fc39c86d1030a3814ba481d2830b01ac0b383c50da20b4c0c596490d05059e0cf873d0e7637ca035c85d0e721cdc169819f0da2199c1818a9d00d6059c220843f051256ec2f486b50426158c0c2849914c1061639e873b0da2199c424830b25821a0c43f81852a750a2642e819f0cce1b440b3843f088200cc82790890932535a0b3c85d29c2096412982890876413c982908880d70c0c54e885d033e1b44333846f08e2059ca7082590f0210a421186f30dea1294822909500d6435487282810875059e238846f06062a7436882e70642059c743905b038e) (ReplayFast.packedGroup 6 0x51e008887a82870044a1240cf80221d2a012c0110049005600c80cf028614cc0a390170f2a027469d8015191e064caf585a90e4a2d8c303863f1b86400c03e846b118e05ec7804147819e57ac29981430b521aec3318019013a50d4aa28713002a00c4a7e872516c61a64303863f2c3e222c64690011a7237047be8193086e25fc75083a72b7d050e00c81571116033c00c8143028e252c0ab879505c6154400a816313fa32520b1c0cf0032050c0a3894b02ae1e5417185510eaa01f44fe8b631b95055e00c80cf0286051c4a5815713fa40a4141855110260b8a0abc14712be252c29886bb0c3e005453689fd19262d8c6e4879900fa16020a3c9550f46066a0a1c019019e57ac0a19035002a57ac64d89fd20362d8c5368dd103d625820a1c019019e187c04e94350a665514af58713002a00c40198795111632746a4819329fa1c944fe8b630d3240743dd8dd32c3e01f423583831f1e231c4bf81731d5e07fc1d381512279033e00c94352bd620ec04e94350a665514389803129fa1c9434c86b70c0e18fcb0f81431fca3f747fc8f731a5e21cc0f080ce828714cc00c94350286222c7ef41438e4a18fc00c94350286222c7f3414380620064aa285330e2653f434c961f286a1c9430386b7013a57ac4458f751a620784067886f1a01033e2d3870d0e12198c4bd81b112da031c0ff81fb02e658dca944019813a50d429995452bd61c4c00a803100321c340678d2d1fd23fdc6408ff51fb6064c33186bf10aa1c242d394fd0d32587c7b884d710e6078437796812eb6239c4e885de819f0064386809d2bd614ccaa28713002a00c4067903d194a404c6a890310d921c242d385310cc653f45b186991bb6587c03e8f972f7a21cc0f09590819f14ccaa28713006200cca7e86992c3e033c0ff81fb0e0254a411797cb0101033eaa280310a661c4ca7e86992c3e50d45b187bb0e4a181caf58033018e03540a994d7046a350c3cd978310c605ac6e7409d9a6a53f439286a1028e50b200cc0112a8a27f457980191a7a34d4af3872480335514299801913fa3ffcaf590190a62409400a8c91286a5d640c9872516c61eec6e3807d08d61e6c0a1894f22c10066a1a89fd1fc5005600a84732ecd005600a80692aae5cda00ac019002a01a401880332aae0004258809d08de1994261409d806200cc00084b1074e007c0df84c303d25edcae996df294d01560189464806f0de47b987991f2d00560348269006200543dd809d00aa5adc3238160802b00541348031006e1924a728236806f004400a8523001e11bc0188037017204cc0428091283a066452e84990a3d00de00a852304d200c4614899711d2055a00ac52308de01a4134803100665194844884900aa00dca5580cf1332058c0be8cff149200641888265045a0054845885f07ba1ad497681cb07da48820bec2690062519401980db1091033e008800f08de01a41348031010a071491a866d019e29220b1cd43051a0a044cc809b85da446a01bc031006609a4a328069109201546a1827b04ee00da02ad4ad2d6e1eec2ad85d50ba6565201bc2690a4600c4a32803304f650a4424846f00d206b46a1899704e2265404e81c7013645f496c830b244207448f292f507da00dc3b180550162149497694c3107a058c429866f02f90b9e0188aa683a3074497841998022071c0cc42d78892118479742d385a6368c98a42d387ee0fec991414b82963a3c69342cb88ce11946d442a7afd62d745d7428b8d4a1aaca5f4289802229c49fa4267865a42a48739064849315dc0144213945a0394b07801b07e9068684b90990e0504460d081110426183c30c900c84270c640d0cbcf0342185c30d8bc683432f3c5e2862f1ff9044680f86b90c4a3ffa00bd4fd199600f2007c01702222b3c088800f002e22345694111867a003a010c45b095a0a9a007c00f1616005c563888f160d003e010800f082607e41459528820304441f3401d844e088c7ac8a32802f005c0188033003a12c41098000803b040400b82230452092428b8915051600c401982490a2e0004133822304520074ba282890ba606844904267844e088c114826715150a2e3a387352bd6214a133c2270446099a144c2490a2e08a41db83e884cf0f8c1f592dd05ea462a124c01d006200cc113822310925d142e984f30e4a036c0d0c1a1040321e484041a193c62ac43178ab4803b00c401982270446003c00e8069040206840008069006200cc1138223001e007428b824907c60fac96e82f527e6462a124c069006200cc1138223001e007411493f31515068603480310066089c11187df304a558c4244101802e089c11484a1034209240808213156104060d08069044e08a4018803304461f7cc1281011515092601880330e32008c19782270452128403489e3006200cc111800f003a09243ef93f315522a2c06583eb230909261138229094201a44f180310066088c007801d0fbe4fcc55485c50c4a20bc54341a1844e08a425081a115762ad410988911561084e00b8747044600840078735045257ac209836c8343005c0188033044e088c11484b102022a2cba285d3022b1c9400041018202005c01880330962088c010800f091a4c441f8800108264902080c017006200cc258822704460084007822926da4b7c1f8922b0826000200bc01701d6))))) (q (q (q (ReplayFast.packedGroup 6 0xca112c2e928f5087e16a803281a30344019420b85d20efa102c2e90781076617483c2835f0ba416f418585d20f120bcc39f006505d617482e481fb1f9401940fb85d20762074c76510a2585a072c019004603940748b69176103a604e8d511a46223c6a940e581ca2f9caab85332bd6329c81e89ff2066064c70d80ea81cb03945d8888f17c90396aab94fd0a6650d4af589fd0d6e1c9407480c701ca3f3c63a8fb11f4a3eec7e1885500e90396303888f20263fd48189025032a0392074c7250c0e07fc0b980e9111e404c7fa903114ae4092074cfb11f4a3eec52b8fc281cb181c0fc817314ad02de07d824280eb182429887090cc602bca0d895312ae229c4b681af0ced00660118713006253f434c80e50e4a181cb1295570066061405b801919023fd47fb8f7104fe58e46da88e30132230c29183a11d2a0afc7a097048033008c05b81850e2600c4a7e869901ca1c94af59557006600648198c9920623e2c28c827f2c7240646e788e30c66026446185a90a46032c1b9824e8033008c05b81850e2600c4a7e869901ca1c9430395570a020064652889f161e2c4481e819300f2276c7cb963911c2238c46a88c30a1a01d40b9817501d21c8c0ff40e5b082587a00cc0b7030a00640bc820501ca064c15c80ea81cb00640c280b702f208144e694fd0d6e1a6439295570e26329c105885512de50dc4ac80e5191603f4c2081e104490396392860729fa1a7434c9557006200cc38985b9019614c401e961f032a16fc11281fb03f21ba426b804311120394ada8b7c840b2574a2a87250c0e555c36f86dd0e12081464586332bfa3242102c7250c0e5894aab80310066064c03c8205096e147428f8445013251941b9954b0156440c46b910d05fa203a0bcc0b7030a1c9430394fd0d6e252446881790dbe1c2407e819300f21434aa586712a8d03f605b818529fa1adc34c87252aae1c4c6538c8b0c6661046488225043e359c07e8c331826596c19c417992d253f435b87252aae05e4105c20b108254a40fd81f90ba605cc33b8c8a841727ac33c8c8b02e6174c0ff417992d2234445e89490e4a181ca7e86b7032601e4286954b02e61114432886b03fe148c33a857f018e0dcc0bc40b7830a1c94a7e86b70d325894af59557003200c43898be7165a2f945958bbf10aa064c33182dd2c3e2f245d1870910e6078426b820b12d202dc075420b8e2251544e6892f041622242d280e70fd6005a16ec6630326215438887130c6661045e88ba30aa225144709638832b284ca9441858e4a181ca7e86b72c4a57acaab8019001e03ac0c28b4117fe354c6a88d451a5a1c3c42a8463108e05ec03c86890d26065419c8b971a2a022c69b86331a7a087c66f965b0f7a22b2045c0b729ea075a011c36d006200cc00080231f2212c4075402396060db4018808b004608d443c81e92a460b6ea53815509c25b8cae94235a9ae548c5248cff0f921d8c0674023846a0db404580310f921fa43b195231f22008c1b6423586da022c11a8f91004700c4019802301d508d6018887903d20774a53815519fe2f6a107cdeb06d105e62b685690281022e075836d006200cc045817883a30bbc17591bb18b64c420bcc0231f21022e1b68879011605e4440842f2ba505e61b690390142352c045833909ba065c42c97b717be21e40f484a502aa0f2cc018c05203e0dd407782dd06f605e4b8d841a82f313740cb97d081170db4bdb8bdf207202846a5887903d200c401984e102aa0dbc16d82dd02f2022c1d094c11db201544c697ab203e03bc44391ea81170db443c84e102aa0dbc16e82db03d212941ea83d32f6e2f7c0508d4b01d600c40198b030e9e0de464f9037066a118c80f84551fde14fcb59823503a2527404581a32e6e109c4c68a631f2905e61b6887909c205541b782dd2f6e2f7c0508d4b01d605e480f80ef06f61d3c64f903706f21b2cbfb84630a3223847f788d5041d0de61b684e10e9e5d5c1bc437b86da00c401983a1298201544c691e886f3550c1b6417986de0db4270887903d2301419a85ad02f21d3c64f90372eae118c866436f86da21e427081552f6e2f7c81c80a11a9607a401880331d621f4c1bb84df01da0dbc1ba8c050d4e1a9483190bb16b60f0c013844086eb2f7c6a58eb101da40e426f87f3203d0dbe4f9833524390db67e49037111e40e2181c0e1060508f611e8ff686cf28241b382ed05d642421b3d0b705e2422a1b2c2e928c90d8e55694d712c90d761049289249e535c1ae4361806229421aec2f124e90cf602181f5297e583a19bc35d171d09ae018803310921f2413540f38e3e03ca197c0310066031c02a8849065b1f24190c03108310c6e18d82fb05da43aa18dc31b21d90c7e3dd940b2d6d0c6e17a912e844b0894634431990f200c45bc40f3a8161fa2008c01101e50c560088eca81170044045417f802205fa06fc01101bd043e008810e86230044ba34073802201ca182c0110f950c0e0088b5e85ff0044643419d80220672171c01119ad0886008822081f7004407d428d8022617a04ac01101290a060088a7084f70044bf742778022270a132c0112fa908d60088438845b0044a9341eb80222d4a0e8c0111191072e00896ca834700440d141c5802252a20cdc011188506660088ec082fb00446b24163802251aa0abc0112839) (ReplayFast.packedGroup 6 0x7de02d81f6834f1b143618c48820b0fc40829557185d04162ed8e65020a2dc4af58e630a66397c38494351cba14c435f954513fa03acc288e692f363982085c8992a8a03aa082c1050216289c075410b820a00c422f8e5a820b069c66a828d1cb20fc4389844907aa0484007843d189e042c07581eb00860e240828213030a3442085c3f10fbe069c66a828d1cb21124090800f00a603840698c2f05c6502c085961d1cba396c2578dfc834f1184075838907e21194a0595571cba30bc03c8193034e154c730446587e211240908e5f2aae5894af58c2f1cba0bac2208e6288c30fc4aab96252da230bc72e8e690a32398222fc8931cd5112e62d836688930f54206808087e3176c73243d586f207a498281fa871f07e40fd804306d90a36090800f0bb6399421e828d1cd603ac4498e5a85e70fe4ad740758d9201d20e8c2ed03a102f643c80bc84ef0fc401841838c12295a0a3c38f0061024627697c1028e129417983d5019d0216048808502ae07e40fd818304ed08a6114883d019d0a960ab8702853f1c3414f423f8c1e1da207fc4d701fd074e0698514824b183c2988125025e04a4152941a832b1c3c3ef95450e3e223c0ca84cb08be064c0e98bc117961b2411f8bd30892562c36f86e72bd62cac1418531110a0a7a224c88f032a117c0e9823f2a8a1c7c5e087df17962f4c2a886c903261c3c47188e712c6152444289470cc657ac595423faa8a1f7c5e5871f17825e7c595827d1725074e0ca845f0996223c38f81d3047e5e7c2258feb2fee238446a8c211de908fe447871f03a61f7c7ee8195099611847f241d3832a117c265888f0fbe1b2403c844903a640040778615047d074e3ef888f0892117c03c819509965e7c2d4844b2fee238446a81d31dfd112e0ca871f0895112622f80790d920654265888f0e3e1884290823f01ce03b42248f07067657ac80d44618536289a22fc1950996223caab95450fbe2cbc6468a2705365b44649426396562c9c2988b24832b223caa2843d2aae30040ca888f2a8a10f4af58d46832b19bc22f888f0e3e551421e95570fbe5d645138b4300f20e1423084650c4214c4065824f032a098c46081730afa07f428782eb229911963ef8cec88c3551421e888f08be2d0c3ef833b1a71117e447871f2a8a10f46974125834a049405744518e4e1a6439087df0e26554445081ce8897039c0768448839f21e40f481ce889318f43ef95450e421c9c126869d0ffe17fc513871d108211244478ea08893223c74b8b7f1d5a032caf0444380f211a445c444180f22cd221fc7df006261741cf443d989e34d402187df29fa1a84a1683fb144d10ee2fb911c80db01b401243e796962912093c49d084e48ea04fc63d0e4e093434e83e7144d024e0499113024e027c87d42a7aba211dc1634135928224f2049c135012508561538214841310ec10482fb182110ee104928905fa493a1b5c7a92c410c8e19c844b08590b3686097fc8597431c8648702813f1a3c04f42a786460b2a10cd2b523020bf492d40d780f2064c0908219034e224c814803f8c5a159c3898121035a16b431995db1166035c34c869d05c25544a17843b0392587401f84f2828304840c981ad1f9e0a9c7d3813f1f7a05047d985ad2bb622cc319869d01ae17fcb0e83130392038401f8a34828318b403c83890196050445f88c112aa235454c85c10a1a14bc7e242a7a82e502c7de813d1f65069e0d388bd28aa25744e54261a0de41f41f2907a833b10c4130412d96723cf4a024127825a049c8764135825610f2049d16f026a024a0c7c14b01f1008ea2686250599000e0118003054d008e0c78baf0c4e008a0c7c6250c462ec2001c19d031e18c40018fb0831f063c1b58bb0833b008c7d78631031f063c7dc861b175d063e31786171755019e0c7866703960b8c033819c887b1a3c8b78123235d10ee3e78174887307bc2789530886f1e3406744359a6a10be2e98724885b329c2168c75111e3292216cc61003106260188ddf18b606221abd55706ad10a625984b11ec50d5e7e680230062000421483570962130c0f4952300ae31943b1983b10a6034c41e8318885300c4c168357083f12c426142e9adc6529a11ac2e90469083e174820e80675b04019433d85d20cf2079c2e901e50c7e174831e88330ba4571413185d204c2109c2e9042510361748f4485230ba4148440785d2171206fc0df00650c461888032806300c401943fb85d256d215fc2e9057d086e174821a846f0ba411b43f985d2516a1fbc2e90a8d0af617482bc87eb0ba46ab43f185d235b21f6c2e908310fa61748c2685ff0ba417f43e785d22b821f1c2e914910f761748a7887b30ba44d943d3ae6600ca1e6c2e92f950f2617492e686ff0ba41bf43c785d210321e2c2e90dc10f0e1748f5c87830ba460e43bf85d251621d9c2e91eb50ec61748756875b0ba42e6439f85d2306a0e4c2e903910e761748bdc87270ba4b32438f85d25daa1c6c2e90fa10e1e174965087070ba43e9437d85d260921bdcf2900650de6174972086eb0ba467f436f85d25d121b6c2e92c790da68ec8032866b5b2401942b385d20aca189c2e91f0106fe17481be845f0ba4117430f85d2522a175c2e92c010b96174961e85bf0ba4a3142dd85d2517216ad41300650ae63ec803284ff0c4c0194243861e)) (q (ReplayFast.packedGroup 6 0x864173835b06b216ca10cc3c9036307a41c741af83d6313a099d16922ce0bc48b6407d8f8e1c743b1983a807b00c4029955707c60dbc38994fd2c4a147401e86990d3a1a7c350944305ca0e7c03e81330c0a0d34b6a81d909fe09dcb0e82c3086209440c4c15703f504ce1e0834f13ed04161a6974a80fb1c4c37e86ff2f6a0cf40fc40758706126c03a405380a6558c291407783e2218c694405380a657ac01387df2a8a10fcb6895570e4a331403e8077105e00c4082838100f61e6c415913c820b009c01883652a520cbc415838f1a86218c08240778e4a20bc03e95452bd6009c66295570e3e00c403b8db118fa2a0203bc0532a46147c25b807d2aae5b44aa2843f2bd6009c222871f0fbe04cc6868c5f1ed236647b58077094504ce03e87252da2551421f95eb004e1c7c3ef8189105604ca0c4c6631b5a36e46578daf0e1221cc0f0823e82675514af58027198a00c41b2813280fb1c9430395eb0e3e555c4fd9545004e3314b68843f0fbe00c459581af105e20ac03e8b3d2eae0cbc5cf81e1031101f64fd879b03622cac03e8b29164e098c2d385510e1253ca0d8d151227a0bdc1b29124835f198c58d8b4d16a22d3c59985310e12064c2a885a729e6218414f405380621c94029882f126506263318b9f17862ee45db88730e1206c2082c1052bc230346dd8519196104166078cb50a323712050c0a103f1014ea7e96d10fbe0414450851f00a621fc0618a00828f0bb48d8411da33e0bc48c54105875200c43898a0b07ed01d61c1838729a606ba006c09f001a01d4aab87250ee61b8a029c7c9028d0036082809f0062062410c8367211228d4029811d0242003443c9714801b027c0298075001a002c3ea81e92a46530c18c421980a6027c018821398b63cdc0ee401b8036003460441f783ee0bec17b82ed249a316c8ba41f7a4ea0bd4178917718b6493a082c0530312041425081f7107e05520fbc07500a6062408288790955041604f83b900620d9404f83b9075201d4082825f0312027c018811d02421f7c1fc8080820b027c28b83b9105a09e476640538312027c0298075020a13fc1d4836083db011c76941d18062073e79b8c5b03fd041604f8031020a5a0c1b24105839e041400041cf80a601d40dc9703013d04160c4809f006207444b283b9013e062401881d112ca0ea4082882500ea07b417e81ce83a3074417b92e083db062403a809f00620474082837706c620bc412882d039e0bc49c0938303ee4cb40f682710c4a1f7c6c141f7a15a421c899812b23f1073e970931d06620cac8f4908725a906e608286d919ce136475e41898372027c0c4800700620d943e4851705ce09ac04f41b9813e00c43e481b92e0633820dcc09f1abe4d6a0c4c1b9013e00c40c483a9077208dc03a83f507060e5404f83b9006204744178825105a180413c821914ca36220dcc09f03120ea498241a7a7d606fa0c4c523013d04de6f18f370016042e0ee83c681b30bf48f2812322390286021892d1811014e04f8b3f00620474082837700a6048405040afa20a0bc488140a18a821c5c0188c4f014234d402180c71bbe0d741dc882f105a1f7c19e93f3073e21fc49689090d421ac4106951280eb027caa080af2aae02bc3ef8075013e00c408e871f2da203640658c411dfe0ac477640d9815e01d408e80d9020a03b404f803106ee0484af596d129fa1c9408d8b97057e042c62d882f23ca47f417891f2821720bc8b540d9813e0a34057c09f015e50cc08240af813e01d4018811d062e03b4057846f2bca148c332818906f203646c4857102161f7c04f8031023a048477d80cb04ee20b4142410ba3ea428c8f140d9813e04740768317006204843ef808104ee20bc1af862523b902be08e80ed013e00c41bb87df015e069c160835e815f0474076809f00620ddc77d8c451e2e3c5406581932cfe238447188d51186554cb82824f026e36243078ef100de0ee4003810b1e0501d620e8cf32c4a10746798ceb2bd606e4656811d00f633dc3cd841d19e61f7c676862100ea027c01880cb0242003c6788327015e2104677888119561f6c06c4075883a33cc04f846f19ee33e45f7811d013e00c43ef8ced01962154af5871f19e233ac03a96d119dd06e6c0d809e82171ec41aa9071058d027e08e810b1dd2084c772809f1dc20a6467495570e3e30f428c8edc813f06e408582131dca18f40fb829919d2093427d8721013e073a14cc10b04260a6477241b98216084c77281b905330474090843c8373042c1098ee50c7a1f7c76f81f7023a0484b6a87b5187a1c8438f8ee31dba5d64601961d037109360fb81050216084c7728eeb09be18f43ef8edf023a1c8438f8ee31dba5d64601862127c107de08e81210216084c77287df087a555c76f8ce90e3e30f476e80790c4207dc77085191dd107de38f95570c7a1ffc3939113049a1a74bd281f6823b0a641e7954502390a66034811d823a2cdc21e8336823b2e5419b810b170a1f7caab871f17122c7c5c381930d920a34b688105172604745c5428d8752555c291851f09ce1dca139c0bf037d084e38c83ce8217042c28083ce8217042c40887df032a10f47808b9519f23c74aab871f18965fd477b81932a9601e428c88d32d8e09cc3d18edb0e42548c14c8f108217042c78e81951d7d042e280810b079d) (q (ReplayFast.packedGroup 6 0x1f742ea81e9004602447698055033e00ec11381c7039a01dc0fc800d00c21bec37a81e90d6a1064632812680c7018c429409790f20e32020c3ab01ba05e402094d70fbe06c2020c7df074a05e41d580dd2ac620b441787db00020df41fc82f3015e025c2ce8041041a011c354855b02ae05f41d64097875605e41d483a5012e0f9a06ec17901021f241f6817881570af40d7402387520e9423a8022814754c41a094a68047003c4178023014605e203ec07d1815028e3928001012f12cc00640238fbe025c0f383ab014610f438b83ab02f20ea41d2882d105e1f6c3ea80dd00460ecc055890903ee044c0ba85b706820d0cb0586a72aa1008e011859d05be07dc1a08343042e1a84ac640dd8fb620bc4168717075605e41d483a505e6078c011859d008208342a683ad0d3a156c54f887f0909008e0ec802305f1028e0f383a90146037427c92a681470eac051409783ce0eac0bc83a92aae07243ef809703d205e40f395572a4608640ee8f372dc607dc1a095308433548c1d5887903d205e400d82190682170a10cc1e9300d025e06e84f9219a433c416882f0fb64f040b782f90196008c15791b90dae15642d0809704425e820fbc07d0001079e1d483a5001a079c22c845d088e365a0f3c2d71b5211346c841d981560f9c88941d3813e2ed20e4d5cb069a5cd20d7c3b106e104060808f6c806f00dc13782fb05fa422a0d0d28d0a224aca0cdc1af1a69047e598809f8336027c0b740a38fbe548c0f495d3144e0e3c174409f8e32066c05180e5032a027caab8b228147066c449888b1765027e0cd809f032a066c21e8b3b03262ecc42a871f174e1c3c23195eb1656047c051419b828e2d5c0c4c725000e00c42e987d703f607fc1f69529045e02020a3c7df000d0446a3a8110823b20940e4411198b62852082cc5b0df607ea053c001083e23ba03ec11d05ea086201ec07d25c20bf401e4037806e09ba04cc7c907d9001e04c87c9000e0c82050c4b10019026ebbf81dd03fa1bec1e64099800e00c40ff8099045e58b204cc007046d01f66ba82f5007901a68d38147238100f66ba91a305e2463a01bd05105ee413200cc01917360bf417d92ee803346a48db82f7231500569bb82c9273d001e0188c5b00d2029c00383bd074e0edc0a9814506de0f8c03e8235002a07643008133011260dc00bc59d0a9a08342ae819a800f316c0188017000e1a6437d94fd071e028200bc03107f2029c00b80690a2e0dcc62d869b0e2e1c4c35486f30dea1c54000838f21a604440aa8825075220b4417800d04ce16842588e791cf639fc5b98e7d0d820b02003c0690062001c0218c0903a65cb419e80170a2e316c43c88752e9200f400c96250132558c01b403d800e00c419e887910ea5d2443f8c5b01365d2400b80690a2e010cb968188800f00c400b80692ba600f404c83b9000e107c000403d80d200c400b81f92ba6535c28b8c5b020a0dd41f1944f306e068400c9625006f120401e80371b3d068600b8069006207e41ba944f2ba6535c28b81898902130a082c0312be6574c00d8c5b2e520032053c01700d200c40a782b500760fe41be82f302ae366a04dd6cf001901a6034809b008600c420980150035026e018851f000251b40fb404988760bdc024406986c2574ca6b40498136447200bc5230a3a51b4024803100d20f8c007807d110205f43b3875b0eca005c1d3814f02a6051400a81d90b3a18040d040178062147403480492a5207e402183fb06ea003c1f1888102fa1d9c03e946d002e07640c44017806254a40fc804307f6548c523834f002e23ba034c0492a46220443a8c5b148e0032024c0490a45015642e97f30f1901263b1803100d20124c1d95e500aa100c006404980d207e437f86fb189e029c28e946d0ec600c41df887f0faa079c1fc97a1020a01240c4c0170ed6062409941e78faa01a40fc81e503ce1bfc007851d28da1d8c01883bf076e053c0a9814501aa005402a860103421f5439b824d0d9e1534baa859c849b60dc5724069814e1474a36876300620efc43f804303ea08bca1180690f8e1f54a4a8a9514021a8c0008a0905e209340a7815313ae166c0449096849b0fec0c4876b212d01a6018822f0086029c28e946d10fe1d8cc1d8069105e5e8439280a181420002053c51d10fe1d8c018869b0d521bc437a81f9001e3cdc0219423049a0f0cc1d80692bca20bc00683f927e61664053827b125a2a7c5ed8260849b1c5435487130d361474a3680310faa04440a781530b360686044813282231c5437a86f10e2604444bc90db03420bc4855403d807a4ada11fc111026508de0408030823b04748db41d993ee0f020c4c607022250ac09d4133a4fe4ad4178925a80930124631406d8d4e1a8c336806c821b0b6409940a194120bc483640778606062201ecf2d2502460c17888a324b9006603b8019002a00f2013c1530e490066af5802700ee08dc0298031002a0764b1295570e4a196c00c880130761d8ca9480a08033014c11b8031002a1c94b12865b2bd6009c3dd94fd0d3a01dc0ec8cc50a2e1c6400c810d1812010c0fc95d30dfe1814148834906ea513c44583b50902368211bc031065a020210cd2dd233e0bf49b7407780a600c410c8a350f9260ec3ad876300ed086600a94fd0d3a147c392962500a600c432d89330062) (ReplayFast.packedGroup 6 0x27c5f44101aaae10b2075d557000101fe195919711f622d43e08051010601fc30a862d0fed033e21680b788b600fa051c65500010256aa28000812307a444087e30146172441e872110a50216117820900bf1d8c02f8085011b011cc1d408590fe08bc2e780fe80bf003c04285d30ec608bc02f808d0086210443f87d501d60034048971506da4222048c5d3000e181c06386530caa000425982f9038621c40b58fa2810b02141138090810b0214048c22f15f1021602f8043045e1d8c3e4841901724c140c182ff04524fcc21c8147001a07d404885e502be021423b8241000205dc17b9252811b19ac1b382270f92033a02fc7632fb6017c00687df10fe051c39e822f011a20cc3d3877d0efe1ea42fa8721012a1c5486282f9000212cc22940958cfa21fc19e840b0d6a05fc096822d2c9a057a046c7df0e6e1ff43fd9305211207d4b22405f8fbe21fc021822f0ec6208c415805f011a02e4ba1408d9056208c39c8737008630240fa86412c8a1aac35490890f1a1064982825906a6150a02fc73d0e6e1a94336836701c602e412d9304808f017c37d86f50f8a0ae43eb80892f42011c0fa80170faa025412b96b3011902566ae808d98ca54a2044c7c90572005c0a988cc80bf005c15c87c90e5e017c0a98089292a0e4c8444089802e017c0a982b90f92112a02fc1f900861f143e38a01002e1f5c15c87c30faa0feca7e876a802f1c943eb87c705721f0c3e487d50e5e017cb238393047e0ae439783930f922be415c87d700be1cbc1c98743011207940fa8095002e03540ab873f289e07a40f1808d000e1f240a280b707460adc3d2810102ee06e427a8116816f1f5402f8743011207940fa80952eaa005a044c2b90fae1f1c02f872f07261d0c046854101aa1f1406681ad0f9228040fc94952112053c2cd94231101017e62d87d70e5e1d0c39f87c50faa1f0c15c87c70f9206bc038813301121c8402f40898112035409d4089811202dc09d41af8e261c5432b808907263d9a0d6c6a900e252e20c0c401030106860218c08833f1f7c7e64187850257ba0c1c7df2a8a0db20bcc42f000d05c6417872082834c7c889413fa202448c204915c827b200caed4127824e45649f0857727c9049e09391570af24f8a093c57503a903fe83b973f20da41cc17b907e81d7213c42880ce80d301a457e8b1c800b20dc00240e38d4619ac21b40d7856a009a036c0311ade0ebc745403f801a03aa013c20b00462fda004c8111f9a00fc0049557050d00264088fcd007e009c0048fd31f6614cc04f84351a4a05041034009804e06b44088fcd007e224c2608b17281614cc7fc8aa500f20e4406b8d5503c6313c69a81eb001201b407180d3220e086c17140d7807e20447e68533154a224ca058ff901ae081a013c03f01fe224c0138ff9102258947e64027807e20447e68893004e57ac81a4027807e20447e68027154a0cec0934027912616e4408943513fa57acbac8ff9155640d4422853102e6068401381fe81ff20447e6803f1fa606b409e809f01fe3494af596251f8a092c0048440827b20447e6803f1fa650d44fe95eb04963ef47e287ed050503fe4088fcd007e3f4c0a0862701fe3ef4a0b824b02e21b7409e8fc50a6204fc42088812a463d94b1c88df11c225544bb8a9902e6031cbbf413f80f2064c09f89eb2b3225a40b9945503ba58e47b24171807e20447e68fd30282189c07f8fbd282e092c0b8870f027a3f1433185310e1216f44a99455125e220cac5417180f21b240c981db03c23d94a918841027e07f40b98809036e3f14468818728aa59fc746836905aa13b4a61413f818e57acaf08fc481ff189c0c985b910221fb40b885a701de259c10180ff11ce076c7b297f72cfe12dc74680fd2f2100fe408888b11323f3401f87952c4a3ea201fc03f040e222c4ff8899027a3f1c4088fcd2aae31e41228126827b2044af58fcc807f20447e68899111605e401f89ff2aae34d463c8d270d96064c09f8bb50712032c09e8fbf282e092c03c824f118223540938463037904fe4088fcd1132222ca1a89fd2bd607fc1258fbf1f8e05cc0c1403f82f222644088fcd2816092c44595571a6a14cc63c8d27176a00fc09f8fbe82f305e40cf8841111627fc06388111f9a22640d781d3286a57ac392824b1f8e181c0b541af911627fc06388111f9a226444595eb2c4a3f1caf0824a82f320447e688991116220443b962d02f206bcc1d80e91f8e211c09341af833e58b20bcc88b11322044440887910ee2b4ca6b8179033e60ec3ad8767264a0bc49c5419f902210bc7e6417990ee20449ee875b060a60ec9ef85d3102e4f62093c4f71e3a224c774411398ca60ea070d39b07de4e4201ec03d1ae903769bf91330aee4e0a057c0af2242449c1f7911e815f02bc8a28405228102be1f583f322a902aebce870280cb01947dd862d1f3d01de037982880e701c4039406d81c207ea011c3a502f20d940114041808a0fea011c00d00460104ab181790752000425884b31ec20186276945280ab108421183708083010406e834502f2008c0cf882d00aa0cfc1a183ab00c20db40f680dd0172008ca6b87db03d205e40488739012e5f32030d4d703d202e411387dd01c20244036885d0fde1e3424f86a9297d015606e833f06820d1402083ab02f20e94055882d29ae)))) (q (q (ReplayFast.packedGroup 6 0x16c2055c01502c202aa0a4c015015605240b0c6510001052605580a3002a20ac51a87670292058200ac0a3146a41c405580a3002a05ac04e4015802a2e0c0f785750b6107be8de82ef26e903ae1f187b6814702ac3e480eb014607bc027815b0eca02fcc1d83c70b9604a4082826e8463172c0944225a08e435c2bb90dc83df028c07587c90156048400087190ca2192c04e983b1e421d94694816d103a0392051c0eb0156028c0ad8313106505aea1a800082c360ec08ec64b000103ae055816101561d6c3e4882b3076192c09640ab80a6047400089bf0156190c04e80790fbe03ac097c009085904a6aa88213209d02ae029811d02521fd44df80ab146a413c3e480bf04da55440ba40ab80a604740558129a16e04bc82a40ab8ece014c055812930761f14000907111020f640894169870a0e240bb4129823a26fc41580690002193c04e947902da15dc09791bc8157014c3b387f50f9202fc7908273012e05d41ac812900025b4405581ef2c9e0892094c713000104763fa89bf2276411c82490ef05de44c43e480bf02ea09d42e495508093013c094811d0ba6411c000804702d660eca6b8767009104a609080010fbe5b4421e83f902d104761c4811d000232ec094940b013a01e4080412982420fe41fd9557008610b4627807921a6505c04e411d82520e14090804f0fbe0fe400096d10c9e555c21e809d2bd6434c03c811d241214c40e3422f862e20bc098422da21a4adc2bb92b282db44ec0b693a0845344ac99b812f2331088638f8000843f56c4000421b80021c7c10c87df02e25d6210cc82d105e013a10bd20d0aee482210ac21515223e4a10ac88f25b507ee37a81fa841b1a8c333854d0b31061e92393cf0ce64f72044cce5011260ea0b6c5772739005e3b285d519ca005cc1d4145a56a4acc2b992b68207454c9e8857727b50356895934f0aee4d4a027c59d009e027203ac0cd01aa339438b800f05c60a2418a8103028a19b403a8932821b083401f4073a86a1eea019d5570e2607a443c8073282e043401994a70a820e62019c0332ba607a47689848821b574c02b804310f21504bd0407380ae574c02188790e2601cc08697a080e7574caab8073030e0da4b7180fd149a05b20c3c18926b505b6ae981e906d205b4b614073944e00ccae98057008621e41008713030e1c9432d85ed00e507662bb809c82df28d4827803707ed014e0b7871900a6002407241b78da6027209dc13b233904760ec8079036d01b60368023073606e2003c0070239027e003809e827f001c09f420d800e10a2032c00700c9082e0038214840b001c1534003800e000a101c00706fd04c600381308297001c0a540f9800e03e20ffc00704350576003815c831b001c0c6416f800e05ba0fec0070b5503c600380f083ef001c5d041ed800e3d820f5c0070789079e0038aca804f001c01341e5800e08120c2c00703090786003847683b7001c7d841d9800e2ea20eac0071f79074e0038fb683a3001c7dd41cd800e31c20e4c0071a3d071e0038c728387001c7e241b9800e369a0dbc00718dd06c600384fa835f001c74541ad800e348a0cfc0071a41063e0038bf48313001c27e4183800e13e20bbc0071f9d057e0038fc282ab001c7e84147800e3d8a024c43b00920f6a093c007009e13ec0938507031d04ee011930480cf54740198066822f502c04ec1771dee001c0bb809d028e057caab8c8500123fdc09d8f752a8a045c21e8d3100420e14513413b813a04ec0aa800902ee3fda0aad6d10fbe05dc7ef8183031255145e1809d070a0554228829b105e141c944418982ee34c4aa2843c830700240bb8a271fed05fe26396728013001c0044179912610b20a3c147013905de04e817902ee06541184179827602720bbc893013905ae38982e4813b001c04e841502bd0276003955718da05ac7ce809d1a363e9c0c995eb13bd05ae00387df02d50276003809d087a05ae0048fa482bf001c1474157944e04b20aac0071f3e05547f08fe7032a224c7f14155800e3e7c0a3c719027503460688146828708a40a14147843e28d209dc007025a00041498a2680ff4dd403f934e8267064caa5412d800e3f32070c4af1f2d029e07093a6806307a40fe80852a45001e053803100ae001c982403180620f1ca6b8ab2800f074401895d32a46051c02b80070fc602140bc85cf2fb60e84aa888ef180e5cda053c1d1014d043634c94fc81af01146ef40a7807a001a048d3d527120bc4990403d807a029c299819e807b1f7c0538fcd085e081c0538133025a035c3ef813b030a3f3444087e32fb60244214871901ca0d5c69a85ab007a086c1a7810d308e1a04a28888f027d024638980912aa1035e0538009027604cc05380d7040d04fea05842d02ba3eec7d28455086a348a06bc87510f21f7c43f8185148e035c09f8429000104fe43a8879148e0d5c21687192816039423b96530b5608f403c80af2e92108409f413b95f2081a02cc55f00b104ce01f812d8012029e05388790259029e10380810fbe062410381330dea220416d80a68267034c2e7812d02aa07a4aa884e309c25b5a096c7df0312029c10340638e5a1ce4031411f83c60f4a029c053022f555c08f81d3087a06545a2871f17861f7c5e695eb165609f4006409f9f562ea47d98d1d1f3a1464637405380a6) (ReplayFast.packedGroup 6 0x1aa4013882506d6530a014c0012a461d8cbed812d144e07a443c87df0e2a1c0c2da802580ae0684ae9400182ae00040968025014207b2012c157000212bc10a401194720eec01283650052514c0118011031200943ed87d5105a2094a918879040207a451c87df077600a425480bd02860674219878d01c61aa42af964500c6082c03e40299472008c00f81be804b00440118007147255141bc800103620eec1b28166800f001c0a580f8802b15cc04e401180ea34d2003c1df01ea03e2002c007002a0124002830d009e1d9c04a85d3011900160038049002a0014008834b004a013c4148130804b0d2c41382a103c9004600a8007000a30dc00888270eb600a2008c015000e001461b8049009e28bc0a9882906a2014c1178185069e174c1f187c30052514c1b7801b06ea1d8c40285eb00025034aab819b013a035409780792242454487e914b22aa42140fe88f70f2a2614425802c800b005400380490022013c00280b9004a174c04b97511101009600a80070092013c05c802300021c4c32780fb044a0272008c007000a02e41138049002a00940138269056e0a84015914d2242454c8a3912b00721d6410d8185068643f490a83fd07fe0f9487f91552282010c3ae96e3293607d40d18010805700540128005000e20b40c283430156012c0294025812a00540038005006a0e8c9824005a572025492a800700920054012914d22621d643e0802b009e45440a985d302621dc4013801b06ea023418b876322aa00bc14e81eb068e0d248a3914b28a643f41f080b12282290c2088004805f0094003801500924954015804f012a174c046876322aa054c013826906ea04c48a680390eb244ac161802f21fa48540578055061d00be003801b002a01248a681ff07f6514c02190ff02ca00b61ef914080570254003875b007a0232012c09524aa001c0248015004a013c01780610eb600b4013818504d20adc1508317011a16e4015806907fa4f349a8875900a244a4a4c82ce80d300b401583fd036601fc01687590aea0702017c049004a013c92a8095000e0054959875900c2009c0c28269056e0a8418b8069005e15d410f809c805f00b486d90d926a24ee4905924500a244a405a804311ee302447585b90b9e07d41198087005d01a602980e700950186024804f0eb602540348006806b01cc000402580924acc0039255002a054c2e980ab004e09a404a808d0ec61d340988375003600b4012817300f600d49ee877100c260cc47989810f3d01869d983df00c20c3a03dc007002a02542e9808d2e4e1d8c0a98053015601242b380790aee095c0c39557038e05e464e4025800e02ac0248025045a0272012c007012a00540a9921b0ba6006c1fc836f008600941fd80bb2c4a1daa01ac135006900be1ff82d327a64d5c29b93de80574ee49db93bd0a6e4d22003c09922f6001c7a74029807a0f02003c049002a08640248015000e00a4089804e800f00541b9822b000e0c044878935221a026c8cc8051043a01248de802f0a4a1d9c013818504d20ab41548317238246dc11d89930aee1dd43a885b911ee23ec47e983b127222d44c087bf064a020c01587a112fa1c2442183968053001c8868049237a03ac8e0857702c20272003c015221a026c014839d00920054027810b01aa001c0a68216800f012400a8053004e061403d80790192032c154831702124f3c051920d27764de400381ff02061f048cb88f7120a0b4423e88cb1e6e0b74923818127b904260248015030a0c5c2bb89930212482447e9375000e07fc4c1810304724f0a085c767013a042c01382a9030a0c5c013826900a6032c0648115269e47bc9a993490ea2001c1ca81ff0bc24d54995934d126e24fc3b887c11206269416887a108fa1234433933f05ba4d5a08ac185062e009c1348051022a48349dd800727b6465c47d88b500563cdc923411580a2061418b802704d2014c0658993131623ec9db88b500563cdc921410b824205343239209241a47bc8ce83e9049234cc8fb4029a21a1d9c04d80490246014c0858115009e047404e864707d249ac014833306524dea014c1230052105a08ec049045903ae00a8767055a058408e80ea822b0054089c2ad063e0002085c015034e0e8ca38410980a6061409183432411028e029818502460d0c906409b802a0a541b2404ba56a04ac8eb40498096012483880808097012c04a80490eca00541ca919d0ba2172c29e809d0212014c05181fb01363cdc04e86670136554433f818b079a00fc21683dd00f202ba084c765002a02548ce85d1072a01240ac404b80921d9408488cf0a961514005804b021600f2051c62d229e028c316920a821302543b2821f0ba203361b783e302fa044c44040a38256048c8df409584360052024c54d0baa1d9400a808d02e2000200ac015009217543b2808d04420c2a024c001002a012404a80690eb6013c3b380472802033409087190e2650d461c863f013a0394402822502da040caa8881529ae350a04ac095009101a606d8088809304540298015014602ac024816d273a0274034801501564e84978913b1332174c023983b0ec64e940a48c09008604249194149802a014c05a8cba8157174c3ad882b0119028e62d801480d3193c0004015814628d400a80ab289202ac04e80a3029201a40b681ef0aee)) (q (ReplayFast.packedGroup 6 0x1340068e17003a51e411181e10016031403580bd0dea07cc0e281a31f29002e000800780321c4c0068e17009a1db44cf82a90ec251e436781050446001c00594bd011e004c0be8163002e072a005c7131c2e51e4367800d000600740f081050b06002ca1a8053003234d4003804d0eda1d84a7d871f081e267c154829704d211142b3822306221dbcb1095bb085606a40b18025101605cca118317003608a4004824703fa23f49e593c71302508200dc009085a07f4053851102ee051c0d686cb09b50066389800d000600740f08e1728f21b3c3b6810504460c4406f95ba802f0304152400d801a0c74000400d801a007470b876d0446001c0018311002e22043798e172de251e436781050446267c16282530f120954a7080670355005e3b68e170446000c188804d001a001ca11899f058a095413f8162802b033c0ae40138126056c029400d8006090a005c4270849001e7aa858d141e1c8400040038002006c006801500561f240ba80230e26030c005801306f2001c00187272aae0294484871f0c8618dc07985871e420f8c3b18037284e220400b82a3041e279469a8182802f00ac3e4801502ea004c005800d0036555c0528003000e1c7c01187270c863c844848379002e0064b318009003d008e36986d505c1007e19c842d089e115c0bb40178006001c00682b30411005600180070061000e006801b000e00ac08c94d70b9e0054001801720e6554200bc2b320ed000e00680150566006c01580b929ae07a408c80970516173c2e987df260a089c01d8053000e0e1410182bb0332005c38991390006431200bc00d0036080c15d805307120e140039551140641740b4835703190056006801b005602e4a6b81e90232025c14585cf140217542e987e30fbe1f2498282270076014c0038015070a0e24101801704ca55440388059041a280c087806503a206b40779066802f1aa438a8ddf0b3201948624015801a006c01580b929ae07a408c85cf012e28042ea85d3000e0b3416580170426554435490c50b32005200bc20d002e027200ed5570001005e37d86f9217e430c2b982ca801b0034002804f0002005c006887911021d8c0114017800e009c51a87c9001a0074c1d876303e200143ad8c3f1102218c43c8009002d00760038027146a00b400087e30f9203cc04e8407017e007400680050036014c0049557085a04fc03c8385003d00b60038027005a172401b8128805b001c0138a350036014c04980bf0062101a00ec007004e1f8c0b78a35209e00dc00e85ad000218cc09e85d702fa08c41e6402781ae04dc01380011bbe01341ec8767001a0332013c00701ae0004002831b001a006c029940b013a01e40048100804710bc046401f81b243b2006c001001a006e01680050036011c06d802330761d943ad81cf000e007c04e80a9006a0bdc017401f805a001c00d80db0056007c1e381bf012e574c0e78c7f004d00be881857724b100b600f802b078e574c04b81bf0036011c06d802330761d943ad81cf000e054407f88a1005e02740a2802d006a15cc94682f724b100d692e82f7252100b692d82f7251d00ae0e7800715f1009e45080fe80475514000401b881a001c104401781c205da008cd51111e06b2003c0170036020400d80170092008c0008007004e061415682ab0e3e1f7c04e9479105e00aa003c017000234d4011801b002250d429981e500ae0274a3c82ad055606c400380dd00960012011c0171e6e077461580050046013a00dc099002f005c2e987250001005e00b813b060e535a00bc049003600b4008814f01b6011c1e18089002e1d9c020402d8002555c01a801b007a00b404e80530092009c155911300f21f7c09740358002555c00d8039006a56c41754035808e0f0c00d804900820c2c38f803480830014048859d013a44d417881408073011c1e18713004e04441558045008200e43b397a100ba0274a3c808d10f2008c093401b82a620bc02885d3011a009c055801b03ea1d8c3b280552aae585cb61405580861d942e982570cba15842ac86db0321014641781530ba602343b1876700360dd4a9183df24760092027c0090219012e17a91c9238e15dc878402b800a012c01582f52269012e02593d4805f041c31d802e8097473417a938880930f44000402da0e200b201cc30d20e2167201ad83b0786269a017c559285617fc6f783c0805b009c15582ad0b3900ae8e590f5239a16740ec40298e320002012c009007d003621e80532da21f7c38f809d0e4a53f43669759005e00340ca80251a9230646a08709024a20bc9464025801a065401787df0e3e53f43669759013a10f402995572da200940168029193900960299759013a407464a90290a6201e4b6391111f0e0b840128a26801b00bc3ef871f29fa1b34bac86b70e4a181c04e843d2aae5b440158035039a07540e981931c36003201ac053006a00b40e34035af2e25844a685510a32075c0e1402b813a014c0c7819f03ee072403c8709024a069401580f0805f1c7c21e95572da21f7c04f8195098100b602980ef00a614c4384812523b64a34011811a8057008c94640298e3e027422a845b0019000609680012a46289c0f48029002202140fc4029825a00043ef9523144e1d8cbed80290faa1d8c0f4820110f2015cae9838f0036591402f81430952) (q (ReplayFast.packedGroup 4 0x8c0e84003800e003c0088317000610b40c981772aa601b40dc815510aa1b2c00c8001137200fc00a80f7026606f40b9817b013a01bc0af80b328d23574420800b10da1e3c102401982aa10b40c9800328aa247cb1c967f028e06bc43c833506d2097419c83cb096e216400f841a801f00444689455001e0ce40cb891f000e000c01f8357064620e470981af028e05541b4885909ba5522007c00f06ae10b2007c0070022003c0a381fd2579003e0c9800302aa0cd4b3f81ae800f006c01380110002555c21680ad11c2235400c801b001e1c6407281210e26000c01f8207002a30840108133004a0dcc1c5809d0cce03a439086cd06225acc681941707ae56ec3d581a901be068cb108163101605cc06881b5000e01da00cc01b0672060c00c80279f32223c7cb4025a066223c8184019803200fa011c015282e008a00dc0012aae10b405b80012aae000c1bd8053085a081c008801b066a0094447819300023adc809967f11c2238c46a89630266004c04e941715550096001833506f6014caab842d03d221e444082b901fa081c3898eb9098e03b40bf903d28122384365807911aa55d404e8173282e0774bed9644804704cc04e401b800600041bd8207006500460088d528033271418440178006289a009c60f2e49003600182068017) (ReplayFast.packedGroup 3 0x5c004800102020014003800303c6313c69a94fd0e4a57ac0b980c70d4206dc303821100f2039c09c8443117e40c43d186770ba6404a002c001000a076c0018c4f02e6555c216803f000e003403c95eb02ee00540af800b0d2606ea006c1b729f900160018d35189e010caab81e7001a001c08f80d3021a0b8c002805b001e045a006c007000613bc001800d03b60004aab94fd189e57ac216801f036e05cc57a815e801f04844e3400b8c421b2404540038006001e01480e4800700740088007085a00040aa8193001e000c0d7967f11c6258c00681db0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35905 : (runProg 6 (evenMask 217) (s35905,get4 s35905 0) p35905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h64 h78 h80 h90 h94 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35905 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z2829,(R Z5820 u124 124),(R u1 Z4 1)⟩,⟨Z724,Z4100,Z7118,Z724⟩,⟨Z1323,(R Z4934 u124 124),Z1323,Z1323⟩,⟨Z2046,Z5448,Z2046,Z2046⟩⟩,⟨⟨Z164,(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R (R Z6260 u16 16) u80 80) u94 94),Z164⟩,⟨Z1002,(R Z4452 u90 90),(R (R Z7327 u16 16) u80 80),Z1002⟩,⟨Z1468,Z5025,Z1468,Z1468⟩,⟨(R Z2202 u110 110),Z5538,(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨Z333,Z3512,Z6756,Z333⟩,⟨(R Z1121 u54 54),(R Z4684 u124 124),Z7437,(R Z1121 u54 54)⟩,⟨Z1625,Z5250,Z1625,Z1625⟩,⟨(R u109 Z2327 109),(R (R Z5631 u90 90) u127 127),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z485 u14 14),Z3733,(R (R Z6926 u16 16) u80 80),(R Z485 u14 14)⟩,⟨Z1213,(R Z4825 u127 127),Z7606,Z1213⟩,⟨Z1863,(R Z5343 u90 90),Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z5732,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u118 Z2867 118),(R Z5844 u124 124),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4244 u124 124),Z7190,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1387,Z4958,Z1387,Z1387⟩,⟨Z2062,(R Z5472 u127 127),Z2062,Z2062⟩⟩,⟨⟨Z187,Z3317,(R Z6368 u94 94),Z187⟩,⟨Z1022,(R Z4512 u127 127),(R (R Z7350 u16 16) u80 80),Z1022⟩,⟨(R Z1513 u94 94),(R Z5048 u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2230 107),(R Z5563 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z353,Z3574,(R Z6784 u94 94),Z353⟩,⟨Z1155,Z4739,Z7474,Z1155⟩,⟨(R (R Z1676 u80 80) u128 128),Z5271,(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨(R (R Z2483 u80 80) u110 110),Z5657,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u107 Z551 107),Z3794,(R Z6962 u94 94),(R u107 Z551 107)⟩,⟨Z1232,Z4853,(R Z7655 u94 94),Z1232⟩,⟨Z1888,(R Z5372 u127 127),Z1888,Z1888⟩,⟨Z2652,Z5755,Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2946,Z5976,(R u65 Z65 65)⟩,⟨Z941,Z4350,(R Z7257 u94 94),Z941⟩,⟨Z1411,(R Z4983 u90 90),Z1411,Z1411⟩,⟨Z2085,(R Z5493 u127 127),Z2085,Z2085⟩⟩,⟨⟨(R u65 Z233 65),Z3394,Z6468,(R u65 Z233 65)⟩,⟨Z1038,Z4560,(R (R Z7374 u16 16) u80 80),Z1038⟩,⟨Z1577,(R Z5209 u90 90),Z1577,Z1577⟩,⟨(R u43 Z2247 43),(R Z5589 u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R Z379 u16 16),Z3641,(R Z6830 u94 94),(R Z379 u16 16)⟩,⟨Z1176,Z4780,Z7514,Z1176⟩,⟨Z1772,(R Z5297 u127 127),Z1772,Z1772⟩,⟨(R u113 Z2516 113),Z5683,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z593,Z3862,(R Z7004 u94 94),Z593⟩,⟨Z1249,(R Z4873 u124 124),Z7742,Z1249⟩,⟨(R Z1966 u54 54),(R Z5394 u124 124),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u49 Z2694 49),Z5774,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3057 64),(R Z6136 u94 94),(R u65 Z118 65)⟩,⟨Z984,(R Z4412 u124 124),(R (R Z7305 u16 16) u80 80),Z984⟩,⟨Z1428,Z5004,Z1428,Z1428⟩,⟨Z2101,(R Z5514 u90 90),Z2101,Z2101⟩⟩,⟨⟨(R u78 Z291 78),Z3463,(R Z6592 u94 94),(R u78 Z291 78)⟩,⟨Z1090,(R Z4620 u127 127),Z7415,Z1090⟩,⟨Z1599,(R Z5232 u124 124),Z1599,Z1599⟩,⟨(R u45 Z2303 45),(R Z5610 u90 90),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z405 u80 80),Z3683,Z6864,(R Z405 u80 80)⟩,⟨Z1192,Z4804,Z7570,Z1192⟩,⟨(R u107 Z1828 107),Z5321,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z5712,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z3998 u90 90),(R (R Z7065 u16 16) u80 80),(R u45 Z634 45)⟩,⟨Z1306,(R Z4895 u124 124),Z7797,Z1306⟩,⟨Z2017,Z5422,Z2017,Z2017⟩,⟨(R u126 (R u118 Z2775 118) 126),Z5797,(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2836,(R Z5825 u124 124),(R u65 Z19 65)⟩,⟨(R Z749 u16 16),(R Z4120 u127 127),(R Z7138 u94 94),(R Z749 u16 16)⟩,⟨Z1327,Z4942,Z1327,Z1327⟩,⟨Z2050,(R Z5453 u127 127),Z2050,Z2050⟩⟩,⟨⟨Z174,Z3237,Z6300,Z174⟩,⟨Z1006,(R (R Z4458 u90 90) u124 124),(R (R (R Z7334 u16 16) u80 80) u94 94),Z1006⟩,⟨Z1474,Z5030,Z1474,Z1474⟩,⟨(R u43 Z2211 43),Z5546,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z340,Z3524,(R (R Z6768 u16 16) u80 80),Z340⟩,⟨(R u118 Z1128 118),(R Z4700 u124 124),(R Z7444 u94 94),(R u118 Z1128 118)⟩,⟨Z1630,(R Z5257 u127 127),Z1630,Z1630⟩,⟨(R u45 Z2334 45),(R (R Z5637 u90 90) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u78 Z496 78),Z3756,Z6935,(R u78 Z496 78)⟩,⟨Z1217,(R Z4830 u90 90),Z7618,Z1217⟩,⟨Z1873,(R Z5347 u90 90),Z1873,Z1873⟩,⟨(R u113 Z2616 113),Z5738,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2876,(R (R Z5851 u124 124) u127 127),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4262 u90 90),Z7200,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1391,Z4962,Z1391,Z1391⟩,⟨Z2066,Z5476,Z2066,Z2066⟩⟩,⟨⟨Z191,Z3326,Z6420,Z191⟩,⟨Z1026,Z4522,(R (R Z7355 u16 16) u80 80),Z1026⟩,⟨(R Z1517 u94 94),(R (R Z5055 u124 124) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2235 107),(R Z5571 u127 127),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z359,Z3579,Z6794,Z359⟩,⟨Z1160,Z4744,Z7491,Z1160⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5279,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R Z5662 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3823,Z6972,(R u107 Z558 107)⟩,⟨Z1236,Z4860,Z7667,Z1236⟩,⟨(R u45 Z1898 45),(R Z5379 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2661,(R Z5760 u127 127),Z2661,Z2661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2966,(R Z5996 u94 94),(R u65 Z69 65)⟩,⟨Z959,(R Z4360 u124 124),(R Z7263 u94 94),Z959⟩,⟨Z1415,(R (R Z4988 u90 90) u124 124),Z1415,Z1415⟩,⟨Z2089,(R Z5498 u127 127),Z2089,Z2089⟩⟩,⟨⟨Z250,Z3412,Z6476,Z250⟩,⟨Z1042,Z4572,(R (R Z7389 u16 16) u80 80),Z1042⟩,⟨Z1581,Z5215,Z1581,Z1581⟩,⟨(R u43 Z2251 43),(R Z5594 u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z385,Z3652,Z6846,Z385⟩,⟨Z1180,Z4785,(R Z7522 u94 94),Z1180⟩,⟨Z1780,(R Z5302 u127 127),Z1780,Z1780⟩,⟨(R u113 Z2520 113),(R Z5690 u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z606,Z3868,Z7011,Z606⟩,⟨Z1253,Z4879,(R Z7773 u94 94),Z1253⟩,⟨(R u118 Z1972 118),(R Z5400 u124 124),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z5779,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3069 64),Z6160,(R u65 Z128 65)⟩,⟨Z989,(R Z4430 u90 90),(R (R Z7310 u16 16) u80 80),Z989⟩,⟨Z1432,(R Z5009 u124 124),Z1432,Z1432⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5518 u90 90) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z302,Z3488,Z6713,Z302⟩,⟨Z1095,Z4636,Z7420,Z1095⟩,⟨Z1604,(R Z5237 u90 90),Z1604,Z1604⟩,⟨(R u45 Z2309 45),(R (R Z5614 u90 90) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3707,Z6888,(R u65 Z434 65)⟩,⟨Z1196,Z4808,Z7575,Z1196⟩,⟨Z1838,(R Z5326 u127 127),Z1838,Z1838⟩,⟨(R u113 Z2556 113),Z5717,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4016,Z7074,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1311,(R (R Z4902 u124 124) u127 127),Z1311,Z1311⟩,⟨Z2023,Z5426,Z2023,Z2023⟩,⟨(R u118 Z2783 118),Z5803,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2840,(R Z5831 u127 127),(R u65 Z23 65)⟩,⟨(R Z772 u80 80),(R Z4202 u90 90),Z7149,(R Z772 u80 80)⟩,⟨Z1361,Z4947,Z1361,Z1361⟩,⟨Z2054,(R Z5463 u127 127),Z2054,Z2054⟩⟩,⟨⟨Z178,(R u64 Z3272 64),(R Z6314 u94 94),Z178⟩,⟨Z1014,(R (R Z4468 u90 90) u127 127),(R (R Z7338 u16 16) u80 80),Z1014⟩,⟨Z1484,Z5038,Z1484,Z1484⟩,⟨(R u43 Z2222 43),Z5552,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z344,Z3540,(R (R Z6772 u16 16) u80 80),Z344⟩,⟨(R u118 Z1137 118),(R Z4711 u124 124),(R Z7453 u94 94),(R u118 Z1137 118)⟩,⟨(R u64 Z1640 64),Z5262,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5642 u90 90) u127 127),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z509 u90 90),Z3762,Z6940,(R Z509 u90 90)⟩,⟨Z1221,(R Z4834 u90 90),Z7635,Z1221⟩,⟨Z1880,Z5353,Z1880,Z1880⟩,⟨Z2637,Z5743,Z2637,Z2637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2885,(R Z5857 u124 124),(R u1 Z41 1)⟩,⟨Z906,Z4284,Z7228,Z906⟩,⟨Z1397,Z4974,Z1397,Z1397⟩,⟨Z2076,Z5483,Z2076,Z2076⟩⟩,⟨⟨(R u1 Z206 1),Z3339,Z6449,(R u1 Z206 1)⟩,⟨Z1030,Z4534,(R (R (R Z7362 u16 16) u80 80) u94 94),Z1030⟩,⟨Z1524,Z5200,Z1524,Z1524⟩,⟨(R u107 Z2239 107),Z5577,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z366,Z3614,(R Z6809 u94 94),Z366⟩,⟨Z1164,(R Z4750 u127 127),Z7496,Z1164⟩,⟨Z1742,(R Z5284 u127 127),Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R Z5671 u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z568,Z3843,Z6977,Z568⟩,⟨Z1241,Z4864,(R Z7700 u94 94),Z1241⟩,⟨(R u109 Z1925 109),Z5384,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,Z5764,Z2673,Z2673⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z2989 126),Z6054,(R u1 Z91 1)⟩,⟨Z970,(R Z4372 u90 90),(R (R Z7296 u16 16) u80 80),Z970⟩,⟨Z1420,Z4994,Z1420,Z1420⟩,⟨Z2093,(R Z5503 u124 124),Z2093,Z2093⟩⟩,⟨⟨(R u78 Z281 78),Z3432,Z6546,(R u78 Z281 78)⟩,⟨Z1068,(R Z4580 u124 124),Z7401,Z1068⟩,⟨Z1585,(R Z5219 u124 124),Z1585,Z1585⟩,⟨(R u107 Z2272 107),(R Z5600 u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z392,Z3660,(R Z6851 u94 94),Z392⟩,⟨Z1184,Z4792,(R Z7533 u94 94),Z1184⟩,⟨(R u43 Z1789 43),(R Z5307 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),(R Z5695 u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3882,(R (R Z7056 u16 16) u80 80),(R Z613 u80 80)⟩,⟨Z1280,Z4885,(R Z7779 u94 94),Z1280⟩,⟨(R u118 Z1981 118),(R Z5405 u124 124),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u113 Z2725 113),(R Z5785 u127 127),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨Z146,(R u45 Z3117 45),(R (R Z6245 u16 16) u80 80),Z146⟩,⟨Z993,(R Z4435 u90 90),(R (R Z7317 u16 16) u80 80),Z993⟩,⟨Z1447,Z5014,Z1447,Z1447⟩,⟨Z2173,Z5528,Z2173,Z2173⟩⟩,⟨⟨Z310,Z3495,Z6723,Z310⟩,⟨Z1100,Z4656,(R Z7425 u94 94),Z1100⟩,⟨Z1612,(R Z5241 u90 90),Z1612,Z1612⟩,⟨(R u109 Z2319 109),(R Z5620 u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z455,Z3713,(R (R Z6901 u16 16) u80 80),Z455⟩,⟨Z1200,(R Z4813 u90 90),Z7589,Z1200⟩,⟨Z1847,Z5331,Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z5721,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4040 u124 124),Z7090,(R u109 Z663 109)⟩,⟨Z1315,Z4925,Z1315,Z1315⟩,⟨Z2029,(R Z5432 u90 90),Z2029,Z2029⟩,⟨Z2797,(R Z5808 u124 124),Z2797,Z2797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z2849 64),Z5839,(R u65 Z27 65)⟩,⟨Z776,Z4232,(R (R Z7178 u16 16) u80 80),Z776⟩,⟨Z1382,Z4952,Z1382,Z1382⟩,⟨Z2058,Z5467,Z2058,Z2058⟩⟩,⟨⟨Z183,(R u64 Z3282 64),Z6328,Z183⟩,⟨Z1018,Z4496,(R (R Z7345 u16 16) u80 80),Z1018⟩,⟨Z1503,Z5043,Z1503,Z1503⟩,⟨(R u107 Z2226 107),(R Z5558 u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z349,Z3557,Z6779,Z349⟩,⟨Z1149,(R (R Z4728 u124 124) u127 127),(R Z7458 u94 94),Z1149⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5267 u127 127),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2435,(R (R Z5647 u90 90) u124 124),Z2435,Z2435⟩⟩,⟨⟨(R u107 Z542 107),Z3767,(R Z6950 u94 94),(R u107 Z542 107)⟩,⟨Z1227,Z4845,Z7647,Z1227⟩,⟨Z1884,Z5364,Z1884,Z1884⟩,⟨Z2647,(R Z5749 u127 127),Z2647,Z2647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2916,(R Z5865 u127 127),(R u1 Z45 1)⟩,⟨Z932,Z4300,Z7241,Z932⟩,⟨Z1407,(R Z4979 u90 90),Z1407,Z1407⟩,⟨Z2081,Z5488,Z2081,Z2081⟩⟩,⟨⟨(R u65 Z226 65),Z3366,(R Z6460 u94 94),(R u65 Z226 65)⟩,⟨Z1034,(R Z4544 u124 124),(R (R (R Z7367 u16 16) u80 80) u94 94),Z1034⟩,⟨Z1573,Z5204,Z1573,Z1573⟩,⟨(R u43 Z2243 43),(R Z5583 u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R Z375 u16 16),Z3633,Z6818,(R Z375 u16 16)⟩,⟨Z1172,Z4772,Z7507,Z1172⟩,⟨Z1755,(R Z5289 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z5677 u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3858,Z6993,(R Z588 u16 16)⟩,⟨Z1245,Z4869,(R Z7735 u94 94),Z1245⟩,⟨Z1943,(R Z5389 u127 127),Z1943,Z1943⟩,⟨(R Z2678 u124 124),Z5769,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u43 Z3018 43),(R (R Z6108 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z980,Z4402,(R (R Z7300 u16 16) u80 80),Z980⟩,⟨Z1424,Z4998,Z1424,Z1424⟩,⟨Z2097,(R Z5510 u90 90),Z2097,Z2097⟩⟩,⟨⟨(R u78 Z287 78),Z3437,(R Z6578 u94 94),(R u78 Z287 78)⟩,⟨Z1077,Z4596,Z7411,Z1077⟩,⟨Z1589,Z5224,Z1589,Z1589⟩,⟨(R Z2294 u124 124),(R (R Z5605 u90 90) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z401 u80 80),Z3675,Z6857,(R Z401 u80 80)⟩,⟨Z1188,(R Z4796 u124 124),Z7541,Z1188⟩,⟨(R u107 Z1815 107),Z5315,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R Z5701 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z617 u80 80),Z3886,(R (R Z7060 u16 16) u80 80),(R Z617 u80 80)⟩,⟨(R Z1301 u90 90),Z4890,(R Z7785 u94 94),(R Z1301 u90 90)⟩,⟨Z1996,(R Z5411 u127 127),Z1996,Z1996⟩,⟨(R u126 (R u118 Z2769 118) 126),Z5791,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩⟩,⟨⟨⟨Z159,(R u126 (R u109 Z3141 109) 126),(R (R Z6249 u16 16) u80 80),Z159⟩,⟨Z998,(R Z4444 u90 90),(R (R Z7322 u16 16) u80 80),Z998⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5020 u127 127),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2178,Z5533,Z2178,Z2178⟩⟩,⟨⟨Z329,Z3501,Z6735,Z329⟩,⟨Z1107,(R Z4664 u124 124),Z7429,Z1107⟩,⟨(R Z1621 u127 127),(R (R Z5246 u90 90) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 Z2323 109),(R Z5625 u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z474,Z3719,(R (R Z6921 u16 16) u80 80),Z474⟩,⟨Z1207,Z4820,(R Z7600 u94 94),Z1207⟩,⟨Z1856,Z5336,Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z5727,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4084,Z7099,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1319,Z4929,Z1319,Z1319⟩,⟨Z2038,(R Z5438 u90 90),Z2038,Z2038⟩,⟨Z2817,(R (R Z5815 u124 124) u127 127),Z2817,Z2817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2832,(R Z5822 u127 127),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),Z4104,Z7120,(R Z746 u16 16)⟩,⟨Z1324,(R Z4936 u127 127),Z1324,Z1324⟩,⟨Z2047,Z5449,Z2047,Z2047⟩⟩,⟨⟨Z165,(R u64 Z3215 64),(R (R Z6261 u16 16) u80 80),Z165⟩,⟨Z1003,(R Z4454 u90 90),(R (R Z7329 u16 16) u80 80),Z1003⟩,⟨Z1471,(R Z5026 u124 124),Z1471,Z1471⟩,⟨(R Z2203 u110 110),(R Z5539 u124 124),(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨Z334,Z3517,(R (R Z6764 u16 16) u80 80),Z334⟩,⟨Z1124,Z4694,Z7439,Z1124⟩,⟨Z1626,Z5253,Z1626,Z1626⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z5633 u90 90),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨(R u78 Z486 78),Z3735,(R (R Z6927 u16 16) u80 80),(R u78 Z486 78)⟩,⟨Z1214,(R Z4827 u90 90),Z7607,Z1214⟩,⟨Z1864,(R Z5344 u90 90),Z1864,Z1864⟩,⟨(R u113 Z2612 113),Z5734,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u118 Z2869 118),(R Z5846 u127 127),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4252 u127 127),Z7191,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1388,Z4959,Z1388,Z1388⟩,⟨Z2063,Z5473,Z2063,Z2063⟩⟩,⟨⟨Z188,Z3322,Z6384,Z188⟩,⟨Z1023,Z4516,(R (R Z7351 u16 16) u80 80),Z1023⟩,⟨(R Z1514 u94 94),(R Z5050 u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2232 107),(R Z5565 u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z354,Z3575,Z6785,Z354⟩,⟨Z1156,Z4741,Z7477,Z1156⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),Z5273,(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),Z5658,(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z3795,Z6963,(R u107 Z554 107)⟩,⟨Z1233,Z4855,(R Z7657 u94 94),Z1233⟩,⟨Z1889,Z5373,Z1889,Z1889⟩,⟨Z2653,Z5756,Z2653,Z2653⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2949,Z5984,(R u65 Z66 65)⟩,⟨Z953,Z4351,(R Z7258 u94 94),Z953⟩,⟨Z1412,(R Z4985 u90 90),Z1412,Z1412⟩,⟨Z2086,Z5494,Z2086,Z2086⟩⟩,⟨⟨(R u65 Z237 65),Z3395,Z6470,(R u65 Z237 65)⟩,⟨Z1039,Z4564,(R (R Z7378 u16 16) u80 80),Z1039⟩,⟨Z1578,Z5210,Z1578,Z1578⟩,⟨(R u43 Z2248 43),(R Z5590 u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z380,Z3642,Z6834,Z380⟩,⟨Z1177,(R Z4781 u124 124),Z7516,Z1177⟩,⟨Z1775,Z5298,Z1775,Z1775⟩,⟨(R u113 Z2517 113),(R Z5684 u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z594,Z3863,(R Z7006 u94 94),Z594⟩,⟨Z1250,(R Z4875 u127 127),(R Z7769 u94 94),Z1250⟩,⟨(R Z1967 u54 54),(R Z5396 u127 127),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z5775,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3063 64),Z6138,(R u65 Z125 65)⟩,⟨Z985,(R Z4418 u127 127),(R (R Z7307 u16 16) u80 80),Z985⟩,⟨Z1429,Z5006,Z1429,Z1429⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5515 u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R u78 Z293 78),Z3464,Z6610,(R u78 Z293 78)⟩,⟨Z1091,Z4624,Z7416,Z1091⟩,⟨Z1600,(R Z5234 u127 127),Z1600,Z1600⟩,⟨(R u45 Z2306 45),(R Z5611 u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z406,Z3684,Z6869,Z406⟩,⟨Z1193,Z4805,Z7571,Z1193⟩,⟨(R u107 Z1830 107),Z5322,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z5713,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4006,Z7069,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1308,(R Z4897 u127 127),Z7798,Z1308⟩,⟨Z2018,Z5423,Z2018,Z2018⟩,⟨(R u126 (R u118 Z2777 118) 126),Z5798,(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2837 u127 127),(R Z5827 u127 127),(R u65 Z20 65)⟩,⟨Z750,Z4192,(R Z7139 u94 94),Z750⟩,⟨Z1330,Z4943,Z1330,Z1330⟩,⟨Z2051,Z5455,Z2051,Z2051⟩⟩,⟨⟨Z175,(R u64 Z3269 64),Z6302,Z175⟩,⟨Z1007,(R (R Z4459 u90 90) u124 124),(R (R Z7335 u16 16) u80 80),Z1007⟩,⟨Z1475,Z5032,Z1475,Z1475⟩,⟨(R u43 Z2212 43),Z5547,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z341,Z3525,(R (R Z6769 u16 16) u80 80),Z341⟩,⟨(R u118 Z1131 118),(R Z4706 u127 127),Z7445,(R u118 Z1131 118)⟩,⟨(R u64 Z1634 64),Z5258,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5638 u90 90),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u78 Z498 78),Z3758,Z6936,(R u78 Z498 78)⟩,⟨Z1218,(R Z4831 u90 90),Z7625,Z1218⟩,⟨Z1875,(R Z5348 u90 90),Z1875,Z1875⟩,⟨(R u113 Z2617 113),Z5739,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u118 Z2878 118),Z5853,(R u1 Z37 1)⟩,⟨Z883,Z4270,(R Z7218 u94 94),Z883⟩,⟨Z1392,(R Z4963 u124 124),Z1392,Z1392⟩,⟨Z2067,Z5477,Z2067,Z2067⟩⟩,⟨⟨Z192,Z3328,Z6428,Z192⟩,⟨Z1027,Z4524,(R (R Z7356 u16 16) u80 80),Z1027⟩,⟨Z1518,Z5193,Z1518,Z1518⟩,⟨(R u107 Z2236 107),Z5573,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z360,Z3591,(R Z6797 u94 94),Z360⟩,⟨Z1161,Z4745,(R Z7492 u94 94),Z1161⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5280,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z5667,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z559,Z3825,(R Z6973 u94 94),Z559⟩,⟨Z1237,Z4861,(R Z7688 u94 94),Z1237⟩,⟨(R u45 Z1899 45),(R Z5381 u127 127),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2664,Z5761,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2968 u62 62),Z6012,(R u65 Z70 65)⟩,⟨Z967,(R Z4366 u127 127),(R (R Z7293 u16 16) u80 80),Z967⟩,⟨Z1416,(R (R Z4990 u90 90) u127 127),Z1416,Z1416⟩,⟨Z2090,Z5499,Z2090,Z2090⟩⟩,⟨⟨Z263,Z3413,(R Z6500 u94 94),Z263⟩,⟨Z1044,Z4574,(R (R Z7390 u16 16) u80 80),Z1044⟩,⟨Z1582,Z5216,Z1582,Z1582⟩,⟨(R u43 Z2252 43),(R (R Z5595 u90 90) u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z386,Z3653,(R Z6848 u94 94),Z386⟩,⟨Z1181,Z4789,Z7526,Z1181⟩,⟨Z1781,Z5303,Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R Z5692 u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z607,Z3875,Z7016,Z607⟩,⟨Z1254,(R Z4880 u124 124),(R Z7774 u94 94),Z1254⟩,⟨(R u118 Z1975 118),(R Z5402 u127 127),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u113 Z2718 113),(R Z5780 u124 124),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3070 64),(R (R Z6171 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z990,(R Z4432 u90 90),(R (R (R Z7311 u16 16) u80 80) u94 94),Z990⟩,⟨Z1433,(R Z5011 u127 127),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5520 u90 90) u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z305,Z3489,Z6718,Z305⟩,⟨Z1096,(R Z4640 u124 124),Z7421,Z1096⟩,⟨Z1606,(R Z5238 u90 90),Z1606,Z1606⟩,⟨(R u45 Z2310 45),(R (R Z5616 u90 90) u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z437 65),Z3708,Z6889,(R u65 Z437 65)⟩,⟨Z1197,Z4809,Z7576,Z1197⟩,⟨Z1840,(R Z5327 u90 90),Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z5718,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4020,Z7079,(R u109 Z657 109)⟩,⟨Z1312,Z4921,Z1312,Z1312⟩,⟨Z2025,Z5427,Z2025,Z2025⟩,⟨Z2787,(R Z5804 u124 124),Z2787,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z2845 64),(R Z5832 u124 124),(R u65 Z24 65)⟩,⟨(R Z773 u80 80),Z4212,(R (R Z7173 u16 16) u80 80),(R Z773 u80 80)⟩,⟨Z1362,Z4948,Z1362,Z1362⟩,⟨Z2055,Z5464,Z2055,Z2055⟩⟩,⟨⟨Z179,(R u64 Z3273 64),(R Z6316 u94 94),Z179⟩,⟨Z1015,Z4478,(R (R Z7340 u16 16) u80 80),Z1015⟩,⟨Z1489,(R Z5039 u124 124),Z1489,Z1489⟩,⟨(R u43 Z2223 43),Z5554,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z346,Z3545,(R (R Z6773 u16 16) u80 80),Z346⟩,⟨(R u118 Z1140 118),(R Z4712 u124 124),(R Z7454 u94 94),(R u118 Z1140 118)⟩,⟨(R u64 Z1643 64),Z5263,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5643 u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u43 Z519 43),Z3763,Z6941,(R u43 Z519 43)⟩,⟨Z1223,(R (R Z4835 u90 90) u124 124),Z7637,Z1223⟩,⟨Z1881,Z5354,Z1881,Z1881⟩,⟨Z2643,(R Z5744 u124 124),Z2643,Z2643⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2891 u128 128),(R Z5859 u127 127),(R u1 Z42 1)⟩,⟨Z907,Z4288,(R Z7229 u94 94),Z907⟩,⟨Z1399,Z4975,Z1399,Z1399⟩,⟨Z2077,Z5484,Z2077,Z2077⟩⟩,⟨⟨Z218,Z3351,Z6454,Z218⟩,⟨Z1031,Z4536,(R (R (R Z7363 u16 16) u80 80) u94 94),Z1031⟩,⟨Z1530,Z5201,Z1530,Z1530⟩,⟨(R u107 Z2240 107),(R Z5578 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z369,Z3617,Z6810,Z369⟩,⟨Z1167,Z4768,Z7501,Z1167⟩,⟨Z1748,Z5286,Z1748,Z1748⟩,⟨(R u113 Z2509 113),Z5674,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z579,Z3847,Z6980,Z579⟩,⟨Z1242,(R Z4865 u124 124),(R Z7703 u94 94),Z1242⟩,⟨(R u109 Z1930 109),Z5385,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2675 u124 124),(R Z5765 u124 124),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z2996 u90 90) u124 124),Z6056,(R u1 Z92 1)⟩,⟨Z971,Z4378,(R (R Z7297 u16 16) u80 80),Z971⟩,⟨Z1421,Z4995,Z1421,Z1421⟩,⟨Z2094,(R Z5505 u127 127),Z2094,Z2094⟩⟩,⟨⟨(R u78 Z282 78),Z3433,Z6552,(R u78 Z282 78)⟩,⟨Z1070,(R Z4586 u127 127),(R Z7402 u94 94),Z1070⟩,⟨Z1586,(R Z5221 u127 127),Z1586,Z1586⟩,⟨(R u107 Z2273 107),(R Z5602 u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z395,Z3671,(R Z6853 u94 94),Z395⟩,⟨Z1185,Z4793,(R Z7534 u94 94),Z1185⟩,⟨(R u43 Z1792 43),(R Z5309 u127 127),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2526 49),(R Z5697 u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z614 u80 80),Z3883,(R (R Z7057 u16 16) u80 80),(R Z614 u80 80)⟩,⟨Z1292,(R Z4886 u124 124),(R Z7780 u94 94),Z1292⟩,⟨(R u118 Z1985 118),(R Z5407 u127 127),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u113 Z2726 113),(R (R Z5787 u124 124) u127 127),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨Z152,(R u45 Z3121 45),(R (R Z6246 u16 16) u80 80),Z152⟩,⟨Z994,(R Z4436 u90 90),(R (R Z7318 u16 16) u80 80),Z994⟩,⟨Z1456,Z5015,Z1456,Z1456⟩,⟨Z2175,(R Z5529 u124 124),Z2175,Z2175⟩⟩,⟨⟨Z320,Z3496,Z6724,Z320⟩,⟨Z1101,Z4658,Z7426,Z1101⟩,⟨Z1615,(R Z5242 u90 90),Z1615,Z1615⟩,⟨(R u109 Z2320 109),(R Z5621 u90 90),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z459,Z3715,(R (R Z6917 u16 16) u80 80),Z459⟩,⟨Z1201,Z4815,(R Z7597 u94 94),Z1201⟩,⟨Z1849,Z5332,Z1849,Z1849⟩,⟨(R u49 Z2578 49),(R Z5722 u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4048 u127 127),Z7095,(R u109 Z664 109)⟩,⟨Z1316,Z4926,Z1316,Z1316⟩,⟨Z2032,(R Z5433 u90 90),Z2032,Z2032⟩,⟨Z2807,(R Z5810 u127 127),Z2807,Z2807⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z2857 64),(R Z5840 u124 124),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4234,(R (R (R Z7179 u16 16) u80 80) u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1383,(R Z4953 u90 90),Z1383,Z1383⟩,⟨Z2059,Z5468,Z2059,Z2059⟩⟩,⟨⟨Z184,(R u64 Z3283 64),Z6332,Z184⟩,⟨Z1019,Z4498,(R (R Z7346 u16 16) u80 80),Z1019⟩,⟨Z1506,(R Z5044 u124 124),Z1506,Z1506⟩,⟨(R u107 Z2227 107),Z5559,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z350,Z3560,Z6780,Z350⟩,⟨Z1151,Z4735,(R Z7459 u94 94),Z1151⟩,⟨(R (R Z1673 u94 94) u128 128),Z5268,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u64 Z2449 64),(R (R Z5649 u90 90) u127 127),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u107 Z545 107),Z3769,Z6959,(R u107 Z545 107)⟩,⟨Z1228,(R Z4846 u124 124),(R Z7652 u94 94),Z1228⟩,⟨Z1885,Z5368,Z1885,Z1885⟩,⟨Z2648,(R (R Z5751 u124 124) u127 127),Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2921 113),(R (R Z5867 u124 124) u127 127),(R u65 Z62 65)⟩,⟨(R Z933 u90 90),(R Z4304 u124 124),Z7246,(R Z933 u90 90)⟩,⟨Z1408,(R Z4980 u90 90),Z1408,Z1408⟩,⟨Z2082,Z5489,Z2082,Z2082⟩⟩,⟨⟨(R u65 Z227 65),Z3388,Z6462,(R u65 Z227 65)⟩,⟨Z1035,(R Z4550 u127 127),(R (R (R Z7368 u16 16) u80 80) u94 94),Z1035⟩,⟨Z1574,(R Z5205 u124 124),Z1574,Z1574⟩,⟨(R u43 Z2244 43),(R (R Z5585 u124 124) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z376,Z3635,(R Z6820 u94 94),Z376⟩,⟨Z1173,Z4774,Z7510,Z1173⟩,⟨Z1756,(R Z5291 u127 127),Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z5679 u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z589,Z3859,(R Z7001 u94 94),Z589⟩,⟨Z1246,Z4870,(R Z7736 u94 94),Z1246⟩,⟨Z1956,Z5390,Z1956,Z1956⟩,⟨(R Z2679 u124 124),Z5770,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u107 Z3041 107),Z6120,(R u65 Z115 65)⟩,⟨Z981,Z4404,(R (R Z7301 u16 16) u80 80),Z981⟩,⟨Z1425,(R Z4999 u124 124),Z1425,Z1425⟩,⟨Z2098,(R Z5511 u90 90),Z2098,Z2098⟩⟩,⟨⟨(R u78 Z288 78),Z3439,(R Z6580 u94 94),(R u78 Z288 78)⟩,⟨Z1082,Z4600,Z7412,Z1082⟩,⟨Z1590,Z5225,Z1590,Z1590⟩,⟨(R u45 Z2297 45),(R (R Z5607 u90 90) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z402,Z3679,Z6858,Z402⟩,⟨Z1189,(R Z4798 u127 127),Z7567,Z1189⟩,⟨(R u107 Z1818 107),Z5317,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z5702 u124 124),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z618,Z3887,(R (R Z7061 u16 16) u80 80),Z618⟩,⟨(R Z1302 u90 90),(R Z4891 u124 124),(R Z7788 u94 94),(R Z1302 u90 90)⟩,⟨Z2002,(R Z5412 u124 124),Z2002,Z2002⟩,⟨(R u126 (R u118 Z2771 118) 126),Z5792,(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩⟩,⟨⟨⟨Z160,(R u109 Z3150 109),(R (R Z6252 u16 16) u80 80),Z160⟩,⟨Z999,(R Z4449 u90 90),(R (R (R Z7323 u16 16) u80 80) u94 94),Z999⟩,⟨(R (R Z1465 u90 90) u124 124),Z5021,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2179,Z5534,Z2179,Z2179⟩⟩,⟨⟨Z330,Z3505,Z6736,Z330⟩,⟨Z1109,(R Z4672 u127 127),Z7432,Z1109⟩,⟨(R Z1622 u127 127),Z5247,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u109 Z2324 109),(R Z5627 u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z475,Z3721,(R (R (R Z6923 u16 16) u80 80) u94 94),Z475⟩,⟨Z1209,Z4821,(R Z7602 u94 94),Z1209⟩,⟨Z1858,(R Z5337 u124 124),Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z5728,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),Z4085,Z7102,(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨Z1320,Z4931,Z1320,Z1320⟩,⟨Z2041,(R Z5439 u90 90),Z2041,Z2041⟩,⟨Z2819,Z5817,Z2819,Z2819⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2834 u127 127),Z5823,(R u1 Z16 1)⟩,⟨(R Z747 u16 16),Z4108,(R Z7128 u94 94),(R Z747 u16 16)⟩,⟨Z1325,Z4937,Z1325,Z1325⟩,⟨Z2048,Z5450,Z2048,Z2048⟩⟩,⟨⟨Z172,(R u64 Z3216 64),(R (R Z6263 u16 16) u80 80),Z172⟩,⟨Z1004,(R Z4456 u90 90),(R (R Z7332 u16 16) u80 80),Z1004⟩,⟨Z1472,(R Z5028 u127 127),Z1472,Z1472⟩,⟨(R Z2204 u110 110),(R Z5541 u127 127),(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨Z335,Z3519,(R (R Z6766 u16 16) u80 80),Z335⟩,⟨(R u118 Z1125 118),Z4696,Z7441,(R u118 Z1125 118)⟩,⟨Z1627,Z5254,Z1627,Z1627⟩,⟨(R u45 Z2330 45),(R Z5634 u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z489,Z3737,Z6933,Z489⟩,⟨Z1215,(R Z4828 u90 90),Z7612,Z1215⟩,⟨Z1869,(R Z5345 u90 90),Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z5735 u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u118 Z2870 118),(R Z5847 u124 124),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4258,Z7192,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1389,Z4960,Z1389,Z1389⟩,⟨Z2064,Z5474,Z2064,Z2064⟩⟩,⟨⟨Z189,Z3323,Z6404,Z189⟩,⟨Z1024,Z4518,(R (R (R Z7353 u16 16) u80 80) u94 94),Z1024⟩,⟨(R Z1515 u94 94),(R Z5051 u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2233 107),Z5568,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z356,Z3577,Z6788,Z356⟩,⟨Z1158,Z4742,Z7481,Z1158⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5274 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),Z5659,(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z3799,Z6965,(R u107 Z556 107)⟩,⟨Z1234,(R Z4856 u124 124),(R Z7658 u94 94),Z1234⟩,⟨Z1890,Z5377,Z1890,Z1890⟩,⟨Z2654,Z5757,Z2654,Z2654⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2956,Z5992,(R u65 Z67 65)⟩,⟨Z954,Z4352,(R Z7259 u94 94),Z954⟩,⟨Z1413,(R Z4986 u90 90),Z1413,Z1413⟩,⟨Z2087,Z5495,Z2087,Z2087⟩⟩,⟨⟨(R u65 Z239 65),Z3399,Z6472,(R u65 Z239 65)⟩,⟨Z1040,Z4568,(R (R Z7380 u16 16) u80 80),Z1040⟩,⟨Z1579,Z5213,Z1579,Z1579⟩,⟨(R u43 Z2249 43),(R Z5592 u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z382,Z3649,Z6837,Z382⟩,⟨Z1178,(R Z4783 u127 127),Z7517,Z1178⟩,⟨Z1778,Z5299,Z1778,Z1778⟩,⟨(R u113 Z2518 113),(R Z5686 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z599,Z3864,(R Z7007 u94 94),Z599⟩,⟨Z1251,Z4876,(R Z7770 u94 94),Z1251⟩,⟨(R Z1968 u54 54),Z5397,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z5776 u124 124),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3065 64),Z6140,(R u65 Z126 65)⟩,⟨Z986,(R Z4420 u127 127),(R (R Z7308 u16 16) u80 80),Z986⟩,⟨Z1430,Z5007,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5516 u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z296,Z3465,Z6612,Z296⟩,⟨Z1093,Z4628,Z7417,Z1093⟩,⟨Z1601,(R Z5235 u90 90),Z1601,Z1601⟩,⟨(R u45 Z2307 45),(R Z5612 u90 90),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3686,(R (R Z6885 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1194,Z4806,Z7572,Z1194⟩,⟨Z1833,Z5323,Z1833,Z1833⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z5714 u124 124),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4008,Z7070,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1309,(R Z4898 u124 124),Z7803,Z1309⟩,⟨Z2020,Z5424,Z2020,Z2020⟩,⟨(R u126 (R u118 Z2778 118) 126),(R Z5799 u124 124),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2838 u127 127),Z5828,(R u65 Z21 65)⟩,⟨Z764,Z4196,(R Z7140 u94 94),Z764⟩,⟨Z1331,Z4944,Z1331,Z1331⟩,⟨Z2052,Z5459,Z2052,Z2052⟩⟩,⟨⟨Z176,(R u64 Z3270 64),Z6304,Z176⟩,⟨Z1008,(R (R Z4460 u90 90) u124 124),(R (R Z7336 u16 16) u80 80),Z1008⟩,⟨Z1477,(R Z5033 u124 124),Z1477,Z1477⟩,⟨(R u43 Z2213 43),(R Z5548 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z342,Z3530,(R (R (R Z6770 u16 16) u80 80) u94 94),Z342⟩,⟨Z1133,(R Z4708 u127 127),Z7448,Z1133⟩,⟨Z1636,Z5259,Z1636,Z1636⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5639 u90 90),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z500,Z3759,(R Z6937 u94 94),Z500⟩,⟨Z1219,(R Z4832 u90 90),Z7633,Z1219⟩,⟨Z1876,(R (R Z5349 u90 90) u124 124),Z1876,Z1876⟩,⟨Z2626,(R Z5740 u124 124),Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u118 Z2879 118),(R Z5854 u124 124),(R u1 Z38 1)⟩,⟨Z894,Z4276,Z7220,Z894⟩,⟨Z1393,(R Z4965 u127 127),Z1393,Z1393⟩,⟨Z2068,(R Z5478 u124 124),Z2068,Z2068⟩⟩,⟨⟨Z193,Z3335,Z6440,Z193⟩,⟨Z1028,Z4528,(R (R Z7357 u16 16) u80 80),Z1028⟩,⟨Z1520,(R Z5195 u90 90),Z1520,Z1520⟩,⟨(R u107 Z2237 107),(R Z5574 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z363,Z3601,Z6801,Z363⟩,⟨Z1162,Z4747,Z7493,Z1162⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5281,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),Z5668,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z565,Z3830,Z6974,Z565⟩,⟨Z1238,Z4862,Z7695,Z1238⟩,⟨(R u109 Z1918 109),Z5382,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2666,Z5762,Z2666,Z2666⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2971 u62 62),Z6042,(R u65 Z71 65)⟩,⟨Z968,(R Z4368 u127 127),(R (R Z7294 u16 16) u80 80),Z968⟩,⟨Z1417,Z4992,Z1417,Z1417⟩,⟨Z2091,(R Z5500 u124 124),Z2091,Z2091⟩⟩,⟨⟨(R u78 Z275 78),Z3417,Z6538,(R u78 Z275 78)⟩,⟨Z1057,Z4576,Z7398,Z1057⟩,⟨Z1583,Z5217,Z1583,Z1583⟩,⟨(R u107 Z2269 107),(R (R Z5597 u90 90) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z389,Z3654,(R Z6849 u94 94),Z389⟩,⟨Z1182,Z4790,(R Z7531 u94 94),Z1182⟩,⟨Z1782,(R Z5304 u124 124),Z1782,Z1782⟩,⟨Z2522,Z5693,Z2522,Z2522⟩⟩,⟨⟨Z611,Z3880,Z7022,Z611⟩,⟨Z1255,(R Z4882 u127 127),(R Z7776 u94 94),Z1255⟩,⟨Z1976,Z5403,Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z5782 u127 127),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨Z139,Z3076,(R (R Z6234 u16 16) u80 80),Z139⟩,⟨Z991,(R Z4433 u90 90),(R (R Z7312 u16 16) u80 80),Z991⟩,⟨Z1444,Z5012,Z1444,Z1444⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5521,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z308,Z3491,Z6719,Z308⟩,⟨Z1097,(R Z4648 u127 127),Z7423,Z1097⟩,⟨Z1609,(R Z5239 u90 90),Z1609,Z1609⟩,⟨(R u45 Z2311 45),(R Z5617 u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3710,(R Z6892 u94 94),(R u65 Z440 65)⟩,⟨Z1198,(R Z4810 u124 124),(R Z7579 u94 94),Z1198⟩,⟨Z1841,Z5329,Z1841,Z1841⟩,⟨(R u113 Z2558 113),Z5719,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4032,Z7082,(R u109 Z659 109)⟩,⟨Z1313,Z4922,Z1313,Z1313⟩,⟨Z2026,(R Z5428 u124 124),Z2026,Z2026⟩,⟨Z2795,(R Z5806 u127 127),Z2795,Z2795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2847,(R Z5834 u127 127),(R u65 Z25 65)⟩,⟨(R Z774 u80 80),Z4220,(R (R Z7176 u16 16) u80 80),(R Z774 u80 80)⟩,⟨Z1371,(R Z4949 u124 124),Z1371,Z1371⟩,⟨Z2056,Z5465,Z2056,Z2056⟩⟩,⟨⟨Z180,(R u64 Z3274 64),Z6320,Z180⟩,⟨Z1016,Z4488,(R (R Z7343 u16 16) u80 80),Z1016⟩,⟨Z1490,(R Z5041 u127 127),Z1490,Z1490⟩,⟨(R u43 Z2224 43),Z5555,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z347,Z3546,(R (R Z6774 u16 16) u80 80),Z347⟩,⟨(R Z1142 u94 94),(R Z4720 u127 127),(R Z7455 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1646 u16 16),Z5264,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5644 u90 90) u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u43 Z522 43),Z3764,Z6944,(R u43 Z522 43)⟩,⟨Z1224,(R (R Z4837 u90 90) u127 127),Z7641,Z1224⟩,⟨Z1882,Z5359,Z1882,Z1882⟩,⟨Z2645,(R Z5746 u127 127),Z2645,Z2645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2893,(R (R Z5861 u124 124) u127 127),(R u1 Z43 1)⟩,⟨(R Z930 u90 90),Z4292,Z7238,(R Z930 u90 90)⟩,⟨Z1403,(R Z4976 u124 124),Z1403,Z1403⟩,⟨Z2079,(R Z5485 u124 124),Z2079,Z2079⟩⟩,⟨⟨(R u65 Z221 65),Z3357,Z6456,(R u65 Z221 65)⟩,⟨Z1032,Z4538,(R (R (R Z7364 u16 16) u80 80) u94 94),Z1032⟩,⟨(R (R Z1545 u14 14) u62 62),Z5202,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u107 Z2241 107),(R Z5580 u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z372,Z3620,Z6812,Z372⟩,⟨Z1168,Z4769,Z7502,Z1168⟩,⟨Z1749,Z5287,Z1749,Z1749⟩,⟨(R u113 Z2510 113),Z5675,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3848,(R Z6983 u94 94),(R Z586 u16 16)⟩,⟨Z1243,(R Z4867 u127 127),(R Z7733 u94 94),Z1243⟩,⟨(R u109 Z1931 109),Z5386,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2676 u124 124),(R Z5767 u127 127),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u43 Z3005 43),(R Z6066 u94 94),(R u1 Z100 1)⟩,⟨Z972,Z4380,(R (R (R Z7298 u16 16) u80 80) u94 94),Z972⟩,⟨Z1422,Z4996,Z1422,Z1422⟩,⟨Z2095,(R (R Z5507 u124 124) u127 127),Z2095,Z2095⟩⟩,⟨⟨(R u78 Z284 78),Z3434,(R Z6572 u94 94),(R u78 Z284 78)⟩,⟨Z1071,(R Z4588 u127 127),Z7403,Z1071⟩,⟨Z1587,(R Z5222 u90 90),Z1587,Z1587⟩,⟨(R u107 Z2275 107),(R Z5603 u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z398,Z3672,(R Z6854 u94 94),Z398⟩,⟨Z1186,Z4794,(R Z7536 u94 94),Z1186⟩,⟨(R u43 Z1793 43),(R (R Z5311 u124 124) u127 127),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2530 49),Z5698,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z615,Z3884,(R (R Z7058 u16 16) u80 80),Z615⟩,⟨Z1293,(R Z4888 u127 127),(R Z7782 u94 94),Z1293⟩,⟨(R u118 Z1988 118),Z5408,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u126 (R u118 Z2762 118) 126),Z5789,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩⟩,⟨⟨⟨Z156,(R u126 (R u109 Z3137 109) 126),(R (R Z6247 u16 16) u80 80),Z156⟩,⟨Z995,(R Z4438 u90 90),(R (R Z7320 u16 16) u80 80),Z995⟩,⟨(R (R Z1461 u90 90) u124 124),Z5017,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2176,(R Z5531 u127 127),Z2176,Z2176⟩⟩,⟨⟨Z323,Z3498,Z6725,Z323⟩,⟨Z1103,(R Z4661 u124 124),Z7427,Z1103⟩,⟨Z1619,(R Z5243 u90 90),Z1619,Z1619⟩,⟨(R u109 Z2321 109),(R (R Z5622 u90 90) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z463,Z3716,(R (R Z6919 u16 16) u80 80),Z463⟩,⟨Z1202,Z4816,(R Z7598 u94 94),Z1202⟩,⟨Z1850,Z5333,Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z5724 u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z702 78),Z4056,Z7097,(R u78 Z702 78)⟩,⟨Z1317,Z4927,Z1317,Z1317⟩,⟨Z2034,(R Z5434 u90 90),Z2034,Z2034⟩,⟨Z2809,(R Z5811 u124 124),Z2809,Z2809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 Z2858 64),(R Z5842 u127 127),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4236,(R (R Z7180 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1384,Z4956,Z1384,Z1384⟩,⟨Z2060,Z5469,Z2060,Z2060⟩⟩,⟨⟨Z185,(R u64 Z3284 64),Z6356,Z185⟩,⟨Z1020,Z4500,(R (R Z7347 u16 16) u80 80),Z1020⟩,⟨Z1507,(R Z5046 u127 127),Z1507,Z1507⟩,⟨(R u107 Z2228 107),Z5561,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z351,Z3564,Z6781,Z351⟩,⟨Z1152,Z4736,Z7465,Z1152⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),Z5269,(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R Z2457 u16 16),(R (R (R Z5651 u90 90) u124 124) u127 127),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u107 Z547 107),Z3773,Z6960,(R u107 Z547 107)⟩,⟨Z1229,(R Z4848 u127 127),(R Z7653 u94 94),Z1229⟩,⟨Z1886,Z5369,Z1886,Z1886⟩,⟨Z2650,Z5753,Z2650,Z2650⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2928 113),(R (R Z5870 u124 124) u127 127),(R u65 Z63 65)⟩,⟨(R Z934 u90 90),Z4344,(R Z7248 u94 94),(R Z934 u90 90)⟩,⟨Z1409,(R Z4981 u90 90),Z1409,Z1409⟩,⟨Z2083,Z5490,Z2083,Z2083⟩⟩,⟨⟨(R u65 Z231 65),Z3392,Z6464,(R u65 Z231 65)⟩,⟨Z1036,(R Z4552 u127 127),(R (R Z7371 u16 16) u80 80),Z1036⟩,⟨Z1575,(R Z5207 u127 127),Z1575,Z1575⟩,⟨(R u43 Z2245 43),(R Z5587 u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R Z377 u16 16),Z3637,Z6824,(R Z377 u16 16)⟩,⟨Z1174,Z4775,Z7512,Z1174⟩,⟨Z1768,Z5294,Z1768,Z1768⟩,⟨(R u113 Z2514 113),Z5681,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3860,(R Z7002 u94 94),(R Z590 u16 16)⟩,⟨Z1247,Z4871,(R Z7738 u94 94),Z1247⟩,⟨(R Z1964 u54 54),Z5392,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R Z2680 u124 124),(R Z5771 u124 124),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u107 Z3045 107),Z6130,(R u65 Z116 65)⟩,⟨Z982,Z4406,(R (R Z7302 u16 16) u80 80),Z982⟩,⟨Z1426,(R Z5001 u127 127),Z1426,Z1426⟩,⟨Z2099,(R Z5512 u90 90),Z2099,Z2099⟩⟩,⟨⟨Z289,Z3460,(R Z6582 u94 94),Z289⟩,⟨Z1083,Z4608,Z7413,Z1083⟩,⟨Z1591,Z5230,Z1591,Z1591⟩,⟨(R u45 Z2299 45),(R Z5608 u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z403 u80 80),Z3680,Z6861,(R Z403 u80 80)⟩,⟨Z1190,Z4799,Z7568,Z1190⟩,⟨(R u107 Z1819 107),Z5318,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z5704 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u45 Z631 45),Z3976,(R (R Z7062 u16 16) u80 80),(R u45 Z631 45)⟩,⟨(R Z1304 u90 90),(R Z4893 u127 127),(R Z7789 u94 94),(R Z1304 u90 90)⟩,⟨Z2006,(R Z5414 u127 127),Z2006,Z2006⟩,⟨(R u118 Z2772 118),(R Z5793 u124 124),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩⟩,⟨⟨⟨Z161,(R u109 Z3151 109),(R (R Z6256 u16 16) u80 80),Z161⟩,⟨Z1000,(R Z4450 u90 90),(R (R Z7324 u16 16) u80 80),Z1000⟩,⟨Z1466,Z5023,Z1466,Z1466⟩,⟨Z2197,Z5535,Z2197,Z2197⟩⟩,⟨⟨Z331,Z3506,(R Z6739 u94 94),Z331⟩,⟨Z1112,Z4676,Z7434,Z1112⟩,⟨(R Z1623 u127 127),Z5248,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u109 Z2325 109),(R Z5628 u90 90),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z481 u14 14),Z3722,(R (R Z6924 u16 16) u80 80),(R Z481 u14 14)⟩,⟨Z1211,Z4822,(R Z7603 u94 94),Z1211⟩,⟨Z1859,(R Z5339 u127 127),Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R Z5729 u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4087,(R Z7109 u94 94),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1321,Z4932,Z1321,Z1321⟩,⟨Z2043,(R (R Z5440 u90 90) u124 124),Z2043,Z2043⟩,⟨Z2820,Z5818,Z2820,Z2820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z2835 u127 127),Z5824,(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R Z4112 u124 124),Z7135,(R Z748 u16 16)⟩,⟨Z1326,(R Z4939 u90 90),Z1326,Z1326⟩,⟨Z2049,(R Z5451 u124 124),Z2049,Z2049⟩⟩,⟨⟨Z173,(R u64 Z3220 64),Z6296,Z173⟩,⟨Z1005,(R (R Z4457 u90 90) u124 124),(R (R Z7333 u16 16) u80 80),Z1005⟩,⟨Z1473,Z5029,Z1473,Z1473⟩,⟨(R Z2206 u110 110),Z5544,(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨Z336,Z3521,(R (R Z6767 u16 16) u80 80),Z336⟩,⟨Z1127,(R Z4698 u124 124),Z7442,Z1127⟩,⟨(R u64 Z1629 64),(R Z5255 u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u45 Z2331 45),(R (R Z5635 u90 90) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u78 Z492 78),Z3741,Z6934,(R u78 Z492 78)⟩,⟨Z1216,(R Z4829 u90 90),Z7616,Z1216⟩,⟨Z1870,(R Z5346 u90 90),Z1870,Z1870⟩,⟨(R u113 Z2614 113),(R Z5737 u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨Z35,Z2873,(R Z5849 u127 127),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4260,(R Z7193 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1390,Z4961,Z1390,Z1390⟩,⟨Z2065,Z5475,Z2065,Z2065⟩⟩,⟨⟨Z190,Z3325,(R Z6416 u94 94),Z190⟩,⟨Z1025,Z4520,(R (R Z7354 u16 16) u80 80),Z1025⟩,⟨(R Z1516 u94 94),(R Z5053 u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2234 107),(R Z5569 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z357,Z3578,Z6791,Z357⟩,⟨Z1159,Z4743,Z7489,Z1159⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5276 u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z5660 u124 124),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z3800,Z6966,(R u107 Z557 107)⟩,⟨Z1235,Z4859,Z7665,Z1235⟩,⟨(R u45 Z1892 45),Z5378,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2660,(R Z5758 u124 124),Z2660,Z2660⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2962,(R Z5994 u94 94),(R u65 Z68 65)⟩,⟨Z958,(R Z4358 u124 124),(R Z7260 u94 94),Z958⟩,⟨Z1414,(R Z4987 u90 90),Z1414,Z1414⟩,⟨Z2088,(R Z5496 u124 124),Z2088,Z2088⟩⟩,⟨⟨Z247,Z3403,Z6474,Z247⟩,⟨Z1041,Z4570,(R (R Z7386 u16 16) u80 80),Z1041⟩,⟨Z1580,Z5214,Z1580,Z1580⟩,⟨(R u43 Z2250 43),(R Z5593 u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z383,Z3651,(R Z6839 u94 94),Z383⟩,⟨Z1179,Z4784,Z7520,Z1179⟩,⟨Z1779,(R Z5300 u124 124),Z1779,Z1779⟩,⟨(R u113 Z2519 113),Z5689,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z605,Z3866,Z7009,Z605⟩,⟨Z1252,Z4878,(R Z7771 u94 94),Z1252⟩,⟨(R Z1969 u54 54),Z5399,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z5778 u127 127),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3067,Z6146,(R u65 Z127 65)⟩,⟨Z988,(R Z4426 u90 90),(R (R Z7309 u16 16) u80 80),Z988⟩,⟨Z1431,Z5008,Z1431,Z1431⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5517 u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z300,Z3467,Z6620,Z300⟩,⟨Z1094,Z4632,Z7418,Z1094⟩,⟨Z1603,(R Z5236 u90 90),Z1603,Z1603⟩,⟨(R u45 Z2308 45),(R Z5613 u90 90),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z429,Z3688,Z6886,Z429⟩,⟨Z1195,Z4807,Z7573,Z1195⟩,⟨Z1837,(R Z5324 u124 124),Z1837,Z1837⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z5716 u127 127),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4012,(R Z7073 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1310,(R Z4900 u127 127),Z1310,Z1310⟩,⟨Z2021,Z5425,Z2021,Z2021⟩,⟨(R u126 (R u118 Z2780 118) 126),(R Z5801 u127 127),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2839 u127 127),(R Z5829 u124 124),(R u65 Z22 65)⟩,⟨Z767,Z4200,(R Z7142 u94 94),Z767⟩,⟨Z1360,Z4946,Z1360,Z1360⟩,⟨Z2053,(R Z5461 u124 124),Z2053,Z2053⟩⟩,⟨⟨Z177,(R u64 Z3271 64),Z6312,Z177⟩,⟨Z1009,(R (R Z4466 u90 90) u127 127),(R (R Z7337 u16 16) u80 80),Z1009⟩,⟨Z1483,(R Z5035 u127 127),Z1483,Z1483⟩,⟨(R u43 Z2214 43),(R Z5550 u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z343,Z3533,(R (R Z6771 u16 16) u80 80),Z343⟩,⟨(R u118 Z1134 118),(R Z4709 u124 124),Z7451,(R u118 Z1134 118)⟩,⟨(R u64 Z1638 64),Z5260,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5640 u90 90) u124 124),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u78 Z503 78),Z3760,Z6938,(R u78 Z503 78)⟩,⟨Z1220,(R Z4833 u90 90),(R Z7634 u94 94),Z1220⟩,⟨Z1879,(R (R Z5351 u90 90) u127 127),Z1879,Z1879⟩,⟨Z2628,(R Z5742 u127 127),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u118 Z2882 118),(R Z5856 u127 127),(R u1 Z39 1)⟩,⟨Z905,Z4280,Z7227,Z905⟩,⟨Z1394,(R Z4966 u90 90),Z1394,Z1394⟩,⟨Z2069,(R Z5480 u127 127),Z2069,Z2069⟩⟩,⟨⟨(R u1 Z200 1),Z3337,Z6442,(R u1 Z200 1)⟩,⟨Z1029,Z4532,(R (R Z7360 u16 16) u80 80),Z1029⟩,⟨Z1521,Z5199,Z1521,Z1521⟩,⟨(R u107 Z2238 107),(R Z5576 u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z365,Z3613,Z6806,Z365⟩,⟨Z1163,(R Z4748 u124 124),Z7495,Z1163⟩,⟨Z1731,(R Z5282 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R Z5669 u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z567,Z3835,Z6976,Z567⟩,⟨Z1240,Z4863,(R Z7697 u94 94),Z1240⟩,⟨(R u109 Z1924 109),Z5383,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2670,Z5763,Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 Z2978 126),Z6044,(R u1 Z89 1)⟩,⟨Z969,(R Z4370 u90 90),(R (R Z7295 u16 16) u80 80),Z969⟩,⟨Z1419,Z4993,Z1419,Z1419⟩,⟨Z2092,(R Z5502 u127 127),Z2092,Z2092⟩⟩,⟨⟨Z277,Z3418,Z6540,Z277⟩,⟨Z1065,(R Z4578 u124 124),Z7399,Z1065⟩,⟨Z1584,Z5218,Z1584,Z1584⟩,⟨(R u107 Z2270 107),(R Z5599 u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z391,Z3656,(R Z6850 u94 94),Z391⟩,⟨Z1183,Z4791,(R Z7532 u94 94),Z1183⟩,⟨Z1784,(R Z5306 u127 127),Z1784,Z1784⟩,⟨(R u49 Z2524 49),Z5694,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z612 u80 80),Z3881,(R (R Z7053 u16 16) u80 80),(R Z612 u80 80)⟩,⟨Z1279,Z4884,(R Z7777 u94 94),Z1279⟩,⟨(R u118 Z1979 118),Z5404,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u113 Z2720 113),(R Z5783 u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨Z141,Z3105,(R (R Z6236 u16 16) u80 80),Z141⟩,⟨Z992,(R Z4434 u90 90),(R (R Z7315 u16 16) u80 80),Z992⟩,⟨Z1445,Z5013,Z1445,Z1445⟩,⟨Z2155,Z5527,Z2155,Z2155⟩⟩,⟨⟨Z309,Z3493,(R Z6722 u94 94),Z309⟩,⟨Z1098,Z4652,Z7424,Z1098⟩,⟨Z1610,(R Z5240 u90 90),Z1610,Z1610⟩,⟨(R u45 Z2312 45),(R Z5619 u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3712,Z6895,(R u65 Z446 65)⟩,⟨Z1199,(R Z4812 u127 127),(R Z7588 u94 94),Z1199⟩,⟨Z1843,Z5330,Z1843,Z1843⟩,⟨Z2575,Z5720,Z2575,Z2575⟩⟩,⟨⟨(R u109 Z660 109),Z4036,(R Z7086 u94 94),(R u109 Z660 109)⟩,⟨Z1314,(R Z4924 u90 90),Z1314,Z1314⟩,⟨Z2028,(R Z5430 u127 127),Z2028,Z2028⟩,⟨Z2796,Z5807,Z2796,Z2796⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z2848 64),(R (R Z5836 u124 124) u127 127),(R u65 Z26 65)⟩,⟨(R Z775 u80 80),Z4224,(R (R Z7177 u16 16) u80 80),(R Z775 u80 80)⟩,⟨Z1381,(R Z4951 u127 127),Z1381,Z1381⟩,⟨Z2057,Z5466,Z2057,Z2057⟩⟩,⟨⟨Z182,(R u64 Z3281 64),Z6326,Z182⟩,⟨Z1017,Z4494,(R (R (R Z7344 u16 16) u80 80) u94 94),Z1017⟩,⟨Z1492,Z5042,Z1492,Z1492⟩,⟨(R u43 Z2225 43),(R Z5556 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z348,Z3547,(R (R Z6776 u16 16) u80 80),Z348⟩,⟨Z1148,(R (R Z4726 u124 124) u127 127),(R Z7456 u94 94),Z1148⟩,⟨Z1656,(R Z5265 u124 124),Z1656,Z1656⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5646 u90 90) u127 127),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u43 Z531 43),Z3765,Z6949,(R u43 Z531 43)⟩,⟨Z1226,Z4843,(R Z7643 u94 94),Z1226⟩,⟨Z1883,(R Z5360 u124 124),Z1883,Z1883⟩,⟨Z2646,(R Z5747 u124 124),Z2646,Z2646⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u49 Z2902 49),(R Z5863 u124 124),(R u1 Z44 1)⟩,⟨(R Z931 u90 90),Z4296,(R Z7239 u94 94),(R Z931 u90 90)⟩,⟨Z1404,(R Z4978 u127 127),Z1404,Z1404⟩,⟨Z2080,(R Z5487 u127 127),Z2080,Z2080⟩⟩,⟨⟨(R u65 Z225 65),Z3363,(R Z6458 u94 94),(R u65 Z225 65)⟩,⟨Z1033,Z4540,(R (R (R Z7365 u16 16) u80 80) u94 94),Z1033⟩,⟨Z1572,Z5203,Z1572,Z1572⟩,⟨Z2242,(R Z5581 u124 124),Z2242,Z2242⟩⟩,⟨⟨(R Z374 u16 16),Z3632,Z6815,(R Z374 u16 16)⟩,⟨Z1169,(R Z4771 u90 90),(R Z7503 u94 94),Z1169⟩,⟨Z1754,Z5288,Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z5676,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3854,(R Z6992 u94 94),(R Z587 u16 16)⟩,⟨Z1244,Z4868,(R Z7734 u94 94),Z1244⟩,⟨Z1939,(R Z5387 u124 124),Z1939,Z1939⟩,⟨Z2677,Z5768,Z2677,Z2677⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u43 Z3009 43),(R Z6068 u94 94),(R u1 Z101 1)⟩,⟨Z979,Z4396,(R (R Z7299 u16 16) u80 80),Z979⟩,⟨Z1423,Z4997,Z1423,Z1423⟩,⟨Z2096,(R Z5509 u90 90),Z2096,Z2096⟩⟩,⟨⟨Z286,Z3436,(R Z6574 u94 94),Z286⟩,⟨Z1076,Z4592,Z7406,Z1076⟩,⟨Z1588,Z5223,Z1588,Z1588⟩,⟨(R u107 Z2277 107),(R Z5604 u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z400 u80 80),Z3674,Z6856,(R Z400 u80 80)⟩,⟨Z1187,Z4795,(R Z7537 u94 94),Z1187⟩,⟨Z1807,Z5313,Z1807,Z1807⟩,⟨(R u49 Z2531 49),(R Z5699 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z616 u80 80),Z3885,(R (R (R Z7059 u16 16) u80 80) u94 94),(R Z616 u80 80)⟩,⟨Z1299,Z4889,(R Z7784 u94 94),Z1299⟩,⟨(R Z1991 u110 110),(R Z5409 u124 124),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u126 (R u118 Z2768 118) 126),Z5790,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩⟩,⟨⟨⟨Z158,(R u126 (R u109 Z3139 109) 126),(R (R Z6248 u16 16) u80 80),Z158⟩,⟨Z996,(R Z4442 u90 90),(R (R Z7321 u16 16) u80 80),Z996⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5018 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2177,Z5532,Z2177,Z2177⟩⟩,⟨⟨Z328,Z3500,(R (R Z6732 u16 16) u80 80),Z328⟩,⟨Z1106,(R Z4663 u124 124),Z7428,Z1106⟩,⟨(R Z1620 u127 127),(R (R Z5244 u90 90) u124 124),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u109 Z2322 109),(R (R Z5624 u90 90) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z469,Z3718,(R (R Z6920 u16 16) u80 80),Z469⟩,⟨Z1204,Z4818,(R Z7599 u94 94),Z1204⟩,⟨Z1853,Z5335,Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z5726,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4080,(R Z7098 u94 94),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1318,Z4928,Z1318,Z1318⟩,⟨Z2035,(R Z5437 u90 90),Z2035,Z2035⟩,⟨Z2810,(R Z5813 u127 127),Z2810,Z2810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u64 Z2860 64),Z5843,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4240,(R (R Z7186 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1385,Z4957,Z1385,Z1385⟩,⟨Z2061,(R Z5470 u124 124),Z2061,Z2061⟩⟩,⟨⟨Z186,(R u64 (R Z3290 u62 62) 64),Z6364,Z186⟩,⟨Z1021,(R Z4504 u124 124),(R (R Z7348 u16 16) u80 80),Z1021⟩,⟨Z1510,Z5047,Z1510,Z1510⟩,⟨(R u107 Z2229 107),Z5562,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z352,Z3572,Z6782,Z352⟩,⟨Z1154,(R Z4738 u90 90),Z7468,Z1154⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),Z5270,(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2482 u110 110) u128 128),Z5653,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨(R u107 Z548 107),Z3774,Z6961,(R u107 Z548 107)⟩,⟨Z1231,Z4850,(R Z7654 u94 94),Z1231⟩,⟨Z1887,(R Z5370 u124 124),Z1887,Z1887⟩,⟨Z2651,Z5754,Z2651,Z2651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2937 113),Z5972,(R u65 Z64 65)⟩,⟨Z936,Z4349,Z7255,Z936⟩,⟨Z1410,(R Z4982 u90 90),Z1410,Z1410⟩,⟨Z2084,(R Z5491 u124 124),Z2084,Z2084⟩⟩,⟨⟨(R u65 Z232 65),Z3393,Z6466,(R u65 Z232 65)⟩,⟨Z1037,Z4556,(R (R Z7372 u16 16) u80 80),Z1037⟩,⟨Z1576,Z5208,Z1576,Z1576⟩,⟨(R u43 Z2246 43),(R Z5588 u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z378 u16 16),Z3639,Z6829,(R Z378 u16 16)⟩,⟨Z1175,Z4778,(R Z7513 u94 94),Z1175⟩,⟨Z1771,(R Z5295 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2515 113),Z5682,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3861,(R Z7003 u94 94),(R Z591 u16 16)⟩,⟨Z1248,Z4872,(R Z7739 u94 94),Z1248⟩,⟨Z1965,Z5393,Z1965,Z1965⟩,⟨Z2681,(R Z5773 u127 127),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3047 u124 124) u127 127),(R Z6134 u94 94),(R u65 Z117 65)⟩,⟨Z983,(R Z4410 u124 124),(R (R Z7304 u16 16) u80 80),Z983⟩,⟨Z1427,Z5003,Z1427,Z1427⟩,⟨Z2100,(R Z5513 u90 90),Z2100,Z2100⟩⟩,⟨⟨(R u78 Z290 78),Z3462,(R Z6584 u94 94),(R u78 Z290 78)⟩,⟨Z1089,(R Z4612 u124 124),(R Z7414 u94 94),Z1089⟩,⟨Z1592,Z5231,Z1592,Z1592⟩,⟨(R u45 Z2301 45),(R Z5609 u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z404 u80 80),Z3682,Z6863,(R Z404 u80 80)⟩,⟨Z1191,Z4803,(R Z7569 u94 94),Z1191⟩,⟨(R u107 Z1827 107),Z5320,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R (R Z5706 u124 124) u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u45 Z633 45),Z3984,(R (R Z7063 u16 16) u80 80),(R u45 Z633 45)⟩,⟨(R Z1305 u90 90),Z4894,(R Z7794 u94 94),(R Z1305 u90 90)⟩,⟨Z2015,(R (R Z5416 u124 124) u127 127),Z2015,Z2015⟩,⟨(R u126 (R u118 Z2774 118) 126),(R Z5795 u127 127),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩⟩,⟨⟨⟨Z162,(R u126 (R u118 Z3189 118) 126),(R (R (R Z6258 u16 16) u80 80) u94 94),Z162⟩,⟨Z1001,(R Z4451 u90 90),(R (R Z7326 u16 16) u80 80),Z1001⟩,⟨Z1467,Z5024,Z1467,Z1467⟩,⟨Z2201,Z5537,Z2201,Z2201⟩⟩,⟨⟨Z332,Z3510,(R Z6755 u94 94),Z332⟩,⟨(R Z1119 u54 54),Z4680,(R Z7435 u94 94),(R Z1119 u54 54)⟩,⟨(R Z1624 u127 127),Z5249,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u109 Z2326 109),(R (R Z5629 u90 90) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z484 u14 14),Z3724,(R (R Z6925 u16 16) u80 80),(R Z484 u14 14)⟩,⟨Z1212,(R Z4823 u124 124),Z7605,Z1212⟩,⟨Z1862,(R Z5342 u90 90),Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z5731 u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),Z4092,Z7112,(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨Z1322,Z4933,Z1322,Z1322⟩,⟨Z2044,(R (R Z5442 u90 90) u127 127),Z2044,Z2044⟩,⟨Z2823,Z5819,Z2823,Z2823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35905 ok35905)
