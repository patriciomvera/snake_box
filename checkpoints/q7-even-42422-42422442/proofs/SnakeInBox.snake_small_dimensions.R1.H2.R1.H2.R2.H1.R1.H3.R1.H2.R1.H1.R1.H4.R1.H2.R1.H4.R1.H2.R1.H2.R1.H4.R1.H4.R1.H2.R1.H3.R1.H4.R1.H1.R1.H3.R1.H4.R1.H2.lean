import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s13306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8707908128071660404772) (lf 57349) (lf 57349)) (lf 69823216705591) (lf 15906717924) (lf 139650460008506)) (node (node (lf 10671480967) (lf 8781695117560772362300) (lf 10671480967) (lf 10671480967)) (lf 8560262138234951729288) (lf 70926889558077) (lf 123153624596524)) (node (lf 6509813785) (lf 1728663) (lf 3359067) (lf 1071979319612260414)) (node (lf 133603213631667) (lf 1876163) (lf 1008913531397734458) (lf 9445579720543152078862))) (node (node (node (lf 1597587) (lf 9445534699940041080874) (lf 1597587) (lf 1597587)) (lf 140200551866527) (lf 62129856913489) (lf 1015920)) (node (lf 3691192343) (lf 1062970472298815690) (lf 70927023841377) (lf 102262903799866)) (node (lf 125355399856260) (lf 15101272217) (lf 3482023) (lf 738671705165299724)) (node (lf 33538930286613) (lf 7047258149) (lf 139648178307096) (lf 6936804515414115024916))) (node (node (node (lf 2617319431) (lf 9445831937515448074282) (lf 2617319431) (lf 2617319431)) (lf 1613893) (lf 134706416615636) (lf 9371954879332323426328)) (node (lf 84122774184073) (lf 53331750395977) (lf 3326221) (lf 1004400584444756004)) (node (lf 57727112224777) (lf 2056395) (lf 3539327) (lf 801734195516096524)) (node (lf 9076653869361651925158) (lf 7449944167) (lf 15033172008) (lf 7231889378995314442276))) (node (node (node (lf 109961364447366) (lf 9002857885863061717048) (lf 109961364447366) (lf 109961364447366)) (lf 13893165191) (lf 17248887001) (lf 123152819290152)) (node (lf 12550627475) (lf 134704470204565) (lf 3522871) (lf 1062965521945559082)) (node (lf 59927477723149) (lf 778271) (lf 1144021518340046878) (lf 855787287454646284)) (node (lf 105016045559987) (lf 7449976939) (lf 13825065012) (lf 8707691955289546227748)))) (node (node (node (node (lf 1106053) (lf 9445831934216913190948) (lf 1106053) (lf 1106053)) (lf 1564859) (lf 15906668748) (lf 113263388508236)) (node (node (lf 1204243) (lf 9445804925813288452156) (lf 1204243) (lf 1204243)) (lf 13758980235) (lf 2089087) (lf 1008908577555300404)) (node (lf 417827) (lf 2023623) (lf 3473761) (lf 6936723444023752441864)) (node (lf 1089973376418857106) (lf 1892547) (lf 1144037463741677664) (lf 6789140490831622602772))) (node (node (node (lf 2483134469) (lf 9445561721537805353002) (lf 2483134469) (lf 2483134469)) (lf 1564861) (lf 70926084186193) (lf 837753097467297816)) (node (lf 10268893319) (lf 100949364644900102929465414) (lf 17249067233) (lf 1144026463994871884)) (node (lf 10847144904496058220550) (lf 761883) (lf 3219847) (lf 765702099425329164)) (node (lf 64325255864341) (lf 7852564517) (lf 100066161770526) (lf 9002857866071852417044))) (node (node (node (lf 11208302727) (lf 7010609522600271380530) (lf 11208302727) (lf 11208302727)) (lf 117111747322053) (lf 2089207) (lf 1008893184392396830)) (node (lf 972878684850667668) (lf 114912791199944) (lf 3195173) (lf 1099000915631702052)) (node (lf 15772115115) (lf 6510321749) (lf 1335340) (lf 936842186350477324)) (node (lf 1515577) (lf 16577798375) (lf 12482723884) (lf 8781415881189735350308))) (node (node (node (lf 2885804043) (lf 9002866893062316474424) (lf 2885804043) (lf 2885804043)) (lf 57729796874249) (lf 1108019664322756792) (lf 139646433361960)) (node (lf 12617728148) (lf 9003002017000365523092) (lf 3359035) (lf 1153037514493132842)) (node (lf 1958059) (lf 1826975) (lf 10939662380) (lf 1071960072789655564)) (node (lf 9224227824150620029098) (lf 16846266603) (lf 1015860) (lf 7010609514903689986084)))) (node (node (node (node (lf 1597573) (lf 7674692302657953431590) (lf 1597573) (lf 1597573)) (lf 12819292319) (lf 17114718443) (lf 13825343566)) (node (node (lf 1220629) (lf 9445831973799331790956) (lf 1220629) (lf 1220629)) (lf 59928551661581) (lf 115457138711704186097745982) (lf 123153624596532)) (node (lf 1466531) (lf 6510288981) (lf 3342697) (lf 8707691939896383438856)) (node (lf 31339638579221) (lf 1990851) (lf 10200973336) (lf 9002749779680795328532))) (node (node (node (lf 4630814725) (lf 8707709972986590625834) (lf 4630814725) (lf 4630814725)) (lf 1548473) (lf 16846332147) (lf 954846689523826712)) (node (lf 10671546503) (lf 8191291231262545068174) (lf 3211529) (lf 140751649374220)) (node (lf 31338833174565) (lf 1810643) (lf 3441021) (lf 855774093314916364)) (node (lf 64324987297813) (lf 15638241477) (lf 116558836432926) (lf 6272640672762163413028))) (node (node (node (lf 1122313) (lf 8781505960878864318514) (lf 1122313) (lf 1122313)) (lf 8412670172896167502018) (lf 17114783927) (lf 837756400431480862)) (node (lf 3959676955) (lf 696403) (lf 3326245) (lf 950357389318963242)) (node (lf 24741897609229) (lf 15101305037) (lf 13826023502) (lf 828760191729549324)) (node (lf 11511025036863824265240) (lf 1908841) (lf 14227767340) (lf 6936777502612443775012))) (node (node (node (lf 1207006482449645572) (lf 8707718990081450033212) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 128107132035269) (lf 8389615675) (lf 8321925164)) (node (lf 120958896783508) (lf 974871) (lf 3547567) (lf 1004407182454145074)) (node (lf 1564815) (lf 1013431976714764496) (lf 100066497314868) (lf 1153035862406725644)) (node (lf 1548349) (lf 16846250155) (lf 123157516910646) (lf 8781496945983028166692)))) (node (node (node (node (lf 1204363) (lf 9445579733737291612198) (lf 1204363) (lf 1204363)) (lf 17114325151) (lf 62129856946281) (lf 139652204838996)) (node (lf 10268876933) (lf 130306960629957) (lf 9445881518900173848766) (lf 139646433460276)) (node (lf 88255274414891845003001860) (lf 14564368585) (lf 3285391) (lf 9445579717244617195528)) (node (lf 29140480991253) (lf 1876069) (lf 116558433779736) (lf 6789203541226405904404))) (node (node (node (lf 11074183301) (lf 9445588743135569625130) (lf 11074183301) (lf 11074183301)) (lf 565315) (lf 2007157) (lf 918817894384107544)) (node (lf 1677893641) (lf 53331750412365) (lf 3178765) (lf 1071979316391034894)) (node (lf 57728185999399) (lf 1827019) (lf 3383707) (lf 1098968476816801804)) (node (lf 34638441930791) (lf 15906676901) (lf 360488) (lf 6567806592340562624548))) (node (node (node (lf 110511187370119) (lf 7010609525898806263864) (lf 110511187370119) (lf 110511187370119)) (lf 8412670172895966150788) (lf 17248985321) (lf 1144001175227432990)) (node (lf 1532059) (lf 1728659) (lf 3162411) (lf 950363986388828202)) (node (lf 59926403964941) (lf 1810637) (lf 1597552) (lf 846777889042399244)) (node (lf 1515673) (lf 13282128667113555558440) (lf 17046683692) (lf 9002812838871671652388))) (node (node (node (lf 1207006484530044932) (lf 8707800054874742849596) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 128107668971721) (lf 17114816699) (lf 102262098051116)) (node (lf 999903581552459926) (lf 2023641) (lf 3359055) (lf 1099000916973879352)) (node (lf 1071961176328683662) (lf 942183) (lf 13087244340) (lf 1153055653616320524)) (node (lf 68723570810925) (lf 68727060930605) (lf 116560715481146) (lf 8781505953182282924068))))) (node (node (node (node (node (lf 155653) (lf 9445777891021384646692) (lf 155653) (lf 155653)) (lf 69823216705567) (lf 130307833233612) (lf 112163608428616)) (node (node (lf 13892706439) (lf 9445777904215524180028) (lf 13892706439) (lf 13892706439)) (lf 8560262142083443769480) (lf 114852675792889672658419804) (lf 1144037459110920236)) (node (lf 303139) (lf 1827015) (lf 3318163) (lf 738665108095467528)) (node (lf 837769598262853778) (lf 1876131) (lf 1008919579315667022) (lf 9445795893325266255886))) (node (node (node (lf 7158066364012550996100) (lf 6936804527508742930474) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12819292319) (lf 70926084202577) (lf 17046683760)) (node (lf 3691241495) (lf 1062970472097464516) (lf 70927023743073) (lf 918844282663174216)) (node (lf 1368103) (lf 1777865) (lf 3252619) (lf 1098959680723648524)) (node (lf 64325524332597) (lf 7315693637) (lf 10603528222) (lf 9002839851673342902292))) (node (node (node (lf 2617368583) (lf 6936804531906789441586) (lf 2617368583) (lf 2617368583)) (lf 97926090784102505085681668) (lf 2023543) (lf 83571206127640)) (node (lf 101715094446217) (lf 62128917192781) (lf 3326223) (lf 950360687451242532)) (node (lf 57728185999369) (lf 1663131) (lf 10939990040) (lf 828755793682972684)) (node (lf 9076653869361651925142) (lf 7047274535) (lf 917544) (lf 7674611236765148987428))) (node (node (node (lf 109961364447364) (lf 9445579743632896262200) (lf 109961364447364) (lf 109961364447364)) (lf 1646665) (lf 1153056760913527000) (lf 123153624596520)) (node (lf 12550627467) (lf 9003002018649834406084) (lf 3178809) (lf 1062972119015325738)) (node (lf 1400999) (lf 1843423) (lf 123158389325864) (lf 936852081955274764)) (node (lf 103916399648939) (lf 7315742763) (lf 14227767348) (lf 8781478931584518651940)))) (node (node (node (node (lf 1138821) (lf 6936777503711955402790) (lf 1138821) (lf 1138821)) (lf 12819325087) (lf 1957999) (lf 123158993305676)) (node (node (lf 3422724115) (lf 9445831947411052724284) (lf 3422724115) (lf 3422724115)) (lf 1679437) (lf 70927023726655) (lf 102262903357492)) (node (lf 1351843) (lf 1630359) (lf 3490145) (lf 8707610875103090622472)) (node (lf 8929061901273685835922) (lf 1990891) (lf 86871619387416) (lf 6936714443421567451156))) (node (node (node (lf 4630618117) (lf 7010609518202224869418) (lf 4630618117) (lf 4630618117)) (lf 17248542909) (lf 13577380161132323242064) (lf 918817891967926296)) (node (lf 12282175639) (lf 100949364644900102929432590) (lf 2105569) (lf 123153624727648)) (node (lf 88859811120682653817520134) (lf 1007691) (lf 3375485) (lf 801730896981164044)) (node (lf 33538661720085) (lf 6778560549) (lf 102265185058846) (lf 9445579723841686962196))) (node (node (node (lf 13355786375) (lf 8560136024794692288562) (lf 13355786375) (lf 13355786375)) (lf 125907840344261) (lf 2023607) (lf 86868935147550)) (node (lf 972878684850667656) (lf 123159329751244) (lf 3227941) (lf 1153037514090479652)) (node (lf 15771984011) (lf 6510321741) (lf 1597492) (lf 1044928579017981964)) (node (lf 31339772813353) (lf 15638257863) (lf 13422362668) (lf 9002776810074652622884))) (node (node (node (lf 11476885643) (lf 9445588750832151019576) (lf 11476885643) (lf 11476885643)) (lf 128106595147973) (lf 1153056760108089528) (lf 139646433460264)) (node (lf 14765211796) (lf 974937) (lf 3391803) (lf 1153044111562899498)) (node (lf 1564839) (lf 1843297) (lf 13087146028) (lf 1153024867290284044)) (node (lf 9224227824150620029082) (lf 15906726091) (lf 102266795671606) (lf 7674692301558441803812)))) (node (node (node (node (lf 1138823) (lf 8560136018197622521894) (lf 1138823) (lf 1138823)) (lf 17114325175) (lf 17114718439) (lf 123159530176596)) (node (lf 46730922074131) (lf 130306155323595) (lf 9445881521099734106334) (lf 1144037459110920244)) (node (lf 1351717) (lf 5973385241) (lf 3178861) (lf 8560136001704948105224)) (node (lf 64325255864371) (lf 1990819) (lf 100065759117336) (lf 9445471637450629873684))) (node (node (node (lf 10000343173) (lf 8781496949281563050026) (lf 10000343173) (lf 10000343173)) (lf 2105533) (lf 16443662515) (lf 1008889885857579032)) (node (lf 12282224791) (lf 8781650092566125297806) (lf 3227913) (lf 140752454680588)) (node (lf 22542605918217) (lf 1810635) (lf 3506557) (lf 936838887815544844)) (node (lf 1499191) (lf 15638241445) (lf 123155906297886) (lf 6936723459416915230756))) (node (node (node (lf 9740061028098481635332) (lf 9003074055346641010738) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 7822338331541218279556) (lf 16577781943) (lf 918821192918990878)) (node (lf 1302683) (lf 1745107) (lf 3162407) (lf 950360687853895722)) (node (lf 59926403964965) (lf 1843421) (lf 14228414548) (lf 1062947375842476044)) (node (lf 12416639129) (lf 62129453998121) (lf 15033172012) (lf 7010564478907416199204))) (node (node (node (lf 9887797121270128132100) (lf 9002866895261339729980) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 114912455598217) (lf 8523833403) (lf 837769590141796396)) (node (lf 14765490324) (lf 1777875) (lf 3227973) (lf 1098994319501459506)) (node (lf 1958079) (lf 1153045214564942040) (lf 123156241842228) (lf 1062977062656868364)) (node (lf 33539064504365) (lf 15772246187) (lf 12214730806) (lf 9002857874867945439268)))) (node (node (node (node (lf 1335435) (lf 6789203553321033809962) (lf 1335435) (lf 1335435)) (lf 12819325111) (lf 70926084202605) (lf 15033303136)) (node (lf 14295441557) (lf 8707854109071898132676) (lf 9408965512754617893054) (lf 918836586081779770)) (node (lf 88255274414894044026257412) (lf 1777877) (lf 3342703) (lf 738668406630367244)) (node (lf 64324987412517) (lf 7315726437) (lf 123155503644696) (lf 6936777493816350752788))) (node (node (node (lf 13221666949) (lf 8707800044979138199594) (lf 13221666949) (lf 13221666949)) (lf 1614019) (lf 68727329169461) (lf 918817895189413912)) (node (lf 3825410069) (lf 62127843434573) (lf 3195149) (lf 950352989795991572)) (node (lf 57727112241161) (lf 1728715) (lf 3408255) (lf 1153011673150554124)) (node (lf 93696104730989123407855638) (lf 16443547845) (lf 13422362664) (lf 6789167521225479897124))) (node (node (node (lf 110511187370117) (lf 7674692312553558081592) (lf 110511187370117) (lf 110511187370117)) (lf 5302198343) (lf 17248985273) (lf 100059182432296)) (node (lf 10671579283) (lf 64327135043605) (lf 3309867) (lf 950367284923760682)) (node (lf 33538124849165) (lf 794719) (lf 1597564) (lf 1062950674377408524)) (node (lf 1531963) (lf 15638257865) (lf 12214255668) (lf 9445534696641506197540))) (node (node (node (lf 1171471) (lf 8781587031169715273788) (lf 1171471) (lf 1171471)) (lf 128107132035209) (lf 16846315707) (lf 102262903357484)) (node (lf 999903581552459918) (lf 1777815) (lf 3391829) (lf 1062972120223285308)) (node (lf 1466419) (lf 1892581) (lf 1008906383028650038) (lf 6567779558648170446862)) (node (lf 1548475) (lf 62129722466349) (lf 123157785346106) (lf 9002866882067200196644))))) (node (node (node (node (node (lf 155655) (lf 9003074047650059616292) (lf 155655) (lf 155655)) (lf 69823216672799) (lf 15906717900) (lf 116561655005256)) (node (node (lf 13892837519) (lf 8781713131959281877052) (lf 13892837519) (lf 13892837519)) (lf 1663051) (lf 114852675792889672658288700) (lf 139646433361964)) (node (lf 319523) (lf 2023647) (lf 3375457) (lf 6936714436824497684488)) (node (lf 1089973376620322978) (lf 1925351) (lf 1008922877850550356) (lf 6272631656766815633428))) (node (node (node (lf 872488965) (lf 8707691958588081111082) (lf 872488965) (lf 872488965)) (lf 17114325175) (lf 70926084186217) (lf 17046683772)) (node (lf 10268893331) (lf 1062970472298815684) (lf 70926889525345) (lf 1008918474234003532)) (node (lf 10846928731713944436742) (lf 14564270233) (lf 3449251) (lf 1153002877057400844)) (node (lf 31339638464533) (lf 7315693605) (lf 10603560990) (lf 9445561709443177447444))) (node (node (node (lf 9597689991) (lf 9002839868166017318962) (lf 9597689991) (lf 9597689991)) (lf 97926681079912863791333380) (lf 8523800631) (lf 1143997876692451352)) (node (lf 828746454143238280) (lf 62128917192777) (lf 3359007) (lf 1004403882979688484)) (node (lf 10994736873683535806474) (lf 2056347) (lf 13087473688) (lf 846770192460890124)) (node (lf 9076626847213796245654) (lf 7449927719) (lf 426028) (lf 8560054952304818077732))) (node (node (node (lf 1006739467) (lf 8707718987882426777656) (lf 1006739467) (lf 1006739467)) (lf 44535120437257) (lf 1153056760913526968) (lf 1144037459110920232)) (node (lf 12684845205) (lf 8117540287063797563540) (lf 3211577) (lf 1071972721200316458)) (node (lf 1564843) (lf 1827023) (lf 123156241842220) (lf 1044938474622779404)) (node (lf 103916399648923) (lf 7449960491) (lf 15033172020) (lf 9002839860469435924516)))) (node (node (node (node (lf 1204357) (lf 6936804525309719674918) (lf 1204357) (lf 1204357)) (lf 17114325179) (lf 69826572574799) (lf 13691125836)) (node (node (lf 12013707411) (lf 9445795919713545322558) (lf 12013707411) (lf 12013707411)) (lf 44535388872717) (lf 115457138711704186634747998) (lf 112158508154932)) (node (lf 1368227) (lf 2023575) (lf 3514795) (lf 9445498652451324379144)) (node (lf 33538930286643) (lf 1925315) (lf 10200875032) (lf 7010501419716539875348))) (node (node (node (lf 2483200005) (lf 7674692304856976687146) (lf 2483200005) (lf 2483200005)) (lf 1564857) (lf 13577380161132188991568) (lf 83570400264216)) (node (lf 10671546515) (lf 131405666967695) (lf 3162371) (lf 950352988990685192)) (node (lf 127005875298439) (lf 104576584825608356753915930) (lf 3391869) (lf 828752495148040204)) (node (lf 64325524299813) (lf 15906709733) (lf 109961766567966) (lf 9445795896623801139220))) (node (node (node (lf 11208417415) (lf 9002857882564526833714) (lf 11208417415) (lf 11208417415)) (lf 125908377247941) (lf 17114783987) (lf 86869740453918)) (node (lf 972878684850651272) (lf 123159329751240) (lf 3260709) (lf 1153044111160246308)) (node (lf 1053944578863022218) (lf 8389402717) (lf 13087719478) (lf 1062942977795899404)) (node (lf 31339772813337) (lf 15638257831) (lf 13690830892) (lf 9445498667844487168036))) (node (node (node (lf 13624500363) (lf 9445795916415010439224) (lf 13624500363) (lf 13624500363)) (lf 128107132035271) (lf 1153055660596461752) (lf 112155286732844)) (node (lf 120958896783508) (lf 974931) (lf 3522875) (lf 950360688390766642)) (node (lf 1368207) (lf 8657838161) (lf 10939760684) (lf 1062953972912341004)) (node (lf 9224227824150619963546) (lf 15906726059) (lf 113261912113206) (lf 8560136017098110894116)))) (node (node (node (node (lf 1204359) (lf 8707709970787567370278) (lf 1204359) (lf 1204359)) (lf 1564831) (lf 17114718415) (lf 14227996756)) (node (lf 46732801155093) (lf 130305886871749) (lf 9445881521099733975230) (lf 8322416692)) (node (lf 29140078370853) (lf 6510288969) (lf 3244397) (lf 8707709954294892953608)) (node (lf 33538661834789) (lf 1597603) (lf 102264782405656) (lf 9002776801278559600660))) (node (node (node (lf 11074084997) (lf 9445579735936314867754) (lf 11074084997) (lf 11074084997)) (lf 2105529) (lf 16577880243) (lf 83571205636120)) (node (lf 12282159239) (lf 8781650092016033906830) (lf 3293449) (lf 1004392886386851854)) (node (lf 57727112241189) (lf 2056413) (lf 3539325) (lf 1044925280483049484)) (node (lf 34638441930803) (lf 16443613413) (lf 10604118046) (lf 8707610890496253411364))) (node (node (node (lf 9740205143286557491204) (lf 9445795913116475555890) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 8412634141899923931268) (lf 16577896681) (lf 86869741010974)) (node (lf 1269907) (lf 1728707) (lf 3211559) (lf 950362886877184042)) (node (lf 33538124898317) (lf 14832804045) (lf 14228676692) (lf 1098976173398310924)) (node (lf 1515703) (lf 13282160193960349040680) (lf 917548) (lf 8707664933691781955620))) (node (node (node (lf 1207006484530044938) (lf 9445588753031174275132) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 128107668906181) (lf 17114816755) (lf 1008906378532012076)) (node (lf 4228112399) (lf 1827033) (lf 3293509) (lf 1099000916571226162)) (node (lf 1958031) (lf 1153045214564909264) (lf 123158389325876) (lf 1153049056546455564)) (node (lf 68723570860085) (lf 1941613) (lf 12214829110) (lf 9445579732637779984420)))) (node (node (node (node (lf 1597579) (lf 8707664936990316838954) (lf 1597579) (lf 1597579)) (lf 12819325087) (lf 62129856946257) (lf 15033401440)) (node (lf 14295408773) (lf 990906280989769924) (lf 2105473) (lf 918836586887086138)) (node (lf 11074289796) (lf 14564368537) (lf 3375473) (lf 765690004797243404)) (node (lf 64324987412501) (lf 7852597349) (lf 10201464856) (lf 9002812830075578630164))) (node (node (node (lf 13221798021) (lf 9445777894319919530026) (lf 13221798021) (lf 13221798021)) (lf 1630403) (lf 16443662549) (lf 1008889886931681304)) (node (lf 31337759285257) (lf 53331750412361) (lf 3244301) (lf 950352990869733412)) (node (lf 31338833158153) (lf 2056403) (lf 3441023) (lf 828753594659684364)) (node (lf 101717107859607) (lf 16443547813) (lf 13690830888) (lf 6936741473815424745508))) (node (node (node (lf 83572078723204) (lf 8560136028093227171896) (lf 83572078723204) (lf 83572078723204)) (lf 13893181639) (lf 16443580633) (lf 102258474123304)) (node (lf 10671579275) (lf 102762974726248130400632900) (lf 3162419) (lf 950373881993625642)) (node (lf 59927477723173) (lf 778319) (lf 17047249022) (lf 1098979471933243404)) (node (lf 34638576115755) (lf 15638241481) (lf 12482723892) (lf 6936804524210208047140))) (node (node (node (lf 1216014781350232070) (lf 9445669817824467091516) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 8560262142083443769540) (lf 16846250171) (lf 1008918473160097836)) (node (lf 999903581552427150) (lf 1728711) (lf 3424597) (lf 1153037515701092412)) (node (lf 32439284441139) (lf 1925349) (lf 1008913531129298998) (lf 6936714440123032567822)) (node (lf 1564735) (lf 68726792233005) (lf 12483166266) (lf 8707800041680603316260))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9445795905419894161444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12819325111) (lf 130307833233612) (lf 13422690376)) (node (node (lf 927828394254614662) (lf 9445795918614033694780) (lf 927828394254614662) (lf 927828394254614662)) (lf 13893214411) (lf 114852675792889672121417788) (lf 139646433460268)) (node (lf 352291) (lf 1826967) (lf 3408225) (lf 8707601867903835865096)) (node (lf 1089971177395601554) (lf 1990887) (lf 123158389555296) (lf 6567779561946705330196))) (node (node (node (lf 2483101701) (lf 9002839863767970807850) (lf 2483101701) (lf 2483101701)) (lf 12819341497) (lf 62129722695761) (lf 83566373732376)) (node (lf 10671562903) (lf 61028331806735) (lf 2105599) (lf 1008918475039309900)) (node (lf 10847144912192706764834) (lf 1777817) (lf 3187075) (lf 747687700647411724)) (node (lf 64325255864357) (lf 7852564549) (lf 10603626526) (lf 7010609506107596963860))) (node (node (node (lf 10134560903) (lf 9445561725935851864114) (lf 10134560903) (lf 10134560903)) (lf 97926681115943859833552900) (lf 2023667) (lf 1143997876692549656)) (node (lf 972861642219094152) (lf 114912858317001) (lf 3178789) (lf 1098994318561935396)) (node (lf 12550758539) (lf 9224371956932425629850) (lf 13087522846) (lf 855777391849848844)) (node (lf 9076653869361651826838) (lf 16040927463) (lf 12214255660) (lf 8707628904894762926116))) (node (node (node (lf 2885787659) (lf 8781505964177399201848) (lf 2885787659) (lf 2885787659)) (lf 57729259970569) (lf 1153056760913395896) (lf 8322416680)) (node (lf 14832607381) (lf 9003002018649834406036) (lf 3277113) (lf 1098994318964588586)) (node (lf 1400975) (lf 2089183) (lf 123158389325868) (lf 1062952873400696844)) (node (lf 7010609527555859234970) (lf 16040960235) (lf 917556) (lf 9445561718239270469668)))) (node (node (node (node (lf 1335429) (lf 8707691956389057855526) (lf 1335429) (lf 1335429)) (lf 1564855) (lf 13503521126143666995278) (lf 123159127523406)) (node (node (lf 12013756563) (lf 9445795929609149972560) (lf 12013756563) (lf 12013756563)) (lf 59928820162573) (lf 115457138711704186634616894) (lf 123152819290164)) (node (lf 1400995) (lf 9076798002143725928598) (lf 3309929) (lf 6936804508817045258248)) (node (lf 31339638579237) (lf 1925283) (lf 10200907800) (lf 8707601874500905631764))) (node (node (node (lf 4630683653) (lf 8560136020396645777450) (lf 4630683653) (lf 4630683653)) (lf 2105535) (lf 7852679219) (lf 83571205570584)) (node (lf 12282159251) (lf 8781650092566125297862) (lf 3252619) (lf 116009885581324)) (node (lf 1035927981061849222) (lf 1827037) (lf 3416479) (lf 846766893925957644)) (node (lf 64325524299797) (lf 16443580645) (lf 113260301500446) (lf 9445831925420820168724))) (node (node (node (lf 13356032135) (lf 9445579740334361378866) (lf 13356032135) (lf 13356032135)) (lf 117111747289221) (lf 17114783975) (lf 86869740519454)) (node (lf 1269787) (lf 123159329734856) (lf 3309861) (lf 950352991003951142)) (node (lf 33538124898341) (lf 8389369941) (lf 13087752250) (lf 1153014971685486604)) (node (lf 31339638497305) (lf 15503777959) (lf 13825065004) (lf 6789203550022498926628))) (node (node (node (lf 1206988890263601156) (lf 9445831945212029468728) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 128106595147913) (lf 8523849851) (lf 123151745187884)) (node (lf 14765490330) (lf 974919) (lf 3350935) (lf 1004403883919212594)) (node (lf 1958055) (lf 106390194929471084095537232) (lf 13087244332) (lf 1062963868517138444)) (node (lf 9224218816401005428890) (lf 16846282987) (lf 116560447045686) (lf 8707709969688055742500)))) (node (node (node (node (lf 1597575) (lf 8781496947082539794470) (lf 1597575) (lf 1597575)) (lf 2089151) (lf 1144045712696983758) (lf 14228095060)) (node (lf 10268876947) (lf 130306155323589) (lf 9445881521099197104318) (lf 139646433361972)) (node (lf 88255274378863047984037892) (lf 6510288921) (lf 3309933) (lf 8781496930589865377800)) (node (lf 64325524299827) (lf 8929278100447367282850) (lf 113259898847256) (lf 9445498659048394145812))) (node (node (node (lf 13221568645) (lf 8707718980185845383210) (lf 13221568645) (lf 13221568645)) (lf 140750240579768) (lf 16846315699) (lf 7822320290746845429784)) (node (lf 1253401) (lf 1712209) (lf 3326217) (lf 950352989393338382)) (node (lf 31338833174537) (lf 1810587) (lf 3359103) (lf 1062939679260966924)) (node (lf 31339772796967) (lf 15906676933) (lf 10604216350) (lf 8781397866791225835556))) (node (node (node (lf 9740205152082650513412) (lf 9445831941913494585394) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 8412670170696942895236) (lf 16577798329) (lf 1144001175227334686)) (node (lf 1269899) (lf 1990867) (lf 3227943) (lf 1004406082405629994)) (node (lf 59927477723179) (lf 1810645) (lf 15033983072) (lf 1153019369732063244)) (node (lf 12416639129) (lf 108807456308923179341512744) (lf 1015852) (lf 8781451909986754379812))) (node (node (node (lf 9887797121270128132100) (lf 9445615774628938547260) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 128106595131529) (lf 17114816747) (lf 1008908577555300396)) (node (lf 86441664369572064459407374) (lf 1777863) (lf 3342661) (lf 1098994319904112696)) (node (lf 16040419471) (lf 843877) (lf 10939760692) (lf 1153051255569743884)) (node (lf 68723570860077) (lf 68727060930637) (lf 139650191573046) (lf 8707718976887310499876)))) (node (node (node (node (lf 1335443) (lf 9002812842170206535722) (lf 1335443) (lf 1335443)) (lf 17114325179) (lf 70926084202601) (lf 139653010145376)) (node (lf 954846693886673028) (lf 1062963875027697860) (lf 70927023841393) (lf 1008908579434659898)) (node (lf 15302172834) (lf 1843417) (lf 3457393) (lf 846754799297871884)) (node (lf 33538930286629) (lf 7047258181) (lf 10201563160) (lf 9445534687845413175316))) (node (node (node (lf 1006706695) (lf 9445795908718429044778) (lf 1006706695) (lf 1006706695)) (lf 1663171) (lf 16443547861) (lf 1008889887736987672)) (node (lf 3825410057) (lf 62128917192783) (lf 3293453) (lf 950357388916310052)) (node (lf 57728185999397) (lf 1728667) (lf 3506559) (lf 1062940778772611084)) (node (lf 7010591510958326464662) (lf 15369543845) (lf 14227767336) (lf 7010528450110397169700))) (node (node (node (lf 109960357789828) (lf 8707709980683172020280) (lf 109960357789828) (lf 109960357789828)) (lf 13490512007) (lf 16443580601) (lf 139646432870440)) (node (lf 12550660251) (lf 102762974726248130400632852) (lf 3424567) (lf 1044951123436044330)) (node (lf 59926403915789) (lf 1040479) (lf 1008913529116033048) (lf 1153022668266995724)) (node (lf 94905178124558541550665754) (lf 128108541542600) (lf 13422362676) (lf 7010591500505180471332))) (node (node (node (lf 10671480971) (lf 8707908141265799938108) (lf 10671480971) (lf 10671480971)) (lf 7969930299079227113608) (lf 1144052310303654074) (lf 123152819290156)) (node (lf 8191210140077751713934) (lf 2023635) (lf 3490133) (lf 1153044112770859068)) (node (lf 92487031301390908245950482) (lf 1990885) (lf 100066497888310) (lf 6936741461720796839950)) (node (lf 34638576148511) (lf 110016382146554406048989228) (lf 12483264570) (lf 9445669804630327558180))))))
set_option maxRecDepth 524288 in
private def p13306 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcdc19a82190a4e249610c84949247021407d492182fa07fc0fa884881ab0354076491f81b207ec076491d87f2223200ac3f3097900260048014923700e41e5c3bd024109e60058019013d09b613c826d061d0f261e583c9061d24661a482d0922f04042c845378a6e0d6a48ac06306b515061ac80ee89c313842a04913812a1e72488c8c911cd14de29b8504863f0c7c292c1d50a490a661f68298921f06440ef424184820a72486c43b11c5242e10b8415093124261e388d6920f125424c850d08d611dc23a83c7075e0e5a286c4a70a19238e23888e2920b084c46b8494920713dc2684535876e0952276c1df09da14d2480c28905450abe12e82ae91ff02ac06548fd8076095a040c257076e0a8203fc07f0102008a249c449092523ee222836091db0a1c15a42ef861a032a052c0a901490aae46484f908de10341ae82ef055523a61f3840286130c2415a4539886e2252294c8e90905149e18680f88a470d04151451b88f2125228cc46f06b90cae195835c8a23051c0f6450385120a72278c03704a512461da840086c311bc1b0448f81a60dbe1ab80ea85bf133c25f807884fb112c234404b80960c3a126c24d05c503761da83b708c60c2413e40b3816603720d7c1af11d9045e1d5811684eb0fa4200417f827609d2016c103005904960828124821304240bf4129820a04a20a2c1070289091611c8244848708e4121411b8206046a168c2d105bd0b7616882dc86b70d6c1b7436186be123a07bc36101ed12361af849086bb0d7c24642ab86ba0aaa154c35d05510466081811889db13c427644b38a4612ca264c52909910cb629c832c89d314e427444ef89de146a280c4ef0a2113de27784f6896b140c25a44e78a32139a003c527000d0cb6280832c91f30f0c095c1050255086e1ad821a91ef00640c448f581a6239605380f8848f0c9c472402f805e091a034c10700d1227e088889e83d30d9c0f442518476094212bc23b04ad04be086812e86e30d8c1b842e985a60ba2172c2d305c9094e11d825284ab08ec12a437586c60dd20a6c10f02990ace1b282b2855f0d9415742b586ca0ad2249c3670925125e1b38496831304440c4418b8222062a0c3c111030d06160888184912b044444a40fd86d203f207cc36901f112561b3849489330d9c24c406d821e01b2052c023118a029406348f3893a14c2111c04500ba002c04340ff81a602cc111836901fd225e1b4889691e30d640754015802a027a10ec0df043a03ee1b480fa91df0c3406448ed835206c43ee48eb84de0c3a474c4ff0a650a0e18582828a6f14e41af8537091d239e239835f0402111424748e58896075c235437386c60dca286c44908cd13fe28684fe8a430d8c190837289f314e427c43cf85a60f3a28fc5210a3d070617d830d08cd06fe0df830d0381238e0fa84848a5f026c055831d019107ae19a833703d513ae29784ea915711bc463441188221136226844f072d226616988aa88fb0da41108898829311f40a4431581a6232a10dc315058a0dba0a4c21b03d607b40c0814891c30f341ef48df81ae03ba46ec07f004514c61b1831f0a611496225846684230da429240dd86d2084406e804501f903761b482111196037406d80228a4b082c44c44df8a4a137a46dc367043212541a280f891b30d9c10c889691af11dc23a839689370d9c23c822109350b9e169835505cd142e1d6840085c70b4c17140638a1a142a030c0610012018a46ac3c711a70eb41ef48d18822104c1cb48cf864e0322466c1cd0375232e1b48211016603e245dc1d5064e22ea270c4f109c1230e1b1831f1185232629c8536918f0d7c2228205091d05260a48396918b026404b80228a630d4c1b9452d8a5e14b227ec4fd090a149429848c386a612ac1b948c1864e076445e48bf88f211241b384a7041a125245ec0a70191226e44d852c917702ac06448b988de121245bc31b08cd037606e80f8822f00c408b43cf86aa0924172404f821a0f3c02748b580d60d1a459c38b0801033605580cc89af044426b406987ca01a2450c08d030704440c1406980d2051227ac50309e9101e1bf838b080d097e12f80228977019c03b446d875e0f7a027c04f025d119601d88a081c7119417c846c81c3038c0708022895b14a425d4007895a001a14cc3b90801091e11c83a705b6091a14ac299052a0d1a26ec52709b9096611d825891630ef408fc10b023d1026085840889af023444f44d38a4e134a257c4af09ad114e1f483eb068d04b60738346816b0e5c011812d072e008c22980b5038d0486085812089c7137429384e2915f0a9425c4127820a049a26cc10b0766047a152c52709b10a7e1528333053d22b628b84bf8a0612fa455c35705cd22a625e84f38a4613ca44fc43303110476085811c8997042c01e889e87e7148c265402d874a00b408d406d87e601b40a648a787da101a204c183030a00341bf8120880b10141be8408898b14e426248a58222035406c818884eb01041e1812884d709d4135830e88fb11f423d83969147037401148a184760b841dd8258913f0efc09040d781aa035c011489d864a032a27dc52f09f5226e297850685630d9412e8287058e0ac20f4c479092d03360eb83270195031606682fb0189079e0f4834503cd226606f80f8912f034c07c4895811a061a449c103022d) (ReplayFast.packedGroup 6 0x6560ca87f3031e21820cac18d032a1f92493c0c50196026418083070152254a1cbc10b072e048245ec09901d114be0e9852e844f23d449382271179257e19384668f131e240ce87e492bb034c07d480b8862202c22047af8f5e21bc0d2880892b70b4c16b8440927b034c0fd80ee8f47099c12247a18f421e8c0d6878891af076449e40b38156074c44e805b0165020e041820c87b70f741ed88d685cb0d3425282e4849b10fc18d824c81bb0c8c06e491986222462482c45112090c261848498921f07cc487464788661102158c2b10c8d0aa61e982a8890f07e424342d1869a0c44168439780220e5a4abc2e112ad25661da84408d2f0b6416b81868d2b1a5434c84a50d2d1a5625184a10d2919161588645094a191a158c4a30942190a157c2b102ea0aba106c2870419121e1fc848692af12441514955869a121a4a9c0d7068d0a7e151829f050e0b324a8c7cd100e056439d494f869a22e249dc3bb0545214644d848685cb11c41fc8850849f093c17242af850e0b1c157493988a2084c24c492d868603aa288c09b01890bbe17c82ee81c30384288802284b30edc12c41ef81b207ba006c00d06fe062218fc03b063d24a601c811c922b132408c44ff876e0ed41714385870a100216ec0d91229090603184ff06b60b7415b8240922b07ec2a04913869e0b42477c34301dd238e1c7840090a307dc243429d869e2142040c0810539226606c854084a30edc12844af895e12f212fc23d04bd219e25684b090a3025416841ab90c206ac3f244ed89da238a201c37b0805212e048891e84c300e4130480b86fa0dfc23f47f9811a06223ebc3ed02991f26218847e8bef17dc10182050bd51e76022805c815f06fc0e380af03110ba61da83b705d109861dc8120841b098415a41e9841a07a212ec2b3056a09741674607822a1fba160c2c10c0d1d9e21c8509863a1422380c20312591ae635c87008e930fec1fe86a0814b0bec05246e382ca058c0e3460f85f223ba28fc335068a03aa28dc2ff05ae06240e242bb85860aec30744eb8a7613ac0ef450981362262155c49f055503761d680dc8a0706a449d442d86921b8a18fc3bb0a3500d601a811c857b12ac18f411786b2140a081c103022d084605382108553086c16285090a3e10b212dc2bd04b60aa23a2c17d0f310b4621d82d089fb245429942d189fa0b422bec37307220e04220437386ae15f21a8c35106e51bee0ec8449094e24f2286c1d9064e1432375c7990f46063c3c845898aae04042a24587925222722c2c7490e89044e089872f02ba1d322bec31d0ecd157e2be855e8b070c6c172457d894a15f22c0c32705aa08f422580ab061d15f62ad83968aeb0764467456383c206222afc3970aea0e5c24e8011004204842c285810312157c11482310dd6161c2c1857d02fa159c49c85628b0708fc11e81bf089612642c4840d02da160a375c23104520044090816f0ace158c0df81150afa05f43ce45878b020044010801d002e161c37585670ac604543e481dd0fad161e43387f9031e21422afc021031216042af822d0b0e083c2be45878b0205f42b381f31086072c2b1455f8022048424e823b002e08dc0ea81d9025e158c2be817d0df6162422485870abe12540fa831b066a202c3e882e3026a117c4254585917e253a2afc5870abe15d400880210b0a110404f843b1225253e2c486fb893e161a2c1c2b50b051b8e188835a8a530d3c29482d08a370b8412b421f843e146a36bc3c707de0e5a339c1010b1d180610282030ce517de30081ff0bed1ae607a86b883df044408781ee82ff05fc36b81530df505fe0a7815d0dc50416082817e8dd7043c0a6838d00451ace37581510d65253601a81209297133c25a805288070e142014941915e01a208dc941023525261e6812e928f0f34024812e928b0f8c0a243ff87c20ffa4a1c03300bd250600a806e8253010c094493f817e014a094c3c5025116362d185c10202163249ec32708d524ee0d081a50fe522a60158245115201c2498c02711250f061e083a1126220c60148892903b09dc1d8803704ad1f4e1d683b508c51dee1a6835a84ab00dc1d8827704a91d9e04d82e48ea71f4c07a877a8e931d243f581510ec51d260aa814f0e651d16416874902b61f0a397c7670ea61d140a9872e8ea705643a947678ece1fbc0a888308e9b1d340aa815b0f8d1d363a6814f0e6d1f563b5815110691ef62fd8595020216aa3a9c15f0f791d063a087d502a605443a947d58faa05643954741903a1ee40af8740927304543cec1cb0f9d1e663cc879d0fb206a43c3479d834e06943ce4799908a1e640d887ce8d1b0ee408f444f892e126422788d686970d2c161835a807b00e401e82e48cdb1a341fc83f70cd91a3634683fb0ce124de1ab891e91bb0364077443781fa0d0c18582b4886b061421b843509290f3e06d848f112e034c07d809d0162237219bc335066e07b218cc319079d03ce1ab809d01e524d60fb86908a7307b429c81e69147036c07e80fb0162228a226c44d093103a6074833701e5121623884849267235c208c4950822125a498c3d7125f14042684537857e14da496c4730a6d24ae06f80fa92530bec185828081b7036c05680f89207240c122492781a603b2156c2ad0595149e1a08496895312a4293837311b70be417d88da8a4f)) (q (ReplayFast.packedGroup 6 0x5e46185570ab6082c2a380210aa222fc2ae81b30a9a081c2ae8017003a082c04385470aa20e341c481010a8a160420b8559081a1ae20d9c4a1047622ac29f8063020215141b981b3085a02b2105c0210ab608441a685510a8a0c5c45f820b0aba24ac250807b036615641ad82ab0a09096e222825a86bb1034222835c804300842a7425b881a096a0edc3550b0506ce15f85588333201c3bb8151107d028618a85f2804302842ae84a7118600842a281b30a8e08641e58374831706643cc819303361e22050c1db0142153418a85468143062c1cb8201088a0c5c23988c30aa20e341c8839507120e042ac855f0a4202841a685788a43157c29b43979186155a0edc18b118606ce0808556831700842a2411382261cba010c1d903b600841c885210366062c193823b00220e341c08373072e0484220850d08fe23642b0856705aa1d142a5456783b600841c881b303160c14233822b0a9605f43784397871a0e24290856703b2076c01083910366062c1c0854b02fa0e5c13fc1950ad609fc136456b832a068c1364567847615f22b0c1ff0402158216ac23f05aa04b6072812c8a43076c2b385210a9915a625383748a4307641c880210156112c2904567841e15320ccc7990dd606440cc87e487c31cb43a181530eb501f61f0807c8acb114c2854283913a0c94141455588762462270c0d30a8107be10080a1888a028447340e183de0382050c4e1014205f4466453983a623fa277c35910950876042821c879705d40b9895c807b00f41e540fb91e603ec277452780ca01ba290c1890385087e33985a481f7087c290856d0ade03ec24e84490a4e193410c88db120d10d61d784348a4f15b42b78101081e18ba290c21f0d010f6e224832307b611aa254c3210e110c2e1858574886b11241ba89090929087e07d821f086a129410b8449064e15a42b587d2886b087c2b38565081f1124254421f8ba6129410b80fb093a18b42b4856b08921f4c46d840e81f7175c290849d0892085c24a834506ea075410f84350aaa23cc2ea8527094a19d429c821702ea03ea2aac8f30a42112424e821f0cee19ec25286788aa70d1419a80ee8a73192411889208a4f19bc25286708a43127429884ef89de148425085d68a431a1c252868489df1a042778682879f08541e744ef893e19fa261c0fd01f60c341a28924881f19fc080864a878b0f9c248407d883a0f14153807d081e13bc26144ed863a0b8a271c0370a690c0e012828d060511460e98451038d0cae1ab809b063a089a12dc32b04b50c2629383088953085c0ec83270fa5029605280ca861f0cdc46e426f861e09bc0654479822204340df43c98946127c3314303873e1e8a06fc0df08f208840f642f786060bdc18582fd079209bc1ef429b86aa092414d41cd83260732243c44b03ae0c9c1238467075e191a1f1c3e300ce01dc0a2c8af028911a616b818887bb07fc27643878156071c06580c9070b01244a1404b8152012a08dc06502be0e9408d437b86f60e121b1c8630fea04c440c4321827a04dc3d941af902204c43f541ab8f4206bc0d5427f835a1f3a0cbc197032909b61368193034e1f42136c7dd0336210a0e6c1d109c609fa0c0c0c300661e720a4c3a502be20c2066c1d50896070a059c0ab038502b62f188c30c2602b445f8619095202b40fd80e90166166405680d903f6076419385550aa602640e68207089602ac06681c3038e060402486150c2e017c2df826d02920f742e8811d08d207e41fc8115076a1fba136c37b079a110423441cd8bde02b445f86190166166430b82110b62081447d853b0a5a230c309834d08de185424385d08167230c30980ad039a02cc13680d9020216c41058539015a082c15ec16712b909b607480b383f602b62fc85e3015a1854482826d0c26185c0fa834d070e1864055844b03aa083c0e1817b01660b942e840b3894611cc2aa85530a5614cc27480630436181405985b101a2080c0ef426d864e02ac2258363057a12ac290832111ae0cc413683af07920f7a482c0ad0b32073618a88c3039a16c23e9c4a7120d02b605687d30b62236610a88f48fa702b42f785e312ce17e40ff80d10bf20e1c30c84730fa612a427547d38bf207d430b40ad815a16c42cc88c3039b040430940ad8bde166405085e3039a17e40be80ad0c32080422281bb09be14f447389670953128430b40ad8bf2178c2f7817d0aaa154c46c82190952185c17d830d015a184c0c184a7092a126423a85d111a218543e983f9094a2152275c17d09d6239a435c229046608c443543878aaa154c37d84a70a1a0ebc4b285ef120a0e1c2204965814e16c445f85f90a1a185c30a896512cf230c3094965869a07fc0688439094a178c276c47102fa07d427640598152016444e4963910e1fd40a9883492c30eb407143758892126212bc3b104ad0c861908374837b0bec0de804c809f137413f404d809e04bc026830e805b06c401649538026002c02f474d8026002c02e472f8e5e1d340b081570e5110be20e83fe84ff10bc08441198742046212fc1310231008e192825f0046016413f4923842a248a49bc09b126d1e7e3cf81a50332211a3cfc7a5031e1e7a430c71904ce21da426c1f505a1029e05388d8908b10cc0c2403f807e1fce01280568fb30fc40a64195832a1f64426819f1089) (q (ReplayFast.packedGroup 6 0x1e38c823904ca090c003824500ae015404983a7086e1eac48d888a88a71dac1fe888706d60b3c43e828f08a318341628602889b0a3c146888709c621da21fc28f052221f41398876886f1c643fa82f302660eb4470881887ff0a3c14683fe886724a4074442d82ce1e0220bc0d3124510460b7881887ff221c128887687fb14c42028399110d0f660b7836287330f6435583990d4d0f661ec867f07ee19f21fdc37f11650fc61f8847e87c31d643ee815f10bd0f661fc83fd0d490e5e27f83ca86ef11bc11f4339806a047401c80c4807b0c74265803d09d90a6e14d864307fa18e214dc3f907f618ea123c7f10ed2054441941c586720a8a0e1c1d90156112c29c81c3090e07141234287850e0a6a1adc2151246021421b420188e60802189c44b06b507861cd81e0802b019400a4301839215aa0dec30103790a76253839682e7009c0b941d185220742137c32504dd09061a4824084b7128c12d4201840213aa11fc313053908f611e823f06ed0496092841087ab044c07d43cb88a61002059c44b01650ebe233846d08d50ea61d688e08387112c05581d7090e070a1cec32308c50e661fd85d6872f1124485439584ba0b2a1c5c0e3088e1102066c20f0199046e1a6847103ea046a1c4c1d70896257a1bcc03705450dde15a801686d3080c068847303ea13aa1adc0ab03ae1b8a19fc33f06b61fb40b0873486b705740af8764867f1dcc400815b10fd0bf609a880c85e71c643fa81411105095e0fc86068427084c41283e102a21f820f2c1e5108e1f6c0d3885683cb095c3f3819b10dd07160f281c482f7083c0bd80cc85c70c9c29280ab1176135c066407f80fe228a16dc03d05c5071e22581c1038d048e3cf81230f250b6622581c6815f10cc05742d783261afa0d8c7af0362069c0d4879283631e940d887e685930df41bf88f7029900660c28183071600640a642b1894a0ac2155c5c3058616f213fc8590fd209fc0d381a510e6135c3d34281831e077a13fc8590fd2063c424426d88921252133c4a50cd5097e10a88e484b31d5c3ed81511041095e0c78193101100560af801484a7094c12b87bf02b21cc212bc15f02a61d1a129c76d0fee054441b421387c205640af87ba83c310641ff41d1874600ac12241b784da12c20b9c3a10282224a095c0410266015a093c0171266105a092c47508ee2344226407d80fa1fe40ca41238fce06443ed40bd817a1c2207cc31b01f210fc23140c78426031c49c411b90a20d6a084c89b090503e61d883af05c5031e0b782c8817b204c0a087b281730b64234404f809e131a045c30105e6032a000c0010d7a22c4373808b000224a435e408b80021af404584d90dbd022e35d80010d7a132c36d82db01160c0417980c705fa0bcc04583d105021ab436d826705a602e431b408b800200d435e4053806e096201dc3a1026a0f0c1eb400180760004369833f067a0cec17f8331045a08d411886d9092a07b407c86e90daa12040d6864f0d32080c345403b8dce06ac01d86e102be1aba01dc6e700021b4c07d845b0dd1000608480010466072417f82f308cd0006357803b00021b3c0d586e1023605b435b403b85ae067c0d2818f0daa1aec368800583f61fe2000c1c902460004002819f031e049415586d503c21b42002c13105a6001426784b500760eac1d483a10db61b9c36f881d0d5e1ab4014804100ae014c13180bd063e1aea01dc1310002001426384d309ba00ec26684e7011607c4084c33f066203ba045c6d502561b440db808b06f2049a045c1b705a60b64084808b0d7600cc04f80b703a104ae16b82d90ac500ee002803b0db600c426784b5026204ac356403b899e12d435784d10a02000409882d30076094c356881d04e613c436f829707861b841ea841902e61b92129c029026204ae020893e80771abc0148131025600dc01d86ad0d76010413f412b89a2140426784b506760b4c198812b0dbe0f0c1ec82630102094a095c2d3103a095c35682630082015a002c00507320ea44ad86e68003048c0e482ff0602071c36c81b900020eac1d283a907421b6c37086e70dbe17cc20282b9052e1b9422c86dd08461ba2000c00109aa132417f81c90602048c0e38125000b097c01486ae80030bfc0e483010246071c09286d9037204c4169800509ba131c00088f902561b7c1bb825f0062009c36d881d0d59000609882d30002010412f81190d5a0eac36f881d0db504960c786970da1001636c81b90262049c36c81b902620de41b486d102120014092436985fe07241808123038e1a5a13fc133004e069405e894b04bd09b6256807083570ed44ad419786b2020203ec1ab00fa140c3c581a70f5106560cb826d0329065e0cb827e80fb06ac281819f03461e42021c04300ca01f21a8c7690fe2057c44241bd861a06f208dc029023501ce01880728433086426142c981561142155c2d905550ae61f3850a849b0d5412642418622090205ac47901690aae180851a849f12844a741cd869e2432001c39d039a0744001891509c90796107894680e70eac4818102802b01cc00a814880e700a41478072811f0794047889e84230d54127420b85920d4416640f986d20d1c18080f8840f0ae430841b387160df4220400b823e04741be800b0299021e3b8888f02be1ffa010c35512ad007624d830d08f9) (ReplayFast.packedGroup 6 0xad4166405d866a148a012c05d0049015e02b816f000e01bc1ea80c309b2024a037c16300ad019e166820d059d015e219805680bb0f240814057800e0f54061816502d203ec037809300ba15a41a880570916040c033810584f60182081c2670cc903ce0b7816b06e9030e219800707aa05a400383d502ca0dd407d835100ae122c31140bd856218fc24f86408127024c43f841b1101024e20f8425110901e629781c280ef2054098885e80eb06bc42d40719046217c0a987dc80df076411b406980d212a4406406980d204cc19087dc80d31c14098870e80cf019c20d87ef102a04cc38a4067902e1fc4099871680bb017443d841b10f1017621184291109014e029805d10ba04c43f64065831e06943cd405d80ba014a021c04310f1017e02f87ed0e0a050c3ee405f80be04f409f871280bf21740a0870e80bb04e409a87dc80ab015405e40578fd221c40af876080ab015409a813b0e0901563f687130266204a029c8130f6604fc406405190f21fac0af8762808720b40a987ea808310f445b403b8c461884250861a806b0d142a04031842e0dd2004c00900b9009633380250cc100be2a98492804f017c0308327009500962508668800f009c032802f00e61c6426c8883000e04ec2084007804e019401784d9110601cc38c800705161dac079802502de20640208031052e21f4134807110ce015a018c00705160194017807309b20154441402f804e0194003828b0fea00bc01d871902de206409a888311aa098c13b8877006a00c41d58245106a13dc260876b02a2010a01dc7f502661042017c7f500ca009c003828b005e1c6401a88350ed600a40a88043097a0fcc4498103074221dc441827711a900be3fa802700ca001c1458051005e2064020803b106a1dac0a8804300a612f444184b3075a0f1c3f9826307bd00ee032802702ce1e043b582b9007501960138007110e1dac145817502d21e0441a806502b2251426d84bf00e900d60b48026805f05bc013c0351106009c0178073000e0a2c26580558ed621dc43080f300a900d626c802f8fea00bc01a878102ce1f5201ac7f5006a220c0338819026a2224003828b02521354256876b01e600a403840678fea00bc0b187d48077220c003828b0e320bcc01d826910c20a5c43e4035805e1fd403387d4805f1fd401a883511120f94003828b005d014e003828b02e6014c26740358fea00d444183a11112059c3c08163103204d409484d5099220c43b540358fea2224003828b00ce00d2017c76b01e600ba029c4bf00a5019e013803f87da142a01ac76b106a03cc1f2802f828a010a013c027007e00d4017403f804e22244438067007e20d40ac876a807f1c64003828b02c6206426c888302761dac01281670f02019401f4067804e00be44387f5005b057c3b540279112221c003828b004e220c0f0851509e600b40338719129a0ef41df888b10ee00bc49487aa80cf2224003828b03c2145c25f851309a6019c082881880cf001c1458163106a1dac033802500ed00b644480070516078428b84bf0fea00b441a80538ed6010e01484ba805b001c14581e10a2a0fcc3fa8163103204d40a4876a804f1364443800705161fd43b58029004e0f8c41a40278fea001c4448887004e1c643b580290516058c40c81670f020194021807710fa12f413d83f300c205241b1845f0186222c01687aa804f1fd41d28889004e1dac029881902da058c3c088351282149a029c027000e0a2c09982df126100fe09484af00e100ee0128065036e00fa015c27b059d0056103860c800f00ac43b8015076e001c4a6802b10ee00541db876b0fea01a40158877000e0954441801500a60d5c01b823b07421dac01480f300de12f41f98893026a2064086804911bd001e0158877099600ac43b8015000e1dac38c83b704c600ec3fa806982a2229c41a403b8ed603cc3fa802500de12f425c84b3054a00ec3c0816d0256206201dc8a7106a1fd43b5803f00d204cc0de4015805621dc00382630ed6221c03c827304aa10fc2658883110e21f4213876b0fea00ec40c8015047100ee09a803b125e052200ac15f00520e6c00a8093026a06f6208888880f3221c01588770ed6001c26587f502be1c64012826307fa0dac03c887d04e2220c1798173099e12fc2938781055a222420c83c080f31fd40af83a50e32009437e86ff051e024c03c8889097a0fcc44982f302660f641e38819037a115c135407387722532015c02b006a01ca015c76b000e01cc12187f50056098c21f81d102be13dc260807880e7101403987190ed600ac0038263110e0e8c14881d109ea13dc28784c1096e01e40ac883502c62064132888302760f0c01f83d70f0210640bb888884cb0ecc128c121007300e407440738ed6001c13180730487101444340738fea1c64015829103a2057c03984f70266130440c8527047305b43c04107866623ba049c079115a10ba003c0070ed60ff41b582cf10fa11342284055873e22a2003c3fd06d6024c3b5845301e6001c4418719020e0a341ff805510ed041e13480250d4601c421084bd111213cc1818877076e23a2079c06700ca10b441a400787fa0dac0038093859e21f2003c3fd000e0b0c16040078e320eb447088190082229c41a8067020e009403884bd097213cc259800710ee094402ac0f30a69)))) (q (q (ReplayFast.packedGroup 6 0x135c02b4025846608a4202801d017a227c42280db05c6147c136802501be1c943cb81590f590096119840511860e6401287ac817b1e540a88722816b08c41198229016a007410984390352015c085878480af038c45087f9038e14941bf8056816b007411989510462084c11480b5012202ec28f826d017a04443e540bd9186227c42280db05c6037c05e40b5816a042c26b811082171e3c0ac8720816b1e1426b87ca8143101400788c3003a02d43a08229046208cc1298213036a063c0c8819312a2042c08981dd0f8e1ca43e5839908ca1f041488121014217cc32982e302020a6a090c011084a0fe425187c5086a1aa2089c8c30bfa17fc25285fa822320140ac8738812b007414d80950159042e3c287870f1a1e3c0ee87490d360fe434e410984da00ea06fc0df0202191205ac231045202d4084801d080a042c0b4816704660454114806d1186125c043c25d072a00540128086821705a41198229016a01b40848497003e1b3409186cb025904260b4823308620dd41f840b5845208c411981e5046605a41ba801f918600ea00ac0150576007c15f860a803f0aec304401b8a1202b2007c1090466230c08585730aee003c25285e6801f0044085838f003e0424118800f00360e0c1c98229016a15c42bb801d0222179c20083f902762232085c0110212230c00e8393071e042c00f800f00360e0c0888229046202d4090857f0802044c2f983f910aa21b40c7880682430424114823107060e3c2008120827721540da886c82430074087810b04260074087810b02221d040da8252822715ec2f984a50afd04261c7810f02160e0c200803c81f708bc0c040cf8d2a04ec34840c9801221d2053c15b0f89005e00e8017019e097a00bc1f30401004600b84170021028e11880e28023230c00885890a8d00461c08011024208ec1b981d9064e005c1b2838d0722110428680a30292070428580a70ae9028e1c68381080208cc05140a7814607ec23f82d4814705cc01ec113003b00f42ec80a3014e15242e2801d0bae03ec2c785c9028a031e03280ac803b0074051c1bd018e00f405185d8818f171c0de85a50b8a00f40d780fb0bb222fc28685c90872175c1a681a0803b07ec00e40a3894e031a032c0d31246005c1e7403d835e00f408080c9015a0d5c07d85a50b8a034c465893d035a171a01ec58f019202b429785c7019202b449b852f0212180405185c901a203ec2e488e70a7a137c22280c9015a026c2848357007a21142e2817d040206ec0f8806482130324056832b0b4903260e881b703ae074c19280ab019202442eb846f0baa17140d7831101f610ec4268913021207c42e688990b9106de0db86270c5a078404885d7035e03ec237843b021218ac1ac891f0c52073429988f106860902084c311069204220f0c62d035e0c4407d85d708de10ec42685290c520fdc16e862a836f06dc0eb83150b49075e0eb85051192171c07d81e10b4a175c2e3844501f6075c28288c90a32102c1ad85cf081a17520e8c1d10b95078645585d683af075c2ea80fb035e0c441a581fb01b215042e641d78b8e172407d88e70a7614b42eb80fb039a17120e8c1d703a217542e381af069203ec10d85051192239c2e441d7835e0d2407d85d50436141446484f901b2175c0eb88ab04b6169449185ce83af171c0e8c5d70b7206bc1a480fb0baa086c28384fb03a20aa41fb85c50b9a13bc2aa41d1862a16942ea81af069203ec16282630622172408087010b1e110c107832703b20e1a0dec21f035d06de08081af9186174a0d6c1ef0b91068606883dc831b02ac0e982d883071f7c0d688688303258c0c0880702ae1f320c0c14f02ba20fa070c20901c105de35986cc82eb132c16d417382d2059c11e406580ca06840c6878682e30b1c1434079864e01e20b7c0d903d905ae30d859d020216d2084c3f702120d2a0a4c38b08d502f605e863c827704ec34741438b3e050c30e414588e2051206ac8a101aa060a0a2c1f5047d050e08085b6819b02ac06640df81be1964251865481bf1294250865680ab085402a40578646238200ec221003a015c06f4003827e000a032c19f00c902ce0eb80b28083111c0204003831e000a004c49d001105061f8834682570c4405641278e9e057c3e640f3894a049a06ec0dd01e6005a093c34d05ca0afc27e40f3882a24e206ec225024901fe036814d05460df447e406185a60e5a02bc1771255015606d807e806b0d4c44b82fb06e1001e0038009801203cc01d4015802a186a018c77f02a21df2017c449006a1252004c03b00ae00241f38217082a104c01781750572100401880570df6037410c806100aa1632018c03b00ae00241e282b9082a0b34224839c805f0f9c08583b9024d0026017803100ae04ac1f6840505321004126806f03b2009402a874d00121f5c1ac891e8277127c349412b80ae0eb401883ed080100c602b803102530ee4128406f876a2582018c06f0061040e3f6876502a220ba03ac7e9105605443b0403180620092037c06f00aa014c11680e9030205e2037c06f045a15a401d40098066002201dc10300761294251862480df01a402b823700de04a403a406f82e201ba094c36d01f6091c211861a8207187c30d849f0c3901be1d682f7005609ec149806e8187115422e88eb004d024e139895280df) (q (ReplayFast.packedGroup 6 0x8e119810d00460124202803181d2150401980ba804705b41178031079a25740114031845e05b40588163046a08cc011846108b212ac1fd804d01d20c3c130807d0169008e119802302da058c1178235003a04a403a805f0b4603d40188124804708cc011808d070a03a2011c02307a203f411a832500b60a0c2c3804d052e100a02dc0fd00b608d402c810d0466101405ec3590179023607e823506f6040a011c0fd021a08d4097832500b203fc1e68949019a101402688bb011a09ec13b805b022e008a07fc32502c608cc00e80ff046a0dec026412f87520dec11a801d0466058c07f8103864e013207fc073014d013604580cb05de14e4183804c81fb12ac08140b181fe03f4058812e8207007408181318286048e0fc80b4820705b4117895c80af015c1f040a78206029c0aa8122825b1eec3a1815b1045049e39b81310e7d049638e871b029e1c7a091c14f0e69015e02b875b02b61f82090c743029e1cb204ac09500d1029e053874a822324d434440ef91b2193a05ec0bb01dd01fe3eb807e80e301c405e87bb02ba209205ec14f02ae1f82001c1230326000c0e480bd02420442020c3f1008209e2091c12300060c040e488c3045208cc4ae875303ca16cc2da84a50b6d048e00e8167039204843a04003803a063c0d381c90006057c0908852814b02940d3818f0de9029636481930d81000e00180a4824300040ca40b98df2066c36240a58e56064c39c400581720012025c099017e012c05241138b5a0b142da410b83c60062054c16702ca257200dc01b0b2902861a788b8804f02840fd85e7004e12942f440278216009c00780df122d009e08589170466179c00e810b064e076400080270136070c2fb8229123a17a2013c5750152009a085c5a70226042a08cc7670159044e0078064813b0274108410b8b4e07ec46c810b0bba007406985e91246178407985e682170c4418b863081c324b415140d98eae1c940ce8778816701b40964085810a005204bc1f3000d00a64ad81ab12750046008857501520764013c0c501d2003c012800106b203ac1a183790175004611785e7012e00740708011005208cc0ec84a70672009c2fb827e805307cc0fc86a0804f076419c801d064e02ac225818d01660c4c1c3816d09ae02e40c4802904fa0fec07a826f02fe1ad2008c097013207ec06c80ef03b207ec0078327065e0cc419a81eb066e0044189814700b2061c0528447004d038646c85b4817b02f43dc87cb03261eea008c01101c1015600880548213004422740fb80220492052c0110149037e008840e81bb004449340238022008a06bc0110dad02fe00888c48177004406b40b7833225440a98126813f0e0c4714095812a057404f871102621c2a04fc13d0266203a04ac09f012a04dc02b87e0812b02543da409f8e0e02560b087030e4e04dc396408f82721c9a044c13f026a1cf2043c087027e0bf2043c7b302721f72028c051010e05740b0873280df08c4000406182d200f202bc15d02c21cb2027c0fb003900a613f81830346067c3fd4005800a1b0c37b819b0dd9001600282d70d8d00160c781a70de5000e001875d03361d42001c18f034e1d52000c3fb046601844ac805707f601844ac823300de00040f280050361000603083fb12b200041f6850b0466038a000c029003a01bc11983fb00c22564000800302ee038c012835907f601844ac82330aca03940474029804a0d6400e806f04660fec03089590002000c0bb802901c603942b24029805205443f380bb0f2500a63af80bb0e49000e35881510d950006037801d046605dc1fd806112b208a4012800110521d3c3e68839108200a404a80e5000602dc05f870d06b207ec01985650ff2027c06e8259011204fc08c81b5009d000e00e806f046605dc3e6809507f601844ac8841045220e44148001004a03941ac81fb0aca1fe406e8259036a000a04ac06f07f601844ac8233105200943cb80bb011f023c307895e811f230c319835901d6034c04a4061846601bc1bd8025003a0b4c1aa806105d20c640ed840104ea132c1f68177052a0c6c047830d075d023e012831907be0094173808f0aea08cc091801d01ba179c0128319091e230c2c683d30bbd01860128355046601bc00e826101ca0c6c27f806108020fb40bb40dd8eea200c0a8883c80df127403788c308020fa4114849d0211036e17a830508cd02f605e8827031e207a05ec1a70336206a05ac5e5012b245c2d3402d805a1fd439d8161100d00b604a802d110d02560ae815b0eed021e3fe815b0edd009604382310466015c01240879162009202bc4d901c5009601288c3012a17940088025003a10142f3866d0466021c0cc8057045208c400788c306da09b441d83db059d0256012801d080a179c3368233010e066404a80570452094c05084a504da1a2c23a851f03ba1fe43a040a19186179204ac8bf00ad021e01285e70cda10140438233045222340b3895d0f0603d42d34087846608a402b816906e9015e46180ce804b07ec00e80a1004a00641078057022a0b240368405001e230c119816702d2037404340578142009411980190896075416482e300ae025421c81c10dc5025605a80950c8e1e4205ac041114a0dba04ac405012a191c4024025880a00741188213045208cc05080b5022a069c0d2802500af) (ReplayFast.packedGroup 6 0x3c46182a105460b8412480eb00ce02ea005c06d00d6052c48082a101d6004c170831f01260c1c44e8278800b0df41dd89010299000e114816702d201b400780110062125c084830905f20cd43ec802512020a84125820a800308c4000800302150006118800b000a0044013818b0076011400080410fb1004e0a687c900da22d2001c44b0022058c0b281bf015e071a000c1d9001e000406f832700060094065830701160bbc062800f03f60d64288804b10160a2406e4001804a00041ac800f0026233c02180eb008e00dc05d401380060d640148327001e004446180c10066026c01a814907760a7c4808012806b030c40e81c480070044013801d0a1a076406d895f01c60bfc22384d9006a062c00081fb01ce039401e8003042500d600881d912be111c0e08389112a233a017c011004e1a344948034804300fc017849d04da11d41ba83ef009200840124049893a09b401f802f009a012201fc02f093a00fc024826d068a0cd449480f0809b0d1419a891b01d900861a0805d0a3e00841dd8440807f09b423a8375001e00941a083350462038c06b83b1054500be24e8375057209b41a2833d066a00fc051849d005e1012024c49d00c20dd2022c1fb0165010e1ac80e0800b0014013403b814a02e43774035807600d2014c33b005100fe1b383b5079500f60368140807703640ac889110aa06743d6403590421e5c0ce8840806305a410b8498802f00ec00b85a1117e165400b85a1042e00742cf85430892129c14e849501f6165c2ce833501e603e40954017803a167c018859f003a005c1fc859c802f005c01a803d0a56232401f859511ce164c10781d5003500fe01e852b1192167c2378017006a082401f8597003608740ea8593118e162a01fc209007a14ac464859f08de005c01a801b03aa164c1ae859c807b167c237803512aa00ee461859a806307e42c8401b802208da00bc1fb0076009c0f8803506be00f400d8473002e080c06882010bea0d340808593006214ac29984c51192018c1b0848d05e20bac176840b01ee1dec196807b054e0adc14282b30bd9005e01e80170086164c2d4800f004e07c401a803f0be9010e01e80170b52010c19580ac808700ec01a8017007a17d400d85a908e6009c0f882d10122230200bc01b004e07c401a81ef11ce080429d83290a5a005c2c585b70063009c0f880310909005e00d8027006a239c29d852d03de003c00b80650b3e07340564017802e009a00dc0430b2a006c02285aa803700f42f582050035011647a81fd003717fc021803d0bd600ec01381f1006a23ec29d852d049e10e421d801a808700ec007802703e200d408085ab0bfe00fe1bb80c6807b00f418a88c30286004403c403d862a230c01e80ad0a5e1ef401d8357063605d40ea852f062a00d401f83170202007401380250b6a00041fc80f3023616bc0b88112807f00ec23783150b16080c06881d5062a007401388c303e2083c0b5800105ca0fe429588650fee13a4140403d807600d4013843b03e2028429584e908de0b440488377062a007445d85950b16080c068890f10d500ee01388c303e200d430e846f007602b41bb843b0142166c29584e9119207ec2fd88e70be20c5405585b3040603440bd81de807707ec461803b0b3600d41ab801d004e17ec0f785f1062a16cc101831b03aa05d42e08027039e04543ef822b0fcd00ee461803506ae1874013831d013607ec11385fb0b660da429785f0806b230c244803a8063073408c402b8022001a011c1f90285005616580148027016405f4011804608bc00980110466257427080848047004400982b7045e00d2008c4ab002608d411980110b1a003c011803f0b76170c16285c080470aac2e04011807a00ac0098023045e08d4119801d006206340218011083a0fe42fa85e9022a072c03881690fc5010e02287e10fee1ed402181b90be9011603b815b024e015a021c7ef0fc21fdc3da81f90372176a018c16b028602d41fc8256805700ac11a84050466027c01f8359004608bc009832700860f1424883ed07d60fa40bc80dd008a00c2021c2b70a1203a40838099032d00fe45e805a805710140158043004608bc11a8233003a0abc15c850b07da0fa40bc816f04460122015c023046a08cc00e813100a5004e015801d046604a401f8013004608d420284e10956050c2c6812300a500fe0158233075a094401f802b008612ac0098023045e08d4119801d061e161413d8049880a13842c681430f7a07dc034403f807e00aa021c37b11a5004e015801d046a010c11980e90136230c04c8107001e0fd4011822f093a0fec1bd8405031a256444a835900b602f40ca88dd01020b3446980130bce020c20a87d70816029c21580490a3a196c32e89110cbd0126043804902b6055409681390f6101260908089011d010e0398261018900ae015803d846610ca015c4ab007a059c0b48023045e08d4119801d009a014402b809500920044021833f04f600ac03382cd12860c2c47640498092010c082833e809b12ac01e8167045e08d4119804d021e0d644ae854101d223742c6806b0132026c03f805b80b202f2026c16702d2007402881070729010e09c813f0f6a10643db4015802a010c026815702ba1f0a026c83b029e1ff2024c95d02d5008e11984330046058c01ec2330079))) (q (ReplayFast.packedGroup 3 0x25c00e4005803a18d40f98004801f0034008801700f2000400e85e903e600242fa817d03fe213c0648409030a035400c804f06b2101a006c1010002003c006801300720152009c01d0c9e19440f9801e801b000400e85ff001a004c327400d8002003400e80d3124608542a082bd0029007e000802a801b0004202800d09c21942006c001080a0074006801383e600aa006c00109c2193a005c00102dd00160008006800700b4000c2290002008400f80018002000c458801d03f6000408e811f001a00ba001c011003a01bc05b400180de07ec00180010462059c0b4806d004a0d64002895b001605340d9831b013a) (q (ReplayFast.packedGroup 2 0x2c48f847b03aa2252003c8c3000d004e00282dd0809001e0028209000d0006000843280130004004400f80020cda006c00103cd001e000801a800b00040088005003a001c08881f903e61a7a002c0110002001400e800d03ee001a006c005000200742ee81f9000d00162ff800d0022003c00280ef0002) (ReplayFast.packedGroup 1 0x22002c003801d11860014000800902d202a40f481d90046033a000c001003a000c46180128017001c116800b11860012005c00f001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13306 : (runProg 6 (evenMask 217) (s13306,get4 s13306 0) p13306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h87 h88 h90 h96 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u96 (R u88 (R u87 Z1229 87) 88) 96)
  have u84 := (R u96 (R u88 (R u87 Z1232 87) 88) 96)
  have u72 := (R u96 (R u88 (R u87 Z1235 87) 88) 96)
  have u120 := (R u96 (R u88 (R u87 Z1236 87) 88) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s13306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7479,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1585,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R u87 Z343 87),Z7788,(R u87 Z343 87),(R u87 Z343 87)⟩,Z1887,Z3171,(R (R Z5501 u86 86) u126 126)⟩,⟨(R u16 Z784 16),(R u107 Z2234 107),Z3733,Z6620⟩,⟨Z1293,(R u113 Z2509 113),Z4536,Z7144⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7587,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1614,Z2846,(R (R (R (R Z4899 u8 8) u72 72) u120 120) u126 126)⟩,⟨(R u43 Z522 43),(R Z1993 u70 70),Z3267,(R (R Z5748 u120 120) u126 126)⟩,⟨(R (R Z934 u86 86) u90 90),(R u107 Z2275 107),Z3830,(R Z6902 u70 70)⟩,⟨Z1319,(R u49 Z2526 49),(R (R Z4750 u8 8) u72 72),Z7248⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7632,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1731,(R (R Z2997 u90 90) u126 126),Z5050⟩,⟨Z593,Z2060,Z3380,Z6308⟩,⟨Z1005,(R u109 Z2325 109),Z3886,(R Z6960 u70 70)⟩,⟨Z1408,(R u49 Z2576 49),(R (R (R Z4794 u8 8) u72 72) u84 84),Z7416⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z7739,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,(R u107 Z1828 107),(R u124 Z3095 124),(R (R Z5408 u84 84) u120 120)⟩,⟨(R u109 Z663 109),Z2201,Z3579,Z6434⟩,⟨Z1115,(R u45 (R u43 Z2395 43) 45),Z4252,(R Z7001 u70 70)⟩,⟨Z1493,(R u49 Z2682 49),(R (R (R Z4831 u8 8) u72 72) u90 90),Z7449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7488,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 (R u87 Z1600 87) 96),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z406,Z7795,Z406,Z406⟩,(R u109 Z1925 109),Z3211,(R Z5603 u90 90)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u107 Z2238 107),Z3761,Z6797⟩,⟨(R Z1305 u90 90),(R u113 Z2513 113),Z4708,Z7192⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7596,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 (R u88 Z1653 88) 96),Z2854,(R Z4955 u86 86)⟩,⟨(R u107 Z547 107),Z2017,(R u96 Z3300 96),(R Z5837 u126 126)⟩,⟨(R Z959 u23 23),(R u45 Z2301 45),Z3868,(R Z6933 u70 70)⟩,⟨Z1323,(R u49 Z2531 49),(R (R Z4772 u8 8) u72 72),Z7263⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7697,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1768,(R u124 (R u107 Z3031 107) 124),(R Z5217 u86 86)⟩,⟨(R Z614 u80 80),(R (R Z2098 u72 72) u120 120),Z3489,Z6344⟩,⟨(R u87 Z1083 87),(R u45 Z2330 45),(R (R (R Z3990 u8 8) u72 72) u86 86),(R Z6965 u70 70)⟩,⟨Z1413,(R u113 Z2603 113),(R (R (R Z4802 u8 8) u72 72) u86 86),Z7420⟩⟩,⟨⟨⟨(R u1 Z206 1),Z7746,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1856,(R u124 Z3102 124),(R (R Z5414 u84 84) u120 120)⟩,⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z2206,Z3589,Z6446⟩,⟨(R u88 (R u87 Z1178 87) 88),(R u109 (R u107 Z2421 107) 109),(R (R Z4354 u86 86) u120 120),(R Z7006 u70 70)⟩,⟨Z1514,(R u113 Z2712 113),(R (R (R (R Z4836 u8 8) u72 72) u90 90) u126 126),Z7453⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7533,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1604 96),(R u87 Z2828 87),(R (R (R Z4885 u8 8) u72 72) u120 120)⟩,⟨⟨Z459,Z7851,Z459,Z459⟩,Z1962,Z3235,(R (R Z5645 u90 90) u126 126)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u43 Z2243 43),Z3800,Z6844⟩,⟨Z1310,(R u113 Z2518 113),(R (R (R Z4738 u8 8) u72 72) u90 90),Z7200⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7601,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 (R u88 Z1662 88) 96),(R u113 Z2924 113),(R Z4985 u90 90)⟩,⟨(R u107 Z556 107),Z2044,Z3352,(R Z6098 u70 70)⟩,⟨Z991,(R u109 Z2314 109),Z3876,(R Z6938 u70 70)⟩,⟨Z1327,(R u113 Z2551 113),(R (R Z4778 u8 8) u72 72),Z7398⟩⟩,⟨⟨⟨Z141,Z7709,Z141,Z141⟩,Z1778,(R u107 Z3044 107),(R Z5266 u126 126)⟩,⟨(R u45 Z634 45),(R u45 (R u43 Z2103 43) 45),Z3496,Z6406⟩,⟨Z1101,(R u109 Z2357 109),(R (R Z4024 u8 8) u72 72),(R Z6982 u70 70)⟩,⟨(R Z1437 u60 60),Z2628,(R (R (R Z4807 u8 8) u72 72) u86 86),Z7435⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z7772,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,Z1875,(R u45 Z3115 45),(R (R (R Z5441 u86 86) u90 90) u126 126)⟩,⟨(R u78 (R Z722 u70 70) 78),(R u43 Z2224 43),Z3620,Z6504⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z2483 u80 80),(R Z4422 u90 90),(R Z7026 u70 70)⟩,⟨Z1519,(R u113 Z2725 113),(R (R Z4844 u8 8) u72 72),Z7458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7538,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1608 96),Z2841,(R (R Z4893 u8 8) u72 72)⟩,⟨(R u78 Z496 78),Z1986,Z3262,(R (R Z5652 u90 90) u126 126)⟩,⟨Z907,(R u107 Z2270 107),Z3823,Z6855⟩,⟨Z1315,Z2522,(R (R Z4745 u8 8) u72 72),Z7238⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7611,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u49 (R u1 Z1688 1) 49),Z2946,(R Z5032 u120 120)⟩,⟨(R u16 Z576 16),Z2051,Z3372,Z6160⟩,⟨Z998,(R u109 Z2319 109),Z3881,(R Z6944 u70 70)⟩,⟨Z1365,(R u113 Z2555 113),(R (R (R (R Z4784 u8 8) u72 72) u84 84) u86 86),Z7412⟩⟩,⟨⟨⟨Z176,Z7733,Z176,Z176⟩,Z1782,(R u124 Z3089 124),(R Z5312 u126 126)⟩,⟨(R u109 (R u78 Z654 78) 109),(R u109 (R u107 Z2141 107) 109),Z3517,Z6418⟩,⟨Z1105,(R u109 (R u78 Z2364 78) 109),(R (R (R Z4036 u8 8) u72 72) u120 120),(R Z6992 u70 70)⟩,⟨(R u124 (R u96 Z1458 96) 124),(R Z2652 u60 60),(R (R (R Z4812 u8 8) u72 72) u86 86),Z7442⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),Z7783,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,Z1880,(R u109 Z3147 109),(R (R Z5460 u86 86) u120 120)⟩,⟨(R Z773 u80 80),(R u107 Z2229 107),Z3680,Z6564⟩,⟨(R u87 Z1200 87),(R u49 Z2496 49),(R (R Z4464 u90 90) u126 126),(R Z7036 u70 70)⟩,⟨Z1537,Z2749,(R (R Z4853 u8 8) u72 72),Z7465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z7482,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1588,(R (R Z2783 u86 86) u120 120),(R (R Z4868 u8 8) u72 72)⟩,⟨⟨(R u87 Z345 87),Z7790,(R u87 Z345 87),(R u87 Z345 87)⟩,Z1888,Z3179,(R Z5502 u86 86)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u107 Z2235 107),Z3756,(R Z6716 u70 70)⟩,⟨(R Z1301 u90 90),(R u113 Z2510 113),Z4656,Z7169⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7588,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u87 Z1615 87),Z2848,(R (R (R Z4900 u8 8) u72 72) u120 120)⟩,⟨(R u43 Z531 43),(R Z1994 u70 70),Z3272,(R Z5792 u120 120)⟩,⟨Z936,(R u124 (R u107 Z2276 107) 124),Z3854,(R Z6915 u70 70)⟩,⟨Z1320,(R u49 Z2528 49),(R (R (R Z4768 u8 8) u72 72) u84 84),Z7255⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7688,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1753,Z2999,(R (R Z5052 u120 120) u126 126)⟩,⟨Z605,Z2063,Z3390,Z6310⟩,⟨Z1009,(R u109 Z2326 109),(R (R Z3974 u8 8) u72 72),(R Z6961 u70 70)⟩,⟨Z1409,(R u49 Z2579 49),(R (R (R (R Z4795 u8 8) u72 72) u84 84) u120 120),Z7417⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z7740,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,Z1837,(R u124 Z3099 124),(R (R Z5410 u84 84) u126 126)⟩,⟨(R u109 Z664 109),Z2202,Z3581,Z6436⟩,⟨(R u88 (R u87 Z1175 87) 88),(R u109 (R u107 Z2409 107) 109),(R Z4296 u84 84),(R Z7003 u70 70)⟩,⟨Z1497,(R u49 Z2688 49),(R (R (R Z4832 u8 8) u72 72) u90 90),Z7450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7513,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u96 Z1601 96),Z2787,(R (R Z4878 u8 8) u72 72)⟩,⟨⟨(R u1 Z414 1),Z7796,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1943,Z3220,(R (R Z5606 u90 90) u126 126)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u107 Z2239 107),Z3762,Z6802⟩,⟨Z1306,(R u113 Z2515 113),(R (R Z4734 u8 8) u72 72),Z7193⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7597,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z1655 96),(R Z2864 u24 24),(R Z4958 u86 86)⟩,⟨(R u107 Z548 107),Z2021,(R u124 (R u96 Z3309 96) 124),(R (R Z5864 u120 120) u126 126)⟩,⟨Z960,(R u45 Z2309 45),Z3873,(R Z6935 u70 70)⟩,⟨Z1324,(R u49 Z2532 49),(R (R Z4773 u8 8) u72 72),Z7264⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7700,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1769,(R u124 (R u107 Z3035 107) 124),(R (R Z5218 u86 86) u120 120)⟩,⟨(R Z616 u80 80),(R (R Z2099 u72 72) u120 120),Z3491,Z6346⟩,⟨(R u87 Z1084 87),(R u45 Z2331 45),(R (R (R Z4000 u8 8) u72 72) u90 90),(R Z6966 u70 70)⟩,⟨Z1415,(R u113 Z2604 113),(R (R (R Z4804 u8 8) u72 72) u86 86),Z7421⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7747,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1866,(R u124 Z3103 124),(R (R Z5417 u84 84) u126 126)⟩,⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R u43 Z2213 43),Z3591,Z6448⟩,⟨(R u88 (R u87 Z1179 87) 88),Z2435,(R (R Z4356 u86 86) u120 120),(R Z7008 u70 70)⟩,⟨Z1515,(R u113 Z2713 113),(R (R Z4838 u8 8) u72 72),Z7455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7534,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1605 96),(R u87 Z2831 87),(R (R Z4889 u8 8) u72 72)⟩,⟨Z463,Z1972,Z3258,(R Z5646 u90 90)⟩,⟨Z883,(R u43 Z2246 43),Z3810,Z6851⟩,⟨Z1311,(R u113 Z2519 113),(R (R Z4739 u8 8) u72 72),Z7201⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7602,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 (R u88 Z1666 88) 96),(R u113 Z2928 113),(R Z4986 u90 90)⟩,⟨(R u107 Z557 107),Z2046,Z3353,(R Z6100 u70 70)⟩,⟨Z992,(R u109 Z2315 109),Z3878,(R Z6940 u70 70)⟩,⟨Z1360,(R u113 Z2552 113),(R (R Z4779 u8 8) u72 72),Z7402⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7728,(R Z162 u8 8),(R Z162 u8 8)⟩,Z1779,(R u107 Z3045 107),(R Z5288 u120 120)⟩,⟨(R u109 (R u78 Z648 78) 109),(R u109 (R u107 Z2129 107) 109),Z3498,Z6410⟩,⟨Z1102,(R u109 (R u78 Z2359 78) 109),(R (R Z4026 u8 8) u72 72),(R Z6988 u70 70)⟩,⟨(R u96 Z1445 96),Z2647,(R (R (R Z4808 u8 8) u72 72) u86 86),Z7436⟩⟩,⟨⟨⟨(R Z270 u8 8),Z7774,(R Z270 u8 8),(R Z270 u8 8)⟩,Z1876,(R u45 Z3121 45),(R Z5443 u86 86)⟩,⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R u107 Z2226 107),Z3635,Z6526⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z2484 u80 80),(R Z4450 u90 90),(R Z7027 u70 70)⟩,⟨Z1524,(R u113 Z2726 113),(R (R (R Z4845 u8 8) u72 72) u120 120),Z7459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7578,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u87 Z1609 87),Z2842,(R (R (R Z4894 u8 8) u72 72) u120 120)⟩,⟨(R u78 Z498 78),Z1990,Z3263,(R Z5728 u120 120)⟩,⟨Z908,(R u124 (R u107 Z2271 107) 124),Z3825,(R Z6886 u70 70)⟩,⟨Z1316,(R u49 Z2523 49),(R (R Z4746 u8 8) u72 72),Z7239⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7619,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u113 (R u65 Z1714 65) 113),Z2965,(R Z5034 u126 126)⟩,⟨(R u16 Z577 16),Z2052,Z3373,Z6182⟩,⟨Z999,(R u109 Z2322 109),Z3882,(R Z6945 u70 70)⟩,⟨Z1383,(R u113 Z2556 113),(R (R (R Z4790 u8 8) u72 72) u84 84),Z7413⟩⟩,⟨⟨⟨Z182,Z7735,Z182,Z182⟩,(R u43 Z1789 43),(R u124 Z3091 124),(R (R Z5340 u84 84) u90 90)⟩,⟨(R u109 Z657 109),Z2175,Z3524,Z6422⟩,⟨Z1112,(R u45 (R u43 Z2383 43) 45),(R (R (R Z4044 u8 8) u72 72) u126 126),(R Z6997 u70 70)⟩,⟨Z1466,(R u124 Z2662 124),(R (R (R Z4826 u8 8) u72 72) u90 90),Z7443⟩⟩,⟨⟨⟨Z300,Z7784,Z300,Z300⟩,Z1882,(R u109 Z3150 109),(R (R Z5462 u86 86) u126 126)⟩,⟨(R Z774 u80 80),(R u107 Z2230 107),Z3708,Z6588⟩,⟨Z1254,(R u113 Z2506 113),Z4494,Z7071⟩,⟨(R u96 (R u78 Z1548 78) 96),Z2750,(R (R Z4854 u8 8) u72 72),Z7466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7484,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1591,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R Z4870 u8 8) u72 72)⟩,⟨⟨(R u87 Z346 87),Z7791,(R u87 Z346 87),(R u87 Z346 87)⟩,Z1890,Z3181,(R (R Z5505 u86 86) u120 120)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u107 Z2236 107),Z3758,Z6784⟩,⟨(R Z1302 u90 90),(R u113 Z2511 113),Z4676,Z7189⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7593,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u87 Z1616 87),Z2851,(R (R (R Z4903 u8 8) u72 72) u126 126)⟩,⟨(R u107 Z542 107),(R Z1995 u70 70),Z3278,(R Z5828 u120 120)⟩,⟨(R Z957 u23 23),(R u107 Z2277 107),Z3861,(R Z6916 u70 70)⟩,⟨Z1321,(R u49 Z2529 49),(R (R (R Z4769 u8 8) u72 72) u86 86),Z7256⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7695,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1754,(R u43 Z3018 43),(R Z5053 u120 120)⟩,⟨(R Z612 u80 80),Z2066,Z3460,Z6312⟩,⟨(R Z1065 u23 23),(R u109 Z2327 109),(R (R Z3976 u8 8) u72 72),(R Z6962 u70 70)⟩,⟨Z1410,(R u49 Z2588 49),(R (R (R (R Z4800 u8 8) u72 72) u86 86) u90 90),Z7418⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7744,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1850,(R u124 Z3100 124),(R Z5411 u84 84)⟩,⟨(R u78 Z703 78),Z2203,Z3582,Z6438⟩,⟨(R u88 (R u87 Z1176 87) 88),(R u109 (R u107 Z2419 107) 109),(R Z4350 u86 86),(R Z7004 u70 70)⟩,⟨Z1498,(R u49 Z2694 49),(R (R (R Z4833 u8 8) u72 72) u90 90),Z7451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7522,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1602 96),Z2795,(R (R (R Z4879 u8 8) u72 72) u120 120)⟩,⟨⟨(R u65 Z440 65),Z7814,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1956,Z3232,(R (R Z5630 u90 90) u126 126)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u107 Z2240 107),Z3763,Z6817⟩,⟨Z1308,(R u113 Z2516 113),(R (R (R Z4735 u8 8) u72 72) u84 84),Z7194⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7599,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 (R u88 Z1656 88) 96),(R Z2866 u24 24),(R (R Z4962 u86 86) u120 120)⟩,⟨(R u107 Z551 107),Z2032,Z3317,Z5978⟩,⟨Z982,(R u45 Z2312 45),Z3874,(R Z6936 u70 70)⟩,⟨Z1325,(R u113 Z2549 113),(R (R Z4775 u8 8) u72 72),Z7289⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7703,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1774,(R u107 Z3037 107),(R (R Z5220 u86 86) u126 126)⟩,⟨(R Z617 u80 80),(R (R Z2100 u72 72) u120 120),Z3493,Z6348⟩,⟨(R Z1093 u86 86),(R u45 Z2332 45),(R (R Z4004 u8 8) u72 72),(R Z6967 u70 70)⟩,⟨Z1416,(R u113 Z2605 113),(R (R (R Z4805 u8 8) u72 72) u86 86),Z7422⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7765,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1869,(R u124 Z3104 124),(R (R Z5435 u86 86) u90 90)⟩,⟨(R (R u78 Z720 78) u80 80),(R u43 Z2217 43),Z3596,Z6494⟩,⟨(R u88 (R u87 Z1180 87) 88),(R u16 Z2455 16),(R (R Z4362 u86 86) u126 126),(R Z7012 u70 70)⟩,⟨Z1516,(R u113 Z2714 113),(R (R Z4842 u8 8) u72 72),Z7456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7535,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 (R u87 Z1606 87) 96),(R u87 Z2833 87),(R (R (R Z4890 u8 8) u72 72) u120 120)⟩,⟨Z475,Z1975,Z3260,(R (R (R Z5648 u90 90) u120 120) u126 126)⟩,⟨Z894,(R u43 Z2247 43),Z3813,Z6852⟩,⟨Z1312,(R u113 Z2520 113),(R (R Z4740 u8 8) u72 72),Z7225⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7604,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 (R u88 Z1669 88) 96),(R u113 Z2934 113),(R (R Z4989 u90 90) u126 126)⟩,⟨(R u107 Z558 107),Z2048,Z3357,Z6112⟩,⟨Z993,(R u109 Z2316 109),Z3879,(R Z6941 u70 70)⟩,⟨Z1361,(R u113 Z2553 113),(R (R (R Z4780 u8 8) u72 72) u120 120),Z7407⟩⟩,⟨⟨⟨(R Z163 u8 8),Z7729,(R Z163 u8 8),(R Z163 u8 8)⟩,Z1780,(R u124 Z3080 124),(R (R Z5308 u120 120) u126 126)⟩,⟨(R u109 (R u78 Z651 78) 109),(R u109 (R u107 Z2139 107) 109),Z3500,Z6414⟩,⟨Z1103,(R u109 Z2360 109),(R (R Z4028 u8 8) u72 72),(R Z6990 u70 70)⟩,⟨(R u124 (R u96 Z1446 96) 124),(R Z2650 u60 60),(R (R (R (R Z4809 u8 8) u72 72) u86 86) u120 120),Z7440⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),Z7775,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,Z1877,(R u109 Z3143 109),(R Z5449 u86 86)⟩,⟨(R u16 Z732 16),(R u107 Z2227 107),Z3639,Z6528⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z2486 u80 80),(R Z4452 u90 90),(R Z7030 u70 70)⟩,⟨Z1526,Z2734,(R (R (R Z4847 u8 8) u72 72) u126 126),Z7460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7584,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u87 Z1612 87),Z2843,(R (R (R Z4896 u8 8) u72 72) u126 126)⟩,⟨(R u78 Z503 78),(R Z1991 u70 70),Z3264,(R Z5730 u126 126)⟩,⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R u107 Z2272 107),Z3826,(R Z6888 u70 70)⟩,⟨Z1317,(R u49 Z2524 49),(R (R (R Z4747 u8 8) u72 72) u120 120),Z7246⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7626,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u113 (R u65 Z1720 65) 113),(R u124 Z2975 124),(R Z5047 u120 120)⟩,⟨Z579,Z2054,Z3375,Z6298⟩,⟨Z1003,(R u109 Z2323 109),Z3883,(R Z6949 u70 70)⟩,⟨Z1394,(R u113 Z2557 113),(R (R (R Z4791 u8 8) u72 72) u84 84),Z7414⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z7736,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,(R u107 Z1815 107),(R u124 Z3092 124),(R (R Z5341 u84 84) u90 90)⟩,⟨(R u109 Z659 109),Z2176,Z3553,Z6426⟩,⟨Z1113,(R u45 (R u43 Z2393 43) 45),(R (R Z4048 u8 8) u72 72),(R Z6999 u70 70)⟩,⟨Z1477,(R u124 Z2668 124),(R (R (R Z4827 u8 8) u72 72) u90 90),Z7444⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),Z7786,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,Z1884,(R u109 Z3151 109),(R Z5483 u86 86)⟩,⟨(R Z775 u80 80),(R u107 Z2232 107),Z3710,Z6598⟩,⟨Z1255,(R u113 Z2507 113),Z4496,Z7073⟩,⟨Z1572,Z2754,(R (R (R Z4855 u8 8) u72 72) u120 120),Z7475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7485,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u96 Z1599 96),(R (R Z2785 u86 86) u126 126),(R (R (R Z4872 u8 8) u72 72) u120 120)⟩,⟨⟨(R Z348 u72 72),Z7793,(R Z348 u72 72),(R Z348 u72 72)⟩,(R u109 Z1918 109),Z3182,(R (R Z5508 u86 86) u126 126)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u107 Z2237 107),Z3759,Z6789⟩,⟨(R Z1304 u90 90),(R u113 Z2512 113),(R Z4704 u126 126),Z7191⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7595,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1652 96),Z2852,(R (R Z4953 u86 86) u90 90)⟩,⟨(R u107 Z545 107),Z2006,(R u124 (R u96 Z3297 96) 124),(R Z5830 u126 126)⟩,⟨(R Z958 u23 23),(R u124 (R u107 Z2278 107) 124),Z3866,(R Z6932 u70 70)⟩,⟨Z1322,(R u49 Z2530 49),(R (R (R Z4771 u8 8) u72 72) u90 90),Z7257⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7696,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1756,(R u124 (R u107 Z3028 107) 124),(R Z5056 u126 126)⟩,⟨(R Z613 u80 80),Z2076,Z3488,Z6342⟩,⟨(R u87 Z1082 87),(R u109 Z2328 109),(R (R Z3984 u8 8) u72 72),(R Z6963 u70 70)⟩,⟨Z1411,(R u113 Z2602 113),(R (R (R Z4801 u8 8) u72 72) u86 86),Z7419⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7745,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1853,(R u124 Z3101 124),(R (R (R Z5413 u84 84) u120 120) u126 126)⟩,⟨(R u78 Z716 78),Z2204,Z3585,Z6442⟩,⟨(R u88 (R u87 Z1177 87) 88),(R u109 (R u107 Z2420 107) 109),(R Z4352 u86 86),(R Z7005 u70 70)⟩,⟨Z1513,(R u113 Z2708 113),(R (R (R (R Z4834 u8 8) u72 72) u90 90) u120 120),Z7452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7527,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 (R u87 Z1603 87) 96),(R Z2810 u23 23),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨(R u65 Z449 65),Z7839,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1959,Z3234,(R (R Z5643 u90 90) u120 120)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u107 Z2241 107),Z3799,Z6839⟩,⟨Z1309,(R u113 Z2517 113),(R (R (R Z4736 u8 8) u72 72) u86 86),Z7198⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7600,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 (R u88 Z1660 88) 96),(R u49 Z2902 49),(R (R Z4964 u86 86) u126 126)⟩,⟨(R u107 Z554 107),Z2043,Z3322,(R Z6050 u70 70)⟩,⟨(R Z986 u84 84),(R u109 Z2313 109),Z3875,(R Z6937 u70 70)⟩,⟨Z1326,(R u113 Z2550 113),(R (R Z4777 u8 8) u72 72),Z7292⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7704,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1775,(R u107 Z3042 107),(R (R Z5245 u90 90) u126 126)⟩,⟨Z618,(R (R Z2101 u72 72) u120 120),Z3495,Z6350⟩,⟨Z1100,(R u45 Z2335 45),(R (R Z4008 u8 8) u72 72),(R Z6970 u70 70)⟩,⟨Z1427,(R u113 Z2617 113),(R (R (R Z4806 u8 8) u72 72) u86 86),Z7434⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z7768,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,Z1873,(R u45 Z3108 45),(R (R Z5438 u86 86) u90 90)⟩,⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R u43 Z2222 43),Z3613,Z6496⟩,⟨(R u88 (R u87 Z1181 87) 88),Z2456,(R (R Z4364 u86 86) u126 126),(R Z7023 u70 70)⟩,⟨Z1517,(R u113 Z2718 113),(R (R Z4843 u8 8) u72 72),Z7457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7536,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 (R u87 Z1607 87) 96),(R Z2834 u120 120),(R (R (R Z4892 u8 8) u72 72) u126 126)⟩,⟨(R u78 Z486 78),Z1981,Z3261,(R (R Z5649 u90 90) u120 120)⟩,⟨Z906,(R u43 Z2249 43),Z3816,Z6853⟩,⟨Z1314,(R u113 Z2521 113),(R (R Z4744 u8 8) u72 72),Z7226⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7608,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 (R Z1674 u80 80) 96),(R u113 Z2937 113),Z5023⟩,⟨Z565,Z2049,Z3359,Z6118⟩,⟨Z997,(R u109 Z2317 109),Z3880,(R Z6942 u70 70)⟩,⟨Z1362,(R u113 Z2554 113),(R (R (R Z4782 u8 8) u72 72) u126 126),Z7408⟩⟩,⟨⟨⟨(R Z164 u8 8),Z7732,(R Z164 u8 8),(R Z164 u8 8)⟩,Z1781,(R u124 Z3087 124),(R Z5309 u120 120)⟩,⟨(R u109 (R u78 Z653 78) 109),(R u109 (R u107 Z2140 107) 109),Z3501,Z6416⟩,⟨Z1104,(R u109 (R u78 Z2362 78) 109),(R (R Z4032 u8 8) u72 72),(R Z6991 u70 70)⟩,⟨(R u124 Z1449 124),Z2651,(R (R (R (R Z4811 u8 8) u72 72) u86 86) u126 126),Z7441⟩⟩,⟨⟨⟨(R Z272 u14 14),Z7781,(R Z272 u14 14),(R Z272 u14 14)⟩,Z1879,(R u109 Z3145 109),(R Z5459 u86 86)⟩,⟨Z750,(R u107 Z2228 107),Z3641,Z6562⟩,⟨(R u87 Z1190 87),(R u49 Z2490 49),(R (R Z4462 u90 90) u126 126),(R Z7033 u70 70)⟩,⟨Z1528,Z2748,(R (R Z4848 u8 8) u72 72),Z7464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7586,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u87 Z1613 87),Z2845,(R (R Z4897 u8 8) u72 72)⟩,⟨(R Z509 u90 90),(R Z1992 u70 70),Z3266,(R Z5745 u126 126)⟩,⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R u124 (R u107 Z2274 107) 124),Z3829,(R Z6892 u70 70)⟩,⟨Z1318,(R u49 Z2525 49),(R (R (R Z4749 u8 8) u72 72) u126 126),Z7247⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7629,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u113 (R u65 Z1723 65) 113),(R u124 Z2986 124),(R Z5049 u126 126)⟩,⟨(R u16 Z582 16),Z2057,Z3378,Z6306⟩,⟨Z1004,(R u109 Z2324 109),Z3885,(R Z6955 u70 70)⟩,⟨Z1407,(R u113 Z2558 113),(R (R (R Z4793 u8 8) u72 72) u84 84),Z7415⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z7737,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u107 Z1819 107),(R u124 Z3093 124),(R (R Z5351 u84 84) u90 90)⟩,⟨(R u109 Z660 109),Z2178,Z3575,Z6430⟩,⟨Z1114,(R u45 (R u43 Z2394 43) 45),Z4104,(R Z7000 u70 70)⟩,⟨Z1489,(R (R Z2677 u84 84) u120 120),(R (R (R Z4829 u8 8) u72 72) u90 90),Z7445⟩⟩,⟨⟨⟨(R u87 Z340 87),Z7787,(R u87 Z340 87),(R u87 Z340 87)⟩,Z1885,(R Z3153 u126 126),(R (R Z5499 u86 86) u120 120)⟩,⟨Z776,(R u107 Z2233 107),Z3713,Z6600⟩,⟨Z1278,(R u113 Z2508 113),(R Z4506 u126 126),Z7098⟩,⟨Z1584,Z2757,(R (R (R Z4857 u8 8) u72 72) u126 126),Z7478⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13306 ok13306)
