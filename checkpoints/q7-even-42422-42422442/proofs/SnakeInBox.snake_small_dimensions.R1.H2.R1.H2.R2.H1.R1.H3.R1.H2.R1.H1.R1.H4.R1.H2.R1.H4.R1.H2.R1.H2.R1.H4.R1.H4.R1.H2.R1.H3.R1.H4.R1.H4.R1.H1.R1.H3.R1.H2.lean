import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s19963 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 900803496814116888) (lf 90119) (lf 90119)) (node (lf 31339772715033) (lf 95665833639982) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047274535) (lf 936856480001851412) (lf 7047274535) (lf 7047274535)) (lf 3506553)) (node (node (lf 12282175639) (lf 8855256897381701435422) (lf 12282175639) (lf 12282175639)) (node (lf 116561655931074) (lf 5100798010) (lf 116561655931074) (lf 116561655931074)) (node (lf 1974385) (lf 1153022671488221232) (lf 1974385) (lf 1974385)) (lf 10939269164)) (node (node (lf 31339370061863) (lf 954855485616783400) (lf 31339370061863) (lf 31339370061863)) (node (lf 12396716465226540220488) (lf 136347764326464) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 1711436585663037532) (lf 927851487487967304)) (node (node (lf 97318524477583) (lf 4295442476) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711884953) (lf 140752455188542) (lf 16711884953) (lf 16711884953)) (lf 3178821) (lf 756688304577249304))) (node (node (node (lf 11208351879) (lf 9150539907251877609496) (lf 11208351879) (lf 11208351879)) (node (lf 16711622825) (lf 954858786970566702) (lf 16711622825) (lf 16711622825)) (node (lf 132506789388489) (lf 7010555471708161441828) (lf 132506789388489) (lf 132506789388489)) (lf 3539327)) (node (node (lf 3959676955) (lf 927828389891932190) (lf 3959676955) (lf 3959676955)) (node (lf 99135164195684672269221896) (lf 8322121786) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 141303419347121) (lf 9003083065844430651448) (lf 141303419347121) (lf 141303419347121)) (lf 1008913530592428078)) (node (node (lf 101716168335525) (lf 92364077531176) (lf 101716168335525) (lf 101716168335525)) (node (lf 1745107) (lf 954876376337989708) (lf 1745107) (lf 1745107)) (lf 3252619) (lf 136350381572172)) (node (node (lf 35737416622125) (lf 8322023468) (lf 35737416622125) (lf 35737416622125)) (node (lf 778319) (lf 7674593206973476683784) (lf 778319) (lf 778319)) (lf 3440975) (lf 1116976278525018136))) (node (node (node (lf 5033517067) (lf 756691602709479454) (lf 5033517067) (lf 5033517067)) (node (lf 35738356146207) (lf 100064014319670) (lf 35738356146207) (lf 35738356146207)) (node (lf 15906726059) (lf 7010528451209908797478) (lf 15906726059) (lf 15906726059)) (lf 927848735823216664)) (node (node (lf 158336117375000) (lf 1008893184392658974) (lf 158336117375000) (lf 158336117375000)) (node (lf 99740291179273090748661770) (lf 109956263641152) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547861) (lf 8707908152260916215888) (lf 16443547861) (lf 16443547861)) (lf 100066497888310)) (node (node (lf 128654538793122) (lf 1116985074618302504) (lf 128654538793122) (lf 128654538793122)) (node (lf 974871) (lf 8456732748) (lf 974871) (lf 974871)) (lf 3162407) (lf 1117009268907638868)) (node (node (lf 11289668611578869858322) (lf 8456339500) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942183) (lf 1153022668803866632) (lf 942183) (lf 942183)) (lf 3359067) (lf 819738700165857304))) (node (node (node (lf 1712265) (lf 1008893184392396830) (lf 1712265) (lf 1712265)) (node (lf 12819218590) (lf 1080963973643862070) (lf 12819218590) (lf 12819218590)) (node (lf 1957999) (lf 7010591503803715354666) (lf 1957999) (lf 1957999)) (lf 927848736225869854)) (node (node (lf 30239724216359) (lf 9150593953745941037086) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644899552838074382) (lf 1080977167783411776) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 141303956283577) (lf 113260637044800)) (node (node (lf 61026184060967) (lf 927837185984806956) (lf 61026184060967) (lf 61026184060967)) (node (lf 5973385241) (lf 1080987064327864416) (lf 5973385241) (lf 5973385241)) (lf 3326259) (lf 10939777148)) (node (node (lf 105015777091763) (lf 136347764326444) (lf 105015777091763) (lf 105015777091763)) (node (lf 7852597349) (lf 6789140487533087719438) (lf 7852597349) (lf 7852597349)) (lf 3178857) (lf 900803493190172696)))) (node (node (node (node (lf 1204359) (lf 1080947480969445400) (lf 1204359) (lf 1204359)) (node (lf 66524816023593) (lf 9150485876150976970798) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577781927) (lf 1071984262045827092) (lf 16577781927) (lf 16577781927)) (lf 3391869)) (node (node (lf 12282224791) (lf 86865714036766) (lf 12282224791) (lf 12282224791)) (node (lf 1630279) (lf 131948912050234) (lf 1630279) (lf 1630279)) (node (lf 62129856913457) (lf 8707746005082144538672) (lf 62129856913457) (lf 62129856913457)) (lf 113262784528428)) (node (node (lf 57727112241161) (lf 92367298592808) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595529) (lf 954873077803089992) (lf 132505178595529) (lf 132505178595529)) (lf 14093884494345342271550) (lf 109962102538312)) (node (node (lf 105015105904783) (lf 123151745237036) (lf 105015105904783) (lf 105015105904783)) (node (lf 1007699) (lf 7674485120582419595272) (lf 1007699) (lf 1007699)) (lf 3375433) (lf 8264898033328603856920))) (node (node (node (lf 1122313) (lf 9150593950447406153752) (lf 1122313) (lf 1122313)) (node (lf 11584834533905444192282) (lf 1008901982499110958) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136904835670185) (lf 8560118002699601379364) (lf 136904835670185) (lf 136904835670185)) (lf 107212584615960)) (node (node (lf 86441664369572064459407374) (lf 1116979577060065310) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128106595131529) (lf 1008922871206674490) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852679219) (lf 1153029269497610302) (lf 7852679219) (lf 7852679219)) (lf 95668451377198)) (node (node (lf 128104984289445) (lf 1080956277062369320) (lf 128104984289445) (lf 128104984289445)) (node (lf 64327135043605) (lf 1008922871206674508) (lf 64327135043605) (lf 64327135043605)) (lf 3326217) (lf 13087260748)) (node (node (lf 62126769446959) (lf 954873077803057196) (lf 62126769446959) (lf 62126769446959)) (node (lf 1827023) (lf 7010528434717234380808) (lf 1827023) (lf 1827023)) (lf 3211601) (lf 783709901938868248))) (node (node (node (lf 11745222791) (lf 7822176178857304195102) (lf 11745222791) (lf 11745222791)) (node (lf 34638576148511) (lf 1008906378532094006) (lf 34638576148511) (lf 34638576148511)) (node (lf 1941613) (lf 7010591501604692099110) (lf 1941613) (lf 1941613)) (lf 1116999920173121560)) (node (node (lf 417827) (lf 86869874933790) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 1080973869248479296) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147447) (lf 1153052360450097232) (lf 8121147447) (lf 8121147447)) (lf 13086752826)) (node (node (lf 26941055131685) (lf 8265096200508301541416) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777863) (lf 1008919574550937678) (lf 1777863) (lf 1777863)) (lf 3244331) (lf 1117015863829921888)) (node (node (lf 1515699) (lf 113258154016812) (lf 1515699) (lf 1515699)) (node (lf 1990885) (lf 7674728314962298044424) (lf 1990885) (lf 1990885)) (lf 3318163) (lf 8855256894083166552088))) (node (node (node (lf 3422724115) (lf 86869874671646) (lf 3422724115) (lf 3422724115)) (node (lf 4362543153) (lf 927841587118587958) (lf 4362543153) (lf 4362543153)) (node (lf 69826572574767) (lf 1153025969620500522) (lf 69826572574767) (lf 69826572574767)) (lf 1080971123556745246)) (node (node (lf 100617059377319) (lf 1080950780309930014) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092566125265038) (lf 1008922871206674496) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445854497302812229816) (lf 123156241842240)) (node (node (lf 61026049810471) (lf 1116988373152940076) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120901705) (lf 1117024657305698416) (lf 8120901705) (lf 8120901705)) (lf 3178809) (lf 6715326495137909162008)) (node (node (lf 135802102669479) (lf 8264961095818015064110) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315693605) (lf 8781388847497343172622) (lf 7315693605) (lf 7315693605)) (lf 3375473) (lf 1008889885857677336)))) (node (node (node (node (lf 4630585349) (lf 7822347312344609701912) (lf 4630585349) (lf 4630585349)) (node (lf 11511308765289750265880) (lf 1008901980485681198) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66528037642313) (lf 7674593222366639472676) (lf 66528037642313) (lf 66528037642313)) (lf 3506557)) (node (node (lf 3825410069) (lf 954849988058759198) (lf 3825410069) (lf 3825410069)) (node (lf 13893181639) (lf 109956263641146) (lf 13893181639) (lf 13893181639)) (node (lf 13577312605488242360368) (lf 1153025970157371442) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 131952334995500)) (node (node (lf 31338833158153) (lf 8264925063722461151272) (lf 31338833158153) (lf 31338833158153)) (node (lf 16174948559) (lf 109959619117128) (lf 16174948559) (lf 16174948559)) (lf 17249009904) (lf 116553870311459)) (node (node (lf 131404458746023) (lf 8456192044) (lf 131404458746023) (lf 131404458746023)) (node (lf 137453853360330) (lf 1062924286098046984) (lf 137453853360330) (lf 137453853360330)) (lf 3244363) (lf 83566776385560))) (node (node (node (lf 13490004103) (lf 1080947481775046680) (lf 13490004103) (lf 13490004103)) (node (lf 1564735) (lf 95665968349230) (lf 1564735) (lf 1564735)) (node (lf 9150666052578913616040) (lf 8707718976887310499876) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 878301993096364056)) (node (node (lf 122058542669966) (lf 7822320294045380313118) (lf 122058542669966) (lf 122058542669966)) (node (lf 8560262138234951729288) (lf 123153624596538) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727329415253) (lf 1153051259730493502) (lf 68727329415253) (lf 68727329415253)) (lf 100066497396790)) (node (node (lf 6789194545579406164104) (lf 900812289551695912) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1098997070630109380) (lf 116556688949324) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3440927) (lf 1117005968225271886)) (node (node (lf 11215908654132681343016) (lf 109959484866604) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 141302345441489) (lf 1153014972222357512) (lf 141302345441489) (lf 141302345441489)) (lf 3391829) (lf 7600842268271616311320))) (node (node (node (lf 113811198828687) (lf 756691607272882206) (lf 113811198828687) (lf 113811198828687)) (node (lf 69823216705567) (lf 100064014368822) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129722466349) (lf 1153025969352065062) (lf 62129722466349) (lf 62129722466349)) (lf 107212585287704)) (node (node (lf 1466531) (lf 927828392979054622) (lf 1466531) (lf 1466531)) (node (lf 12249124504285601153092) (lf 113254932774976) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1117028513516142774) (lf 123158389325882)) (node (node (lf 1351106279510458404) (lf 1008898683830009896) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1826967) (lf 8855446078252865290324) (lf 1826967) (lf 1826967)) (lf 3506479) (lf 123156242088032)) (node (node (lf 2007225) (lf 116556688949292) (lf 2007225) (lf 2007225)) (node (lf 1892547) (lf 8781587002582412951560) (lf 1892547) (lf 1892547)) (lf 3473761) (lf 83567179153432))) (node (node (node (lf 1243006692703223812) (lf 8264925058224903012382) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1614019) (lf 9150593966940080570422) (lf 1614019) (lf 1614019)) (node (lf 132507192090799) (lf 8707908131370195288106) (lf 132507192090799) (lf 132507192090799)) (lf 107212987940894)) (node (node (lf 8486285992611741450374) (lf 86869875327006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412365) (lf 116556688949312) (lf 53331750412365) (lf 53331750412365)) (lf 8523849851) (lf 136352529055808)) (node (node (lf 61027123585063) (lf 100059853537324) (lf 61027123585063) (lf 61027123585063)) (node (lf 14564368585) (lf 950373879711924232) (lf 14564368585) (lf 14564368585)) (lf 3522875) (lf 711652309108768792)) (node (node (lf 9076653869361651925142) (lf 95665833590830) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638241477) (lf 8707908115977032499214) (lf 15638241477) (lf 15638241477)) (lf 3506545) (lf 83571339952152)))) (node (node (node (node (lf 1006706695) (lf 927825094444171288) (lf 1006706695) (lf 1006706695)) (node (lf 101717107875993) (lf 8265069182209072152622) (lf 101717107875993) (lf 101717107875993)) (node (lf 108807751456828358694338600) (lf 7010528450110397169700) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408255)) (node (node (lf 118759605084310) (lf 86869740568606) (lf 118759605084310) (lf 118759605084310)) (node (lf 44535120437257) (lf 109959619084346) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419363505) (lf 1153029269094957112) (lf 141303419363505) (lf 141303419363505)) (lf 107214061174830)) (node (node (lf 57728186064937) (lf 8264961092519480180776) (lf 57728186064937) (lf 57728186064937)) (node (lf 16175079633) (lf 1008916276016054344) (lf 16175079633) (lf 16175079633)) (lf 141303889133792) (lf 123156241842252)) (node (node (lf 8781442908838841073806) (lf 116553870213164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6241820749) (lf 8560027915313891016712) (lf 6241820749) (lf 6241820749)) (lf 3457357) (lf 927825091356885016))) (node (node (node (lf 13490266249) (lf 83571340443672) (lf 13490266249) (lf 13490266249)) (node (lf 69823350956091) (lf 1008906378532044854) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449960491) (lf 8560172045895129923620) (lf 7449960491) (lf 7449960491)) (lf 107212584779800)) (node (node (lf 6510092319) (lf 900806795214782494) (lf 6510092319) (lf 6510092319)) (node (lf 5302231115) (lf 131949851967546) (lf 5302231115) (lf 5302231115)) (node (lf 13724918087124272316500) (lf 8707908145663846449220) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1008906383028650038)) (node (node (lf 32438747504683) (lf 900812292907139112) (lf 32438747504683) (lf 32438747504683)) (node (lf 729159) (lf 123153758814284) (lf 729159) (lf 729159)) (lf 3178789) (lf 113260637438030)) (node (node (lf 16174686383) (lf 123151745384492) (lf 16174686383) (lf 16174686383)) (node (lf 1153045214564909264) (lf 1153018270757289992) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3359063) (lf 783709906368053272))) (node (node (node (lf 11879440521) (lf 900806791724892190) (lf 11879440521) (lf 11879440521)) (node (lf 69823216607263) (lf 900819989488533558) (lf 69823216607263) (lf 69823216607263)) (node (lf 131957302051044) (lf 8781695105466144456742) (lf 131957302051044) (lf 131957302051044)) (lf 89620801388574)) (node (node (lf 10773348921001831055364) (lf 9150539910550412492830) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465414) (lf 136347495530560) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13872496543863466164280) (lf 13087260730)) (node (node (lf 34637904994347) (lf 95661404307500) (lf 34637904994347) (lf 34637904994347)) (node (lf 1777753) (lf 1080980467123880020) (lf 1777753) (lf 1777753)) (lf 3162419) (lf 131954482577520)) (node (node (lf 34638441930803) (lf 123153758814252) (lf 34638441930803) (lf 34638441930803)) (node (lf 1925283) (lf 8781695088973470040072) (lf 1925283) (lf 1925283)) (lf 3162467) (lf 1080947480969297944))) (node (node (node (lf 3691241495) (lf 819741997895434270) (lf 3691241495) (lf 3691241495)) (node (lf 46734412161093) (lf 1080963974449463350) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080995317913796782) (lf 7231952435987167510576) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1116985077504344104)) (node (node (lf 26940786663461) (lf 92363272060968) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 123153758814272) (lf 53331750395977) (lf 53331750395977)) (lf 14020088513050675347548) (lf 13087244352)) (node (node (lf 91277957943850287122169870) (lf 1080963973643681836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16711950553) (lf 1071972720797663268) (lf 16711950553) (lf 16711950553)) (lf 3440961) (lf 9150296712871999160344)) (node (node (lf 1515577) (lf 954858784151830574) (lf 1515577) (lf 1515577)) (node (lf 16443547845) (lf 936849882931986452) (lf 16443547845) (lf 16443547845)) (lf 3408249) (lf 8265042148516679974936))))) (node (node (node (node (node (lf 155655) (lf 927825091357147160) (lf 155655) (lf 155655)) (node (lf 66524279136297) (lf 95665967857710) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449927719) (lf 1062957271447273492) (lf 7449927719) (lf 7449927719)) (lf 3187075)) (node (node (lf 10671546515) (lf 9150404802561591132190) (lf 10671546515) (lf 10671546515)) (node (lf 125357748953282) (lf 113254932676666) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129856946257) (lf 7231979457584931782704) (lf 62129856946257) (lf 62129856946257)) (lf 4496818220)) (node (node (lf 26940786663433) (lf 1008898681950535720) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078771784) (lf 136347898544192) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 14093884496544902529118) (lf 1008916280780783688)) (node (node (lf 105015240155279) (lf 109955995090988) (lf 105015240155279) (lf 105015240155279)) (node (lf 761931) (lf 1071984268823871592) (lf 761931) (lf 761931)) (lf 3195205) (lf 7379454317788934766616))) (node (node (node (lf 11208417415) (lf 954846692208443416) (lf 11208417415) (lf 11208417415)) (node (lf 16711622809) (lf 8855446057362144362542) (lf 16711622809) (lf 16711622809)) (node (lf 136905372803273) (lf 8560081973902582349860) (lf 136905372803273) (lf 136905372803273)) (lf 878288798956634136)) (node (node (lf 3959644179) (lf 954849988058808350) (lf 3959644179) (lf 3959644179)) (node (lf 99135754527527676485877768) (lf 8456339514) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 141303419314353) (lf 7674728344649111994430) (lf 141303419314353) (lf 141303419314353)) (lf 1080971124630487086)) (node (node (lf 128104447402149) (lf 927833887450071080) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728707) (lf 1080977167783411788) (lf 1728707) (lf 1728707)) (lf 3293443) (lf 136352529055820)) (node (node (lf 62125695688749) (lf 8456241196) (lf 62125695688749) (lf 62125695688749)) (node (lf 1040479) (lf 8560036922513145774088) (lf 1040479) (lf 1040479)) (lf 3457359) (lf 83571205570584))) (node (node (node (lf 1171471) (lf 756691603112132638) (lf 1171471) (lf 1171471)) (node (lf 69823350956079) (lf 100060658925622) (lf 69823350956079) (lf 69823350956079)) (node (lf 16040943787) (lf 6789194543922755797030) (lf 16040943787) (lf 16040943787)) (lf 1008913529116033048)) (node (node (lf 303139) (lf 1080950779504328734) (lf 303139) (lf 303139)) (node (lf 128656686538946) (lf 927851479636181056) (lf 128656686538946) (lf 128656686538946)) (node (lf 2023543) (lf 8781695128555888640080) (lf 2023543) (lf 2023543)) (lf 107214598537270)) (node (node (lf 128654538793122) (lf 92367298854952) (lf 128654538793122) (lf 128654538793122)) (node (lf 103367511432038938879508502) (lf 8855392031758801862734) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3211559) (lf 116559172321364)) (node (node (lf 11289920813158002606098) (lf 1008919572671741996) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 106994141370981130044981282) (lf 7674701293364533772296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391835) (lf 7600878297068635340824))) (node (node (node (lf 1712305) (lf 1080950779504066590) (lf 1712305) (lf 1712305)) (node (lf 105015575691422) (lf 100063880249398) (lf 105015575691422) (lf 105015575691422)) (node (lf 62129856929871) (lf 1153022671085568042) (lf 62129856929871) (lf 62129856929871)) (lf 954870333990141982)) (node (node (lf 88858040197222780681601030) (lf 1008893186271871006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125297862) (lf 1117005965339246656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303956185273) (lf 113262784528448)) (node (node (lf 61027123601455) (lf 954858784151683116) (lf 61027123601455) (lf 61027123601455)) (node (lf 6510288969) (lf 1117015861212676192) (lf 6510288969) (lf 6510288969)) (lf 3359031) (lf 13087260796)) (node (node (lf 105015777091751) (lf 136347898544172) (lf 105015777091751) (lf 105015777091751)) (node (lf 7047258149) (lf 7010501416418004992014) (lf 7047258149) (lf 7047258149)) (lf 3178861) (lf 83567984508952)))) (node (node (node (node (lf 1597575) (lf 1116976278525280280) (lf 1597575) (lf 1597575)) (node (lf 66524816023577) (lf 900815591307804718) (lf 66524816023577) (lf 66524816023577)) (node (lf 15503777959) (lf 140753326931988) (lf 15503777959) (lf 15503777959)) (lf 3416479)) (node (node (lf 12282159239) (lf 900806791725006878) (lf 12282159239) (lf 12282159239)) (node (lf 5302198343) (lf 136347495432250) (lf 5302198343) (lf 5302198343)) (node (lf 62129722695761) (lf 1153029268558086192) (lf 62129722695761) (lf 62129722695761)) (lf 116559171977260)) (node (node (lf 31339370061861) (lf 92367432810536) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027448521) (lf 1080973869248512072) (lf 14027448521) (lf 14027448521)) (lf 115457101795695841518534718) (lf 109962102554696)) (node (node (lf 131404458746027) (lf 131948912001068) (lf 131404458746027) (lf 131404458746027)) (node (lf 1007691) (lf 8559928836122088685576) (lf 1007691) (lf 1007691)) (lf 3408201) (lf 9150341748868272947224))) (node (node (node (lf 40134926082057) (lf 1008889887736987672) (lf 40134926082057) (lf 40134926082057)) (node (lf 11585104751532957909034) (lf 1080959576537169966) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9150666052579048063144) (lf 8781478931584518651940) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 783715955561054232)) (node (node (lf 105014031999119) (lf 86869740617758) (lf 105014031999119) (lf 105014031999119)) (node (lf 8560262142083443769540) (lf 116556688949306) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2007157) (lf 8707908142365311565886) (lf 2007157) (lf 2007157)) (lf 107214061666350)) (node (node (lf 128105521160357) (lf 1116985074618204200) (lf 128105521160357) (lf 128105521160357)) (node (lf 102762974726248130400632900) (lf 1080980466318344268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178773) (lf 954876383787122766)) (node (node (lf 35737416605737) (lf 1008916274136809516) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826975) (lf 7674611221371986198536) (lf 1826975) (lf 1826975)) (lf 3244369) (lf 783709902341521432))) (node (node (node (lf 11745353871) (lf 8264898036627138740254) (lf 11745353871) (lf 11745353871)) (node (lf 69823216705591) (lf 1080963973643763766) (lf 69823216705591) (lf 69823216705591)) (node (lf 68726792478765) (lf 7674674288259443916838) (lf 68726792478765) (lf 68726792478765)) (lf 89620399226904)) (node (node (lf 1351843) (lf 7822347315643144585246) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947140) (lf 1117002666804314176) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523800631) (lf 8781713156148537688168) (lf 8523800631) (lf 8523800631)) (lf 109964249595962)) (node (node (lf 59926672416811) (lf 9150539916047970631720) (lf 59926672416811) (lf 59926672416811)) (node (lf 2023641) (lf 1008919574685155406) (lf 2023641) (lf 2023641)) (lf 3391789) (lf 1117015865977405536)) (node (node (lf 1466533) (lf 1008922871206674476) (lf 1466533) (lf 1466533)) (node (lf 1876163) (lf 8707745983091911983112) (lf 1876163) (lf 1876163)) (lf 3375457) (lf 9150404799263056248856))) (node (node (node (lf 115460667523219) (lf 783713200876404766) (lf 115460667523219) (lf 115460667523219)) (node (lf 1441187619047669808) (lf 8265096208204882935862) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 62129856700463) (lf 7674728333653995716650) (lf 62129856700463) (lf 62129856700463)) (lf 1116999920575774750)) (node (node (lf 100617059360903) (lf 1080950780444147742) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 1080980466318344256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9187586568371679461560) (lf 123158389325888)) (node (node (lf 34637770743823) (lf 95665833492524) (lf 34637770743823) (lf 34637770743823)) (node (lf 5973286937) (lf 1117024657439916144) (lf 5973286937) (lf 5973286937)) (lf 3359035) (lf 711652307900809240)) (node (node (lf 105015642841255) (lf 9150404811357684154414) (lf 105015642841255) (lf 105015642841255)) (node (lf 7852564549) (lf 8560054940210190172174) (lf 7852564549) (lf 7852564549)) (lf 3441009) (lf 1080947480969347096)))) (node (node (node (node (lf 2483200005) (lf 8265069170114444247064) (lf 2483200005) (lf 2483200005)) (node (lf 12416639145) (lf 1116988373153185838) (lf 12416639145) (lf 12416639145)) (node (lf 66528037642281) (lf 8560036937906308562980) (lf 66528037642281) (lf 66528037642281)) (lf 3539325)) (node (node (lf 3825410057) (lf 1008893184392511518) (lf 3825410057) (lf 3825410057)) (node (lf 13490512007) (lf 927851479636181050) (lf 13490512007) (lf 13490512007)) (node (lf 13577312604388730732592) (lf 8707718987882426777656) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 10939760684)) (node (node (lf 57728185999397) (lf 9150368779262130241576) (lf 57728185999397) (lf 57728185999397)) (node (lf 132506252353737) (lf 8855365006862502707272) (lf 132506252353737) (lf 132506252353737)) (lf 17249009888) (lf 116559171977292)) (node (node (lf 131403384938639) (lf 109955995140140) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510321749) (lf 6125057697579801018376) (lf 6510321749) (lf 6510321749)) (lf 3375437) (lf 83567179038744))) (node (node (node (lf 110511187370119) (lf 1080947481909264408) (lf 110511187370119) (lf 110511187370119)) (node (lf 35738356244535) (lf 100059853570102) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925227) (lf 8781505953182282924068) (lf 1925227) (lf 1925227)) (lf 89620398686232)) (node (node (lf 999903581552427150) (lf 8265042151815214858270) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8560262142083443769480) (lf 123153758814266) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727597867093) (lf 1153055657777070142) (lf 68727597867093) (lf 68727597867093)) (lf 107214598045750)) (node (node (lf 8560118009301034123428) (lf 7822320299542938452008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118761551708356) (lf 1080987063388209228) (lf 118761551708356) (lf 118761551708356)) (lf 3211553) (lf 1117005970372755534)) (node (node (lf 91882494649641645491191848) (lf 109959619084332) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123709958062288) (lf 7674638242969750470664) (lf 123709958062288) (lf 123709958062288)) (lf 3424597) (lf 8264925054926368129048))) (node (node (node (lf 1171593) (lf 783713199668428830) (lf 1171593) (lf 1171593)) (node (lf 34638307647519) (lf 7600959378354602573878) (lf 34638307647519) (lf 34638307647519)) (node (lf 68726792233005) (lf 7674728331454972461094) (lf 68726792233005) (lf 68726792233005)) (lf 878297595452440606)) (node (node (lf 1351717) (lf 927828393113272350) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802504260) (lf 116553870311488) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 2039929) (lf 131954482479162)) (node (node (lf 1351139265060642858) (lf 1008898683964227624) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 1630359) (lf 9150593983432754987092) (lf 1630359) (lf 1630359)) (lf 3178801) (lf 123158389571680)) (node (node (lf 2007205) (lf 1080987063388209196) (lf 2007205) (lf 2007205)) (node (lf 1892515) (lf 9002947931467330224136) (lf 1892515) (lf 1892515)) (lf 3490145) (lf 83567984459800))) (node (node (node (lf 1237015) (lf 9150368773764572102686) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 1008906380411404342) (lf 1630403) (lf 1630403)) (node (lf 132507192058031) (lf 8781695107665167712298) (lf 132507192058031) (lf 132507192058031)) (lf 92369916002344)) (node (node (lf 8486322021408760414342) (lf 783718697226567720) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434573) (lf 1080987063388209216) (lf 62127843434573) (lf 62127843434573)) (lf 8389615675) (lf 8322023459)) (node (node (lf 61026049777679) (lf 900819985864507436) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711885013) (lf 1004417075240370184) (lf 16711885013) (lf 16711885013)) (lf 3350935) (lf 7600770210677578252312)) (node (node (lf 9076626847213796245654) (lf 900815587818078254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15638241445) (lf 8781695092272004923406) (lf 15638241445) (lf 15638241445)) (lf 3178869) (lf 900803493458673688)))) (node (node (node (node (lf 2617368583) (lf 927825094578389016) (lf 2617368583) (lf 2617368583)) (node (lf 136901614297257) (lf 927837189072076846) (lf 136901614297257) (lf 136901614297257)) (node (lf 108807751488355205487591464) (lf 7674611236765148987428) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3441023)) (node (node (lf 972878684850667656) (lf 86869874786334) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 57729259970569) (lf 113254932774970) (lf 57729259970569) (lf 57729259970569)) (node (lf 141303419347177) (lf 8781587028970692018232) (lf 141303419347177) (lf 141303419347177)) (lf 900827139535339566)) (node (node (lf 57727649128457) (lf 1008898681950650408) (lf 57727649128457) (lf 57727649128457)) (node (lf 1080987069898670280) (lf 1008916276150272072) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3162371) (lf 123158389325900)) (node (node (lf 8781505959783715651726) (lf 123151745286188) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8389369941) (lf 8781388844198808289288) (lf 8389369941) (lf 8389369941)) (lf 3490125) (lf 954846689523761176))) (node (node (node (lf 110512261243017) (lf 756691601769955358) (lf 110512261243017) (lf 110512261243017)) (node (lf 35738356211759) (lf 1080963973643714614) (lf 35738356211759) (lf 35738356211759)) (node (lf 16040960235) (lf 8560226089090658467876) (lf 16040960235) (lf 16040960235)) (lf 89620398833688)) (node (node (lf 6510092313) (lf 900806795349000222) (lf 6510092313) (lf 6510092313)) (node (lf 7181279307) (lf 136347764326458) (lf 7181279307) (lf 7181279307)) (node (lf 16712114419) (lf 8781695121958818873412) (lf 16712114419) (lf 16712114419)) (lf 1008913531129298998)) (node (node (lf 90068884532267570048622626) (lf 954855485617045544) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 974937) (lf 131949851967564) (lf 974937) (lf 974937)) (lf 3195173) (lf 113262784921678)) (node (node (lf 16174686377) (lf 131948912148524) (lf 16174686377) (lf 16174686377)) (node (lf 843877) (lf 7674647250169005228040) (lf 843877) (lf 843877)) (lf 3408215) (lf 783709906502271000))) (node (node (node (lf 14026924169) (lf 86866519228446) (lf 14026924169) (lf 14026924169)) (node (lf 105015642808479) (lf 927841584031563830) (lf 105015642808479) (lf 105015642808479)) (node (lf 16108069098) (lf 6789194546121779052586) (lf 16108069098) (lf 16108069098)) (lf 107212987432990)) (node (node (lf 10773348923200854310916) (lf 954849990743326750) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100948774286038799349235726) (lf 8322121792) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13872496543863466033208) (lf 109964249595968)) (node (node (lf 26941189349391) (lf 95661806960684) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510288981) (lf 1080980467258097748) (lf 6510288981) (lf 6510288981)) (lf 3195187) (lf 136350381604984)) (node (node (lf 31339772796967) (lf 1117024657037197356) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990851) (lf 1153051256106614792) (lf 1990851) (lf 1990851)) (lf 3228003) (lf 1116976278525132824))) (node (node (node (lf 10268893331) (lf 7379517371482252951582) (lf 10268893331) (lf 10268893331)) (node (lf 55530505183301) (lf 1080963974583681078) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080995317913600174) (lf 8560118009296671146032) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1116999921246863400)) (node (node (lf 31338833174565) (lf 900812289283031080) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843418185) (lf 1117024657037197376) (lf 62127843418185) (lf 62127843418185)) (lf 1711436586065756268) (lf 10939777088)) (node (node (lf 97318524510375) (lf 1116992771199516716) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101272217) (lf 1062950674377629752) (lf 15101272217) (lf 15101272217)) (lf 3506497) (lf 711652312329994264)) (node (node (lf 35737953558569) (lf 1008901980485582894) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443547813) (lf 1062950674377408532) (lf 16443547813) (lf 16443547813)) (lf 3424633) (lf 8855337958876459368472))))) (node (node (node (node (node (lf 548875) (lf 954846689524023320) (lf 548875) (lf 548875)) (node (lf 66524279136281) (lf 7600959373956556062766) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638257831) (lf 1044949469739221012) (lf 15638257831) (lf 15638257831)) (lf 3219847)) (node (node (lf 12282159251) (lf 819742001921966110) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276696404162) (lf 116553870213178) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129856946225) (lf 8707718983484380266544) (lf 62129856946225) (lf 62129856946225)) (lf 13086752812)) (node (node (lf 57727649128487) (lf 1080956277062205480) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396716473473078755400) (lf 8456732736) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 14093884496544902398014) (lf 1117002669690388552)) (node (node (lf 105015105904807) (lf 5100748844) (lf 105015105904807) (lf 105015105904807)) (node (lf 1007709) (lf 6272532570977943535624) (lf 1007709) (lf 1007709)) (lf 3227973) (lf 756688305382555672))) (node (node (node (lf 13356032135) (lf 954846692342661144) (lf 13356032135) (lf 13356032135)) (node (lf 1116994424628641944) (lf 9150593962542034059310) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 136905372803241) (lf 1153018272636338212) (lf 136905372803241) (lf 136905372803241)) (lf 878294296514854936)) (node (node (lf 1302559) (lf 1008893184392560670) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 954876376337989690) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 141303419117745) (lf 8560172060188781084734) (lf 141303419117745) (lf 141303419117745)) (lf 1116988376039227438)) (node (node (lf 128104984289447) (lf 954855485616947240) (lf 128104984289447) (lf 128104984289447)) (node (lf 1728659) (lf 113258019799116) (lf 1728659) (lf 1728659)) (lf 3350935) (lf 10939760716)) (node (node (lf 35737416622121) (lf 109956263641132) (lf 35737416622121) (lf 35737416622121)) (node (lf 778271) (lf 8781397851398063046664) (lf 778271) (lf 778271)) (lf 3490127) (lf 83571339788312))) (node (node (node (lf 43433863667727) (lf 7379454321087469649950) (lf 43433863667727) (lf 43433863667727)) (node (lf 69823350956063) (lf 927841584031465526) (lf 69823350956063) (lf 69823350956063)) (node (lf 16846250155) (lf 8560081975002093977638) (lf 16846250155) (lf 16846250155)) (lf 1080953530968047640)) (node (node (lf 319523) (lf 1116979577060163614) (lf 319523) (lf 319523)) (node (lf 44535388921925) (lf 954873077803057216) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147507) (lf 1153051260938453072) (lf 8121147507) (lf 8121147507)) (lf 107214598553654)) (node (node (lf 15704875170) (lf 92367433072680) (lf 15704875170) (lf 15704875170)) (node (lf 1777875) (lf 954876379156611150) (lf 1777875) (lf 1777875)) (lf 3162411) (lf 116561319805012)) (node (node (lf 12282388627) (lf 1117005965339246636) (lf 12282388627) (lf 12282388627)) (node (lf 1892581) (lf 8707718961494147710984) (lf 1892581) (lf 1892581)) (lf 3440987) (lf 7822239225953552613400))) (node (node (node (lf 14027202697) (lf 1116979577059901470) (lf 14027202697) (lf 14027202697)) (node (lf 35738356228145) (lf 100064014467126) (lf 35738356228145) (lf 35738356228145)) (node (lf 62129856897103) (lf 7674701312056231444522) (lf 62129856897103) (lf 62129856897103)) (lf 1008895937332641822)) (node (node (lf 88859811120685952419553314) (lf 1008893186406088734) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8191291231262545068174) (lf 113258019799104) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303956054201) (lf 116561319460928)) (node (node (lf 34637770743847) (lf 1008901980485435436) (lf 34637770743847) (lf 34637770743847)) (node (lf 8120967257) (lf 1117015861346893920) (lf 8120967257) (lf 8120967257)) (lf 3408183) (lf 711652306961285144)) (node (node (lf 135802505339063) (lf 8456732716) (lf 135802505339063) (lf 135802505339063)) (node (lf 7852630117) (lf 7674584203072756809742) (lf 7852630117) (lf 7852630117)) (lf 3162479) (lf 927825091357048856)))) (node (node (node (node (lf 1597587) (lf 83571205832728) (lf 1597587) (lf 1597587)) (node (lf 66524279021593) (lf 900815591442022446) (lf 66524279021593) (lf 66524279021593)) (node (lf 1908841) (lf 6494001601647080685604) (lf 1908841) (lf 1908841)) (lf 3441021)) (node (node (lf 1253401) (lf 86866519343134) (lf 1253401) (lf 1253401)) (node (lf 6912811079) (lf 8322023482) (lf 6912811079) (lf 6912811079)) (node (lf 62129722695729) (lf 1153049059767681072) (lf 62129722695729) (lf 62129722695729)) (lf 123156241842220)) (node (node (lf 26940786647049) (lf 783718698434543656) (lf 26940786647049) (lf 26940786647049)) (node (lf 132506252353743) (lf 1117002666804346952) (lf 132506252353743) (lf 132506252353743)) (lf 141303956250849) (lf 109964250038344)) (node (node (lf 131403384971407) (lf 136347495383084) (lf 131403384971407) (lf 131403384971407)) (node (lf 1007643) (lf 8781289765007005958152) (lf 1007643) (lf 1007643)) (lf 3424585) (lf 783709901133545496))) (node (node (node (lf 9740205143286557491204) (lf 1008889887871205400) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11585104751532957909018) (lf 1116988373421981742) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9150634525732254580904) (lf 1153022670682914852) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 878297595049787416)) (node (node (lf 122056462221454) (lf 86869874835486) (lf 122056462221454) (lf 122056462221454)) (node (lf 7969930299079227113608) (lf 1080987063388209210) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727597867123) (lf 8781695118660283990078) (lf 68727597867123) (lf 68727597867123)) (lf 107214061682734)) (node (node (lf 128104447385737) (lf 92367298756648) (lf 128104447385737) (lf 128104447385737)) (node (lf 102762089264516544363790356) (lf 1117009263874179148) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3277077) (lf 1008919579315667022)) (node (node (lf 62126769446957) (lf 1080973869248479276) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843297) (lf 8560054936911655288840) (lf 1843297) (lf 1843297)) (lf 3260753) (lf 7379481339386699038744))) (node (node (node (lf 13892837519) (lf 9150341752166807830558) (lf 13892837519) (lf 13892837519)) (node (lf 34638576082975) (lf 1116992771199598646) (lf 34638576082975) (lf 34638576082975)) (node (lf 68727060930637) (lf 8560118003799113007142) (lf 68727060930637) (lf 68727060930637)) (lf 107212585271320)) (node (node (lf 1368227) (lf 8265069173412979130398) (lf 1368227) (lf 1368227)) (node (lf 12249052440094493458500) (lf 109959484866624) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16712130791) (lf 1153051262549065832) (lf 16712130791) (lf 16712130791)) (lf 13086851130)) (node (node (lf 59926403964965) (lf 8855446054063609479208) (lf 59926403964965) (lf 59926403964965)) (node (lf 1777815) (lf 1117005965608026190) (lf 1777815) (lf 1777815)) (lf 3359023) (lf 123156242071648)) (node (node (lf 2007219) (lf 1080980466318344236) (lf 2007219) (lf 2007219)) (node (lf 1876131) (lf 8560226073697495678984) (lf 1876131) (lf 1876131)) (lf 3408225) (lf 819738703387082776))) (node (node (node (lf 46730922074131) (lf 7379481342685233922078) (lf 46730922074131) (lf 46730922074131)) (node (lf 565315) (lf 8855392018564662329398) (lf 565315) (lf 565315)) (node (lf 69826438094895) (lf 8560172049193664806954) (lf 69826438094895) (lf 69826438094895)) (lf 89620801880094)) (node (node (lf 6715398561535624495238) (lf 1116979577328959518) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1712209) (lf 1117009263874179136) (lf 1712209) (lf 1712209)) (lf 9445854497302006923448) (lf 131952334995520)) (node (node (lf 61027123585067) (lf 95665967710252) (lf 61027123585067) (lf 61027123585067)) (node (lf 8120901657) (lf 131949852065904) (lf 8120901657) (lf 8120901657)) (lf 3391803) (lf 711652308303462424)) (node (node (lf 7010591510958326464662) (lf 95661807058990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564517) (lf 8560172033800502018062) (lf 7852564517) (lf 7852564517)) (lf 3457393) (lf 1116976278525181976)))) (node (node (node (node (lf 4630683653) (lf 8855364980474223640600) (lf 4630683653) (lf 4630683653)) (node (lf 12416639129) (lf 95665967956014) (lf 12416639129) (lf 12416639129)) (node (lf 62129453998121) (lf 8781397866791225835556) (lf 62129453998121) (lf 62129453998121)) (lf 3359103)) (node (node (lf 101165338640520) (lf 1080950779504181278) (lf 101165338640520) (lf 101165338640520)) (node (lf 13893165191) (lf 1008916274136809530) (lf 13893165191) (lf 13893165191)) (node (lf 141303419363565) (lf 1153025970560024632) (lf 141303419363565) (lf 141303419363565)) (lf 13087244332)) (node (node (lf 57727112224777) (lf 819747495453573160) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101206729) (lf 8265096218100487585864) (lf 15101206729) (lf 15101206729)) (lf 17248944352) (lf 116553870311491)) (node (node (lf 131404458745999) (lf 5100797996) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510321741) (lf 6493992579054663139336) (lf 6510321741) (lf 6510321741)) (lf 3391821) (lf 900803493190008856))) (node (node (node (lf 11342651529) (lf 1116976278794076184) (lf 11342651529) (lf 11342651529)) (node (lf 35738356244527) (lf 900819985864540214) (lf 35738356244527) (lf 35738356244527)) (node (lf 7315742795) (lf 1153025969217847332) (lf 7315742795) (lf 7315742795)) (lf 107212584730648)) (node (node (lf 4362330137) (lf 8855337962174994251806) (lf 4362330137) (lf 4362330137)) (node (lf 8560262142083443753096) (lf 1117024657037197370) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528306045013) (lf 8560226106682844512324) (lf 66528306045013) (lf 66528306045013)) (lf 107214598144054)) (node (node (lf 8560081976655523119240) (lf 9150485872852442087464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 134154915848402) (lf 1117015860944044108) (lf 134154915848402) (lf 134154915848402)) (lf 3277089) (lf 113260637421646)) (node (node (lf 11879702697) (lf 113254932774956) (lf 11879702697) (lf 11879702697)) (node (lf 140752589668568) (lf 8560081958509419560968) (lf 140752589668568) (lf 140752589668568)) (lf 3473749) (lf 8855220865286147522584))) (node (node (node (lf 1450127) (lf 819741997224263710) (lf 1450127) (lf 1450127)) (node (lf 69823216672815) (lf 8855337975369133785142) (lf 69823216672815) (lf 69823216672815)) (node (lf 110016382146554406048989228) (lf 8560226090190170095654) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 89620801339422)) (node (node (lf 10773096719422698307588) (lf 8265096195010743402526) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 61028331806735) (lf 123151745384512) (lf 61028331806735) (lf 61028331806735)) (lf 66528306077753) (lf 136352529055802)) (node (node (lf 1433647) (lf 9150666016837537234984) (lf 1433647) (lf 1433647)) (node (lf 2023575) (lf 1008922873085821012) (lf 2023575) (lf 2023575)) (lf 3211569) (lf 1117024662070427760)) (node (node (lf 134152768077988) (lf 1117015860944044076) (lf 134152768077988) (lf 134152768077988)) (node (lf 1990891) (lf 1153035862943596552) (lf 1990891) (lf 1990891)) (lf 3514795) (lf 927825091356999704))) (node (node (node (lf 2080579607) (lf 783713204902936606) (lf 2080579607) (lf 2080579607)) (node (lf 1663171) (lf 1008906380545622070) (lf 1663171) (lf 1663171)) (node (lf 132507191861423) (lf 1153052357899960362) (lf 132507191861423) (lf 132507191861423)) (lf 1008898686447255592)) (node (node (lf 8486322024707295297670) (lf 819747494782402600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 1117015860944044096) (lf 53331750412361) (lf 53331750412361)) (lf 8523833403) (lf 10939760704)) (node (node (lf 61027123585039) (lf 927841584031383596) (lf 61027123585039) (lf 61027123585039)) (node (lf 14564368537) (lf 950349690858405902) (lf 14564368537) (lf 14564368537)) (lf 3375425) (lf 8264852997332330070040)) (node (node (lf 9076653869361651826838) (lf 95662612414510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906676933) (lf 9003056021156922195982) (lf 15906676933) (lf 15906676933)) (lf 3252619) (lf 7600959361861928157208)))) (node (node (node (node (lf 9597689991) (lf 8265096191712208519192) (lf 9597689991) (lf 9597689991)) (node (lf 136901614297241) (lf 8855392014166615818286) (lf 136901614297241) (lf 136901614297241)) (node (lf 108807751488355205353373736) (lf 8781415881189735350308) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473791)) (node (node (lf 972878684850667656) (lf 900806791725056030) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 57729796874249) (lf 116553870311482) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057856689) (lf 8781695115361749106744) (lf 132507057856689) (lf 132507057856689)) (lf 107214061273134)) (node (node (lf 57728185999369) (lf 1080956277062320168) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 1080973870188331080) (lf 1728595) (lf 1728595)) (lf 3187075) (lf 131952334995532)) (node (node (lf 8781505959783715618958) (lf 131948912050220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8389369933) (lf 1153011673687425032) (lf 8389369933) (lf 8389369933)) (lf 3359055) (lf 1008889885857513496))) (node (node (node (lf 900812294652502150) (lf 6420223629252828135454) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35738356211743) (lf 1116992771199549494) (lf 35738356211743) (lf 35738356211743)) (node (lf 16846266603) (lf 8781587017975575740452) (lf 16846266603) (lf 16846266603)) (lf 107212584878104)) (node (node (lf 158333969612824) (lf 927828389892030494) (lf 158333969612824) (lf 158333969612824)) (node (lf 5167996939) (lf 136347898544186) (lf 5167996939) (lf 5167996939)) (node (lf 16712114405) (lf 1153049061109858372) (lf 16712114405) (lf 16712114405)) (lf 1080963977066709046)) (node (node (lf 90068884478223274941366282) (lf 1008898681950797864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 974931) (lf 136347764326476) (lf 974931) (lf 974931)) (lf 3227941) (lf 1008922877850550356)) (node (node (lf 131953275027624) (lf 136347495530540) (lf 131953275027624) (lf 131953275027624)) (node (lf 876645) (lf 7674674271766769500168) (lf 876645) (lf 876645)) (lf 3424599) (lf 819738698957897752))) (node (node (node (lf 14027202703) (lf 927828389891768350) (lf 14027202703) (lf 14027202703)) (node (lf 12819284142) (lf 954863182198439990) (lf 12819284142) (lf 12819284142)) (node (lf 15906717924) (lf 7010555475006696325162) (lf 15906717924) (lf 15906717924)) (lf 900827138461597726)) (node (node (lf 15369314469) (lf 954849990877544478) (lf 15369314469) (lf 15369314469)) (node (lf 100949364644900102929465358) (lf 8456339520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13872496543862660726840) (lf 10939367488)) (node (node (lf 61026184060971) (lf 900815587817930796) (lf 61026184060971) (lf 61026184060971)) (node (lf 5973385289) (lf 9150666047623862812768) (lf 5973385289) (lf 5973385289)) (lf 3227955) (lf 136350381621368)) (node (node (lf 34638441930791) (lf 131949717749804) (lf 34638441930791) (lf 34638441930791)) (node (lf 8929278100447367282850) (lf 6125057700878335901710) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309923) (lf 83571205685272))) (node (node (node (lf 10671562903) (lf 7822239229252087496734) (lf 10671562903) (lf 10671562903)) (node (lf 97926681079912863791333380) (lf 1116992771602710582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080995317645164718) (lf 8707691961886615994416) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 107214597963820)) (node (node (lf 22542605918217) (lf 92364077367336) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192781) (lf 131949717749824) (lf 62128917192781) (lf 62128917192781)) (lf 1711436586065756252) (lf 13087260736)) (node (node (lf 105015240155307) (lf 100063880069164) (lf 105015240155307) (lf 105015240155307)) (node (lf 16711885001) (lf 140751649833016) (lf 16711885001) (lf 16711885001)) (lf 3522881) (lf 711652312464211992)) (node (node (lf 35737953558553) (lf 1080959575597252654) (lf 35737953558553) (lf 35737953558553)) (node (lf 15369543845) (lf 1062953972912341012) (lf 15369543845) (lf 15369543845)) (lf 3449251) (lf 9150485864056349065240))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857775640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737953443865) (lf 7822320302841473335342) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040911015) (lf 140751447654420) (lf 16040911015) (lf 16040911015)) (lf 3375485)) (node (node (lf 10671546503) (lf 819742002056183838) (lf 10671546503) (lf 10671546503)) (node (lf 125358554259650) (lf 123151745286202) (lf 125358554259650) (lf 125358554259650)) (node (lf 62129856913489) (lf 1153025970023153712) (lf 62129856913489) (lf 62129856913489)) (lf 10939367468)) (node (node (lf 57728185999399) (lf 1116985074618040360) (lf 57728185999399) (lf 57728185999399)) (node (lf 123709085573321) (lf 927851479636213832) (lf 123709085573321) (lf 123709085573321)) (lf 14093884496544365527102) (lf 1117002671837872200)) (node (node (lf 131403384971431) (lf 113254932627500) (lf 131403384971431) (lf 131403384971431)) (node (lf 680011) (lf 7010402333927667777544) (lf 680011) (lf 680011)) (lf 3342661) (lf 7822176175558769311768))) (node (node (node (lf 7305658333200028598407) (lf 8855446045267516456984) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638576115755) (lf 1008901982364893230) (lf 34638576115755) (lf 34638576115755)) (node (lf 132506789159081) (lf 7674674287159932289060) (lf 132506789159081) (lf 132506789159081)) (lf 89620398571544)) (node (node (lf 4228112399) (lf 1080950779504230430) (lf 4228112399) (lf 4228112399)) (node (lf 114912455598217) (lf 113258019799098) (lf 114912455598217) (lf 114912455598217)) (node (lf 8892402629997261095088) (lf 8707746012778725933118) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 1116999921649516590)) (node (node (lf 128104447402121) (lf 1008898681950699560) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 113258154016844) (lf 1744981) (lf 1744981)) (lf 3514795) (lf 10939777100)) (node (node (lf 62125695688745) (lf 927851479636181036) (lf 62125695688745) (lf 62125695688745)) (node (lf 1843423) (lf 1153012773199069192) (lf 1843423) (lf 1843423)) (lf 3178833) (lf 6715398552731947221016))) (node (node (node (lf 10671480967) (lf 756691603917439006) (lf 10671480967) (lf 10671480967)) (node (lf 34638576148527) (lf 954863182198341686) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772246187) (lf 1153018272770555942) (lf 15772246187) (lf 15772246187)) (lf 1080971123154092056)) (node (node (lf 352291) (lf 86869740716062) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 1008916274136809536) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523817079) (lf 9003083079038570184784) (lf 8523817079) (lf 8523817079)) (lf 10939269178)) (node (node (lf 128654538793122) (lf 9150512894450206359592) (lf 128654538793122) (lf 128654538793122)) (node (lf 1827033) (lf 9150593980134220103758) (lf 1827033) (lf 1827033)) (lf 3195179) (lf 1080987068958376032)) (node (node (lf 1089971177395601554) (lf 113258019799084) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1925349) (lf 8781505937789120135176) (lf 1925349) (lf 1925349)) (lf 3490139) (lf 8264961083723387158552))) (node (node (node (lf 114361021612168) (lf 86869740453918) (lf 114361021612168) (lf 114361021612168)) (node (lf 4362592313) (lf 8265069186607118663734) (lf 4362592313) (lf 4362592313)) (node (lf 69826572574799) (lf 8707718980185845383210) (lf 69826572574799) (lf 69826572574799)) (lf 1008913529518686238)) (node (node (lf 88859811084653856798556166) (lf 9150666011339979096094) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297806) (lf 113258154016832) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9445854497302812360888) (lf 123151745286179)) (node (node (lf 25841409253391) (lf 1080959575597105196) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510288921) (lf 123153759043680) (lf 6510288921) (lf 6510288921)) (lf 3424567) (lf 6420178589958019465240)) (node (node (lf 101717107859607) (lf 819750793988456494) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693637) (lf 8560027918612425900046) (lf 7315693637) (lf 7315693637)) (lf 3285391) (lf 954846689523925016)))) (node (node (node (node (lf 106663500726406) (lf 83571340050456) (lf 106663500726406) (lf 106663500726406)) (node (lf 11511308769138242404392) (lf 954858784151928878) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 66527500755017) (lf 6789149506826970382372) (lf 66527500755017) (lf 66527500755017)) (lf 3473789)) (node (node (lf 1677893641) (lf 927828389891883038) (lf 1677893641) (lf 1677893641)) (node (lf 4899528711) (lf 8456241210) (lf 4899528711) (lf 4899528711)) (node (lf 13577312605488510795824) (lf 1153052358302613552) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 123158389325868)) (node (node (lf 57727649128485) (lf 7379481348182792060968) (lf 57727649128485) (lf 57727649128485)) (node (lf 15101206735) (lf 109959484899400) (lf 15101206735) (lf 15101206735)) (lf 141303889133792) (lf 113262784528460)) (node (node (lf 105015105872015) (lf 8321974316) (lf 105015105872015) (lf 105015105872015)) (node (lf 104576584825608356753915930) (lf 936823494652624904) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457353) (lf 819738698689380376))) (node (node (node (lf 10268778631) (lf 9150666008041444212760) (lf 10268778631) (lf 10268778631)) (node (lf 11585104751532957843482) (lf 1116988373556199470) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9150666052579047833768) (lf 7674701308757696561188) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 819744752580083736)) (node (node (lf 122058542669974) (lf 7600959365160463040542) (lf 122058542669974) (lf 122058542669974)) (node (lf 8560226109437932765320) (lf 1117015860944044090) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528306159701) (lf 1153049060707205182) (lf 66528306159701) (lf 66528306159701)) (lf 107214597996598)) (node (node (lf 128104984289417) (lf 92367432974376) (lf 128104984289417) (lf 128104984289417)) (node (lf 102762974726248130400632852) (lf 116556554731596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3359007) (lf 1080977173353726030)) (node (node (lf 62126769446953) (lf 1117002666804314156) (lf 62126769446953) (lf 62126769446953)) (node (lf 12986944728738600517712) (lf 8781415865796572561416) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375445) (lf 783709903146827800))) (node (node (node (lf 13892968591) (lf 756691607138664478) (lf 13892968591) (lf 13892968591)) (node (lf 69823216705583) (lf 100063880151094) (lf 69823216705583) (lf 69823216705583)) (node (lf 68727060930605) (lf 1153022670817132582) (lf 68727060930605) (lf 68727060930605)) (lf 89620399243288)) (node (node (lf 1400995) (lf 9150512888952648220702) (lf 1400995) (lf 1400995)) (node (lf 12249124504285802504266) (lf 109959619084352) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16712130743) (lf 123156241842234)) (node (node (lf 59926672416805) (lf 9150593959243499175976) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728663) (lf 113258154393678) (lf 1728663) (lf 1728663)) (lf 3457327) (lf 123158389555296)) (node (node (lf 1515685) (lf 116556554731564) (lf 1515685) (lf 1515685)) (node (lf 1925351) (lf 8707800026287440527368) (lf 1925351) (lf 1925351)) (lf 3440993) (lf 819738703521300504))) (node (node (node (lf 46730922074117) (lf 7600842271570151194654) (lf 46730922074117) (lf 46730922074117)) (node (lf 614467) (lf 8855446061760190873654) (lf 614467) (lf 614467)) (node (lf 110620845065368920025317422) (lf 8560226092389193351210) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 107212987924510)) (node (node (lf 8486322024707362447522) (lf 1116979577463177246) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535523156041) (lf 116556554731584) (lf 44535523156041) (lf 44535523156041)) (lf 9445854496202495295672) (lf 131954482479168)) (node (node (lf 61026049810447) (lf 100059450884140) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101272277) (lf 136347898577016) (lf 15101272277) (lf 15101272277)) (lf 3440955) (lf 7379409281792660979736)) (node (node (lf 9076653869361651925158) (lf 1008901980485533742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906709733) (lf 8560226076996030562318) (lf 15906709733) (lf 15906709733)) (lf 3482023) (lf 83571205734424)))) (node (node (node (node (lf 1105927) (lf 9150512885654113337368) (lf 1105927) (lf 1105927)) (node (lf 16711622839) (lf 7822347324439237607470) (lf 16711622839) (lf 16711622839)) (node (lf 66527500509225) (lf 1153012775078117412) (lf 66527500509225) (lf 66527500509225)) (lf 3383707)) (node (node (lf 118757524684936) (lf 1116979577060016158) (lf 118757524684936) (lf 118757524684936)) (node (lf 1646665) (lf 109959484866618) (lf 1646665) (lf 1646665)) (node (lf 141303419363561) (lf 7674728341350577111096) (lf 141303419363561) (lf 141303419363561)) (lf 107214061125678)) (node (node (lf 31339370061833) (lf 819747496258879528) (lf 31339370061833) (lf 31339370061833)) (node (lf 16174948553) (lf 9150593976835685220424) (lf 16174948553) (lf 16174948553)) (lf 141303889133792) (lf 116561319460940)) (node (node (lf 8781505959783715651750) (lf 113254932676652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8389402717) (lf 7674584199774221926408) (lf 8389402717) (lf 8389402717)) (lf 3440973) (lf 83567984345112))) (node (node (node (lf 13490135177) (lf 1116976278928293912) (lf 13490135177) (lf 13490135177)) (node (lf 35738356244511) (lf 100060658876470) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315742763) (lf 7674728330355460833316) (lf 7315742763) (lf 7315742763)) (lf 89620398735384)) (node (node (lf 6509813785) (lf 9150485867354883948574) (lf 6509813785) (lf 6509813785)) (node (lf 1663051) (lf 131949717749818) (lf 1663051) (lf 1663051)) (node (lf 68727329300565) (lf 8707800059272789360708) (lf 68727329300565) (lf 68727329300565)) (lf 927848737836482614)) (node (node (lf 8560118009301034107016) (lf 900812292772921384) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1098997070630109380) (lf 123153624596556) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293473) (lf 113262784905294)) (node (node (lf 132503030849705) (lf 116553870311468) (lf 132503030849705) (lf 132503030849705)) (node (lf 140752589668560) (lf 8781442887394336833544) (lf 140752589668560) (lf 140752589668560)) (lf 3490133) (lf 9150368770466037219352))) (node (node (node (lf 1712271) (lf 86865713922078) (lf 1712271) (lf 1712271)) (node (lf 69823216672799) (lf 900819989354315830) (lf 69823216672799) (lf 69823216672799)) (node (lf 131957302051044) (lf 1153035864956862502) (lf 131957302051044) (lf 131957302051044)) (lf 107212987383838)) (node (node (lf 10773348923201055662114) (lf 8855392005370522796062) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 61028197556239) (lf 131948912148544) (lf 61028197556239) (lf 61028197556239)) (lf 13872496543863466164312) (lf 10939777082)) (node (node (lf 26941189349415) (lf 1116985074887098408) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002143725928598) (lf 1008922873220038740) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3326257) (lf 131952335093872)) (node (node (lf 1499191) (lf 123153624596524) (lf 1499191) (lf 1499191)) (node (lf 1925315) (lf 8707908112678497615880) (lf 1925315) (lf 1925315)) (lf 3539297) (lf 1008889885857628184))) (node (node (node (lf 3691192343) (lf 819741997492781086) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 1080995317913796814) (lf 7010591507102250238000) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1008913530189774888)) (node (node (lf 1384489) (lf 92362869407784) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 123153624596544) (lf 62128917192783) (lf 62128917192783)) (lf 16846307562) (lf 8322048064)) (node (node (lf 91276186993368266130636814) (lf 1008906378532012076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101272265) (lf 950373881590972452) (lf 15101272265) (lf 15101272265)) (lf 3408193) (lf 8855148807692109463576)) (node (node (lf 9076653868811560468630) (lf 927837185984954414) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676901) (lf 855777391849848852) (lf 15906676901) (lf 15906676901)) (lf 3375481) (lf 7822320290746845429784)))) (node (node (node (node (lf 11208302727) (lf 8855392002071987912728) (lf 11208302727) (lf 11208302727)) (node (lf 12416524441) (lf 9150539919346505515054) (lf 12416524441) (lf 12416524441)) (node (lf 136905372803303) (lf 6789194542823244169252) (lf 136905372803303) (lf 136905372803303)) (lf 3506559)) (node (node (lf 118759605084296) (lf 86866519392286) (lf 118759605084296) (lf 118759605084296)) (node (lf 99135754527527676485877828) (lf 123151745384506) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 141303419347153) (lf 1153049060304551992) (lf 141303419347153) (lf 141303419347153)) (lf 954870335063883822)) (node (node (lf 97318121824421) (lf 1116985074618155048) (lf 97318121824421) (lf 97318121824421)) (node (lf 696403) (lf 1117002667073142856) (lf 696403) (lf 696403)) (lf 3219847) (lf 131954482479180)) (node (node (lf 1450033) (lf 136347495432236) (lf 1450033) (lf 1450033)) (node (lf 794719) (lf 6494001586253917896712) (lf 794719) (lf 794719)) (lf 3408207) (lf 1080947480969183256))) (node (node (node (lf 2885804043) (lf 6715371534432717832222) (lf 2885804043) (lf 2885804043)) (node (lf 69823350956087) (lf 100063880101942) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906726091) (lf 8781695104366632828964) (lf 15906726091) (lf 15906726091)) (lf 927825091357073432)) (node (node (lf 158336117375006) (lf 954849988058906654) (lf 158336117375006) (lf 158336117375006)) (node (lf 7181295691) (lf 8456732730) (lf 7181295691) (lf 7181295691)) (node (lf 16712114389) (lf 1153051260133146692) (lf 16712114389) (lf 16712114389)) (lf 1080971125167358006)) (node (node (lf 11678343330) (lf 1080956277062467624) (lf 11678343330) (lf 11678343330)) (node (lf 974919) (lf 136347898544204) (lf 974919) (lf 974919)) (lf 3260709) (lf 1080980469741125716)) (node (node (lf 1466419) (lf 8322121772) (lf 1466419) (lf 1466419)) (node (lf 876647) (lf 8707691939896383438856) (lf 876647) (lf 876647)) (lf 3490135) (lf 819738699360550936))) (node (node (node (lf 1450121) (lf 954849988058644510) (lf 1450121) (lf 1450121)) (node (lf 12819284126) (lf 1008906378532192310) (lf 12819284126) (lf 12819284126)) (node (lf 16108069092) (lf 1153018273038991402) (lf 16108069092) (lf 16108069092)) (lf 107212987531294)) (node (node (lf 125355601207458) (lf 8855446048566051340318) (lf 125355601207458) (lf 125355601207458)) (node (lf 100949364644900102929432590) (lf 1008919572671742016) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13872496542763149099064) (lf 13086851136)) (node (node (lf 34637904994343) (lf 95662612267052) (lf 34637904994343) (lf 34637904994343)) (node (lf 8120901717) (lf 1080987064193646688) (lf 8120901717) (lf 8120901717)) (lf 3309875) (lf 136352529105016)) (node (node (lf 93696104730989123407757334) (lf 131949851967532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876069) (lf 6272631653468280750094) (lf 1876069) (lf 1876069)) (lf 3342691) (lf 83571339903000))) (node (node (node (lf 10268893319) (lf 8264961087021922041886) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115941660810297348) (lf 109955995140154) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1076488969238724782) (lf 8781478938181588418608) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 4295327779)) (node (node (lf 57727112241189) (lf 927833887449907240) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192777) (lf 131949851967552) (lf 62128917192777) (lf 62128917192777)) (lf 1711436586065690716) (lf 109964249628744)) (node (node (lf 105015240155303) (lf 100064014286892) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564270233) (lf 140751649882174) (lf 14564270233) (lf 14564270233)) (lf 3547567) (lf 756688303235072024)) (node (node (lf 66524816023607) (lf 1116988373153087534) (lf 66524816023607) (lf 66524816023607)) (node (lf 7449944167) (lf 140750239547412) (lf 7449944167) (lf 7449944167)) (lf 3473785) (lf 900803496679899160))))))
set_option maxRecDepth 524288 in
private def p19963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e5c00bc013171d00560a38baa800b0094079400381ba2eac0018437179e0fdc21c8bd108660fac22c4003800a0f041dd80df0006048c5e68121177a03745d580c701ee072c0e98bbb171e2f4c03484d5002a04a40eb80170386156428e85e10be6057c20d401581be000c0908bbd02462f340e98bd309aa072c5dd800507fe2f4408f8015176604ec5e1819104d2256a0b0c4e7069613ba09dc0df000604845de80dd1756031c08f80f7002a2ecc132822703b204ec10785690a8900160e58bbb000a04a40eb80dd1756031c0e98b8f17a601a4254827f02c100160e58bbb01be000c0918bcd01ba2eac063811f03a62e3c5e984a907c2058428e85450bb204f400283c282c3037c0018121177a048c5e684d507c203dc2f085f30832057e25c829707f904a600180dd175600545d980cb02bd005e00180dd175600545d9815d17a2101c0aa80df02462f3424680170251057e0ae815b17a22e2420380210325000e0e780dd002a055c5d08bab018e037c07b8bbd0006072c5dd81db01ca150c28f855b01ba2eac0638b8f00d2070c25481c0828b031c2a0854501ce0006000813c80070f0406f801501ba055c5d08bab018e03dc0af81cb17762e3c0018069000205120afcba102c62ef2095cbd1032a2e22001c0dd002a055c5d08bab018e047c06f80f7077e0f04200813d179a151c2a4812b0a3e14845de85430aba076c00180e2828b070c67480e281bb037c07b80151766032c0e78bbd01ba09945e181d303962e3c5e98bbb00d212a40648145174205840ed81c30ab6147c2a180e508062f440c5847c828b073c5de801517660374132815f178503760a28bc301ba2e840afc18502bd058e0ed833681bb03140a28bc3039e2ef408f80df01ee00545d9815f02aa062c0c48b8908ba150428e85530366120406e848482bf032c09f4145839e2ef406f80f7002a2ecc06581450a3a15040b18ba1018a057c0ee818d01ca100c5d4416382c633c408f80df002a2ecc065844112f2110c07484948883037c0918bcd002a2ecc065848d09122f3c5e88441030e050a221c96701d225e20b1c1450a3a150422a81cf177a037c07b8015176611042218bd1094e058c0918ba1018a077420180e4828b047c06f80f7002a2ecc0658553028a12040d98155092b058c5d44145823e0054065899d01ba1214221814481bb037c06e844108b111760aa818d00362f0c22e80e688ab032c0a2411f802a2ecc0658455023d1176201818b17a106360aa80c503ba0394071840300362f440c68b88823f00545d980cb16e22dcc08f8bcf02962eac222c447028a11141c8411f96e22dcc08f845c84ff14742ac81c281bf032c06f827f002a2ecc0658455878e0fdc5e7814b028a2eaa194c6030ab10a1e138828684ff33b45e980151766032c5b881cf171e2ef406f8ce507e62f245e6832902321354480827f120d10fe01080f0887b18142aa416182aa00545d980cb02c22ea221dc0cb01bd0fee2f1845487d712545ea43df878614942ef41718bce14d2094c48108f1047e21e843f0721005e21d8bce802b04a408f8017178605fc065801501bd005e0948cf719ea0faa00acb8f07f62f4c094811f19ca0fcc15783fd039e2ef45e684d507be0f140a08bab19ee2f2400a826d019603bc078801700422e2401f8171044e2f0c0f58bbb00d212a400384b919e6146a0b8c1d7171e0fec5e98129023e33941f982af07fa073c5de8bcd09aa0f7c67b83eb178607ac0b84141823e032c0a04cf7823e032c0638bab0283037c1e3814099eb032c1138cef975605ee0bd813e844f089c19b414182f605021f5cb8f0252047c6728bc919de2f4c19483eb039e2ef406580df07e62f3426a8cf1039605c65dd84a902e212e42ac8cf38c0617ca678c1cf177a076419b4cef8252047c676c0cb07f6037a094c1290383074c5e9417180d207020b2c165175605540b88ba88ad3180c2b443fd864e0ca45e4827107fa0a12675c27107fa0a1a2c0c441028904a65d08129066f072c5dd427f86e60cda108c6030a8904a60628b8f039e2ef403484a903b6070c2ac851d0b0217cc0948ce5179209b41f58015065212e413f84d309aa0a5c5e68bd5094610ba094c1cf177a076c06284a9171e01a40e185590a3a15a407b8129179a1354667821099d3150c302855a8007000c0e14ce786e20cd22c2c5f50b0905f60be813e99cb032c1fe80de975f01545c440db87d2004c06d4447888e05122edc5210bb60f0a5d4c47d17a1117e1b783b288b7116c1e3845e8a5f185c2974b8d840608343df4b87920e10544d74b85970e2e145c6816b175d2e160ba816d17092e1e5d48b8702de2f1a671c5fb0bfa15e2670c5ff19bf17bc2c7415797422ecc0ab8baa88630e9c1bb83150765011e02380ac885f10c41e2842e99bb041407c8b9899b70e9c1bc850d07690ad61d48582855f0ad41a482ae99b30dfc04d4cd78b9a107630585b0883710741dd841a99ab182c2e645a985720b322d2c4670c3e0b64293c5270b49160e14882e888fb110c0a3447b88fa0f3c23d409f843a0e0404e4095813e0d3404a4305853209f418285830c0a16a2237c3ff087211ba0c9c19301e9334e1b6820509b5334666888a915ea02dc3f64cd199a2238405a882899a302ec05c8778999f2e3c0488bbc890b2f445e784851765) (ReplayFast.packedGroup 6 0xf8e30b859c87c309540ef43d58bde17b21e0c34d06aa13a20efc0e103bd0efe30e83bd8bde153a1ddc4db03df07bc304433781ce15da198c18309b5063e190818e83df182c2fc41ed83da0d540f7431d810209fe1ba809884cf0c7c259832e84cb0dec0c2c081042a02620c0c279050232f200bc017107606043bf80b511f106060c08903074e0dec1d981850102018404b4183883a17e20c0c017107602e447c4145805e003a00bc185002e241c1d58089015e23e411888f712160e8c26384f50a0a185430b85f7028a240c132877f06da082c26d843111f6060400d8183120109960a2890307560614044837b0766089e1d580ad00b6025a108c4c701b9083e1908ce683d715940eec60b0ad9076618f82790655070627881208367185c2b1419589b614140c9c1290bed064630b85b90685063e1ba8334831b15fc2be418591ea005c48388f903fe13240c2883b074a01e405a80b90efe240c1bd83a7076610c41768319061e23ec48288ff06d2104414584dd0bee17fc30b85ef0b72163c1a1829f063e0c7413b83331201061647a8017120e23e40ff8145030a240a0c5c61d030f17bc2d141858756005c48388f5099210c447d83690302006c1d98901069a0dec18f80ad0efe013403b88ff07420a2c1a185b90c2e17dc6698183896624220c0c017120e0da41768319061e241447f88fd08220e8414582b909ba17dc30b859d05b2119c48541458756005c48388f9073e0d9405d877f00fa02b4021804d11fe05141ba837f120223ec1c982f505160ebc2e586170b3a0b6c15c88fc82ff0c641db417d86d2104426e417b86c60bfc1d74169870213a40b3c355013105961d383790769058e18882e882bf016c04e41578bfa159a00bc8f902ae20ec4858245016a02e43bf890307020e9c1da80170765055e47c890b0756055c0b1815f12060ecc0b280af011223d411f801682cb08c400bc2ed0a1a241448583a3061e10c447f88fb11fa005c14582b90b49030e061861482c70eac0af83b51205057e47c815f01761dfa0afc3ab00fa0514056415d86420cd20adc321066105662ea85d282af0e041bc877f0176240a0a3c4f309f905160298096827b0e0404c4131870204c206ac38101a9011e043804682770df421184ec8263026403d807f001d04ae2e581298c2e1852092c3a3099608fc28241238106003a090c3a30996095c282411f899608fc06e40f5870201f4111809881cf182c30440e5854a16c4071c60b0b15037e2fe85b281bb0e8c278803f0a0a036e304860b0c31036603e809881af335430440d581020262063c5d30baa1802061c6170ae900fe27884fc80370e9c22f40178a1a2414484890b08ce13c42834009881610241ab4005819a102c002400381860362000c003172e030c0e48bbd002e2ecc08580dd018e14e4301854100122e8400d8001178600fc5d5818908ba2e2201fc0011786006c0048ba101ba031c29c860303922ef40018b97002e2ecc085812101aa04aa000c01b02aa00245d080dd018e14e430185450a8207245de8003172e005c5d9810b018607740c680e501c62eac1df80008037002406e81c9177a000c5cb80171766042c00d813102ae23ca00ac37d09d1002606e80c70a72180c2a28017176607240688003172e030c06b8bc303d6005406f800901b6051c5c48bab007e048c09e8bd1086e101c5e780ef07d604dc1f7845681bf035c5e180dd018e14e4301854500062e5c06181850322063c0948baa81b7008406d813701d9037600b80dd1765035e0e48bbd002e2ecc1328003172e042c06880c301ea05540738bab030e16045e7848507d2053c0d980df01ad039e07a815503922ef400b8bb304ca000c5cb810b0292039a07ac1c9177a005c5d9826500062e5c085801b175605240ac80e7818e14ec30285550361037e21e853a81b7101407a40c783922ef40018b97002e2ecc08580c6802f005c0688003172e05f45d580db029a037c5e740db81a2005c0be8bab01b6000c5cb811f02fe060c0738ba0823f005c068817d1756036c0018b97023e2e8406a8bae823f005c0f5825c81b7005c0e48bbd00062e5c07d8113174204ec5e6401b81a204fa00bcbc301b6006c07b8bcd00062e5c1f180170a76181429981c9177a01545c48ccf04ce029c05e401780062e5c061801701b1006e07b81c9177a03440928ba103ba059408f8003172e030c071801b175d036e5e1814503922ef40018b9702262f3406d8bcf093a116a0a2c145178607245de8267199e1e0208fc5410c0614e40018b97018607345e98b8f07da004c06c40f5804203d206dc003172e07245de80d1018603ec5d0811f1712056c0bd8bab086e00fc0b5813d0a9217d429e80db171d056e0018b97029a33ba0a2c1c9012904ee06881eb080a04940bf80ee824310e4090412997a22e24091c43902de00fc09e411f83021014092843e818f000c5cb80c3018d039e5c480d58036059c06180d501ce0eec1df80d7023e048a06ac0c30a82150c30186050a72151c06b83bd0245031e06380d4824700fc0b3813c824305a42018144823f084429c40df88b612845ea400981a20f3c1ea80f50012071a00ac15501a2037c07a80090042071c5c483d502b6005206fc155079e101c0a38bd102ba2eaa06ec0d100062e5c0a4814f175616045e740c78006)) (q (ReplayFast.packedGroup 6 0x113428a8cc48853173420e832d08522652003c0070a4915ce07481f48ad715ac26b45438b9a15641b884270a860abc4cb899504ee16a22b8c411054915b625983b48aaf0f7c2ab456b867e0a7a2b4c2b905b1159e2348255076d10a613b82790852264a2b2c46705b110a621482ae8a3b0fc414244b9810a003a248c2f3089a0b2c16c83e30b250c161c0851c84db09b418243e1872e12421d7c37f09710ea626583e082c70ea40b141c384122e32081c10319b9032606481c284fb09b413e42db87420b6a197c31f065d0cae18f832a873f0e7c1d7450587461412054c3a50151141e1d185068a070e8c281450b8746142a170c3a105c10b7e1d082de85b30e8416c42dd87420b722b1c57f0ae114262ea8508888f1754223455d8bde16621a1c5fd0685156e2fe85fa88ab182c22a45598c1616522a5c60b0a95117e30b845e8a9b185c2b545498c2e15322a0c5730b0d14de2e485368a5b179c29643c38c060f0a29ac6030bc90f0e2ec83c28a4b17741e1438f8b8a0e3a284c5c7071d117e2e0838e88ab170c1c743438b7a0d0a223c5bf0685106e2dd834285831644160417b873e05ea1dcc07d0a9d0ede1d18508876b1324669432586fe115206ac21d01a9011e1d58046850b09c4142406b864a01aa079c0cd01e504fe067813e87670e9c1db43b1874e0eca078c0cd01e103be06680ee81db0334076433386420cca161c27505850a061388280850709c414142e587520b92175c3a70771050e067814285cf0ea417342e387520b8a174c3a905d1071e1d482ea832b03440e3409f8102027a059c3ab016502b61d580ac8303033c22340b1801e01ec04b40af815e1e4c00b8195133e0604058420d874e0ddc18983b283030db410683a708620c644c9845f082e266418f89a109660e6c29240b1832a02c44cf8017133a104c1d38685076a10c41b78993085e26640c08994868f13740d3c4c7134502c60ca899f002e26742098431085e02c41b783b10862264c0d3899913261a144ca8279050232d20d3c2fb132902c63c98017016226720caccdb133a0de43c980170163268c1d183a707660bb4218830f132a264c4cb836b0056105420d40af832a0d1c0d38793133602dc42b83ab06ce0e7c00b80b1040202444b88335099e02244d08999134602bc056839709e20c7c118825b009a256c4cb846d0a0e185430b85af0b960cbc1d784ab05ea264c1fec37d084613aa058c793002e0eac4cd8367073e26844d1839709e202c44b88089015e02b4118825b009a256c4cb846d0a0e185430b85cb0a9102c64d189a109e2266c1cb8367073e02c430b85cb075e0ff429a899287fb1a0434284230aa60df42a0899a834f26743c9899b016e215c1d5801707fa08044b880890a2a02bc056825b009a256c0de847b132e069c2358c8e87fb1e4c4cd80b710ae156c4b8899d07fa0d9c1cf8995072a0ebc2e586170c2a15644d1455b933a0eac00b8089015e02b412d804d12b606f423d8997034e11ac63f4559887a26022aac2310a9f0eac057433586e60c8419a4347933606543c980b710ae0d1c4c985350a9d0d1e4cd8793016e215c1a386810d0a1514211854f0aa615064ca85430a81154e1d5804700a6003c04180ac8a9f26841cb879306ce0e7c1d785cb0c2e085c0fc8793002e25c44d184f1016318542b183ab00ee132c28283e1046202c44ad4549875e0bc44ca45458f26266c4ce83fd0a8a14542a4899d1342265422d844d00c233122a4c99d1342265422d844d17b515160478515133a26844ca845b089a302a2a1c29106160aca272c2b9059502c602580b0866b12fc19a43478f260df44c984e5069a0d1c10b801700561a044b880b710ae02b4023804b009a256c076899701c20bd462b805b174d14f605b88568a670eac058419593361e4c00b86810d0a267c1068543044a26840ca8993082e14cc05b899910ae0c841d58089015e011c0f0806b001d0656106853d0a8a0d9c1cf80b710ae0eac04480af046226044d184f3098e06522a3c19309b5151625989990a730c8429c453d86e22664106853c8a87005c3c9899f041a266c2a183470a8a264c01580b710ae011c01e85131781151600b8793133e08344cd8371133214f44d045438f26266c289899f1342005c1068b7d0a7a266429c853b1345150617889968a7b268c259853b872e13c426384908a7312ac19a453585f22652299c393063e0d9c259852589be17e430585b10656148e13c89948a430ea414883568a3f13c428a84fd084612ac275451d813202541aa802909d61034152441b85160ae423382a308360b6228dc61109df17542cd44e987de1842273c28b0b520a84071c0e30b2912e618b8037012e0d4c159449186ca124224ec2030992136a24ac1ef09f912461dd84fc891b17e426b4485842a0c7223ecce304d511760c6826a88b3030c13544578bfa163222ac07d006e025a221c2ef1371110626e85f7087f185c1d186150a0910f627a83a30496132c282417f874e05fa21cc203086f132426e443385720bc41b2839f082e09e4145829f05b6106e1f1858888330eac0288582865b0c7c196440b874e0ed2204c5e90921101e20984171359100613c8cbc87ff0a2c15143fd85fa2652003c0070b92148a1fbc353012d0fbe2ea85b687d70e9c1bd83b487d32f645cd80ff1749) (q (ReplayFast.packedGroup 6 0x265c5ca4407802e101c5c389da933304e462046178c2e13724cbc10918191e4e1b7840a8c2b18543c94995872a0e7a4c9c4f307c126061ca82fd073d04d606680cb026925c61c582d8921718740c38564832713c426d81930a0516ce236828b057216cc28540b39202242c059495b8092003a485c087001d24260238901001d154e2a98066920f0bdc21f459b84f20e4c2d485590b35241627a843e92070d341a982b0829f053c60c44278072109a480c0830a9d23fe26d81ef0a0123f615c82dc91f7021c091456585f60ae4145856491f3012c29948f7861e0eca3fbc35f06d21fda47acb4508d628822f8c5f109b923ce1bb83150565215e279844d09fd14262848610848f091c09c8c689077114c27f4427884e0c5c15747cb809e019a3c9c4cb0f95160e1458582825704ac1cf447788ee06623bfc4cb087f10fc1cf468584f20cb2341c45304f2329a340c39b073a2cb22a3c4f10a8e141233fc159073d185e063839e8c2b131c26487ce8abb09e42ae43b5876a182e0c9843c86130a4418482b28c130a1c155443f887e172a302c4b309b5180e1be8423055516c61ae85b08bb711a41db42c18bb60b02028c051038d17f627a824f0a0917ee13a83908be7093c2a243fb81d204ca182c10d19010a8e2088369098e0e8c15c828b08ce0b642d08187054618741c4850280030c141fd800106f60ccc0ae85eb87f210c4141430580020c1442b83fb044f0dec11383b08bcf181c27c4305860a26822aec3990b5215741954305933226541cc831f00020fec1bd82650bd60ec44b8830506ba264c183899713460ae42f9430580020fec1bd83b105da09944b883990bf6265c183830d1326267413c85e7067e0c144cf84b30822060e195818309ad0c164d181c10c32186c20e8457060917ee15c8399063e00041fd82650bd625c42f989a28beb13cc22f45f3874a13c42cc81c08bcf0fec000826512e20e9418f85f2859f164c16742a38ab6115c1a184dd054601cc0fc85e68be717bc4d145f1888e18022f7c079038217b626583430c3517ae0508980845b08b42b1c5630c2516f610f809487f716f41fd80010afb0dd42be45bd800200dc1fd800106ea1a0434285bc8bcf00a404e45e5806e02522f1c2b908bd17861fc82848bbf0a2c2b445c1882e10e21fdc5c11326266c4cc839306b626844ca82f904f20e7c2e585cd0252107419580010966267c1c080d5044602644b8807d1346070442b43c387860fea2eec03501290c16000832b0956088c18245d986920d4c04d45d5899610a209bc427062e06ec1578ceb026d174e03e80ac8b93061c2e845c780fa02722e2c3f1050d170e20684d68b8300041bf86810d0a16fe01b85bd812e01fc058422780fa089a2ddc223012916e60c3861d076d039613c839901ca0cb22dbc09109b5169627484f885a71564169459d874601dc26584470c3e140a2c5c2d90316140a2c4c5cf08ae0a922c0c0430ae702240564557859e0e2c27c454588d2141a29ec4f10a05148e12d8572898b0e2c28144b989e2131c2814085810a1602253c5270c21119627a8449898e141221bc205086d03de14882e4815f0a2c16d4001932a03dc00082ed003626641cc80af0f26268423281bb00362664175899f09660d8421889930892268a232c0f7000226544ce82fb0862264a231c08b0971112623184c709e216bc20e80df025217e4306850309ae13e4230840d0892129a231c4b30736148c19542eb86f2143417540f780020bb40578793133615140dd899505f20bc44c98997007203dc033427b89e213e20d8ccd7065503de026853c800300042ce8319133a0c544c985a5133e265418789970f2602bc07b86830cfe268422d81b100c2113413d834781262e4213dc36b05720e742268411068e17e42ac82ce836311341ce841105720a2c1b58091011e0a8c2c4858b08ae337c1f185590bd617fc16c82cb09261374235846508c609ec262855703611696000859d132a0c3c4cb831513260c644ce85a5134116ce0c582d88b6309e419682cb0abb15742da45a5889a0e741bc82b90516268c278846705b2167c2ac80e7059613e413b82790956056c4cc45a385be062c283459d8f26266c3428681000202dc2c788568b3717341cf458f808e163a2ccc5090c3d165629385f08b2315642d440e3853e038c165458f80ae163609180ac8b0f131c214c4f10a090c9e1a680ac8003000421483268b070d0c30d850a864f006c4cc8431064d069e28882ea8003069c3c986810d0a266c04980008b030714035457d86660574292c3f905050c9e4c98327132a0a0413c8c008853069c0488792834f10a43c9801b13320d84292899f0862264c29189a100362664259839b034e150e0c1832a834f069c26d452586f20ec2214c4290f26266c3408685000302dc000885688531e4c4cd8367015e00a421489990afa215c4cd8995072a0e7c2e583e30a4a06ec0338043009a150c4cb899305160ae416d457f836a019a214c99b0852267c3c983670afe26841c984b3073e335c197457f811e1e4a2bec0b70f2510a62148335133100060238553001e0004270c08300d510a62148327015e1e4c4ca8221199e00e44c9828104f2325a214c0290f26266c1b380af011e266c4d08397073e10a44cc837317f2301c270815c8a4b26544d0899d08b6) (ReplayFast.packedGroup 6 0x333c54382451565333e11b825115f113461e883db09a210aa23bc0cd08ed33161ed83d704ea0e420e3c3d104e60f5c13a81c68b8b0e744a985c5002d0af61d280a109e60af2200c42f08221002072c091012603921c7c343071d001e27a82510892186430d841d000d1f2e18587ca997b03b4077802300110a9e15382828a4b0dbc0ae852507d12efe1a38bbe8927124c3074cb5904a09e44004a7b899229ea1a3c091068d2f3e2638bce97f713cc2788ab88bcf13cc2fa85e6977f2fec0478bbe8bd72ef42f583e88beb0e942fa4bd185720bc42368339076d2e9e0ac8b9f85e2265209bc039026d264e2db89ca8c031804128825913dd1806559824d14510b9e23a804f05cd1716278858708a62e9a162c2c507de0caa2b1c5b70272158a2dbc4f31075158e2b1822e84cf12cc2db82668adb0944232427b8966114c13d43318b8a0cc457983b9072a15b417c832515910cc62e28af306622b2417c86ef0dda134c000851915fa116c229858f198915b65cf8a8886632bcc3f58cb5149608142648afd06622bac10784ab13262a22198c20509920d941ca856d066218040ac899505922f4265ac5c515e602241ca854f015a2a240268b9f05e22b825cfc36504622e7c57f4a7b898e29ea653c04d015931fe023800e98b31af435f800e8b8b2bf42e28c7f15e631646534c7f896631fc1ba8aea994f0d941ca8ac9036215f45754c7f895612cc0ae8aea98b317141bf828718af05740e885e4850f134c01d82868b8b2bcc25ac8a7016e1faa257c37f03090af6073841d073a0d7c259832b057a137a0d8c2f904f206c41cf42c788a613ea15ec2c709f10aee01b837f006700cc058428786fe00dc0198287012d0a4e255818e851f1034159406f85261712036c139045d001e196806f00da137c1a1832b05760af4147828d096a12bc003490584a22412520c23d046e2902591cb231626226a60cc26b066e13ea47ec46b11fa165424748fd88d623f260ac1af035a005a605c4d703de13e2152c2b905160a92481c30d08ea150e1d8834905d111de1e980cf07b211da215c27306460d5a075c451091d01261af8542804f01240758026869f0d141a78096879b0d141a7809882cf0d2c0b3428785620dfc01b80b1079a0f4c143842b120510b60dc83110f9507ce06880cd03e50fde1a483f6804f0a4c01342b1806e10b41584b13846e2c4a2e2c2b30b8a0ab2189c40b07620c4c28844df863e0e6422a44d989b20cec26f40e585f610440724bd189662f422a1c54309bd17d605085f4980f020401a8219013908ae1af822a843f087c2ee403380fe00cc04b4c0186f601841d8403b807616f25e9c23917a505f617d817c97f3131c12280dc97b709145e94557873a0d941cf85cd01ce1564259855681ef0c2c07b42a5898e13d4233858a82fb0e6413c836d02fa10442fc85ff083a337c196808f05492f560d6826a97a7131c1cc84b301b92f461af88fe979f0e7413c833097930e742598279028e2f0e274832a853f05741f484ab04ee137c670829e977b0dbc0ae4bbb8112096c2a74bb588ce0bcc2474bb3861e0c9e19383b08d0b0e643424b13846608e44434193898e064a42bc39d10ad03961ae80e4888b033c222499f847e2c4a4cec99f1339159e2658566886f0db421b432f87260cba5d7c4f102491fde1b687f6975713d411c844892e3119c4b885068ba305ec17f85d109270f54249433189660cc419543bb898e0eec01f449185720e74248433384e20cca5d4c2b9134110b61e883cb085a0434215467f8cfe18422abc39d0aad2e9e30c80e709f12e9630c80e7007d2e8e128858697430dbc0ad447984ea0f5c13983d1061e11e417243e986de0cca155c27104e60f441e58377062a0aac15680390855046e08d83e90212045460a439189ee0e42115c4b304552e7e263890488f3013c23c82e2838f11e40e345a5830a1aea08dcbd918b203f461f410d862e180a081c11b0b4a040c609810d17450ac6138827306fe0ac25cdcb9b05e20be43804b9b8e1e0bd437f460b86ea0cca301c27104e600dc1bf82ac88430dfc21045a582362ed461180fd1889140613882730c050e361c0832304e6133c0408356865f0d6c1cf422b87361694197422984560e3411444fb89f60e142804473889e123a238c36d0c1610da1eec47308e20f72074c26101d207ca5cbc92b124a12cc4964b958d521aac1ee4b9395ee22ac05b87ee879f279423689c6828703bc1e781428ecb02ec3b24b8f816a21822cdc1e304c50fce1b4859a825b0fcc096843a9713049c5c44405847222320ccc40501e5007600f801d03312c1e58388ac971b09445194b89880a2e1e00f80f296fb119c50d4021804203b2237c2d508dd2dce00f80ec96e3007c20280f0968b0d8c5624b23848a08fc11c88769627095c1258888960f092454743fb84260fea510c92712460bc449049db870213b24d1c46d0a0d268614582f505b526764ce8b0b05ea2c8a4cfc2fd05ee0bfc583499d85e20be45894421806e0ebc04b842106a60a1c156499b86c60bd41cf45f386c60e5c1cf45bf89ea17ca19cc61d0c3e061c0ac82d906720e7a1fcc4670aca132c2dc43f186ea0ccc0ae83f90b7e0a0a154c3f105520a0a4cbc0e104aa31222cdc2f90b35046e4cb810f020a046c5c94997932e045407f8b9e932f)))) (q (q (ReplayFast.packedGroup 6 0x98e0038adc830709ec5404049860e01240c18ad483870bd4590404983860c1c184839706ca087c19084b300921b7436f8a81124213cc27e860d0ab612741318a42809312cc000839706ca114c0d882bd0aae29fc176837f006e17941fb82ad056607e402443218002087c1cb8365150a2b4c49285b70c2218340ac855b073e0bf417c8331158a0ebc1bf840d030a10e45234309831e12ac2da857d090a1b1c2f286b109e607e430442c582b2266a0e1c307086e1f8c21b853b060e060c1b2839d0fa2028415e87e706121efc0e1800107fe09243c085b70ac600e430887ab02b206d41cf87cb05e21f9215ec365073a0c7c25982bd0b9a0cbc00084530b6e179c162861086131f4431c863706ca0e74190808500020ffc2db820f06e2184430684ab02b2156c1cf82fd05e20cc43f28463001e148401884c30b860c2229dc4370a76201c2ff84370a76240c0ae84ab1076201a29dc4370bfe0c1c0c183650c0a060c0ae84ab0a761fc2304c4c907c117fe21b85ff0c12201c481c805096620ee29d880e8c1310dc2ff8359060e18163e887e709660af42fc84db098e1fc221bc307086e02dc0c143ff873a0ffa2ffc37106b20c1c2ff87e3060e10da2ffc39d030602dc1ffc3ff0fc110de05b8ad487ff0be41cf85cd01ce000467187d0860f0c1c10c80b9074a135421883ff06f6099410f83b112861c9458785b514c60c3c104841706d22cbc264807912522c921ffc0b909aa086405a880c860f086405c84d5166d09de1af8604843302e410c827709a60c1c67780b507fd09de132827687ff13542ff83ff1009086605c8993171a02e426a8307086e18840c68245132608644dc8609127915ae259856a860f0c1c5d08b15017209de1bd83b109aa10c410f83190afa20ec13b81ff047a240c49f893b182a2e8a481c91703fe09ac48185790966156c2e08b08922f06ac0d789ba84ef245c530827714ba082460a8237174712cc48145c186d217025d0c307162a02e45c6c21f09aa24f452f87191372082411e81ab04d615e42ad85b516520d7c259849c962b0c1c13280b909aa2ce22ffc4ab09662ef42ff4b0b87362072183c993016a0c1c4074993816a02e426a8806926312cc0a340e981d207c213bc4d5146d012613b840d009117fe26a880489f30b2c5d084f88bbf0bbc2ef43ff87362fe204cc4b307fe13640fc809887ff0da42ff8cdf07fe00a404b492985160c7c2f8490388fa136247fc39b028d20ee41d8b0b082e24fa41dc413082224c23fbc1ad08e51bde1ce84ff07160b2a2b5c2fb0ad51bce12b8b8c89ab060c26a837b07620fac2698cec87eb09e41fa45dd9496080c494456b873209e4208856a87eb0d7c1cc832a850b0fd4142456b86d215aa2dac60b04e20fc22ccc1ab04d5108619b826a8803132447f430b8356116215dcbab050f030c5ea4263842a02140a28094843308642ee418389aa098c18582bb0de6060c14342638616060c269851309aa0a5c2be85990b6a2d545af8281043e10020c1c4d50306098c15d86f3062e1082379cb1916362f6c58a42bb89aa15f41ba8c5684c71ba437582bb158d060e269851309aa029414b81830afa16642da8b6716aa087c12282790502275c4a88ca9035608246458c990372085413145b586d2135455984c7048a161c27886190c36039c2ad85c5043e272c25985b48b8b0e7441d45b589b608242e2459989aa08dc2cc8bab0c4206342da821f13ae2544304c1ab041209aa2dacbab0c32039c1ce8bd3132516661b48b6717922d5a0c1c29715ee2be41ce84c70afa087c5748927096609e420b8182877f0efc0bc418386be060a075c1ad01d5135666e8307000e134c21887ff0c1212ac26a8831177a208c13c87a308b614441408451197d13563048307000e10c43ff827b074a0294269817f063220e467783b1048a208c1a4831f073209e43ee80a10b6a166426a82b70572206403a82e30502098424b8ca48b6b0e6418f8839048a0e940508bab0b32188415c818d103201d43dc87a3034209aa2b5c32b0b6a107466f85f90ad51826183800708621ffc1b4827b09a620e46778823073209e419585af02522eac3ee430788620c1a21bc2450b0d0c1e13d80070a4a0c1c229879b17b61e92183c39d060e091427885870c32039c27f43078fee0e7465a882509662f0c27d427b800e10c43f083690fde0e7426987f119de1f9c13c84b30656037c306827b00010a0e208843684570c1c14883770c11001e05a800680eb013c481400784562a3437b86f308622b342f58aef160a09e41cc831f014201d41b683a5098e001a115c283174602440008ceb08a608ac5788a8504a2338c06d844897470a0c1b68431179e2e8c0004bcf950a2a3c5e78a7e9747338c303861102520fbc67884b317462bc2678c39d07762bc40ec8ace85070fa45de84c106de134c1898282974309dc2558ba099df1e4c00d8ced86321442675c4f109e62a3a674c4c903fe136a66eccdd0f3a33743eb87e9105a2eac30c80e719c620aa673c2b909bd338e1ce85b699c333840d481ad12c9338651181a113a5337605a830a99af12cc27e49119222068400b4cd58c0e0c7c2fa430b95ee2a1c185861909e6333c2248af88ac713cc1ce8562861713cc1ce80e71076000215ac30b0569166627a85991755334e05a8a86999f) (ReplayFast.packedGroup 6 0x2c422d1c7290e4e0de4111880f016a1484464431386ee0c4a0f0c34d015a012c2a7804715ba203c0f080bb1671078650a8add069a1ca43938379167e082c02a800f138204fc03581a11546097409c81e118b511262d784e6871711b42d1438586ca0bd41c589a107c6061c2e5861d073e0e14224438b86ca131c1c58383087d151e25984c70a8d179e1d58323864633122d7c5af07c6177a2e8c5d10ae9176e1c08223013515761b484b30ab90ab612182ac8ba304a44d142b3856629e22a0c3790a210ace51d82b314ee292c2a08881017202d453787c90446300404a454194961af435f80f50f9202ec537852986f214862c783b08567134c29087c9094e29bc525821911020c9452a82b314c11486525852114da12cc47f861107de02ec537843114aa0fd453045219496134c29080bb14dd129e28883ea89070e541788482856716dc4bc41ed849e11b427a850a81fb0df415940d181a203340f640d381a6304408480fc81a7034c08a80fc84230e6c259821080f701ec09e402d8a8214a401642a392ca039607282a319b625a2151c2a301cb129c0728968894f129c4af45cf87c604a42b4833f0a05031e26380c68b87114c22689cc8b7302040f845b786c60be467180d781ae26522b8c4f300d915162788544890711b415c8339134503c6286840a804b0094078422d89e608b427e43ff86f60ec209ec2230279030e061843c87db02242a7430185e226542b885ca84fb0b2414c827c8047120c16a8300800b0014079802306ad032625480c880070fb4009800285bb0b743c5892b016a213433d86790b1e0ffc4a782dd0f1624ac2188935016a213429d894712820bbc15c828b00360ec44a5834d073202b402185c305b5095e12b83f887ff0b743c580bb12550b762db894f05ba213405c892a85bb16dc4a7892b0b9e16e44a340a782520f8c23382dd014e0ffa2dbc5d1109a0dec1d882ed12ae10c41878319128224d44a38955073a0ae422685b712960c7c13c82cb0b2617d448f45d186f60ec4176895700fa02b4021892b0b72251c18c804b12822554489844d035223f22e7c0bb0f1616dc03e8325129602b449a839300860bd44a082b91752170e2cf8559059916e6026853b129e02ec2e9878a8b6f19e433d83f08b6707440c7407180d201c215ec2f3057916861b286168b1324440d281ab12c9031e1b2841102f6031c26b42cd84f20b32124c0a100f2092405443a587560e9216ec3e302520b7226dc36d0416136a2bfcc1f18520414607457187420e542f14557996a203a262c2430bb50b7616f82dd067e131229dc04d17650a961a980ac8547257c18c853a81cb259c4b684c712be10c44ae82a30f1a0a944b0830f003603944b142a585f60a944ac42a3886225741bd82a307620c3c4b0453b92da006c4b1800112d62f4c4ac44a7894e336c4b344a792d611341ce896d09e20de421883b112ba0c3c4b084ff094e1592290c5110f25147e1cb83308307060c59144e786ba1a12169c39905a50a8e17982a289830bbc2d9449d874617ba220c2ef09cd09b6008826c887313c427f4437895600fa1ffc3b7067e25c2100c201075104ee09d837d0a3d06660cc819c87ef09e42b843a5864617ea1c4c26103e90dbe1cb803e866313cc22784fe85230a4413143218b92266a07ecbcd187603f462a430988221742144c2890c310af623385b90ad10ab61ca8bd084cf168422b826682fb104c21c40e581ca05f2153c2fb0aca119c15c828b0b42162c1c48342853f0bfc17e8ac085130774117426586622b5a129c1ff04161f1a0efc279103906ce1bd8c06834f131c2204183848a290204cc4d50fe5012660a81ab129900c601c857e804f00c4045802680670c1c0c180490fde077c0c1830700921fbc132837b03662bf40198acd0822094c52784c900f20264577835f063e134c1d282030be20a2c572830f034d0996183804903662bf40198acd04a6293c04c8aef03061fbc57b839302f6173c2ad85c103bd06ce183804904a6293c04c8aef06be0c7c0c187ef00662b340d981df843e24b20d9c4c900f20e942e08203082e17dc2f881b305120a2c0ef8ae51402098e027847502c500ce0c1830700921fbc1bf80370dea1be4019425380920c1c0c187ef04ca060c18380490fde02645778af7095e2b341c9835f042a087c04a892d15b600a420b82f904f216241cf419189aa2b6a04cc183060e01243f786f50b6901260c18307074a012413182530fc62b4c1bd831f09660d7c2188ac104f62b5c2088099148601e426484d70bee06441458ad1061e0ec204ccad708220dec04083b106f60bb4187809915a109ee1bd83190761099e14582ef0541098e0248183060e094c3f1801b062a2b041878ad105160da418c8ad708220bb41b7821f090a24845218203053d094e02483ad09a9077e03c825303bd060e1838183016e2bdc046827b15b5060e18380b704ce0ab4259839b0306098c024836d09aa10c456084110002113c56e84f1098e302a133c04900360c3c18a82ed06de0c1c05b818304c60db426a8ac115a21044145829f016e012400d83070306098c0488093177a0fa413384c1054e116c5c84267889e0002131c4d515ad060e18380b700920c6400d82ad07360db4046818309e6098c26382510a0a186430d841d0ab6099a156c4d515a5)) (q (ReplayFast.packedGroup 6 0x188c1f982710c16174c0198662866703c416d837d028e0cca1b4c04b0ba50cce17a82710e460ccc2e5832f01761c5c305863c866704a45d580d885b70b6c38d406d846a01b216dc14701e20df417782b90e960a2c0198667066602b402182db030e18741ef43338e960da41d0834d00e6022419986ba87bf2eac3a94333866613241ef873c891b02e4335437d828e1bc42f3837c874b0dc4199437d8066196a1b9c4fd01ce12320d8c35b0361051e1b981470df90dce26683a5028e03c427a86eb0c720d9c291865b06e61acc265824b0dd603c436f8395120e1bbc2158b9b09bd0dce1d580890bf20dcc1be86e50db62eec34c846d04ce1b7a291c4cd028e18e41d280b70dd5137e1ca843e899b0e940a380f10df21b7c37582710c161b941ad831f09e60c0405080f50cb50e960a383a50bce196a1d2c14701e213341d242c188ce0b02266c2b901420e8437c84cd0b3e336c37784310db6159437e44cd89e609c426f83e987d21b921d2c6df028f07542f384cd028e0e9407886430a461d4c15c838101420e8413884f50c161cf426f86190b2e1d3a2d2c2ef0b51165e5d785a48a47051c38d44f783f606bc13544cd828e199c0eac3a70645051e07885e7099a051c05c866e832b08e40af4147872e0e0413883db001a02e433882390c16198c0ea8147030a06520eac6070c2204a40ac815f13360cbc334865d05da14020a3c3cb028e12ac111821f08760752266c5e7074a112605c862284cf09e41b084490bbe023c13343a581e20e942f384cd016a02ec3338cdb0cd2197c268c39d0a45133605a867088570c5c28043a587ae0f6c05a866f09ee0e92169c0bb0d422eec35d421b80ee17b421e41e5843613320afc4f508ce141a078c73b0e6e0b4c0af86410dc6134439580f10c0e1834094855b175e10ac35b8733099e0de40f240f189a21cac1cd803f087212cc39982d306f2165c078872e8b2f113c34444d184e20fa416941e58b620792169c15f0c820b4c371442b8416131c13b437386e6133c21542d381761cb20f2c0b50cc1057e39d815f0cc2165c396827103ca1adc1ff860b05da1cac21883190e021c3c39782790e6e070422682d30c3107960af86610b2e1cb41d3838d00661cca0afc5970e5a0dec1d3807d0856134435b83ed015a07940af44d18b2e1cb41bd807d074e075c07a84d08b2f1cdc2cb873304e2182c39586e3043219841dc823104221cea2cbc73b0e6e0e0437185970d6e133c2d885fa8b2f13c4138860b0e560e4c1ad86e3047e165c3bf45fb817219820adc4bf06ea056a2fcc4cf0b630eac044842a8b2f0bb43018b9a8b2328a411a8ab289232b9c2358a02883708dc55c42a186c211341ce82b905e60a2c13c85b10596165c22b808f05410b06145827909210a36145828d0581100e1d083df85de0a2c18f839904f2164420d415f86f6057c1ff40c5818a100c1ef45f780fa329a2c6c0470b1917be0858c468a7b18740c385de882310440d3444783fa07fc3d0444187321102219c0fb18f50f3e13c8c8a854f11ec64740b388661e8c15380b313ad0a9e29e89e1059e0a9c4be844710ce263c0448bbb000225ac4f28bab0c3a329c0c389c7079e177c4df44478866111c3d142a788661e8c1538867088f02dc4eb853d13c213544df42a788661e8c03b85ef13ae14f44f084c90a7a278416783690a76271c1d0828b054e273c18f84470c3e000429e89e113ca2eac4c742a78a76271c1d0853d13c20b3c1b4801b063226fc4ee82a713c917c618c801a8bdf10cc05987a28867000434a869307e2273c2f789d70172219c03e83250ba6329c10f80f51362010c4e389bf002e10cc4f045ef8a7a0ffc18c84a68a7b0b3c1bc8cdb13ba26fc1d88001061e27944e3853d08ce15940c3861d0a0e13d44c7453d8472263a291c2f3089a13c421c84670b9e181a284c50910ad0b3e21882ce89db01f4260c54f015a012c12e42cf89820ffc167831913590b3e26089b1136613c41ff82ed061e26944d3839d089a0ae423385cf059d130621884c1135a1e5400089b3016a216466d8319135e006c1d889b104160db44d4834d0aaa151a260c431134a10c400083ad1362113426088590a76269c17984ed054611ac0d4848f0bd20f8c0948569067e14f44d944ed8862130442c89b100022eec4c1897310ae181c0948baf1365130621885290f2910061af84b30801095626582550981133604484cf0a4504ce06680cb0265049e0938b70883f133420f84ec840301dc10045b384f231e2087cc4d021e310a2d7c0b910d102ce05d8000804303bc01083d10165110613c84408b4702d44314529816a0002016c02d0f41110e29482f5088514a64d582f11349148605d87a486272e3c3ce402d816a219200cc01900220f9c14c802d04f9078606c8b3f0e521c9c0f08529167107860f080d901ea2cfa06cc0d91681078605d880e81b303645988219119207842908313167114860f080d916620864464807d015a0e6c2598325009a2c44593899b0b9a039c2d141e1843223243948727101e02ec59c81e10a41168e47f8aa281b3134c06c8cef1671036610c88c90176203c1ba85b301b10c4e1bd80d906262ce405d80b9101e23241dc85d30096085412e431396822a8c0fc85a3167e0d7c25988ff01ce17e467484d914ca084c4a284170626) (q (ReplayFast.packedGroup 6 0xc3c30e8b2107aa119c3fb89b683672cbc0d7c1af008a283a0d7c227100a2eec45f80b904322ca45968cdb07fe06cc2188b2b05da0c3c49d8b09164206bc20a8467014e1022113c0b5177622fa0c9c37919b60ec4595830f1642119c0c980b5117d011615f8805044e22fc10c80b9165a011459442bf816a089c45f404589e2336c18688bf07fe10c4176830f16122c841458044844f064c230846908da2cac0588b208327064c1628b288327064c1138804832714ec590843116120a2c169861d030e13c41b582bf05da064a169c4f1175e141c52e823107d9064e1ff83b1032620141bc820b16590b1627883970176201403e8339064a329c2838b0916420b1430f419387620d342aa8192857f0b6416f838700861674056808914b9064e27885070c420634135819f0c3a061c30c80e708622c2429d8b2105161c5c38887150e260ec4171855306f21204021804b165a0b845078193034e12b41c182bf0342103c1698438867308e454e430d81ea129a175c2eb0f05011612c804507150a962c583870b39045e23384f1073a113415c85cf0b26181c27c410b84a2057a080c101169e11ac518410188d22df2058c04d054a058a037c03706fe02c42da806e81f709d418640f98202042c5c480fb190203e462740fb81f617ba080cc2d184a045c0808b9d1712305a182c10b185a309408b8b9c82170c145e0810b17710c160888304838f0e640e343338886270c4da82f9134d0c36139830d00150cae23a800b07b9053e0a7860110e2093c47243158742339a186c31105c9053e3008892829305240a7428989ea04e412782890bf9053e6108c85029a31720a5c139049e2fda0a4c14b18620524633414b8296053a175c78504f21e1a171c3b10a820eca169c3e507850ab65d780db0b890aae15b82e2854308fc3bf427d873613c41058277898e12cc24a827684af095c223897a834b06941354197832e090c122886c832f283412088ba819f0334067819681af0bf406b8856812f051404b4271889a124c42b4189831204fa12bc20b088e1e3a035c06b001d008e164802281b3036456e41ef882e210a0ecc20903fe20fa0e3c35d03b1036606c8b3e82572b3413c8aee8047071c14c85850b56008a086c00b04ae0c4408683db07960f5c1e88b9504ae1ab40f786a10d32002c139827505c61184278812b0d4e140434d85f30b9604a428382390d2d04ae1cb8365025612e2086c1ef0d42095c005827504e60b940268653090202dc08682f90d3908ae25983f483df002c139827504ae0c3417184610d5a0f2c175801b0d4e1aac34f84c709720d7c259839b0c32186c20e855b0656135c206822b03dd095e08c86a10d32002c05d80b90c5a17dc3294169844605a2089c2fb0225071e1f3827c83630e540d84147838e002a08cc4790015044e1af83f6821f09143794107809604fa07fc10f01fe15fc08081071845043e08c810f0216044c6224119981e303408c8c1281ff03e407f843281d7090c2a2400b81d600cc00540eb8bce03aa078c46d04860eda075c0eb0cad003612182108017179c075865700161bf400582ab028e03c4006850d0df21bbc1d38271071a10c435986db04ae1b7a138c27107d218e421886db05421b7a006c14702ca0aaa005c00d028e0aac00583a7071a0ab2006c00d028e0aac1d3800b071a02d466d8646801b0aac0a3800b074e0e3416982ab028e0de4078800b074e0e3412283b105da119c27885070c3a0f543fb80b50c51002e0a382ab01e20034005831519b63164362824508ce1b0c27885070c32039c33e85c50d690c56155814701d603c436c823d06f20ec466d83150da61b2c1fc86cc85a702d432642ad816a1942155c0eb0da20aac07586d8855703c415582d301d60df4156846d0d2e012c05d85d30c690ab6178839505720ce419983b7055a08fc34b8bbb0d5d0df607586c8821b18b4351810d0d350cce178839506760cfc1cf85c90ad10b4e07586cc856300dc66c42ab81d6195c07580b90d9107be34e82790d35075623384cb0a05051e07586d481e711b463a40eb828e0df40ea833301e607bc07882ab05a61c6c17987531756119c30e83d501d60ac2169c2ab0e8d0ac6155868e83df0ccc1b2837d01e607540a380f103de0f7c1588b9f05ee1c7a158c365132a0fca0f7c0370b7a0ac2079c33303aa0df407880f3021a0d9424640f381e6075c19981d506fa09c426684310c86082c2138677016a199c044854f05a61d4c11881a508b22eaa079c33303aa0df4079810d08621aec12984c90e361d3c1ce8105074a1cf2082c1ef126103ce19981d506fa051c07884cd01e602ec31840f3846607fc264836504e20f4400580bb084e0c5c31e80f3044a18941ca82f1173e168462585d7020a1172266c10d03a90dce259837283df07bc13b4333828e0df426f874b01e2075426683a50e820ccc086875486671d2c17b833289bf10c40ea448d87be2e7c1f9c0bb0c790f7e2e5812917560fca199c32f0b9604a40ca875e85b713cc1d082b90a1107560ea837d028e03c416d87070e060d943868bab0c3e05645cf86fe85b70b6c19980f106c62e7c2e583e31752010c1be814707be12342e984cd817619221efc363173e172c0948bab07c62ea402183df0ba60fce05d865087bf0d8c5cf85cb07c62ea402180bb0172) (ReplayFast.packedGroup 6 0x1294251850d004a034c5bb8be5184e0024084801b01dd04260b78175183630bc0f1814281df02fc20b802b07fe1eda05fca071412283450583ff04fa1eb2004c3a706ee23cc1a98008804b06e408a811d0212001c14e80bf0a1a0e9c0128bdd17c20ddc1bd822503c600645f140bf8372067c24083ad05aa0c0c2d3853507ce10c416781510a9615dc1358231003314cc0cb4007894a128c250850d0032001c67282af03a62ef424083ad037202fc077816b02e22fbc0b7817318de050462a417199ca074c0b88bf117ea2fb41f2826c82e333940b7813f002331c40088c6c81df3394084811d02e2105c015829d05361fb46298c97042a03ba0b8cac5159e2b2c56680c1873612cc1af83ba800f006400084a50946128428681b9003602fc003816b02da05bc060813f18dd05b65f38bf1029a04fc5f540c1837205ac0b7813f018105ae4ff8a03140227e41cd835f06e50306638801108620a0463640bf92562434497803308da210c29d8922800f04540038be5027e10c460d816f13fe105c4f94007823a045400d829d000e04fc2188bdf13e62b145678acb159a05b41664007853a12041d682d5060616b40b88431017e03045658007158100965ba8bdd17c232f40f481e70049006625284a309421264286816b03a633945de82af078a073c17782c919962fcc6048cbb011e0062164c11d053a32845628acb09662b320b5c1b9094a128c25084990a1a006c1e2816b027e0b220b5c00102d6332c0a68c3e878b24b4495892f124a2e5c25c839b174905ae00d8115023a2fa461e829d086227cc5628acf15962b340b582cc85df330c6638c9b023a2e5a172c14d18e50b266398115183909d616482f905e22b0a102c7e9040a2922139c27304ea0b92164cac705de2b7a077c0ef078a10ea120c2a304820b22256ca4913f60384493440386ba100a249c4931149125656a8ae904f22b1a23bc085001d11ae03184770b1d0df61be8ab3046629d2213c46b08d2109a235cb4b08d628a204cc0990ff9077e40381df0ff1124e56a84d515e901be18b806e858b231416288d8891b1f8c26a87ec89171ebc26a87b6890f232446e827911750f7655783dd14490b6e05082da88fb22e413c88da87f30fe446e4479873a10e2202c4051191106e23e847908362bfa23ec8a711d608e444a4479848a0944544445d81b211744468239113d11be128824515191176122825115010fe61fc88ee86e7131c2788372888f2a2c019888884ef2c0401988aa840722a413b8843040621e213bc4f1114609dc454431589ea0c5430c810a888710f44bd856d10a910ce5428a8b09662a32213c4671431107620e883108a6202220ec44f08a22032207c4e904551026204844f08a22b6a204cafd08a62b5a0c5c5650316042a200c40108d2119c4fb440195c211b44fe42a586d6132c15242f3849e0f3a08bc2f3022d0a96233828b05490fe647888eb119215ac45d42c990a6090c43441478016013407d814684db0b2413643f7839213821fac2d71025069610481a487e707fc23e8ce8835306a4262824308b104160d484c508d20efa011c39b02090046008802287db0e6c49843e7890e0f9a166c35f0a8d01461398050851b0e64166426f84de0a321f4c39b08010ce619c85908043033401043e782de11ba069c02901a50f7e177855c87b7063c0e8827e85cf02d4478423585ce28c411a8abe81e311b429e80f08797242c0ca4321864202be15c80ae812f01f404b405187960f6c02843dd82722752153c517054d0f5e11c889282b7088c1c084bf02b602540b383d6815f0bbc05740fd806e108c2ec80fc8553088c25f83c10551089e11385c301650aa625f815b0446176c154816087af0aa427543d186c61ffa173c24305cd0f3e236853d13450f0e267821709d50b96172800a874b07f4103891887432acc514813913b10e36303838b8742178a1c3c243048a21ca1c2c239048a225a1c1c281079d03f601b831701f90df611f823914710146195827500a2002a1abc1fb132d0d5653a895301c228a219cc243047227ba0ccc42503310c364ec81ab12a5066624b8198813b133c2dc402f80fe00bc04e402586ae0026004802485cf08e44f840c3818613da16fc23309ed0b66255811e858b09e445b42bf808605da144c31105cd087606d85be83eb08740fa8b4308d2285a113c5c308a22d6210ec8f516b507d623684671439060602781810335049e1b2839709e609ac2bb85790af6039c2ad815909fe1374245839e81370e0410e84eb0136049c0fa41c389960a220d9c7450e86003a0d7c0f901fd064e1aa834d04421094275404595a6089c45f8a9d166208e40228b29035e02240568043032620141928ca7161203d45908385165906be5698227117e2cc40228b2914ba132c5978397017620141dc823100fa2cc454e84f5008a2ca415f8325194e070c21f4193808a2ca405d8ad2808b2b4c5978b31008a2cb40d78193100906be162850d03660c3445f4045965e2cc40d78a5d175e186c2ad82c509a614441068b090b8224ec0d988bf165e1c5c3898045141e0c640da82d38096154a162c3b3036622fc38b87130b1d06ce0d98ad2857f0d8c1b38b09064a20120e1c1c31611089e0d980b9165106ce0d98b2b060e336c59641b3966206cc52e80b5100a2cbc1ff8baf05da))))) (q (q (q (ReplayFast.packedGroup 6 0x10743fd881f1012205423c839b032d07be1718119066a10c40f7820d0d22163a106c431066a0b8c0f78bfb08b604641068225073613fc3038129044e0acc0928b1d03662cea113c217177d089639f858e841b114c38e858e83df168c22d80b5118622d446b84530365065e13c82b9032d07a60fe8bd483cf07f41198bd483cb0e6c19841e3901e1e5c3e9804509e2113c1cd84ff0c0e04a42df81250f5e2eec3e041b3852e09e414081b31795071604884e68367023c60141978a360b2a0c8c55901ce1bda0c5c08904b9061e3bb8219105d05d63cc84d10f2d05ce42d84d110b905c65d7823f03fa1162053c467014e17a4239416f889a11e20b6caa509a201120b5c88f09a222320aac7d509a21f4a0a6c8771756220a02ec05d000e16ec25340df816a231202ec14d01be05ac00383a70a220b8c191805d0ec2163a02ec3a7064610c429d817102e60b8c0b685750bd209ac0fe82070126017439a858e80bb14ec21882e305da119c247815508f62edc5e3805d0ae609720aac155177605bc5318267066a089a0b8c1ad016505b60948171154e16fc21e816c82e708c447c823482e30f8c0948195152e1594550416f926e295c0f28a0a82db286c5dd8a6882d7053400387570eb2163c171414d81be053417380b3035a001c05a82e308620c3c45c88c711a2058e2288162829b001c05a88e881bf037c003814d1069058e2b285951769053641c837910621f740a6880d02c618740c384310a761ffc2b2881882c710f42df87cd02a32eec3dc414d8ef610c41d887ff101a0c3c0c58818820b04e408240f184720aea06fc4d3015f001c288406b806622b2003c319000e01ac28680df115208345658b0115b20c9c02180011516338c30383e3015e013457140df8a1a01ac0038b0316022b6400485f115d900261ce84f1063e000454582510142338c2b1860713fe0e2c03a8ae2800f01ac0038b0515ba083456780090a4a2bc2004c22b01be1834675800880cf0644455400780d6001c28683190862019c00d8001023a011c29d800d0096002c12e808501e21bd4007411d806609dc44e88a3113e13c408e40f189e2003400d82310b0e18640738009150a03be671804480d709ec28680ef01e21d7c3ae8007106e0c641d88067069a02d4477804700960034007806b038a0972078c27b041a03c427880ef000e14340a683190a76011c1d8806700960034005834d04621304042800f0e421c1439883cf0d49053607880ef000e14342f8820d09e20c641d880670692010c3408151016a231416288b710ca171422986070c220f8c09484ef070a02bc28382d1029a233a0a8c68109e21de4410880b0ffa1e8412282790b8a114c303861107c604a427780af0a0e0b4440b814d88c20aaa078c27b01de14345b780110632083458f8327001a08c429d804b169a28b459e83cf09ea2aea008c011106903be077820d0a1a0e9c078814d06460364292831907620d3429d80470982021400781b30e720f7c385414d81e203bc1d38323063213c400d83b1001a0d34118858704221864073804709820214022800f0b8a1a2a078c0ef01e21d843b18319008e0ec4007834d0287021426040f181de083400383a7098e0c8c18c853b008e0ec4033834d00961304042800f0e6a1aa438480f10e4903be106800701de0ffc1bd8185093e02541a7825f030615f40e78143029202cc10c885f042221a20a1c3a7088903be106850d01de086418c801b021222ec44d88dd02830364279811d881e0022084c4f1021208e45d582110c32217c08dc0450223039c2e241098ed609f444840ef841a02cc07783190066006c3bd88991172236c10582391756231c30c862108fa0e642ac818d0b4a09ac46881a1085a21d2077c2e7107103961ce804481a71fc43f782110fcd02fe2c380db0011015645684d515b900ae246876c803320dc05a88ee802302d4476400780aa001a006c54f069a0ec2003c1bb000d00261cd8cd6800f129428684990942128c003800903720eb421883b1003600641a680ad027e004405f802b05ba00cc41e884f10a2003442440bf97ae2e645ec8b8b175a05bc0a682a280570ec409f843100360a041a680ad07fe0eb40128261170a0a8c05f8a2f145a287c50983870d05009601984170ede22ec45c827d1161004613b80250066227400881ef17b100964ff8b03159622a45718ad909e209641e7401982c60d241d84011914222b4236886a800f129424c800700130e9c1d88345069210ec17483c707920b0c1c840078012001c25284a3094214340dc8011002e006c1ff843100320a0409f802505320bac0478c04804b32e461c814d18d900460dc8009000e128c25084990a1a0e9c1d680110236332c61f8b83022232740698cad0a6611141728240802310c40dc8009094a128c25084990a1a0ffc1d8801b06920d3417480ad050204fc0088bef1982009461d4011827e0eb4008816d17da0a64167401185aa00440b78a0510de00ac245402598de05340b780e48013001c25284a10a1a002400b81b9027e10c400d8019053a0a6c012828118d6053465b4025986e006c1404019927224dc48789350486006c10889328013045408e8007094a128c24c850d0372009408d8c2b16f230f4004829d01a6006461940d383c6166c2e98224804b06e408a811d000e) (ReplayFast.packedGroup 6 0xfdc04b4117895612cc0c7885e8213001c430410381761f72072c519037a317a071cce315b1037e2c7855281a706141bf88b70b6e231204cca250ac62cd2047c31f0736115203bcba70c21019e43e88490466166202ec6570caa0fc44484057843207641b284b300ae18342ad8ce909b220fc2068413082e0acc1d7887a80af23fc163888c80ab0fc446a4053872e147c17b867e805b05645cf88a0805712ac259818f15d100961268570803f04e44f4401981fe19d2008c5e10a3a0582004c269190d001e0038165001100361408ca28013003400383ad07d60024008843102fe23dc3c9801900aa2b8c57d88a915b22a2c02e8aec8033006400f80b510161f6c40b818700ba208200fc02d11cd004600383eb11da20d405a8b00801b003400380110f26001c1f583ad086205fc01983f9021201da008c00d000e02cc0bf88f708620eb40198067004a23c2006c0070013102c1a680ad00ae0eca003c007002200246008431001a134c66d810305c60c3c08b400d88621f843f183ad00561fb4006853b04621f94145853b0fca1fc426382bd0fd617c4069401b8b0e17545264009803e10c40298011075a143418c801b026a05b402a807709aa0024576407780aa0474454406587360392029c01115b6014c57e8431159a0bec1b580070bd6000422d8aef050210241cc8279196e01941878c8915ca0ae414582670912038a029c011075a1434580817300cd004600f827b0632006c21880530a1a00440b9807711ba23bc44d8141117501de01980b5106d01864f1821910d1014e0088839016a04d4478402d912e22dc46783cb1189009645c88d1118e23a40d681628023004400fc061000d0076265807708050046003805f004a04b4286838506320ffc00884f1000e007400f80530a8611840168174803f04b400e825f004a14341c2831907620d641a283ff002213c400d8431000e0e9c1d6801f00a611140168385011e141c09281a108c2066c4f5401f80520a0464182c5016a026441088170882202a00ec025025a14341c2831907620ffc00884f10862001c1d3801d00a6007c2a1401d810a0e141a6834b068a13c40058445003a007e230802d0a0d00760d981f3001e007c00e8388805b1864073802d0b8a037c40541b38392084c01e801f003a09840fb41758a0e0edc27884f5099628fa096c00702e6336c030c06105c5032e27a822e80eb074c09684ea804b134c0128ced07fd0096019817509a6144418c801b0212134c288831907620d641a6834b003600cc2188175016622643bd88db11722eac27a823904160c7c31081a7031a1034012826b109e067c0d0887500ea234414580cb110a084c1fd80e9839603a20bac4d302e7144409ac0070632014c193411984120302081c7eb0a1a1fb2057c1290ba9018e10480f080b712dc258831f06ba09bc24e400d8a66016c006405d81420c52003c05d000e040c03180af0b76000422d87eb08120d1a08bc7f10fde1f8c3f281170231040e218806300ba001c05785bb066a0b8c187810302331fc43f787e30fc21f9c16087e4820700040fc817481970e8c10d409f8fa210f43df408f93c6110c4c6406380ba001c03186ef15fe023c218853b15922b84544817315ae27f427a82f2811f018c02e8007114e2bf41718a8908620c3c56b852500022b841ce8ce315d60ae466a406380ba001c04f808f015e138c171811900c6163c06680cb026a040c339419784a2093c435405580aa2c0a047c09f000e144410b800700ba0004204809f0a22116c2718197021e16ec11081cf011d04562008490811f2f146558bfd1862023c08a8780832f085c12f41738a76012c2358326813f027c02e80070a220de42e382e30bce000422d858f08122efc31b406b80d62c0a0b6cad90066227a04fc16d04be001c288805d05c6027c00081730fde05d622d8409177d05ce0008335013e113c22d8b7b177e0c3c0b9416d82da14cc02b800c821f043c5838a5082ab055458241738fde1f443b687e70fc61f941cd82da82ab11bc455410f821e05520b6c05d000e144400085bb08b610246498bbf0fe205ae3e882510ed905564cf887880bb001c02e8510814f0bec138405d80ba001c2dd811905c60c3c22d8197014e0b3c0aa81750f4905560aa84f305da0cd40b5816d089a215c11386070c2204a427781731392274415c828c82e71344092897482db1a1c2c7416b816a05cc4344155932226142688986814f065c171830f05da0de42dd8335086206b40b5815502da078c053416d89e6113c0d6839d19c609c43038611081a04a427783ef02da155c272881a82db134409287f510221f0c0e384ab0785029e4078771014e200a0aac1550fbd05ae227845b05da0cd40b5822702da13cc0e2839b0662181c3098129031a07840d981ef03ce29620f7c4d1024a294a0f0c1e10472057c0928a5a838b113c0d6845b066a0114671860f0c260f540c6848f03ea23e4118834717a905b60b681c503662a642688a92838b07845488a9b146e13c4152416b889e0bb40b581ef07360cc43038611025213bc05a820d038a234c24384e4838b0e6c19880b50c26063430883ef09a208e445781c517a90836464840502be22f20f7c045016a237426888ca82d702d40b5889a82db05b4555419785c60c3c17685bb066a10c40f788330f3e)) (q (ReplayFast.packedGroup 6 0x87c60a842f002e101c6468c9f195e06f4104825b10c903660a3814480cf181c308812902b22eac0bd8b0c80a70e5c000851f0c2205640bd8ac0802b021400a8053017202ec319863518fe1daa029c4f1072e00043e8844f016e10e4444860701122eec2a78ca7025208c408a8506802b001c00a80530176019c5d580d919a1019e30c80e70a3e215c3cb4053800e000428f86070252014c668836508ca035c22e4015899e0cd410b8067017208e405d801508520cec06b877101b302245dd80d8802b0e5c30c861f01ce056401f851f02f612ac00a879481b316fc0ca8ca70f61019e000851f0c0e04a4029806706ce02dc06b889e80cf1f9c1ad813480a716fc0448bbb0a9e08c40af8ca713ed00ee011803b15fe014c05d80d51065014e01d8aff000e2ae44ef802316d608644758053017620cc2e983b9177606245158139043e0392029c1a1177628aa01dc0230076019c02980bb01aa1f7a029c33501aa02e405d877d0f4a2094044835b00a5019e1cb806713222af422781ad061202ec54c84af0fbd019e05c80bb00ce06141ac80d701b1019e3be88370f4a02241b28053994e014c40d403b951e00ec581833502f900ee1b28140806312ac1e04023872e001c0188515004600ec2788067056602ec092811f047e1884255818d13161f640e2826b03fe05a455a406780ce048405c80bb10ee03d43de412189e20e5c05d8125023e186425580e70872113c0b4879080cf0e5c033896f147a113c0d68219061221dc05d8a35064a1ef2033c4f1072e049430c80e7087205bc22789848077008c55c80230062264422781ad01761f7c01d8abd01ea02e444d403b872e0864184889b064a2a62011c007006214541cb8023017200ec15980bb087a047c30c84ab01ce10e4033812102d21dda090c0f50241019e159843d0c4206341cb811f095602ec11c80b9024e239c3bb886303fe08440c7821f00cd049e1598397087a18640738439017613b4090c41d0f3d00ee0188007004602e428a803b01760cd4093814d10aa04843b4414d81ea1f141ad80d70f81049e11c8397017210f408f80c30c3212ac073851f002e066c11083c1098100ee05c8183007605340938854830708e401d80bb09da18543c78429024f036c28f403b847202ec21e80c30c32039c28f8857002e087c3cb4023804600ec05d883301ea02e4475403b807602ec05c88690efa048611181b280770cd407a80bb104a0d6c06b880e804713cc01d82b316d629ec05d81ff004620cc1f0829316b500ee01d818300c2147c0d6861301720634477826b03fe221a01dc397007625fc53e844f035a0c2405d8a59064a1f3a01dc4ed017608cc41b87a503fe13240d68126806300c45448031151e13c401d83971466000422784390c0e04a4090888880772a3c5448a33072e000422784390c0e04a42b385d5046223e44f6403180620e5c00385150076097c08781b503aa229c15980b703821fac30c816901ce10da0eac001089e116c65841b595fe22b405b87f1055205f6578835b0283035c56e403b80620e5c19a80f5000200ec0a082b3087a186407384090871050628f8607025210f404f8367036900ee57f8a5115e207d41ad898115b900c601d8031088d00ee018810f000201ac00d861901ce147c01ccafb0066229a018c031072e00045478a8b19d628cc544844f09960d9421c86070c2204a40ac81d50ace140c0bd839f150627b42308a7f05da1062018c031000200e415987bf14a2147c1dc8607046204a400d4039800200ec01c8aff0fd62bec2ee84cb00fa008c1ed8aea8073147c303860d0252156c21e8b03007224ba01dc1f50076087c3f5403b872e147c0bd8607025210f43f8803b159d00e61b2817c80630d9c01881f70002001c01c826515f500e61b380d70a3e2484303860d0252156c21e817d160500c6003850f000200c412e8039056629444f3821d0a3d00e60008367072e07d41cf82ed027e153c123834d06a627fc50189fd08e2050401c828e80630d9c01881f7856606d606b8a42806300040fa8367072e0e7c17681b5009600c413981410dda154a0fac5cb0b9a04a4073843d0a3e2bfa0c8c0d5147100de0f3844f000e0cd4554823d0b7600d401b891b152a13dc54f81910aed07be00380b51125064617d82790321079e003898883c70234003831283c3001c0f080a7046e30540f1839b0662184c0c6826b03f2079c35c87c70d7604c20f3cc15046e001c053839b0662184c0c6826b03f20b7c3c486750cee04c20f1c335000e29ac4a482df0aee039c42b8044814f30543ce8017044617944d58415014e26e20f0c335000e1dd408488d510960e040c2839b10fe0cc419b82de839b087c3ce41cb81761daa0e3c0b91131027605c88e881370204111809d039a026a0e2c1ad0356247410f87d883670e5c28f86110c2605640c6817b043e069416f85e510f506962f2884483370cd4431885f06b6035c42d417f8ba6010c03e8ca7064a27144de8321135d05d617f85e5159905ce1ad8b4482db0e0403a8094804b0284012416382c61f420b2c00719a1058e05b888882c3138463f414186ce0e5c28f861102b20a7c1cf413581ae1f8a096c07d07b60ee411885d3072e0d94003821f064a013400b8333073e17342eb80e7031a06944ac83ed12c5025e03e837504fe) (q (ReplayFast.packedGroup 6 0x540088b61105a2be44ec844f035a00ac5b2820b06da007c53a837d07e60fa45ea84ab16ae15e40ae855b06e20a0c58d401f800e02d4472820b13b2007c5dd8549067215d45ea402b800e2be44ec8b61066a2d5c1cd83310c0e184c2a4818d016a23940158a7506fa07a2015c00715f22d8400fc08913b206b45dd80ad14520ce41d08043009a109c0bc4011802a001c00f85150022237c579802b04322d72015c007066a2d441cd80b5104e03540b482d9056500460038515003e00540088031005600dc0248219155d00de00a802b003e001c28a80110062012401b81908093001c543402b802a007c0038515002200c4024802b00a60c1c4ea40538022005400f80070a2a00c4024802b04a2113c10c821f129e030c538821501020ac458b842f082a116c666402b800e2bd4000802b0ada113c06d84fa809300540038011011a012400081cd014d01260088223002a007c0038515006209440468049035a03542dd816704be07844ed812f190d012600880070a2a0aa400a80d500a500c600388a5009208e4084803111c2084407888d503fe121443f4031855223541cd83310c0e04a406a80308023005400f80110092001c669804f800e1f5a024c0071125004600f80150022012401981648093001c45288e10eea02bc0844011802a007c0038049002214a43ce4011802a007c0038049066a004430c80e7013a0cc405a8b0a8023005400f80070a2a012419a8ccf09e216fc08581c10a0a141c1a0833d08c2013c02c80650021016610b80b500a5004622780a10662181c29785f5016a02a415b8adf008603dc24a8010809f113c0038515002a1ecc40987c7009e0ad410b81df0023116c0088cbe809313c400388a50eea042411c833511aa0e6c1b083310c0e1844309812907de06342df81950a0e2f5443888cd08c2024402782b5065a230413c88b2807301e418f80a106ba0a2c1a1838f0a620b5c1244031887a21fa00fc015000e007c03e803101ea0ee41ed8b5d046208445a84031803e0da400a801f01ea01f41ed83b9046200e4003803119c2087c65381bd084e0a9a01cc00715520844557401f802a001c28a801f15e62ab44e9882700722d745d5861901ce338c59940398072001c19a8b510736274c5798bbb056613040b8811f009212ac11083c08073001c5798ce102e20acc044821713a62ab4511813919c202b409f8c6318be024c02c8bb0803f001c00a801f150e1f5c0f381ad02e228e40638aaf098e082c0d48038818f079c2278007150e0cd4554839b0872181c09480eb00732eec4f7401f802a007c01c8007018e2eec072879d04ae25dc4ea84c101820ed41a685391395039600381ad01ca20a40b88a7081cb094c07840c795ea2eec3f4836d09e2014c524820504960ed420884ab041e2b1a01cc01f000e145400a803104720394063825d0a6604fc0218c69007202bc1ee40e5800e1e7415189d5098e082c0d440c7811202b4021808500620eac0038323007202bc3a48c7e815f082c0784039847220a43d984c7020900c6003800113f6113c09c81a30b7e18642a58152803f0cd40038515002a00e400f8bbb00a6130404180af175e05c430c81ad182a039c4e58221006223fa057c047000e1ae435d800e80a702745248607049602ba00fc015000e0cd401c851500a6097409f80c719c208e40b88c69003e25da063c00113f6091c5244053802a001c19a8089010a085c267854f015a07cc118804300a616fc23486190c3a039c1de816f013a33840bc81391371027600081e515d1014e0868c7e8073001c3ce881d0fd2113c1cd84390c0e04a45d785bf0f8e2eec3d94015802a00e4029806391e202e458240538072001c28a801500a602cc063809d038e08e405c821f109e030c44280d500c623b2063cafd11562a3413b80d50552088c5278aef02ea132c1ad83931209014e01c8007002a2e4c01dc0bb01721dea01cc01500722db4029803b1071014e00a803901762c1201cc01500722bf455b84f5047202ec418807d01ea2da41ed84c706ca2d641c9843f064a329c4ce4039807600e400a8103151900e601c803b80fa001c28a8015064a329c1b4810108f6267418d8cc88073005402980390756011c01d8bbb009602b41a680830646057400784ab0eb6192c1da86c08073001c28a80b300ce041c026810108f631d409c803880a700540598053007216fc23481390346093c30e83bd02f2010c033c0ad031614ca029c015066a00ee5dd803b087a187c0ac805307262bbc05d882280a7014c1cf832f06ce208a029c2fd101a02ec56d403b949e02ec3e640398f7202ec500402385da10fa00ac023007600540298081042a021406a848502ce02540f980d7083600e405c88e70422235a029c02300760054003851501ca014c25a80bb030d014e00a80c7004600ec0038515010a02245dd80530176191403340538046005404286ed00a5039607284b5017202ec3bb40e5818e085c267808501122eec0f98066818f1f6405d8a8880cf04fc02980bb0f3e1ed409c8ca708f603cc40a40538dde31fa00ac03b0046001c28a801501020854042839701aa0614242809502ce0dfc0f9805300ce02e406b88971122222c25980c681af2eec06c4067951610cc0638a7e80a708540c2837f06b203541cb80d700a602e411c80670a3e) (ReplayFast.packedGroup 6 0x8e410a831d10ca084442f4023800a088c00f8397002602e400184f30022008c19a885f10aa03f41ad885905420be442d402381aa001200fc00509da001400d801300060e5c5dd812d02fd006e07a80048027000c00040058006000400280b90ec9001600180010a42000c00080bb0026000c000823909e60e5c002878f0f42130408f8211069a12ac0ae879a8027000c00080bb066a000c000823909e60e5c00886270c521e6c1ad800509821e3c039843d023e0a8430d862109560bb40ab818d0326005c0fd83a904d61e340cf82d2800b02245dd8ca70f1a1e6424187968007001c0028513003e000c00984ed04be087c0358b13017223bc01b805703a2063c46e4013830a0dfc0098023006602e45814013842a02040b381f3012a021406b4003800e0014289801f006a13b412f800304a202e4019801b0c32039c0714003843e02341cb804504722ffc01b81f9039e07240e88c35192232cc009806900e214ac29683290a7e0324001830b087900de64a81d9006e07ec4414045843e196c32c83f1040500d610a8081010a059c04a85e503e6035c01a80b900662b2c2db8ad8806b08542f28485043e034c01b811d04722eac104830a805b10941fd4005803e03d40028223002203f401180b9159e16dc56e4023917616dc4644005803e088c07a8381030a097c04a8011005a094405080b900be087c09e83510446059c0b683cd070206141cb802302d2107c64a84ab006a0014116891503b63142011c223012a087c09e807f02ce05b403d8381030a03d401180150016014c02284eb01fe12ec25e86730656256c0ce4023804624540e1890c805b007c111801101ea0e040c2825f012a017c07a8223043e00dc0b3816d0702061403b80f9005901de07a8223027a01fc10f8037012a059c0b6807b0702061401180150016014c02280fe80b30d6c1b188b080a7125c0cc80cf12b5011606681308047028c5b98022806f06942db88468047088c0b6813f004500d60d78b87060900b60b389da8047052424d80fe803f007c0118035005900ae00881b70426133c212802a806b02ec05b88ac805b008c00f87f101721df2015c3fb032603a2011c01f0022008c5dd802b01761bec37e88fb098100ae3278651009606e42a9880f062e16dc40040238046097400f853300560d9c05d804d15ba00d4573402b8046097409f801f00221f3c3f887bb0476068409c824718ba1284407845318cd008e042801f004602ec37d86fd18fd008e042801f0c9e194463f401f802200ac00f802300ee02dc0164023804602dc05d8879087a186407380928047016404e854d0252009421e8768803f00dc1b3801f005613cc1cb801101760114671804b11f206e407d823114861b7426580230aa5011630386110252056421e839f0d621acc176804b0372154a01bc01f005613cc1cb8011006e0dbc67184ab0982012c47c81b90c7a0d34118815d0f8218ec02284cb0aa60d6c0114037872e181c308812902b210f404f86310c5e08e4214833b009606e41cf802985da154a00fc02b003e0974299813f0a9e02ec1b384f3072e0044003804d006e093c09c8c690a2600a430c861b0c3e039c0ab815906de338c1cf84ab032628841008a428053093c21e89a31489007e00884f30056007c30c80e719c609742a780871202051c31d800e803f00a421e85070f4e11844d1801e805700440158053016e022c016c3670176227c2db8ce3113a1844148802c8117014c01582610115028e11c8196811702dc05d819710d6022c049cce3113d022e09c865b0cb2001c04286070a9a04a411485fd08ca06fc2618cd1042e07c4045800e80a700ac008805300ef024c05186070c2204a40ac84290676029405c80770b6e2e7c3b782910ee50296051812908520cf419d84f3072e1db405085f500ee0c0415b82890fc9028e11c816a80a700ac003826100b2093c09c80530a262e045bf844518d1014e10b80d100a6118c02c8139049e085c26781f1037e08a42a6809d8c0e024e67180778fc602e43b840598f5602e43b34053889218e2015c02b06ce022404280071776329c09f81470176014c2898037027231fc1e983d90dc211fc07940538112011c04284cf042e07cc007403793ea27dc01ac07719c500ae5dd802b0112029404281d709e60e5c0a3854f194e02b41188043006a04e401b86190c3a077407383bd0ae208a41b784390146032425483e50896157c2b0853700a6068405e405382f205dc236863f018900de23289a3102d00d6023862b001d00c623683bf134500ae10b8089099e07cc042814718fd00a6125824f0f4d007e05887c2802b11d40c082888023001c00a80111562001c00a801116be2d9c57b8239003e00a453980c3043e2542014c007002a004457b801f010208545af8b67027a0f6c0c2809516c62d541bf802917562c6430d845702262cda00fc011000e005457b80b316ce08e427a8b5f1056007c53981fd050e049200fc011000e005457b8b5f016620ac5b38007016a238c00f8bbb144d007e0d68007047211a42df81390c3a02d41de88e30b0205e2008c015000e00445598007002a00445b0801f15f2276422781ad00562d9410c88e5077201f41ed823116ae12cc1af8c1907e607e453a80850ea22eec06c80948057023407a80d50b7600d40f0401f800e)))) (q (q (ReplayFast.packedGroup 6 0x440dc833516ae1d443a9804b0056154c186831718fa2c6c14285b2802b00040038003105a002c0048bbb001f02d4472400b8002001c001800907420ce405a88e5008e04fc0058221042e0d5412e80ed1881002e00080070006002409f83390742002c53a825d03fa3182005c001000e000c00480b511ca011c3a8875308ed00260008003000e2be2000c00700060004004800b002a00442898017001e084418386670cca015200bc00f0e961d244ea821f129e06ac00b81b900de2cd458b857d07062d4a00bcaaf11c2028404c89d4802b002400380010006124a005c0030002001c004800b09e2059400785870c32039c00a85c50066230200ac00704322182007cccf07ad002e00384928013001c2788003001201f41dc83db0462002c10885871396046c30c400b80060004003800900fa0f6c1dc8231001e13c400584ec801f13c40038af5017e2ba2004c0070002000c0048015098e003c12984c106fa03041a685870c32186c073855b002e057425584db004d005e0038aa901de272a007c047000e02145dd8339028e161c30c80e7001e1b3c3468ce30e310056278800713aa2abc0058a71087a18640888b3480172abc11c89d501122eec65380ad07ba28945a38043034200c2004c047000e1ba4375800f11f6050a002c35d000900062788003000e00040f38021009228e45d7861901ce171454f4001803a008412f801b000e000c02f80170022088c0b383350002088c0b383810b7601d409e807f00f606e410f8015001600640048c94803306e40038053003204c2000c4f10746001c00086e714922294574843d01420e6c30c81dd01ce023c0658ce309fe00fc09d84350082016c563402181aa006a00ec0f50035005e00d83810446000c00380f504c20074010821f00020a8c4bb802f002e03b41ab40218036001c00180f504c2007402f8021087a18640ee80e719c6284401288c0804327a443f80a10ac6297a00ec4cf0135006e0018007003600740f38049009e008451c8171016a06ac449802b1235008602481e7000e28e401689ee803b006c0018011000e00840dc802904420cd4015825f002a008c0138007026e02d443f88d5119a230400e88b280470cd411080070fd22ba44528a4915be0d840118137158d00ae00881b90442109409984c1008e014409140298022008400d8003000e00a40158027016a21fc425817103562e3a015c0110042000c00d802909e200040088003000e06e412f8015066a0182014c0070982011c47c804b010608c407d8027005200ac346800e8057001c1d284f100562ebc0b886190356039c671893c8057001c48c806514bd00a6374800e804f13c43ce87e90f8e0ab440340218036000c0038027004200a401a806b005602d4003887f10e200b60d081708057001c4fd88a5149202840e14029802206ec1108425026609740a389088043001c001801b004e09740148021007200dc015858902e202d443f402b924e2294524820103d60092010c007004e0974033813f00420134016802b000100b627880070b120e940b8826b13d21744533402b93f612b44cc4029800e1e743e387b3006a1e2409c80e1027e0084620402784960ce4524401b8006001c014801b150e07bc3eb401b8056074c008803d037200b40088003066a00a401584ab000e017c01e804500d600440018335005200ac255800700be00f40e98085042e01140dc8007003610ac2118027001e00660668018808b13c41d180070eea207447f80a1063e0e6c303845f01ba14bc09482b7068202a4283828907e900ae0148335042e133c0018011000e0ff402b802b00ba01140088003066a00a410b84cf07fa015c015805d000e017c034806b971e0002034c335042e133c1fe805d003713c4003801b00c202d442588c1040e01960d584210b8901860328ae915aa229456f831f19c602841c6405f999e08e4452405d89e2001c3ce87d70eea2074050831f0736006c4038813071a171202bc0290006001c0a78035007a01160f78a86807b000c0148007029e00d413080370072085c09f813918c202440a5403983c6000201bc00713f602d44384035800e1e743eb87750f6602842b188068053021410b84cf0112011c0f98ca70016003a011c25109e20e6c002401b84c610b414a803c800b01e4265831f074600e42c140038006001400d889b0172000c547801b8036008c0028003002202e42788397043e017442080290232225a014c05d06b6088c06a80fd10ee222c15082f91119006e01184f1000a000c1cb844701aa088c0ad810f146617942658a7f02e6006c21f40238006001401180b90395008e002800302c5001600280030dae1b6401187df064a03d404b8a99157a2aac25981b11545008e05d800500062a3a002c005002701f42768085042a059c04a81f301ad001600284f1000602ec31986350026007e025858c8027019c3d4804d0fa6090c24187d4800b004c0018a8b06ca13c41cb800480270cd4009401b85f22a02009c4f100060e5c542835b000b1b243638011000a130451984cb002608c412e80ab087e06e401440138d921b1c484400581122eec653854f13da2a0c11884831501000e00180050036004c00f806080370014001801b0b5e004a002c023003e0e5c00980b9000a000c01a886510aa045c08f40358172) (ReplayFast.packedGroup 4 0x3d403e83b9160208c41ed84c706ca2bbc1c9843f00fa00040038325194e09d456d4003800602ec00080030076000c00087dd047213d4059801100121f3409286190c3a18840ee83bd031a002c326864b0372012c2a9880d05da0c5c1ca83d10541002e3ee87b9034204e4135822903b60afc0334009800600043ee80b30112054411c84f5034204e40568ca7008600c440c40038002001c5c980010006004437a86f90372012c06f400380022a343f78a01049e02cc09c80b7115613d40018a4f04ba004409f8533009a2b6c572825505e22b3418b8c64800700043f780b71156021400086f50df231fa000c0090006001c00080110016003c3a887530372087c4a9830d167201bc58d857d16ae09e400a8a7509da0df40fd88e504be086463b822316c9005606a82810a26322a007c00b0002001c00180090672087c4a9800f14ea13b412e835503f6239410c8b65044616ec5b98c48801f1d4406a8215010a2d9404a821901b22392005c001000e000c00487510ea620b405a88e5003e0004003800300122acc416800b041613cc4ec8a2906720684135857701ce171459c400b8002001c0018b650002001c001882d00121d443a980150016072405a816111c9002e00480070002000c53a81fd0016003c0018007000200244ec8b3908a6)) (q (ReplayFast.packedGroup 3 0x2cc0088a2700ce068409c8043009a2cdc5a4846d057205e42a883bd0a4e1874170833f049e13d428581ed08c202c45a440038002000c031800300022c1400980bb1071000e00480050002000c008800b0172087c336866f1132213c47684f5047208241b2806f034e105c45c400b843e088c19a80d5027a16ec2f2825f06a6002c13180b91132236c44288b900b2234427a839305ea0a82005cb730172213c442835710e900260098002800b000400488ab000a00cc5804005800200240018011066a2bbc1c9822302aa22ac54684f50bca03545668adb04be293c00282f902562b94188800c8013000454684f50006) (q (ReplayFast.packedGroup 2 0x2d9c57b8ab104721d3c3a68013043e06e44718951166e01bc2be830703562c645aa8b6304f20354140825f190500260598a2715ee2d9c55884f50026087c471895101420c1c0368b630ade04f406a815700e629cc0fd83a8800b001c001800115ee1d3c3a680b511c6007c000800700062d9c57b8ab10472) (ReplayFast.packedGroup 0 0x4003800301660044002882b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19963 : (runProg 6 (evenMask 217) (s19963,get4 s19963 0) p19963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h64 h70 h72 h78 h90 h94 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19963 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5028 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1421,(R (R Z5549 u96 96) u126 126),Z1421,Z1421⟩,⟨(R u49 Z2579 49),(R Z7272 u74 74),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3863⟩,⟨⟨(R u107 Z548 107),Z5254,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1779 u66 66) u102 102),(R (R (R Z5709 u93 93) u96 96) u102 102),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2840,(R Z7651 u64 64),Z2840,Z2840⟩,(R (R Z4330 u86 86) u96 96)⟩,⟨⟨Z994,(R Z5321 u86 86),Z994,Z994⟩,⟨(R Z2072 u8 8),(R (R Z5786 u96 96) u126 126),(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R (R Z3184 u30 30) u64 64),Z4596⟩,⟨⟨Z1180,(R (R (R Z5454 u86 86) u93 93) u96 96),Z1180,Z1180⟩,⟨(R u107 Z2278 107),(R Z6628 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3632,(R Z4942 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5044,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1454 90),(R Z5576 u127 127),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨Z2666,Z7426,Z2666,Z2666⟩,Z3886⟩,⟨⟨(R u45 Z634 45),(R Z5270 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1859,(R (R (R Z5730 u93 93) u102 102) u126 126),Z1859,Z1859⟩,⟨Z2881,Z7766,Z2881,Z2881⟩,Z4404⟩,⟨⟨Z1017,(R (R Z5374 u96 96) u102 102),Z1017,Z1017⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5817 u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3322,(R Z4638 u102 102)⟩,⟨⟨Z1203,(R (R (R Z5471 u86 86) u96 96) u126 126),Z1203,Z1203⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6800,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3683,(R Z4963 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5197 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1580,(R (R Z5662 u93 93) u127 127),Z1580,Z1580⟩,⟨(R u113 Z2714 113),Z7493,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4096⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z5287 u102 102),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1913,(R (R Z5753 u96 96) u102 102),Z1913,Z1913⟩,⟨(R u90 Z2992 90),Z7833,(R u90 Z2992 90),(R u90 Z2992 90)⟩,(R Z4506 u126 126)⟩,⟨⟨(R (R Z1090 u86 86) u93 93),(R Z5394 u102 102),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨(R u43 Z2224 43),(R (R (R Z5837 u102 102) u126 126) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3498,Z4684⟩,⟨⟨(R Z1275 u26 26),(R (R (R Z5487 u86 86) u102 102) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u49 Z2496 49),(R Z6847 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3733,(R Z4994 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(R Z5217 u86 86),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R (R (R Z1622 u93 93) u96 96) u127 127),(R Z5683 u102 102),(R (R (R Z1622 u93 93) u96 96) u127 127),(R (R (R Z1622 u93 93) u96 96) u127 127)⟩,⟨Z2787,Z7589,Z2787,Z2787⟩,Z4228⟩,⟨⟨Z941,Z5304,Z941,Z941⟩,⟨Z2022,(R Z5770 u96 96),Z2022,Z2022⟩,Z3091,(R Z4562 u96 96)⟩,⟨⟨Z1155,(R Z5424 u86 86),Z1155,Z1155⟩,⟨(R u43 Z2246 43),(R Z5865 u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3561,(R (R Z4730 u126 126) u127 127)⟩,⟨⟨Z1387,(R (R Z5506 u86 86) u126 126),Z1387,Z1387⟩,⟨(R u49 Z2524 49),Z7072,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3793,(R Z5012 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5032 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1431,Z5556,Z1431,Z1431⟩,⟨(R u113 Z2616 113),(R Z7284 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3874⟩,⟨⟨(R u107 Z557 107),(R (R Z5258 u93 93) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1784,(R (R Z5713 u93 93) u96 96),Z1784,Z1784⟩,⟨Z2847,Z7669,Z2847,Z2847⟩,(R Z4344 u86 86)⟩,⟨⟨Z999,(R (R Z5325 u86 86) u126 126),Z999,Z999⟩,⟨Z2081,(R Z5790 u102 102),Z2081,Z2081⟩,(R Z3236 u64 64),(R Z4614 u126 126)⟩,⟨⟨Z1188,(R (R Z5459 u86 86) u93 93),Z1188,Z1188⟩,⟨(R u45 Z2307 45),Z6742,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3652,Z4947⟩⟩,⟨⟨⟨Z141,Z5048,Z141,Z141⟩,⟨(R Z1487 u30 30),(R Z5580 u127 127),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨Z2674,Z7448,Z2674,Z2674⟩,(R Z4064 u86 86)⟩,⟨⟨Z750,(R Z5274 u96 96),Z750,Z750⟩,⟨Z1879,(R Z5738 u93 93),Z1879,Z1879⟩,⟨(R u49 Z2902 49),(R Z7802 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4414 u126 126)⟩,⟨⟨Z1028,(R Z5378 u96 96),Z1028,Z1028⟩,⟨Z2175,(R Z5823 u102 102),Z2175,Z2175⟩,Z3359,(R (R Z4648 u102 102) u127 127)⟩,⟨⟨Z1210,(R Z5475 u86 86),Z1210,Z1210⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6810,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3690,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u72 Z332 72),Z5202,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1584,(R Z5667 u96 96),Z1584,Z1584⟩,⟨Z2734,Z7523,Z2734,Z2734⟩,Z4112⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5291 u102 102) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1955,(R Z5757 u96 96),Z1955,Z1955⟩,⟨(R u43 Z3009 43),(R Z7841 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R (R Z4516 u93 93) u96 96)⟩,⟨⟨Z1096,Z5403,Z1096,Z1096⟩,⟨(R u107 Z2228 107),(R Z5845 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3521,Z4698⟩,⟨⟨(R u94 (R u90 Z1334 90) 94),(R (R Z5493 u86 86) u127 127),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u113 Z2508 113),Z6863,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3756,Z4998⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z5221 u86 86) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u16 Z1642 16),(R Z5691 u126 126),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2796,(R Z7611 u64 64),Z2796,Z2796⟩,Z4240⟩,⟨⟨Z967,(R Z5308 u126 126),Z967,Z967⟩,⟨Z2047,(R Z5774 u96 96),Z2047,Z2047⟩,Z3101,(R Z4570 u96 96)⟩,⟨⟨Z1161,(R Z5428 u86 86),Z1161,Z1161⟩,⟨(R u43 Z2250 43),(R Z5869 u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3581,Z4925⟩,⟨⟨Z1395,Z5527,Z1395,Z1395⟩,⟨(R u49 Z2529 49),Z7079,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3826,(R Z5016 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5036,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1437 u26 26),(R Z5561 u102 102),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2645,Z7405,Z2645,Z2645⟩,Z3878⟩,⟨⟨(R u16 Z577 16),(R Z5262 u93 93),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u107 Z1815 107),(R (R Z5717 u93 93) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2865 u64 64),(R Z7711 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4354 u86 86)⟩,⟨⟨Z1003,Z5335,Z1003,Z1003⟩,⟨(R u72 Z2085 72),(R (R Z5795 u102 102) u127 127),(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R (R (R Z3312 u96 96) u126 126) u127 127),(R Z4625 u102 102)⟩,⟨⟨Z1192,(R (R (R Z5463 u86 86) u93 93) u127 127),Z1192,Z1192⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6760 u74 74),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3665,(R (R Z4955 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5052 u126 126),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1572,(R (R Z5586 u126 126) u127 127),Z1572,Z1572⟩,⟨Z2680,Z7464,Z2680,Z2680⟩,Z4076⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5279,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1887,(R (R Z5745 u93 93) u126 126),Z1887,Z1887⟩,⟨Z2952,(R Z7814 u64 64),Z2952,Z2952⟩,(R Z4474 u96 96)⟩,⟨⟨Z1036,(R Z5382 u102 102),Z1036,Z1036⟩,⟨(R Z2202 u110 110),(R (R Z5827 u102 102) u127 127),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3463,Z4662⟩,⟨⟨(R Z1222 u8 8),(R (R Z5479 u86 86) u126 126),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2478,(R Z6817 u64 64),Z2478,Z2478⟩,Z3708,Z4972⟩⟩,⟨⟨⟨Z346,(R Z5207 u127 127),Z346,Z346⟩,⟨Z1588,(R (R Z5671 u96 96) u127 127),Z1588,Z1588⟩,⟨Z2750,(R Z7545 u64 64),Z2750,Z2750⟩,(R Z4120 u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5296 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1968 u6 6),(R (R Z5761 u96 96) u102 102),(R Z1968 u6 6),(R Z1968 u6 6)⟩,(R Z3047 u127 127),(R Z4536 u93 93)⟩,⟨⟨(R (R Z1116 u6 6) u30 30),(R Z5410 u126 126),(R (R Z1116 u6 6) u30 30),(R (R Z1116 u6 6) u30 30)⟩,⟨(R u107 Z2237 107),Z5853,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3542,(R Z4706 u127 127)⟩,⟨⟨(R u94 (R u90 Z1346 90) 94),(R (R Z5498 u86 86) u127 127),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u113 Z2513 113),Z6871,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3761,(R (R Z5002 u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R Z480 u14 14) u26 26),Z5230,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5699,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2817,Z7623,Z2817,Z2817⟩,(R Z4252 u127 127)⟩,⟨⟨Z985,(R (R Z5312 u126 126) u127 127),Z985,Z985⟩,⟨Z2051,(R (R Z5778 u96 96) u127 127),Z2051,Z2051⟩,(R u45 Z3108 45),(R Z4580 u96 96)⟩,⟨⟨Z1166,(R (R Z5444 u86 86) u96 96),Z1166,Z1166⟩,⟨(R u107 Z2270 107),Z6006,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3596,(R Z4929 u102 102)⟩,⟨⟨Z1409,(R (R Z5540 u93 93) u126 126),Z1409,Z1409⟩,⟨(R u113 Z2551 113),Z7163,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3831,(R (R Z5020 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z5040 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1447,Z5567,Z1447,Z1447⟩,⟨Z2652,Z7415,Z2652,Z2652⟩,Z3882⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z5266 u93 93) u126 126),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨Z1850,(R (R Z5724 u93 93) u127 127),Z1850,Z1850⟩,⟨Z2875,(R Z7753 u64 64),Z2875,Z2875⟩,(R Z4384 u96 96)⟩,⟨⟨Z1007,Z5358,Z1007,Z1007⟩,⟨(R u72 Z2095 72),(R Z5809 u126 126),(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R (R Z3316 u96 96) u126 126),(R Z4630 u102 102)⟩,⟨⟨Z1197,(R (R Z5467 u86 86) u96 96),Z1197,Z1197⟩,⟨(R u45 Z2334 45),Z6788,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3675,(R Z4959 u86 86)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z5056 u126 126) u127 127),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1576,(R Z5658 u93 93),Z1576,Z1576⟩,⟨(R u49 Z2694 49),Z7469,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4084 u96 96)⟩,⟨⟨(R u16 Z787 16),(R Z5283 u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u45 Z1892 45),(R (R Z5749 u93 93) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2970 u26 26),Z7823,(R Z2970 u26 26),(R Z2970 u26 26)⟩,Z4494⟩,⟨⟨Z1044,(R Z5389 u127 127),Z1044,Z1044⟩,⟨(R u43 Z2212 43),(R (R Z5831 u102 102) u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3488,(R Z4670 u127 127)⟩,⟨⟨(R u72 Z1237 72),(R (R Z5483 u86 86) u102 102),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2486 u80 80),(R Z6828 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3716,(R Z4977 u126 126)⟩⟩,⟨⟨⟨(R u72 Z385 72),(R Z5213 u86 86),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1592,(R Z5679 u127 127),Z1592,Z1592⟩,⟨(R (R Z2782 u86 86) u126 126),Z7558,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,(R Z4214 u96 96)⟩,⟨⟨(R Z907 u26 26),Z5300,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2017,(R (R Z5765 u96 96) u102 102),Z2017,Z2017⟩,(R Z3074 u64 64),(R (R Z4552 u93 93) u127 127)⟩,⟨⟨Z1150,(R (R Z5420 u86 86) u93 93),Z1150,Z1150⟩,⟨Z2242,(R Z5858 u126 126),Z2242,Z2242⟩,Z3553,(R Z4716 u126 126)⟩,⟨⟨Z1361,(R (R Z5502 u86 86) u127 127),Z1361,Z1361⟩,⟨(R u113 Z2517 113),Z6875,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3765,(R Z5008 u93 93)⟩⟩,⟨⟨⟨(R u43 Z531 43),(R Z5248 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1742,(R Z5703 u126 126),Z1742,Z1742⟩,⟨(R Z2835 u127 127),Z7645,(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4302⟩,⟨⟨Z990,(R (R Z5317 u86 86) u96 96),Z990,Z990⟩,⟨Z2060,(R (R Z5782 u96 96) u127 127),Z2060,Z2060⟩,(R Z3179 u64 64),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨Z1172,(R Z5450 u86 86),Z1172,Z1172⟩,⟨(R u107 Z2274 107),Z6338,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3616,Z4934⟩,⟨⟨Z1413,(R Z5545 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2556 113),(R Z7251 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3859,Z5024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5029 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1422,(R (R Z5550 u96 96) u127 127),Z1422,Z1422⟩,⟨(R u49 Z2588 49),(R Z7274 u74 74),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3866⟩,⟨⟨(R u107 Z551 107),Z5255,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1780 u66 66) u102 102),(R (R Z5710 u93 93) u96 96),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2843,Z7660,Z2843,Z2843⟩,(R (R Z4331 u86 86) u96 96)⟩,⟨⟨Z995,(R Z5322 u86 86),Z995,Z995⟩,⟨(R Z2074 u8 8),(R (R Z5787 u96 96) u127 127),(R Z2074 u8 8),(R Z2074 u8 8)⟩,(R Z3232 u64 64),Z4604⟩,⟨⟨Z1182,(R (R Z5455 u86 86) u93 93),Z1182,Z1182⟩,⟨(R u45 Z2299 45),Z6678,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3633,Z4943⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5045 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1455 90),Z5577,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2671,Z7429,Z2671,Z2671⟩,Z4056⟩,⟨⟨(R u45 Z637 45),(R Z5271 u96 96),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1862,(R (R (R Z5731 u93 93) u102 102) u127 127),Z1862,Z1862⟩,⟨Z2884,Z7797,Z2884,Z2884⟩,Z4408⟩,⟨⟨Z1019,(R Z5375 u96 96),Z1019,Z1019⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5819 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3325,(R Z4640 u102 102)⟩,⟨⟨Z1205,(R (R (R Z5472 u86 86) u96 96) u127 127),Z1205,Z1205⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6801,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3684,(R (R Z4964 u86 86) u126 126)⟩⟩,⟨⟨⟨Z300,(R Z5198 u96 96),Z300,Z300⟩,⟨Z1581,(R (R Z5664 u96 96) u102 102),Z1581,Z1581⟩,⟨(R u113 Z2720 113),Z7502,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4104⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5288 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1939 u69 69) u102 102),(R Z5754 u96 96),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2999,Z7834,Z2999,Z2999⟩,(R Z4508 u126 126)⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R (R Z5395 u102 102) u126 126),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R u43 Z2225 43),Z5839,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3500,(R Z4690 u127 127)⟩,⟨⟨(R Z1278 u26 26),(R Z5489 u86 86),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u49 Z2505 49),Z6857,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3735,Z4995⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),(R Z5218 u86 86),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R (R Z1623 u96 96) u127 127),(R (R Z5685 u102 102) u126 126),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨Z2790,(R Z7596 u64 64),Z2790,Z2790⟩,Z4232⟩,⟨⟨Z957,(R Z5305 u126 126),Z957,Z957⟩,⟨Z2043,(R Z5771 u96 96),Z2043,Z2043⟩,Z3096,(R Z4564 u96 96)⟩,⟨⟨Z1157,(R Z5425 u86 86),Z1157,Z1157⟩,⟨(R u43 Z2247 43),(R Z5866 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3572,(R (R Z4732 u126 126) u127 127)⟩,⟨⟨Z1391,(R (R Z5507 u86 86) u127 127),Z1391,Z1391⟩,⟨(R u49 Z2526 49),Z7074,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3810,(R (R Z5013 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5033 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1432,(R Z5557 u126 126),Z1432,Z1432⟩,⟨(R u113 Z2617 113),(R (R Z7289 u64 64) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3875⟩,⟨⟨(R u107 Z558 107),(R Z5259 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u43 Z1789 43),(R (R Z5714 u93 93) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2852,(R Z7672 u64 64),Z2852,Z2852⟩,(R Z4346 u86 86)⟩,⟨⟨Z1000,(R (R Z5326 u86 86) u127 127),Z1000,Z1000⟩,⟨(R u72 Z2082 72),(R Z5792 u102 102),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z3237,(R Z4618 u127 127)⟩,⟨⟨Z1189,(R (R Z5460 u86 86) u93 93),Z1189,Z1189⟩,⟨(R u45 Z2309 45),Z6743,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3653,Z4949⟩⟩,⟨⟨⟨Z161,(R Z5049 u126 126),Z161,Z161⟩,⟨(R Z1488 u30 30),(R Z5583 u127 127),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨Z2676,Z7450,Z2676,Z2676⟩,Z4066⟩,⟨⟨Z767,(R (R Z5275 u96 96) u126 126),Z767,Z767⟩,⟨Z1884,(R (R Z5742 u93 93) u127 127),Z1884,Z1884⟩,⟨Z2946,Z7808,Z2946,Z2946⟩,(R Z4416 u126 126)⟩,⟨⟨Z1030,(R Z5379 u96 96),Z1030,Z1030⟩,⟨Z2176,(R Z5824 u102 102),Z2176,Z2176⟩,Z3412,Z4652⟩,⟨⟨Z1212,(R Z5476 u86 86),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6812,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3691,(R Z4969 u96 96)⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5203,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1585,(R Z5668 u96 96),Z1585,Z1585⟩,⟨Z2743,Z7525,Z2743,Z2743⟩,(R Z4114 u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5292,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1964,(R Z5758 u96 96),Z1964,Z1964⟩,⟨(R u43 Z3018 43),Z7843,(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4520 u93 93)⟩,⟨⟨Z1099,Z5405,Z1099,Z1099⟩,⟨(R u107 Z2229 107),(R Z5846 u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3528,Z4700⟩,⟨⟨(R u94 (R u90 Z1338 90) 94),(R Z5494 u86 86),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u113 Z2509 113),Z6865,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3758,Z4999⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u77 77),(R Z5225 u96 96),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5693,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2797,Z7612,Z2797,Z2797⟩,Z4244⟩,⟨⟨Z979,(R Z5309 u127 127),Z979,Z979⟩,⟨Z2048,(R Z5775 u96 96),Z2048,Z2048⟩,Z3102,(R Z4572 u96 96)⟩,⟨⟨Z1162,(R (R Z5429 u86 86) u126 126),Z1162,Z1162⟩,⟨(R u43 Z2251 43),(R Z5870 u127 127),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3589,(R Z4926 u93 93)⟩,⟨⟨Z1397,Z5529,Z1397,Z1397⟩,⟨(R u49 Z2530 49),Z7102,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3828,(R Z5017 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5037,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1441 90),(R Z5563 u102 102),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2646,Z7406,Z2646,Z2646⟩,Z3879⟩,⟨⟨(R u16 Z582 16),(R Z5263 u93 93),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u107 Z1819 107),(R Z5718 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2866 u64 64),Z7744,(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R (R Z4362 u86 86) u126 126)⟩,⟨⟨Z1004,Z5337,Z1004,Z1004⟩,⟨Z2092,Z5798,Z2092,Z2092⟩,(R (R (R Z3313 u96 96) u126 126) u127 127),(R Z4626 u102 102)⟩,⟨⟨Z1193,(R (R Z5464 u86 86) u96 96),Z1193,Z1193⟩,⟨(R u45 Z2330 45),Z6779,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3671,(R (R Z4956 u86 86) u96 96)⟩⟩,⟨⟨⟨Z176,(R Z5053 u127 127),Z176,Z176⟩,⟨Z1573,(R (R Z5653 u93 93) u96 96),Z1573,Z1573⟩,⟨Z2681,Z7465,Z2681,Z2681⟩,(R Z4078 u93 93)⟩,⟨⟨(R Z775 u80 80),Z5280,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1888,(R (R Z5746 u93 93) u127 127),Z1888,Z1888⟩,⟨Z2958,(R Z7817 u64 64),Z2958,Z2958⟩,(R Z4476 u96 96)⟩,⟨⟨Z1037,Z5384,Z1037,Z1037⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z5828 u102 102),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,Z3470,Z4664⟩,⟨⟨Z1223,(R (R Z5480 u86 86) u127 127),Z1223,Z1223⟩,⟨(R (R Z2483 u80 80) u110 110),Z6823,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3710,Z4974⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R Z5208 u86 86),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1589,Z5673,Z1589,Z1589⟩,⟨Z2754,Z7546,Z2754,Z2754⟩,Z4200⟩,⟨⟨Z883,(R Z5297 u127 127),Z883,Z883⟩,⟨(R Z1969 u6 6),(R (R Z5762 u96 96) u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z3052,(R Z4540 u93 93)⟩,⟨⟨(R (R Z1119 u6 6) u30 30),(R Z5411 u127 127),(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,⟨(R u107 Z2239 107),Z5854,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3545,(R Z4708 u127 127)⟩,⟨⟨(R u94 (R u90 Z1351 90) 94),(R Z5499 u86 86),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u113 Z2514 113),Z6872,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3762,(R (R Z5004 u93 93) u102 102)⟩⟩,⟨⟨⟨Z512,Z5232,Z512,Z512⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5700 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2820,Z7624,Z2820,Z2820⟩,(R Z4274 u96 96)⟩,⟨⟨Z986,(R Z5313 u86 86),Z986,Z986⟩,⟨Z2052,(R Z5779 u96 96),Z2052,Z2052⟩,(R u45 Z3115 45),(R (R Z4581 u96 96) u126 126)⟩,⟨⟨Z1167,(R Z5445 u86 86),Z1167,Z1167⟩,⟨(R u107 Z2271 107),Z6008,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3613,Z4930⟩,⟨⟨Z1410,(R Z5542 u96 96),Z1410,Z1410⟩,⟨(R u113 Z2552 113),Z7164,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3842,(R Z5021 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z5041 u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1448,(R Z5570 u126 126),Z1448,Z1448⟩,⟨Z2653,Z7417,Z2653,Z2653⟩,Z3883⟩,⟨⟨(R Z615 u74 74),(R (R Z5267 u93 93) u127 127),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1853,(R (R Z5725 u93 93) u102 102),Z1853,Z1853⟩,⟨Z2877,Z7756,Z2877,Z2877⟩,Z4388⟩,⟨⟨Z1008,(R Z5368 u93 93),Z1008,Z1008⟩,⟨(R Z2096 u102 102),(R Z5810 u127 127),(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z3317,(R Z4632 u102 102)⟩,⟨⟨Z1198,(R (R Z5468 u86 86) u96 96),Z1198,Z1198⟩,⟨(R u45 Z2335 45),Z6790,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3677,(R Z4960 u86 86)⟩⟩,⟨⟨⟨Z187,(R Z5193 u86 86),Z187,Z187⟩,⟨Z1577,(R Z5659 u93 93),Z1577,Z1577⟩,⟨(R u113 Z2708 113),Z7474,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4090 u102 102)⟩,⟨⟨(R u16 Z796 16),(R Z5284 u127 127),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u45 Z1898 45),(R (R Z5750 u93 93) u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u90 Z2976 90),Z7824,(R u90 Z2976 90),(R u90 Z2976 90)⟩,Z4496⟩,⟨⟨Z1064,(R Z5391 u102 102),Z1064,Z1064⟩,⟨(R u43 Z2213 43),(R (R Z5834 u102 102) u127 127),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3489,(R Z4672 u127 127)⟩,⟨⟨(R u72 Z1246 72),(R (R Z5484 u86 86) u102 102),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u49 Z2490 49),Z6833,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3718,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u72 Z386 72),(R (R Z5214 u86 86) u102 102),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1615,(R Z5680 u102 102),Z1615,Z1615⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z7568,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,(R Z4216 u96 96)⟩,⟨⟨(R Z908 u26 26),(R Z5301 u126 126),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z2018,(R (R (R Z5766 u96 96) u102 102) u126 126),Z2018,Z2018⟩,(R Z3075 u64 64),(R Z4556 u96 96)⟩,⟨⟨Z1151,(R (R Z5421 u86 86) u96 96),Z1151,Z1151⟩,⟨(R u43 Z2243 43),(R Z5859 u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3555,(R Z4722 u126 126)⟩,⟨⟨Z1362,(R Z5503 u86 86),Z1362,Z1362⟩,⟨(R u113 Z2518 113),(R Z6880 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3769,(R Z5009 u93 93)⟩⟩,⟨⟨⟨(R u107 Z542 107),Z5249,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1743,(R Z5704 u127 127),Z1743,Z1743⟩,⟨(R Z2837 u127 127),Z7647,(R Z2837 u127 127),(R Z2837 u127 127)⟩,Z4304⟩,⟨⟨Z991,(R Z5318 u86 86),Z991,Z991⟩,⟨Z2061,(R Z5783 u96 96),Z2061,Z2061⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4586 u96 96) u127 127)⟩,⟨⟨Z1175,(R Z5451 u86 86),Z1175,Z1175⟩,⟨(R u107 Z2275 107),Z6553,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3618,(R Z4935 u126 126)⟩,⟨⟨Z1418,(R Z5546 u96 96),Z1418,Z1418⟩,⟨(R u113 Z2557 113),(R Z7253 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3860,Z5025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5030 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1423,Z5552,Z1423,Z1423⟩,⟨(R u113 Z2605 113),(R Z7278 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3868⟩,⟨⟨(R u107 Z554 107),(R Z5256 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1781 u66 66),(R (R Z5711 u93 93) u96 96),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2844,Z7663,Z2844,Z2844⟩,(R (R Z4332 u86 86) u96 96)⟩,⟨⟨Z996,(R Z5323 u86 86),Z996,Z996⟩,⟨(R Z2075 u8 8),(R (R (R Z5788 u96 96) u126 126) u127 127),(R Z2075 u8 8),(R Z2075 u8 8)⟩,(R Z3234 u64 64),Z4610⟩,⟨⟨Z1185,(R (R (R Z5456 u86 86) u93 93) u102 102),Z1185,Z1185⟩,⟨(R u45 Z2300 45),Z6735,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3635,(R Z4944 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5046 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1464 u96 96),Z5578,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨Z2672,(R Z7433 u64 64),Z2672,Z2672⟩,Z4060⟩,⟨⟨Z724,(R Z5272 u96 96),Z724,Z724⟩,⟨Z1863,(R Z5732 u93 93),Z1863,Z1863⟩,⟨Z2886,Z7798,Z2886,Z2886⟩,Z4410⟩,⟨⟨Z1022,(R Z5376 u96 96),Z1022,Z1022⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5821 u102 102) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3328,(R (R Z4642 u102 102) u126 126)⟩,⟨⟨Z1206,(R (R Z5473 u86 86) u102 102),Z1206,Z1206⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6803,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3686,(R (R Z4965 u86 86) u127 127)⟩⟩,⟨⟨⟨Z320,Z5199,Z320,Z320⟩,⟨Z1582,(R Z5665 u96 96),Z1582,Z1582⟩,⟨(R u113 Z2725 113),Z7507,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4106⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5289 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1944,(R Z5755 u96 96),Z1944,Z1944⟩,⟨(R u43 Z3002 43),(R Z7839 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩,(R Z4512 u127 127)⟩,⟨⟨(R (R (R Z1093 u69 69) u86 86) u93 93),(R (R Z5396 u102 102) u127 127),(R (R (R Z1093 u69 69) u86 86) u93 93),(R (R (R Z1093 u69 69) u86 86) u93 93)⟩,⟨(R u107 Z2226 107),(R Z5842 u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3517,(R Z4692 u127 127)⟩,⟨⟨(R u90 Z1283 90),(R Z5491 u86 86),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u113 Z2506 113),Z6859,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3737,Z4996⟩⟩,⟨⟨⟨(R u72 Z398 72),(R Z5219 u86 86),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1630,(R (R Z5686 u102 102) u127 127),Z1630,Z1630⟩,⟨Z2793,Z7606,Z2793,Z2793⟩,Z4234⟩,⟨⟨Z958,(R Z5306 u127 127),Z958,Z958⟩,⟨Z2044,(R (R Z5772 u96 96) u126 126),Z2044,Z2044⟩,Z3097,(R Z4568 u96 96)⟩,⟨⟨Z1159,(R Z5426 u86 86),Z1159,Z1159⟩,⟨(R u43 Z2248 43),(R Z5867 u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3574,(R Z4922 u86 86)⟩,⟨⟨Z1393,(R (R (R Z5508 u86 86) u126 126) u127 127),Z1393,Z1393⟩,⟨(R u49 Z2527 49),Z7076,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3818,(R Z5014 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5034 u102 102) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1433,(R Z5558 u127 127),Z1433,Z1433⟩,⟨Z2628,Z7399,Z2628,Z2628⟩,Z3876⟩,⟨⟨Z565,(R (R Z5260 u93 93) u102 102),Z565,Z565⟩,⟨(R u43 Z1792 43),(R (R (R Z5715 u93 93) u96 96) u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2853,(R Z7681 u64 64),Z2853,Z2853⟩,(R Z4350 u86 86)⟩,⟨⟨Z1001,(R Z5330 u96 96),Z1001,Z1001⟩,⟨Z2083,(R Z5793 u102 102),Z2083,Z2083⟩,Z3307,(R Z4620 u127 127)⟩,⟨⟨Z1190,(R (R Z5461 u86 86) u93 93),Z1190,Z1190⟩,⟨(R u45 Z2311 45),Z6745,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3654,(R Z4952 u86 86)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5050 u127 127),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1489 u30 30),(R Z5584 u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2678,(R Z7452 u64 64),Z2678,Z2678⟩,Z4068⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5276 u96 96) u127 127),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1885,(R Z5743 u93 93),Z1885,Z1885⟩,⟨Z2947,Z7809,Z2947,Z2947⟩,(R Z4420 u127 127)⟩,⟨⟨Z1031,(R (R Z5380 u96 96) u126 126),Z1031,Z1031⟩,⟨Z2177,(R Z5825 u102 102),Z2177,Z2177⟩,Z3417,Z4656⟩,⟨⟨Z1216,(R Z5477 u86 86),Z1216,Z1216⟩,⟨Z2435,Z6813,Z2435,Z2435⟩,Z3692,Z4970⟩⟩,⟨⟨⟨(R u72 Z335 72),Z5205,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1586,(R Z5669 u96 96),Z1586,Z1586⟩,⟨Z2748,Z7526,Z2748,Z2748⟩,(R Z4116 u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5293,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1965 u6 6),(R (R Z5759 u96 96) u126 126),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u107 Z3033 107),(R Z7845 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R (R Z4524 u93 93) u102 102)⟩,⟨⟨Z1102,Z5408,Z1102,Z1102⟩,⟨(R u107 Z2230 107),(R Z5850 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3536,(R Z4702 u126 126)⟩,⟨⟨(R u94 (R u90 Z1340 90) 94),(R Z5495 u86 86),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u113 Z2510 113),Z6869,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3759,(R Z5000 u126 126)⟩⟩,⟨⟨⟨Z463,Z5226,Z463,Z463⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5694,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2807,Z7613,Z2807,Z2807⟩,(R Z4246 u126 126)⟩,⟨⟨Z983,(R Z5310 u126 126),Z983,Z983⟩,⟨Z2049,(R Z5776 u96 96),Z2049,Z2049⟩,Z3103,(R Z4574 u96 96)⟩,⟨⟨Z1163,(R (R Z5430 u86 86) u127 127),Z1163,Z1163⟩,⟨(R u43 Z2252 43),(R (R Z5871 u126 126) u127 127),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3591,(R Z4927 u96 96)⟩,⟨⟨Z1407,(R (R Z5532 u93 93) u96 96),Z1407,Z1407⟩,⟨(R u49 Z2531 49),Z7153,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3829,(R Z5018 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5038,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1442 90),(R (R Z5565 u102 102) u127 127),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2647,Z7408,Z2647,Z2647⟩,Z3880⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z5264 u93 93),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u107 Z1828 107),(R Z5720 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2868,(R Z7747 u64 64),Z2868,Z2868⟩,(R (R Z4364 u86 86) u126 126)⟩,⟨⟨Z1005,(R Z5353 u96 96),Z1005,Z1005⟩,⟨(R u72 Z2093 72),Z5802,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R (R (R Z3314 u96 96) u126 126) u127 127),(R Z4627 u102 102)⟩,⟨⟨Z1194,(R (R (R Z5465 u86 86) u96 96) u102 102),Z1194,Z1194⟩,⟨(R u45 Z2331 45),Z6781,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3672,(R Z4957 u86 86)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5054 u126 126),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1574,(R Z5654 u93 93),Z1574,Z1574⟩,⟨(R u49 Z2687 49),(R Z7467 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,(R Z4080 u93 93)⟩,⟨⟨(R u16 Z783 16),Z5281,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1889,(R Z5747 u93 93),Z1889,Z1889⟩,⟨Z2960,Z7818,Z2960,Z2960⟩,(R Z4484 u102 102)⟩,⟨⟨Z1038,Z5387,Z1038,Z1038⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z5829 u102 102),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,Z3472,(R Z4666 u126 126)⟩,⟨⟨(R u72 Z1233 72),(R (R Z5481 u86 86) u102 102),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6824,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3712,Z4975⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(R Z5210 u86 86),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1590,Z5676,Z1590,Z1590⟩,⟨Z2757,Z7552,Z2757,Z2757⟩,(R Z4210 u93 93)⟩,⟨⟨(R Z904 u26 26),Z5298,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z2006,(R (R Z5763 u96 96) u102 102),Z2006,Z2006⟩,Z3067,(R Z4544 u93 93)⟩,⟨⟨Z1148,Z5412,Z1148,Z1148⟩,⟨(R u107 Z2240 107),(R Z5855 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3546,Z4712⟩,⟨⟨(R u90 (R Z1357 u74 74) 90),(R Z5500 u86 86),(R u90 (R Z1357 u74 74) 90),(R u90 (R Z1357 u74 74) 90)⟩,⟨(R u113 Z2515 113),(R Z6873 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3763,(R Z5005 u93 93)⟩⟩,⟨⟨⟨(R u43 Z519 43),(R Z5233 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5701 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2823,(R Z7631 u64 64),Z2823,Z2823⟩,Z4294⟩,⟨⟨Z988,(R Z5315 u86 86),Z988,Z988⟩,⟨Z2054,(R Z5780 u96 96),Z2054,Z2054⟩,(R u45 Z3121 45),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨Z1168,(R Z5447 u86 86),Z1168,Z1168⟩,⟨(R u107 Z2272 107),Z6110,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3614,Z4932⟩,⟨⟨Z1411,(R (R Z5543 u96 96) u102 102),Z1411,Z1411⟩,⟨(R u113 Z2554 113),Z7165,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3854,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5042,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1449,Z5573,Z1449,Z1449⟩,⟨Z2654,Z7420,Z2654,Z2654⟩,Z3884⟩,⟨⟨(R Z616 u80 80),(R Z5268 u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1856,(R (R Z5726 u93 93) u102 102),Z1856,Z1856⟩,⟨Z2879,Z7760,Z2879,Z2879⟩,(R Z4392 u102 102)⟩,⟨⟨Z1009,(R Z5369 u93 93),Z1009,Z1009⟩,⟨Z2102,(R Z5813 u127 127),Z2102,Z2102⟩,Z3318,(R Z4634 u102 102)⟩,⟨⟨Z1199,(R (R Z5469 u86 86) u96 96),Z1199,Z1199⟩,⟨(R u45 Z2337 45),(R Z6792 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3680,(R Z4961 u86 86)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5194,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1578,(R Z5660 u93 93),Z1578,Z1578⟩,⟨(R u113 Z2712 113),Z7476,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4092 u102 102)⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z5285 u102 102),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u45 Z1899 45),(R (R Z5751 u93 93) u127 127),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u90 Z2987 90),(R Z7826 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩,Z4498⟩,⟨⟨Z1065,(R Z5392 u102 102),Z1065,Z1065⟩,⟨(R u43 Z2217 43),(R (R Z5835 u102 102) u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3491,Z4676⟩,⟨⟨(R (R Z1249 u86 86) u96 96),(R (R Z5485 u86 86) u102 102),(R (R Z1249 u86 86) u96 96),(R (R Z1249 u86 86) u96 96)⟩,⟨(R u49 Z2491 49),Z6842,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3719,(R Z4991 u93 93)⟩⟩,⟨⟨⟨(R u72 Z389 72),(R Z5215 u86 86),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R (R (R Z1620 u93 93) u96 96) u127 127),(R Z5681 u102 102),(R (R (R Z1620 u93 93) u96 96) u127 127),(R (R (R Z1620 u93 93) u96 96) u127 127)⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z7570,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,Z4220⟩,⟨⟨(R u90 Z924 90),(R Z5302 u127 127),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z2020,(R (R (R Z5767 u96 96) u102 102) u127 127),Z2020,Z2020⟩,(R Z3077 u64 64),(R (R Z4558 u96 96) u102 102)⟩,⟨⟨Z1152,(R Z5422 u86 86),Z1152,Z1152⟩,⟨(R u43 Z2244 43),Z5863,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3557,(R Z4726 u127 127)⟩,⟨⟨Z1365,(R (R Z5504 u86 86) u126 126),Z1365,Z1365⟩,⟨(R u113 Z2521 113),Z7068,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3773,(R (R Z5010 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u107 Z545 107),Z5252,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1754,(R Z5706 u127 127),Z1754,Z1754⟩,⟨(R Z2838 u127 127),Z7648,(R Z2838 u127 127),(R Z2838 u127 127)⟩,(R Z4324 u86 86)⟩,⟨⟨Z992,(R (R Z5319 u86 86) u102 102),Z992,Z992⟩,⟨Z2063,(R (R Z5784 u96 96) u126 126),Z2063,Z2063⟩,(R (R Z3181 u30 30) u64 64),(R (R Z4588 u96 96) u127 127)⟩,⟨⟨Z1176,(R (R Z5452 u86 86) u126 126),Z1176,Z1176⟩,⟨(R u107 Z2276 107),(R Z6566 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3619,(R Z4936 u127 127)⟩,⟨⟨Z1419,(R Z5547 u96 96),Z1419,Z1419⟩,⟨(R u113 Z2558 113),(R Z7268 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3861,Z5026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5031 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1430,Z5553,Z1430,Z1430⟩,⟨(R u113 Z2614 113),(R (R Z7282 u64 64) u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3873⟩,⟨⟨(R u107 Z556 107),(R Z5257 u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1782 u66 66) u102 102),(R (R Z5712 u93 93) u96 96),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2846,(R Z7666 u64 64),Z2846,Z2846⟩,(R (R Z4338 u86 86) u102 102)⟩,⟨⟨Z998,(R Z5324 u86 86),Z998,Z998⟩,⟨Z2080,(R Z5789 u102 102),Z2080,Z2080⟩,(R Z3235 u64 64),Z4612⟩,⟨⟨Z1187,(R (R Z5457 u86 86) u93 93),Z1187,Z1187⟩,⟨(R u45 Z2306 45),Z6740,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3641,Z4946⟩⟩,⟨⟨⟨Z139,Z5047,Z139,Z139⟩,⟨Z1477,(R Z5579 u126 126),Z1477,Z1477⟩,⟨Z2673,Z7447,Z2673,Z2673⟩,(R Z4062 u86 86)⟩,⟨⟨(R u16 Z732 16),(R Z5273 u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1876,(R (R Z5736 u93 93) u126 126),Z1876,Z1876⟩,⟨Z2889,Z7799,Z2889,Z2889⟩,Z4412⟩,⟨⟨Z1025,(R Z5377 u96 96),Z1025,Z1025⟩,⟨Z2155,(R (R Z5822 u102 102) u127 127),Z2155,Z2155⟩,Z3337,(R (R Z4646 u102 102) u127 127)⟩,⟨⟨Z1208,(R Z5474 u86 86),Z1208,Z1208⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6805 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3689,Z4967⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z5200 u102 102),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1583,(R Z5666 u96 96),Z1583,Z1583⟩,⟨(R u113 Z2726 113),(R Z7511 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4108⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5290 u102 102) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1949,(R Z5756 u96 96),Z1949,Z1949⟩,⟨(R u43 Z3005 43),Z7840,(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R (R Z4514 u93 93) u96 96)⟩,⟨⟨(R (R Z1094 u69 69) u93 93),Z5400,(R (R Z1094 u69 69) u93 93),(R (R Z1094 u69 69) u93 93)⟩,⟨(R u107 Z2227 107),Z5844,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3519,Z4696⟩,⟨⟨(R Z1306 u93 93),(R (R Z5492 u86 86) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u113 Z2507 113),Z6860,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3739,Z4997⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u80 80),(R (R Z5220 u86 86) u126 126),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u16 Z1631 16),Z5688,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2795,Z7608,Z2795,Z2795⟩,Z4236⟩,⟨⟨Z959,Z5307,Z959,Z959⟩,⟨Z2046,(R (R Z5773 u96 96) u127 127),Z2046,Z2046⟩,Z3100,(R Z4569 u96 96)⟩,⟨⟨Z1160,(R Z5427 u86 86),Z1160,Z1160⟩,⟨(R u43 Z2249 43),(R (R Z5868 u126 126) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3575,Z4923⟩,⟨⟨Z1394,(R Z5522 u96 96),Z1394,Z1394⟩,⟨(R u49 Z2528 49),Z7077,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3823,(R Z5015 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z5035 u102 102) u127 127),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z1435 u26 26),(R Z5560 u102 102),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2636,Z7401,Z2636,Z2636⟩,Z3877⟩,⟨⟨(R u16 Z576 16),(R Z5261 u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u43 Z1793 43),(R (R (R Z5716 u93 93) u96 96) u127 127),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2864 u64 64),(R Z7686 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4352 u86 86)⟩,⟨⟨Z1002,Z5331,Z1002,Z1002⟩,⟨(R u72 Z2084 72),(R (R Z5794 u102 102) u126 126),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R (R Z3311 u126 126) u127 127),(R Z4624 u102 102)⟩,⟨⟨Z1191,(R (R (R Z5462 u86 86) u93 93) u126 126),Z1191,Z1191⟩,⟨(R u45 Z2312 45),(R Z6758 u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3656,(R Z4954 u86 86)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5051,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1490 u30 30),(R Z5585 u127 127),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2679,Z7462,Z2679,Z2679⟩,Z4074⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5278,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1886,(R Z5744 u93 93),Z1886,Z1886⟩,⟨Z2949,(R Z7811 u64 64),Z2949,Z2949⟩,(R Z4472 u93 93)⟩,⟨⟨Z1034,(R (R Z5381 u96 96) u127 127),Z1034,Z1034⟩,⟨Z2178,(R (R Z5826 u102 102) u126 126),Z2178,Z2178⟩,Z3460,Z4660⟩,⟨⟨Z1219,(R Z5478 u86 86),Z1219,Z1219⟩,⟨(R Z2456 u64 64),Z6815,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3707,(R Z4971 u102 102)⟩⟩,⟨⟨⟨(R u72 Z336 72),(R Z5206 u126 126),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1587,(R (R Z5670 u96 96) u126 126),Z1587,Z1587⟩,⟨Z2749,(R Z7530 u64 64),Z2749,Z2749⟩,(R Z4118 u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5295,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1967 u6 6),(R (R Z5760 u96 96) u127 127),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u107 Z3035 107),(R Z4534 u93 93)⟩,⟨⟨Z1108,Z5409,Z1108,Z1108⟩,⟨(R u107 Z2234 107),(R (R Z5852 u126 126) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3540,(R Z4704 u126 126)⟩,⟨⟨(R u94 (R u90 Z1344 90) 94),(R (R Z5497 u86 86) u126 126),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u113 Z2511 113),Z6870,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3760,(R Z5001 u127 127)⟩⟩,⟨⟨⟨Z474,Z5228,Z474,Z474⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5698,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2810,Z7618,Z2810,Z2810⟩,(R Z4248 u126 126)⟩,⟨⟨Z984,(R Z5311 u127 127),Z984,Z984⟩,⟨Z2050,(R (R Z5777 u96 96) u126 126),Z2050,Z2050⟩,Z3104,(R Z4576 u96 96)⟩,⟨⟨Z1164,(R (R Z5443 u86 86) u93 93),Z1164,Z1164⟩,⟨(R u107 Z2269 107),(R (R Z5872 u126 126) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3593,Z4928⟩,⟨⟨Z1408,(R Z5537 u93 93),Z1408,Z1408⟩,⟨(R u113 Z2549 113),Z7158,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3830,(R (R Z5019 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5039,Z88,Z88⟩,⟨(R u90 Z1443 90),Z5566,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2648,(R Z7410 u64 64),Z2648,Z2648⟩,Z3881⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R Z5265 u93 93),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1837,(R (R Z5723 u93 93) u126 126),Z1837,Z1837⟩,⟨Z2871,Z7748,Z2871,Z2871⟩,(R Z4380 u93 93)⟩,⟨⟨Z1006,(R Z5355 u102 102),Z1006,Z1006⟩,⟨(R u72 Z2094 72),Z5808,(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R (R Z3315 u96 96) u127 127),(R Z4628 u102 102)⟩,⟨⟨Z1196,(R (R Z5466 u86 86) u96 96),Z1196,Z1196⟩,⟨(R u45 Z2332 45),Z6787,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3674,(R (R Z4958 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5055 u127 127),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1575,(R (R Z5655 u93 93) u102 102),Z1575,Z1575⟩,⟨(R u49 Z2688 49),Z7468,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4082 u96 96)⟩,⟨⟨(R u16 Z784 16),Z5282,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1890,(R (R Z5748 u93 93) u126 126),Z1890,Z1890⟩,⟨Z2963,Z7819,Z2963,Z2963⟩,Z4488⟩,⟨⟨Z1041,(R Z5388 u126 126),Z1041,Z1041⟩,⟨(R Z2205 u74 74),(R (R Z5830 u102 102) u126 126),(R Z2205 u74 74),(R Z2205 u74 74)⟩,Z3473,(R Z4668 u126 126)⟩,⟨⟨Z1234,(R (R Z5482 u86 86) u102 102),Z1234,Z1234⟩,⟨(R (R Z2485 u80 80) u110 110),Z6826,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3713,Z4976⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(R (R Z5212 u86 86) u96 96),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1591,(R Z5678 u126 126),Z1591,Z1591⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7556 u64 64),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,(R Z4212 u93 93)⟩,⟨⟨(R Z905 u26 26),Z5299,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z2012,(R (R Z5764 u96 96) u102 102),Z2012,Z2012⟩,(R Z3073 u64 64),(R (R Z4550 u93 93) u127 127)⟩,⟨⟨Z1149,(R Z5415 u126 126),Z1149,Z1149⟩,⟨(R u107 Z2241 107),(R Z5856 u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3551,(R Z4714 u126 126)⟩,⟨⟨Z1360,(R (R Z5501 u86 86) u126 126),Z1360,Z1360⟩,⟨(R u113 Z2516 113),Z6874,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3764,(R Z5007 u93 93)⟩⟩,⟨⟨⟨(R u43 Z522 43),(R Z5247 u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1731,Z5702,Z1731,Z1731⟩,⟨(R Z2834 u127 127),Z7644,(R Z2834 u127 127),(R Z2834 u127 127)⟩,Z4296⟩,⟨⟨Z989,(R (R Z5316 u86 86) u93 93),Z989,Z989⟩,⟨Z2057,(R (R Z5781 u96 96) u126 126),Z2057,Z2057⟩,(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R Z4583 u96 96) u126 126)⟩,⟨⟨Z1169,(R Z5449 u86 86),Z1169,Z1169⟩,⟨(R u107 Z2273 107),Z6326,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3615,Z4933⟩,⟨⟨Z1412,(R Z5544 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2555 113),(R Z7219 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3858,Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5043,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1453 90),Z5574,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2659,Z7424,Z2659,Z2659⟩,Z3885⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R Z5269 u96 96) u102 102),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨Z1858,(R (R Z5727 u93 93) u102 102),Z1858,Z1858⟩,⟨Z2880,(R Z7762 u64 64),Z2880,Z2880⟩,Z4400⟩,⟨⟨Z1016,(R Z5370 u93 93),Z1016,Z1016⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5814 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3320,(R Z4636 u102 102)⟩,⟨⟨Z1201,(R (R Z5470 u86 86) u96 96),Z1201,Z1201⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6794,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3682,(R Z4962 u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5196,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1579,(R (R Z5661 u93 93) u126 126),Z1579,Z1579⟩,⟨(R u113 Z2713 113),Z7480,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4095⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z5286 u102 102),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u45 Z1904 45),(R (R (R Z5752 u93 93) u126 126) u127 127),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u90 Z2988 90),(R Z7829 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩,Z4500⟩,⟨⟨(R (R (R Z1089 u69 69) u86 86) u93 93),(R Z5393 u102 102),(R (R (R Z1089 u69 69) u86 86) u93 93),(R (R (R Z1089 u69 69) u86 86) u93 93)⟩,⟨(R u43 Z2222 43),(R (R Z5836 u102 102) u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3493,Z4678⟩,⟨⟨Z1254,(R (R (R Z5486 u86 86) u102 102) u126 126),Z1254,Z1254⟩,⟨(R u49 Z2495 49),Z6844,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3722,(R Z4992 u96 96)⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R Z5216 u86 86),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),(R Z5682 u102 102),(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z7577 u64 64),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,(R Z4224 u102 102)⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z5303,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z2021,(R Z5769 u96 96),Z2021,Z2021⟩,(R Z3078 u64 64),(R (R Z4560 u96 96) u102 102)⟩,⟨⟨Z1153,(R (R Z5423 u86 86) u102 102),Z1153,Z1153⟩,⟨(R u43 Z2245 43),(R Z5864 u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3560,(R Z4728 u127 127)⟩,⟨⟨Z1385,(R (R Z5505 u86 86) u127 127),Z1385,Z1385⟩,⟨Z2522,Z7069,Z2522,Z2522⟩,Z3774,(R (R Z5011 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u107 Z547 107),Z5253,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1755,(R (R Z5708 u93 93) u96 96),Z1755,Z1755⟩,⟨(R Z2839 u127 127),Z7649,(R Z2839 u127 127),(R Z2839 u127 127)⟩,(R (R Z4329 u86 86) u96 96)⟩,⟨⟨Z993,(R Z5320 u86 86),Z993,Z993⟩,⟨Z2066,(R (R Z5785 u96 96) u127 127),Z2066,Z2066⟩,(R (R Z3182 u30 30) u64 64),(R Z4592 u102 102)⟩,⟨⟨Z1179,(R (R Z5453 u86 86) u127 127),Z1179,Z1179⟩,⟨(R u107 Z2277 107),(R Z6626 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3620,(R Z4937 u86 86)⟩,⟨⟨Z1420,(R Z5548 u96 96),Z1420,Z1420⟩,⟨(R u49 Z2576 49),(R (R Z7271 u64 64) u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3862,(R Z5027 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19963 ok19963)
