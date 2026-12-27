import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s34274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 127005875314855) (lf 8855148807692109463576) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200686117023) (lf 116009483894820) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638257833) (lf 8560054952304818077732) (lf 15638257833) (lf 15638257833))) (node (node (lf 84122371432581) (lf 954870333050617872) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964965) (lf 9371765731446508404766) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503843527) (lf 1071972721602969648) (lf 15503843527) (lf 15503843527)) (node (lf 9372026984762366017742) (lf 8707655929791062081578) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9731956873) (lf 1080963977066709046) (lf 9731956873) (lf 9731956873)) (node (lf 12953460881) (lf 7600878308063751618604) (lf 12953460881) (lf 12953460881)) (node (lf 680003) (lf 1153029265873731592) (lf 680003) (lf 680003)) (node (lf 16443580601) (lf 1044936275599523896) (lf 16443580601) (lf 16443580601))) (node (node (lf 2080595987) (lf 7379409277394614468624) (lf 2080595987) (lf 2080595987)) (node (lf 1515577) (lf 9371810782835944980538) (lf 1515577) (lf 1515577)) (node (lf 1826975) (lf 882795697656070180) (lf 1826975) (lf 1826975)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 7822194189957278826520) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738222010417) (lf 17181696160) (lf 35738222010417) (lf 35738222010417)) (node (lf 16846266603) (lf 8707664933691781955620) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269899) (lf 927848735823216664) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 8855355976573503766558) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1044953874296258756) (lf 17181696060) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 141303419363505) (lf 1062942977796046890) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5704458261) (lf 927847087293972544) (lf 5704458261) (lf 5704458261)) (node (lf 1089973376620322978) (lf 9371810775139363586092) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 729111) (lf 792721505279934484) (lf 729111) (lf 729111)) (node (lf 2056435) (lf 1071964470836232252) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 6715389541134645952528) (lf 1302559) (lf 1302559)) (node (lf 12416639129) (lf 7600959383852160712768) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 801737501433020464) (lf 1925315) (lf 1925315)) (lf 3178789))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 101716168335497) (lf 8855337958876459368472) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197630113) (lf 950352991003951142) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726061) (lf 1098968476816998436) (lf 15906726061) (lf 15906726061))) (node (node (lf 1679493) (lf 954870333990141982) (lf 1679493) (lf 1679493)) (node (lf 16040419471) (lf 7379517376979811090472) (lf 16040419471) (lf 16040419471)) (node (lf 15906480331) (lf 738665109706276872) (lf 15906480331) (lf 15906480331)) (node (lf 2007157) (lf 9002839867066505691184) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 954875282128011340) (lf 10268893319) (lf 10268893319)) (node (lf 7852236857) (lf 7084387493895012302902) (lf 7852236857) (lf 7852236857)) (node (lf 2023575) (lf 6789167512429386874900) (lf 2023575) (lf 2023575)) (lf 17181868268)) (node (node (lf 106113677910169) (lf 9371765723749927010320) (lf 106113677910169) (lf 106113677910169)) (node (lf 102816351084699) (lf 8855355999663247949896) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 882806692772347960) (lf 16443580645) (lf 16443580645)) (lf 3211569))) (node (node (node (lf 1122313) (lf 819734301515366416) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 6715389548831227346974) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681115941660810297348) (lf 1071972721200316458) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140203907735787) (lf 792724797909237798) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671497359) (lf 878304193461829676) (lf 10671497359) (lf 10671497359)) (node (lf 62126769446957) (lf 7600959370658021179432) (lf 62126769446957) (lf 62126769446957)) (node (lf 647241) (lf 7231916385199915925512) (lf 647241) (lf 647241)) (node (lf 2023607) (lf 8707691962986127622194) (lf 2023607) (lf 2023607))) (node (node (lf 88520954929289) (lf 6198790635077291409424) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123407757334) (lf 9371846809433940754486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007643) (lf 8707691946493453205524) (lf 1007643) (lf 1007643)) (lf 17249067249)) (node (node (lf 125905692598437) (lf 7822320286348798918672) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356211743) (lf 9372026969911710318676) (lf 35738356211743) (lf 35738356211743)) (node (lf 15638257831) (lf 1099008062188847212) (lf 15638257831) (lf 15638257831)) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 7084306412609045069848) (lf 1384489) (lf 1384489)) (node (lf 12819325087) (lf 116010826072120) (lf 12819325087) (lf 12819325087)) (node (lf 15638241449) (lf 6567833613938326896676) (lf 15638241449) (lf 15638241449))) (node (node (lf 110511187435657) (lf 1143993478645571600) (lf 110511187435657) (lf 110511187435657)) (node (lf 59927477755949) (lf 8855274911780210950174) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646665) (lf 1099000916571226162) (lf 1646665) (lf 1646665)) (node (lf 7584211049) (lf 801734196187250730) (lf 7584211049) (lf 7584211049))) (node (node (lf 10805715081) (lf 864793393975787578) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833321) (lf 7084387488397454164012) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728659) (lf 6272631653468280750094) (lf 1728659) (lf 1728659)) (node (lf 17248755897) (lf 140749836877880) (lf 17248755897) (lf 17248755897))) (node (node (lf 1269907) (lf 8855148803294062952464) (lf 1269907) (lf 1269907)) (node (lf 35737953558569) (lf 8855337977568157040698) (lf 35737953558569) (lf 35737953558569)) (node (lf 876647) (lf 140748495519780) (lf 876647) (lf 876647)) (lf 3211535))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 7084369463003828371480) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702576) (lf 950356289404665892) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040943819) (lf 828752495416639524) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 1144003925751349272) (lf 13624270987) (lf 13624270987)) (node (lf 16040468651) (lf 8855392005370522796062) (lf 16040468651) (lf 16040468651)) (node (lf 1044953874296258696) (lf 639585917903945736) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 141303419314353) (lf 8707718980185845383210) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268876933) (lf 1080971125838446656) (lf 10268876933) (lf 10268876933)) (node (lf 4094107699) (lf 8855337969871575646252) (lf 4094107699) (lf 4094107699)) (node (lf 1827033) (lf 1062937482922655764) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 140753058463804) (lf 17114816747) (lf 17114816747))) (node (node (lf 1288063580368977934) (lf 7527046280379342618640) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 864792845495894168) (lf 7600977398250670227520) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8929278100447367282850) (lf 1044931881311469616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245))) (node (node (node (lf 1006706695) (lf 89619861889040) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 7822347312344609701912) (lf 97318121808009) (lf 97318121808009)) (node (lf 1153027620231053472) (lf 122606687060006) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16175177901) (lf 1153025969217847332) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171471) (lf 774711505823563816) (lf 1171471) (lf 1171471)) (node (lf 16040583311) (lf 9371765736944066543656) (lf 16040583311) (lf 16040583311)) (node (lf 7449731087) (lf 1153011673687425032) (lf 7449731087) (lf 7449731087)) (node (lf 16443662549) (lf 1062946276330930224) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671546503) (lf 954876381639639118) (lf 10671546503) (lf 10671546503)) (node (lf 4093943829) (lf 8855274924974350483510) (lf 4093943829) (lf 4093943829)) (node (lf 5973385241) (lf 6567833605142233874452) (lf 5973385241) (lf 5973385241)) (lf 1720444884832141374)) (node (node (lf 12953329809) (lf 7600896307069098344464) (lf 12953329809) (lf 12953329809)) (node (lf 1126004372998078618) (lf 9371873840927309676616) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676933) (lf 104464342564924) (lf 15906676933) (lf 15906676933)) (lf 3391797))) (node (node (node (lf 40134926082057) (lf 878304191582781456) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736873683535806474) (lf 7527046288075924013086) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 112713432342661) (lf 950357389721616432) (lf 112713432342661) (lf 112713432342661)) (node (lf 132507192058063) (lf 828753594928267302) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955787) (lf 918841537910636588) (lf 113810124955787) (lf 113810124955787)) (node (lf 62125695639569) (lf 7600977385056530694184) (lf 62125695639569) (lf 62125695639569)) (node (lf 647185) (lf 801715504489578504) (lf 647185) (lf 647185)) (node (lf 17114783927) (lf 855781789896507442) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094446217) (lf 7084234350616960499728) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 9371864823832450269238) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 1062930883168141332) (lf 1728715) (lf 1728715)) (lf 2105585)) (node (node (lf 1026913085091496068) (lf 7822338300747308433424) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823216705591) (lf 116007604027400) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266164902) (lf 6494001601647080685604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 8855193843688383250456) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325175) (lf 116011228725310) (lf 17114325175) (lf 17114325175)) (node (lf 132506789159081) (lf 7231916400593078714404) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379382255801213173892) (lf 774708756306296856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577771) (lf 8855301933377975222302) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047028745) (lf 140752455139384) (lf 7047028745) (lf 7047028745)) (node (lf 62129722695729) (lf 828755793951522858) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1204243) (lf 927848738104918074) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 7822257251347178405932) (lf 132503030800529) (lf 132503030800529)) (node (lf 102762089264516544363790356) (lf 765690006005432334) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153056760913395896) (lf 9003074058645175894072) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10671579275) (lf 6862945479326081286160) (lf 10671579275) (lf 10671579275)) (node (lf 4362543129) (lf 9371864826031473524794) (lf 4362543129) (lf 4362543129)) (node (lf 1990885) (lf 792727003643379754) (lf 1990885) (lf 1990885)) (lf 3408153))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 7379535382582227583000) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691389089) (lf 116009483075620) (lf 106115691389089) (lf 106115691389089)) (node (lf 1941613) (lf 8781478931584518651940) (lf 1941613) (lf 1941613))) (node (node (lf 1417355) (lf 878296495940796446) (lf 1417355) (lf 1417355)) (node (lf 12819243151) (lf 7084324435803647606824) (lf 12819243151) (lf 12819243151)) (node (lf 15772262603) (lf 87970057519112) (lf 15772262603) (lf 15772262603)) (node (lf 1153054011731837104) (lf 9003074050948594499626) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 954846693886673028) (lf 927851485340483656) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094058533) (lf 8855355984270085161004) (lf 4094058533) (lf 4094058533)) (node (lf 1728711) (lf 6567779561946705330196) (lf 1728711) (lf 1728711)) (node (lf 17249034485) (lf 140753461166140) (lf 17249034485) (lf 17249034485))) (node (node (lf 8191210140627843104918) (lf 9371720687753653223440) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064487979) (lf 7822347334334842257472) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 828760198708920370) (lf 7047258181) (lf 7047258181)) (lf 3309863))) (node (node (node (lf 10134560903) (lf 734173610343907344) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 9372026936926361485336) (lf 128104447385737) (lf 128104447385737)) (node (lf 581699) (lf 1004399485335765034) (lf 581699) (lf 581699)) (node (lf 15906480301) (lf 1153049058962374692) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961593097067841052682) (lf 864783498371137576) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1071961176731369614) (lf 8855274917277769089064) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 999912930287337614) (lf 8560036922513145774088) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443547861) (lf 8707718983484380266544) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 1144027568137027662) (lf 1253401) (lf 1253401)) (node (lf 11363464596172407341076) (lf 7600923349557583544374) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 14564368585) (lf 9002803822876323872788) (lf 14564368585) (lf 14564368585)) (lf 141304358985975)) (node (node (lf 319523) (lf 7379562399781945344016) (lf 319523) (lf 319523)) (node (lf 4362575931) (lf 7822347340931912024140) (lf 4362575931) (lf 4362575931)) (node (lf 15369543845) (lf 130852622024764) (lf 15369543845) (lf 15369543845)) (lf 3506487))) (node (node (node (lf 79791760605869320014209030) (lf 900799095143686160) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12550758539) (lf 9371720695450234617886) (lf 12550758539) (lf 12550758539)) (node (lf 7822338331541218279556) (lf 122607358148656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175194319) (lf 1044926379994873894) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 1080958479508570156) (lf 13892706439) (lf 13892706439)) (node (lf 11216124826914660876304) (lf 7822347321140702724136) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 630801) (lf 1153022668803866632) (lf 630801) (lf 630801)) (node (lf 16577896633) (lf 1098976173398392882) (lf 16577896633) (lf 16577896633))) (node (node (lf 119309428007049) (lf 7822104113566684741648) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802505322675) (lf 8855392018564662329398) (lf 135802505322675) (lf 135802505322675)) (node (lf 1663131) (lf 9003074038853966594068) (lf 1663131) (lf 1663131)) (lf 3187075)) (node (node (lf 10847144912192706764834) (lf 8855364976076177129488) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12953575611) (lf 140752454795278) (lf 12953575611) (lf 12953575611)) (node (lf 108807456308923179341512744) (lf 8560036937906308562980) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 7084324427007554584600) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 129756533358700) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 6789203550022498926628) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793767399556) (lf 878304192119652376) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686309) (lf 7822320294045380313118) (lf 11879686309) (lf 11879686309)) (node (lf 128107668906181) (lf 129756532932668) (lf 128107668906181) (lf 128107668906181)) (node (lf 141303419363565) (lf 1153022671085568042) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013756563) (lf 1144016570873266234) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 7527136367765052981292) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 1062927584633257998) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056315) (lf 1098982770468175932) (lf 2056315) (lf 2056315))) (node (node (lf 1319067) (lf 7600815242275805528080) (lf 1319067) (lf 1319067)) (node (lf 106115288719513) (lf 8855392020763685584954) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990887) (lf 1044928582776586282) (lf 1990887) (lf 1990887)) (lf 3408159))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 8855301930079440338968) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744801) (lf 1062972118612672548) (lf 141300197744801) (lf 141300197744801)) (node (lf 13429734148748914294828) (lf 882795691481989156) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1417361) (lf 864780749256523806) (lf 1417361) (lf 1417361)) (node (lf 11476983951) (lf 8855211866882985787432) (lf 11476983951) (lf 11476983951)) (node (lf 1679437) (lf 6125057697579801018376) (lf 1679437) (lf 1679437)) (node (lf 16443662515) (lf 9002812845468741419056) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563207) (lf 1080973874818842696) (lf 2080563207) (lf 2080563207)) (node (lf 7852154917) (lf 9371873825534146887724) (lf 7852154917) (lf 7852154917)) (node (lf 2023647) (lf 9002749779680795328532) (lf 2023647) (lf 2023647)) (node (lf 140754267570412) (lf 8707908145663846449220) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10805829785) (lf 7527091316375616405520) (lf 10805829785) (lf 10805829785)) (node (lf 94905178124558541550665754) (lf 9371900858127027437632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 1098976176351641650) (lf 7852564549) (lf 7852564549)) (lf 3244331))) (node (node (node (lf 13355835527) (lf 878294295977984016) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 7379454321087469649950) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663171) (lf 122606955495466) (lf 1663171) (lf 1663171)) (node (lf 13503584177088541573222) (lf 1153055656032239652) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 113809185431691) (lf 878301994438541356) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605737) (lf 7822284270745919422504) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302231113) (lf 8560054936911655288840) (lf 5302231113) (lf 5302231113)) (node (lf 8523800631) (lf 1153049059767681072) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573028832560988180) (lf 1144030866671910996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638307680295) (lf 7527172402059630149686) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564270233) (lf 8707664924895688933396) (lf 14564270233) (lf 14564270233)) (lf 9445881521099197104318)) (node (node (lf 1400995) (lf 8855301925681393827856) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 9372026965513663807564) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 1098982773421408318) (lf 7449927719) (lf 7449927719)) (lf 3506491))) (node (node (node (lf 110510650499207) (lf 927831143100301328) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131685) (lf 7527091324072197799966) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 1044951123838697520) (lf 1630279) (lf 1630279)) (node (lf 140203773452495) (lf 6567833617236861780010) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 26939175854089) (lf 837769597188259894) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686381) (lf 6863008545114027376684) (lf 16174686381) (lf 16174686381)) (node (lf 7583899665) (lf 1071931485487333384) (lf 7583899665) (lf 7583899665)) (node (lf 17248985321) (lf 9003074055346641010738) (lf 17248985321) (lf 17248985321))) (node (node (lf 7969822186296669536392) (lf 6346391609265000529936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651925142) (lf 7527136375461634375738) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761933) (lf 801730904363253796) (lf 761933) (lf 761933)) (lf 3350935)) (node (node (lf 12282306727) (lf 9372026932528314974224) (lf 12282306727) (lf 12282306727)) (node (lf 106115691372703) (lf 1004403881905946644) (lf 106115691372703) (lf 106115691372703)) (node (lf 16175145191) (lf 6789167521225479897124) (lf 16175145191) (lf 16175145191)) (lf 3293521))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 12282290311) (lf 6346436649659320827928) (lf 12282290311) (lf 12282290311)) (node (lf 12819325111) (lf 122606553661476) (lf 12819325111) (lf 12819325111)) (node (lf 16175145189) (lf 8707628904894762926116) (lf 16175145189) (lf 16175145189))) (node (node (lf 110511187370117) (lf 1080943082922860560) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723179) (lf 7084387480700872769566) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893165191) (lf 140751649767472) (lf 13893165191) (lf 13893165191)) (node (lf 1974385) (lf 9002803834970951778346) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 1080971125167358006) (lf 10805715087) (lf 10805715087)) (node (lf 16174817457) (lf 7822239236948668891180) (lf 16174817457) (lf 16174817457)) (node (lf 1745107) (lf 8707908112678497615880) (lf 1745107) (lf 1745107)) (node (lf 16443449529) (lf 1062950674377441336) (lf 16443449529) (lf 16443449529))) (node (node (lf 2080595979) (lf 7526983229984559317008) (lf 2080595979) (lf 2080595979)) (node (lf 4362543159) (lf 7527172404258653405242) (lf 4362543159) (lf 4362543159)) (node (lf 23623073880) (lf 1044925284241702948) (lf 23623073880) (lf 23623073880)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 8855211858086892765208) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806208975238779568176) (lf 1004393987374891044) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906726091) (lf 8781451909986754379812) (lf 15906726091) (lf 15906726091))) (node (node (lf 1400971) (lf 954852741401444376) (lf 1400971) (lf 1400971)) (node (lf 11879669927) (lf 9371864810638310735902) (lf 11879669927) (lf 11879669927)) (node (lf 972888033719779464) (lf 140752455237700) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 141303419347177) (lf 1071950177185005610) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268876947) (lf 927848738507571264) (lf 10268876947) (lf 10268876947)) (node (lf 1089971177395601554) (lf 7527172396562072010796) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974871) (lf 801728704534691860) (lf 974871) (lf 974871)) (node (lf 2056427) (lf 140750642249788) (lf 2056427) (lf 2056427))) (node (node (lf 1288046537603203086) (lf 6862963493724590800912) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12953526441) (lf 7822320312737077985344) (lf 12953526441) (lf 12953526441)) (node (lf 1925283) (lf 828759099197292592) (lf 1925283) (lf 1925283)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 9371846792941266337816) (lf 128105521160359) (lf 128105521160359)) (node (lf 869299194036617376) (lf 950356289538883622) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16175177957) (lf 140748494700580) (lf 16175177957) (lf 16175177957))) (node (node (lf 13758734469) (lf 1080953531370700830) (lf 13758734469) (lf 13758734469)) (node (lf 12819161231) (lf 7527091329569755938856) (lf 12819161231) (lf 12819161231)) (node (lf 15906480325) (lf 7231862342004387381256) (lf 15906480325) (lf 15906480325)) (node (lf 7852564565) (lf 855780690384879664) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282175639) (lf 954875284275494988) (lf 12282175639) (lf 12282175639)) (node (lf 3825508373) (lf 7379535399074901999670) (lf 3825508373) (lf 3825508373)) (node (lf 9076798002143725928598) (lf 765693304540315668) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2089087)) (node (node (lf 106113677910161) (lf 7084387473004291375120) (lf 106113677910161) (lf 106113677910161)) (node (lf 138001260109995) (lf 9371864833728054919240) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241477) (lf 1062950677867495480) (lf 15638241477) (lf 15638241477)) (lf 3244337))) (node (node (node (lf 22541666230281) (lf 878301992559493136) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034107016) (lf 6862963501421172195358) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681115943859833552900) (lf 1098994318964588586) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507192090831) (lf 7010555472807673069606) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113810124972175) (lf 864785697394393132) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695672337) (lf 7822320299542938452008) (lf 62125695672337) (lf 62125695672337)) (node (lf 7583948873) (lf 8560081958509419560968) (lf 7583948873) (lf 7583948873)) (node (lf 17114783987) (lf 8781478939281100046386) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462601) (lf 6346364587667236257808) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091763) (lf 7600977392753112088630) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696388744587329562) (lf 9002839851673342902292) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 17249067201)) (node (node (lf 774711505958748292) (lf 8855337954478412857360) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823350956087) (lf 950352988990685192) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040911015) (lf 140753327358060) (lf 16040911015) (lf 16040911015)) (lf 3440961)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 7379454317788934766616) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325179) (lf 122607895838776) (lf 17114325179) (lf 17114325179)) (node (lf 128108474212521) (lf 6789194542823244169252) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110512261177481) (lf 1144021517400522768) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477723173) (lf 9371783745845017919518) (lf 59927477723173) (lf 59927477723173)) (node (lf 7047028805) (lf 140751649783858) (lf 7047028805) (lf 7047028805)) (node (lf 62129856913457) (lf 8707664936990316838954) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456905) (lf 900822190994817082) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 7379535393577343860780) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 738668408241160206) (lf 1744981) (lf 1744981)) (node (lf 15638143161) (lf 9002866893062316474424) (lf 15638143161) (lf 15638143161))) (node (node (lf 1269899) (lf 9371657637358869921808) (lf 1269899) (lf 1269899)) (node (lf 35737953558553) (lf 9371846811632964010042) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 91270203015206) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244303))) (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 7379517368183718068248) (lf 31339370061833) (lf 31339370061833)) (node (lf 1441187619047669808) (lf 1004399484933111844) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040943787) (lf 7010591500505180471332) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 1144021517937393688) (lf 11476885643) (lf 11476885643)) (node (lf 12819243175) (lf 9372026940224896368670) (lf 12819243175) (lf 12819243175)) (node (lf 1044953874296242312) (lf 666607515668217864) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1153054011731837160) (lf 8560172049193664806954) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295441557) (lf 1144019869408149568) (lf 14295441557) (lf 14295441557)) (node (lf 3825623077) (lf 9371846803936382615596) (lf 3825623077) (lf 3825623077)) (node (lf 1777863) (lf 1098966279941685268) (lf 1777863) (lf 1777863)) (node (lf 17114816699) (lf 1071986461069115452) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551816850382935736334) (lf 7600833256674315042832) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1531963) (lf 7822338327135587500096) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1062946279820984368) (lf 1876069) (lf 1876069)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 734170311808974864) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289445) (lf 8855364980474223640600) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933327044768) (lf 1044957720237375526) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507057627309) (lf 8560172045895129923620) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43432789811215) (lf 878296496611885096) (lf 43432789811215) (lf 43432789811215)) (node (lf 855780697633505422) (lf 7084387486198430908456) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12322920480632667160590) (lf 6494001586253917896712) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007269) (lf 1071953475719888944) (lf 2007269) (lf 2007269))) (node (node (lf 12282224791) (lf 954876383787122766) (lf 12282224791) (lf 12282224791)) (node (lf 7852236837) (lf 9371783759039157452854) (lf 7852236837) (lf 7852236837)) (node (lf 729161) (lf 6789194534027151147028) (lf 729161) (lf 729161)) (lf 1720444884832075838)) (node (node (lf 106113677861009) (lf 7822257235954015617040) (lf 106113677861009) (lf 106113677861009)) (node (lf 1126004372998013082) (lf 8855392028460266979400) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676901) (lf 107762877497404) (lf 15906676901) (lf 15906676901)) (lf 3359031))) (node (node (node (lf 79790579942186610048679940) (lf 864780748316999696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380117200906) (lf 7600833264370896437278) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 125908377215173) (lf 950360688256548912) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175194343) (lf 8560118003799113007142) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 927848737165393964) (lf 13892706443) (lf 13892706443)) (node (lf 62126769446929) (lf 7822338313941447966760) (lf 62126769446929) (lf 62126769446929)) (node (lf 7583948817) (lf 828737102253850632) (lf 7583948817) (lf 7583948817)) (node (lf 16577781943) (lf 882803388063383602) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349897) (lf 7379382255796850196496) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802102669479) (lf 7822347328837284118582) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 1098959680723976212) (lf 2056403) (lf 2056403)) (lf 2105537)) (node (node (lf 1026915284114751620) (lf 8855355968876922372112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823216705567) (lf 122604673794056) (lf 69823216705567) (lf 69823216705567)) (node (lf 1908841) (lf 6567788577942053109796) (lf 1908841) (lf 1908841)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 31339370061863) (lf 9371702677753190219800) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200551833759) (lf 122608298491966) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638012073) (lf 8560081973902582349860) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379454313395251101828) (lf 878296495538143256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234469) (lf 9371810767442782191646) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 122608297689148) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194609) (lf 8560118005998136262698) (lf 7584194609) (lf 7584194609))) (node (node (lf 10134659219) (lf 954865386523361338) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 8855274919476792344620) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974726248130400632852) (lf 8707628892800135020558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1108019664322756792) (lf 1153055657374416952) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12550660251) (lf 7084306408210998558736) (lf 12550660251) (lf 12550660251)) (node (lf 3825541145) (lf 7822347331036307374138) (lf 3825541145) (lf 3825541145)) (node (lf 1876163) (lf 828755800662409258) (lf 1876163) (lf 1876163)) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824421) (lf 7822257240352062128152) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744825) (lf 122606552842276) (lf 141300197744825) (lf 141300197744825)) (node (lf 62129722466349) (lf 9002839860469435924516) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1679499) (lf 819744752982736926) (lf 1679499) (lf 1679499)) (node (lf 16040583345) (lf 7379472340983537303592) (lf 16040583345) (lf 16040583345)) (node (lf 13893197963) (lf 882793497022201864) (lf 13893197963) (lf 13893197963)) (node (lf 1153054011731804336) (lf 1153051258388316202) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1237015) (lf 927851487487967304) (lf 1237015) (lf 1237015)) (node (lf 4094058517) (lf 9371864818334892130348) (lf 4094058517) (lf 4094058517)) (node (lf 2023635) (lf 6789140490831622602772) (lf 2023635) (lf 2023635)) (node (lf 17249034477) (lf 140753863868476) (lf 17249034477) (lf 17249034477))) (node (node (lf 8191210140627843104910) (lf 6863008529720864587792) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638576115755) (lf 8855365002464456196160) (lf 34638576115755) (lf 34638576115755)) (node (lf 7047258149) (lf 97867272781874) (lf 7047258149) (lf 7047258149)) (lf 3326247))) (node (node (node (lf 11208302727) (lf 711647910458277904) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 6346436652957855711262) (lf 101716705222793) (lf 101716705222793)) (node (lf 614467) (lf 950357389318963242) (lf 614467) (lf 614467)) (node (lf 8855504637150434525356) (lf 8781713118765142343716) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593097067841052678) (lf 1080971124227833896) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1071961176731336846) (lf 9371783751342576058408) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1071978770998050958) (lf 6494019600652427411464) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023543) (lf 8560172052492199690288) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 1080980469741125716) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499191) (lf 7822284278442500816950) (lf 1499191) (lf 1499191)) (node (lf 1777877) (lf 6789203541226405904404) (lf 1777877) (lf 1777877)) (lf 141304358887615)) (node (node (lf 352291) (lf 7527136352371890192400) (lf 352291) (lf 352291)) (node (lf 35738222026797) (lf 8855365009061525962828) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 134151156957244) (lf 1892455) (lf 1892455)) (lf 3522871))) (node (node (node (lf 79791760605869320014209028) (lf 900827137522073616) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15772115115) (lf 6863008537417445982238) (lf 15772115115) (lf 15772115115)) (node (lf 8412634141899923931268) (lf 1004407182319927344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203773485263) (lf 1062940778772791334) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13892837519) (lf 1080971124496269356) (lf 13892837519) (lf 13892837519)) (node (lf 11216124835161333628944) (lf 8855364989270316662824) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 7583932433) (lf 882780298319200264) (lf 7583932433) (lf 7583932433)) (node (lf 17249001705) (lf 140749434224690) (lf 17249001705) (lf 17249001705))) (node (node (lf 6789122479188201341064) (lf 8855121781696298680336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802505322663) (lf 9371900852629469298742) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056347) (lf 747687708834709540) (lf 2056347) (lf 2056347)) (lf 3195139)) (node (node (lf 10847144904496058220550) (lf 9371873810140984098832) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115691405471) (lf 950349691261059092) (lf 106115691405471) (lf 106115691405471)) (node (lf 13282128667113555558440) (lf 1153012775078117412) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 7379472332187444281368) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356260921) (lf 129757338665068) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315742763) (lf 801730897652367396) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 864780748853870616) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 8855337962174994251806) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 129757338239036) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192107185) (lf 855777391849996330) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 900825489529700416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 7600923344060025405484) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098997070630109332) (lf 1071934784022216718) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523833403) (lf 140750239547452) (lf 8523833403) (lf 8523833403))) (node (node (lf 1269909) (lf 7822176171160722800656) (lf 1269909) (lf 1269909)) (node (lf 12953526455) (lf 9371900854828492554298) (lf 12953526455) (lf 12953526455)) (node (lf 1892547) (lf 1062942981286101034) (lf 1892547) (lf 1892547)) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222823) (lf 7527172385566955733016) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115288670369) (lf 1099000915631702052) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175177963) (lf 1044925280483246116) (lf 16175177963) (lf 16175177963))) (node (node (lf 1679505) (lf 878307491057238046) (lf 1679505) (lf 1679505)) (node (lf 16040419495) (lf 9371720700947792756776) (lf 16040419495) (lf 16040419495)) (node (lf 7315497029) (lf 6272631650169745866760) (lf 7315497029) (lf 7315497029)) (node (lf 16577880243) (lf 1153019372953288752) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691241495) (lf 1144024267454660680) (lf 3691241495) (lf 3691241495)) (node (lf 7852154901) (lf 8855392013067104190508) (lf 7852154901) (lf 7852154901)) (node (lf 1826967) (lf 1153011674492731412) (lf 1826967) (lf 1826967)) (lf 17181917428)) (node (node (lf 10805829777) (lf 7600878292670588829712) (lf 10805829777) (lf 10805829777)) (node (lf 105015911276715) (lf 9372026958916594040896) (lf 105015911276715) (lf 105015911276715)) (node (lf 7852564517) (lf 140749435043890) (lf 7852564517) (lf 7852564517)) (lf 3309867))) (node (node (node (lf 11208417415) (lf 774708755769425936) (lf 11208417415) (lf 11208417415)) (node (lf 6789194545579406164104) (lf 7600815249972386922526) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1613893) (lf 950367284923760682) (lf 1613893) (lf 1613893)) (node (lf 13503521126143666995278) (lf 6494019617145101828134) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 87420906365063) (lf 837764092583575587) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055115281) (lf 8855301938875533361192) (lf 26941055115281) (lf 26941055115281)) (node (lf 647245) (lf 8707628889501600137224) (lf 647245) (lf 647245)) (node (lf 2023667) (lf 9003074054247129382960) (lf 2023667) (lf 2023667))) (node (node (lf 10330573028832560988168) (lf 1144046257687216240) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93694038668630720082395158) (lf 7600959378354602573878) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777817) (lf 9002812830075578630164) (lf 1777817) (lf 1777817)) (lf 9445881518900173848766)) (node (node (lf 1466531) (lf 9371810759746200797200) (lf 1466531) (lf 1466531)) (node (lf 35738356244535) (lf 8855392031758801862734) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040927463) (lf 140750240350270) (lf 16040927463) (lf 16040927463)) (lf 3522875))) (node (node (node (lf 92919001325703) (lf 927820693310562320) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538393350187) (lf 7600878300367170224158) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893181639) (lf 1044957720908464176) (lf 13893181639) (lf 13893181639)) (node (lf 17114718439) (lf 792726996932493354) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973577) (lf 864791194952532022) (lf 1140973577) (lf 1140973577)) (node (lf 12953460905) (lf 7084369473998944649260) (lf 12953460905) (lf 12953460905)) (node (lf 925713) (lf 1098953083654209544) (lf 925713) (lf 925713)) (node (lf 17248985305) (lf 1153055656971763762) (lf 17248985305) (lf 17248985305))) (node (node (lf 7969822190145161576584) (lf 6715326490739862650896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076626847213796245654) (lf 7600923351756606799930) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 828752502127525924) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 11342766215) (lf 6346391613663047041048) (lf 11342766215) (lf 11342766215)) (node (lf 140200686117047) (lf 122605479100436) (lf 140200686117047) (lf 140200686117047)) (node (lf 132506789404873) (lf 765702100633337892) (lf 132506789404873) (lf 132506789404873)) (lf 3391829))))) (node (node (node (node (node (lf 90119) (lf 3539287) (lf 90119) (lf 90119)) (node (lf 15503646887) (lf 6715371531134182948888) (lf 15503646887) (lf 15503646887)) (node (lf 105015911309471) (lf 116010289201200) (lf 105015911309471) (lf 105015911309471)) (node (lf 132506789388489) (lf 8781415881189735350308) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110512261111941) (lf 1080971122617221136) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538393350181) (lf 7379535385880762466334) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503777927) (lf 140752455073840) (lf 15503777927) (lf 15503777927)) (node (lf 62129856946281) (lf 1153018273038991402) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11879456911) (lf 1144014371850010678) (lf 11879456911) (lf 11879456911)) (node (lf 16174686353) (lf 8855256905078282829868) (lf 16174686353) (lf 16174686353)) (node (lf 1728707) (lf 1153049057083326472) (lf 1728707) (lf 1728707)) (node (lf 17248887001) (lf 1071957873766400056) (lf 17248887001) (lf 17248887001))) (node (node (lf 3959676955) (lf 7600770206279531741200) (lf 3959676955) (lf 3959676955)) (node (lf 3825655849) (lf 7600959380553625829434) (lf 3825655849) (lf 3825655849)) (node (lf 843877) (lf 1062939682751217700) (lf 843877) (lf 843877)) (lf 3326217))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 9371720692151699734552) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806208975238779568176) (lf 950352990869733412) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906726059) (lf 9002812838871671652388) (lf 15906726059) (lf 15906726059))) (node (node (lf 1663115) (lf 1080953530968047640) (lf 1663115) (lf 1663115)) (node (lf 12819243179) (lf 8855364983772758523934) (lf 12819243179) (lf 12819243179)) (node (lf 1044945627757707400) (lf 140753059438696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057856689) (lf 1098971775351881770) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117108257235091) (lf 954868685058244672) (lf 117108257235091) (lf 117108257235091)) (node (lf 1089973376418857106) (lf 7600959372857044434988) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12618104419557378146326) (lf 828750302298963988) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2056379) (lf 1062977062656868412) (lf 2056379) (lf 2056379))) (node (node (lf 1288063580369010710) (lf 7084324422609508073488) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12953526425) (lf 8855337980866691924032) (lf 12953526425) (lf 12953526425)) (node (lf 1990851) (lf 96767761154096) (lf 1990851) (lf 1990851)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 7822338305145354944536) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231119024) (lf 1004399485067329574) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132507057823949) (lf 8707718976887310499876) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1679533) (lf 1080971123556745246) (lf 1679533) (lf 1679533)) (node (lf 16040583335) (lf 7600878305864728363048) (lf 16040583335) (lf 16040583335)) (node (lf 129756131049668) (lf 8560027915313891016712) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007283) (lf 882802288551755824) (lf 2007283) (lf 2007283))) (node (node (lf 10671546515) (lf 1080976073842098252) (lf 10671546515) (lf 10671546515)) (node (lf 7852204069) (lf 7600896327959819272246) (lf 7852204069) (lf 7852204069)) (node (lf 1777753) (lf 8707628896098669903892) (lf 1777753) (lf 1777753)) (lf 69826975227967)) (node (node (lf 10805780625) (lf 7379535378184181071888) (lf 10805780625) (lf 10805780625)) (node (lf 855786745484361882) (lf 7822347338732888768584) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638241445) (lf 1098979474886524984) (lf 15638241445) (lf 15638241445)) (lf 3309873))) (node (node (node (lf 40133852274697) (lf 837759150552727568) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 7084324430306089467934) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 140751649718314) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175194347) (lf 8560081975002093977638) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 878307491996762156) (lf 13892722831) (lf 13892722831)) (node (lf 35737416572945) (lf 8855337967672552390696) (lf 35737416572945) (lf 35737416572945)) (node (lf 5302198289) (lf 8707655911099364409352) (lf 5302198289) (lf 5302198289)) (node (lf 16577880247) (lf 9002839868166017318962) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954912905) (lf 6715299469142098378768) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107957927) (lf 7822338321638029361206) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056415) (lf 1153022669609173012) (lf 2056415) (lf 2056415)) (lf 17249067249)) (node (node (lf 1026915284316102818) (lf 9371846788543219826704) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823350956063) (lf 950356287525617672) (lf 69823350956063) (lf 69823350956063)) (node (lf 16577781927) (lf 140753864228980) (lf 16577781927) (lf 16577781927)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 7600815246673852039192) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200551866527) (lf 14161281084) (lf 140200551866527) (lf 140200551866527)) (node (lf 16175145161) (lf 792723698397610020) (lf 16175145161) (lf 16175145161))) (node (node (lf 110512261243017) (lf 734173610880778264) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292645) (lf 7379562407478526738462) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899512329) (lf 122607895019576) (lf 4899512329) (lf 4899512329)) (node (lf 7584210993) (lf 9002812842170206535722) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879587985) (lf 900827140340645946) (lf 11879587985) (lf 11879587985)) (node (lf 106114751733905) (lf 7527109346167288709164) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327135043605) (lf 8707601871202370748430) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153056760913527000) (lf 1153025970560024632) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1532059) (lf 6346436645261274316816) (lf 1532059) (lf 1532059)) (node (lf 31339772715033) (lf 7822338323837052616762) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 1071947981517602854) (lf 1892581) (lf 1892581)) (lf 3293455))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 57728186064937) (lf 8855256894083166552088) (lf 57728186064937) (lf 57728186064937)) (node (lf 1441187618913452080) (lf 1004400584444756004) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15772246187) (lf 8560118002699601379364) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 878294296917508126) (lf 13624500363) (lf 13624500363)) (node (lf 11879637135) (lf 6715389554328785485864) (lf 11879637135) (lf 11879637135)) (node (lf 1663051) (lf 738678308946083848) (lf 1663051) (lf 1663051)) (node (lf 9445818464107210014896) (lf 8707908131370195288106) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117108257235077) (lf 1144021520621748288) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825623061) (lf 7600977387255553949740) (lf 3825623061) (lf 3825623061)) (node (lf 2023641) (lf 140748226986004) (lf 2023641) (lf 2023641)) (node (lf 16846315707) (lf 1099008059235991612) (lf 16846315707) (lf 16846315707))) (node (node (lf 105014166282383) (lf 7822194185559232315408) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638710399027) (lf 8855355995265201438784) (lf 34638710399027) (lf 34638710399027)) (node (lf 7315726437) (lf 1098975076840013872) (lf 7315726437) (lf 7315726437)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 684626312694005776) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 8855392002071987912728) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027619828400288) (lf 140752454991910) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15906676941) (lf 8707745998485074772004) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961376916589078724614) (lf 819747502097350696) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1071961176731369638) (lf 7379535391378320605224) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405532717199) (lf 6789149491433807593480) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007253) (lf 1098975073886765104) (lf 2007253) (lf 2007253))) (node (node (lf 12282159239) (lf 1080977173353726030) (lf 12282159239) (lf 12282159239)) (node (lf 7852236821) (lf 7379562420672666271798) (lf 7852236821) (lf 7852236821)) (node (lf 729113) (lf 792714902304587796) (lf 729113) (lf 729113)) (lf 1720444884563640382)) (node (node (lf 864779649745617040) (lf 8855274904083629555728) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1126002723126591642) (lf 9371900862525073948744) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443547845) (lf 127554087092284) (lf 16443547845) (lf 16443547845)) (lf 3408183))) (node (node (node (lf 79791760605864921497911300) (lf 864770297789153296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550774955) (lf 7822194193255813709854) (lf 12550774955) (lf 12550774955)) (node (lf 117111478853765) (lf 1004403883784994864) (lf 117111478853765) (lf 117111478853765)) (node (lf 140203907735759) (lf 1153022670817132582) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671480967) (lf 954857689941966892) (lf 10671480967) (lf 10671480967)) (node (lf 11215908654132547092496) (lf 8855355982071061905448) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 630857) (lf 7010591485112017682440) (lf 630857) (lf 630857)) (node (lf 17249001717) (lf 1062947375842558002) (lf 17249001717) (lf 17249001717))) (node (node (lf 119307817394313) (lf 7526956208386795044880) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015642841255) (lf 8855364996966898057270) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728667) (lf 140747420958740) (lf 1728667) (lf 1728667)) (lf 17248952513)) (node (node (lf 1368103) (lf 9371864802941729341456) (lf 1368103) (lf 1368103)) (node (lf 69823216672799) (lf 140752454746120) (lf 69823216672799) (lf 69823216672799)) (node (lf 62129453998121) (lf 6789149506826970382372) (lf 62129453998121) (lf 62129453998121)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 6715389545532692463640) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114325151) (lf 116011631378500) (lf 17114325151) (lf 17114325151)) (node (lf 8855486620552901755048) (lf 8707655926492527198244) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454317793297612932) (lf 819744752580083736) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125925) (lf 7527172388865490616350) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 122608700391484) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161841) (lf 8707691958588081111082) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013707411) (lf 1080966176089964602) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827363070096) (lf 9371783753541599313964) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134704470204565) (lf 792711603769704462) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153056760108089528) (lf 882809985133166652) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 12550627475) (lf 7379454313390888255504) (lf 12550627475) (lf 12550627475)) (node (lf 35737953443865) (lf 8855364999165921312826) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876131) (lf 93469226270762) (lf 1876131) (lf 1876131)) (lf 3522841))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 101716168335525) (lf 8855274908481676066840) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691323553) (lf 1044957720103157796) (lf 106115691323553) (lf 106115691323553)) (node (lf 110016382146554406048989228) (lf 1153022670682914852) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758734475) (lf 878301993499017246) (lf 13758734475) (lf 13758734475)) (node (lf 16040468623) (lf 7527046293573482151976) (lf 16040468623) (lf 16040468623)) (node (lf 15772246155) (lf 1098966279136378888) (lf 15772246155) (lf 15772246155)) (node (lf 1153054011597586608) (lf 6789203556619568693296) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2080579607) (lf 954873083104755784) (lf 2080579607) (lf 2080579607)) (node (lf 7852236851) (lf 7822347323339725979692) (lf 7852236851) (lf 7852236851)) (node (lf 1728663) (lf 738671706776043540) (lf 1728663) (lf 1728663)) (node (lf 16846332141) (lf 9003056047545201262654) (lf 16846332141) (lf 16846332141))) (node (node (lf 8191210140627843072142) (lf 7084369458605781860368) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 94902964506261946789871642) (lf 9371873836529263165504) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693637) (lf 855781796473192498) (lf 7315693637) (lf 7315693637)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 878288798419763216) (lf 13355786375) (lf 13355786375)) (node (lf 128105521225897) (lf 6715371534432717832222) (lf 128105521225897) (lf 128105521225897)) (node (lf 1614019) (lf 950360687853895722) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 9003074047650059616292) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 1144021519011135528) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176328683662) (lf 7379562412976084877352) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1071978770998018190) (lf 765686707470549000) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8523800691) (lf 8707746005082144538672) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330428896601853558792) (lf 1080980471888609364) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772796967) (lf 8855301946572114755638) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368537) (lf 801722101559345172) (lf 14564368537) (lf 14564368537)) (lf 9445881521099734106334)) (node (node (lf 1351843) (lf 7600923328666862616592) (lf 1351843) (lf 1351843)) (node (lf 4094124077) (lf 8855392030659290234956) (lf 4094124077) (lf 4094124077)) (node (lf 7449944167) (lf 17181179964) (lf 7449944167) (lf 7449944167)) (lf 3359035))) (node (node (node (lf 84122371432583) (lf 918813493921603600) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633913990596238000266) (lf 7084369466302363254814) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670170696942895236) (lf 950367285326413872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114718443) (lf 140748628918310) (lf 17114718443) (lf 17114718443))) (node (node (lf 7600770206283894702214) (lf 1144008874291871788) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686313) (lf 8855392010868080934952) (lf 11879686313) (lf 11879686313)) (node (lf 925769) (lf 1044909887320457224) (lf 925769) (lf 925769)) (node (lf 17249001657) (lf 8707718984583891894322) (lf 17249001657) (lf 17249001657))) (node (node (lf 7969714099905612644488) (lf 9371630615761105649680) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7010591510958326464662) (lf 9372026953419035902006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021966727823514) (lf 765702107344224292) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3227907)) (node (node (lf 88859811120682653817520134) (lf 8855391997673941401616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200686117051) (lf 1004392886789505044) (lf 140200686117051) (lf 140200686117051)) (node (lf 13282160193960348811304) (lf 6494019616045590200356) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3228009) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 7527046284777389129752) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356260913) (lf 130856044986478) (lf 35738356260913) (lf 35738356260913)) (node (lf 7449960491) (lf 7010564478907416199204) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 900809545872900120) (lf 2885804043) (lf 2885804043)) (node (lf 15906250925) (lf 9371846796239801221150) (lf 15906250925) (lf 15906250925)) (node (lf 128106595131529) (lf 134155384815676) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419363561) (lf 882798990016872490) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 133603213631667) (lf 7822284272944942678060) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098995421161226388) (lf 140747018305550) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8255266875) (lf 1044942872669356092) (lf 8255266875) (lf 8255266875))) (node (node (lf 1319061) (lf 8855193839290336739344) (lf 1319061) (lf 1319061)) (node (lf 101717107875993) (lf 9372026955618059157562) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892515) (lf 1098971778305130538) (lf 1892515) (lf 1892515)) (lf 3490079))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 97318121824393) (lf 7600959361861928157208) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695665) (lf 140751649669156) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507057873101) (lf 1062939679261163556) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758734481) (lf 918823944785068062) (lf 13758734481) (lf 13758734481)) (node (lf 12819193999) (lf 6863008542915004121128) (lf 12819193999) (lf 12819193999)) (node (lf 130305886871749) (lf 6493992579054663139336) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846315699) (lf 828759092486406192) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 1144024269602144328) (lf 10268893331) (lf 10268893331)) (node (lf 4094107685) (lf 9371900847131911159852) (lf 4094107685) (lf 4094107685)) (node (lf 2023623) (lf 6494019607249497178132) (lf 2023623) (lf 2023623)) (lf 17181917420)) (node (node (lf 12953329823) (lf 7822239221555506102288) (lf 12953329823) (lf 12953329823)) (node (lf 105015911211163) (lf 7600977402648716738632) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778560549) (lf 101165807665208) (lf 6778560549) (lf 6778560549)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 878296495001272336) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 7822176178857304195102) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 46734412161093) (lf 1044951123436044330) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503584177088541573198) (lf 765703200144965670) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 9731956871) (lf 837764099630121004) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672361) (lf 9371810772940340330536) (lf 62125695672361) (lf 62125695672361)) (node (lf 7583948877) (lf 792708305234821128) (lf 7583948877) (lf 7583948877)) (node (lf 2089207) (lf 1153051258790969392) (lf 2089207) (lf 2089207))) (node (node (lf 10330573028832560971784) (lf 1144046259834699888) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407855654) (lf 7822320307239519846454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007709) (lf 1153019371074240532) (lf 1007709) (lf 1007709)) (lf 9408965512754617893054)) (node (node (lf 3020234789) (lf 7527172381168909221904) (lf 3020234789) (lf 3020234789)) (node (lf 35738356244511) (lf 9371900865823608832078) (lf 35738356244511) (lf 35738356244511)) (node (lf 16577798375) (lf 140750643003460) (lf 16577798375) (lf 16577798375)) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 927848735286345744) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416811) (lf 7822239229252087496734) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503794375) (lf 1062965522348212272) (lf 15503794375) (lf 15503794375)) (node (lf 16040911055) (lf 7010555475006696325162) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473615) (lf 927848737836482614) (lf 3288473615) (lf 3288473615)) (node (lf 11879653521) (lf 7379517379178834346028) (lf 11879653521) (lf 11879653521)) (node (lf 12396716463577138528272) (lf 140746615652360) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 17248985273) (lf 855785088431390776) (lf 17248985273) (lf 17248985273))) (node (node (lf 7969822190145161560200) (lf 6862900443329807499280) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9076653869361651826838) (lf 7822284280641524072506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 90170691387428) (lf 1827023) (lf 1827023)) (lf 3178761)) (node (node (lf 15503532199) (lf 6715326495137909162008) (lf 15503532199) (lf 15503532199)) (node (lf 12953575583) (lf 140751649538068) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404841) (lf 7010528450110397169700) (lf 132506789404841) (lf 132506789404841)) (lf 3539285))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 6862945483724127797272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551866551) (lf 122607358967856) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638241481) (lf 1153014974101405732) (lf 15638241481) (lf 15638241481))) (node (node (lf 92919001391241) (lf 1144003925214478352) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416805) (lf 7527109338470707314718) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486430125394151096454) (lf 122607492366386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211053) (lf 6789203553321033809962) (lf 7584211053) (lf 7584211053))) (node (node (lf 97316511015049) (lf 1144021519950659638) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751766697) (lf 9371765739143089799212) (lf 106114751766697) (lf 106114751766697)) (node (lf 1990867) (lf 87970460172302) (lf 1990867) (lf 1990867)) (node (lf 17248886969) (lf 1098979471933276216) (lf 17248886969) (lf 17248886969))) (node (node (lf 1302683) (lf 7822131135164449013776) (lf 1302683) (lf 1302683)) (node (lf 3825655833) (lf 7822320309438543102010) (lf 3825655833) (lf 3825655833)) (node (lf 876645) (lf 1098968479770247204) (lf 876645) (lf 876645)) (lf 3162383))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 6863008534118911098904) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702584) (lf 1004396186398179364) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16846282987) (lf 1153019372147982372) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476787339) (lf 1080971123154092056) (lf 11476787339) (lf 11476787339)) (node (lf 11879669903) (lf 9371873817837565493278) (lf 11879669903) (lf 11879669903)) (node (lf 8560262138234951729288) (lf 140753462091886) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 141303419347121) (lf 140748897353770) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295408787) (lf 1080969474624847936) (lf 14295408787) (lf 14295408787)) (node (lf 8929061901273685835922) (lf 7822320301741961707564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777875) (lf 87970862825492) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 1071984262045827132) (lf 17114816755) (lf 17114816755))) (node (node (lf 1288063580369010702) (lf 7379472327789397770256) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12416524441) (lf 9371846814931498893376) (lf 12416524441) (lf 12416524441)) (node (lf 1597603) (lf 882802294725836848) (lf 1597603) (lf 1597603)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 101716705222821) (lf 8855355973274968883224) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620231119008) (lf 1004403883113906214) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175177933) (lf 9002866882067200196644) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828891648376964) (lf 1144021518340046878) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 16040386703) (lf 7822239234749645635624) (lf 16040386703) (lf 16040386703)) (node (lf 1695823) (lf 8707601867903835865096) (lf 1695823) (lf 1695823)) (node (lf 16443662549) (lf 1044931877553012784) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159251) (lf 1144026468625399884) (lf 12282159251) (lf 12282159251)) (node (lf 7852204053) (lf 7822257256844736544822) (lf 7852204053) (lf 7852204053)) (node (lf 729173) (lf 9002776801278559600660) (lf 729173) (lf 729173)) (lf 1720444884832141422)) (node (node (lf 12953329817) (lf 7527109330774125920272) (lf 12953329817) (lf 12953329817)) (node (lf 1126004372998078634) (lf 8855365006862502707272) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443613413) (lf 140749837697080) (lf 16443613413) (lf 16443613413)) (lf 3326257))) (node (node (node (lf 40134926016521) (lf 837748700024881168) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994520700901422022666) (lf 7379472335485979164702) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 125907840344261) (lf 140752455024682) (lf 125907840344261) (lf 125907840344261)) (node (lf 140203907735783) (lf 1153018272770555942) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 918828892922937388) (lf 10671480971) (lf 10671480971)) (node (lf 62126769446953) (lf 9371846801737359360040) (lf 62126769446953) (lf 62126769446953)) (node (lf 925775) (lf 1153018270757289992) (lf 925775) (lf 925775)) (node (lf 17114783975) (lf 1153022671622438962) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715631349909) (lf 6862873421732043227152) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091751) (lf 8855355989767643299894) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826971) (lf 855765297222090772) (lf 1826971) (lf 1826971)) (lf 17249067201)) (node (node (lf 8412490009117514285188) (lf 7600977371862391160848) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 1004399483054063624) (lf 34638576148511) (lf 34638576148511)) (node (lf 15503777959) (lf 6272640672762163413028) (lf 15503777959) (lf 15503777959)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 7822176175558769311768) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292319) (lf 14966587452) (lf 12819292319) (lf 12819292319)) (node (lf 16175145129) (lf 7010555471708161441828) (lf 16175145129) (lf 16175145129))) (node (node (lf 6198790635083801870468) (lf 878288798956634136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686315) (lf 7600923336363444011038) (lf 11879686315) (lf 11879686315)) (node (lf 57729259970569) (lf 1004407182856798264) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194665) (lf 1153019372550635562) (lf 7584194665) (lf 7584194665))) (node (node (lf 792721505079378056) (lf 927843788759089210) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 132504104607913) (lf 7600896322462261133356) (lf 132504104607913) (lf 132504104607913)) (node (lf 102762974726248130400632900) (lf 747675607495917582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153056760913526968) (lf 1153049060304551992) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10671579283) (lf 6715371526736136437776) (lf 10671579283) (lf 10671579283)) (node (lf 4362543145) (lf 8855355991966666555450) (lf 4362543145) (lf 4362543145)) (node (lf 1925349) (lf 140748629737510) (lf 1925349) (lf 1925349)) (lf 3375385))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 9371765728147973521432) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691389105) (lf 1004403882979688484) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224444023324234301610) (lf 8707691955289546227748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187979) (lf 774708756708950046) (lf 1187979) (lf 1187979)) (node (lf 16040468647) (lf 6862963506918730334248) (lf 16040468647) (lf 16040468647)) (node (lf 13893214411) (lf 765699906710355976) (lf 13893214411) (lf 13893214411)) (node (lf 1085498367919587504) (lf 8781713122063677227050) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295408773) (lf 918844288233209928) (lf 14295408773) (lf 14295408773)) (node (lf 7852204083) (lf 7822338316140471222316) (lf 7852204083) (lf 7852204083)) (node (lf 1777815) (lf 6493992585651732906004) (lf 1777815) (lf 1777815)) (node (lf 16846250171) (lf 140753326932028) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191075032088930599054) (lf 8855211853688846254096) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638710399019) (lf 9371864829330008408128) (lf 34638710399019) (lf 34638710399019)) (node (lf 7852597349) (lf 140749300826160) (lf 7852597349) (lf 7852597349)) (lf 3227943))) (node (node (node (lf 9597689991) (lf 878285499884830736) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 9371900836136794882072) (lf 128105521160357) (lf 128105521160357)) (node (lf 565315) (lf 950356289807319082) (lf 565315) (lf 565315)) (node (lf 15906676909) (lf 8707908128071660404772) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593089371192508422) (lf 837761900606865448) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071953479747289230) (lf 7600896320263237877800) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1071978770998051014) (lf 747672308961034248) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443547861) (lf 140749300006960) (lf 16443547861) (lf 16443547861))) (node (node (lf 6715326495144419672198) (lf 1144027565989544014) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7852040213) (lf 7527136373262611120182) (lf 7852040213) (lf 7852040213)) (node (lf 5973286937) (lf 8707655917696434176020) (lf 5973286937) (lf 5973286937)) (lf 14093884496544902529086)) (node (node (lf 303139) (lf 9371783738148436525072) (lf 303139) (lf 303139)) (node (lf 9224227823600260169882) (lf 9372026963314640552008) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 129753110380604) (lf 16443547813) (lf 16443547813)) (lf 3424567))) (node (node (node (lf 79791760605869319544422404) (lf 878307490117713936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 8855211861385427648542) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172896167502018) (lf 116010288382000) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114734831) (lf 882796790993616934) (lf 17114734831) (lf 17114734831))) (node (node (lf 113810124955783) (lf 954870334929666092) (lf 113810124955783) (lf 113810124955783)) (node (lf 11216124835161333661736) (lf 9371864816135868874792) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 925773) (lf 8560117987306438590472) (lf 925773) (lf 925773)) (node (lf 16577896681) (lf 1071954575231516722) (lf 16577896681) (lf 16577896681))) (node (node (lf 119309428072601) (lf 7600743184681767469072) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015642841239) (lf 9371873831031705026614) (lf 105015642841239) (lf 105015642841239)) (node (lf 2056395) (lf 1153025968144105492) (lf 2056395) (lf 2056395)) (lf 17248952513)) (node (node (lf 10846928731713944436742) (lf 7822347307946563190800) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115691405495) (lf 122605076447246) (lf 106115691405495) (lf 106115691405495)) (node (lf 13282160193960349040680) (lf 747687702123823140) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 6862963498122637312024) (lf 57727649128487) (lf 57727649128487)) (node (lf 9371810785588751548574) (lf 127557510103144) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925227) (lf 1153018272636338212) (lf 1925227) (lf 1925227))) (node (node (lf 7379454317793767399558) (lf 837759151089598488) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15906218155) (lf 7600959365160463040542) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147913) (lf 127558314950716) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192107241) (lf 9002839863767970807850) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 1080971125435793466) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 7379562415175108132908) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 882783596854083598) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153055660596461752) (lf 1062953972912341052) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12550627467) (lf 7527028265980833103888) (lf 12550627467) (lf 12550627467)) (node (lf 106115288719529) (lf 9371873833230728282170) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925351) (lf 855777398426681386) (lf 1925351) (lf 1925351)) (lf 3359007))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 7379562404179991855128) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744817) (lf 1062965521542905892) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429720636300764741676) (lf 855774093315112996) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187973) (lf 837759151492251678) (lf 1187973) (lf 1187973)) (node (lf 12819194023) (lf 7822194198753371848744) (lf 12819194023) (lf 12819194023)) (node (lf 8634004080183119200394) (lf 140748226887688) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846332147) (lf 801737494722134064) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691192343) (lf 954873085252239432) (lf 3691192343) (lf 3691192343)) (node (lf 3422855189) (lf 8855364991469339918380) (lf 3422855189) (lf 3422855189)) (node (lf 1827015) (lf 7010501419716539875348) (lf 1827015) (lf 1827015)) (node (lf 17248985325) (lf 1153051259730493502) (lf 17248985325) (lf 17248985325))) (node (node (lf 8191210140077751713934) (lf 7379517363785671557136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550665770) (lf 8855392024062220468288) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693605) (lf 1062947379332612146) (lf 7315693605) (lf 7315693605)) (lf 3195179))) (node (node (node (lf 11208351879) (lf 756683906732064784) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289417) (lf 6862945487022662680606) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630403) (lf 116009885728810) (lf 1630403) (lf 1630403)) (node (lf 69826572574799) (lf 1153051257985663012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9731956875) (lf 819749701120606252) (lf 9731956875) (lf 9731956875)) (node (lf 1450033) (lf 7600923341861002149928) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 7231889363602151653384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800679) (lf 8707908134668730171440) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573011789929414664) (lf 1144030864524427348) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638441930791) (lf 9371810780636921724982) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777865) (lf 7010564470111323176980) (lf 1777865) (lf 1777865)) (lf 9445881521099733975230)) (node (node (lf 1368227) (lf 7822284257551779889168) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 9371900864724097204300) (lf 4362575917) (lf 4362575917)) (node (lf 7047274535) (lf 1062953976402378814) (lf 7047274535) (lf 7047274535)) (lf 3391803))) (node (node (node (lf 92918464454791) (lf 918841536031588368) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 7379517371482252951582) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 1004410480854859824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943823) (lf 1153049059096592422) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 1144021519279570988) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 9372026945722454507560) (lf 12953460909) (lf 12953460909)) (node (lf 598033) (lf 1062924286098374664) (lf 598033) (lf 598033)) (node (lf 16577798329) (lf 1153025970157371442) (lf 16577798329) (lf 16577798329))) (node (node (lf 7969822190145161576596) (lf 6198817656675055681552) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653869361651925158) (lf 7379562422871689527354) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761941) (lf 792723705108496420) (lf 761941) (lf 761941)) (lf 3252619)) (node (node (lf 10847144912192639614982) (lf 9371900831738748370960) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575607) (lf 950352989795991572) (lf 12953575607) (lf 12953575607)) (node (lf 13282160193960214593576) (lf 6567806592340562624548) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3244369)))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 31339370061861) (lf 7600833261072361553944) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356228145) (lf 17181597856) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040960235) (lf 8560090981101837107236) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171595) (lf 918823944382414872) (lf 1171595) (lf 1171595)) (node (lf 15906218149) (lf 7822338308443889827870) (lf 15906218149) (lf 15906218149)) (node (lf 128107668906121) (lf 17181597756) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192074417) (lf 1044928579018129450) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5704425491) (lf 918841539252813888) (lf 5704425491) (lf 5704425491)) (node (lf 837769598262853778) (lf 8855301941074556616748) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 974937) (lf 738678309751390228) (lf 974937) (lf 974937)) (node (lf 2089211) (lf 1062957271447273532) (lf 2089211) (lf 2089211))) (node (node (lf 10738679956) (lf 9371702673355143708688) (lf 10738679956) (lf 10738679956)) (node (lf 12416639145) (lf 7527172407557188288576) (lf 12416639145) (lf 12416639145)) (node (lf 1990891) (lf 140748898172970) (lf 1990891) (lf 1990891)) (lf 3522847))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 128104984289447) (lf 7822320290746845429784) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197695649) (lf 140752454975524) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906726093) (lf 1071946878650122276) (lf 15906726093) (lf 15906726093))) (node (node (lf 1417349) (lf 927848736225869854) (lf 1417349) (lf 1417349)) (node (lf 16040583339) (lf 7084369471799921393704) (lf 16040583339) (lf 16040583339)) (node (lf 13758980293) (lf 6789140484234552836104) (lf 13758980293) (lf 13758980293)) (node (lf 9224480056519836713138) (lf 8560118009296671146032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671562903) (lf 927853686511222860) (lf 10671562903) (lf 10671562903)) (node (lf 4094107669) (lf 9372026947921477763116) (lf 4094107669) (lf 4094107669)) (node (lf 1630359) (lf 6567806583544469602324) (lf 1630359) (lf 1630359)) (lf 16779215084)) (node (node (lf 88521357598865) (lf 8855256889685120040976) (lf 88521357598865) (lf 88521357598865)) (node (lf 138001528610987) (lf 7822338331533634011208) (lf 138001528610987) (lf 138001528610987)) (node (lf 15906709733) (lf 855785095008075832) (lf 15906709733) (lf 15906709733)) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 819744752043212816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 8855193846986918133790) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681079912863791333380) (lf 1062965521945559082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13503584177088541540430) (lf 6789194543922755797030) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 113809185431687) (lf 837764093187670060) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416605713) (lf 7527172394363048755240) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302231057) (lf 7010555456314998652936) (lf 5302231057) (lf 5302231057)) (node (lf 2023655) (lf 828760191998033970) (lf 2023655) (lf 2023655))) (node (node (lf 84122774184073) (lf 5829855753602429288464) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 8855337975369133785142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761883) (lf 828743699323617300) (lf 761883) (lf 761883)) (lf 2105599)) (node (node (lf 88255274378863047984037892) (lf 7600959357463881646096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956091) (lf 9372026966613175435342) (lf 69823350956091) (lf 69823350956091)) (node (lf 15638257863) (lf 140753058922600) (lf 15638257863) (lf 15638257863)) (lf 3375425))) (node (node (node (lf 110512261111943) (lf 954852740864573456) (lf 110512261111943) (lf 110512261111943)) (node (lf 33538124898341) (lf 8855256897381701435422) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490512007) (lf 1062972119417978928) (lf 13490512007) (lf 13490512007)) (node (lf 17114718415) (lf 8560081977201117233194) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473609) (lf 954863187500105782) (lf 3288473609) (lf 3288473609)) (node (lf 16174686377) (lf 7527091331768779194412) (lf 16174686377) (lf 16174686377)) (node (lf 696403) (lf 8707745983091911983112) (lf 696403) (lf 696403)) (node (lf 16443580633) (lf 882806686598266936) (lf 16443580633) (lf 16443580633))) (node (node (lf 1269787) (lf 7084261372214724771856) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 8855301948771138011194) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2089183) (lf 855774099891798052) (lf 2089183) (lf 2089183)) (lf 3211529)) (node (node (lf 100616656707719) (lf 7379409281792660979736) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114341567) (lf 140752454844436) (lf 17114341567) (lf 17114341567)) (node (lf 15638257865) (lf 7231889378995314442276) (lf 15638257865) (lf 15638257865)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p34274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x422e27b8ab2a03f180c80f4feb8bb616fc7f55089a066421e38f90858ebe1cea841c5210b05420633a867b0b5141fe27f81210a2541f63378754a0e31d9436e857f0d8a1b2c38f9070a0f71b742bf8767080241e638f8756a0ef0c6477450718eaa413e33086670b51412e2ad8176a06740cc55d86dd0afe2324465871f0ebe1cf43aa861f0cf6406a819d033155e1c6c3668ab70aee412c52983eb030a41c2811c54709fe04d409081a52046144a825c6cd156e1b048198aaf209615dc0c3904ea0eb0e1c1af504ba0e6412c52950738e360fac0c2857720e3151c834506d907e202a835c58107f2052c0d850698b06202c833c83f20a31e5c41e9026a03b156c80e40db8292036a06ac19101aa06ba819c18d0d9a2adc8358a030aee41a48288a5320662ac41f286c111921b2c0f2902d1e8a41b408e881120ce067c4098349038a1f9471a898d20df10ac3b482eb157141b68358a0320662ac41c18aad02861b8446486cb03ca1c943668ab70aee156c83486c1119640b408e8343067e0cb40bc8c331862386c01a80a10a860c6c02a80248f230e443c8506ba0662ac41c886cd156e40cc558905114a60f943608790a057152427f902aa0d30e048288a5320662ac41f286cd156e1b043c88a0307422ab43668ab70d824144529903315620f942bb86d90276419c8168f45066620541af87d38fd21f4a833d05114a640cc55883e50d9a2adc832cf4520c7109c3fdc81110261f923c8c4ff0a9204d409081590f1e1e4441f883b0f2e1fec0d2855f0a2540ce81981c714061b3455b90618d8240c282fc5570c1a1c52819c6cd156e15dc2a3905114a613fc360905d07020e945018135206541763b583f1088d416e4059059907e20f282bc72520ab191c39e5051a0a21b3455b86c12095414e36c83e30e91412e2bb904b0372280a828c1930d9a2adc3608577209f40b4826c11d033d412e090902ca093202c7a250478256067a822c15b067e055a821c6d907da1d22820c2730b5140fe202814b1e9940f62a68582a0771d2481cc83d107e1f7c21350378252048c012503588f612a2819c121205540c62a48f7189fe15dc7b8502f87ba06140d24f7182423dc2816c4ff0a8e3dc62898f711e8940ae289815920531fec41d8790a04f3dbc0d2502588161d5a1fac72b0dba15fc3b383f50ead408e3fd883b0f31408609f8176a03f1b742bf85f90b521ca43308754a03b050c0bb46cf8a061b3c31385a8a0371b1436585a8a033204c3ce5017884e40563cb9013907e1f7a808c13f1e9912d625a857483bf00cc0ef500f8aa214623d5c4650a31179e03687ab106e1df22f2c5e70bca150a806c72b20171ba43ab4fe983ae179c7f450098b7e194a803c62501460a5c13a40ab815615d2802c5570a8520ae0ed882aa0071874800c09d04d13ffe3708ffd8aae184c3894ffb83b61ae41914ff983b61af419147f190121fc27fbcfcd0f413fd626085749fe712fc2ba4ff18c3618da7f7c47f00493fb62a885429fd71a5c30a4fe980ba081a7bcc0451ef11c3e387852d0e2d3f9e3e1881d906620720cbc197032a00927f2c7b90eee3e523b9c773000d3f8e34585ee9fc320cc4134fdf9f820bca23bc455098611da7eec44f0b7214342314f3f83aa3cfa7edc4bd0ae91e560ad877b8ef61e520f4c1d50b8a07a27ecc5cb1faf07540f44fd588aa11da7e9c82510721f027e8c5cf1f9f07540f24f9d83aa3e727cbc1d51f2d20ae08a8fa68c7318e43bcc77910553f3641b87aa902f075413b88169f97075402385d103d13f260ea8817807e078a3d7c1d50b9e00fc0f447718ee21eaa3bbc7770f5d162e2c58779102d3f1e31086230ae93f1635e873e9f870bbc7e0c7ab106e1efa7dfc14d06f93ef63df82f083d707542e786b903d600341914fbb8f5a1ede41c87b69f73173c7dac1d51f693ede0ea81ea9f6b00fc0f54fb388aa011c2e884729f63115402385d108e907c60e881f09f5f07542e281e48f6b20dc3da4fad802a11fc098855909513eae2a8851a9f5320cc3f74fa78d720c927d2c2471f4707540f14fa183aa011c2e881e68f4b20cc3d24f9f8c5a02b413a4f9d8b9e1ae4192800d03d51dc63b888190bdd3e6e31a8f998f6a20dc4114f97863e0c84006859103d53e560e9804d03e53e4e41f87969f23076c0c4818d06493e3e02585d703e53e362d486690ca53e2e30f8459098216a433c84b681b7036c7c34f89842e082c6624f87830e06ba7c2c57d1ecd3e0e24c84930a853e0631386809eff0f347bec72f0e5a16a27bdcf59036e12ae0c88024894b12ac29584a49ef3115428a85cd08ed18a60ea85d103d5189e31486270ae93dde2ac81789eeb06240c580249ee715640bd4f71901a17de41d87fa8beb17dc2c285f49edf148c3a44f6d8afa11ec25784d09ed71c947b4c26d07953d9e23d84d49ecb1c9439f4f63895e13127b0c797107e1e3a7afc3a11ebb156c0bd43c78e9205f63ce8813108905ce0be852f02e50f161e3857307893d6e2ea861d0cb53d660a2818f036d3d5e1e884269eab165c2c68f53817602e43294f518c7e19342d44f4f8c82193c2d44f4d832606c27a5c44f09ea13bc22f4f4983723d0a7a3c6890d0e3c927a2c5470aee160a7a1c18703613d0609d81a48143028405285749e7f010c0f54f3d822a0c8a79dc1cf03bd) (ReplayFast.packedGroup 6 0x410a529c5030256280e2aa851a91970cc46bd47e78fd21f9a303c581081a3d320f1c1e30ed6181a464c0650242055a408c3ef08851e760c3906a8c0f078c30385571f062aca303c81114061534558908915763cd4819879d155a1b84389908b14a60f944648607155d23260f187691572422455d871b030a2ad483485030aee2ada303cf3520661e7455686e10e26413455985ff0c0e2324465818d20831c9482050c18a0e15d2820c40307920f2c18e9040931b178430a4811902207144c690c903c5425e2819096a11720440dd898d21822ae4306908aa18320440dd90ce8f3b2044558908915760f8c3ce8a53037606e44c690c1140520464088557156641360f18f838ed213d455c48119022280c2a6904d14a6078c558908915760f943ce8aad1192232c3b48ab9219a3e0c29a8147029a2ad4557818d0e4a067c01e90db8142009255ad089157640cc38d818520d215dc2bc8ab7156a145c27a846515653e0e55890891576413452983e51022280c86681e30ed22ae47c190cf89f62632866cf350722302a7c1c1e30ed22ae43ce8aad0dc23cd48198713140615348448abb219a2abc38d818520d215dc55b85030a2e13d47c18ab2a19b0634392819f0e7e00f405d85bf0ca6188c2ba85090a0604c2408d04d14a6078c558908915760f943ce8aad1e6a232446581431ebe407408e812b156e15dc7a2902d1022204c3f28769157243144c6831505d610ac1a08da4a18b01d4846c0af206d41362c0904d0296103c7a1504d830e2ac479a908915762ab41f1908d14060e2c8268dbf0e364332846c5811e6a2324465855b027e05dc0bd8f87024604a4027905181ce00920f1cf35206641440f181c9131a423482881e3037a43120f1d0511e6a078c55683f7088d078e0f190c594a642248678aba83c741440c3906b03c542e6390873aa0a32ac481990c51e6a422455d90330e360f7c85c8a530f3a061455690510dc220fc388880b0aa63d1455b50b9a17240cc79a81bb0372263450190c1211b2ab4370908d0e2143061c590c0a17340cc79a90891576371c86d8a0307162ab437087110aa62adc7a2880b107e1e5c85c8a5307ca04d48178ddb08062aba85cd08915763cd46e390db14060e2c556840f2171436e79a90330ab61c443708383155943663708710a1af01940ab50d58c761c8c39c50d38b020fcc7a650838fbe1f9441f88130f2e204484181a48f3f40f409a8815034a1fa43cf50d19b7a374c1a28d7ca19b10245574f359e6a1dac79a839b155a422455d90cd037a294c867c3ed0f39433679a839b03c740cc0f185730e75078e55688c9217e067c5579093007a0c647798efb03c6432e1a58e26a18f1e6c85ec35f0f9f20d43e750ad82b242664079067906a1e4a7a4c6df0db616a279acf4914a60e04558906721322ab41d08a03026a1c1c8448abb07ca40cc3b48ab90a9a430c215842705ae0f445578403031a1c941e483651e6a20fc3cb883d0352032416981a50caa15843a54f358a9a1e3c0ac834d0d2a3cd284cd08915760f943ced089157640cc85e9043107a211441f881310161e7484c855f1e81419e5588f4914a60e048448abb07ca40cc85f90c7155e109c38d818520ce1f7a7a4cf4915620e040dd81b9131a280c85690c98ed213ec55c50ad8a9a422455d9033218e42fc557871b07be109c3ef87e3107e20d441e87931ede056484690aca18f0f44862c73b0e4a2aba860d08915760f8c860842b05d62ae43b490330e82191c2788ab4a02f405c0d250bf8e4a1cea837c35f08120c5c1e44f4995623d24529908915760f941c09033119241bc50181350a9a42fc55690c3084e0f44557818d033e00f40f184031bb20d2c6bf50c38fbe1f9441f88130f2e20440d2855f0b0542fe8448abb07ca42f4821904d108a05fc409879d1e8142f681985610aba3d048369098a0df422455d83e507020e8455686d90276430421383d1155e0634823819f156e04742bb8f45205a202c19a883f0f960d7a7a4cab11e9216041c0852f0a8a154c7a18ab707b215dc2c1881110261f94204842707a22aba81cc3e32072414a809d01310793d262c08ab11e92280c8378f4302960ea2837c54d0702422455d903307b21024557871b07a2109c3ef87e3107e20d441e87931ede42b40ac4f49956242f42c08381027e0e847a48aad07b242fc4c6906f2183422455d90330fbe1f9441f8813107a2044829855d213142fe2c0813f01c23e1a85ec18715620e048448abb217a280c85c8409155e1c6c826840f155941362a69089157604dc829883d107e1e3c8268158a173160485c8f42a17b2ac48448abb0b020e0409f83a11e922ab41ec86d921762abc38d83d1207542ee2c0813f08123d2285ccddb02960f8c55650118b02102480850b78cda133a856c11d024242b2836d06d0f2d42d62a681851ec33d840d250b38e521c9c2d450b18a0e1c9c35f50af8ece1b742bf83ff20f142b68548ab6a15715fc395840d0eb942a6281851aa14f119428b50999e8a160c55b85450a9a140c84c50a5827640ba851c14b212142862818516a13f1c7c39d509d9026204284dc6dd20fb15fc38f907ca133280c84bc12b0a35425630f86972011424e08a831e9ec33d840ac509183763d0a04cc14908fe150a04bc09700120262847c71f0afe10543ab508d8aae)) (q (ReplayFast.packedGroup 6 0x144a287c4ff0a1d1f6e3f487da8eeb204c3ba40079066001a3c0c8330f011dce41c87728fdb20e43f647a390721e8a403c8391049200641a88008ac720ec2b147c990761f223eac83f0fa91f763ee8830900b1f7441047f38fba1fca3fcc8090ff11e36404878c8f0720243c14803906e20b23c3c8370f0d158e40385628a4b20142924801900214923bac8030a49001e3ba8006a1131c6c0c2908883eb07440fa507980360c9280ec551214d403e0c381b9200f04fc0d850038ab644327ffc55922213f861d0901c9fbb076c8494fa78a06403a7cfc0311fb93e1e0e990029f070e7c7ff40db8b02036a7afc5811f0d3d660ed8fa688df1154237447588aa11d235fc5070d7d046e284811a83cf07540f3420783ae081a28ec5030a3914662818518896f116425b447188aa11c2239c45508e513462be84d0890f115c243427583b209d2269c57d09a5133e2be84ce89ab15f426a44d78afa135a3aec57f0eb91d562bf87548eb315fc3ac432583b60c92193c1db064d0c8e0ed8322863f076c18f432183b60c8279ec1db1e793d0e0a18f5e836b16040da4f138b023d0a0d7c581035d06c62c081b0836716040d947578afe1d5a3adc57f0eb53c3e20290788f3b06f43ce4e6d8e3e433a678c1d9200d2c760ec8f9e943316047ac4717838a02dc05781e5804a40dc09e81748133026450c81e51432078c1c9871694cb052c20781b78b0206da38bca1903c62694031883d14ca33c404b85570c1a1c5438b86e115f604dc8a486cd163929963b4883d934a13ec58f47978d9a1c420f2c1e303ca2c5c03484f5163e0e4c3b48dc7021233c23c9c5810296103c848451b8b0242420f2c1e311c6155c0f2860d0ed21c5429e86e10dbe12a42508afb00f23e841c682071c6a3c3c1088e6c83cb155c0f188e30a361e4c58e839308d61b340f28f131c6a0d2c78447938a9a078c7a2880f106a1e4c1c9812122123f840ac477b826a454a28dcb1f03c61e5c58e83930aae153489d851b102a1dec8a14797963e155c2a681e31e8a202c407883f106a20f43c9879714ca16040dd875f1642442c57d814b1f063e1c7a18b0901c60f6438d8b1b22ab195c3a5510b871a04dc88581588f2f3d14405883f03c604d43af8b210f2e2bec1c991548f2f1b641f68796a2ab44240f15153824205628a8c47d0a85453e2c080db015e040401281451f0d450e47188e5023a04bc0938159026604d453285810376036c8a1514d802a04c28a4c54d0f2a3d1289cd11b21ba11ca04cd1491432078c04c8b1700d20e04885854d02aa1e4c41a880f0b0615e427b9138a29702ec4d251498aa62c7450c81e3070244241d447958f2a205285ac1352169442e08e81212215451e2ab8769228b183438640998aae0e0450c854d03c6238c47283a90dc2442458e85030d9a146c853811d025e049c58c85790b06203c41a879302b20554099813500c629944d28581037602648a1c0d5004944262a68f450242202c407883f106a20f43c9815902aa148c09a806314ca26940dd90a31f064424590514181c2064c2048581037606ca851c57f0826428a884d109161144fe10285e8a27b00d4047513b8a9a160c27d85792273269489bc0bb1631442638d90690e922bec0a5910888d7140c368846aa26b1b44364904ea267067c0978127225d44c631d86e2a25f02bc012512d8afa11ec2a1512b89d22c6a894c347069e38a2812c57f0dba409206ac58101a9449e24b85429fc304dc57d47ef9fc21fba892c57f204b1cac8125123827e181a890c1350349447e809842aa23b1f7c214511b8e461c842d451198ae61cfa88bd09902a9444e3219112a22b01a44d351138c7616a2888c13f037e02240ba4f678ce23d9a83ec76120f9438638f841521c1443e41f883d0e91426e3b4909aa0d31c6c1f486d90e91148683485210a3e0f1a886c6e107421c52885c51b1639402e2c0841320153d9e2c080f31ecd144627f8510a21316041ec80e10369441e30f86e2a20b0474881c5530a3544061c482e7085543fe38a85df0a8543f63af90fb8dba1c42731c7691cc5101e2bf875f080d43d639290f4a1f304d40ac4a038a06280a87bc4031b7d43d620590e0a1e7018c0ad50f187da3d02877c57f080d42de23d90b68feb20fc3fa50ed85ce0b944d7415d80c6019c50d415582ba14840aa50eb8dba1d7c83890b18e1a42c480f50e18afe4382874c7cb0fbd439e0ac90e5a0ce1f8a28dc5030a35429e28190a68f57140c3d550e3902a1f9c21650e18ec219bc3ac50df8a5e150438850dd8c8e1ce228bc6df0bf21c32235c46b0a2d433e2bf875f0dba1d5a731c741219e1c4228dc6cd0a35337e66f8e63041e383a867c6430c763d22866c76920a943261ee8135202b109c80a902ea1170c54767508987d60f1a806c3fb201941e62c0814b032606da835c6c1217d41363b683030889410e2578574a07f1b242d447978f2e20f40d283778ac21d221bac3750a820dda819c13520550f1e1e381a4a01b1ba47d5c57f0ec641e27c1c581207d3d3606e810e880f101c8064f35a02610a255dc08100ea009255cc76d0626113255ac18515692ade2818faa956b0d7c1dc87cd0faf20ec3eb4ab3806a031a3e5c83f0f951ffe33a86e28dcf20fc3ff85248dc71b8c37385a89563187c2e38652955f0c5c1af4aad8ac2) (q (ReplayFast.packedGroup 6 0x1ad2901c76b0e82191c9019205088a481e352870ea40b10ec27884f70d66183459152038ed61d04321864709e213a447388e910762cb28e7c1350ed61cec360904d0aee0e048bc51c9a392473c4d183ed02420e1c85a520189e213dc59151ff826a15dc27f89af167e2c1458986d90e360fb48c881850f321e6c80c85631002211425684790e9e13a432a84cf166d47b63b590bf0d8247f48f68a6ea3fb1dac85f86c50e4a063486691fb07e20f228fdc3230036003406351ed967e3eac58251cd80763f528e3c4590ae9413e84f87630e3e1cf42e386c10dba0fd473686c50eaa0f64218861f11e247348e388911126413c51151cd91de23b48388b3aa38f07248f691c691e3155c82f871511e223cc8e651f98cde1d6a8fbc76f23eb0e6c18191caa3e71dbc82f51f1860647be1f88444a3db13dc2748b290cda2c92836d06d1e89471e8e389a3030a20fa8f5c3ff0cfe1d6a8f4c541036d479e0fc8fbf06ea479618d8024a3c71d5c3ad91dd0e2a1ca439385db0b8216a28f0c39303c547362ff901a9f5704d4090838702b240ac3c7855f1f2643c2556c7d10f9e40644218aac9ee302647d591c501323dc427d91cca20f06141f5871b0a413dc604c910709f63dc28efc1f904b93dc67b88678a20f026427d86c1039219e47a2880b1f26477c3b590be9f574714883889111263eaa883d1e11ee223bc4768fab87fe427c38f87630e7a171c7d591070eb14786360909f8ec6427a83fc5f720fd477e8e391cf2322268a8eec76721f5476e39583c8a3b3184c38a51d7837a29828eac1bd14e1474e13983caa3a30bec2225191830a46428e7c1c9136147360e48962a3970fdc22251c9839226828e3c1c9037a25e28e2c5470a9a28828e1c063229147063f987a88cf307244d646738cf219cc2d451bf8b9211ca8dec4870a8544d609d9134a3771b644008842a37342742c151b78282024a8dac12b220546be395875c8cf714f42544099813219ec09591aea367050c0bd51b188f6133a8d7d1030cf546a603d814111c544c63219130896b04a42ad91a9074e469436585410a6614e436f817b2036446c03d90371eea12d28d6c6470d6946ae2ad83a7234a15040bb51a98ab60e9c73151a78082173423a51a58ab6183c1d38714a2af037c012514ba2ae144a58cc1b7162f039c07680248cf719ec58b914b09da2c628a5c67b162e13dc8a551a38192457e257915ea3433dd40cf519f8eca1b7438a519d8ce21352875c1fb00bd035609f80d501b640da590c75f0e3e2c7e36e875496130c7435f4afb8a5614fc0bc48e58c1216a2471c55b074e05e241ac5d11fa919ee33d8835233a0264041807d0112238c0b48b1e91c7183404c876920062bec47288e30ab244445848319233e031c00d809f063e43ac590813f1ebd2c8657d8b0916420fa420b8db4a33f18343b490031eea191c05986ab004a04f408d866b0cca0c8480d86bb228d467604c816b163f238c472860d0ed21c3c82f86c50d961b7c88d85a90c761cf24d2c13f02f520d64d28835163e02642ac912b8c1a12a4252853d1ef2451a58fc9a52256026241ac09911c62394895860d106a2c7a895c55902ea14fc30684a8934b02640e289a50132156430684a908f644aa89bc3e7030a3d0258fc0b3206d07960a081e48cf72c7c89b84fb134919d633d8675203544de89b8b1ea337187c329513789de44da8ccc53d09ad45a638f876122d1465e20981b0a32b191c26291938ade1cfa8c8c3eb2241463e0208472a31b19c426740ef81de3d7a8c5c09f018d46260c391878296103c0d85029a052144a8c2c14b1ebd460e01d8090a303184c3048472a2ff06343929174a26b061489a517d809e02428bdc72b0ead45e6090902aa2ef446c2ba51758e7a1cec2ba85c70c46194a8b9c53d0e2945c62079108a2df09c41e5516d8142031a8b5cf9320b22ab655690f0a2d31ba42088756900f18642d685f10c6a201c40d5167832606da8b2c6cd0e81456601a80c70026024204cd159134a026427b8b169637189c26684b6907b11ec2684099a2b2269404c88e311ca184c41e876909e213a458c8b1b0c8e12bc35584c50cd2119c88d90cca2c7145c88d873a907b456441e5161896215d27bdc14d1ef53e362c1880d0bee3e328afc67109a5456604c915f163e183c18887690d6a191c58c84ed09b62c5c8ac8b1aa2bf13d42738b171636456e045915aa2bb416c2c1515b8aae184c81a51598116155c81a51578bee20342c15153828a00928a7c4151cd9450e2e68472a27712bc26751358e360f9c1e351298b663cea888c18d033d44360a2811aa2171c7c3ac5029a052055a884c1f906f93efe0ff8fbea1db07e413050cf8c5609d2853c71f0ea9424e89a8754a123154c38790a121521824816c04508e5408e0708f0ea03f12bc268500183f20dd27d6c61309493e3e1ec8e6c9f1b04842884f8b88f612827c4c0550a853dee0a380248d9f1b1c367483f8aee408a41dc61f1f1920e60dd914e906f02947c5483580123eb2419c5811ef520c63b2901e905b15dc8164629807e18a2412c34d2251208616c90ec83bf16f40ef481383a24002404c2151f111fa610e8f8e83df07440f741f383a207ca0fbc1d103ed09a60e9826884cf074c133426b83a609aa22fc44f08bd1186227846088c7113c231451389fe) (ReplayFast.packedGroup 6 0x2a0e1f683e915054bb602592d6a5d70f9c5c052e985560dea973c7c105e14b9604e8268a5c3012c0fa4c8d8afa160404f92e0883b107420f8c8ca5c7187413452e182024b0a96fc68b25bb17542f852db81fe0bc2569c04d25ad2b2e02681ee94af2b2c52b83e515a54b662ed857d0afe187c34b8680a5af17640f952d5813a4aea969c09f01e94b4602685d703e54b3e27484fb15e54b3603692cb8f021f0a964c1f3258f17c4962c8050f654b0e02780f4a583266426d8996a57f156c38a435d867e0d0c720435b86ba148c1ad52bd80563cea95dc61d05e2482c13452b9809a175c95bc2f11f8207ca95ac5850b1218d2959c06d0fe61e126a9d2b31aa60d2470c52b386660cc469952b187fa070c92652af81e63c3a956d2ad178213845e94bbd89de139c27a8bbca55b136c2768bc6a557154c36690a08cd319a424084cea55312742e1803b08e94a9e09585550a3242a42e680b7017602bc239808903ca05d2831d0630b054a9601d85c3093a11ca951c12b0a3133be6778e2d1be208646624cef99de08341128cd099df33bc1078e6aa4bf0c4c92f52a18b9217343a0529389162f02665cccb0446085c1178cb899974a4c114821119954a4e9498cbc9cff39fc74f8e3b04f23b1a73fce7f04f60a147004e7f9c2609fc73f529f8c9a1cf294ece1d075e37da94dc10509a14a6610882171c194a5e38f873c82cb05940474e0f9cfa383c13f8ec2a52b4a5449c84ef125d4a5627a84ed128906c60e081b0a52708746f44dbf9b7e0cac6bf529184923e8a947d28f252238941a38d30a5230d141a18d5aa51f3b946a9834f1c314a362e58fcea5174a2c27884fb148d4a2e4b9928989de25b2943c3fd037a112212fc2b904bd4a1602180470a3141fe83f8582a1271cf4849873aa507154481a45fd8bfa19ac359521d9e9e1cf2828d261243a3c4c0c381b3025e052482852818c2212a293fc5fd24fb07f42f4527b943249ec0db88330ae2120c268527b8a7e05242689279896600923d5c5510f5549de31184b6a4eb1544254527382360092849c71f2262424a899cf75226512ae93081b50366052425552718dc61d6a06bc0d701ba009290ecf1324c2061c29781490366146404f8041004942ce01f921c8fff42cc3acc7570ffe1d6241cc0e3021e02dc41c526f8be220143d4524b8386492a936c56f098949ae0c981b2a0db14bc29f84a69e8341b47a040df8906037c2685237811648da91dd26b24760cdc1998d7ca4d7348c6d983491af149a63b69054a29715dc8a5512f816e44ba933d1c108bd44360c7910ca4cb3a2475bc2791d6d498e0a290d2a47b06f491e5261828a3c4a92fc1c9089149760e49110a4b7194439e52598be2495e03692558f06207a929c6490e79490e9219136a4a315bc3ac51538292454a927c06502a9493607081b2a4970ff407081b4a49303cc0d9524780c2128a922c59f0ca5490e80c87d0a4830ffc3ad523f8312067a91ec187033d48ee69383311a3d48e613a82c10e521d7291bc611094948d613c8287050a3a82919c27f05023b22918c113029d4536004914ca45f010c916c5cf1f6d48ae005801b026140ce2bb9032a3db47b40ac4f61826a3d82914c0451fa9489e2ae8582a44b15ec28945df8bbe17742a15221a4421342911c5770a25488616484cea43f0f54779504d8b824132865c1d304f2077a77dc27f050a3a1272cce591df6432c7794efb866a0ce47214e599cb23bec7994c8998763222643c6470c92031a61dcc3b066a321a90ec5cb053e3eda90dc3311b11486609b81589913374c6448db8a42f04540985215807a04c2909c7250791484635c8f3ca41f02741334c898662361a643c34b1af130ee6d983391af930b66168c9d18660ce46434c2d987632241a58c2c98770cd41988c3a9df70cc477d520d84da0f32775cd550a1a3baa85ed0690db20fa485e8842a4171edc3e051db811a0e740a18f729f4f06348ed446d88da04bc7d352078ef218d2902c6471ec547ce1cd86e123e5480e0318154a3ff191c262511583c6018c88a51fd81e63db28f6d067101e3d128e8c5570c1a12828e2c39723a143661cd90d8a1db0bec876504f87de1112826c5bf0e8140ae07984d69f57078c7c18b0a9ee304841c3902a8cf33dc433c809891e3481c3a046799f560e6c33c9029144519e67d586e107361dac80681bd238a23c433c8a6d167a2cec09a905f16522c9c5888065232206141f5871b0f321e6c3eb9067208b055c822815b065a0ee2478c1c9037a47dc478502987ee4132594c39b0ed647c2478c5770dc20e6c3b5900d135e29bc59f813511e22c4c0c283eb09ee2ca42ab87110d8220fa478c6e107361dac0c6872507de42fc39e83cb0d82189409088f1205201945944faba38a413c7d551d783da09828eac121218f0e1c0ac4fab837a3eac51089fb142a47245124fab839206f47d58a6d167a2cec58183ed0db204d48fe8b1123220e1c18c90c6a39f44dc58a51c99e8a41fe8b5880a9f5707240de91ed1f56475c8ea8a63026e1b641f48121070e0c640ac835f0f961e3a7d5c1bd039247b43b591ff2392473c1ec84311f561d0438786470c1a48027d5c6c120fe44840c28af91f562c5283fc57720fe1e628e7c1c9037a47b48ff91c90ed6473c39092030e6a4814826520980a644f2902c43b0e02)))) (q (q (ReplayFast.packedGroup 6 0x4ede3b693b6a777028c063515781b2455a9dcc5cf1fad497e3b6925ea76f0fc492f53b59d4e3a141428e06a767120c26b53b1886237529d7c26d05a14eb69488e42a75715f423d8feca6870c4c0e4876d268547e60e48ab887ff0ffc8fc53a989e2136c4f753a787fe111a898d1310e794e963b690be9fff03547ff53a389b62eca089c1871e2606cc04f8112a74311dc25252298b9248a2996c47b26594e7e11e939d80a6024a9cdc2f708894e661498fb4a72f4d8c38b539389da278a876c3f727250e5e1cb90eca72b11fc9b653938392110a9c8c79f0e914e3e2bc903ca71b3cf47fd85910b3e194c39f538b872e0c344085389a13240f2978c52d0a5e4c425a5c3e107ba2d2a545d2f115022a2a9c3c82105be078a9c2c2e705c2078a874c42b21d20d7a864c3d121914e0e1eb82df085948360c6872524194e061f290170ac240ea90ac127025e00927b4c18d08063daa77ac66f08220b4a745d215033d3a0670a92331d01344e205872b1a1b06347b443b19a32343413f8d12875b0eb47548ef507623c5a1d6d3811d420eb4745538187660ebc776537f84ea163c7db537d88ae14142a1537b855e0aac3ae5097a54615548a1909683cb14bc0f240dd81ba080c9b75379854a0a8c1be4ed5827a046a708cec51c220a2c76a53778282017a875c47f21d54dd69468fcf0b9e1ce29b9c1db03ae0dea9b8cec51d9a14346a6536f88fe017a540c3dd15014db625484a30b863f529b5c04f006a024a039c8410fae0ee2038c071000201ca9b4c67123614d9e0a18087073a05ea884c4110dd2050c1ce9108916b22cc45a8024a6cb0f741f089b2a6c7050403e8174a6c34a8c84b86d1231d4d7e204926aa55b19c47c24149a55a273c1f189b2822705240898024a57316740eb81d90b461a0416652ad87b60f7c4e04a8187b60f7c54052a7838a4a9a91cc2172571029e053923881ab06ec06a430f87460c3a148c62505212a0e1f18a82977b2ef49564165806e05921aec34706b948ce13c9232a69715fc9af44758b9a11d2990c23d264106c609f81b0a52300e494851978296465a85bc57f216d077e0e781de838304fc0e0446b8aa211aa06dc1bb01b51f661dc87d90fae4064420934aa4f31354269848324f1434e0c381b9033d07060e090d29fdb140c7f64b1b8aea02a458d50218a7e14bc940449583724082243c055092a121a9afc50508ae156c36e8542a49b06ec0c3924ca6bb061c95844438602110a9aac1c906024d529adc76b0e794d660e4876b0602113272ace5526b20d041a58e2ea6b33c0c79683451c794d5e1978f2ca6ab0fc42214e559e22395419e8f2c91e7115422c84c491d723ac47b865711e54d4e1d286dd0ece4afa8eec3a50ab647729a8c57d267d4d3e9478d63065634e2999c24903cd3d4e2d085931ea5334639d8573033d332e2b9873c9013332c99988091be20884668534d88aa115c2ac84a68de3141422b87030de2150a9a5c18526930fac81341a58a460692187c30f0c1e09829a3c5730392067a9a2c30f08990ef61de8574a6870fdc22453418e4a1cf275bceb71c353bae3748eeaa67f1164282933d831a1c942ba533ba3a247fc49fc93f09b613b4499493f927e138449751ff88aa11648ff52a38aaa4a8a99cc71f0afe4cde22c8505030e15d299ac45508ae02242ac84a2a667332c6718e13041e39928e8c45508ae4742998c24b1f5d4cbe2a985189ddf156c28284570dc23bae0a185429dc70e948254bfb86820cbc77542918522194a5fccc7f07992fd65fa8bfb067a2fe2718cd230672347a711ce231dc638c41988f049dc70cac1948e3e9c47388c771833d1ddd0c1e7db83071fad251e4a3893d08ba2562996c0d9265712cc26853198eca2c7a988c1f908060df223ac51508e90ede36690be876b0edc2b083b491cb1804472505ba0b641a23cfc55d0ac21e7a628c1c70cf130ae1f683eb15f1309e6158c5118b20a146134c5184f64c62615cc71185609fc6284c7f87e233c2004c0090026031a61cd31118720a141458c7e987330ac1448c3888ef01042e48476993b30fc65082851909306e33586650b51303e0fc837a980f301c6078289183532565fd8c9d0a1a3252994cc6704fe3282993c9cf07ce2702605cc0b181d300e6078c1b0516300a992c1db03b20f32991c62f0b514ade6038c0f050a300a3f4c04d256d07460e887e8a643042c904531f80a6023a98ed0c308554c6e0ec82750b42009298cc27918654c4664d8c71050e30ca871c579220d324e08182ce982714e429493109817302c6094c7384861aba20ec41d18e5323e8718f4498e7324c6398421191d4c5e15e83cca62b3fdc0f75313830a4482987c5c5261d4c4639b8712a61f094401c81e6a5ff091497f530d8cb6200c40c530b8f061e9a984c5970ca54c1e3528314a60b178c10353038bc2081a980c053009e0b3a975c98b188f0f744e74a93a5d62a4a622c3eb1681308e6118c6d185608346224c23a602308c10f8c46a603084c1058c2ea5ff17840298206a5fb186c13452fb9f323e1a97cc6190c694bde2648f5a989700dc0494c35a5ee30d46118223189530d610b820b18694bde6158c7b0422311289ac6d92269107620e8c71083631b2605c41b18154bd60fe825ca5e7152c5d152f187ca0f8c1ef8a72a5df303c60384211815) (ReplayFast.packedGroup 6 0xc5420e933ea9df46d439290cd031a54045b7cb6f1e8a13a427d8bda96df202c40a87e709d22dbca77916b29ee2f7aa77cb6d16d60bac2a394ee96df0f841f28b6eaa0315f48219317293553fe3928bfd038e06345d8857d2086526c99f8533262e53f61d091e4a62f532c98b83c8976346d45d886e1074213a449191e5831a1c94992840323c92ec6a7e8f45176153f640584e9176a45ac5a854fb977645ac5aa54f99e8a52c23a6c67f0e9953de17594f5870610aaa77c42929de10aaa79c4fb176d53c62a394ef867e0d048a54561834e06a42b08f6ea9db5254a75c38f085953a62a585471789539e1c19380a9cb17e436f871508761ad28d7c40b1cd91d3620591ae834b3e4c82c874b0e9a15840d254e387ca1f7c3f290c320b24274a70d2271edd537e1c19038a9bb0e7c38954db8dbe1c52a6cc023002204c25fec19d17f9535e00885a8a9ab266c0328ae2a9a71dac1db54d18bfe1c5284cd09902ad42b691793ef0e7d2ffe09090ac97fb02ec0c681a1039a03140608bfd17fe1c943b5873d29a20d246508c9f1fe9534661f8c3d1fe92ffe7d1922d1f6e0e8c304876b0e1d2ff6392876b17fe2ff47fa873ca99f533c21d843f1c2d533e71a84411c1553363928ff4a99714242838322a9931b0441654c18f1e419c7c9880f2981531e39290cca98b3db415a9488a9030f2c2ba82a7055214c426b53b3895e4ecaa3bd48128ee2e92a40c4f529010e36031838ca987427480c94c1a07a157c89043c78a9a04d41f686d920fe1e7c2af83c6a97f154c85454bd8c1a12928f2c0b301823dec1be837904064792a57c547295d50ee63a8574871b0e340ad46638e5e198ca1d46038c061c3aa5dc135035150ee2be84af287644eaa5ac08d296952e61eb8f69165d523e201948f208152ce30294b297032e0489b8b56a96f00fca1454b58ab241b40bc54b38bf616a2a58c4e713dd471e28291c6a95f1b0491154ad93a252ae2748ba0a9532ec44eb54a1a942529e4e884fb17492ec62748bb09d9b3cb4752827d1d99529627b84e113a9528e0a1839d181d528627b84f513b1527e1ce93109dab0c6c76a549d8ca21cfa287c5770a1d526e257943b09ad504631f87372821526627d937789d22db20fdc1fb26ed525e1e99442a92b0b7c17281e2a34712bc26950438afa410a7b1d1a3034519a62be84af0cd23d8c322863d2181524e0c2913703460324065915f16dd524626084cea91f0814169548d8be2117ca45c7ed1035522625791b0814f029c16651c587ee4712a43c647095e3d8c33490552542446aa42c57d0cd243062d48f7d218142de25790b6a0670484819519d88f64672a41c31b023551de27a94769e9b0bf47a6548189ce2e82a3fc5350282436a0d5c4810a8505f60be81aaa74713bc9d1516f832e45bc012547d8e3e1d8482a517f817245faa3dc4af01bd51e617e81f904b551de2708bb2a8eb17247ea5473831a4c92a38c2811b2951be6c4820b1b1d11d60228474a8db0f4c1708428a71b04549c6546b9b5e10846ea54699ec243e42af9388a8cf1f743d951438a32450c85453af88064ebaa32d1b90fc9518e0218fa2a8c33d4439f545f81923e123fdc7fb1e8951761eb8b2aa8b70f446ea4b4b87ca2d2aa2cc3d11b91515e3648b08a8ab08549765453a42a2ada0ffc1ff26dd037603c814d01b951460ed81d90789513e9508fd4a89b010c9dc540d8d92503286ec7610e3e43728cec0e52339512e1148d88a893013c0125447a70a288a77ac1f91de951160c287d8a70f164c012482190424e1c9c2899ca8870b7c21450e5a1ca10b2a20c0a1096d5036840940ca87f07e4374841106f950f623292a2a87714c42ba53e18f5602cc9f04fa788163e9a9f0c46d27c24852a1ccdaf196e08846c4543785ce10b2a1ac835094d50ce172842aa8630f845a44c4587da3112a17c11d222150b620181f905fe0b4aa15c6eb22a150a614993baa84f09dc8b6446f8b9211baa12c143073a05e2a11d2a308aa4a9aa10c2d90849507e23d936ca83b100c686541b828602341ce8f76a6c315549b045639dee35bc19b8e48895b12b42b154139f66504c23954198c5a12da7f7c4571fdd505e17083d70859505620183caa827172415054118dc64492a07c5c90b7e1282a06c6e908221d72a05c2791c85502634c82cea80f02bc05b8f7aa80b1b4485454038ec243ba898c71f0ec244c483e53e19ef64f82a00cf07069238ca6a9cd531c523b7c19b8d5ea7ff179410344b388b212cc81b53fd852648ba9fdc24927994fe60a1837ca7ef0a649484261811a098241ac04710694fd60218fd6a7e7171c14853d38e4a06341f793d31d152ab655683ed06bd4fc6760834b1c1532d60a98cb4a7df010c9de53ed822a0c929f5c51d156e4f0c8c753e98b2a168c32953e78e4609d29f2c19b0ae94f8e39283cd079231fc219873ca7c311fc7f652458b2249129efc2851cad4f763128274a7b701dc0ff825aa7b30cc471953c5a78a1cea9ebc3331dcd4f56296852f06f53cfe2e88f3ea7a704541e453d1831a1cac1e55327a64e0fac1f689b2a79f013c04753cd8b9e0a647e7414786ea0df40a38324a797080c1be53c9851e4eea1b8c5cd00823f521b7c37106de150a9e3c5290ae94f167ac923aa787171c2e4851ca7830c0c22653bf88fe12a29dec5cb1f6d)) (q (ReplayFast.packedGroup 6 0x99c7dd81f0a867007c00e801303922e6a9c3c1d5270e3f5a9ecc6b906414ece38f876120154e2e0ce8112a333403c0c381bd247a49848cc536b8b5a175c248868f0be14da62d881d126c7117c9a4c7ed0f594d160b5808ea2cb16f43f691649e0f35f413c8d949dcb3c1c7128ef1067a3b92783d3451c820cac783534586524f6299bc1c7074a4f025fcc18d17f10c1e0ea94d7060d4c962c09336a6330f5418c81dd1c35322ea658c8aa6231b841cf93108c071b7c36d85a92036180a336c66d0e3e4c6298bc6250c420f2a931c55b0e21491e01c81e8a447382c71682171bd934ce699833b1c6506ce0c381b2a3eb525416c899a86c31b641b051eb85f2306c356519f830e0fcc931911123333a2c0978112a2cb048423050dd891e117a6b1c29527792f761d19344977303dca504bb59abe358c1a58d3296fb0e9495f49f38dba1d948d241a7830a0f740d3456187ca1582065c67713e6032c0e3841d09ee3d145be8bb5226a46d45a98ba302861b841d08a32976b2e9ca1e8bb896fb2ddca1e8b7c93e719dc4f98b978e3e1d7c33f8b1e972703c49d94b81a3fe521a5a2c1430dc247d24f9c80b1f2627cc8cc81c70cee10743348b8102861b841d08a3309ee2e9a4f9c41d2332071c33b89f309f62dfa519cf6d29120b1c164837c93e712bc9b484f716ed25263b386dd23d519de8cc84e909f628cc7a2894914663d1420e919909d213dc27d8677236a252c5ee8bdb178a44d43b4860d200627ca33bc4e90cee50f47a28b92959f18348014a3381ee466427484f709f62ed451983dd10163e4c0c281a701fa20543f39164946720543f3841d1466426c20e84e9233219dca1e8b930aee151c51980f709ee13ec5da81c723be2e5c83f8b450dc22b3a5dac1c7083a2dec5d08bb3287a1834a5490490ab63e4c89b8b510742467c5da4949a36a252c4a490dd17b547d61d09372a3cf104473650dda0e243725dac66917692b3e3b491a5159e0e3ca194561a0b23e4c2b051dfa3be0fac1ee8bb4a3bf2dec1f28b96a397183432386aaa3571da482f51998196068407b90af039945961e88428a267068407b8151039a42bc06550eb83924e2a864c07f21d52d2e1c890c895172d2c5454ed58a8e488a0cac1951da9143e2a3850e96131b94584512b82024daa879c55926c53efe20191e6896b12d48d54b9b816e44ca464c55722551e5e39382af028d0ffe36e876707fd1d6e8cc875a8c5f17fc38641a388ca11b43d58551016604740938fef248e055a0b2c557219a191c2b585650ade15cc3a094e50d9645da065c1a101ee073420e816511921e5c2ab8b9b019622ac4548b6b149e3d144058f93226e28bc1fb839b0dc21dac86c8715088a1b2c36285ff028e16a47a8911b055e0a8c258862e8197059446487971736061409a8b6b09f62f847a2880b1f26068c06480cb1eda2f7a5cdd1070e360fac2bb84e917362dac27d8a4c9737530c27d88450e961954a448b6b17b51e5e4648165034203dc0e6879709f613dc5e74797a26a441c2bb84f70f2e28fc51589358aa624d23cbc4f7220e15dc89a813509f642245af8bcb0da60e6c2a9876b0f2d23260b2841d11922e6c27d8b9c9ec70e8c17d876b08892e6e20e8b9b09f628d25cdcb6b034203dc0e6841d078e13ec5198917122a2d245cc8f6d29120e6c3708f450caa202c0d283d901d60b1c1be80c11ef52dae23292aa946713ec2748b949193059420e88c892af018c566439787ee0bec8ef83971f7e00e404849358ed61b3486c48c989f613dc5c44165834203dc0e6876f1192202c519893523a205948f98f4509d227cc89a8957290e2f724f9c8ff290e2daa49ac8c9101613dc7a281a101ee07343b789f3126a24dc274948717892dbe1c990f2946723244058f45034203dc0e6841d16de05948f98b9b14660f1c5a34b6f93e6472a464c1a101ee07347c9916516de19a489b88c923e628bc09a9492919323247a284f7179923260c2880f20ce47d409a8f63119147d689b876f23ea28ba464c185026a15340d180cb179223245ee4b6f96de18340d080f7039a1dbc18191ac96df068407b81cd083a2dba8e5cf4509ee2e1a5b7c4f716dd45ce2959172a2cb068407b89f3039905962a9876f0c1a11943d584a5094214f402a8715074605925b7cb8b22d62dba5fec39b23952dbe3b791f5168527ce3b7864722c919de27484f7170919a60c290591f261c6c9a4441da35e2ff45d8818d083a15f499f94fd0e4a410c283857d264a4c5c33b949a883b2ff40e281c70cd22ec439290cd16de10744f9541187ca195c0d249f397fa071433491b50e4a4334a0884e713e627bc8e489baa82327e44df91c913e92ec60c68725264a14cc29c86df0db615d499f8f51096253ea5b7d1b513b621bc4eb85470aee41fc4da86e129f919a6334857f267e063439293250ebe42fc94f94110e7919a63928bfd038e07143348b6f219a53da5b7c66929de0634392932517fa43348da8b6f0afa410c99f85070cef19f433b901b28c1198e2578725264a198a334cbfd038e53cc5d886e1074215f499f91e48cc7191c33186690e7e1734a4254f38e4a2ff40e390cd236a53caa7dd01b0e7d53cea7d880b1e8a53caa7dc4fb29f553fe1c78ebca9df1c945fe81c7038a53fc86694ef29ef1b8420ec3a10286100c7b4931123ca) (q (ReplayFast.packedGroup 6 0x10744f4875f217e27be83889ee906f261c1f091e513ee20dc8db51e586a601f241bc18d10fe15fc395875f217e4d0458f8c1f0d8a1b2c41b8574a36f261c1f0813b0706272c80ac3d12029422e20a900e9ecf0f944c392af2961211e0b2807d13d2211c4f7c4ef13e9211e370876907a2109c1c8838f12e246944cd408380fa211c04189f489671f7ca71908320b20dde28f837681073da420189ad07ae1da478d407d82ca27a42bc89bd0db2211c4fa807d12e2153409b838b078e160c4c3880b030e1f2c82c835f20d21d2418b89cb0e323c1203ec9bd02ca27a42bc807d0372261c9d484ed226a41fc4f089cb0a8a1da430687250e7a40d47c5808328e901f60b289e90af2220443f93a909da27842ac847b13de444401e812326da01f401284b3013e20f24f7c9cb220e3d9c4c344b58ed212d2423c16509de27a20fec725031a49a20b2c1fd13ae211c4b889ef137a0e2c09b951b13ee1b641f180c5135a05944fa82e108561f7c3e5905922d60d7c8299069130e0c5c38c89cb030e3c1620483c893df211c4b880c5135a05944fa81fd13ae0b84a8d89f70a9a27bc4c383e5026a430c1c8842a93df07f4a8d89f702ca27d406289ad030e3c144e58725080a3c3c1e582c109ea2784273948913dd3c164eb871b07be51b43ef90592a3e1d2a567c40f236d211e06289ad02ca27d40fe89d705c2546c4fb884707ae2b3c94f908b137a0f8c1c18f091dfa1be439b82b31e023c0c3428f04a117059406281fd108e546c4fb89f513ae26b417083d7159e422c362888102861b848f281f91396051c1bd871b07be103c18b9445130d4a7e062816503fa211c4fa89d7135a0b841eb8ecf0df21cdc763868f1d91422e4d689d707ae27d4170929e959f1bf41d3908a908f03144d6816513ea07f44eb82e12a3627dc423838107420e9c4de899b062a0f5c0ee83e3084a38343ef928d20b23d9483489ca908f156ca8d89f702ca27d40fe89d7018a26b45678f650e7e272c38c87230e420f7c1e993750e261b4c3a488470fce51b29bac9ad13ea275c170888110fe239494fc99b062a53fa567c55b018a26b40b289f503fa275ca8d89f7110221fc32685dd0e662b3c7a885070db61afc18b929f0372261c1f2841d13961c6c1e99444a53f05944fa888110fe030494f85670312066ca3f904aa53f410ca584acf8ab61b7c38985ff09ea27822eec73b0e1e1c442ee911a83fb220443f81fd159e1dac1d292630e821b6c36f8f509dc70ff48074acf83fa071c440887f01822b3c2b385730312066ca3f8ee2959f030456789cb03fa071c06289ad033e48b441583d5219b1dac7798e4306560e947844acf8ed607f40e3911102460304059816513ea220443f9341098613d4a8089e083fb25c4567951b13ee43344e583e907d607f2866c3d92a3627dc440887f0e4a063486683c9130e0fb44de831b083a3a2a934cff5268143360de923d07e603040894acf82ca27d4a8d89f7159e278486689cb0e36139c4f794891eda19543a58845298603cc4c350cd8aae05944fa876b018a26b4440887f0e4a42fc9a08bb1253e1b1431f85a90bfe1c541c083a313364dd416e81dd299e3622567c165061f13d44fa41fd930e1e744de4165aa3627dc440887f0c8e43343b4934113961c6c56789d724d206f40e387410e46261c4b883eb030a04d4890854d0f321e6c0b2901b0fae419c822806129aa07f41874acfa19a21fc3b48b8113de191c9a089cb2a3627dca9281b9130e44d427089bd159e2782a92d51b13ee191c3b49341018a26b44e583d30e3625c4a9289bd20730e2c81c5525aa3627dc3238769268203144d689cb07a60f7c43f8b8113de1b84a9288470fce109c270838123562782a92d51b13ee191c3b4934113960f7c38d887f170227bc3a58655239613844f05013a02641a2866c647219a1da43a050cd8c8e03144d680b32a4a067c91790cd0e4a1cc49f389cb07aa54a67978e432a4f0a0475355258ae64332a91c3d907be272ca90c18d1ed5547e32b840f236e27baa8ec52321cd546e590871f110221fc3af95198cea1cea8f4d1e90eb9030e2df870e816b02d40618024a7870fc413a4fe59fca204a28ed3c30a3a42a42618551231d4c8e28285070ad215ac9914d2b9a56349c6e983471b7934aea8c8d25068234aaa8cc33f069a3712a6ad4d500d2018c4f052e58c364b92a8bc4bb091a117aa8ac2770ca513f634384c909f9544e29783691de1544624f91269de33fa4103805b0a8539062ec820b0fd1004e009800b0125356e7208ef12a220d2c1988d5a9c83544c7128e410676386a712c333069a3892a89cd311a6a0cd469c55119de2355419c8d6a9de30d3c1a483371de1543e009800b011d543634392f8aa170dac97f5509a79e013c80780f4a61700b4985806caa0f02747c380cf0f1a1eeaa82c7b30f7a540e0f9800504d148661c59218aa0315647f7802500fa128a924c3fd249153f60c781aea9f7013c62554f783763d7a8dbc14b01e605de0c381b682e705dc8db8172a9e7103c8074aad8db22ab27f8c2811fe153bea778343066e3b9aa77cd6506563572a72d4e529de34ec1998e26a9df0d241988d5ca9cb390c6b683371de5535e67e848f1e4552a600f8011018d524e00e800f018d521e2e6918ea6174c2c0ef54859f963f5c2e284a684cf) (ReplayFast.packedGroup 6 0x1c945a483d107be4dda25ec75514fe061c2c085750e7e12f42e4862316ce194c05c9400a6ef40eca8e8426a303440c95580450d9a154c28187110e1a0ea42e186012302446c7ed87388eab3bd45aa949b0eaa2dc48da8a2d26ee2dd438f875707b20e441db91031692047485a4755a9361d5485f93410d821b14a718b75296220b4516811d21664444a7281c5083a47ec9c589bea9c7526c8928754a99f0e44786c1211ec11d56a4d8ef516aa2d241e881851e1a15dc4808903220e420c5a5842716ea28b41c0871f0eaa19d4931549ba6ee1d7c5ba53779dea2d541f294b1145a46d45b88f450aee202c8838561034a2d240648655031a1c94a4d94cf16ce02ec85e9377137d533e77a8b55296228b48da8b71024604a47a2880b0ac203241f294cea9ab0e3c21554cf9e8a202c0d286551202240c26d927916d9526e8da8b710aee441c5a49111038a1074a4d89bea9633bd45aa83e528ff1534a608ef516aa0e4487c811d0242440c5b84113a22200f42048112a6bf4e0c5825347874e4f4a8a5c0e126bd3c9e1ec924c9deb3c9c5b8943114fe51fc4df81c9072e2d240c2876b229628b477a86c1107e40cc1ec8381088d3bd60e480b90e761d042b2856f0ae64d1c9f78ef519113c9ea3f89bf03920e5c3b592ab0d9a02dc88192a101723f74793547fa8fe13c45b384f716be5264a4482c91ed951fea3f8e6d16e951fea188a7f229628b4a3f9133293713c45b3547fa86229fca3f8b670af2441c1cb8b48a8ff50c453f876b1842376c60f83eb03fa2d22a18c3fd037a2404481923d007a044a9fac5572259452e8a58b6727ea500627889bea297452ca1e8b5f27ea13dc4df514b838e2dc47718a7f1e8a202c8a59111169219a48578b74a297151c2bb81c7023a452c360909f072e2dd48838b48a7eb071c4808903074a4f4e2ad80af016e4f4c03a8abb206e04f482553d383ca05ea9e1c53d09454e2e27880c516cd4dd62ab84a886eb076c0eb8374a1bb16c486e530383261cac20683caa4d3176430e9502a4673f343da8f950b12204a8fac5370a5614fc29885df04ae125c30a51e383723d7a3b8c77103e546de6c88da504fe35da8cbc6490ed24d0288bc40d1cd943c623284c4a17b15f4a4d5029882a03cc3ae856f0ae6135c29f81b69deb532c79e86bd0ae903be0a080ee814f07e477a866f014d406688b858281572c7431280ab04e90f3e0ed81d9079d402e2838324a00b061c8cb4f67827e53da625c05318952086544831914fd0b7616f888485b7208404c82db15b60b8c4c942db85b60b744ec4f279f6e3222786c3dd28613bae2bf8eea9dbf05047c44e19a88215d26b7c1d703b20b3a5fcc13d28fd2ed630a86e1200928ce7a38f270d1e3caa4fbc9f7246a48cc73d49f79c1a38f413e8dfa8bbb154c2ee4397872e44424f7cf091c86083473a4825976a2094a0049e9869638624f0c3351dc9275e4eb832f068a386a4ebce2906723b7a4e5c1151e7a0fbc19249bd84864c0a4d6c0290b5e123c2868461291617ca4c3c169130d266e01592e11fee3cea4c3c03704a6041c9e7497187361b841bc4881833e21fe01e938a8523050c1bc4165a7a64442041cf0d1e360cf419f8e4927ea35ba03ec07d13ae020c0b28971038e444403e89d702ca25c40e38083074a0a443ecc3ef07ff1dac223429180fa275c1cb808282cb01f44eb808302ca0a441cbc18d0ed61c949a090bf0d8a3cf45fc83c8861f4f0c1e6429182ca26f4041911100fa275c04183f513ee06f41e3898682cb01f44eb839b01060fbc0c6876b0e4a413c0b29341217e0f2c36590290521020e03e89d70ed6020a0a3c71b030a0fac3ec408380fa275c0a3808302861b841cd926307ee0de441581c71fc1051e1cb80830dc201f44eb839b13960fdc18781f906fa051c1ba852f0d721dac86c430f80fa275c1fb89710dc20e6c440887f13360e4c18785570f3a261c1ff89f707d61dac78643ff8ece478a187c30f13c10e5e03e89d701060e6c4e5876f23e60ffc1fb830313ee112c4d68971072e266ca6a8097037a0e4c4c383eb19d926b637081430ab6498c8d2837d06f23d644158203001a024c0bc4397a3e61b841cd860f072d01ce38d83e900e5020e04189ad130e01f477189d6935b020c4de89cb07ce06144e5807d13ae46dc4fb871b00e601f44eb83a5038e272c1ea89ad0fa31dac17b844c8107272c041898700fa275c440887f0fa227dc0b2909f13de27a23e8c9bd07ce06144b88137070e0c6436c835f0fa240648784083937a25c409b838713960c6404190bd13ed020e03e907b13ad01ce18c807320d101f6041951b13ee26f41f1807c93eb1c7c423c75f2a322c7a41bc19324d1020e41b89f5010645a44fb4083946620543f380832a460f7c1f289ad1396261c0a583d7262226b44cd91f529d520de519880b1f26211c4fb871f0ebe39b4203883720160f644e589712626261a423ca33102a1f9c04183df1ece272a041c083108e272a519d3750b0615342a5897113c21b841d08143235627d4a7c84ef146627a29bac57926e95116a328428a373147c8dc543787be109a9d4c4031e354dd60b289e8a53f45842d4526988123daa41bd1b7106e275a8f2c38f286d46de8ee8767110221fc36e8675214d3ff61d38ffc906f220443f908b130e479c4de8837236e))))) (q (q (q (ReplayFast.packedGroup 6 0x6141f58f6117f620fa43ec87d117e032c9a0829d29512ae64a6879d11f90fe63b5894d11fa0e6c2d2802315720c94aa088bf07f2052c4b855419e4e252c2bb894d11fa1dac1cd8ab912224034883895098431dac4a688fd1e4e536477781c71841491e1289246929b3c9caa088a112674cec4a684f509f624cc99a887caa83252ca4cc54723db048409b838723d9366e6cd9498a9ef1b842c0814b26f953861d293588cbf15ac2b285428cbb19742c4865ea95f0f745ce52b1857a1112925c28d2665431e09b90c6a2c71dac6ea514b823a52ba773ce27067a3b9a778cef11e4f11549554ef18aa6458a0e1ccc1042a37ba0c8c1c30b0203848a592b124960c04793856d032214bc2a08ef10b2e178c13a82d09e4f070c070914b25620c0416582d30322433a0d9c1b31e4e02ec2778b329e4f3c9c0d9914b01762dc48ba94e109de2c32a70c4ef143a53dc57f48398a9a109c3ef87e30fca4164833909d29c205620d9c0bb036620e45998b0f89b62ce241cc83903662c3ca9f954109b62dc450e554196e2287aa9fd06910861f3c1f49074961f452c58684db161d06ce41c914b01b64474071814503660f64aa0953f11c223748975541a23a051406d88f511ee44ba28bc7690a2d54fe88e8145027e036ca7b8893112244baa7bd06910861f3c83ac6d920e920e68ba88d911ae12f457f84db16020c1441c516f9cda29c2234c4a9094a11a47f74ebf841a3afa711d47322dd23ae4758e22a6cf10549265075826e0c6483a51b3873246ca824cf6f20914afe0e29366a23b038ca7b50ed8cd244727fbcff725d936fe1cd90ec9b6b36fc6da5171827e478a0d7c13f01c206ba79acf350e953fde7fb92bca1af052c37091708ef70e443bd454f8a9e435a942d2852459480690089a909da269a8e6c60d0ab64afc29e870f094212a436686cb239919968d2860f05fe180c31d86650d5954f636f85f90e2954ee0e4844c8f9b54ec3e648cb9b62232c6de4379864a0de255cc3ef088d072e0e58ab8a1bb0e1c6d84e6b805a43720a7c0190046053c9be4e5f9cd6088c72f553b8bee3b52a9cc5090a0615b47454037806e04c2a9bc47d2a6e44440b58371094d54de0b48f79094d44e609f81b91ebe44ac0ba45178aa64aac36691030a2e1c342e19147025e44e2a9ac54d071b04dc1c65163a5561b349509162a0a306f41fe9050a48704ec921835eaa67285409d89faaa6300f40cf53c5a222067c2b98189278954be9468fd10e8141de1ed9076a3b315248ec4ab586322ad2849c71f212554b627084db164554ae0268f95019a1e343d854718c3e1a6c3294d93a8e2364c31894989f0315d438f8f80aa4b170c8c747718bae086c3b854f982a632ca6c9d4f91b260a0c13b86291b95548e0a9802900dd547e2eb951ea71717542f8938b1031547e2f892c51f293fce0208ff322d9547613b94eaaa37200c32d55198aaa4282319c21d0c65540e01a810b013e44ac15a949f2912031aa7ccd9304fa0a0ca38863129323694a7c82090492092c1198cb11b9a18cc6c552c7903e17ca319c5d7091e00b42da936903a218cc96354f98c6251c440b94989f4b09dc7d14d93a8e209dc6ba94f91b26365401f82891f4a3642a7cd4711aea526ca7c8d94a9ff09dc31454f986823672a75c5c51f69538e13b94cf80723e8aa58c05102c6023aa4fc2b12a114b2610885d7009a4b223b8c04d0ee1263611f898ca93709dc7dc54999aea36141418d7c9fab14346ee4ab7808211cc55b8fd49b37366ca38c28b28e1366e6cd827f1b9d40263529008a8ff175c3b8533380724ccaa1bc03b237d50062f9925500dd4e463be938b9f9a07429bbd48b0be946de9bb8f07a71646dc13d8f06a7174ddc6c88d75050a36529bbd0b324a54d7e32987230141494e929935f1b3609ec6e7535f851209f46ca52539b2236ac1418da4810f021c77a4bff8a9204dc1c58bff1e893fc62db8f991fe1494606d912ea3fb050ca4f51d987ba0614a674f6f87ca0692420c8410f321c6c7b7902ea383155c370839f23b111862de8461230b47040ef5181a42a440a8bdc76d24a545d60709184a163454c2a14ef58ab63bd2847c71b0e953bd61d3817a96eb1b748584b71827e06e40708f5e96db06e40c3904696cf1b841bd4b5f837204fc0798f5e96ab01e48974b498ca24d0253fc6dd22f51d6e928875a945b184c9ba49bf8caa1d2a225c3010895240e2ef86148ceb19d459044bd897a1b74480cb75097a1b4c77a8b551202240c5af8a7f07ca2d9c5b885771e8a441c4058b4920b24e44516908f16da26fa847cbb10e4a063429c8533038a02e48ba86f527a52db677a8b5507ca12f45b38b711e8a202c0d286550ac2032429e84e909aa2db25b3d1b528fe28b25afc4bd0a822d7c4df80e129ed2d7e27b84f129322d7c8fe8b668eab04fc8f182b1201d12f63aa8a7f097a24044818b05a1a604fc8f1812902462c5a25ecef516aa28b43aa8a7f072212f45b88121160a4d7c5a487fb211e2dd23fdc7fb23014d7ea6490be960b048477a8b55072215343aa8a7f0ebe3d145ba880f102a419c3f38159026646045a48b0507b2146c4df883726bd2c1677a8b55084e0f5c41b8b04a3030f44a1b44bd9dea2d5451683910a9a1d5453f81870b022404481850325561b34881811d23021d7c5ba84bd0e32) (ReplayFast.packedGroup 6 0x472e29393c68fef03ec25d87f6a38f176456991bba8ce196a8b2c04d0992455656987b10f1a033a885c5d5005608a4248926f1e75435e27884f7177d3b9627b84fb178135ae281857493d313c403e49e18ab2023481a482589de13ec4ee435d904a34e41ae8d35068a35aa4ebc9e113ae3b924f0c9e113d134e6412835d067a0d0469c43bd877e0ef23fbcf4d091a3ea43fb84fca1571be439f5089891634ca83ec673164134060328d0089670f9425950298a82544a7e0c02d26d13d86017916491e31da44784d33806634ca778c7691de107ee03d81fa88c300cc2304e25869238927a6c5b52a2d2f763b78bdc9e831da48e544638b7a118a72fc27d25c903be0dc80ee8e5b1cb472f41ff829a07fa775c29926613b9e14f928c815b02b4a0c4d6f9ade523a331d1ff0cc53afe2a69468955b04ec5564e658a9a43e203bc0771e99397e372945683ff01fc0ff4c4587ca3112231c03308c537c6102837c96131cb45844ded82a601ba699c5bd24ce077a648c00500064c5479d4c21808211dc2619275237d2df62db8f3a957338b410e8dec934b2ae44d292230426086c7094ab99572397c10f82271cc92ae66f68de9045a37c24d2c20b04223afa4a8c4db13e124fe2db92bc925b14d42ba42ef85de3f040f846078c0e1504855475b8cfe40a23a8c4150cfe03cc3ad90290ea247a21fcc40d2499053e0a783f9267624b42738944925b136c1fc488585f24eba0a7c3f90176053ca638884923b0e440aa414f8176053c1fc84e910d1125624a83a72271241e16c842a91d714346b448d5a85e43e2462c2eb0855221627484e7110922fe2a890a0915b0f6c491487d8e360f7c32b8f3490730f7c41c40a788221ba417f80a686f33a9c767827d1e5d0c9e3ce9430829f2ae40a78379064e42bc4454327829e0de48579359075600442d280230b260e6c1d18327120e23547eb80b9263223da14ac87d251e0cbc19c8d32829f0de445f886f125a02ec45f814f123a0fe426c891e829f0a542ab86dd0afe39b499c8411029d0de645f837910de0fe405d84e71252474449f43798022008c00f801912a20de4456935d1b7e22d2456c8630f3a21521bcd53f052a3082183c6dd0ece490214acc91038e0e9414a876f27810a566488379115a23ac1d283ab004616941a98327052a491c18c89e8852b16842cd8c91118a0de445688eb23ba1a040e383a50756008c2d28353064e156c2c989a5063227a4183829493d33b9449989e913ad0a5600c801f01ea00442c98fb71fae08e44aa82cf052a23cc94a49339dca0d044eb48eb838e0e941d580230b4a0d4c19385a10b36164c37c844d060e0c6477390cc915b324445685410ed62df2456cc91038e0e941ff8c9107b21dac45686d316f922b66488ee30ab60e940e3817b0b424d4c2cd83791c661a0422a92a30756008c2d28353064e164c3b5844d05ee0bec99988eb115a061409d9089126522b61d580230b4a0d4c1939319115938ce3b793369923231445f8c9107f10de646288bf07f20de4648c4e910dd2fee27484e713c52556046861326990de61d288c507561694011895506f2218c55cc4e907f1255646283f907ee25524a5c76722150de60a186e106f1231645f83f929c22312488c45525562302463c2b30ead23162709335123906c61fe81b0917f0fe45fd88bf0ab6115400885050046115c00f801912224aac4608f451016416455c88c51296231c7758e6d116a0f641e8838320c9252e1ef894a95730044011801f00321da484d88c70e360f7c3a490690da622d48d28eef074222b41c78c9092230fe445f845512a2244436e934b026640bc7c9880b1e8a4aac83e8ab892a30fe488384e7267615dc4a84911830a0f741d584550b4a008c48892ab12661b8419294a307a223541c79064917f22fc6104bfba29e22fc5fd8c2187f2139c99d88a697f716041fc855b1dde04fc9be86d3201e478c99283d90e3203841e889550706419481d891092ab13a4431495188aa4aac4aa48bf92a20f7c5a583f908aa4aac45f88c11e8a202c82c894b2676231245fc3f908aa4aac4a883df117e2fec49b8f45101641644a5933b12712fee27083f8920304dc8dd9068917f155ca7b845525560f7c1fc88bf26762404422909d1e8a2ae62738954920341a44a5890092a32d2c45f88c712223d1440a87e712a24cec4ae4959873e435a4a8c8bf12a20f641ed8907249a53dc445855709ee24f24a8c8bf28da23dc05c888b05d610ac1c0838b072a241c86b88d492971c6c8aa493392b23d04483491188aa4aac4ac48bfa6721b742bf815123ce053c2a98911117d248e0c28f4092230f6c1c58b4b07a2419446048bf8022008c00f8019169622d2450c4131cd90fe655c8951126622841fc8923117e2444793894b129b0e443fd48fd8376067a45fcab912a224cc45083f91246153422a872511fa22fc1f2839128d204844a64ab98afe2ae45fd9339117d2fee49988a107f22d2c4914ab9a67e24424a6d2ab129523f62c08193238d21f6947934f065a0cdc71943f995720fe44a688fd201a1dac1cd841917f62444827830110f92fee3b5894d11fa2fec29490d90d823c9c4a58ab9117e0fe48068951030a0fac41f81c711412fee793894b129a23f42a38ab9117e3084806895108aa16940118eef1142048499f8911064a)) (q (ReplayFast.packedGroup 6 0x88c2d980f724ce20647e692d11a22040466a802b1be5394664983131b721db49a1825d199239fc673822304f20a142d989f70c8646b434180f7231e3a7401986b31ca2396c6f9926719aa20640808fcd25a23442728cac1058a39b40c88e9b15ce34161f68a5899cf0c4c6dc876d192609746648d0519a600ac73f8ce70b661a0c07b86b3092237cc72d82c524bd37ce02585d724b134163b68db9062639fc67389f70c8646b434181090202112435982c51cb636442d9827f1a2a547c244848b231e3b12673c313042208a472d8efb19a7337413f8cd299930c4c0f18cc91a0a3b6410882291cce3bec6734d058626088c110820b1a0a3bec73b4cc98626394470b822f042e33246f98efb82123bec224425d8eda324c1d1825ca28b3f7c9684337a28a0cdc93251459a9a09e46a14fe784fe0a141a48d3c84bb0c4c222825d1df70b143594e818e4a0f3270acfe705e5324e3b6831319260724992844c9927324c8fc4e038b0a161c32d4c93862636e43b68c931beb4ed46fa940b1d9d37d677d827b1c2d324e3b69343062610641d181e319262cb433c914525fe50e2649c76d062637d431d86970746380c0f184cf209a36e42d485e119264512701c1e303ae07248a244cf88ae1164267814e9beb1db4380874093ef27dc7408df504f60a247014df59c2a0a0c6fa4e8193ee48d41458e80a64b093c7d7518d88ae11648c6814ea647028c98accf127ce1cf286ec31921b936e605c876d276e072498a8db90e794c660518274a62b1db41898c7f08914a160ec8c1a965b1c84364873a964b54b459684ed164937a66f38de904f637ba72dce5b1cba09e47304e5b850a09fc72d4a0f9fbe283a60dc671029e306a8a2d46f1b5d437e2ad953d2036180c931507980724ef24b8c55b21b2050c7f0882b12e13f8e051931a89572c5c2554e978aaa3a1a388cf490e213a3601c930f245a1c3a743c6291fc5351e58883eb14d9350601c82371f4534fe69f8d411d2e0cec7434d3f9a7e351c1968e8c9a7f0d1c1978d3e9fc74a148504ee98dc2437c1be4d3ba9de3f8c69d4ded811a184c1314db981464f9a6d8c5f92035355e83c82749a6f34dc6f68d569a6f0cac1968d369af306347fa4d27831a0f2a691c8cb1a4643444158d1e9a473ba4465c8cb1a4e36cc691833d068235e4a268db89a4f0cac1978329065a374c6be944d1a4d232e6de8db111960ccc19a8d25289a3712691cdb11b660cfc6914ff9878a3fe41e54fbba41e3eec5654d1f9a3e36f46be83431a4d347e68f8d7b0692349268fc33d067e347a868d0d1228a0d2c1a08d7aa28b371419e8d869faf1c94a4e4f199e32267427789969e3313ec2788aec9dd3359c6958f59001a4ee26b3c04327da16447eb47fd9dfa38dc3fe834506863c644158d668ffb3bf471b832b1dd11f6e1988dba8e9f1f6c3fe417d899e134432a80c902fa1d3a35dc32127b21aec9315071a0e24512984c71f0ebe1cf231bc7ef0c6d4be60c283dd2106109a8a2c5570dba1d948a244958ab61252972c14b081e2c6294ac68525f1201e3428806a52316cc1148f3aa4eb163498446bf8d8a1afa938c55709451ffe0a787ff0d01482e02581d1092200a42f3472984fa03e472f920b05e11c9e3938729210249c2920c5d71fc946e61ae93ed13ad402e78d8ef307663a9a7f1ce35065a389a7e8c9d702ce356a79fc0692291162e2c5950498c714bc63190de9bdb0d0c70e4c65801a024a631c5c10e2931861968d6c98bf1bf46ea4c5d8e26491c1ae4c5b808607a262bcd7d065636ca62ac5cb0b8e0d72629c38f05ca3af2627c14b01c206da620c509201530969a8814e97ef1c6c1ef8427207646e43f24be396762cd432b8b3c949f085c96849a584ba26940f1446f8a0614c4293947508de00ec2544a498baa16bc1168fe2941f17640f849ad807209349a24569824201f2177d48b0be1086662b856d0ad6141c284856907960f34191835306da0d8c6208219189e3154210821318ca30948598c5f051226b49238c5d0d22175c17749ad98ca309401f8c550a0614244d68131067e2fda4d6c5350a4e05e40ce817a8ad3141c284832518a6315c6328c250a0600fc19483330ad231545fb83a7026115a66328c2506660cd45fb944d18c508666328c250532319461282191fa249d45f18c65184a08649178bf70052082411982470496310462a8c5d0096175c2b48c5b091e37b43be8fcd03ea0d4c1aa81eb18a515a663286291849086693a8c65184a318c10c8569041208cc123824b1882315462e85af1e7e31742eb8be30096316c016848f0be6206440f8fcd0f0607d41c3806e8ad33194a318c2484333194612821918aa091c7e44219a4ea2f8c5fb802918ca309428185350a4e0e040a9817904320824119824b1882317402585d70b5e26b462d8fb10912500210cd27517c6054c6328c2503aa15ac2b485030a6214cc7d08c5b0a1a283c10c8231188231742e282ad0bc20abc9bd924118c2135c5278a4d0cae2922947c5cf0e2549d66328c252522319414c8c24a4df00eca3a52678b6608442eb85f0a4831a9434f9322a3d31a242f84c6598ca0d2c62b403782d200da7e0c48f1f81319663191e918aa1bf46325223809203e403651e9867a315a8f1c0350a0a142404f9448a3bb477461b828318494776145827f18bd) (q (ReplayFast.packedGroup 6 0x6ba837c7cb20dd4616268814ea2ff17e435940d7829e035a8bac38f284143b61f290eca057306c22c902b029d01c62fa925500e1451630685571f150a463708290a24b256425e511f871e109a874c3df28d943968348a6092870e2c4a150d78dc247f2853c95912c1420607991a2a0b7416c7a24e5b9cb612f230ac5c30c2941d6781841f1e2d0e2616c8388a0bb3c6c20f8f08a0730e2c8729218a03317242524ed994320c8a0dac415036a49840a784aa836b10543ad80f30a8206d23aec71f0eb91b8e85386410dc52dd668281e290630e840a7855b0eca1b742bf860d0e0220c45ba85071db20c7a7b3c16b1ba93cd66ae82a09db3005409e91bc9d831ebc15044238cfe053c84043898712108a73bd1090979098630982609cb71b045c64dff823a53226edc4e11481307e38d8f3497fb1564044941e97af05040bd4bd58726480a1c6d06707191f661cd87d897a315bc2b883c8977f15bc39d417d830a1c6c1f5817c9757176c38a444387ee110a225c1c907361d9c1fd844a971b0e84370926296cb0bdc59749718ed60fdc4b84b2f8ed62ff2575c43f1b912a7e2e2928e89af135c0a74a45823a153a4a1c3e30a9a109c60f903892831534829838b1bfe04dc42190670a3703fc0ad41138a362eac0898bd08a37146c54f894312821f3e91e83fd10fd146e28d81c70a361f3c5b283990226156c3b586e11e861c5422682571a4521068628f428f9f044c5c68bd5226a2f5a28dc113171a2f545eb83eb030a1c6c522854d232204d43cc879b0fae419c3e7876b0a36072403e884116ca4114031806515d647045df484182262e345ea907517ad146e5228bd517ae044c5c683eb0ed60f1c6ed83f716c9044e5978bab0a36210454f89431282044a597c51b12862cbc54f81c11b392cbe28d8b2f074a4172597cbd517ae146c52283c702ca2d92594c76b2389146e28d8bab039201f45978b291ced146e28d8b2e983f1574a324b2f97aa2f5c5b286d91cb62cbc60f8bab10820f8c54f8193081249348078725079201f4522831705be04dc1c590e8983f307c5b24e678d8a47ea72dcb6517aa2f5c7338bab037a396c54f4e67908220dc54f4c1f983e2f545eb8e5b878e071c5224c1f837a2a7a5eacbd5153e307c8578baa97ab2f5483d8baa97ab445c5e8cb8d07a22f445eb8841229e2a7a5e8cbd517a201f25eace5b171a21048a08a9e97a32f445b294df0e320f8c72d8b8d10822a7c5ea88150fce10a416f84091a1a2cba5eacbd116ca537c2ae8841153e160c27d854d17aa29143b481b91ba92f4672d8b8d0a37210454f851b255e2f4228dc841153e052c202851b09d201f272dce6700fa396c38d8841153e537c5678b649ccf1c6c4208a9f1cce2efc2708bd101c644747b3814b148a40e45b24e6790822a7c0dd871b128625047ff8a45207245d45b24841983e2f5c1f2884117aa3b647338b8d0cd213ec3ef84f509ce01f42148bbf17a20b9c8ad8aea9ccf307c5eb884117aa3b647338b6507ca063439284031ed20f2c59786e105c210a476190171d821f9280bc14307424de276cc3d1171a399ca5c8b649d83530c52248419cce2d9460f8bd707ca1da44208ec11719210676c87691cce2d943708c1f17ae0f940c2866910821c6c5a583d10fbe1f5c1dc8a45084e0cac0e29003234a362477dc0b91f5d3b663b48e6716ca01f476c8b8d169629141d091cd21ad3b6660f8bd707ca1da47338b651d83465c59783d727513ad63248f649ccf399c60f8bd7226a2e3436c813b07064e041eb9197165d399e60f8bd722d61f7c89a8b8d17aa0e0c5569417062e48345974c1f983e291436e875f169644945c64c1f983e399c03e4c1fa13615fc0e2875f1cda307c1ec91e716ca04ec1c1917f202a2e32332c3a70cc9399e7338e7789f62f52733c66d1cb713a45e84e518722405a6ffd0530716447a6f4c14b0a3533361088ccc9b7302b48604d9da33e0fcca284d87a30a118a6aec03f03d1352e0ed81d51ab5341667e8e4304523ca2673d01b0e812816673839107062812673cabf070e2822664cd4b1d820cec75a4c938a9a40620e5cd9d1b0e09e46d6419183220e940e54717816e02242ac871728464e520c8c0b903213186649832918c1324e779833f1ab92b066c48dbb27b23f746f2834f1a590c4e321864725563d240229147237d06463b68191007e09769de922d0e8106460c88ce703920c4c6bb419199ce324c1898db90eda09746648e7f08321a0c07b8d050322042408084490d6634241628de9042e45120c8cd05062636e43b68c9304ba332473f8ce708321a0c07b8cbb1cb6324c1898db90eda4d0c12e8cc91cfe34146738cbb045e46b44fb86431bfe37a47f486b318420b142528e6d03222b046fe4d05862636e43b68c93235a4d0c12e8cc91cfe27dc3218ce71bfe106434180f704f63944660822f1cb637a47f483130eda1acc1628c211cda064471b84a515832b9c6828ac09cb708bc7ef81d09ca30c4c73f84190d0603dc084810108921acc68582c51bd24a648a24dff8912463c6ff827b091638e26ffc48b1bfd339e6dc83130eda324c12e8cc913ee190c73f91ad19ce0a1413c8e510912463c2458e9c9ca31db49a18c9304ba33246738279050a0c4c6dc8e7f13ee1a0c72886b31cce396c7f482c50892042461084a49ccf) (ReplayFast.packedGroup 6 0xc267948f2f006a042c9e48ea70c36480439483090d5644ac15792411a3918ce12b8f190d0618ca4cbc03502164f24753823d061239d40638fe52715025623880351d9e02544cb8209248e3ca410b822d1cea3c2402989eb01723e8a4f5c9ad1ba900c622f80311ad9265e7678f2f0d26265c05c930f1e521ad44f5808b1f424ea457649eb9f663c8c25d9292932f3cbc7678693006a50a475383790c3627ac24489971e521ad42d693991e3208dc73a49979e5e4a941288f231e3212ec358899709d219c457449eb8e521ad49e0825115be13dc4cb40959d9e11c464f8ca11c8627ac104821f0446082c7848f291cea014c97f950b06ca0da4a888035012a05a4a7249eb88e24ec47978ecf1c860a1c2388ee509121a4c9c98f23254a1ad44f58b3109e226ba4f5cf2f1c863b3c1438ee509124e4c79192a50d6a3ca434982a113d6347407e923912a239d415d8f8493d73b3c14393931e464a947948693276a27ac26d94210b6e18642ea930d25bd4ed6278880728414e4e25d8d329dcb3cbc7678e43050e1a4c31986b50e534e4c31cc4f11dc918ce2db92a51e46077c25d86390f5111c6238803f0e520a6431992b384123e8a319ceeb03aa33f479792b30c6604342528455106a15449df8b9a8c673cbc7758f29053200fc9e480c71d4e027c30d8d1d276a50c473a86330c5150c614c803f04663e8a9dac1e3046649069208e74a5674ed407b81051a3a012495953b5853200fc063809f1a3a012407d92b28e5311c401f8cfd1d9e1ca4104822f03d23ca2394c72904ee0de496ed34126454ace7d993c71e4600b495986668e533b3c67e8f2f0e523ca434886b501fe4b7425288350aa240d44a880b9275f2cc426d8b3692a325444f553998bae17c440295048e533b3c67e8f2f0b8a1a4c07f92dd275e347439493991d4d4ebe9da93af281b184c78c53af8d6218444cb84db0ce2266296ecfb3278e3c8c25d8b230172277296dd45528ce4a42238ccfd1e5e390c2388ecf050e2f06110893f0f461f0434992da8f4f0ae473a45c381f20bc2238ce4319fa3cbc2e182811d4e11c410787a688e33cbc72185c305023a9c67e847109120a0475382a91e6200ac1538d1d009203ec036877d1f9a2b4c3d3c2a31ce911c61548f3103b23cbc34393c7099e1e9c791804108e254949e486ab021a2b9403b8b9a8f4f4f1c7988f2f0d0e12ec3338adf17821fcc18886ab0f0a4f243d3803d1ad920a634292dc8f4f08fc12a8e751e12012ca9145c39c8633f465088291e4601042e182091a0a083c11295250932124c73a8f0926da178481486f71fd9170e02085b719fa00ac49f87a70f521e0c3bc8805281a4ebc2e18f2909221a3c81585f11cea1754a1853af99fa463c244806d0092012c9d7540d81ee13c427d93c9281a18d2414ce430b6e33f424684bb0cce34cc3f8820f105239d4a869431855e3cc26b1c0391ac54cce2e5829b266550861608f30a83f0ab468e53bd84ee4ef2a0cc48b08bd503630d8ea6a8030ae468e5393a80213bc9c9540b856a3472a02c2ff132950064f584f513b94f0679786b509764f029e9c5c9231d4f1e248848d1e524f06a928f22a76f34749dac1031ba94ec60848dd4a75f34741568e74a757122412b823d1e5239d4347926695970d5c56553a989763c8a9cacfcb1e454e2e04f8d1ca70320742fa535d8492092c9ae46298c523c8a9bec2b91be91dee2a4877aa6f704ec36c94e6a6f30fc4a904fbd9f9a3ef29b5c277018d4da601a93cea6bf09dc18a535da9ae3ca23a8c1870ea14d664e28069132128264b48a3700ce28229a9c38f1e114d460cc8574a44b04842a4922487ef0fdc1cd8446a69f0abc73a534d87be25f2623c3e5188d4d2e9a6934b295e2eea9a6ca9115560f7c544534b87ca0fac5bf5345855e27ba800cadb200212f29a1c27726823cbc9919526a67f04346ea4fdb84ee3d9439f93e713ed364e6c98dce95d717247ed8aea9be31bac6f8533b9c7a0cac7764aeb9f8e194a21cc43915d610cc9d844399b7a3c2421c8efca66f4cdc4c9806913a14cde032806315a943c625790f095d72bac78d52f792b22b52968c433086e3af2964cf7b2755196630e804b0bb207cca338658a53f0b7c17089f8882b171c20a4a1380ca019c509529580ca019c50352918bb2196a4cdc20f133536760e08d9ca4f3133c93c50178dc2405a947c5ad25291fde01687f692670e0449952658d124bda814c535205140ae10e936a9e9b115c8154c6380564a4235fc6db0d7d313e2078c4e8a8315046314667805a3d32330cb210cc2199c336814f2035498e2ac9536a4bf15f4a404ab587ce2ad292cc0b126bd041e083949e8bbb1b342ee5235843a4e2a786c5491e19480e0e293d297f314ec5fc4d9d837a3672301c7690c0547e604e952aa39b16cc96448078baa201a86acfef09511c9e26491c6882b105439343cfa2a60f3a3adc6e90eb5424e0928194835715f437581aaa057164c2d2902a8ec31d8484944d788ae116426b47598e3e5014a0690a88e4f1c9c3ac43138d9a440c3b490d50e4a0c4c39c46658ed219928e2c3911cc9394609a8e50a37b0c5ca5151a588f649c258cc063072a056a1e7c19308120f3c58c519f9efa4a7a8b0c6df1e923df48b050e7a0861cbc7be8f49035506fe81d84270a46147c87341af837e)))) (q (q (ReplayFast.packedGroup 6 0x390c76781eb1e52088c7978693050e16dc00984b90b6a39d42eb83550b0a3cc42dccd1d05823a9c30d92072a0916d67218ecf03d63ca411186b51e5e1a4c04a8013050e16d415d82a103c620bc12080fd107a1e9a2dacecf1e52088c34982870b6e004c25c8f312a1a1754413881d0bdd07ae7978ecf0d26004c72182870b6e12e40f58e7504160d5479885851a3a0b04753861b0c6a208c41387b50f4a4bf40018b7c8b0b1a4c07e87e905e23f4c95a435584160a1c2db950d1046209c7e687a525ae00045be41eb9e5e3b3c3498e43050e16dc04a8013097209140f582c70576347475383098c363e6c72f41eb812a3cbc7678693002600d472182870d62062c04f810122560b0ca4495088317004c68e80fd018a20ba04acecf002633f41848095031609dc07f84b909863b9c7918209091a07ac794869526ee39aa0f5c02d04124c9411c8f091cea012c036877d0efe3f343f6845f0b0a16e49708f3306a60d540f58ef283170254184818b1d9d13f67b682c50ffd062e67e80ff002612e4261829f1dce3c8c246818b094a02ec4d3418b805a082411c8e75009601b43be877f1f9a1fb422f858503e50256797830919fa3b3c0c5827706f2025415d8e7529d63ca40e892c52055025667e80ff0d26004c25c8f310c3216d47d0820913ba3ca42d684911052206440f8fcd0ff2515427e809493bb082407f9325047239d4a2a92db1f9a13243df8d1d05e60af482e45b59e4616d467e8013097253ac794822f132f535c735948b1051062e7978cfd1d9e004c34980ff031620bc35a94eb061120f61648d1c905f02ec4d747a79d9e417422280988c6f08e46ae430999fa004c1848ecf1c86088401584b909863c8c07f85bd091a34cc22f8df50fe61e14911806d1a3a012c3d343099d9e3cbc7218287178233f20c5c0c500250296932941e812b500473a4013812a0c2431b80132666390a009cca1193e18dc14e8309006a042c06389971e52029404f818b27923a9c009869b0e5249d441e8f80802716cc68e8f310d12132430e8f5b105e20740098209044e543c7b38f08802717548e385f11cea122411e8012932f1a942df92588c6f42cc18493b10c6d20967678ea71bea4b5231bc3091d9e00d431b93bb018e37d404f80a52402347407e89a909b620f44d546378612390c7678277052e02c475386371e521a5411189970c3e277424488251e46115423b85c915d239d40eb80530bc640fca294ae9844627ae2d985d724ce206440d8fcd0f4607cc0008f3a904b209476749dd84461a54a1b8f23091620924cbcf290b663b3c1118f310d661ca424492df1032206c3da87a325c6000c79d4637852e3a9c13b8035193e32849528f230c6e3cc434b8729092e127c4cb872909124a947918d3309de209231bc035193e328434686370912125c24f8825132f082410f820b1e1239d4a8594b10a8520968658d330f4613c49734637806a18cc104820b0126014c73a4633a1961e847e687b524d23e1c73a8d1d048a44aa184c309053a18cc7738eeb0b9608241198f2928e23cc4344933f1e6239d401f9429018e3a9c04f861d0e4e3472319c309053a33f4721802b0c663ca468284910b6618dc07b81051a3a0124036877f0f0a1fb440288251e461724a388f310baa47a2412c4911e9617d231bce430c663ca42d98d0519fa0c2414e8c9f194252a4a498637094a01042e48c2122da11f488d463789221ca49e988250d363c8c79885d50be2206c3f68e6b09e25012319c309053a327c65090091f8e06646ea4309a1660c222fdc02d0b6211c6911925525bd0c267678cfd193e3284721802b04420c2407b80b7015e11c47948695092216cc6f98e7503ae17ec252845508ee1724610853f08fa11fc7f78f75242a514c7e3811b0d7216a22fdc4711e520c2407b8cfd1c8600ac2488ecf044216cc34a8df31cea4f4c79186330c6e4df468e4471861202e405780f71c863b3c67e8ca10b7e265c2388df503b218949ee8653031a17ec8c6919d1b7111c62df84710ca6466c3118f3123621a349d749978b7e0c2405c80af1c8633f4a928f230c6e37d40ec862527ba194c355d18d1b6242fa31bd3c701ee3b3c110930b00924eda319ce430b6633f40248ecf044200ac79194d724464c2c3be87851bea3f344028a4f25be39d415d8f30861333f47678e43044200ac64f8ca101fe0c247948695092216cc6f98e7503ae18cc2528455008211dc2e48c2108fa11fc7ba8fc7165a16a2319cf291d9e33f407f84910e52277435984db0ce2277a184cecf1c8616fc184863304ee37d4a4993bb2952028c31293dd007a194c85f85fb22261ae4a724633844203fca0684718912088401586830d2e184479881e3052e3a9c95d82f1000a4b32184cecf01fe390c1108729278e183c4ca409588e202549fb803502163cbc64f8ca11c860c2410486331e52089c1088f091cea52c4990805302d205c49ff836529c918ce7218209006a042c9e48ea7050216dc30d92a51e4600cc25d8633091218dc22f4633a54a3c8c25d803502164f24753861b0e5244ac341869f1a3a18d497d8f3086d70dac2a143099e5e00d408593c91d4e0a043198f2906121aac0f182f91e311aae01a810b27923a9c140861b04a608f49d5808d1e1239d440c881b0bae3f343d1899716fa4a2c000838703e9) (ReplayFast.packedGroup 6 0x117c3f9878500da03eca054037812a00c40098f2f006e3ca408f8e43007e0a64959811f1c860aa4753861b0972074467e82af1cea175c14c82491f423c8c9fd8f33055e39d41548ea72a060acc68e809d1f2a1eb43db87ed04d63e7c1d5900b1ace35b20e8c11f1c860a6425c82af1cea40ac40d87ed1cd618a208fc2af1cea08441578e750bae0aa475382810c363f94a054037812a00c4009809b006e39d2083c0310552025201bc5db0d3e3cbc25c8eeb1c860aa4753861b0502047c1049345041e33f415a8d1d009a027440987b9006e041c7914037806600da08fceeb1c860aa475382810bb61a7c15a8d1d24661e8449f81df19fa3c8c12b8107893a185204dc095055e00c204ac03100263cc404d8095266633f40838f29023e39d410e85d519fa12e42618f2329ae1a242d882ef1cd5047e018809b012a08cc77341078062026c04a829b2661025604d8f310026390c0838f29012a39d426180a51e461fc4344848b103e499a052c5b30972130c79180332831025679881071e52390c2d9809b0062004c25c80951d4e130c79180330916117c3f588030149041e721810701363cc4018801309721a942df81fd1cea047c2618f23061233f48fa8257227607444f795031a3a13240f543098b7a00cc107804b091a4d8c96b42ed99e20a363928d7883fb16fc3528f310972327c65082ad047e17844c68d1d09120a8c753809d09863c8c26480330b7a117c3f5878703e633f48fa92ff2642050c5da41f3809203ec06741eb95e613ec05d899883a3042c18a9503085e0b5208fc09b0026327c65081d0806f3ea40e7844f08c6001c2858111023e00dc6b641d183fa33c2083c09b053a00c204dc0311e5e026c13b810703163a9c14093ac831709dc96e4107813609dc7988f2f0062004c25c8cfd031600fc7758f290b5a1a140e892b3020d07467758f291f4208cc73a8197892248d20c5ce432686026a083ccfd132e3c8a04dcf311e5e186401880130972062c79485d50d0a4a3c41188270f6a200c7d4819703a233f4124803903d63a9c7c392e30cb6347404d84c7020d07ae124924b051a173c2e88f331e463e7ca318d6c83a3065c798801309724a3c4138fa910463f347358f2303d6074473a41eb806208cc14c8fa0832f3cc400984b9251e208c3da8fcd0062390c0cb8ea71f0e34741568e75042249a20cbc01309724a3c41387a51c86318c67e881d10463f34342803103b2025473a821124ce2df456981df091200bc68e8f230216028c6b6804f08aa40dc8c1418b83163bac018418b9e5e3cc40188013031633f412b8e430b6e12e40cb8ea703d616dc8958489093a3c8ca8680330fde117a0f5cd1d1f0e3e64a8641979c8616dc30c84b9054e0a8c68e8e750bb21a1ca8684c92a36208a0c5ce430b6e3cc40188013032e3a9c0c584b9055a34747f88f86832f16dc04a818b9cea083c7fb4095854600c60cb8f29031600c404a80131d9e1a5425c84c31dce3c8c10482370b62122c73a80018bae17c440c881b1f9a1fb40f9800108bd065e1aa818b831600c476780131c86065c794869503d637d415d82c1098639d468e8f23091647320f5ce431d9e065c79482230062004c25c8308832f390c018818b0c3e004c64f8ca10b7e176c34b81971bea0b042608cf103b20ef439287ff0e76134422b901a832f004c04a80310316065c7538ecf03d639d410586970972130c79181df1a661e843d1848924661f047f58d1d04b20b24222905d17720bb20f5c6970bb616fc30f81d7048a3fac16384fc832f062c01880950026076434b85db0b7e187c64f8ca1098233c414b83bd05821ffc3d38f6d04b23faa0c5c031012a004c267818b04ee41e47988ecf0972327c6508e431bea130c79180330b7a065c79482230916117ca4592de832f130467883bd03b200d40f582d3009e065ca6641eb8b7e076402992ff057207aa0c5cecf1e621a3401880950026062c1aa8f290b0a3a9c30e84c31dce3c8c1048237091616c49cc8e748b0b062c0188d630129062e0188ecf002612e4721818b1e52088c184c4c321123c8a0c5ce431d9e3cc4346818b1a3a03f41848e411ce90c267678e430316347407e80310b7e3cc4346809525fe0c2441282d1043e0d9c7844309812a014c0eb84cf006207ae01a8cf1032e35ba0c5cecf1e6200c404a80130972062c73a820b098607ac7918ea71a66122431941eb852e078c15e82590f4d062e2678031012a004c64f8ca1048a4bfc2f081d70b7e00d404f912b1ef6125c24f8bb50a8618f437294b280633cbc2da8f290b5a3b3c34881eb012a004c25c8031031639d410b85d7061209dc1bc82c11a3a0afc07e8a4f0f663f3440287bf0be20bcc245905d1e4609347d043098b0a16e20c5cf2f1d9e0b1c68e82bb1d4e0de418440318b6a1ad47678f2f1e521a440f580951e62133c30c803104ee0de40518d411cea085c3938d1d0202013c0c582bd049a26b422482da83173c2401c81d51d9e013c95882bd004a3c6c82e8357097a400418d937e80633cbc79886190b6a1ad47678f290d2202540f580130972062c947810110461de440187c7006239d410b9291100e13941784031809e3cc401c84b9046e024c9e7848900624e5231ac5cf183500c62d68807251e08b44138f091f5205a401845b583d60d56923809483d7)) (q (ReplayFast.packedGroup 6 0x84255438d8e820a74943430b871a0c2c3b6864922f61d0439083a30e021b2c35644738af215dc089438d874a4de41c090af07360e8c3b580c510860e3428585530d9a4aac8818b2d12221d04950804508e618bc42884f111790e365438aa3251645441c68a5514f229f4031857914bb0484649438d8a9a3e041c6857714b92a1e543897c90870e8c062876b073642bc1d293790702210c36692ab22063f2c7ee8e588c5f19047a78f490c5d210e8ae8b4715de13ec1f5884309792bbe5a3928b15de13c45b44aefa26e1e6c833953509e22bba5a3d28b17220f1c5a3515d80fa4c9c8ae81851e1a4a2a8aec9cd12ce45744d95151aa7e25ea5c8c9cf09e22e42543c4f1150d11b6095846d22a1457627d897d078e273a5a3ca2713662af45a38a73026a470a8a8d0f31ee944ee7ee923f063d437e27890de9d831a546e6445f8e361b6422f48438db20c6492146ad9d824a14356438da0d20e344215127a7123992551caa309e2262a3edcdd5278a362479e87daa1ff0c8c4eb47958a9a04d43ca903ca133153409a9099207943ee2ff8712a1cf20ac7ac817918cb005463250df89f62a82865d16b097942c61f8939aa09f0e6c827483181e220c23a7c74f1da942269688f08a0f3116c03092709e833d043068769056a46b283bc3a71fbd20c624181fa8cc3156c33086dd0cda43ec418870ca0bf0e8437091aaa0bb1b0408e8c5d02f140fea5294aca07313ec6a0502b89d22eca379c6f3224d12ae1fe84aaa0531b7c8a84e5fa64637d24c6c5571319376e28190429b7336e42738dda9b73292c27a8a3c8c0f181c72f9302988b36e4622502787ba525a0cbc689032d207e10b881e93d708444f54ae984f22ba238bc0bb0e2d25061f189409bdb2ad493d4bc1874e37b249fc109127d20a62848bc08fdf0cf43f740a5845e02922d6c5ad1051029ea0180a688c708dc231500182024da2148c3a105213fde29d90289fe3130c9e94f4d8b4e3d3235fc7210d7d3fae2be90e69fcf14cc8b048318bf220c26b7c4d71add0cde7f383369be708746f94717a66a1c5a7efc76921bd3f5636f90fe9fa702cc92c4fc387ae45d27d4c21d24153e7e1e890769f3723943894b1781e6053c58b472f8e5e474a79dc3e51e753e662a690389f2b13b44e84f899f0212f2259c3e509653e068ae90689ecf13a45d44f5f8bc61aca7a5c06128f13cee21484b38fbe12cc7c990590abe15748134f339e8a293278ec54725e52d8e209900e96b32d642708b629dcb0b7ca224edf89ee13c45cf471584a61c5276ccf0f1db134b66968fd51bc93a8e37091bc9cd7435c25e4e69826e45e2545d1d917b52a0e5458a82983f0f7c60f467d8cfa49f2549d10913692a0e5418a9316ad358e4ed8c459ac625fa541cc451505397e160926a9cbb4cb496444aba4c212aa541ca8314e936e61f2934c9af32f645508669171d35b69bd84bc9acf462425e4d6387d6270a6aaca1315cd350627789d29a6713c44ca4d15984e3f1a1b5c0b11eea0674939436986d20daa682c0c31e92417a679c8e30399318e14b8a8e978306242ba4bb59d3a350c2868ea496fb045c18f4711a0361c4202ac097227a155c02a84a0963f0514a7e4ab588ae11648c24ab3877a0b4a547c0a3156527be307860d01252776007802102610a6e14d85e8934f1b1485c49978e6a1612061c5c7018518d605990372341047e31a811f1cc11b8e32786e2927f05ac90441c38386383466e82291d8d18ce27e863319b9231e7ef9454907b054c6b4482785623c5a412c10d1b9d208e0288f88903f3f0c527470b80724ee237fc1091b9d1bbe37786ff103d1bde37b870b2962207e89383548c6b047c31a8e0c903b1b744638b1e900f2c841598e6c8f8f3a4478182811c511de63bc87c71e02083471d47ff9c7e0a0475147f98ff23c742488cf28ff3122c2468cf48f6b1ed479247f3998233dc1408cd48fe31fbc70d832d1a691fbe19583431aa91f1e3e387788fdb3a6c71b82811e2d1f1e10d82111c511f0629693c28d231a4473947b59c760a0474f47a79a160a0468847799ce237bc1138e688d2f083c39346919bde0a0472e46858332189c2c2465b874a11322f7c5d70bdd18d61078cdc8c6703ec68a462982da05842a1461b83aa18d230ac167039917ee8ef8a8e8b73160485845b7a2a63d7a2dad153036d1616a20935089fb03fc07e8ca8893b1ebc3a0446380724c7a16ec2dd1251117e09d8ab486ab024c04b855b1dbd0bbe30c8726853714ac38641fd835a07320f5c7b524d107461438f248387070c660822f1c75070e111822119e9047e0e182210416333a083c16b1b9d029624785fa8137122424695251e3d02560569350806f17648dd92ec806307647be93e6802700c404a803701364ccc14d8cfd26623ca4009821d269d004e01880370136004c9998cfd0972130c7758ee71e463ca4119935d0b6239ac73a87f10bae4b1a04dc095006200dc34d8c9f1942390c04d8209268a029467e82af1cea084479485bf23ea3fac24f86f70a8600d408594b0814b390c107934e813700dc04a80310026026c67e81071d4e0abc73a8e4309820a7408582b51a3a047c79485d7014a4d247ca411f8c3e1a6c2df85db04ae4c1c8fa90af09a21a0204dce43012a00c401b8013013639d4025802b0972130c79185bd091a) (q (ReplayFast.packedGroup 6 0x2f740f180971086258c0ae8cb69087445465b482f83220c9a40fce33064f1d0c1938a6f036613dc4d74327864e04742768b310aee207c511909900ca20ba40fc11d025220b41d286c1072e1dac4b8825d16590c9e2a3857722222c4c40f8a6f1f020c9a40fd111220e2c4a3d1c70116e91e463928ffb271a1da485f46eb8e360f44a6f46bb818218d225bc725030e16046b580c1096d197e1ef871b07a206fc328c11d0242181e88180828bdf1d7c73690bf076e0f6436087910105177e715834b1e15177688281be8ba711543b592a10bb91556861910089b3157c2ae83b8890b1dec8e291050105103601a846881b7036c5cd40e3912622448284083810629b407184d9160610340dd807d255e121226cc08314da10340dc8a210a9a06ec03e84d90132038c0c381370716155459e86d907c625042ae87190b0641bc4054555810629b488b80e2881b038c0418a6d0aaa2cf420686068aab038c0418a6d0aaa4044510455581c6020c5368743030e16040a881b32a721c94888807d014200f427d84e9018e2cec3318b3489b3038c0418a6d07e623bc476919881c7020c5368b1101c601f49b3808314da038c03e844b837606ca071c0e31442020c536844b01321e7458184d92a7e2cf226cc08314da112c83d80988897020c536844b07b62c0c56784848897038c510854d08961f7c3f29059213a13c427d84f70b06044c59d8b2709d2157459a90b7291226fc59e444b81c628841e8808314da109c214838b292a256458140e381c601f4225848589d22cd2225c08316be29b2071c08314da45c447788ed1ffe02ec0718b270226136459a408388962cf40418b03090a44d4588448588962cf40418b03078e28842428099038e0e5a242c44b167a020c58183c7144212cc89a8b11090a44d458883ed0e4a44448568383155a109c18b83311912362437e8d7a890b10740e289e90225020e2258b3d034223bc4768485010628842aa841909660f943cf94c129860634422874b0caa174c20e81cd02264e3c4058561019247141c8842708560d341a482d7016e501c98884031ade3e8c3658e468ba7121404185551442112c59e859d87ca5304888811d2389155604c8679072d020e04185190131020e2258b3d09660f940418769167615540f1938529a9155686b8484810712142258b3d07ca0e8485f90030b82435c2018082890b1b842258b3d03422c446a384850a32026425983d1028e109c18b838f2946078a28cc1c712e112162258b3d16221c6c0d08d471442441ca618473108a1d2c32a84850ed22cec5f184f529122c9a242ca211696026433c83f68897121404c85191606112c03e84e912922cd228cc48501320fd4588876706a60c6428c86791b763e5c5604519890a02641fa8b1106320d4c3b383a5038e1aec6dd4485a3ce2c0c1f0813b0ebe0e0c80a902516210e761bc827b05123aca133c21b0bdd0816a9482051cae0a0c703420584fe0a2c759420187e2388a0b9c4e910d504b627584e51749049609286eb0aaa1b346254125825a174c1ce82010aaa166409293ed22721462092c59d0b32163409281730402099c18a8c1b040a1bac2cd812d0e4a424c2018e23090a17a435493070e7914662ce85990b1a04940b9820104ce0c5460d8205073a155428181430356165c9f683251406005400d90e701ea09d41b182d4873b0e8437581430ca105ce1008267024a1bac2cc812d028615541cc8519086a0e748d9884302e514661cc81431be10e7621a89cb02e508062cc839d0dd6050c100837b23fa4fb488142678b3a166c95341258dd616642cb812d0286155428182671d2e0e84102837d06f6197ca1585df0a86269424281250776355a092c59d0b36155428189f71fe2546428c8735024a436a32fc6eb028608141bd837d1846197c0f186011349197e61c8c27077633c2133c6eb0b3a166c2c681430aaa140c13386cd1406546439f81250aca197ca158485016a40b2328c20506f5174e062909684cf0a7c32886eb025a155414b82672a32312ca0942678ca204b40a1855502a2140c39b82672856425a133c29704ee174c1a98ca1187e32146338267194e187440f85e1189a082c0f88fe50f5a1ec45f887a30f6e1e0c64681df04d22fb46518003000a504c244806e903f14dc375913e84cf321461f85d325b2178c6528c35189a16cc4cd8c9117da099c6468bf107a21a5440f4c4b874243ea096c12d22052eae1418d0896cb2d94142828b1b552d966bb82891b092a8e68f8dff21a1240e3b5904e9087312c1bd47ef9aaa267a06bc0e501ad1f46382890286434f6485c83208e1f354c3f7833f065234c2185c6df17550bde14e874080871dac18582f7088a0f644218b650fa2010c9ec819d1545010e3e881c70ed60c2c17b844507b2210c5b287410e761944320872106421c3c4eb8aa303aa010c7ec88e50c264244a6c498d8ed61c3c77490d9209a2632630c56b0aca177c88d4bd7a23648723e8c30b0fa125c63ec8970872f1f641cb4b91817e06748a1446d88da411a5a3c68f1d8d2cb64eb8fdd06b92bbe30094da9547318421c93d71ac92a1e22b84550941244603f93be917b01ec5eb4851811a184c8eb4843861642c23b6c55720511ab636f855729a10e363798902861702e4185876b017e0e341d28187247a06f43668e8b29b2) (ReplayFast.packedGroup 6 0x20c5b680e282ab04fc041815d02aa0fcca28817a82ab05743ce813f010605540bd42458c8e43c20bdc1bd030e49240a7905082bb057409f80832556074c4d184f702f5074e36692ab030e160428183b71eca1c943b48aea82f72c2c23284f11619057604c83910cbd055646e953f11ad04fe0ae813f031a05542859111023a20b43608f6521663a2c08a8c8882bb04fc0aa91110e4a42b40ae83a1154505760ae84ab027e0554888817b12f23d1427d880d14de17dc1b0417b916222bc392812917f2048c0c690c5225e02ec534879101ae13b474083c914ce0adc9b7415d827e0554808413f82aa057404c85470aee160c405880d0faa41642fb84d70e360f7c3a4874b0da61b5c36a86650ab6210c09f83d10ff60e041c7904b02f6078c08e882d0a221b043618345065e113c38983b5261e09140e9861d0b1635ca421c15d013212ac2a385770b06202c82c906902aa22c44578a6102861fec1c781e3096a021c53784fb12f1199626b84ab02ba02644df85470aee160c405905920d2057404c8155129a061c8c38a1489af12ac0aa815d0132298c0c384d7142e2ffc8c38af889af12ac531818711ba23842a385770b0620543f3815502ba02643a1900707b206cc4d184fb162612d44d244ab82aa057404c85470aee441c2c1907f101e419c2558af909ae1da42428a171fc237fc5c644d78aee441c2558b1302ba02642bb9107095623742a3907f15f2412432a85831016158406484d7101e419c24284fb142e268c1d092028957151c2bb815d0132160c407906720fe12cc1f2815509561b043328485142a444439290bf0ed242b425e8aa307020e9c9c2842a8ccb12ac36086648edf2c249788f9a8ccb06340aa850b22221c948568aa319120e8418d8e8a8957151c2bb8583101a17dc0aa942f1da905560ae80990a8e15dc2c1880b02aa12ac332876f2092441c2b086550192135c0e286e107422d142ad87131cc6210c4d184fb1625210e06484d7031a10747b292750b7e41023b7c665095605540dc81c5116222bc4bc83a10ab6398c476466582aa06e43b788af116212ac0a183a10d961994531818d0fb3100c6f890408ccb05540e281b912f222bc45885470aee160c40a87e702ba02641ef83d109f610a4537866529291dbe2a385770b0620342fb86c11daa04740aa84ab02860714405815d0132412488385610caa032426b83a1168a156c0bc876f134613ec589905f0ed2199474690e71a751dbe0e2818d083a1c94547941489571f64255876e8fb305540dc85470aee160c4059059220e43923cac3e507c62982255c79502aa07142a385770b0620342fb836109f612aa3cac155037207142a38577134241fc4bc476f82aa06e42a385770ede2be2255c1550372151c2bb84bd20fe29ba1b0c72528e630943b494c7217e4d0436086c50c763b548fd9077023a54bca7241558a8e15dc2c188150fce202c82c815d01321f644218155142a285c82983e320fe063438c89fb0376258c1c1840908560f241758a230ed2531c73390be82ab1f642a385770b06203c833880d0bee057404c836117fe12ac4d0839102420554288806100ca116c7d68afc895706ec3ec85470aee160c407906702ba02643bd8a6086c3210c3ec85470aee160c40a87e7101e419c0ae80990a16078c1ca8361139606ec53083e5209204d43ca842b0caa12ac03082d7270a2bf425e860d27421aba4e5c099039a272c4d04361872a151c2bb8583102a1f9c40587cb07c604dc1b0842b042a45224e5c1e3072a5254a9a806308562be40ad83d90266459c07984e91601210e3ec85470aee160c405905920d2057404c894d14291f662bb815d0132210c3ec9107137f25344fd47d982ba210c3ec85470aee160c40790670132298c3bd8a1690871f640dd85470aee160c40a87e702ba02644218963142e0f7c4ac89a583c65254a6a48438a8e15dc2c1880f20ce057404c839102421fec416815513461b040328bd51f551f663ec81bb159e210c4d28a1b09ee258a4d2c5470aee160c407906702ba02641c8812102aa256488a49718722048492748438a8e15dc2c1880f20ce20bc4b889ab0242210c416497189ce13a426d89af298e26a2417ca1f09d2258a3ecc5470aee160c405815d01321f6441789a5209215844b884c9143d26964fd8a6b024220b436086e1228e139c537482f8fb220bc53384e114d520be20e8b248fb305740e687d9105e10744b88a1b09da28724b8c15d013225262a385770b06203c833877a905f299c276881f817629a23ecc5470aee160c4079067101a17dc405815d013211ec3ec89fb02420e44288907902a91f6682485610caa517a255c3951e7d0576285841918a212ac0ae882f103e15dc88387d9161520be255882f0732050c8ed8f73299e2a8a417c949103e12ac2bb850b220e20ba4a4c81f11df15dc81e880f20ce048473294f122c520be0b28a16903f12ac3ce881f12f220bc476c4fb14dd210e5ea86c11f06078a417c4ab0f3a05748f98a66903f36fc25544ad984a3672255c397095505f638d86d902f912ae25584ad2392298c0c3850b07fa3b8c9308e8a895b416c255417d82760614256817c89572be42bb910714c2061c46c88d70a1612ac771800d1d151dbe83f8a6282bb13d40ae43279cb2452ca72415d89120c9c40f882f0ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c1318de900a245ba131c3d900a245bc071805104c626c49d9826301c62b3c4d584e7135d098e071805104c60d8656784e91671098e07193b301c613ec56784e9166d04fe09f8a62814f268c0288b15292a0bac0538b12827f038c02888a11629038e0718099075e0d841fc813f07c20f6c531413f81c604fc13183af06c20fe404c8401115e22c44bc913111d910061c581370a9a5304861815b085603fc80a89a287f346bc09f43af84c626841d78af9027e43d41f9c4fb09790ebe071809906c22d2c5304361a29e04fa131c13f01c6098c1b08af9075e4d9c53043af969602621b0c263027e038c04c83f90bde2982131c54d23da098a18fc18711f9098e0718099071604dc09f854d010602ec13181870376067c08e815920ce203c2c185792672239c06d4263863e020c05d80e30132153453485790b06203c8338262863f020c071809907160f84183d1051d7d098e8829218827f038c04c8051160e04fc05d854d00a22ccc2bc8583101e419c3289218827f01444d8813f02af13c4599413f80a226c402884f7165615345b5831e81c704fc028826301c62c1c53088d911ae061c200888081c704fc071830702ae153418f43078a9a0c1c18fd1ed01050c3609b91d4860f01440718b15027e154c89d8e870632322486e86fd1581098e09f80e304c60c1c041855322763a1c3668c8882af1d9c2a981571ba90c1e7a2880b1f2644dc02890af1629098e09f80e300a22c1c57c87671baa098c0418f4510163e4c98983d9075e0c1c22482a91b3d098e0288b070ece154c0abce871b120cc4560413f827e054420c8679039201440ab89b10d9a427a0abc1c922664804278805111d22ccc47384fb20e22cc209fc1c9037a01444bc8a7109e213ec534947d14dd038e0a883970832534c33c405184c604fc041893500a2098c09f80830aa63a1c0718157061a0e041d28a15226a0fb45568a1708720cc41f88d7e861b098c09f80830aa63a1c07181571a3e43440959211142a44d41f68a1707e236d2028c263027e020c0718051078e0c3449a89a0861b038c1e3813f01060c3427884f715fe2dac57e43138ba64aaa186c263027e24d4041426381c602641f2826329821212131c099061a1b04131889100a2258c07183e5096604fc04185531d0e055c77890d114460e04462430d827e020c131805112c6055c3668de50ed213ec5114263827e46d404140d787ca035a12dc4b307ca109a071c0e300a225e412d84f714cd096e071813f0106096c5b58a6884b7038c02884f112f108069f68c8882f742fc8dc415d831a1c947f9415780a2038c09f80830aa6440c8da86cd1d0e049c0e689350ed6534c18f8e5880a3014409f860682671c9436692ab0e7e3e0c8df40d787223afa028c19d027e020c095811d01c6035c09981570a9a014445888af17360534530838702b2419c40780bb0b0615e45344051827e020c09580d702ae14bc743811d02ba05ec12d8b9b029a014461582011d7d096e05d88e121c623a20bdc13f0106076c6448515255505760c6815d03b60764740415d817604fc041812b01ae055c1e3815d0af22bfc474940682bb04fc041812b01ae055c29f811d207a203c8338e6507020574a038459029e4a6c8e288110131057608e813f010604ac06b8157207a203c8338e6507024264030852f1d0e038c91891c50726016c04c81e3061a096a0abc53f01c604fc04189fb112622445cd814d00a2285405d8a1d0af241fc2a584ef1436288c306937481af05ec06b815d027e020c095815704c60e041898a15155a0c5c2a98e8719121bf436387da86270e04449813f01060e6c1cf8099096610ac21383d1288e0c4c50b4263827e020c2a98e8706c1055e0bd80d7023a153409a8ebf2982055c0308201870204fc0418391072602640f1830d2a7608042a98e868403434437c826282f7035c0ae813f010604ac08e80e313f622c42a68b9b02f6160c405880f20b2419c1008719215a0fcc0ac813714c2110c868836399120d8c6bf8dc906963762221c13f0d9a020a1f9c13f01060e041b0c6cd21a10806071813f010604ac4fd854d023a1d2429186d90aa605645308e8707020e441c9809903c60c349ed417b81c615e440f40d781c605ec06b80990f2a04fc041812b13f60e44458815d023a2e6c05d80dd14d2299c2bc8c9300d201dc0f140d781c604fc041812b02f627ec2a688b102ba047406b80bb173629a42bc8583101e419c10090c714c1080607180bb14d215e487581e30726324c03480dd14cd035e09f808301c605ec458812b13f60f640ae80d714c654fc530830128662e6c10182cb219e0b4a0bdc3e507d60fb404c817b15f206ce1cd844282f704fc041812b02f602ec0c6813f0106049c097811d26aa0e04732906703221c9461293e3101e4e34100938f01ba2c8c27a8b3082f728541cd935482bb038c0ed81d9115e05741f583d90365035e07180d707b205ec0ed81d9115e0fac0d9c3c511b9035e09f8083024e04bc0ae80d682f704fc041812f024e035a0aec13f010604ac08e80e3112222bc1e394c11cca235c1c086e126e5038e07181bb0e8606ca0aac1bb030e2db40cf88931122049c92840e381c602640aa813f010605ec1b08b6d02b90d8609f81d3010505ee0aa94f3159e20ba0aeca150dd6285a071c155027e) (ReplayFast.packedGroup 6 0xe940b48155062a081c16d8a83082e337a0d4c59300223edc0288295074e0e9418a82db0396368419d8d2082af053c063857d1dde055a0c0c2dd05c60b84437415f873a0de474282831db9055e2828459029e15f49a8819d018a00442c98fb70b4a008c1918d5b0e625392063c12b018e133a0aac8d309f62162095c0110046169c071cb1722e1031e0638ab481ab032c6de83351b89032e194832f1ba5031e00f8011018e010c0a7867f059219c42ad857d1dde309454180cb074e1ca40a7857d08aa00442828457150e1bdc25140cb8b4a053c2be8eef00460c8c2ad84550022141422b80cb0e522a1c25189550dde057c923870f0ff9032e2d2814f0afa3bbc01183230022007c00c89d7270e255439440a790ee13b4439409987b60c6421387df0fca1f5484e84d90b05020e1cf876e80a3014407180a70132020c512896321ea02ec095408381321c940c680a702aa4444823811d010620b4360873b02ae035404c80a702aa063482380832222047441687250d821cec0ab80bb215a048c0c08c8901961e420c0c0a7013205543929111031a411c185808282af01443af89b082ab01440dc81c512f226c420e90f502571d7c5909309156242fa04cc0a700a2026442e885b13ea26c204cc05102aa060404c88f5162a508c0418f4510163e4c89b8b070197014447b88f52846020c7a2880b1f26071442081b28133060438f80cb01063d1440685f702ae0264470812a82af07148068763016e44ec12e83268257060438f809911ba211a04cc099038a0f440ab40cb838a04ac52990470d923e44065418181c6014451281a900a2038c5128a1702aa3d144058f93226e479c50a415581c6014406a8355144903560aa805101aa23d40f188ae82ab014447b9339116103560aa80d5063d0556071815501060144538871f061602ec0c08a6909da299a0aac155115e508a1aad36713f506060e2855901124e5a053c355014e06040f180e32612224499c873708290d5684381808617047441682638d8242120f1c71f03722db486990052246020c08e90ad227630ec4164181814e038c02888f711ea2c1451240cba47642cc7dc873e814f060405380cb01c6078c4fd8a152a660f841c1901509f6285c87a8a2283c7032c0f1826314c643d447642638302078c0538a610706156c06586dd0afe03dc1ed83d109f641942788a6f010629a44f987650a063a1c529943d01820d543d18f0883c7060405380cb03c6098c46e84fb16261d7c33042638196029c185826302521cac0c680f70afe45b47fa93088617032c395818d01ee029c36e857f033e1074131916d001a3e9c191859f0e9a1612131d4cb1f4d078e0d483dd0aee151c49183d109f6511425e89f32929060606580990ece06040e383a5274d060607180cb014e02641fa89fb142e28541f389230351029e06580e3014e403404c81e30742101c0c041e38ebe403404c857f21de2c8498480c30c3e06045a28eef0ab60c2c388418187a2285a053c0cb0dba029c04c83f507f6252c1cd87670eae1e5c22240a7819606a47a288150fce029c0c080e313f6442406540a78832032c07b80e3014e0e3c0f19109039a055e3af8dd4814f3d1440a87e70aee03dc21692f909f6525405394032212288a065c05114e2032c0ab4181a9da078a09fc55b02860e840ca840302f200d471140cb80a2038c512813f101a17dc4058f9311ea23dc0c080830aee151c06584f71656091408e882d0a221b0422d919509f62cfa122d0f30d75032e028841d019619dc58a81a709f603248af8b3e836701440718a251fc2067c583818d239d060602880e3236a289209fc0511e8a13c427b8083166650f459540e38366038c09f818d00a213ec27884e9167e2ccc3318b3881c704fc07180510302101c4d84181827e038c02881b301762ccc9c7880f20ce09140418051204629c43bd81810131091602880e3027e408c53880bb16664e3c40790670dc223d447b8553030202648e2811d265e42a402094871cba2c3a0c0d0eb23c206020d9c0e3080e04fa0c0c0bb03921e742a6805114e22ccc9c7880f20ce235209fc0e3027e0264806813f013201440c089b1039206cc0714181827e026402881811e8a4e3c122418180a2038c3ce8a71026a1534407906716de2ca40f1413f80a204fc0c0826306c22d2c538436181c601441b042459666020c27d84f709d22cfc59582451671098e0c0813f04c62d2c07183af07f220543f383911ead0fe60718f4509f613c404184e90e3e0fe45378b371662061c6ed43f9a76622bc3b043af829e1d6c4584181872204fc131840107f20f4421387e5213a0ebc2a685830af2038c28181812146207a0c0c54d0b0615e438f8979030226a40c390431355100602889b1089629c41fcc13520290ebe83280828303216c42e8f450106139c3b089ae827f098c071854d00a22c5409f8135218606040f1839508564e148b48b12830304fc1d78051162a098c0c08f9310163d140d4c08303071b348434181841204d42a690c32982237c46d91210352060c0c0839102b2056c21580290092001c3b9878b0f861dfc91180cf09c6170a1d7c13f026a098c2a690c32982038c07b8b19014e078c215838100a22c54a1f8051162a238446e852f0ef64714041811d0eb1098e13183dd00a23e3c58a426387b2)) (q (ReplayFast.packedGroup 6 0x6746a5435587020d840ce81d503b6315a0acc159073a0ebc1ac8919116e12cc1f2835507670e4444b8b45070623e21aac42b282e0bac02880b910c905660ac83af073a0d6448c83b311f20d5444b917101e6139c487435586b2250c1eb81b306a90ece0ac8359030e313c567886509d2243a0acc15907020e0c1c883b3168a12f45b884fb10bd0ece0eb81db112a052c5b34159873a0ecc1fa83df0e360f44a6f8bf720ca109c81d85790fc6148c28f906707f2440c08e8159114a227c27a8b6b11390fe64a988ff09f61e4c03e43f587662db41fa87fb12a50fd68b884fb16e2139c07988788767256c1d988a916e213ec44343b387a2153404c8905029613ec44384e7223a253a1d7c35912290e76736875f0e3e453c5cb8411103a40941d783b303060e7405c82eb09ce21e21d9cecf03aa385c0ed83311d750ebe3af871f103a07640ea8df500a10e7646184bd122a22b44a943998dd2075c0ed841302960dfa1c4c9dd29c90d860ea81db06c2354a1bcd10312490dde1e890ec85eb0bd4028437583aa076c644436183aa076c19cc70f0fe10a8615089f700a10ca60ec81d503b6389c74782791d7506460c881d903aa076c1b082d7086e10bc19c8073067a0ca47134361808601440ec81d513ee37d40ea81db08660de21acc72528e50d561bb88648673010c02881d903aa076c7218ef31d4e37d41958279085e42220c8c33903b2010c02881d503220c0c4fb41918322003c00e8c86867307640ed83c50086014419c835506b20a0c13f836106520ddc1ba886501764fa21bbc4fb12290dd6021805103b207544fb8205087a38ba1b0c915008607540ed8e2127d202ec1ba4359808601440ec81d503b60d646fb828503ba0d8473c435983b207540eb8329066237e46fe8de706b20e6c47c435583b2076c1e289151cda075c1aa92b9059603941bac4fb10c90d561aa81d903b60f14021805103aa003c0eb801706020bec43288cf03ba38dc6f7835911f20dd41cc8897011e018c660435583b2076c1e2804300a207547448e1b06aa07741b0c2fb119d0ce6021805103b207540ed83d506720d841bb8e1b05020eb4805843d06f31cdc4eb437786c2010c02883d503b2076c1e281d507661ff421e8f1a86c3010c02883d503b207540ed8e891bf60cac748843d20150ce6021805107aa07640ea81db13ee0d847448dfb066e0ce40ce8ea50e6e11221b0c1d903aa0d541d98e0f04f238da1aac1d503b63ada0e5c6cb03950c7e0588050861700443e742dd9fae014214acd0d00a109763f190670fbe41647c9912106ee43e20f1c1c50361072e39a8ff50ca506ce05c8050836300449a341818ed6196a0adc82b1f8a4fb20aac0112405053e1e990130711031e0088b210dba1d7c38f855b017219d439c870d01764252053c13b07c2151c2aa40738086014471a908904fe3a62032c54d026a0f841c594c102b5008e0218051003e05fc0d8401f87aa01ca00cc20513ee11046cd401180ca116422b814f25360044032918d1ea5004603280b9029e15f400884590a0a008c00f8019014e4cf498d40a780a201949298103156901960c0814f00ca029c336888a814f01940c091ff018e004400c91d1012206cc0a78455255619b43b489471a0224f2032c181029e11549028455255606048e880a703c606cc2a684730b06203c833818123a201944978971022501960e5818100ca3d3446040658366031c008801903024744048815508aa0974032845d19663d340e6425d83c606cc0c091d1129a309448641e3839606040aa8f4d1175072e0d9818102aa072c43791ff09e2247a0e5c3e529861e7c422874b0caa133a0d9c181018e053c22a81b3111e4aac612866d23fe11cc44c9107115506ce7a68181818e060445384fb109d06060c081b30396078a103c1211239078e27880c51289072e27d81b3836611540e5854d02aa21bc7a2880f20ce1dec186885529ee218a0e5d2ab00f906ce2ab81b30396029a0d9c55702aa2ee42ab81b309ee24e20e5c0c5030106ce0aa80c70366073400880230b4e2c5c55a41b38aae154c0d984f9126d06ce06380110032155c04881b30d821bec3818cb71b8e054c41641b3818e154ca6c80c7002200642ab809108aa34b438481b3072234920d9c1b30a1a53e46e041b3996a37120c0cf2702aa0144063814f0b42115c2c981b30ca63094a488ab50caa0ad40f18181172e072a0c0c1550302078c61284fb122e0f4c7678c1f0ebe25720f1c86f09f624a20e5c18100fa213c44588690aee15241ef83d3288906ce47994a883532b3c0e641638516385a0abc1bd2491055602180110046007c00c876b184a4c6c0aa81570086309402890b31cbd055e3b5804300a21d047dc89f682ab0bec02194a90032008c00f8011184a4c6c3b580511f9208140a7845729220ad455a412b9a260142063c14f0afa3bbc2d280230646031c8ff814f0afa1164282933d018e031400885a50b4e164c7db81a902aa04ac2118b208257164c06380c500223edc00c80231fc6055c0a78051025615f4777845908ae058c3b59221088d058e54184171b9235fc13f8d9682ab053c2be8eef0b3600641d383a50de21c040aa8315040e058c40441a98b26031c06280111f6e00640118fe302ae053c095857d1dde14142cd81a90336410c38f89d7074e) (q (ReplayFast.packedGroup 6 0xdf469386cb153e080c138843906b9039e07381b086a3030431a41b183621dac54841b18ebe02e605c8aab22e2256c062d0d30252048c58b40b988321d0c06291b50ab6039c4618aa90a8e15dc36a8129024602e41d381b1117a262421c80b100a20f5c77283d90dd24d2a05cc0c501ce46d45548a5f06a2109425e80b913123d1417288150fce1b72212c3a11ed2348a1a8c0c501ce1b5452f838f025204740288fa305b20f5c0ee86d706a21f243f0842507c612f41d08e288daf0c5c36b882102861b841d0829125d2382a36bc18d1d02484c1528e0c8dab46d455485770a8e44447f08f891511039e8b880e701da005c21c90d28d9f0e3c0ee82df04ee382ca3194cf02f103160e281b913121b3c40a87e70daa031402886d714be1bbc1c093828ddf0f5c62946d78e8606e40e2898900a21b5c9c183831cd51b5e20c86d72696525a374c7250a9507861ae81e1053e1cfc3918721090a1b8e2e98712818b06e40e28989018a437a36ac1b90e8610648da8aa90aee151c36788150fce0b5c36a80510dba12f47b4934b085653c4a2246d585ae106436788150fce06e40e282770daa0c5454490d7097a1b761f194f48daf06e454446d585ae0f7c1e984290fca4274367c1b91e8a46d455446c784321b1c13d827918611b1e637827f18511b0e7ed80a305411aee9b88bb504fa23ac78f4679827e36946bb8cf104fe364233bc03d03363fd48b6406792ce281c0338a308ceb0a0c73e467380863f22187c72500860c3c90945cf833e3b9c7e785cf223107ae7e681ea827f2d946e78d7d050e3692008c011027d0916008824481070044041466d80221f62332c01124a1036e00880da88db00442364663802231821e7c011079d19860088bd68c5f004431740b5802202d232fc01128c10dae008836a8cb700446824635802218d2018c011006116e600885b88b6f00442db45b5802216d2329c011233d19460088fe68c9300447f5460780221b8a301c01119cd17be0088db08bbf00447ef45d380223d222d4c01125c9169e008907c8b4b004488945178022145a2d0c01122ad166e0088b548b2700448a9458b802246022b1c01128a515560088bf88a9700447114523802247aa28fc0112a011416008860289c700449f044d98022430226bc0112261133e008887e83cb00440f244b580224852255c0111ef5121600888e488bf00448bb445d80222e6a22dc0111f7d1166008867488af00448d04455802212d2225c0110ce5110e008911a8883004455d4439802240da219c011203510be00886ce8847004441d441580223dd2209c0111ef910460088832880f00447bf440180223d421fdc0111e9d0fe600885a8804b004401243f5802242321f5c8cb21a2484468f43b38766393c13f8eac87670a2c1418e0083a30ecc71d81d11d8d0ece1d9828505163b5a1d9ce4f0512384a1cec27b19750e269f88ebc84db09b40284379940a0e141c7839314510d061ae819d21a10cf63fe85df06820cf4723437594323c3c7fd43618ab61c4a1aac5330a723fd21a5c01122a63c4a19dc04300a20ca66ea83279b1209fc6cf419183220c9c770833b1e210c9e0c88347065a3be20c8cd711ab20cbc6b041598322056427489510323139c27784fb13cd05664a884f117a50076008876d2035005e0c8801702b222e400e917116e221ac07984e9124100760c8801702b222e400e83591136453c47d89092a7e24aa0b9c64900a1056600b819106b2242400e88fb02b224948da889b070e0ca20acc909064e06140d088fb063207540ed835502e6056449584170e36117c70e83b9068a1d3a0b9c35511f604ec484832703420c640ec81d503b60f5402881731256105c36c929d067a0d2c3e6835e82e72c8433f80b902e624821aac1a111f6242418c81d903aa075c0ed811d0242226c1aa8e2506920d84380929d1bd6387c1d3841711a2201c10b8e0886ab242419381a111f60c640ea81db02b224ac20b8d3708bd05660ed875f1de500760c88017003a0d64484401d802e064437081d703b6056445c814b0039056600b8191168a226c2a681d703b6068409a8185064e44840ac87990f3607343eb906706520e041c993d511a20d5487e86c10d9a20fc492435583aa24ac38d8f4b20890ca61938185216a3c3408e8378864f0f641f58e6d125505665a281590d9a0dd20acc0170322226c0ea81db124a27740908e31107d00862a6839120c50076207837e802f005c0a8815903aa076c3b483f50711005e0ac81910042003c00e81db002e0fe43b48327111a0d645a288b7116a0f6c18c8ef72136105a193c1590ed2075419383590766225c0dc900f236a2d141ec89131582486c832432786aa05643b481d503b60e7402883fb0652212ca4b83f50fc20c9c451432982b249342078305112a0c6419443fb80a20eac0ea9171201e0ac472f439d82b207640ea864907390fe61fa83f902b21da41ac81d503b6244c7a2880d064f17dc19343f982b20eac1e883dd0ed20fd484d81a103220fe40d081d503b6158c69d841707022d1483288a287f306444ee8b45082e3c6a1fac1590ed207540ed86cd1cb10e7617c82a087330314028435587b20f6c1ef8355201e22a21aac399211622520acc15907a20d540ea81db073a322462f8dbc873b07540ed839d033a539437e8360873b) (ReplayFast.packedGroup 6 0x5f4058816987ae06ca058c051016205f40ca83d7073207a47b281690c82193c2e98ffd0e5107a6908877282d301440be819507ae05a405881291eca3f640ce83ea82d346d41cc81290dfa1c1c0b48290832b014405884bd0e4a05f48da80b9222210741eb80bf0aaa06540f486fd0e0e05ac148cf6528ea129439441e98162156c05c817903d23d9414f8d3883d312f436286ed0e160e0c387831729960c8c5568c6513f244b42748bde832b02fc8d488e306d602341c18317155a2f642768bce82fb01448da80b902fa02c425e83e10706038a0bec55b236a02e40d0934b01c60e040be819512b62f845ce81550a8e15dc7a288ad13f2511440584bd05ca13a40a186e115ee2f7ca518c41225a0e645e784ed1af1065605c81a1269605f48da80e30702156c259842905ae06541d78b990a8e15dc8248f4520fe195440584bd0ac2050c37080c902aa273427482e5172a2b4418f94a303f2310416781ab04de10cc21281e0832b46d436b910682fb46d407183810ab605f4259842905be0b640ca895300fa078c57a41958a8e15dc83f9107097a273495f8ad082fb46d44ad8be10a8e15dc772815513f1038e213906509662f82028c55b002e065402880e3171a050c1d090030d8a1b2c331883f02fa06be1eb83d516fd05f664f8ca10e7a3f5420040e3a36a12f4071817d17322e742a3857707c602ec1cc89cd07ae3b920bec4bd01c60e0c8da83d107b605f48328be082fb038c37584bc81c712f48da817c80a306548da805101c612f40d7817d97762edc5bf831902fa0c8490f41af832a014407184bd236a11cc35f81e917322e3c2a3907f1512061c0d784f1139907a60ca805101c612f48da86eb0d7d038e00b855b171a050c80186cb0cc61cf2028c195002e46d423c862f025213fc0718bd90d7e13b40a183a120061b841bd8291179e184c0f4805105562152071c62f023a06548da84730e122e643cc80e315111e662a3907f1cb620b2384c1950c5e13fc23c91b508e60f7c1e8910701c62a842768a9b0e12105c4108ef68e130e848e0935314bd038e0918129002e038a35fc4bd17c22f645ce88ad09e22aac5b889f88c5f065423c86bf0c5e2e7235fd0d3032a46d423986bf1542441c5c746bf832a434c9a58479236a11cc00b86bf17322a242a384ed09662e2483f84bd00a247047e18ad08d7f065423c862f87a2004a23cd1b508e62eec5bf8bad08f2434c8838a9088f346d45db80170ab6047427f84ed0d7e2e9441686c10c5e1e5472c4195a36a06545dd8bb708f2151c2bb84bd217641fc5484195832a19861eb8012832b42fc3629341002e1f6c1fd8f550e5242fc3629341002e0fec3ed91b5032913fe7ee882b171911e685f86cb031a249c0a183a10cd905f65bf84bd124e0c7c1cc8bad01da2a4409d86d90aee151c27f91370f321e6c9d1880108f205f2076d17121a603b421c40518cc2014213bc2770e1107860f080508cef09dc33b485f84ee4c5242ec2772631173e13b85ce82bb09dc0ae41cb84ee072a0e9c27703a50bde17b805090b72e44028462f8c5e014205ac0b500a1010e021805090b309dc8c5485584ee397a1b5c36b00a1002613b8008909f09dc547403184ee00c2423ceb500a1210e44280508c0f181c02848419e6a014241fd25b00a120ee13b9324906f09dc991483384ee49d2417c2771d0d02ae13b80aa85b709dc16d481f84ee4f7240ec27728c5204613b952e901309dc80447fd84ee466a3fdc27728e11fc613b95028fc709dc7f947e1a32e01423edcb4900a11f6613b8fb48faf09dc9f345238a4601423e7c27729251f3613b90ac8f9309dc91647a384ee4e323cbc27728b91e5613b93ee8f2309dc922477f84ee4fa23bdc27727751dce90680508edf09dc9bf476d84ee4c3a3b3c2771f5d1d8e13b928c8ec309dc917475b84ee47ea3acc27722b11d5e13b8fa08e9f09dc58e442384ee108a3a6c2771f391ce613b8f968e573dac02843fb87f60142320c64100a10a7e14f80508e3309dc7db42938526014214cc29900a10a7614e8050852f0a5c02840bf817e0142147c28f00a109be13780508e2709dc7e741e784ee079a17cc2f900a1192e325805084eb09dc13a464f8c9e0142356d49d00a119861d09003171a1ab42e086c50cc116862d092788e23440c03e40bd817a0142384d323268242fc93a92450c4a1c0e2e383f88de30bec33946ef808601441ea80128c5f193c31746e9962e16da36ed41d00a11b5641b80508d9f3da4028466581c20c560dd8b1f0cc9065635685ff24c502c63af876b01ce06c439286e10742050c2ad80b1033a06540bc80350806080c2a540b1816246d43928635062a01f42748bdb0afa0f9488884250142100c60840b18e4a18d41d086cf22222a8c21280b121591b3e2ad8143168a0e840c686e1033a05e462e86cb0cd918d61d08b4502a90c564fc8bbb0742050c2ad90d7283a2bdc18a86cf00a110960918129236a005c0d08439084a4d2c31a84b30daa2e6403e9107204e1b5e1cc84728dab15dc8248f45220e195440589cd0ac213a40649279172918d65f089f9173a15dc274818507a22f7c8418427071e20c457b4425802e10e437083a10286080e20193ca83631dac00b855b01ce46d43af8bb7177615dc88391c916fe12f40c6872502860e8437084030cda)))) (q (q (ReplayFast.packedGroup 6 0x1a9c141827f1c891a9e6fe828b1d5119e66cd86790d4e0ca2434ccaf04fe32b2431d1450c1a155c81a803b1de22e04a2745f990d221bc2fc866b10c60a6a434c6c50d9621a460d917e8c8742fc3a081730c862202449d0b302bd22461d0859e90df1cec4378740911f0f8c21587df0fca416484e922720a522366ea8de3051636222f7c2bb0541167e2ad87690bbe54f42c7859f10d1148e3b481730e821cf436586c50e4617bc29142fb955e0bea445d4c7267a02b41d74885815a49dc15048818fb2215243fc76f027d21e60dd8877802e02bc05b80e181c216da439c19f007a1dea42dc6252a29059638f875f02c91b8e433885310c24abc43d46df801244f20d8c68903610a462c7829085371b7c14d44138732216a1fac0170dc5053e1ed814e830300b40c04203829a080a186c5490619036e0dd80da863b090449f40818806514420983c90e5e0c741fc4075838a020403a841507ea067a0edc1db0d720fe237bc4150ae90dae05f836a8ca3096437b45398a721942437c7210b4921a62d284430e791eae6698cbc881b002c007800d08191c263848ce0896b12d43d5486580be0092431c5e11ebd20be1eb8821a66e28223e3c7c7104237e41458e94904309fc1418e2e900320046148c37051230c2400c801050a0a2c63e480199320a1c63747dba3ba086464c828118611e663a793508e971e643ed874b19791f6e143828919811e666728cc7050a33da3a5c28b19b91c2e1428e4a8e130a1466141e98b9607a2377c719277a07a236dc61d013a09aa36bc02d03611afe02585e728a90e1e25e8387028919d65f38be50ae9198e63b943a8c5f31e463d85748b8b0934a71409987a202621b0c6e106c116c602691548a8b513438581788a330e9c1b044ff82962df225ac0b30969100620082d0896313c47ca446b88f211aca50447989e213bc4ec446b88ca522481c8bac88cb10a481589d888bf117c27d84f71535117e4c084f5131110a627d84e713a910969d18bac880f12f427a8a7688030d9c16743fb8d4e1a9480143ef823600921d7c7251a4d0e163158274860f0c1c1c28ed104f63aa21c2c2890ce90c1e78b8e9b04fa3b0a17dc1930812484a148c5970962117a0f4c5c50d5d0786a7f84c4836316c424585d5291906062d8848f1be505160a28a510ebe1c7c452816588b21cea0a2c1b10302051450081e9147205946b641b183d228e41eb81b1036625ca0d8c1b1028a07a407b81cc830328d40a28a01226a19a425e880b1e8a06020d8c1b1148e05145008579220e28d4392911102ca12f483f85450a8e4a2c52681b30d9a20bc3d18c88836306c40a28a01095e15f40f08181149a12f42819135267a28d20f0c145140207a451c857720923d148838655101628d42b0818d0e4a032485e41b1949613a405d8972828b078451a914103c228d40c38409036205140a5829104da3fe2148c1e9147206c40a584bd07c625cc1eb81e914720b7c0f08a3508521f940e9909d1e6506c60f08a35081225cc8b380f3036107860f48a39052206ec4b986eb03c212f2148cd6703d21bac51c41e983d21dac3778a3483d3010c452818d03d20e5c3b581c9217e4d044d386cb2a2a20cc3129317080e0fbc3ad41e9895a280420e839682cb0604285874302c9016602c802483c32b3c0d8c4e9149506063a18051149a1d0c0288181036201cc50041818e8601440d88181140106c63a18051030e22940cad103024e04bc2d441818a061d0c0288017030228d4883857909d2291c27b8a4b148215f423d855108d61eac87884651eda128c7e9804f09690606392874300a21b7449a8a3902fb12cc1f283d728850596392818d00e603dc0d0805108060f24693831b1d16073420e876b120642fc06cd3f3268101ce039816501b205f44ec8bb7017615dc0908bad105a449c27686c107262e947c18ada82fb0e444a48be100fa038e25983e502d2109a06cc16501b201cc00b8051147229444b984b307ca1b840d980b7015e0f5c7e180e314220e0422d416581b21c94039805102ca28e4528897309660f9405d9103025e04cc5088fc30db9059606c807302ca276405d8bad220615e408e812f224e04cc1c98ada82cb03641c8816513f202ec5ec91030af20474893416587221c9425983e5084e0f5c36e40d980e60684028934b02ca03645bf8a3507220c1a06cc05100e605940d0934b002e03645a5879f29862eec4ec9107108a15e43a591030d9a2eb432a8127025e40742d0947681b30144039816503424d2c00b8a3914a225cc1e884b3220e051c2138579062e0e041c78a4722061b845088b6b025e303c6dc853f0956036480f416582ca05f45289073149905f65a58bbb20e62eda0b2cb7f1732252451a407380a201cc49a8165039205f45cc88ef146905f602183d50392458a0b2c9f900fa02c683989cc80e7014449a8165039225cc03e8121105a1dac835405180a2071c1cb876b074a14640c08447097a0c8416b83a50ed6010c17d82a50ce6433403983d5070a2b42028c0b103620142058c01702fa0f5c05840b98db61b7c22183fb0e7d02c605c817d016206849a581690ab646d41e88b9d17322734259904929e23d1427491c9085619544058b95097a0b5c172856102860e843708ad10192303c0fc8831063e31041678439035609bc21981e08163) (ReplayFast.packedGroup 6 0x7c1ca838b131d0c2e19c8d5285f70ccc1988bf28327095c38a40678326019a0d2c01708b1068e315861f0541064e9ac929512ad055e0c384cf033d007e00f82fb12e9007e0ab895f1096064c4b4801f0ed6068c189807d0aee441c4b39341083a002a0d1c19312d2055c4af801f0ed60cec21883a3073619cc4b0896503ba0fb4724401f832625a400f839712cd007e0ab895f030a064c4b4833b0ed60fdc00f89648327055c4af833b07ae106479d81cd05c237543b4814482af0cec1858967095a25a40c9814502ae0b844b286d907c6068c82c81d30e9201f42ae854707ae51120c9c30b12ce064c0d29213095a25a42c0833b0ed242fc1ba83d701e6327c44541a5834a0c2e42583cd061625a21e6c33b07be0f4c1e6807d0aee151c7c0944512ca0b6485343cd90963bc40a281570dd6259219dc84b0a4605141cc928885f7212c0b241c1905a01f20d2c40912cd068e4058f4509de13d403e896d16d625aa0abcacf09ce25ba0a7c04f004903ae2b68823082902d608e8710804703ac4448023016a113c0ab807d0aee151c0a7907f10c1055e8da80b4829f1b841d081430ab615dc2a38f45101a17dc287905d0a2102d605a888901d721240b240b5909a053c43d80b5019203ac9c7887522be3db40ab40eb909a053c43d8023078e2184405866910ce100c0c681a10e4a0ebc39580eb083a54e482140eb831a21cc0e6876b01b3002c9a040b5829e21ec2be8023078e21842808451016a03ac36981a31016158433481a510da219c1ec839b23ee0e5c597876b075e107406c898c834721249c78f4510ea01f4271851702af21c427a888281d704d42a687750dce211440587470aba40f205ac14f10f6008c2a688490a02114432a80b510164e3c7a2887500fa468c5c980eb0b15053e01181350a9a1144280814f0dce19a4433815701920f1c43081a30e8a195432b90c3110650b4421885709c221c48f9886d072a241a0a7c14f09c221c20d1c023078e21847b7886d09ce47dc441415780461534280845108a61384438814f0fea02d4265414f804604d42a688490f1e202c9c78f4510ea068c03e40b5826a3e4c37387452975008e05a887b0046139c4414023804643844294023804621b405a887b109214042288889029e21342a6815710ce240443086e109ce220c28b894d00f9055e429815700fa074c36a4157829e21342a6844f0aee3e320a7c85322e2222405a887b09ce220c0dc802310da212422a885702ae21840a7901110cd053e0a7852282af3d0c7f0905f29f5008e429907b05f62224426879d10c207040118866816b214c0c380b502ae21b217dc54d0f3a21842808451095a41ec4338901111102d64298751098e214c44480b505f62d7c42642fb8a9a14042288acf10c21b64480838b026e149443387d305f502d61ef83e30dc5011e2118047079a0cec28188350ad61be441f404788460cec281883503aa14242938047016a24443d740478676011c281883503aa1d5c2848527016624440124423867653fc28188350ad61ab21e6d4ff06750f2e11c8766873b0c7c01243238ada15ac283850907960f342028322867700fc29885270676129c3099484867714c4293924709410ca61f88d26860330f461f857482f70d7408a89d68017002c180817a864f129423b8c2108fe11720bdc32902f6002c21e8013007a4f2421d90b3064e010a194c17b001610f421d8043222233c485983288017002c0ce80430ed611240098c7f110109de3d582850675002e0bd8043073a076467880a32222497421f936b04ee0e6c00543b3987a0a14641439da166010c1ce817b087e37d21cec04321663c1a19dc39d197905ee859817b084631fc3b58df5008505ee021842306760ecc21b8791002e20cc39d84430b9610dc0bd44238766010c19d8833002e1dac39d84470886067462a433b8ed60cec8f88cf0867742cc1d9835d033a0cea1d9c0430b8e1cdc39a87fb089a54ec22281bd033231fc1d9889f0e1e22d4211470f8f9e141c60d4423913e010c2e387370e6a1feca9d844d0332111463f87cf033a1a14a138423001a00fc35c80131d021c3a44fc7370ff6111463f8043089a06f40cc953b0f9e171c39a83b3113e22d4a13803f1be922d68598c26913f14cc29885070d8e169493f8ee6876700243fe83b3113e4b4c42c857d007e1b1c2ba47fb8e6a1cdc02187fb021a06643e7830304ee42cc1d988b50aea086610c8c9e8e1f3d643874219843209fc61e47fb8b8e010c3fd83032a291fee39b84470b8e010c3fd863b060222de158889e916b15f40ac41e1a77a0782458c199236d22be7e39515115b1ccc7fa48ab9afa374444c8dca912f225c6e648a9983230041458c0c86a3005c1a848a78946095c25048a58872156c45e48a39a0633d41418cd88daf1a2436b489f82b23e1439440f1890603c4268489b9046023a432c7d70ae91fb629a85310a12219202fc52b0a5e017a3d3cd7b1b860a2c6de46a78d4e1fb21d8c3b10f4e0a2c44d489d99760a0c663489b97560ec244cc033044e06c244bcd9904fe3b9c6c148959d263c0413f8ee71c591ed67578f2b04fe394a1d9c623177e171ca8a430f87661ed2005c00d001618ec0c693a51ff60c3a449c01b001a4daa440c881050a09ec8598d749103364413f90b31aed21be4498df48d4f)) (q (ReplayFast.packedGroup 6 0x351413d8d4e88171a4c5a344079d923c943458f2a87ab3b341ea8eda87f73b34144827b1d610fde35d8f2c87ab0a0c74143d398320a2460643c18d1e1a5476443b799e20f0c7fa434f8e6615d2055c5730ace15b41e080aa83230d341a78e3c81b303640c8439b9746048451b436180724ef2113c55329b9049e09394be843733bc113821a86930514175801e867f153404c432d87420d8217cc9590645080e5bf953f1775036606c827d1a7d072e12983228327012c247802d272201b208bc6a904aa4d7a06cc32d1991016688685b500b216e2061c00906160304059835d0186142405d839901b20f4c19181cb06464094004818d0616045ca41850906ba1ae40cf80170326163c2e386090b9a1a0410282a7054a28641fb81cd296a0e6c20e8406832714e432985290b02064c67941cb831a165c57793410a52072a06cc081016603040c6800907e20ffc397819d06160d74061850900264d040e58bf5067e0d2461740c3802e00947fd86e10405020606c818d002e0204185835d0d72030c44983231ff64c4420192f10a821cbc57783f88187020408691108103063400b819d007a02040aa83e9076e485a040c18d00120c8c43982f910661e4406183e901021d6a1e9c3d507e20f4c1ff43d5895e02cc05d80170afa0c8c1ea819d114a54e499e43d5831a005c1ea93410a5614fc2988c550c910f5625793412922488415483ae87a712bc0cc84350e4a497a1cdca7f07a611aa1a3c0a30e9e1f5c9a8432f83320f243cc432d865e0d1c1968eb8865f35441978d48870b0c8c28c81cc86ff048400f41258da21b2409283f88597013c02982cb070a0b4a191c00926bd0c1e2ad83a715dd0c165418417060d0b8e17182e100190c0e17382e90019056e7b2815a85ff07540ec82a085f3366c17a42719b92375c1458d7e825b04b45d984f9174103b6006886b02c90036076800d00fa21ac77894a081db003403e886b1de22dac6a089d8803746d403e400d801a151c2bb886b0036270c076801188060ebc13887250dc20e841018439002106d652992a308da521a076c00d01da270c2a389db0aee26d485d907f12fd03b600685470aee006e4ed91071f0225fca7989b4801b003407689c3003e07342bb81b513b2006c38f875f11421cec4da86c1026e3dc200dc577003e15244ed8f81003506d600f876920621b040048642801b03b44e1850b10d615dc0da89d909ae276c883897f030e003474541b58aee03b44358683036a1c7c3af873b0d961b142d38464836b270c43589db220e25fc00682f90dd202cc81c41a98812055a076c01f0a9215dc2c1880d0bee03b44ec801f02421c940c6850b03523b5474591112a721b0408a8f651d0242cc14b8c2d0ced06a600f8f45101e419c186801b936a139c00d40ed8ed2531c85f89d30d82489200dc1a913a900368c4800d0036270c43589b5036a276c076953f003d0be60c39530811f4c0404740638fde10b44f2806314850b5668c84bb1a2d002617f82f9102e002214dc1870b51077620593d0831700fc42c41778f6a0dd4141828b1c0900263b48008801f31149758d628013062c00783fb0011003e1cd818b202e002618282f906061da400781cd111a0c0c182800f039a0be40048cf102ee06344394177801205dc15186a50ed20c0c182800f039a12e42618ddd1bbe32dc7e08d8e82ef1a9418282f905fe0f52004c69b03160c0c182800f039a0be417f82d700124c843f882d5080619e2004c00909861a943b48303060a003c0e68dd505f221a425281dc80130bfc18182f9060a1da400781cd0d4a05dc6ea87cf00121b7c43481dd094a11bc61080410a6e11f420a84430fc5077618282f906060bfc4174177912e375432285c90dbe21a42528491289610c2007c18b030e0be40a581dd0ed208142c0814b081e0c0c18281dd02ee003c8c382ff05f21fc415a82ad159e1da435286e106fe0c8c7e3843d0e1a0a6c2ab843f0d7a0fe42d5903f07ae3cc473a8f29032e33f221fcfc71fea1612191c323188110f62c08fc70c8e265a007c09f0ed20c1417c800f190e081221bc7250fad10c66998ade84ff1fcc44e828b04fe336a216c7ef142601a400f418b83161da42c685910b2a16942c7860288473d9439f8a83082e1c8c42e86a687ef392478d828b1e6d0fa690982a51d010f5636f84c300a90e6e10282f883bb0a94153817683170c0c17f818b07520be4389801707360f5418282f905fe201c3b48ef11c8607741f483f7133e096c3aa897687ef1da417f82d709e213dc6ea842d02d61f9467e909d01f63d1468e81131e822b8a1f4cef1100e0c1418182ff157e2b744c98ad920b60fa21eac01706060bfc0c583a91de2201c17c83d507ae0c143aa83e9136a25fc4ed91c900f90fa63b484f109d20fa45d488631dbd0fa682b8b8116f50e6e1c0818a86eb1ffc3da418b802e0be417f83750ed220441cd818b0f8d0e8e9a0885e873723c436286cb18360bfc17c83750ed20e8c403830506061a9431d85a522e6177c282865b1e1217a41eb82a305560ebc1cd43d387c60f844c584e9154d0f360e687a68747191c82b8741279a20dc3e3439b89620e6c5a78baf07d22de21cdc097104233b21bac30305fe167c1bc433b8aee297219cc4f7295508c60908bd48437086c1188cb8866306dc76c84fe8627) (q (ReplayFast.packedGroup 6 0x101c7928ec900b603dc045823503f233dc78184bd00e301c42fa838b1c290bce0698f2b1d92128c68c80f705264b54750421d84723bea069c0d31ce6087431b8f251d92034c739821d1b9e042467b822f00b60b1478b869509220bcc20f8f03046a2b9421a81b285e73c946e7810919ee12447648695045e072402d80f70a022b6a10ec0d30bde39ca069cdcf0366034c2ed821d0542068c42e80a3057e06440c683c883233cb40c882bb833a35a210ed51d01a506060848cf700b607140ce883d0289034e2518d191d9203dc7928a4f0bae085c3d98fcd100a1efc06982a11b9e042467b8fa909221a546b485f105e21d8426b41199d923c9410b84e305e1034e6e78f2501a6042467b40d39d92128c68c8a4f0f66201410b85d701ee3ea434a84911ad247342f88e3d0b5e4ff4796405b88621bfc67b805b1e3e12340168181062203dc2518d190232034c797411999ee012416b8f1f091a00b43418f25094a1abc1179223058a0aec337877d1e2e3a845738787013a12b41f280cc81a70124341869d1e56132410e92230efa1e0c3c388030f8a034c0f9865d05e6027412d841f08b23a8202ec22f04423c943b38e3c80b700242478f2500821bfc67b818103ae0c44764822f0232016c35a86af0ed60b1c2f19305058a0aec3378ff706ca3c5c20883c5075a295a02dc6ff091e060405d80f700ba016c67b8c9b085d046637f8cf7091e060418880bb01ee326464d811900ba016c217c17b1c7a1144150417b9f6620d40618fec8233046498286ae823301040eb8fcb0542028c01284ab02f63de4a4383710616154408c86af0bca10ba247c60d09fd087611582211e0638f441d82932a0e3a820c0ce730996060410a821d1d9212c479241818622123c0c08489091a3c7c27f84911e4913fe05d9524891f00b401584fe8303012c188868301ee01b43c28805091e3c940c0926709ff3c7c7e58e3c891f123c258c6a91e5d123e07b8ec90d7e12c2188c3110c1e3c92188c6ff062109061208e72862317ac188848f054238f407b845119ed123e0d9848f09971bfc67b448f89963c9434180f709fe3c7c0c0848f1ce513fe27f84cb062202ec34180f71f661224280cf251d92082417993810f85123e01684cb1e4a123c27f83111d92082434180f70d5e12b41638d1889ff132c1888ec90d0603dc2718e73046a3c0c20f8f17058a1aba271cf25030253fc78f44d78b5e3cb2265c3111d92082405d80f70c221db411c952519ee39cc78f804b005a3cbc34e8f2b28aa12342f344b19e561a7479744ad85e64b2c91144a38206373a236c06b0efa1e0c7e6878710061f1456980d10cba0bcc73983e508b30adc78b445180561a0c79286af092216cc6f9845088af39cc7de945488ab084c1ab8a0e88a70ae47394451857639ca226c5370afa28b45de41898b8e0624226844f81ba5452226c7350ec213040ce842c8893309c3638676831306243b0873703b237d20c4c1890ec21cdc6fa41898312189421941898e6e19ac8bf40dd8c7e188c30f863b089246c40ac863b0c8218fc311861f089246c42c787d9089a1894783863b0c8218fc31184490b1e1f642d1844f0312066c2cd80b70c4202bc22380dd2206513c938444f8c76190431f86230c3e11248d8858f0fb211342d187172a7202dc31080af088e18948e5819f1f8e309c08584a31ef2037439d444d8c4a06640ac810d0d8e3452224c63f0b4618ec30f86210c461124414844d016e1ca2226cbbd0b421ca2224c57d177903760d980bb0e6e188c3bf87910216043405780b7064e1c1c382844726da158c09380dd21fd111e29b88291fdd11165158b4d14ee25245ae443d807e1dbc06ad49b1ec901de01f8fa5041253fca8e949b216607548db80a3087a37346e58dcf00ee12ec01284450b8a34ac06a81151b65111607b810f19620b0415c81930dae363221ec03f0e3246dc051876f2166526c21e85911f4a07542238077004a0cd41a68da1088a3482223c03f0e3246dc051876f2166526c21e85911f4a07541448077004a0cd41a68db71a52111618d8f3c887b374c6f082891b5910d63ab84a48793170401881db079110c60048ec888370e941d3832287a7002436143cd868e04fa1bfc37f00f9086e10d8cef079a333465f43cd84522ae20a7c035013e053a1dfc10b064506de2c08187125a06da1a8c145097a080c1f183db1739030e296867a8103030c040428b9a9e35341458d2e85db1b8404142cb840a010a138c035014609c40cf818d0ed60b2c1528cf110fd0b2e01a80a3033e06340ec845705960c8c12482531a3d09c642784b90ed60d4419182a90492094c12b82711826130c1768c1d182e302460a8899180109c6051803503b21dac0cd8351054a0d2c191825704a60924154884f079a09c400484371152300c25c87e308d6106c4558dcc877b1d3c432435186a20efc603813f0ec20d441df819b07a6028c8c983bd10c90efe42784c119e20efc859842da56e4f946008c05050a30321a8c0350146066c0ec8351004a142408a842d0862484c67844318146301c21b93e486a3213c1a887370982130c0cd8733239642848a64351827e1e541a843d387a630121a8c0a305961d847b240d181a20014069407b80f60d421fcc6c90da20fe2216cbd10e9d0fee14482831a790f561fd83d484f7) (ReplayFast.packedGroup 6 0x123435f4029800a016c0698005000e00a40378cf704963d1c271402980de33dc002805d000e016c07d8d191b9e022c0ce8323054e35a41238ea100523c0c025c153009501be002800700b601ba002c00705323b241498ea10c3a1a3402e865500b6001467b809b1e4a1abc2ea80d1046e39cc0f595050f7e20643ee82f11eb613942fa40d187323c6204dc00704a2026a002c00705323b241498ea10d1a017407f92bb05e2000c00287c30f7e1e040f5806d1ce6124431b8f2480f7010c01c81d5013e062c03d948925860ff40de834a80f744ac8be81c700f5023e0038a4f0f66201452487c91e5901be12480d280bb001c02e820900b603e202ec209000e3b240378cf7045e01747928293108101be003803f1d92082432a805b00de118c73982171e4a0604047406f800e08240378817052501be0688f0302e2082402d8007007e52c4764806f0caa326464d81071e4a085c739805308024ffa083c0d11e06016c003803f1932326c32840d1800e00fc764806f0412195402d8c99193608b411582131e4a33dc739818108c64bfc9ce82d10ab2050c24b83730a8501be003806f19ee082402d80d11d9203e6069829881a308241178d5d1e4901be003820900de3b2404f81d5029e034404d8f2481a3016c1048039279e04f402780930ab2326464d822d042e3c0c73982c302d64ffc930836908f64b0a04dcd5d000d01be04583bf053101ae0b58f0280774d441e18346805f010442c4007800e38f432a805b00d633dc027806f013603e4045898704a603440e58d691e4a28cc01785b30baa44a43d488050be21224245809300763c7a07cc00700d633dc03780f90482001c0358cf700de195404d8ec90d1a0a840888e3d1e4a16cc17f814f006a027c027805b1932326c083917d091227ac9b58415097252241de82bd00024b0c78f84cf221a0f0c3f1411184b203e60839000813738f404d8ec90542082c229409b9c7a034479282110135034602d8c99193600d4328409b855a39ca037c00700d633dc7818e3d26760d0c00b8d69022a053a035c0071c7a326464d809b1d9201ac06882ad00de39cc78185d901f216f42dd8f1f1e5a4cec1a186b91ad220ac7bc84751e7a045402285150932124c1b7813117624fe207cc99b06ae209a068c6551e4a28cc2d9910a80df01ac04d8ec9000e38f41568e7300de0a9c750406f841e07ac3d092bd0b761c04796406b81363b2400380d1054e38f400382ad1ce6083c015805b1d42012c08c8f0304aa034a025d2ed0f621e0c30e804b00de01ac27284f9006d034604d8ec91c7a016c79285b301160c8c0cb8e7304763c0c1a18110813701840038e3d0caa016c16b80ff0d1a0884150809b0d5e097c4ce409b800e0b5c150845301a2001c16b809f054238f411080ff0056326464d86bf091a026c78f84bf1b9e10dc9a840d185ae0a8471e82210d1a03fc00382b908ad001e71e8d19000e3b2415080d119ee00ac11084c90d1a02942e187c30f7e1e944018e0325790296764868d1a3203e405186551932326c0e481191e06029473986bf0e4e124424686171e4a3c7c13a809b097e2aca052cec90d1a346426480f90caa016c64c8c9b039e135426991a3090615bc2b88873056e0cbc3f183651e3e26f40528f24839f27c4639899883931a3426480f9009211b208cc153022335a40ce8dce81a3034401a80070caa016c35789ef1a32001c76480fd0caa38f415080d10d5e04448d1805b0992014c739820b0c1e2662088c68300b6213c08880531c8239ca088c03500b627ba068c0071d92346432a805b01fa132434689f11f0a468c3944007800e33dc068828f1d4234647c387bd0fba499479287b90eee00d471e805b1932326c797811125fe4e7c9908143093e1bca088cd191ce62b4c106821c81a319540038cf70116346471e83bf041208f412b8a331ce63c9402685b328fd001e0308006804713240f940079a32022c67b80fb1c7a00ac68c804900b604641918209000e1324024805b054639cc56987b10f061e3403580d102a206840e68dce800f346475084c9013a082402d80231c7a00ac02481cf0b62033c739878b0f1208ec00387b71e06044436d933b1caa0eac7ac4119851e3a84264950681a70c8c045c76b1e5d016e41280d31e563b24346808b0542034c7958ec90946346402d81190dfe33dc10a810f09920724179824317663e148d1809b17490bce0458119042a38f437f8cf7005608240698f2b1d9203dc73986bf0176026a121c2b7048641d210ac08b1c7a046437f8cf7005608240698f2b1d92128c68c8f250b6612442384119811638f40698f2b1d92128c68c805b02323c9411184c915e63e148d18ae509da2bb208cc0d302321bfc67b8f2b0946346402d84c915e63e148d1809b15c904660458e3d1d920884265408b9d92022c7398119042a085c67b92471e49046676480d31e561a3408c41818ece0a4a08cc4a31a32034c7958ad30bb23b2407b87e91f9a1efc37f811910763c0c0c08dce823333dc07b8118843b1c1c781408b9d920874792808b045e132a045c0d3043a101c79284a31a323b24795805b01ee0bcc045831119ee029478f8757046a07e47818071897a1244038431180b608dc572875709163c7a045c0d3043a101c79584a31a32016c7c2808b09922bca045c48901a6))))) (q (q (q (ReplayFast.packedGroup 6 0x64a628323002e0514038934b0d4e0ac41598417076205dc0ff84c9096a2ecc5ca8a8b154901c63928d271eca100c37e83870f8d01be15086890d1e05dc00082b307ae1a9c00684eb075e17ea02ec3990032013402e80510d1e00041eb94a080bb07346cd404f890219f200cc39900320e6402787250e662154027805d0e4a1cd4035c7212371017602785730e4a1cd4390843b0402067a027d35b07321304027876b00b7159c9948300809f0ca41cc84c11052013c3b5873b00b63d64185821927c9016e21d805b27ca0e94a9c405b9eb21daca72404f89820e643639351236d01361cc880705421b1c2bf871f11623fd201fc01702c900e61b3836d061500160038df519e2327400280290d6619c401c403b833a00ec6ad4039815a4cf2003cdf519e218940ec86aa800b192c6fa8cf10982327400286450c7a076400340058c9637d464e8029000a02ac1db40078bfa001a014c3b3193d001e0c684d8800b1d8c72c818929c9000e94c8ec7041638ea000c08b1b9e000c02d80ed1e5e1d7c01c80051d920b8416c800705fe3cbc00180011e56016c64c8c9b0052007c073869d0ce206e44bb898509c2136c4c089830ab202340598911081a4084252843908d21054a12815d023653fc9ec8422805300e40028ec91e5e016c0148769253d00a60008f2b1932326c02d8151039a061c3138039000a3b2417082ff1e5e250c014912505b500a616c800300023cac02d869d0ce219ac792802907a61cfc22185d11e3e49b496083911e0608d41268e73032633da014c6c107f200a40e0400780023cac797805b034207340038f170ea600e40028ec905c6014434e8f2500060b2416282bf1a3239cc750809d033a35a401f83531f52293c20b8cf70f5a1ecc1d5816b0f6e20141358f030b0e099a01fc0011e56001c78b82c91a320afc750809d00720014764805b00063cbc3a9800d058a39cc02682d903de1ec43c680cf098e06840ce8d69039a1a747928fa919ee00fc4c78417011a136c20e8b58807f05840b580011e5619ac15f819d05420b14001805b080600fc29e848706f64a8c3a683f700f900fe0b58f0302da00047958c99193618a41b786e51dda186c9ab400780b606840e680051d9200e4797800300023cac027803f000e017420f83e51e0619bc30a816b02de267ca1289c080bb1d94006404f80b6000c1f080ec807f0b6c02e82e107ca39dc4fc400580723cbc00180011e56016c19182b31e2e0aa400281a1039a068401f805d009e44249e8936480bb2a4c006403f87ce0fb41f089c303ba276a002c0011e56016c15a8d1905523a8404e82af1ce601341918209000647e406685d70f163c943bb8117000900e600180011e56016c01f81a100723b2415982b5055e0aa478b8d191ce63a84026809d019a1e2c3c487770f6e204c907858903ee0f6c0764039807e06e401c82091e5e0e6402e8f250df201ac67b822b043901ae796800300b6025c9528f1f117e01f428682ba80bb016c111822f042e0172003c0011e56016c350869d1d923c9411782170446001c02eccf71ce6118c71e403f80723cbc0008f2b00b6073401f86a10d3a3b240038f24807f016c0e6803900060004795803f001a01441738ec905660aa478b804f875e003a01fc39900023cac02d867f02b100e602d8039039a0e6401f87291e32056430989e0807f1da479740398372000c02d819d1ad2440c1bf402987f215a2013c72902b21bd49fa4007845e08b40358cf6800b2b2c781400389f6000479580031d9203f468c80ff19ee373c164804f00b600144d682c10541001678180031d92373c79780fd1a320bfc07f8cf701160004795805b1932326c78b841f000a1a74792822d0ce20ce416384891ce60d5c2eb81f10f6620142fa40058332189c0278465294211e42668bad098a4d4425a92a90936119c39883f48007022c0018cf700023cac15a80fb1a31000e7978dcf000639cc002829900023cac1548ea1056a0acc68c8f17000e1bf40c840079c7a3c0c10683571f7639541a1933b075620ac6b4400580023cac0018e7300b60c8c15981cb056a082412482571e2e3c0c68c8e3d1e4a0d5c02685b30bae07d43d98805000a13e42f940059e4a16cc73987711e05000e00082af1e55000602d8007000a00040018029004d000e0008005000e016c00180298466034a001c02900063b22014c001000a001c32a83cb0d5d000e346800100ba001c02d899d046e08d411c81f919ee3c0c0388f248003001402e80071ce600a4764868d0002009c01c8cf7118e000c78b841f1e06093c2714003800639cc0148ec90d1a009c02e803919ee231c20c8005000e195402d82bd1d4219643a1803f1b9e01440fe403f807e1bba001c03919ee39cc01480271d921a34002805d1a321c9c8b2861d0006029475040399ce600a40008ec9000a001c01c876d049a3c94781806f011e346203dc41f08a901be0278655000a001c3b686af0072009c764868d00b6027c0c5807b13b2107c78b8dcf035a03d425781e0804f3b2400280070caa016c07e80ff05be346467b876d00f61abc235400180523b24346800500ba001c02d87571e3e009c07e80ff1a3233dc389818b22561d9c2d584b9091200047924027800e00143ab8f1f00523b24346805d0caa016c4ce86af03d21db40f38cf7004e) (ReplayFast.packedGroup 6 0x1d417081e51e863d7477a80690702223a094c09f0252048c37440ef89ce052a054c18d080a484c18d87250b0235ac0d6862d1e1e02a41ac8acf096e0a6a074d17101de434c0748438837b1d8409f40bf817e0e720d7c2df05c2278a0bec1c500ea3d0a0a5c17d152e24c40a58a3d018b03148b8414b801606bc5e2857702fa2a5c4988ba1029606ec0d9815707b20f5c010414b801606bc5e28ba102fa2a5c0a58b85037a2d6c450894d179106f60d794991789052e00581af178a2e847a2880f20ce05f454b872502962ffc5ad414b93be3c3c202814b0dc206b415c823106fa0e7c57041af82fa2a5c4988ef101b62f1c27d89de82fb06bc0058ba102fa2e145a58a3d20e646d45e2417d80162e840be8a3d037a2f241f294c1129247148828bc4837b05f40de8a3c82fb05f40d7c1af179105f60be936108e653a45e2907f16b6071c4ef81c10d9d071e0be936108e653a483f863516b507060058ba107ca0b7c77294f1020d05f60058ba101760e640be89de837b3e3c00581350a9a43d45e38ba121860e44a0b812a835f24c40b241ad880a349a0cbc53510020a9c86441938716223a099c72522064aac02286cd0dc21cb411381330c02197a09dc13b0a9a0e2c98e41918d4605a20c7ccdd091a3b120c5c0031cc2088c6f741818d7a1adc6ad41779cfe124413b87f882eb217415041718ed205520b7c1ad059905a6791848d19f9058e00581cd1a45055600b80090bf104c60c385b4822310541f740f1801613c47b34069822201a40e28b71116601d42ad80f1033e05d42b980b70aa903c6034811116e222cca118129017629e42768a7717fa136c53d406982aa058c0788111037605dc09880f902d201a453e86cd25563f2c1a04069801605bc4fe850b20620cec64786c100c201a41eb88471eca111416e84bd2452469453c84dd14f505a60058a73007e2a0c20b80cc82c703c40888155037627f40bb8131220629f409081691abd055600583a902a90206383808082ab05dc0aa91110366173c89d830a82ab06cc09880f905b2368c40e800b001212f408880f902aa1f1c02683bf020a03743bf8809062a225419385ed14ed055600582a30f4e189405d83bf1012086a098c00b022223ec3328a748233002476741118262044407c815502320d6405d816f02e205dc0c0854d026a4c741ec8e6d075e2da41368579224e0474881816283030594517417780160de20b8c00b01f204c40888155023205bc1f284b306f210aa0b7c2e705b21f8425e41198016068447c8a27007e2a0c1ca854d026a430c08c842a82ab005c06391b503660b640aa838102c6041e1f2810682c72dcc1eb8c8e8263002c0888b4102c6002c05d8b4f0af228a40988b53220604741bc91268263002c0888b4102de12f43b490bf0d8204c20b7c00b017613bc5a74163801602ec5a788fb038a508c03a80b7222213b45a688c917fa12f426e8b508263002c51483792065044600b800b007e0eac0d08a83082e044409881c528b104c600580f907520332088c00b075604445a994230d9a4aac1d48fcb1659044601f90730221046617382d90a4612f2088c00b16ae068454083ab082e2d2c1e88a2f038a372207cc0f9131e044425e80bb09de2b0a088c8cd00121da42fc40f980162afc46680f9157a044456483df07e63bc45638f45102a1f9ca4b852281f303e456481118ebe022c2748ac481f303e4088840914a904460058abf02fa044208bc3d71e7503e600580f901ee04441918abf05be0f5c76140f9801603dc0888323157e0b7c1f28a5507ae03e2088c7e107e5041e259842a81f3369400581b901e20de475e40f180160ea2069d2570b5903361e8838f1df902960ea81d90099023e0c3819f163600f42db408b96421c7c94b873b0b8e1b1400b844a8103413438085ff08861cea021c00500b9002e3b58081008602940054043872e022a005c08b031a010c21d8df5005232740ce805d00160edca72405d819a01740478e4280bb01749ef40cd9d9e017476e40818ed6022c8f7808b00860fc41ff876b014a067404040a5814a19ca055cee724a502967b183f10115026e24285d30a31023e14380008117010c3b588370ed6022c026800b0595022e378876b008621bc3b58837008501c6150880118720f32035c06b0002350c13e8d4c80df3a4413e8ebc80d70fec13d405d8512058a02dc509031e22ba026c0bb0033006400b839900ba013439e9055098202cc060805b10520094078866108c90136035805d003201341cc801307ae13ec006406b80ba00641cc82050e4a191c0d7801280bb0e6402e873300d6309c36384c126a23c1a035c06b00ba1ccc39b864d0c7e00641cc84c109864aac08b8323002e106c1cf85d300de00f40988115185a20a2037cd5b299601bc888913a80df4d442c0838480d70e6402e87370e660d74224805d0e6e0d744eb811500320e641918017098600f4059819d25562294098405d80320e64150805d061e045c037873f1eca01aa037c39900ba1be4187405d854200241508019009a005c1cc805d00de12bc0799081098a0acc0208dec80df01bc347800107ae10a2037c2a106460144038806f0d4e25641a8406f828a0a8415882b3081e0ec40bb84bd070e1324232833f1729017615083990032013402e94c500de014402682a10732)) (q (ReplayFast.packedGroup 6 0x479c05e40a9a3ce01a40548a9d0f2602f2054d1e700d202a405ec4fb13c902a604183dd23ce01a449d817d1486530c3f284ef28da02f45e140698106032c06d80e11e8a13ec03480a900fa440c1c883d1023a20e2054c0db01960384273814b0a9a160c00b80a901be02ec23940df8d9a4aac22e80df0ade3fc439f406981b60384273814b09f613bc7a2801700d202a45c38b83138a51ec22e40e181b61a0c04180cb00d220543f380e10722505c07481b301c503a6065808300d203841c888150fce005c054810708562a141ec815681c320543f3880b002e036c34180830152139c33490e902960c7c0d9845f030e067c01e80f30b6d036e04180cb00d2036c5c4894d07220f445e591051071036e04180cb01521da46ea83d100d2242c7788b871e8a203c833815107220f5c18682071b8e06cc0b9839f00cd032e04180690152032c06d8a31028a1da4a2d40db81961d0c0b880508197032c054801701b627fc0c3819f007a03a400f80af01c103a6041806914620f4406589ff05d621f4375814b159e28aa06dc00b002e036c03480a90e86020c27d81c101d244ec5b884171f3e29da074c0a91302434c094917081b701a40748a8481971a0c04180690196005c12d810707a20b9c0718a3103c62b32065c08301ae020c034831f01960f44a788a31236a2e1a065c00b002e01a405483810106348c1f281a10e86372420b80ef146241cc0a380db019503be4528fe081af0b8408b40698152020c00b911102e200f4077806902421b8406b89ff02260e041c78a0b026648ac22d41138966044c0a240d78242020c0c6872501ae059c1c881a907b20a5417081ce8353020c07781670722035c090818d0e4a06a41cf8a5905ce073c36741a981060e4409080a921ed059e04180a90b39035e07780830152444408e817101ae2a6a090c0ef02e204840d483c702ce2a6a0d4c12101de020c0549111023a035c53b41678a9a03bc041838b078e223c27d82e103662602090c08300d203bc0b88145145627fc1c184b30227041ca0b81b3069103be05480170351038e04181c9171102a6054808301c6048407786830226059c0dd81b9003e28c417286eb14162564515416781c6048405480ef0d06044c041801713fe2a14375889114ed03be0418167037207140774167810627fc0dd83488243002c04180e3015205442a6817102ce142c4a681211e8a071c407872520ce48640d682e10daa1b3c22241ad81062a6c25e81bb035a06bc136416782e2054407180a9037e071c0b38a9b1796154c0e9841282cf002c04182e10daa059a0e3c08317122a1417581bb138906fe0b88083072202a41ef83d11072109c08e87df220641645e5868d211d05ce0418b43129a2d72077c98105d62a6a071c00b010603bc1c881510342038c0e6416783660732077c0a9010603bc2108383071e059c175817300d207144e289b7132a3a8c0a34173810602a40b382e10d060d2427780bd1475059e07780170226059c518814520e63bc451f41678702005c3a181198b3e0142077c017010603bc089825b07ae0f445188b890b3e22443b4817302ce0e9c190849d29c903be054808305d6096c1e880ef00d207144e240ef946210742778a3a8153020c08c80ef038e02a4083841d09de0e4451d4119823203bc0e380a90d0607544ff81bb037d07563678725031a020c1c881cf81060f5c64784ef09ce052c9578a991bb62a5208cc0ef038e020c054811914560f8c1c1842b0fbe45ac4ff81bb09f6007a0e3c0690105046604180a9023215340c98a770376071a08cc1d5010502a604180ef022615341c88107111e05c454d84bd0d9e02a41eb8c8f1795044e041806902e20512077c11901060f4404180ef037206ec518854d0226064c5a14119810603bc0dc81bb023228c44a18b430227271456781128233020c07781bb183e195408c872917f642040a541198ed204620dfcbfb159e052a077c1bf236a020c0df81cf020e3cec1c08017038a1d0c2cf805129e203ba0e7c083037e2a141ef91b51532151c2bb83d1288906fe0e78a8513fe020c1ef871b07a20e444a681bf220a2a620e7c083039e28c40eac391020d073e1bb80828397002c0e641c985d627120adc29d1b5d036e3668a3e8107002c0e480831236056c5d180db294d0726005891b02b63bc45d1415b8016151c2bb850b01063d1440685f702b61b04289811d092a0e6a0adc00b1e8a203c83380831236056c5bb90bf0ed22e940748a3703920c345a641c98016056c5bb90bf0ed2246c0418f45174a03a48a089d1146e203c833823125ed056e0058f4503922e9c2a385771f022d3440790670106061c62794f312b2274451b823115a9020e005808302e25282041c00b151a07245d3815b00162e8c2bb8f1d220e41fc5bb8b4d00161b84201818d0e5e2e8c2bb891b002228dc1cd9031224e1b041c9808315a9056e005891b284628dc05d8b9f0af204be3669103255604740978fb3237e449c0ad89328393002c48d81648383005c7a18fe1024607040a79170838326040578440822713a40a5406982e201a43a18051236a03bc05d84ef022503be27d807c80d30d643a1817100a203a42a38069038103a607480ee83830d6400881c1038f13ec4db41c19e8a202c8b584fb130101a63a1805106b207140d980b7015e) (q (ReplayFast.packedGroup 6 0x13042164011801a03b400c801f1eca42fc3b48725031a00fc3c8801108123c1419880f302b10046006801f217e1da47b280ed00321e448598359039600443ad8fd0807f0674006801f1eca147403e80dd08ee42fc3b480ed00321c941ac818d09820304059864d008a00fc1eb8599192a1362022c58100b60f3a01fc00d003e3d94326819d0a3a01f406e8477217e1da40768019007e0d640e5805101360f5c170812f26e1007e07680192936003400f93410df21da436280ed003200fc0c6804507d2018c3ad804d054a0a9c1548331039601441eb8a3280c703b400c800d06b205f400881ca808b03b400c800d003e4d043b4819d0dfa1be41ac82a104e610cc97a814b05160744366803f07ae0dfc1e08050803f1b2c00680ed00321c940c687372166055406e9515003e32740148ff4803f00340c683e901da0064097873702aa42cc36586c50e4a0d64a8a8075009a0c1c15282a70662072a00cc399001a1c9400f8019037246d403e84730a8e04ac14a86cf0ee60f6418b804500c601a4276898320fe26e2031c045236a01f47a2880b0a8e11cc0dc806729e20e0c1c7944512f60b5c0314067a36a01f47a288150fce202c3e581b908560b5c0bb806312f625dc1ad83a710a1018e8da807d0a8e11cc2ad907f282203e44dd8613011a2f0423d9434808b46d403e8f45102a1f9c40587cb037227b44c589c109da0e0c053835b00d210ac4cf81ed05ae0e9c13040198032003200fc00d0daa00343f083590396006e0b2805080331b540e5400fa9361cfa006c03f00c6005c00c801b236a01f42bb8547001a26cc062907f12f9003600b801b001e0e9c08c91b500fa156c00c8063001a1b840a194f3294625f462080d720923d1432a8657101627242b0857d063e20c40d581f905ea03242a18439059e2bec137843318b9006e00c800f001a007c00d804500fa25244ac897c808b003c00d8019002e3bc436689cd1f0613d4034401b803200341c8854d00c605244d986d912860f5c09b85830af20e644e3401980c60034022801b002e018c8da80c500fa416c00c401b802e003c031800d073e006c08c804587a2007c1c8894d016a20e200dc00f09ea01a47c186c10d9a01f4416811d28360dfa00cc06312f641cc4d9400f80320034007814900c6006c4bd89b3131e12cc1e8911e8037018c00683830dd625f4556825b078e0cd4199801f105a006a00cc00f001a005c0628313003e0034007814900c6006438d894d07a2177403e40198a9a003c031800d136626444a1819307ae0b9c29189cc801f003ca798099001e011403e86e100c6003400f839100320f7c567833b1392019c27391471399011600b80448033003400f839101321b84031894d13223d1419d881500ce1f9c8a3842b05ce2732007c099001e033403e801902e202c2066d2ab236a3f2c0e5836302c50066341800f0132018c006850b02ce0e3c17380190742007c1bf894d085609744be40198dc2058c0a1855b065a2e340669017019e006419e82b3116d033e9238c5b02f103362ad8c6d071231ac54f924718b63ddc3e840b180c602c44c44099802e049c00f81431122156c1d0854500a253cc00686cd00fa059c1c786cd00fa018c006800f02ce0b9c04c810712f902661e880cd1e123af437c82ab0ef1018e00689cf019e262c09c801f0a9a0f441c880991382061403181278d821b34818807c80c7267c370801f001a0e44443804500fa0cec647806305ce451c4fc4045a556440c0938045053506164e78139003e15340068391013227040678959131504e6067898b110e0312067c9cf0376007c0df89c1030a003462381a1110e1b848da889100fa27e42bb8f452106202ca368f930faa40bc0d3813907a247940b394a3062e0ed41dc809d0e3a09a43dd878d09ce033a0dfc00d214a1e6c7c9906710163d1403e9103236a04748e2801e83772d2c00641679322267c8398976826f04dc405880f0f96419c1af8333218d046e0b3811b09f604820d6ce9d091a122c66a8e9f0eda1a8c0d641af870602620d6c10b0541002e0058ede8353002c101417d80160be20bbc00b060504b6005812c801f002c007400d80160032076c00b01d905ce005842482cf002c23c4157801611920a8c00b08d5052e00582da828f002c9a5413b8016249a099c00b11a104be00583228253002c5d4412180162eb208dc00b13a5045e0058bb28227002c56b40ef80162b6a074c00b1521038e0058bb681c3002c5dd40df80162dfa06dc1db023502f6261800929fe02f40c68070800f1a8c00340bda9fe02f426180090542032e0518436817b002c26184bf0082472c05e85310a12140c06d88010fb6032c0ec80a307a60c8c01291a700fe4a02065c0bd0196036e28180471f61032e2618801021a22a205ec4c3097e15d4a7f8009187101de8db813f00ee52da054c177010f1294034408380160c1203ac4330e7501a601f807500d205c45e74075807e01a403a839903662f0c27989e480eb01a40548b611276020c17080bd153a0f8409d8a4309f627940e280af284602dc03a8bcd03ca021c0538ae6817b01a404187970106061c03482e101522d84065819f023a3e645218b710179032e03481bb017902a603491e701522e2c0659023153a24ec04180bb178615e40be8a43129204bc5e640cb80d2) (ReplayFast.packedGroup 6 0xa1c1048cc1047200440818cb0807f10dc39f4011999e33e41778ca8800700fc00186a3002216fc0cc8033010e00340228c6f115e0e6478c86390136127c24b8052808b000c351803302960e6478c800d05ca046a008c033010e00342c0857f18e2072c02882e900c5000e01980871dce003400180110afa30cc6388c9718b2088c14b82df09d2044a008c003007e066401980870022011402b8399029631bc4564057810e3b9c6318e7b1d3e37ec1118f18808b00440198087013600642618f188023004434c8003007e00cc0438ee7001a018403a863309860104610885908de14ac29f847b08fe0a5c9698dfb00ae05ba008c03f00660674773801102d61cdc1ae40398a62140c23b84a0802300d4a878c86800700fc0198011000605b42ab80968007004401980870072099402c912b281200cc02c8ff100d2021c7738039000601140a580d080a700d402987370e66005ca13864f0171016601f819d00b211eca0784a109861cdc55b40598066021c773803900060164967800c80c700342be92ce80b3122401c8033010e3b9c3418059186631c464b8ae9189101660088035007e06740cc8ee7006601642508f8b0a7a14c423e843f11363f1c0c0816b002e1c0c1ae4059802200fc0ce84c300c649ba029c62911350046132803f033200cc0438ee7001a0184029805909fa00642549035013e130c23785370021014e019803f00c2021c773826518e231bc2ab819900c200343198019206a027c26180108073099401f819d0066021c773803918e231bc706805300c2016402b906d0986019a02cc55700c1015e01f806103323f1c0eb805708fe129c2a185c90ba5015e2f28033007e018404381991f8e075c0ce93ff00ae072c532840f013e006406184c3008211dc2e4805903b64faa02bc1d7033a05e41b2833706d5014e7738033010e383401f819d1a9a0c741a18ebc807300fc13280570066014c89e8161037205b401a939d033a0664773800d01fa01e401c84c3073202cc7c5827901ea342a01cc053227a00d49ce80871dce0224250847b1fd20564969869900720b42044c05303ae11bc93793ff1f8e04949f54079991a2fba02bc1d7007e06740cc8033001a018407f84fd00322fa45f5809f00ae130c0208c2108ee17247e380250a7e11f406d93ea80cf11dc031c73727d501867f88018807f00cc043800d1b4a00fc07f8cb0807f00cc0438da5181a003401f806101fa341a030c6a3006a02649e7403f9dce35f401980871b4a00346e68067007e122403081d703b204cc6c58d9505d62ba201fc033007e016c0344061806600fc6e58ee71afa37342d980871b4a019c24480610732077c3d4880525be374434c80331e31018601a80870156028c6318271048a048c28f403f9b9a00d47738d7d010e369400684c31fe249bc63184891b2a3b0457480fd1b16341c0eb81b5279d00ce01580bb0366034c08480ab03b202dc09f803f005606cc0698109015603240ec80b7027e35f46d280671d8221dc08080611b96016c034808900f2018c22e803301dd02de0d980b71f4902ae0558f0681a700ac06481b301a603b478382a1184e1b1c0cc8fc7002e035a076c7570031034e01580c9036602dc0768fa501a503b60ec862501ae00641938ff081af02ec0ce801918423fc423b847d07f24faa069c1b3017604fc0ce801922060dc436140c983661d9c06480cd83661d9c05d80cd019f1be436140cd8d4616fc42d40c99e0e0a8461386c703321a8c2df88ae817f1a4c3438eca816b3a743fb8d1081373b9c0e18707013602d466e82251c1902d6115821f1981026e6758e2904423af2040cee71afa08a41128dcd0e0e36f2015c10d020a341c0858cb1017606cc004802b1dd635f404d80011b260aa41518dd11b1618643438696805706cc086810b19620414683804901ee00646e68757010212446cd8d7d00020aa4114802b01a63742058c287014f123471c409b81ba2022001c003031639c204cc5bf22561564646838d002e04f40a74087825e0a72040c5c9098601f622781b280eb009c04340679afa088c6e64063811201e477393b1021604040848061036621dc17082d91afa3c1c0ec845d08ee372c0198a5f028a252457a4033806616f468384890d321a8c9568dd11b9a4b7c26481b11036283452d8af10af63d8484c405b9b96122c6e640459d8e122c762403f9fe249bc03c845c804f06443fc401f817601dc0d94019894a1fe40344011854222141a7400d801a006439286dd00320034008801f1eca0a7442390bf073203b401f805b008a14ec01392ee80b7003400c801f108e0e642ab8728808b0064006801106b206340cf801f1eca0a5c7408115017e1c943208399007e3864241864f0ba60a7c411854302824534955918f184228b404083ea807f0064006801f1eca063414b94cb1d01007e00c800d0ee600340c68011033e484400687250dba0066006818d0022067c01e87250032007c09783e9022a4844201854b029a4c4200fc00d031a0064008819f031206f200cc00d00223d9406e818d033e1c941ac8019003e19dc29985072a72121428c401f801a3d9400890bf0ed20064392818d033e1f3406e803d06b214dc95b83e905da04543d1804d0166130c1538025255607ec8a64019801a1c940c68011033e1f34097844910e6)))) (q (q (ReplayFast.packedGroup 6 0x113a00fc011001230e440080170e4a000c855818d0fc6004a00bc0110012005c391873302e9005e0088007001201c4678801f0022000c0048cf1184e01343639427008202a2008c0112166526c00483d500020d34035819d236d004605184372166003a003c009000e1da4005c73d0e461c9442e815e800f00041eb90b30c8e000c00480430d46003400580f1094a4a0c23b4003800642cc0088003001216fc00380268023000c008810900563fc4261847700821724610846f0a6e11ec23e80170aa2110c05090d524ee20a2015c0110212000c00490b3002712940348001002600ac2468ce3050a3312015c70b1da5004e2528069091612443848000800700ac0018011021202bc0048069005a53fc21e8012805b1d2c24881d08057000c03480110012042405d80012a4a5474015874a8007000c004951d0542017430980cc80070044004810901761294a7f86c300e2000c1b840118012004402b40258012494a011cc270d8e02843998df4802302bc011881f222210dc06e80bb02e254542e485bf2166002421680ad002201a402d80250916369c1428d80804b360c1428da8804742cc0048f068033072c138401181ca00f2004c01100d2002427b800c8013042c00080bb0012004403484f509da0f5c0904013800200644518023091a0a0c7554011805e004c01880110aae1282008c011005e00b402681d9018204bc0098031094a01fc20a8025016610dc29b847d1fea0a44219803e8063184c09740258a4e14c44534013802200bc016804d03b20304059812f0986004c28481970049004e008802f005a013405e82a7054a0a8c05984c3074600fc25f82a9291210dc0ec812f0df202cc0608131088e004c29484a902ae1bf404681cb1815004e06080b310521bdc03f8012805b53fc016402f81760046017800d0012042c00880dd00650046017800d021600dc0008105021a002401880111f0900de77594ff094900cea8a8809203100c601883d709ce05ca018c3d702e613bc094402f81ee00240ac80f7007613ec01980f7006211ec004803710b200bc15a82b101e600d43e083af0d4e1d740a3403b801200ec097403d88f63e143fe8557281d00ee3bf847b1126113c2df85c9094a02140a7932b26d500de3ed857d01ee13441d8856f01f6509c01a827e80670a9c1548f84806311ec2be812f005a0924125817b0a5e40d2016c12f0492092c252402b891a38441448e11050a3932011cd03091a3ce200cc491091633fc1418cd680230aa46cd4005891601a2001c6cd1ec90006001800500023bac00c40018006004415480230d3e00b413f8005000200ac24680691b260434097860b00060044154869f009a00b43e785db08861cfc37c873c805b16fc018402b9c720a0474e4011800a006400880a303b2000c015812f04aa00b46608ceb06860d141958cab19f633a401e85c1242220ac0cd84ab0cd900b6001802b00220014004812f047e0a9c0068033000218942df9515097203ec685802d1a3500ce31880fb1a16346c16a802d9a2e0c24687401f8b7e00b2008c01f000a00642df8011005b0134227401f803e0dd400082810006001413f8e9d097602d415683090d21007e71f80051c72007c0018cc10002199c3fb87eb1a163f3408282ad025e1a4410492ec8047001400c401f800a38e46608003003200b46fd848d0046342c08282ad025e082412a8d7d1c52067400f40238092027407d8023001a1e2c086878100da08240408e42806301343fe4011800a000c3528018800b00ac0018041006212fca7f80050022005c059819d0332472c02682a3054a0a9c3f681b726a2072c29d841b02f10046065801100610016001802b001a00141538cb101f6341a002c0051b2500c6a7f8041005621643bd800d000a09fc07d83b08057000c17e802a803f34d46fd804b1bdd004e012805f08d10046a7f804c800b130c2e480030012113a001c0110026130c2e4844f1fe211dc2a88503002e42cc00286a300061ccc39b8c21122214dc050856280270044009801f004e16fc00c4027817601f200fc011004e52f40344013803200442df800d003e004c008803301fe31c463780311b4900ce0088be917d632c4018c199115d007e00680110d463b3c07f8cfc8023004400686330002007c4008c390e960a8403880ff0582383405f8ecb0572186408f8e61006e137c184815d1d89007ea7f801e8023004405d80531f66007ea8e8018802302ec0088013006611348ad82ff0022004c38b8031028a02bc019803b008e007c0ce804500b210dc04a405980020184035815300dd0116a7f824f003100ee40082a1110a10dc9a8813e8063000400980330c26102a008c011017a00c40b4804300b201a2018c011017a006401992370089004600880310d621abc30880328063018c15080a31872200400882ff03462174160810f233a19ac056803b0032181401886848077063401d85cd09b1018e00894ff00b1018666e827d19a9016600c92370ecd004603480531f6600440b4405380d21d2c02984912a4a074202bc0bb00ed014e3a580010162063a022c0690002063c14380452a3a3302022c00100d2063c143951d014d004634180690066082407b800100321a740c7828704fa06b4008848d1e4238e430c883b04723bfc737807b0e4e3c5415e8d168023) (ReplayFast.packedGroup 5 0x3e002800300a2051400780f7002201440a28b4b1739003e001814700a2051400281cb001e1b04366903116962e62007c001073200340288145026a1534a608b1916961e7ca608135173a2e3c56883c70af212f42908f8302fe01a4522819e80071d7c007873b0e3e01440a290bf028e001400080030396334417b811d28d63afa007c003001d00461e380730979003e0d28051028a15340028135000200340e5800f2222067c0a38ccb29820a746d7946b0a35003e0d280510396003400581450a9a001409a86c1000204747bc882d1bba003c9a0814729823afc58c854f28d6118414c8d88801f0a7c0ad8d8905ca13c46c3400b80020e62002c00511860592002c001000a00260d9800c800b0014000800b00110016028814501d20004544814707a20012005c051028a03a41c88aab2a7e0f8c36c8a8900161b043668aa9061a39a43c7855d221d002e00082dd09e22a82004c6cf0979001e0008607252d0016010855f0af239441cc8aa0800706cc000c00700020024002803505fe000c007800b0d86200415080cf0e621bec36286fd0dda1b2c42780a3104603ac1de82910fc6194c97a80550126155400e400b800a4c2400482ff00021db4a4d873f1eca032c005832d018a020a005c009000a526c39f80cb1eca000401a8003001653fc9b587590dbe4aac7c1824d0e7248ac06c400b800a526c39f8817000200140048011033a0bfc00180070016035401a80b30b261c84398824d006a0bfc0098091002a0c9406c401380fe3e0c39c811080230014012400b8032002a007c005001230e40028565001d002e0e59252800f002400580058002000c004800703b2318c67886250c8e1934260818d000a1db4008801309b24cf42f085db23c631bc16983bb180a31a40ce82fa802715f463883d702ad004600080050006001c6788c6309821934323862503b2003416f801125b20542008c0030296063430084d8800b00040018007014633c40c68c63086e0d5426091cb09861934323862503b2003400282df0296004426c933d009e00e409640118a6e15f4250812c800b00040018007014633c40c68c63098210dc8e584c30012198c3178011267a14dc2508004802300e40088068800f00040038361009900462b6856b18ea122c31740078006000401a936b0012008c1b080018022001c00480011bea20dc02e8029193a1c9439d85c7051a113a000c011000e00040018009002e1c9400f8027005612e4052864d09861304009802d005e4b641eb8150805f136445785e10bb618040a58c290cea198c6218309190100b60c680168057113c2df85c90025009e003858f0c7e)) (q (ReplayFast.packedGroup 3 0x140288145035212f4001818702760652002c0050306038a002c00f01be04ec00181a10022039c0dc8b63097a0c6464585810e3e002c0038005011d00460a2871f04c640c2006c00d0005003e0078002801b21e4006400f80021b52002c001063d000e0028003001e004c070805100220512009c013028a1c7c001875f03061cec83080e28027003c00680030276031a007c0030276006c001800f0ebe13a40458116801f00140a280030026202c007401381c205140008f932322037c36790ca801f00049c783990241000e0028001000601440a2800f097a0e2c1f081350a9a4c7403280ff0011003e00780010d9d) (q (ReplayFast.packedGroup 2 0x140038051028a153400184bd001e002c0d78b9c8017000c25e800700a2051400280110019000e001818700160004006839909e213a45e9401187c61b641c1854d1286250409b9226801703cc5324007a29e000a002c005001e00340018051028a06a425e800701c63d144079067046225640774007801e) (ReplayFast.packedGroup 0 0x40b8800280030004004400389f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34274 : (runProg 6 (evenMask 217) (s34274,get4 s34274 0) p34274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h16 h26 h40 h48 h64 h70 h78 h87 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u112 := (R u48 Z2435 48)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,Z4933,Z971,Z971⟩,⟨Z1608,(R Z6234 u16 16),Z1608,Z1608⟩,⟨(R u124 Z2663 124),Z7418,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z178,Z4028,Z178,Z178⟩,⟨Z1102,Z5257,Z1102,Z1102⟩,⟨(R u107 Z1827 107),Z6482,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2834,Z7574,Z2834,Z2834⟩⟩,⟨⟨(R u70 Z380 70),Z4498,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u87 Z1235 87),Z5447,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6868 u64 64),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u124 Z3093 124),(R Z7736 u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u45 Z631 45),Z4775,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1413,Z5716,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7300 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z4960,Z1001,Z1001⟩,⟨Z1636,(R (R Z6292 u16 16) u64 64),Z1636,Z1636⟩,⟨(R u113 Z2712 113),Z7440,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4096,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1143 u94 94),Z5288,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1884 u104 104),(R (R Z6600 u64 64) u94 94),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2875,(R Z7601 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u26 Z475 26),Z4562,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1302 u90 90),Z5472,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2214 43),(R Z7176 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7779 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z724,Z4801,Z724,Z724⟩,⟨(R u124 Z1449 124),Z5754,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2516 113),(R Z7332 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3882,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1023,Z5025,Z1023,Z1023⟩,⟨Z1671,Z6350,Z1671,Z1671⟩,⟨(R u126 Z2769 126),(R Z7459 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4232,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1190 87),Z5354,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u70 Z1979 70),(R Z6784 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2946,Z7650,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),Z4626,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1320 26),Z5653,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2240 107),Z7217,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z809,Z4848,Z809,Z809⟩,⟨Z1509,Z5792,Z1509,Z1509⟩,⟨(R u113 Z2550 113),(R Z7355 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z4003,Z141,Z141⟩,⟨Z1040,Z5210,Z1040,Z1040⟩,⟨Z1755,Z6438,Z1755,Z1755⟩,⟨Z2815,(R Z7503 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u87 Z334 87),Z4328,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1216,Z5383,Z1216,Z1216⟩,⟨(R u48 (R u40 Z2054 40) 48),Z6822,(R u48 (R u40 Z2054 40) 48),(R u48 (R u40 Z2054 40) 48)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7693,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z596,Z4735,Z596,Z596⟩,⟨Z1385,Z5679,Z1385,Z1385⟩,⟨(R u45 Z2311 45),Z7253,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u126 Z3292 126)⟩,⟨⟨Z922,Z4870,Z922,Z922⟩,⟨Z1578,Z5859,Z1578,Z1578⟩,⟨(R u113 Z2605 113),(R Z7393 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z4942,Z989,Z989⟩,⟨(R u87 Z1612 87),(R Z6254 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u124 Z2669 124),Z7423,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z185,Z4047,Z185,Z185⟩,⟨Z1110,Z5264,Z1110,Z1110⟩,⟨Z1837,Z6528,Z1837,Z1837⟩,⟨(R u40 Z2846 40),(R Z7579 u94 94),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u70 Z390 70),Z4514,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1240,Z5454,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7069,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3097 124),(R (R Z7740 u64 64) u94 94),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4780,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1418,Z5721,Z1418,Z1418⟩,⟨(R u49 Z2495 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,Z4992,Z1005,Z1005⟩,⟨(R (R Z1649 u16 16) u64 64),Z6302,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2719 113),(R Z7444 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4118,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1178 87),Z5299,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1888 u104 104),(R Z6739 u94 94),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2884,Z7608,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z496 78),Z4576,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1308 26),Z5477,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2227 107),(R Z7184 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),(R (R Z7790 u64 64) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4805,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1460 u90 90),Z5761,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u113 Z2521 113),(R Z7338 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3895,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,Z5036,Z1027,Z1027⟩,⟨(R Z1675 u94 94),(R Z6368 u94 94),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u126 Z2775 126),(R Z7467 u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z300,Z4254,Z300,Z300⟩,⟨(R u87 Z1194 87),Z5362,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u40 Z2006 40),(R Z6792 u64 64),(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨(R u126 Z2978 126),(R Z7656 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4650,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1324 26),Z5659,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2246 43),Z7227,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u78 Z817 78),Z4852,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R Z1515 u94 94),Z5801,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2554 113),(R (R Z7362 u16 16) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3564⟩⟩,⟨⟨⟨Z161,Z4008,Z161,Z161⟩,⟨(R Z1065 u23 23),Z5214,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1770,Z6450,Z1770,Z1770⟩,⟨Z2819,(R Z7522 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z341,Z4340,Z341,Z341⟩,⟨Z1220,Z5390,Z1220,Z1220⟩,⟨(R u48 (R u40 Z2058 40) 48),(R Z6830 u94 94),(R u48 (R u40 Z2058 40) 48),(R u48 (R u40 Z2058 40) 48)⟩,⟨(R u107 Z3044 107),(R Z7697 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z605,Z4741,Z605,Z605⟩,⟨Z1394,Z5686,Z1394,Z1394⟩,⟨(R u109 Z2322 109),(R Z7261 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 (R u124 Z3301 124) 126)⟩,⟨⟨(R Z933 u90 90),Z4877,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1585,(R Z5994 u94 94),Z1585,Z1585⟩,⟨Z2626,Z7399,Z2626,Z2626⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,Z4948,Z993,Z993⟩,⟨(R u87 Z1616 87),(R Z6262 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2673,Z7427,Z2673,Z2673⟩⟩,⟨⟨Z189,Z4062,Z189,Z189⟩,⟨Z1125,Z5273,Z1125,Z1125⟩,⟨(R u40 Z1856 40),(R Z6568 u64 64),(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨Z2853,(R Z7588 u94 94),Z2853,Z2853⟩⟩,⟨⟨Z406,Z4528,Z406,Z406⟩,⟨Z1246,Z5458,Z1246,Z1246⟩,⟨Z2177,(R Z7098 u94 94),Z2177,Z2177⟩,⟨(R u124 Z3101 124),Z7764,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4788,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1425 26),Z5731,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u113 Z2508 113),(R Z7320 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,Z5003,Z1009,Z1009⟩,⟨Z1657,(R Z6314 u94 94),Z1657,Z1657⟩,⟨Z2734,Z7450,Z2734,Z2734⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4196,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1182 87),Z5317,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 Z1924 109),(R (R Z6770 u16 16) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2890 u104 104),Z7628,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z509 u90 90),Z4594,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1312 26),Z5484,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2232 107),Z7191,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3185 126),(R (R Z7795 u64 64) u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z773,Z4812,Z773,Z773⟩,⟨Z1471,Z5768,Z1471,Z1471⟩,⟨(R u49 Z2525 49),(R Z7343 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3982,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z5053,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6404,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u126 Z2780 126),(R Z7482 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z324 u23 23),Z4274,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1198 87),Z5369,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2044 u104 104),Z6801,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u126 Z2989 126),Z7663,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z565,Z4672,Z565,Z565⟩,⟨(R u26 Z1328 26),Z5665,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u107 Z2270 107),Z7236,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3238⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4859,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1520 26),Z5817,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2558 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3578⟩⟩,⟨⟨⟨Z166,Z4015,Z166,Z166⟩,⟨(R u87 Z1082 87),Z5221,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1779,(R Z6460 u94 94),Z1779,Z1779⟩,⟨(R u87 Z2823 87),(R Z7534 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z345 87),Z4354,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1224 u23 23),Z5397,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u48 (R u40 Z2064 40) 48),(R Z6847 u64 64),(R u48 (R u40 Z2064 40) 48),(R u48 (R u40 Z2064 40) 48)⟩,⟨(R u124 Z3082 124),(R Z7703 u94 94),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z611,Z4745,Z611,Z611⟩,⟨Z1399,Z5694,Z1399,Z1399⟩,⟨(R u109 Z2326 109),Z7288,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3318⟩,⟨⟨(R Z958 u23 23),Z4885,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1600 87),(R Z6168 u64 64),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2651,Z7406,Z2651,Z2651⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,Z4956,Z997,Z997⟩,⟨Z1625,(R Z6278 u16 16),Z1625,Z1625⟩,⟨(R u49 Z2682 49),Z7434,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z193,Z4080,Z193,Z193⟩,⟨(R u70 Z1133 70),Z5279,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1877,(R Z6586 u94 94),Z1877,Z1877⟩,⟨Z2868,(R Z7596 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z449 65),Z4550,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1255 26),Z5465,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2203 u110 110),(R Z7141 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3105,(R Z7774 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4792,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1445,Z5739,Z1445,Z1445⟩,⟨(R u113 Z2512 113),(R Z7327 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,Z5017,Z1019,Z1019⟩,⟨Z1661,Z6336,Z1661,Z1661⟩,⟨(R Z2760 u62 62),(R Z7454 u94 94),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4214,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1186 87),Z5323,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1943,Z6779,Z1943,Z1943⟩,⟨(R u113 Z2928 113),Z7641,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z530 43),Z4608,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u26 Z1316 26),Z5493,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2236 107),Z7200,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7823,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u78 Z804 78),Z4841,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1489,Z5778,Z1489,Z1489⟩,⟨(R u49 Z2530 49),(R Z7351 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3988,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1035,Z5199,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6416 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2809 u23 23),(R Z7488 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z330,Z4324,Z330,Z330⟩,⟨Z1212,Z5376,Z1212,Z1212⟩,⟨(R u40 Z2050 40),Z6813,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u43 Z3018 43),(R Z7681 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z588 u16 16),Z4692,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1371,Z5672,Z1371,Z1371⟩,⟨(R u107 Z2277 107),Z7244,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4864,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,Z5834,Z1572,Z1572⟩,⟨(R u49 Z2588 49),(R Z7375 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3595⟩⟩,⟨⟨⟨Z174,Z4022,Z174,Z174⟩,⟨Z1096,Z5250,Z1096,Z1096⟩,⟨Z1784,Z6474,Z1784,Z1784⟩,⟨Z2830,Z7567,Z2830,Z2830⟩⟩,⟨⟨Z359,Z4470,Z359,Z359⟩,⟨(R u87 Z1231 87),Z5443,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u40 Z2068 40),(R Z6853 u94 94),(R u40 Z2068 40),(R u40 Z2068 40)⟩,⟨(R u124 Z3089 124),Z7728,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z615,Z4769,Z615,Z615⟩,⟨Z1409,Z5709,Z1409,Z1409⟩,⟨(R u48 (R u45 Z2331 45) 48),(R Z7296 u16 16),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,Z3328⟩,⟨⟨(R u87 Z967 87),Z4900,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1604,Z6196,Z1604,Z1604⟩,⟨(R u124 Z2659 124),Z7413,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z979 87),Z4937,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1609 87),(R Z6236 u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u124 Z2665 124),Z7419,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z182,Z4035,Z182,Z182⟩,⟨Z1104,Z5258,Z1104,Z1104⟩,⟨(R u107 Z1828 107),(R Z6490 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2840,Z7576,Z2840,Z2840⟩⟩,⟨⟨(R u70 Z381 70),Z4500,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u87 Z1236 87),Z5448,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6874,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3094 124),(R Z7737 u94 94),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u45 Z633 45),Z4776,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u26 Z1414 26),Z5717,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),(R Z7302 u16 16),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,Z4962,Z1002,Z1002⟩,⟨(R Z1646 u16 16),Z6296,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2713 113),Z7441,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4098,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1175 87),Z5291,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1885 u104 104),(R Z6652 u64 64),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2877,(R Z7602 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z486 78),Z4564,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1304 u90 90),Z5473,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2224 43),(R Z7177 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7781 u64 64) u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4802,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u124 Z1457 124),Z5755,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2517 113),(R Z7333 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,Z5028,Z1024,Z1024⟩,⟨(R Z1672 u94 94),Z6354,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u126 Z2771 126),(R (R Z7460 u64 64) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u70 Z292 70),Z4238,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u87 Z1191 87),Z5355,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u70 Z1988 70),Z6786,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u26 Z2966 26),(R Z7652 u94 94),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u107 Z548 107),Z4628,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1321 26),Z5654,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2241 107),(R Z7218 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3211⟩,⟨⟨Z811,Z4849,Z811,Z811⟩,⟨Z1510,Z5795,Z1510,Z1510⟩,⟨(R u113 Z2551 113),(R Z7358 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3547⟩⟩,⟨⟨⟨Z158,Z4004,Z158,Z158⟩,⟨Z1041,Z5211,Z1041,Z1041⟩,⟨Z1756,Z6442,Z1756,Z1756⟩,⟨Z2816,Z7504,Z2816,Z2816⟩⟩,⟨⟨Z335,Z4330,Z335,Z335⟩,⟨Z1217,Z5384,Z1217,Z1217⟩,⟨(R u40 Z2055 40),Z6824,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u107 Z3037 107),Z7694,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z599,Z4736,Z599,Z599⟩,⟨Z1387,Z5680,Z1387,Z1387⟩,⟨(R (R u45 Z2312 45) u47 47),Z7255,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z930 u90 90),Z4872,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1579,Z5978,Z1579,Z1579⟩,⟨(R u113 Z2614 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,Z4943,Z990,Z990⟩,⟨(R u87 Z1613 87),(R Z6256 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2670,Z7424,Z2670,Z2670⟩⟩,⟨⟨Z186,Z4048,Z186,Z186⟩,⟨Z1113,Z5267,Z1113,Z1113⟩,⟨(R u40 Z1849 40),(R Z6530 u64 64),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨Z2847,Z7584,Z2847,Z2847⟩⟩,⟨⟨(R u70 Z391 70),Z4518,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1242,Z5455,Z1242,Z1242⟩,⟨Z2155,(R Z7073 u94 94),Z2155,Z2155⟩,⟨(R u124 Z3098 124),Z7746,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4783,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1419,Z5724,Z1419,Z1419⟩,⟨(R u49 Z2505 49),(R (R Z7311 u16 16) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,Z4993,Z1006,Z1006⟩,⟨(R (R Z1650 u16 16) u64 64),Z6304,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2720 113),Z7445,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4120,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1179 87),Z5309,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1889 u104 104),(R Z6755 u94 94),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R Z2887 u104 104),Z7613,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u78 Z498 78),Z4586,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1309 26),Z5480,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2228 107),(R Z7186 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3147 109),(R Z7791 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z750 u47 47),Z4806,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1466,Z5762,Z1466,Z1466⟩,⟨Z2522,(R Z7339 u16 16),Z2522,Z2522⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3974,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1028,Z5038,Z1028,Z1028⟩,⟨Z1676,Z6384,Z1676,Z1676⟩,⟨Z2776,Z7469,Z2776,Z2776⟩⟩,⟨⟨Z309,Z4256,Z309,Z309⟩,⟨(R u87 Z1195 87),Z5363,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2022 u47 47),Z6794,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7657 u94 94),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4652,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1325 26),Z5662,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u48 (R u43 Z2247 43) 48),Z7228,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z820,Z4853,Z820,Z820⟩,⟨(R Z1516 u94 94),Z5803,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2555 113),(R (R Z7363 u16 16) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3572⟩⟩,⟨⟨⟨Z162,Z4010,Z162,Z162⟩,⟨(R Z1068 u23 23),Z5215,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1771,Z6454,Z1771,Z1771⟩,⟨(R u87 Z2820 87),Z7526,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z342 87),Z4344,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1221,Z5391,Z1221,Z1221⟩,⟨(R u40 Z2059 40),(R Z6839 u94 94),(R u40 Z2059 40),(R u40 Z2059 40)⟩,⟨(R u107 Z3045 107),(R Z7698 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z608,Z4742,Z608,Z608⟩,⟨Z1395,Z5687,Z1395,Z1395⟩,⟨(R u109 Z2323 109),(R Z7263 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨(R Z934 u90 90),Z4879,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1588,(R Z5996 u94 94),Z1588,Z1588⟩,⟨Z2628,Z7400,Z2628,Z2628⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z994,Z4951,Z994,Z994⟩,⟨Z1617,(R Z6264 u16 16),Z1617,Z1617⟩,⟨(R u124 Z2674 124),Z7429,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z190,Z4064,Z190,Z190⟩,⟨(R u70 Z1127 70),Z5276,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1866,(R Z6572 u94 94),Z1866,Z1866⟩,⟨(R u40 Z2856 40),Z7592,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u65 Z434 65),Z4530,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1247,Z5460,Z1247,Z1247⟩,⟨Z2178,Z7103,Z2178,Z2178⟩,⟨(R u124 Z3102 124),(R Z7768 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4789,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1427 26),Z5732,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u113 Z2509 113),(R Z7322 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1016,Z5006,Z1016,Z1016⟩,⟨Z1658,(R Z6316 u94 94),Z1658,Z1658⟩,⟨Z2750,Z7451,Z2750,Z2750⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4206,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1183 87),Z5318,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z1931 109),(R Z6772 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2891 u104 104),(R Z7629 u64 64),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z512,Z4596,Z512,Z512⟩,⟨(R u26 Z1313 26),Z5487,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2233 107),Z7192,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3186 126),(R (R Z7796 u64 64) u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z774,Z4838,Z774,Z774⟩,⟨Z1477,Z5770,Z1477,Z1477⟩,⟨(R u49 Z2526 49),(R (R Z7344 u16 16) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3983,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,Z5193,Z1032,Z1032⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6406,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2783,Z7483,Z2783,Z2783⟩⟩,⟨⟨(R Z325 u23 23),Z4300,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1199 87),Z5372,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2046 u104 104),Z6806,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2999,Z7668,Z2999,Z2999⟩⟩,⟨⟨Z579,Z4678,Z579,Z579⟩,⟨Z1360,Z5666,Z1360,Z1360⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7238,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3246⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4860,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1521,Z5819,Z1521,Z1521⟩,⟨Z2575,(R (R Z7368 u16 16) u94 94),Z2575,Z2575⟩,Z3579⟩⟩,⟨⟨⟨Z167,Z4016,Z167,Z167⟩,⟨(R u87 Z1083 87),Z5247,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1780,Z6464,Z1780,Z1780⟩,⟨Z2827,(R Z7535 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z346 87),Z4356,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1226 u23 23),Z5399,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u40 Z2065 40),(R Z6849 u94 94),(R u40 Z2065 40),(R u40 Z2065 40)⟩,⟨(R u124 Z3083 124),(R (R Z7704 u64 64) u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z612,Z4747,Z612,Z612⟩,⟨Z1404,Z5697,Z1404,Z1404⟩,⟨(R u109 Z2327 109),(R Z7293 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3319⟩,⟨⟨(R Z959 u23 23),Z4888,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1601,Z6174,Z1601,Z1601⟩,⟨(R Z2652 u60 60),(R Z7410 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,Z4957,Z998,Z998⟩,⟨Z1626,(R Z6280 u16 16),Z1626,Z1626⟩,⟨(R u49 Z2688 49),(R Z7435 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z194,Z4082,Z194,Z194⟩,⟨Z1134,Z5281,Z1134,Z1134⟩,⟨Z1878,(R Z6588 u94 94),Z1878,Z1878⟩,⟨Z2870,(R Z7597 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z455,Z4554,Z455,Z455⟩,⟨Z1292,Z5466,Z1292,Z1292⟩,⟨(R Z2204 u110 110),(R Z7142 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u45 Z3121 45),(R (R Z7775 u64 64) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4793,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u124 Z1446 124),Z5742,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2513 113),(R Z7328 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1020,Z5021,Z1020,Z1020⟩,⟨Z1668,Z6344,Z1668,Z1668⟩,⟨(R u126 Z2762 126),(R Z7456 u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4216,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1187 87),Z5326,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u40 Z1955 40),Z6780,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R u113 Z2934 113),(R Z7642 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4618,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1317 26),Z5495,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2237 107),(R Z7201 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u78 Z805 78),Z4842,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1503,Z5785,Z1503,Z1503⟩,⟨(R u49 Z2531 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1036,Z5201,Z1036,Z1036⟩,⟨Z1731,Z6422,Z1731,Z1731⟩,⟨(R Z2810 u23 23),Z7489,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z331,Z4325,Z331,Z331⟩,⟨Z1213,Z5378,Z1213,Z1213⟩,⟨(R u48 (R u40 Z2051 40) 48),Z6814,(R u48 (R u40 Z2051 40) 48),(R u48 (R u40 Z2051 40) 48)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7683,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4718,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1381,Z5673,Z1381,Z1381⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7246,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3262⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4867,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1573,Z5839,Z1573,Z1573⟩,⟨(R u113 Z2602 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3596⟩⟩,⟨⟨⟨Z175,Z4023,Z175,Z175⟩,⟨Z1097,Z5251,Z1097,Z1097⟩,⟨(R u107 Z1815 107),Z6476,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u87 Z2831 87),(R Z7569 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u40 Z360 40),Z4474,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u87 Z1232 87),Z5444,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u48 (R u40 Z2069 40) 48),(R Z6854 u94 94),(R u48 (R u40 Z2069 40) 48),(R u48 (R u40 Z2069 40) 48)⟩,⟨(R u124 Z3090 124),(R Z7732 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z616,Z4772,Z616,Z616⟩,⟨Z1410,Z5710,Z1410,Z1410⟩,⟨(R u45 Z2334 45),(R Z7297 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3339⟩,⟨⟨(R u87 Z968 87),Z4922,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1605,(R Z6200 u94 94),Z1605,Z1605⟩,⟨Z2660,(R Z7414 u94 94),Z2660,Z2660⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z980 87),Z4940,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1610,(R Z6246 u16 16),Z1610,Z1610⟩,⟨Z2666,Z7420,Z2666,Z2666⟩⟩,⟨⟨Z183,Z4036,Z183,Z183⟩,⟨Z1106,Z5259,Z1106,Z1106⟩,⟨(R u107 Z1830 107),(R Z6492 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2841,(R Z7577 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u70 Z382 70),Z4510,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u87 Z1237 87),Z5450,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6877 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3095 124),(R Z7738 u94 94),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4777,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1415 26),Z5718,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u49 Z2490 49),(R Z7303 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,Z4965,Z1003,Z1003⟩,⟨(R Z1647 u64 64),Z6298,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2714 113),Z7442,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4106,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1176 87),Z5294,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1886 u104 104),(R Z6688 u64 64),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2879,(R Z7603 u94 94),Z2879,Z2879⟩⟩,⟨⟨Z489,Z4566,Z489,Z489⟩,⟨(R Z1305 u90 90),Z5474,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7178 u16 16),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7787 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4803,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u124 Z1458 124),Z5757,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2518 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5030,Z1025,Z1025⟩,⟨(R Z1673 u94 94),Z6356,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2772,Z7464,Z2772,Z2772⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4240,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1192 87),Z5356,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R (R Z1990 u104 104) u110 110),Z6788,(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7653 u94 94),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4636,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1322 26),Z5656,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2242,Z7223,Z2242,Z2242⟩,Z3229⟩,⟨⟨(R u78 Z814 78),Z4850,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R Z1513 u94 94),Z5796,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2552 113),(R Z7360 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3550⟩⟩,⟨⟨⟨Z159,Z4006,Z159,Z159⟩,⟨Z1042,Z5212,Z1042,Z1042⟩,⟨Z1768,(R Z6446 u64 64),Z1768,Z1768⟩,⟨(R u87 Z2817 87),Z7507,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z336 87),Z4332,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1218,Z5386,Z1218,Z1218⟩,⟨(R u40 Z2056 40),Z6825,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u107 Z3041 107),Z7695,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z602,Z4739,Z602,Z602⟩,⟨Z1388,Z5681,Z1388,Z1388⟩,⟨(R u109 Z2320 109),(R Z7256 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z931 u90 90),Z4875,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1582,Z5982,Z1582,Z1582⟩,⟨(R u113 Z2616 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,Z4945,Z991,Z991⟩,⟨Z1614,(R (R Z6258 u16 16) u94 94),Z1614,Z1614⟩,⟨(R u124 Z2671 124),(R Z7425 u94 94),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z187,Z4054,Z187,Z187⟩,⟨Z1122,Z5268,Z1122,Z1122⟩,⟨(R u40 Z1850 40),(R Z6536 u94 94),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u40 Z2850 40),Z7586,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u70 Z393 70),Z4520,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1244,Z5456,Z1244,Z1244⟩,⟨Z2175,Z7078,Z2175,Z2175⟩,⟨(R u124 Z3099 124),(R Z7747 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4784,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1421,Z5726,Z1421,Z1421⟩,⟨(R u113 Z2506 113),(R Z7317 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1007,Z4998,Z1007,Z1007⟩,⟨(R (R Z1651 u16 16) u64 64),Z6308,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2726 113),Z7448,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4192,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1180 87),Z5315,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1890,(R Z6764 u16 16),Z1890,Z1890⟩,⟨Z2888,Z7623,Z2888,Z2888⟩⟩,⟨⟨Z500,Z4588,Z500,Z500⟩,⟨(R u26 Z1310 26),Z5481,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2229 107),(R (R Z7187 u16 16) u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3150 109),(R Z7792 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z758,Z4807,Z758,Z758⟩,⟨Z1467,Z5764,Z1467,Z1467⟩,⟨(R u49 Z2523 49),(R Z7341 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3975,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,Z5043,Z1029,Z1029⟩,⟨(R Z1677 u94 94),(R Z6400 u64 64),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u126 Z2777 126),Z7470,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z321 u23 23),Z4266,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1196 87),Z5364,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2038,Z6796,Z2038,Z2038⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7658 u94 94),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4660,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1326 26),Z5663,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z7229 u94 94),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R Z828 u112 112),Z4855,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R Z1517 u94 94),Z5806,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2556 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3574⟩⟩,⟨⟨⟨Z164,Z4011,Z164,Z164⟩,⟨(R u87 Z1070 87),Z5216,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1772,Z6456,Z1772,Z1772⟩,⟨Z2821,(R Z7530 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z343 87),Z4346,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1222 u23 23),Z5393,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u48 (R u40 Z2060 40) 48),Z6840,(R u48 (R u40 Z2060 40) 48),(R u48 (R u40 Z2060 40) 48)⟩,⟨(R u124 Z3079 124),(R Z7701 u94 94),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z609,Z4743,Z609,Z609⟩,⟨Z1397,Z5689,Z1397,Z1397⟩,⟨(R u109 Z2324 109),(R (R Z7264 u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 Z3305 126)⟩,⟨⟨Z936,Z4882,Z936,Z936⟩,⟨Z1591,(R Z6028 u64 64),Z1591,Z1591⟩,⟨Z2647,Z7401,Z2647,Z2647⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,Z4954,Z995,Z995⟩,⟨(R u87 Z1618 87),(R Z6266 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2677,Z7430,Z2677,Z2677⟩⟩,⟨⟨Z191,Z4074,Z191,Z191⟩,⟨Z1128,Z5277,Z1128,Z1128⟩,⟨Z1867,(R Z6576 u94 94),Z1867,Z1867⟩,⟨(R u40 Z2859 40),Z7593,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u65 Z440 65),Z4538,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1253,Z5463,Z1253,Z1253⟩,⟨Z2201,(R Z7109 u94 94),Z2201,Z2201⟩,⟨(R u124 Z3103 124),(R Z7769 u94 94),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4790,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1430,Z5734,Z1430,Z1430⟩,⟨(R u113 Z2510 113),(R (R Z7323 u16 16) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3861,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1017,Z5008,Z1017,Z1017⟩,⟨Z1659,Z6332,Z1659,Z1659⟩,⟨Z2757,(R Z7452 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u70 Z283 70),Z4208,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u87 Z1184 87),Z5319,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1936 109),(R Z6777 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2892 u104 104),Z7633,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u43 Z519 43),Z4598,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1314 26),Z5488,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2234 107),(R Z7193 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3189 126),Z7810,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z775,Z4839,Z775,Z775⟩,⟨Z1487,Z5773,Z1487,Z1487⟩,⟨(R u49 Z2528 49),(R Z7345 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3984,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1033,Z5196,Z1033,Z1033⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6410,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2787,Z7484,Z2787,Z2787⟩⟩,⟨⟨Z328,Z4312,Z328,Z328⟩,⟨(R u87 Z1200 87),Z5373,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2047 u104 104),(R Z6809 u94 94),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u43 Z3011 43),Z7669,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z586 u16 16),Z4680,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1362,Z5668,Z1362,Z1362⟩,⟨(R u107 Z2272 107),(R Z7239 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3258⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4861,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1524 26),Z5824,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2576 49),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3589⟩⟩,⟨⟨⟨Z172,Z4019,Z172,Z172⟩,⟨Z1093,Z5248,Z1093,Z1093⟩,⟨Z1781,Z6466,Z1781,Z1781⟩,⟨(R u87 Z2828 87),(R (R Z7538 u64 64) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z348,Z4366,Z348,Z348⟩,⟨(R u87 Z1228 87),Z5404,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u48 (R u40 Z2066 40) 48),(R Z6851 u94 94),(R u48 (R u40 Z2066 40) 48),(R u48 (R u40 Z2066 40) 48)⟩,⟨(R u124 Z3085 124),Z7708,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z613,Z4750,Z613,Z613⟩,⟨Z1407,Z5704,Z1407,Z1407⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7294 u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3321⟩,⟨⟨Z960,Z4890,Z960,Z960⟩,⟨Z1602,Z6176,Z1602,Z1602⟩,⟨(R Z2653 u60 60),Z7411,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3795,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,Z4958,Z999,Z999⟩,⟨Z1627,(R Z6282 u16 16),Z1627,Z1627⟩,⟨(R u49 Z2694 49),Z7436,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4086,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u70 Z1137 70),Z5284,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1879,(R Z6596 u94 94),Z1879,Z1879⟩,⟨Z2871,(R Z7598 u94 94),Z2871,Z2871⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨Z1293,Z5467,Z1293,Z1293⟩,⟨(R Z2206 u110 110),(R (R Z7144 u64 64) u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u45 Z3125 45),(R Z7777 u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4795,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1447,Z5749,Z1447,Z1447⟩,⟨(R u113 Z2514 113),(R Z7330 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3880,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1021,Z5022,Z1021,Z1021⟩,⟨Z1669,(R Z6346 u64 64),Z1669,Z1669⟩,⟨Z2763,(R Z7457 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u70 Z289 70),Z4222,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u87 Z1188 87),Z5352,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1975,Z6781,Z1975,Z1975⟩,⟨(R u113 Z2937 113),(R Z7643 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4620,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1318 26),Z5498,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2238 107),Z7215,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R u78 Z806 78),Z4843,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1506,Z5789,Z1506,Z1506⟩,⟨(R u49 Z2532 49),(R (R Z7353 u16 16) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1037,Z5202,Z1037,Z1037⟩,⟨Z1742,Z6430,Z1742,Z1742⟩,⟨(R Z2811 u23 23),(R Z7492 u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u87 Z332 87),Z4326,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1214,Z5381,Z1214,Z1214⟩,⟨(R u40 Z2052 40),(R Z6820 u94 94),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7684 u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4720,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1382,Z5674,Z1382,Z1382⟩,⟨(R u45 Z2300 45),(R Z7247 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3263⟩,⟨⟨(R u26 Z894 26),Z4868,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1575,Z5842,Z1575,Z1575⟩,⟨(R u113 Z2603 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩⟩,⟨⟨⟨Z176,Z4024,Z176,Z176⟩,⟨Z1099,Z5252,Z1099,Z1099⟩,⟨(R u107 Z1818 107),Z6478,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u87 Z2832 87),Z7570,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u40 Z363 40),Z4488,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u87 Z1233 87),Z5445,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u40 Z2072 40),(R (R Z6855 u64 64) u94 94),(R u40 Z2072 40),(R u40 Z2072 40)⟩,⟨(R u124 Z3091 124),(R Z7733 u94 94),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z617,Z4773,Z617,Z617⟩,⟨Z1411,Z5711,Z1411,Z1411⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7298 u16 16) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3351⟩,⟨⟨(R u87 Z969 87),Z4925,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1606 87),(R Z6230 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2661,Z7415,Z2661,Z2661⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,Z4941,Z986,Z986⟩,⟨Z1611,(R Z6248 u16 16),Z1611,Z1611⟩,⟨(R u124 Z2668 124),(R Z7422 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z184,Z4046,Z184,Z184⟩,⟨Z1108,Z5260,Z1108,Z1108⟩,⟨Z1833,(R Z6500 u94 94),Z1833,Z1833⟩,⟨(R u40 Z2843 40),Z7578,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z385,Z4512,Z385,Z385⟩,⟨Z1238,Z5453,Z1238,Z1238⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7059 u16 16) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3096 124),(R Z7739 u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4778,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1416 26),Z5719,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u49 Z2491 49),(R Z7305 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3382⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨Z1004,Z4991,Z1004,Z1004⟩,⟨(R (R Z1648 u16 16) u64 64),Z6300,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2718 113),(R Z7443 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4108,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1177 87),Z5297,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1887,(R Z6708 u64 64),Z1887,Z1887⟩,⟨Z2881,(R (R Z7604 u64 64) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z492 78),Z4574,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1306,Z5475,Z1306,Z1306⟩,⟨(R u107 Z2226 107),(R (R Z7179 u16 16) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),(R Z7788 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4804,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u124 Z1459 124),Z5760,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u113 Z2520 113),(R Z7336 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1026,Z5032,Z1026,Z1026⟩,⟨(R Z1674 u94 94),Z6364,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u126 Z2774 126),Z7466,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u70 Z296 70),Z4252,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u87 Z1193 87),Z5357,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1996,Z6789,Z1996,Z1996⟩,⟨(R u124 Z2975 124),(R Z7655 u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z554 107),Z4648,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1323 26),Z5657,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z7225,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u78 Z815 78),Z4851,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1514 u94 94),Z5798,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2553 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3551⟩⟩,⟨⟨⟨Z160,Z4007,Z160,Z160⟩,⟨(R Z1063 u23 23),Z5213,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1769,(R Z6448 u64 64),Z1769,Z1769⟩,⟨Z2818,(R Z7511 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z340 87),Z4338,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1219,Z5389,Z1219,Z1219⟩,⟨(R u48 (R u40 Z2057 40) 48),(R Z6828 u64 64),(R u48 (R u40 Z2057 40) 48),(R u48 (R u40 Z2057 40) 48)⟩,⟨(R u107 Z3042 107),(R Z7696 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z603,Z4740,Z603,Z603⟩,⟨Z1391,Z5683,Z1391,Z1391⟩,⟨(R u109 Z2321 109),(R Z7257 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z932,Z4876,Z932,Z932⟩,⟨Z1584,Z5984,Z1584,Z1584⟩,⟨(R u113 Z2617 113),Z7398,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z4946,Z992,Z992⟩,⟨(R u87 Z1615 87),(R (R Z6260 u16 16) u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u124 Z2672 124),Z7426,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z188,Z4056,Z188,Z188⟩,⟨(R u70 Z1124 70),Z5270,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1853,Z6540,Z1853,Z1853⟩,⟨(R u40 Z2852 40),(R Z7587 u64 64),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z404 u104 104),Z4526,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1245,Z5457,Z1245,Z1245⟩,⟨Z2176,(R Z7086 u94 94),Z2176,Z2176⟩,⟨(R u124 Z3100 124),(R Z7762 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4787,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1424 26),Z5728,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u113 Z2507 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1008,Z5001,Z1008,Z1008⟩,⟨Z1656,Z6312,Z1656,Z1656⟩,⟨Z2731,Z7449,Z2731,Z2731⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4194,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1181 87),Z5316,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 Z1918 109),(R Z6766 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2889 u104 104),Z7627,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u78 Z503 78),Z4592,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1311 26),Z5482,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2230 107),Z7190,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3151 109),(R (R Z7793 u64 64) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z772,Z4809,Z772,Z772⟩,⟨Z1468,Z5767,Z1468,Z1468⟩,⟨(R u49 Z2524 49),(R (R Z7342 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3976,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,Z5046,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6402,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u126 Z2778 126),Z7479,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z323 u23 23),Z4270,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1197 87),Z5366,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2043 u104 104),(R Z6797 u94 94),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u124 Z2986 124),(R (R Z7659 u64 64) u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z559,Z4670,Z559,Z559⟩,⟨(R u26 Z1327 26),Z5664,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2251 43),Z7234,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4858,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1518,Z5813,Z1518,Z1518⟩,⟨(R u113 Z2557 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩⟩,⟨⟨⟨Z165,Z4012,Z165,Z165⟩,⟨(R u87 Z1072 87),Z5218,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1778,(R Z6458 u94 94),Z1778,Z1778⟩,⟨(R u87 Z2822 87),(R Z7532 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z344,Z4348,Z344,Z344⟩,⟨(R Z1223 u23 23),Z5396,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u48 (R u40 Z2063 40) 48),Z6843,(R u48 (R u40 Z2063 40) 48),(R u48 (R u40 Z2063 40) 48)⟩,⟨(R u124 Z3080 124),(R Z7702 u94 94),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z610,Z4744,Z610,Z610⟩,⟨Z1398,Z5692,Z1398,Z1398⟩,⟨(R u109 Z2325 109),(R Z7271 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z957 u23 23),Z4883,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1599,(R Z6136 u94 94),Z1599,Z1599⟩,⟨(R Z2650 u60 60),(R Z7402 u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z996,Z4955,Z996,Z996⟩,⟨Z1621,(R Z6274 u16 16),Z1621,Z1621⟩,⟨Z2681,(R Z7433 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z192,Z4078,Z192,Z192⟩,⟨(R u70 Z1131 70),Z5278,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1873,(R Z6584 u94 94),Z1873,Z1873⟩,⟨Z2867,Z7595,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),Z4540,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,Z5464,Z1254,Z1254⟩,⟨(R Z2202 u110 110),(R Z7138 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u124 Z3104 124),(R Z7772 u94 94),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4791,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1444,Z5737,Z1444,Z1444⟩,⟨(R u113 Z2511 113),(R Z7324 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,Z5012,Z1018,Z1018⟩,⟨Z1660,Z6334,Z1660,Z1660⟩,⟨(R Z2759 u62 62),(R Z7453 u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4210,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1185 87),Z5321,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1939,(R (R Z6778 u16 16) u64 64),Z1939,Z1939⟩,⟨(R u113 Z2924 113),(R Z7634 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4600,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1315 26),Z5490,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2235 107),Z7194,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3195 126),(R Z7814 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z776,Z4840,Z776,Z776⟩,⟨Z1488,Z5775,Z1488,Z1488⟩,⟨(R u49 Z2529 49),(R Z7349 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3987,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1034,Z5197,Z1034,Z1034⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6414 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2795,(R Z7485 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z329 87),Z4322,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1201,Z5375,Z1201,Z1201⟩,⟨Z2048,Z6811,Z2048,Z2048⟩,⟨(R u43 Z3016 43),Z7678,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z587 u16 16),Z4690,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1365,Z5671,Z1365,Z1365⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7240,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4862,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1530 26),Z5827,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2579 49),(R Z7373 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3591⟩⟩,⟨⟨⟨Z173,Z4020,Z173,Z173⟩,⟨Z1095,Z5249,Z1095,Z1095⟩,⟨Z1782,Z6468,Z1782,Z1782⟩,⟨(R u87 Z2829 87),(R Z7560 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z353,Z4368,Z353,Z353⟩,⟨(R u87 Z1229 87),Z5414,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u48 (R u40 Z2067 40) 48),(R Z6852 u94 94),(R u48 (R u40 Z2067 40) 48),(R u48 (R u40 Z2067 40) 48)⟩,⟨(R u124 Z3087 124),(R Z7711 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z614,Z4768,Z614,Z614⟩,⟨Z1408,Z5708,Z1408,Z1408⟩,⟨(R u48 (R u45 Z2330 45) 48),(R Z7295 u16 16),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,Z3322⟩,⟨⟨(R Z962 u23 23),Z4893,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u87 Z1603 87),Z6182,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2654 u60 60),Z7412,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1000,Z4959,Z1000,Z1000⟩,⟨Z1630,(R (R Z6290 u16 16) u64 64),Z1630,Z1630⟩,⟨(R u113 Z2708 113),Z7439,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4090,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1140 70),Z5286,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1883,(R (R Z6598 u64 64) u94 94),Z1883,Z1883⟩,⟨Z2873,(R Z7600 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u26 Z469 26),Z4560,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1301 u90 90),Z5469,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2213 43),(R Z7173 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7778 u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4798,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u124 Z1448 124),Z5753,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2515 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3881,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1022,Z5023,Z1022,Z1022⟩,⟨Z1670,(R Z6348 u64 64),Z1670,Z1670⟩,⟨(R u126 Z2768 126),(R Z7458 u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4228,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1189 87),Z5353,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u70 Z1976 70),Z6783,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2942,Z7647,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z545 107),Z4624,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1319 26),Z5505,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2239 107),Z7216,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨Z808,Z4845,Z808,Z808⟩,⟨Z1507,Z5790,Z1507,Z1507⟩,⟨(R u113 Z2549 113),(R Z7354 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3545⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,⟨Z1038,Z5204,Z1038,Z1038⟩,⟨Z1754,Z6434,Z1754,Z1754⟩,⟨(R Z2812 u23 23),Z7502,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z333,Z4327,Z333,Z333⟩,⟨Z1215,Z5382,Z1215,Z1215⟩,⟨(R u40 Z2053 40),Z6821,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7688 u94 94),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z593,Z4734,Z593,Z593⟩,⟨Z1383,Z5676,Z1383,Z1383⟩,⟨(R u45 Z2301 45),(R Z7248 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u126 (R u124 Z3291 124) 126)⟩,⟨⟨Z906,Z4869,Z906,Z906⟩,⟨Z1576,Z5849,Z1576,Z1576⟩,⟨(R u113 Z2604 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3614⟩⟩,⟨⟨⟨Z177,Z4026,Z177,Z177⟩,⟨Z1100,Z5254,Z1100,Z1100⟩,⟨(R u107 Z1819 107),Z6480,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u87 Z2833 87),Z7573,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u40 Z372 40),Z4490,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u87 Z1234 87),Z5446,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6865,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3092 124),(R Z7734 u94 94),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z618,Z4774,Z618,Z618⟩,⟨Z1412,Z5713,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7299 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3352⟩,⟨⟨Z970,Z4928,Z970,Z970⟩,⟨(R u87 Z1607 87),(R Z6232 u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u124 Z2662 124),Z7416,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34274 ok34274)
